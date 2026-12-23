import Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier
import Collatz.Wave250.UnconditionalLowerNatDensityB1Pos
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Choose.Sum

/-!
# Wave 253 — Unconditional All-Odd-`q` Non-`L^2` Boundary Theorem, Exponential Raw-`SFC` Disproof, & Unconditional Bounded-Wraparound Exponential Decay

This standalone module (`Collatz/Wave253/NonL2BoundaryAndBoundedWraparoundDecay.lean`) establishes
two 100% pure-analytic, unconditional theorem families (zero numerical grid bins, zero external
hypotheses, standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` only):

## Part 1: Unconditional All-Odd-`q ≥ 3` Non-`L^2` Theorem Through `s ≤ (q + 1)/2` & Raw-`SFC` Disproof
1. `lemma_syrL2Sq_mono`: Exact martingale monotonicity `syrL2Sq q ρ m ≤ syrL2Sq q ρ (m + 1)`.
2. `lemma_syrL2Sq_cyclic_recurrence` & `lemma_syrL2Sq_exact_diagonal_lower_bound`:
   Exact spatial self-convolution recurrence
   `K_{m+1} = α K_m + α ∑'_{r ≥ 0} 2 (1 - ρ)^{(r + 1) d} J_m(r + 1)` with `α = q ρ / (2 - ρ)`.
3. `theorem_biased_non_L2_strict_subcritical`, `theorem_biased_non_L2_critical_boundary`, &
   `theorem_biased_non_L2_all_subcritical_and_critical`:
   Unconditional `Tendsto (syrL2Sq q ρ) atTop atTop` for EVERY odd `q ≥ 3` and EVERY
   `ρ ∈ [2 / (q + 1), 1)`, including the exact critical boundary `ρ = 2 / (q + 1)` via the
   finitary `r = q^k` orthogonal-projection contradiction (`q^k ∣ t_{q^k}`).
4. `lemma_fixedSum_shared_prefix_lower_bound`, `theorem_raw_SFC_exponential_blowup`, &
   `corollary_raw_SFC_disproved`:
   Shared-prefix Cauchy–Schwarz exponential blowup `≥ c r^{-5/2} exp(+c₁ r)` for every odd
   `q ≥ 3` and every `s ∈ (s_crit(q), (q + 1)/2)`, unconditionally refuting raw `SFC(q, s)`.

## Part 2: Deterministic 2-Step Tail Hits, Zero-Wraparound-on-`{1, 2, 3}`, & Bounded-Wraparound Decay
1. `theorem_deterministic_two_step_tail_hits`: `|y_{m-1}| = 1/3`, `k_m = ±1`, and `|y_{m-2}| ≥ 1/9 > 1/12`.
2. `theorem_zero_wraparound_on_123`: Quiet `b_t ∈ {1, 2, 3}` steps force `k_t = 0` identically.
3. `theorem_telescoping_wraparound_identity` & `theorem_hit_independent_zero_wraparound_segment_cap`:
   Exact wraparound telescoping identity and pure-integer segment cap `2^{S_c - S_a + 1} < 3^{m - a}`.
4. `theorem_unconditional_zero_wraparound_exp_decay` & `theorem_unconditional_bounded_wraparound_exp_decay`:
   Exact closed-form positive sequence `cSeq r` (`cSeq 0 = I_Geom(log₂ 3) > 1/20`) and unconditional
   exponential decay `ℙ(wrapCount = r) ≤ choose (m - 2) r * 2^r * exp(-cSeq r * (m - r - 2))`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 800000

namespace Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay

open scoped BigOperators
open Classical
open Filter
open Collatz.Wave246.QAdicSyracuseESC
open Collatz.Wave247.UltrametricSyracuseDimension
open Collatz.Wave247.UltrametricSyracuseDimension.ProbDist
open Collatz.Wave250.UnconditionalLowerNatDensityB1Pos
open Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier

/-! ## Part 1: Unconditional All-Odd-`q ≥ 3` Non-`L^2` Theorem & Raw-`SFC` Exponential Disproof -/

/-! ### Section 1.1: Rescaled `L^2` Energy `syrL2Sq`, Projective Consistency, & Martingale Monotonicity -/

/-- Rescaled level-`m` `L^2` energy `K_m(q, ρ) = q^m ∑_{y : ZMod (q^m)} p_m(y)^2`. -/
noncomputable def syrL2Sq (q : ℕ) [NeZero q] (ρ : ℝ) (m : ℕ) : ℝ :=
  (q : ℝ) ^ m * ∑ y : ZMod (q ^ m), (syrDistBiased q ρ m y) ^ 2

lemma syrL2Sq_nonneg (q : ℕ) [NeZero q] (ρ : ℝ) (m : ℕ) : 0 ≤ syrL2Sq q ρ m := by
  unfold syrL2Sq
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma syrL2Sq_zero (q : ℕ) [NeZero q] {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    syrL2Sq q ρ 0 = 1 := by
  unfold syrL2Sq
  rw [pow_zero, one_mul]
  have h1 : ∑ y : ZMod (q ^ 0), syrDistBiased q ρ 0 y = 1 := sum_syrDistBiased_eq_one q hρ0 hρ1 0
  have hsub : ∀ y : ZMod (q ^ 0), y = 0 := fun y => by
    apply ZMod.val_injective (q ^ 0)
    have hlt : y.val < 1 := by simpa only [pow_zero] using ZMod.val_lt y
    rw [ZMod.val_zero]; omega
  have h0 : syrDistBiased q ρ 0 0 = 1 := by
    rw [← h1]
    rw [Finset.sum_eq_single (0 : ZMod (q ^ 0))]
    · intro b _ hb; exact absurd (hsub b) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_eq_single (0 : ZMod (q ^ 0))]
  · rw [h0, one_pow]
  · intro b _ hb; exact absurd (hsub b) hb
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sq_sum_le_card_mul_sum_sq_local {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa using h

/-- Multiplicative splitting of biased word weight under `Fin.append`. -/
lemma wBiased_append (ρ : ℝ) {a b : ℕ} (u : Fin a → ℕ+) (v : Fin b → ℕ+) :
    wBiased ρ (Fin.append u v) = wBiased ρ u * wBiased ρ v := by
  unfold wBiased
  rw [wordTotalSum_append]
  have ha : a ≤ wordTotalSum u := wordTotalSum_ge_len u
  have hb : b ≤ wordTotalSum v := wordTotalSum_ge_len v
  have hsub : wordTotalSum u + wordTotalSum v - (a + b) =
      (wordTotalSum u - a) + (wordTotalSum v - b) := by omega
  rw [hsub, pow_add, pow_add]
  ring

/-- Projective consistency of `syrDistBiased`: pushing forward from `ZMod (q^n)` to `ZMod (q^m)`
gives `syrDistBiased q ρ m`. -/
lemma sum_fiber_syrDistBiased {q m n : ℕ} [NeZero q] (hq : Odd q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hmn : m ≤ n) (y : ZMod (q ^ m)) :
    (∑ x : ZMod (q ^ n), if projHom q hmn x = y then syrDistBiased q ρ n x else 0) =
      syrDistBiased q ρ m y := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, (Nat.add_sub_cancel' hmn).symm⟩
  unfold syrDistBiased
  have hite : ∀ x : ZMod (q ^ (m + k)),
      (if projHom q hmn x = y then
        ∑' w : Fin (m + k) → ℕ+, if wordResidue q (q ^ (m + k)) w = x then wBiased ρ w else 0
      else 0) =
      ∑' w : Fin (m + k) → ℕ+, if projHom q hmn x = y then
        (if wordResidue q (q ^ (m + k)) w = x then wBiased ρ w else 0)
      else 0 := fun x => by by_cases h : projHom q hmn x = y <;> simp [h]
  simp_rw [hite]
  have hswap : (∑ x : ZMod (q ^ (m + k)), ∑' w : Fin (m + k) → ℕ+,
        if projHom q hmn x = y then
          (if wordResidue q (q ^ (m + k)) w = x then wBiased ρ w else 0)
        else 0) =
      ∑' w : Fin (m + k) → ℕ+, ∑ x : ZMod (q ^ (m + k)),
        if projHom q hmn x = y then
          (if wordResidue q (q ^ (m + k)) w = x then wBiased ρ w else 0)
        else 0 := by
    refine (Summable.tsum_finsetSum fun x _ => ?_).symm
    by_cases h : projHom q hmn x = y
    · simp only [h, ↓reduceIte]; exact summable_wBiased_ite hρ0 hρ1 (m + k) _
    · simp only [h, ↓reduceIte]; exact summable_zero
  rw [hswap]
  have hinner : ∀ w : Fin (m + k) → ℕ+,
      (∑ x : ZMod (q ^ (m + k)),
        if projHom q hmn x = y then
          (if wordResidue q (q ^ (m + k)) w = x then wBiased ρ w else 0)
        else 0) =
      if projHom q hmn (wordResidue q (q ^ (m + k)) w) = y then wBiased ρ w else 0 := by
    intro w
    rw [Finset.sum_eq_single (wordResidue q (q ^ (m + k)) w)]
    · by_cases h : projHom q hmn (wordResidue q (q ^ (m + k)) w) = y <;> simp [h]
    · intro x _ hne
      by_cases h : projHom q hmn x = y
      · rw [ite_eq_left h, ite_eq_right (Ne.symm hne)]
      · rw [ite_eq_right h]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  simp_rw [hinner]
  let e : (Fin m → ℕ+) × (Fin k → ℕ+) ≃ (Fin (m + k) → ℕ+) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun w => (fun i => w (Fin.castAdd k i), fun j => w (Fin.natAdd m j))
      left_inv := fun ⟨u, v⟩ => Prod.ext (by ext i; simp [Fin.append_left]) (by ext j; simp [Fin.append_right])
      right_inv := fun w => by
        ext i; refine Fin.addCases (fun a => by simp [Fin.append_left]) (fun b => by simp [Fin.append_right]) i }
  rw [← e.tsum_eq]
  let fu : (Fin m → ℕ+) → ℝ := fun u => if wordResidue q (q ^ m) u = y then wBiased ρ u else 0
  have hfu_sum : Summable fu := summable_wBiased_ite hρ0 hρ1 m (fun u => wordResidue q (q ^ m) u = y)
  have hfun : (fun p : (Fin m → ℕ+) × (Fin k → ℕ+) =>
        if projHom q hmn (wordResidue q (q ^ (m + k)) (e p)) = y then wBiased ρ (e p) else 0) =
      fun p => fu p.1 * wBiased ρ p.2 := by
    ext ⟨u, v⟩
    change (if projHom q hmn (wordResidue q (q ^ (m + k)) (Fin.append u v)) = y then
      wBiased ρ (Fin.append u v) else 0) = _
    rw [wordResidue_append_proj hq u v, wBiased_append]
    dsimp only [fu]; split_ifs <;> ring
  have hprod : Summable (fun p : (Fin m → ℕ+) × (Fin k → ℕ+) => fu p.1 * wBiased ρ p.2) :=
    Summable.mul_of_nonneg hfu_sum (summable_wBiased hρ0 hρ1 k)
      (fun u => by dsimp only [fu]; split_ifs; exact wBiased_nonneg hρ0 hρ1 u; exact le_rfl)
      (fun v => wBiased_nonneg hρ0 hρ1 v)
  rw [hfun, ← hfu_sum.tsum_mul_tsum (summable_wBiased hρ0 hρ1 k) hprod,
      tsum_wBiased hρ0 hρ1 k, mul_one]

/-- Exact fiber cardinality `#{x : ZMod (q^n) | projHom q hmn x = y} = q^(n - m)`. -/
lemma card_projHom_fiber {q m n : ℕ} [NeZero q] (hmn : m ≤ n) (y : ZMod (q ^ m)) :
    (Finset.univ.filter (fun x : ZMod (q ^ n) => projHom q hmn x = y)).card = q ^ (n - m) := by
  have hqm_pos : 0 < q ^ m := pow_pos (Nat.pos_of_ne_zero (NeZero.ne q)) m
  have hqnm_pos : 0 < q ^ (n - m) := pow_pos (Nat.pos_of_ne_zero (NeZero.ne q)) (n - m)
  have hqn_eq : q ^ n = q ^ m * q ^ (n - m) := by rw [← pow_add, Nat.add_sub_of_le hmn]
  let f : Fin (q ^ (n - m)) → ZMod (q ^ n) := fun k => ((y.val + k.1 * q ^ m : ℕ) : ZMod (q ^ n))
  have hf_val : ∀ k : Fin (q ^ (n - m)), (f k).val = y.val + k.1 * q ^ m := by
    intro k
    dsimp only [f]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    have hy : y.val < q ^ m := ZMod.val_lt y
    have hk : k.1 + 1 ≤ q ^ (n - m) := k.2
    calc y.val + k.1 * q ^ m < q ^ m + k.1 * q ^ m := Nat.add_lt_add_right hy _
      _ = (k.1 + 1) * q ^ m := by ring
      _ ≤ q ^ (n - m) * q ^ m := Nat.mul_le_mul_right _ hk
      _ = q ^ n := by rw [mul_comm, ← hqn_eq]
  have hbij : (Finset.univ.filter (fun x : ZMod (q ^ n) => projHom q hmn x = y)).card =
      (Finset.univ : Finset (Fin (q ^ (n - m)))).card := by
    symm
    refine Finset.card_bij (fun k _ => f k) ?_ ?_ ?_
    · intro k _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [f]
      rw [map_natCast]
      push_cast
      have hqm0 : (q : ZMod (q ^ m)) ^ m = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [ZMod.natCast_zmod_val, hqm0, mul_zero, add_zero]
    · intro k₁ _ k₂ _ heq
      have hv := congrArg ZMod.val heq
      rw [hf_val k₁, hf_val k₂] at hv
      have hmul : k₁.1 * q ^ m = k₂.1 * q ^ m := Nat.add_left_cancel hv
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hqm_pos hmul)
    · intro x hx
      have hpx : projHom q hmn x = y := (Finset.mem_filter.mp hx).2
      have hmod : x.val % q ^ m = y.val := by
        rw [← hpx]; exact (projHom_val hmn x).symm
      have hdiv_lt : x.val / q ^ m < q ^ (n - m) := by
        rw [Nat.div_lt_iff_lt_mul hqm_pos, mul_comm, ← hqn_eq]
        exact ZMod.val_lt x
      refine ⟨⟨x.val / q ^ m, hdiv_lt⟩, Finset.mem_univ _, ?_⟩
      apply ZMod.val_injective (q ^ n)
      rw [hf_val, ← hmod]
      exact (Nat.mod_add_div' x.val (q ^ m))
  rw [hbij, Finset.card_fin]

/-- **Part 1, Lemma 1 (`lemma_syrL2Sq_mono`):**
Martingale monotonicity `syrL2Sq q ρ m ≤ syrL2Sq q ρ (m + 1)` across `ZMod (q^{m+1}) → ZMod (q^m)`. -/
theorem lemma_syrL2Sq_mono {q : ℕ} [NeZero q] (hq : Odd q) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (m : ℕ) :
    syrL2Sq q ρ m ≤ syrL2Sq q ρ (m + 1) := by
  unfold syrL2Sq
  have hfiber : ∀ y : ZMod (q ^ m),
      (syrDistBiased q ρ m y) ^ 2 ≤
        (q : ℝ) * ∑ x ∈ Finset.univ.filter (fun x : ZMod (q ^ (m + 1)) => projHom q (Nat.le_succ m) x = y),
          (syrDistBiased q ρ (m + 1) x) ^ 2 := by
    intro y
    set F := Finset.univ.filter (fun x : ZMod (q ^ (m + 1)) => projHom q (Nat.le_succ m) x = y)
    have hsum : syrDistBiased q ρ m y = ∑ x ∈ F, syrDistBiased q ρ (m + 1) x := by
      rw [← sum_fiber_syrDistBiased hq hρ0 hρ1 (Nat.le_succ m) y, Finset.sum_filter]
    have hcard : (F.card : ℝ) = (q : ℝ) := by
      have hc := card_projHom_fiber (q := q) (Nat.le_succ m) y
      rw [show Nat.succ m - m = 1 by omega, pow_one] at hc
      exact_mod_cast hc
    rw [hsum, ← hcard]
    exact sq_sum_le_card_mul_sum_sq_local F _
  calc (q : ℝ) ^ m * ∑ y : ZMod (q ^ m), (syrDistBiased q ρ m y) ^ 2
      ≤ (q : ℝ) ^ m * ∑ y : ZMod (q ^ m),
          ((q : ℝ) * ∑ x ∈ Finset.univ.filter (fun x : ZMod (q ^ (m + 1)) => projHom q (Nat.le_succ m) x = y),
            (syrDistBiased q ρ (m + 1) x) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hfiber y) (by positivity)
    _ = (q : ℝ) ^ (m + 1) * ∑ y : ZMod (q ^ m),
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (q ^ (m + 1)) => projHom q (Nat.le_succ m) x = y),
            (syrDistBiased q ρ (m + 1) x) ^ 2 := by
        rw [← Finset.mul_sum, ← mul_assoc, ← pow_succ]
    _ = (q : ℝ) ^ (m + 1) * ∑ x : ZMod (q ^ (m + 1)), (syrDistBiased q ρ (m + 1) x) ^ 2 := by
        congr 1
        exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

lemma syrL2Sq_mono_le {q : ℕ} [NeZero q] (hq : Odd q) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {k m : ℕ} (hkm : k ≤ m) :
    syrL2Sq q ρ k ≤ syrL2Sq q ρ m := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact ih.trans (lemma_syrL2Sq_mono hq hρ0 hρ1 m)

lemma one_le_syrL2Sq {q : ℕ} [NeZero q] (hq : Odd q) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (m : ℕ) :
    1 ≤ syrL2Sq q ρ m := by
  rw [← syrL2Sq_zero q hρ0 hρ1]
  exact syrL2Sq_mono_le hq hρ0 hρ1 (Nat.zero_le m)

/-! ### Section 1.2: Exact Spatial Recurrence `K_{m+1} = α K_m + α ∑_{r ≥ 1} 2 (1-ρ)^{r d} J_m(r)` -/

/-- Multiplicative order of `2` modulo `q` (positive for every odd `q ≥ 3`). -/
noncomputable def ordTwo (q : ℕ) : ℕ :=
  orderOf (2 : ZMod q)

lemma ordTwo_pos {q : ℕ} [NeZero q] (hq : Odd q) : 0 < ordTwo q := by
  have hcop : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hq
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime 2 hcop
  have hu : (u : ZMod q) = 2 := by simp [u]
  have hfin : IsOfFinOrder (2 : ZMod q) := by
    rw [← hu]
    exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf u, orderOf_pos u, by
      rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]⟩)
  exact orderOf_pos_iff.mpr hfin

lemma pow_two_mod_q_eq_one_iff {q : ℕ} (k : ℕ) :
    (2 : ZMod q) ^ k = 1 ↔ ordTwo q ∣ k :=
  orderOf_dvd_iff_pow_eq_one.symm

lemma q_dvd_two_pow_mul_ordTwo_sub_one (q r : ℕ) :
    q ∣ 2 ^ (r * ordTwo q) - 1 := by
  have h1 : (2 : ZMod q) ^ (r * ordTwo q) = 1 :=
    (pow_two_mod_q_eq_one_iff (q := q) (r * ordTwo q)).mpr (dvd_mul_left _ _)
  have hge : 1 ≤ 2 ^ (r * ordTwo q) := Nat.one_le_two_pow
  rw [← ZMod.natCast_eq_zero_iff]
  rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, h1, sub_self]

/-- Exact integer affine shift `t_r(q) = (2^{r d} - 1) / q`. -/
noncomputable def tShift (q r : ℕ) : ℕ :=
  (2 ^ (r * ordTwo q) - 1) / q

lemma q_mul_tShift_add_one (q r : ℕ) :
    1 + q * tShift q r = 2 ^ (r * ordTwo q) := by
  have hdvd := q_dvd_two_pow_mul_ordTwo_sub_one q r
  have hmul : q * tShift q r = 2 ^ (r * ordTwo q) - 1 := Nat.mul_div_cancel' hdvd
  have hge : 1 ≤ 2 ^ (r * ordTwo q) := Nat.one_le_two_pow
  omega

/-- Off-diagonal affine self-convolution `J_m(r) = q^m ∑_z p_m(z) p_m(2^{r d} z + t_r)`. -/
noncomputable def syrAffineCorr (q : ℕ) [NeZero q] (ρ : ℝ) (m r : ℕ) : ℝ :=
  (q : ℝ) ^ m * ∑ z : ZMod (q ^ m),
    syrDistBiased q ρ m z *
      syrDistBiased q ρ m ((2 : ZMod (q ^ m)) ^ (r * ordTwo q) * z + (tShift q r : ZMod (q ^ m)))

lemma syrAffineCorr_nonneg (q : ℕ) [NeZero q] {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (m r : ℕ) : 0 ≤ syrAffineCorr q ρ m r := by
  unfold syrAffineCorr
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun z _ => mul_nonneg (syrDistBiased_nonneg q hρ0 hρ1 m z)
      (syrDistBiased_nonneg q hρ0 hρ1 m _))

lemma syrAffineCorr_zero (q : ℕ) [NeZero q] (ρ : ℝ) (m : ℕ) :
    syrAffineCorr q ρ m 0 = syrL2Sq q ρ m := by
  unfold syrAffineCorr syrL2Sq tShift
  simp [sq]

/-- Single-step biased pushforward mass at letter `a + 1`. -/
noncomputable def stepPushBiased (q : ℕ) [NeZero q] (ρ : ℝ) (m a : ℕ)
    (x : ZMod (q ^ (m + 1))) : ℝ :=
  ∑ z : ZMod (q ^ m),
    if syrStepMap q m ⟨a + 1, Nat.succ_pos a⟩ z = x then syrDistBiased q ρ m z else 0

lemma stepPushBiased_nonneg (q : ℕ) [NeZero q] {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (m a : ℕ) (x : ZMod (q ^ (m + 1))) : 0 ≤ stepPushBiased q ρ m a x :=
  Finset.sum_nonneg fun z _ => by
    split_ifs
    · exact syrDistBiased_nonneg q hρ0 hρ1 m z
    · exact le_rfl

lemma stepPushBiased_le_one (q : ℕ) [NeZero q] {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (m a : ℕ) (x : ZMod (q ^ (m + 1))) : stepPushBiased q ρ m a x ≤ 1 := by
  rw [← sum_syrDistBiased_eq_one q hρ0 hρ1 m]
  exact Finset.sum_le_sum fun z _ => by
    split_ifs
    · exact le_rfl
    · exact syrDistBiased_nonneg q hρ0 hρ1 m z

/-- Exact 1-step spatial renewal mixture for `syrDistBiased q ρ (m + 1)`. -/
lemma syrDistBiased_succ_eq_tsum {q : ℕ} [NeZero q] (hq : Odd q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ) (x : ZMod (q ^ (m + 1))) :
    syrDistBiased q ρ (m + 1) x =
      ∑' a : ℕ, geomBiased ρ a * stepPushBiased q ρ m a x := by
  unfold syrDistBiased
  let e : (ℕ × (Fin m → ℕ+)) ≃ (Fin (m + 1) → ℕ+) :=
    { toFun := fun p => Fin.cons (α := fun _ => ℕ+) (⟨p.1 + 1, Nat.succ_pos p.1⟩ : ℕ+) p.2
      invFun := fun u => ((u 0 : ℕ) - 1, Fin.tail u)
      left_inv := fun ⟨a, v⟩ => Prod.ext
        (by change ((Fin.cons (α := fun _ => ℕ+) (⟨a + 1, Nat.succ_pos a⟩ : ℕ+) v 0 : ℕ+) : ℕ) - 1 = a
            rw [Fin.cons_zero (α := fun _ => ℕ+) (⟨a + 1, Nat.succ_pos a⟩ : ℕ+) v]
            exact Nat.add_sub_cancel a 1)
        (funext fun i => Fin.cons_succ (α := fun _ => ℕ+) (⟨a + 1, Nat.succ_pos a⟩ : ℕ+) v i)
      right_inv := fun u => funext fun i => Fin.cases
        (by apply Subtype.ext
            change ((Fin.cons (α := fun _ => ℕ+) (⟨(u 0 : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) (Fin.tail u) 0 : ℕ+) : ℕ) = (u 0 : ℕ)
            rw [Fin.cons_zero (α := fun _ => ℕ+) (⟨(u 0 : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) (Fin.tail u)]
            exact Nat.sub_add_cancel (u 0).pos)
        (fun j => Fin.cons_succ (α := fun _ => ℕ+) (⟨(u 0 : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) (Fin.tail u) j) i }
  rw [← e.tsum_eq]
  have hs_prod : Summable (fun p : ℕ × (Fin m → ℕ+) =>
      if wordResidue q (q ^ (m + 1)) (e p) = x then wBiased ρ (e p) else 0) :=
    (e.summable_iff (f := fun u => if wordResidue q (q ^ (m + 1)) u = x then wBiased ρ u else 0)).mpr
      (summable_wBiased_ite hρ0 hρ1 (m + 1) _)
  rw [hs_prod.tsum_prod]
  refine tsum_congr fun a => ?_
  have hrew : ∀ v : Fin m → ℕ+,
      (if wordResidue q (q ^ (m + 1)) (e (a, v)) = x then wBiased ρ (e (a, v)) else 0) =
      geomBiased ρ a * (if syrStepMap q m ⟨a + 1, Nat.succ_pos a⟩ (wordResidue q (q ^ m) v) = x then wBiased ρ v else 0) := by
    intro v
    change (if wordResidue q (q ^ (m + 1)) (Fin.cons ⟨a + 1, Nat.succ_pos a⟩ v) = x then
      wBiased ρ (Fin.cons ⟨a + 1, Nat.succ_pos a⟩ v) else 0) = _
    rw [wBiased_cons, ← syrStepMap_wordResidue hq ⟨a + 1, Nat.succ_pos a⟩ v]
    split_ifs <;> ring
  simp_rw [hrew, tsum_mul_left]
  congr 1
  unfold stepPushBiased syrDistBiased
  have hite : ∀ z : ZMod (q ^ m),
      (if syrStepMap q m ⟨a + 1, Nat.succ_pos a⟩ z = x then
        ∑' v : Fin m → ℕ+, if wordResidue q (q ^ m) v = z then wBiased ρ v else 0
      else 0) =
      ∑' v : Fin m → ℕ+, if syrStepMap q m ⟨a + 1, Nat.succ_pos a⟩ z = x then
        (if wordResidue q (q ^ m) v = z then wBiased ρ v else 0)
      else 0 := fun z => by by_cases h : syrStepMap q m ⟨a + 1, Nat.succ_pos a⟩ z = x <;> simp [h]
  simp_rw [hite]
  rw [← Summable.tsum_finsetSum fun z _ => by
    by_cases h : syrStepMap q m ⟨a + 1, Nat.succ_pos a⟩ z = x
    · simp only [h, ↓reduceIte]; exact summable_wBiased_ite hρ0 hρ1 m _
    · simp only [h, ↓reduceIte]; exact summable_zero]
  refine tsum_congr fun v => ?_
  rw [Finset.sum_eq_single (wordResidue q (q ^ m) v)]
  · by_cases h : syrStepMap q m ⟨a + 1, Nat.succ_pos a⟩ (wordResidue q (q ^ m) v) = x <;> simp [h]
  · intro z _ hne
    by_cases h : syrStepMap q m ⟨a + 1, Nat.succ_pos a⟩ z = x
    · rw [ite_eq_left h, ite_eq_right (Ne.symm hne)]
    · rw [ite_eq_right h]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Exact collision condition for `syrStepMap q m b z = syrStepMap q m (b + k) z'` in `ZMod (q^{m+1})`:
requires `ordTwo q ∣ k`, and when `k = r * ordTwo q`, uniquely forces `z' = 2^{r d} z + t_r` in `ZMod (q^m)`. -/
lemma syrStepMap_eq_iff_shift {q : ℕ} [NeZero q] (hq : Odd q) (m a k : ℕ)
    (z z' : ZMod (q ^ m)) :
    syrStepMap q m ⟨a + 1, Nat.succ_pos a⟩ z = syrStepMap q m ⟨a + k + 1, Nat.succ_pos _⟩ z' ↔
      ∃ r : ℕ, k = r * ordTwo q ∧
        z' = (2 : ZMod (q ^ m)) ^ (r * ordTwo q) * z + (tShift q r : ZMod (q ^ m)) := by
  have hqm1 : Odd (q ^ (m + 1)) := hq.pow
  have hq_pos : 0 < q := hq.pos
  have hstep : syrStepMap q m ⟨a + 1, Nat.succ_pos a⟩ z = syrStepMap q m ⟨a + k + 1, Nat.succ_pos _⟩ z' ↔
      (2 : ZMod (q ^ (m + 1))) ^ k * (1 + (q : ZMod (q ^ (m + 1))) * (z.val : ZMod (q ^ (m + 1)))) =
        1 + (q : ZMod (q ^ (m + 1))) * (z'.val : ZMod (q ^ (m + 1))) := by
    unfold syrStepMap
    constructor
    · intro h
      have h1 := congrArg (fun w : ZMod (q ^ (m + 1)) => (2 : ZMod (q ^ (m + 1))) ^ (a + k + 1) * w) h
      have hpow : (2 : ZMod (q ^ (m + 1))) ^ (a + k + 1) =
          (2 : ZMod (q ^ (m + 1))) ^ k * (2 : ZMod (q ^ (m + 1))) ^ (a + 1) := by
        rw [← pow_add]; congr 1; omega
      change (2 : ZMod (q ^ (m + 1))) ^ (a + k + 1) *
          ((invTwo (q ^ (m + 1))) ^ (a + 1) * (1 + (q : ZMod (q ^ (m + 1))) * (z.val : ZMod (q ^ (m + 1))))) =
        (2 : ZMod (q ^ (m + 1))) ^ (a + k + 1) *
          ((invTwo (q ^ (m + 1))) ^ (a + k + 1) * (1 + (q : ZMod (q ^ (m + 1))) * (z'.val : ZMod (q ^ (m + 1))))) at h1
      conv_rhs at h1 => rw [← mul_assoc, pow_two_mul_pow_invTwo hqm1, one_mul]
      conv_lhs at h1 =>
        rw [hpow, mul_assoc, ← mul_assoc ((2 : ZMod (q ^ (m + 1))) ^ (a + 1)),
            pow_two_mul_pow_invTwo hqm1, one_mul]
      exact h1
    · intro h
      have h1 := congrArg (fun w : ZMod (q ^ (m + 1)) => (invTwo (q ^ (m + 1))) ^ (a + k + 1) * w) h
      have hpow : (invTwo (q ^ (m + 1))) ^ (a + k + 1) =
          (invTwo (q ^ (m + 1))) ^ (a + 1) * (invTwo (q ^ (m + 1))) ^ k := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, mul_assoc, ← mul_assoc ((invTwo (q ^ (m + 1))) ^ k),
          pow_invTwo_mul_pow_two hqm1, one_mul] at h1
      change (invTwo (q ^ (m + 1))) ^ (a + 1) * (1 + (q : ZMod (q ^ (m + 1))) * (z.val : ZMod (q ^ (m + 1)))) =
        (invTwo (q ^ (m + 1))) ^ (a + k + 1) * (1 + (q : ZMod (q ^ (m + 1))) * (z'.val : ZMod (q ^ (m + 1))))
      rw [hpow]; exact h1
  rw [hstep]
  constructor
  · intro h
    -- Reduce modulo `q` to extract `ordTwo q ∣ k`
    have hdvdq : q ∣ q ^ (m + 1) := dvd_pow_self q (Nat.succ_ne_zero m)
    have hmodq := congrArg (ZMod.castHom hdvdq (ZMod q)) h
    simp only [map_mul, map_pow, map_add, map_one, map_natCast, map_ofNat,
      ZMod.natCast_self, zero_mul, add_zero, mul_one] at hmodq
    have hdvd : ordTwo q ∣ k := (pow_two_mod_q_eq_one_iff k).mp hmodq
    obtain ⟨r, hr⟩ := hdvd
    have hr' : k = r * ordTwo q := by rw [hr, mul_comm]
    refine ⟨r, hr', ?_⟩
    rw [hr'] at h
    -- Rewrite `2^{r * d} = 1 + q * tShift q r` in `ZMod (q^(m+1))`
    have ht_nat : (2 : ℕ) ^ (r * ordTwo q) = 1 + q * tShift q r := (q_mul_tShift_add_one q r).symm
    have h2eq : (2 : ZMod (q ^ (m + 1))) ^ (r * ordTwo q) =
        1 + (q : ZMod (q ^ (m + 1))) * (tShift q r : ZMod (q ^ (m + 1))) := by
      have := congrArg (fun n : ℕ => (n : ZMod (q ^ (m + 1)))) ht_nat
      simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_mul] using this
    have hqeq : (q : ZMod (q ^ (m + 1))) * ((tShift q r : ZMod (q ^ (m + 1))) +
        (2 : ZMod (q ^ (m + 1))) ^ (r * ordTwo q) * (z.val : ZMod (q ^ (m + 1)))) =
        (q : ZMod (q ^ (m + 1))) * (z'.val : ZMod (q ^ (m + 1))) := by
      have h1 : 1 + (q : ZMod (q ^ (m + 1))) * ((tShift q r : ZMod (q ^ (m + 1))) +
          (2 : ZMod (q ^ (m + 1))) ^ (r * ordTwo q) * (z.val : ZMod (q ^ (m + 1)))) =
          1 + (q : ZMod (q ^ (m + 1))) * (z'.val : ZMod (q ^ (m + 1))) := by
        calc 1 + (q : ZMod (q ^ (m + 1))) * ((tShift q r : ZMod (q ^ (m + 1))) +
              (2 : ZMod (q ^ (m + 1))) ^ (r * ordTwo q) * (z.val : ZMod (q ^ (m + 1))))
            = (1 + (q : ZMod (q ^ (m + 1))) * (tShift q r : ZMod (q ^ (m + 1)))) +
              (2 : ZMod (q ^ (m + 1))) ^ (r * ordTwo q) * ((q : ZMod (q ^ (m + 1))) * (z.val : ZMod (q ^ (m + 1)))) := by ring
          _ = (2 : ZMod (q ^ (m + 1))) ^ (r * ordTwo q) * (1 + (q : ZMod (q ^ (m + 1))) * (z.val : ZMod (q ^ (m + 1)))) := by
              rw [← h2eq]; ring
          _ = 1 + (q : ZMod (q ^ (m + 1))) * (z'.val : ZMod (q ^ (m + 1))) := h
      exact add_left_cancel h1
    -- Cancel factor `q` from `ZMod (q^(m+1))` to `ZMod (q^m)`
    set lhsNat : ℕ := tShift q r + 2 ^ (r * ordTwo q) * z.val
    have hnat : ((q * lhsNat : ℕ) : ZMod (q ^ (m + 1))) = ((q * z'.val : ℕ) : ZMod (q ^ (m + 1))) := by
      dsimp only [lhsNat]; push_cast; exact hqeq
    have hdiff : ((q * lhsNat : ℤ) - (q * z'.val : ℤ)) = ((q : ℤ) * ((lhsNat : ℤ) - (z'.val : ℤ))) := by ring
    have hdvd_int : ((q ^ (m + 1) : ℕ) : ℤ) ∣ ((q * lhsNat : ℕ) : ℤ) - ((q * z'.val : ℕ) : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rw [sub_eq_zero]; exact_mod_cast hnat
    have hdvd_qm : ((q ^ m : ℕ) : ℤ) ∣ (lhsNat : ℤ) - (z'.val : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul, hdiff, pow_succ', Nat.cast_mul] at hdvd_int
      exact (mul_dvd_mul_iff_left (by exact_mod_cast hq_pos.ne')).mp hdvd_int
    have hzm : ((lhsNat : ℤ) : ZMod (q ^ m)) = ((z'.val : ℤ) : ZMod (q ^ m)) :=
      sub_eq_zero.mp (by rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hdvd_qm)
    have hzm' : (lhsNat : ZMod (q ^ m)) = z' := by
      simpa [ZMod.natCast_zmod_val] using hzm
    rw [← hzm']
    dsimp only [lhsNat]; push_cast; rw [ZMod.natCast_zmod_val]; ring
  · rintro ⟨r, rfl, hz'⟩
    set lhsNat : ℕ := tShift q r + 2 ^ (r * ordTwo q) * z.val
    have hzm : (lhsNat : ZMod (q ^ m)) = (z'.val : ZMod (q ^ m)) := by
      rw [ZMod.natCast_zmod_val, hz']
      dsimp only [lhsNat]; push_cast; rw [ZMod.natCast_zmod_val]; ring
    have hdvd_qm : ((q ^ m : ℕ) : ℤ) ∣ (lhsNat : ℤ) - (z'.val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hzm, sub_self]
    have hdvd_qm1 : ((q ^ (m + 1) : ℕ) : ℤ) ∣ (q : ℤ) * ((lhsNat : ℤ) - (z'.val : ℤ)) := by
      rw [pow_succ', Nat.cast_mul]
      exact mul_dvd_mul_left (q : ℤ) hdvd_qm
    have hqeq : (q : ZMod (q ^ (m + 1))) * (lhsNat : ZMod (q ^ (m + 1))) =
        (q : ZMod (q ^ (m + 1))) * (z'.val : ZMod (q ^ (m + 1))) := by
      have h0 : (((q : ℤ) * ((lhsNat : ℤ) - (z'.val : ℤ)) : ℤ) : ZMod (q ^ (m + 1))) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd ((q : ℤ) * ((lhsNat : ℤ) - (z'.val : ℤ))) (q ^ (m + 1))).mpr hdvd_qm1
      rw [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at h0
      exact sub_eq_zero.mp (by rw [← mul_sub]; exact h0)
    have ht_nat : (2 : ℕ) ^ (r * ordTwo q) = 1 + q * tShift q r := (q_mul_tShift_add_one q r).symm
    have h2eq : (2 : ZMod (q ^ (m + 1))) ^ (r * ordTwo q) =
        1 + (q : ZMod (q ^ (m + 1))) * (tShift q r : ZMod (q ^ (m + 1))) := by
      have := congrArg (fun n : ℕ => (n : ZMod (q ^ (m + 1)))) ht_nat
      simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_mul] using this
    calc (2 : ZMod (q ^ (m + 1))) ^ (r * ordTwo q) * (1 + (q : ZMod (q ^ (m + 1))) * (z.val : ZMod (q ^ (m + 1))))
        = (2 : ZMod (q ^ (m + 1))) ^ (r * ordTwo q) +
          (q : ZMod (q ^ (m + 1))) * ((2 : ZMod (q ^ (m + 1))) ^ (r * ordTwo q) * (z.val : ZMod (q ^ (m + 1)))) := by ring
      _ = (1 + (q : ZMod (q ^ (m + 1))) * (tShift q r : ZMod (q ^ (m + 1)))) +
          (q : ZMod (q ^ (m + 1))) * ((2 : ZMod (q ^ (m + 1))) ^ (r * ordTwo q) * (z.val : ZMod (q ^ (m + 1)))) := by
            rw [h2eq]
      _ = 1 + (q : ZMod (q ^ (m + 1))) * (lhsNat : ZMod (q ^ (m + 1))) := by
            dsimp only [lhsNat]; push_cast; ring
      _ = 1 + (q : ZMod (q ^ (m + 1))) * (z'.val : ZMod (q ^ (m + 1))) := by rw [hqeq]

/-- Inner product of two shifted pushforwards `∑ x, P_a(x) P_{a+k}(x)`. -/
lemma sum_stepPushBiased_mul {q : ℕ} [NeZero q] (hq : Odd q) (ρ : ℝ)
    (m a k : ℕ) :
    (∑ x : ZMod (q ^ (m + 1)), stepPushBiased q ρ m a x * stepPushBiased q ρ m (a + k) x) =
      if ordTwo q ∣ k then
        ((q : ℝ) ^ m)⁻¹ * syrAffineCorr q ρ m (k / ordTwo q)
      else 0 := by
  have hd_pos : 0 < ordTwo q := ordTwo_pos hq
  have hqm_ne : (q : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hq.pos.ne')
  -- Expand as double sum over `(z, z')`
  have hexp : (∑ x : ZMod (q ^ (m + 1)), stepPushBiased q ρ m a x * stepPushBiased q ρ m (a + k) x) =
      ∑ z : ZMod (q ^ m), ∑ z' : ZMod (q ^ m),
        if syrStepMap q m ⟨a + 1, Nat.succ_pos a⟩ z = syrStepMap q m ⟨a + k + 1, Nat.succ_pos _⟩ z' then
          syrDistBiased q ρ m z * syrDistBiased q ρ m z'
        else 0 := by
    unfold stepPushBiased
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [Finset.sum_eq_single (syrStepMap q m ⟨a + 1, Nat.succ_pos a⟩ z)]
    · by_cases h : syrStepMap q m ⟨a + 1, Nat.succ_pos a⟩ z =
          syrStepMap q m ⟨a + k + 1, Nat.succ_pos _⟩ z'
      · rw [ite_eq_left rfl, ite_eq_left h.symm, ite_eq_left h]
      · rw [ite_eq_left rfl, ite_eq_right (Ne.symm h), mul_zero, ite_eq_right h]
    · intro x _ hne
      rw [ite_eq_right (Ne.symm hne), zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hexp]
  by_cases hdvd : ordTwo q ∣ k
  · rw [ite_eq_left hdvd]
    set r := k / ordTwo q
    have hr : k = r * ordTwo q := (Nat.div_mul_cancel hdvd).symm
    have hinner : ∀ z : ZMod (q ^ m),
        (∑ z' : ZMod (q ^ m),
          if syrStepMap q m ⟨a + 1, Nat.succ_pos a⟩ z = syrStepMap q m ⟨a + k + 1, Nat.succ_pos _⟩ z' then
            syrDistBiased q ρ m z * syrDistBiased q ρ m z'
          else 0) =
        syrDistBiased q ρ m z *
          syrDistBiased q ρ m ((2 : ZMod (q ^ m)) ^ (r * ordTwo q) * z + (tShift q r : ZMod (q ^ m))) := by
      intro z
      rw [Finset.sum_eq_single ((2 : ZMod (q ^ m)) ^ (r * ordTwo q) * z + (tShift q r : ZMod (q ^ m)))]
      · rw [ite_eq_left ((syrStepMap_eq_iff_shift hq m a k z _).mpr ⟨r, hr, rfl⟩)]
      · intro z' _ hne
        refine ite_eq_right fun heq => hne ?_
        obtain ⟨r', hr', hz'⟩ := (syrStepMap_eq_iff_shift hq m a k z z').mp heq
        have hrr : r' = r := Nat.eq_of_mul_eq_mul_right hd_pos (hr'.symm.trans hr)
        rwa [hrr] at hz'
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    simp_rw [hinner]
    unfold syrAffineCorr
    field_simp [hqm_ne]
  · rw [ite_eq_right hdvd]
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun z' _ => ?_
    refine ite_eq_right fun heq => hdvd ?_
    obtain ⟨r, hr, _⟩ := (syrStepMap_eq_iff_shift hq m a k z z').mp heq
    exact ⟨r, by rw [hr, mul_comm]⟩

/-- Geometric double-sum weight at fixed lag `k`: `∑' a, geomBiased ρ a * geomBiased ρ (a + k) = (ρ / (2 - ρ)) * (1 - ρ)^k`. -/
lemma tsum_geomBiased_shift {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (k : ℕ) :
    Summable (fun a : ℕ => geomBiased ρ a * geomBiased ρ (a + k)) ∧
    ∑' a : ℕ, geomBiased ρ a * geomBiased ρ (a + k) = (ρ / (2 - ρ)) * (1 - ρ) ^ k := by
  have hrew : (fun a : ℕ => geomBiased ρ a * geomBiased ρ (a + k)) =
      fun a => (ρ ^ 2 * (1 - ρ) ^ k) * ((1 - ρ) ^ 2) ^ a := by
    ext a; unfold geomBiased; rw [pow_add, ← pow_mul, mul_comm 2 a, pow_mul, pow_two]; ring
  rw [hrew]
  have hnn : 0 ≤ (1 - ρ) ^ 2 := sq_nonneg _
  have hlt : (1 - ρ) ^ 2 < 1 := by nlinarith
  have hs := (summable_geometric_of_lt_one hnn hlt).mul_left (ρ ^ 2 * (1 - ρ) ^ k)
  refine ⟨hs, ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hnn hlt]
  have hden : 1 - (1 - ρ) ^ 2 = ρ * (2 - ρ) := by ring
  have hρne : ρ ≠ 0 := hρ0.ne'
  have h2ρne : 2 - ρ ≠ 0 := by linarith
  rw [hden]
  field_simp [hρne, h2ρne]

lemma syrAffineCorr_le_syrL2Sq {q : ℕ} [NeZero q] (hq : Odd q) (ρ : ℝ)
    (m r : ℕ) :
    syrAffineCorr q ρ m r ≤ syrL2Sq q ρ m := by
  unfold syrAffineCorr syrL2Sq
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set T : ZMod (q ^ m) → ZMod (q ^ m) :=
    fun z => (2 : ZMod (q ^ m)) ^ (r * ordTwo q) * z + (tShift q r : ZMod (q ^ m))
  have hT_bij : Function.Bijective T := by
    have hinv : ∀ z : ZMod (q ^ m),
        (invTwo (q ^ m)) ^ (r * ordTwo q) * (T z - (tShift q r : ZMod (q ^ m))) = z := by
      intro z; dsimp only [T]; rw [add_sub_cancel_right, ← mul_assoc, pow_invTwo_mul_pow_two hq.pow, one_mul]
    have hinj : Function.Injective T := fun z₁ z₂ h => by
      have := congrArg (fun w => (invTwo (q ^ m)) ^ (r * ordTwo q) * (w - (tShift q r : ZMod (q ^ m)))) h
      rwa [hinv, hinv] at this
    exact (Finite.injective_iff_bijective).mp hinj
  have hsumT : ∑ z : ZMod (q ^ m), (syrDistBiased q ρ m (T z)) ^ 2 =
      ∑ z : ZMod (q ^ m), (syrDistBiased q ρ m z) ^ 2 :=
    Fintype.sum_bijective T hT_bij _ _ (fun _ => rfl)
  have h2ab : ∀ z : ZMod (q ^ m),
      2 * (syrDistBiased q ρ m z * syrDistBiased q ρ m (T z)) ≤
        (syrDistBiased q ρ m z) ^ 2 + (syrDistBiased q ρ m (T z)) ^ 2 := fun z => by
    nlinarith [sq_nonneg (syrDistBiased q ρ m z - syrDistBiased q ρ m (T z))]
  have hsum := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => h2ab z
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hsumT] at hsum
  linarith

/-- **Part 1, Lemma 2 (`lemma_syrL2Sq_cyclic_recurrence`):**
Exact all-odd-`q` spatial self-convolution recurrence for `syrL2Sq`:
`K_{m+1} = α K_m + α ∑'_{r ≥ 0} 2 (1 - ρ)^{(r + 1) d} J_m(r + 1)` where `α = q ρ / (2 - ρ)`. -/
theorem lemma_syrL2Sq_cyclic_recurrence {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ) :
    Summable (fun r : ℕ => 2 * (1 - ρ) ^ ((r + 1) * ordTwo q) * syrAffineCorr q ρ m (r + 1)) ∧
    syrL2Sq q ρ (m + 1) =
      ((q : ℝ) * ρ / (2 - ρ)) * syrL2Sq q ρ m +
        ((q : ℝ) * ρ / (2 - ρ)) *
          ∑' r : ℕ, 2 * (1 - ρ) ^ ((r + 1) * ordTwo q) * syrAffineCorr q ρ m (r + 1) := by
  have hd_pos : 0 < ordTwo q := ordTwo_pos hq
  have h1ρ0 : 0 < 1 - ρ := by linarith
  have h1ρ1 : 1 - ρ < 1 := by linarith
  -- Summability of the RHS series
  have hs_geom_d : Summable (fun r : ℕ => ((1 - ρ) ^ ordTwo q) ^ r) :=
    summable_geometric_of_lt_one (pow_nonneg h1ρ0.le _) (pow_lt_one₀ h1ρ0.le h1ρ1 hd_pos.ne')
  have hs_rhs : Summable (fun r : ℕ => 2 * (1 - ρ) ^ ((r + 1) * ordTwo q) * syrAffineCorr q ρ m (r + 1)) := by
    refine Summable.of_nonneg_of_le
      (fun r => mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg h1ρ0.le _))
        (syrAffineCorr_nonneg q hρ0 hρ1 m (r + 1)))
      (fun r => ?_)
      (hs_geom_d.mul_left (2 * (1 - ρ) ^ ordTwo q * syrL2Sq q ρ m))
    have hpow : (1 - ρ) ^ ((r + 1) * ordTwo q) = (1 - ρ) ^ ordTwo q * ((1 - ρ) ^ ordTwo q) ^ r := by
      rw [add_mul, one_mul, pow_add, mul_comm r (ordTwo q), pow_mul, mul_comm]
    rw [hpow]
    have hle := syrAffineCorr_le_syrL2Sq hq ρ m (r + 1)
    have hc : 0 ≤ 2 * (1 - ρ) ^ ordTwo q * ((1 - ρ) ^ ordTwo q) ^ r := by positivity
    calc 2 * ((1 - ρ) ^ ordTwo q * ((1 - ρ) ^ ordTwo q) ^ r) * syrAffineCorr q ρ m (r + 1)
        = (2 * (1 - ρ) ^ ordTwo q * ((1 - ρ) ^ ordTwo q) ^ r) * syrAffineCorr q ρ m (r + 1) := by ring
      _ ≤ (2 * (1 - ρ) ^ ordTwo q * ((1 - ρ) ^ ordTwo q) ^ r) * syrL2Sq q ρ m :=
          mul_le_mul_of_nonneg_left hle hc
      _ = 2 * (1 - ρ) ^ ordTwo q * syrL2Sq q ρ m * ((1 - ρ) ^ ordTwo q) ^ r := by ring
  refine ⟨hs_rhs, ?_⟩
  -- Expand `syrL2Sq q ρ (m + 1)` via Tonelli on `ℕ × ℕ`
  set S : ℕ × ℕ → ℝ := fun p =>
    geomBiased ρ p.1 * geomBiased ρ p.2 *
      ∑ x : ZMod (q ^ (m + 1)), stepPushBiased q ρ m p.1 x * stepPushBiased q ρ m p.2 x
  have hinner_le : ∀ a b : ℕ,
      (∑ x : ZMod (q ^ (m + 1)), stepPushBiased q ρ m a x * stepPushBiased q ρ m b x) ≤
        ((q : ℝ) ^ m)⁻¹ * syrL2Sq q ρ m := by
    intro a b
    by_cases hle : a ≤ b
    · obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, (Nat.add_sub_cancel' hle).symm⟩
      rw [sum_stepPushBiased_mul hq ρ m a k]
      split_ifs
      · exact mul_le_mul_of_nonneg_left (syrAffineCorr_le_syrL2Sq hq ρ m _) (by positivity)
      · exact mul_nonneg (by positivity) (syrL2Sq_nonneg q ρ m)
    · have hle' : b ≤ a := by omega
      obtain ⟨k, rfl⟩ : ∃ k, a = b + k := ⟨a - b, (Nat.add_sub_cancel' hle').symm⟩
      have hcomm : (∑ x : ZMod (q ^ (m + 1)), stepPushBiased q ρ m (b + k) x * stepPushBiased q ρ m b x) =
          ∑ x : ZMod (q ^ (m + 1)), stepPushBiased q ρ m b x * stepPushBiased q ρ m (b + k) x :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hcomm, sum_stepPushBiased_mul hq ρ m b k]
      split_ifs
      · exact mul_le_mul_of_nonneg_left (syrAffineCorr_le_syrL2Sq hq ρ m _) (by positivity)
      · exact mul_nonneg (by positivity) (syrL2Sq_nonneg q ρ m)
  have hS_nonneg : ∀ p : ℕ × ℕ, 0 ≤ S p := fun p =>
    mul_nonneg (mul_nonneg (geomBiased_nonneg hρ0 hρ1 p.1) (geomBiased_nonneg hρ0 hρ1 p.2))
      (Finset.sum_nonneg fun x _ =>
        mul_nonneg (stepPushBiased_nonneg q hρ0 hρ1 m p.1 x) (stepPushBiased_nonneg q hρ0 hρ1 m p.2 x))
  have hs_gprod : Summable (fun p : ℕ × ℕ => geomBiased ρ p.1 * geomBiased ρ p.2) :=
    Summable.mul_of_nonneg (summable_geomBiased hρ0 hρ1) (summable_geomBiased hρ0 hρ1)
      (geomBiased_nonneg hρ0 hρ1) (geomBiased_nonneg hρ0 hρ1)
  have hs_S : Summable S :=
    Summable.of_nonneg_of_le hS_nonneg
      (fun p => mul_le_mul_of_nonneg_left (hinner_le p.1 p.2)
        (mul_nonneg (geomBiased_nonneg hρ0 hρ1 p.1) (geomBiased_nonneg hρ0 hρ1 p.2)))
      (hs_gprod.mul_right _)
  have hsum_sq : (∑ x : ZMod (q ^ (m + 1)), (syrDistBiased q ρ (m + 1) x) ^ 2) = ∑' p : ℕ × ℕ, S p := by
    have hperx : ∀ x : ZMod (q ^ (m + 1)),
        (syrDistBiased q ρ (m + 1) x) ^ 2 =
          ∑' p : ℕ × ℕ, (geomBiased ρ p.1 * stepPushBiased q ρ m p.1 x) *
            (geomBiased ρ p.2 * stepPushBiased q ρ m p.2 x) := by
      intro x
      rw [syrDistBiased_succ_eq_tsum hq hρ0 hρ1 m x, sq]
      have hsx : Summable (fun a : ℕ => geomBiased ρ a * stepPushBiased q ρ m a x) :=
        Summable.of_nonneg_of_le
          (fun a => mul_nonneg (geomBiased_nonneg hρ0 hρ1 a) (stepPushBiased_nonneg q hρ0 hρ1 m a x))
          (fun a => mul_le_of_le_one_right (geomBiased_nonneg hρ0 hρ1 a) (stepPushBiased_le_one q hρ0 hρ1 m a x))
          (summable_geomBiased hρ0 hρ1)
      have hsx2 := Summable.mul_of_nonneg hsx hsx
        (fun a => mul_nonneg (geomBiased_nonneg hρ0 hρ1 a) (stepPushBiased_nonneg q hρ0 hρ1 m a x))
        (fun a => mul_nonneg (geomBiased_nonneg hρ0 hρ1 a) (stepPushBiased_nonneg q hρ0 hρ1 m a x))
      exact hsx.tsum_mul_tsum hsx hsx2
    simp_rw [hperx]
    have hswap := (Summable.tsum_finsetSum (s := (Finset.univ : Finset (ZMod (q ^ (m + 1)))))
      (fun x _ => by
        have hsx : Summable (fun a : ℕ => geomBiased ρ a * stepPushBiased q ρ m a x) :=
          Summable.of_nonneg_of_le
            (fun a => mul_nonneg (geomBiased_nonneg hρ0 hρ1 a) (stepPushBiased_nonneg q hρ0 hρ1 m a x))
            (fun a => mul_le_of_le_one_right (geomBiased_nonneg hρ0 hρ1 a) (stepPushBiased_le_one q hρ0 hρ1 m a x))
            (summable_geomBiased hρ0 hρ1)
        exact Summable.mul_of_nonneg hsx hsx
          (fun a => mul_nonneg (geomBiased_nonneg hρ0 hρ1 a) (stepPushBiased_nonneg q hρ0 hρ1 m a x))
          (fun a => mul_nonneg (geomBiased_nonneg hρ0 hρ1 a) (stepPushBiased_nonneg q hρ0 hρ1 m a x)))).symm
    rw [hswap]
    refine tsum_congr fun p => ?_
    dsimp only [S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  -- Partition `ℕ × ℕ` into diagonal `p.1 = p.2`, upper `p.1 < p.2`, and lower `p.2 < p.1`
  have hs_diag : Summable (fun p : ℕ × ℕ => if p.1 = p.2 then S p else 0) :=
    Summable.of_nonneg_of_le (fun p => by split_ifs; exact hS_nonneg p; exact le_rfl)
      (fun p => by split_ifs; exact le_rfl; exact hS_nonneg p) hs_S
  have hs_upper : Summable (fun p : ℕ × ℕ => if p.1 < p.2 then S p else 0) :=
    Summable.of_nonneg_of_le (fun p => by split_ifs; exact hS_nonneg p; exact le_rfl)
      (fun p => by split_ifs; exact le_rfl; exact hS_nonneg p) hs_S
  have hs_lower : Summable (fun p : ℕ × ℕ => if p.2 < p.1 then S p else 0) :=
    Summable.of_nonneg_of_le (fun p => by split_ifs; exact hS_nonneg p; exact le_rfl)
      (fun p => by split_ifs; exact le_rfl; exact hS_nonneg p) hs_S
  have hpart : S = fun p => (if p.1 = p.2 then S p else 0) +
      ((if p.1 < p.2 then S p else 0) + (if p.2 < p.1 then S p else 0)) := by
    ext ⟨a, b⟩
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hne : a ≠ b := hlt.ne
      have hnot : ¬ b < a := hlt.asymm
      simp [hne, hlt, hnot]
    · simp
    · have hne : a ≠ b := hgt.ne'
      have hnot : ¬ a < b := hgt.asymm
      simp [hne, hgt, hnot]
  have hS_split : ∑' p : ℕ × ℕ, S p =
      (∑' p : ℕ × ℕ, if p.1 = p.2 then S p else 0) +
      ((∑' p : ℕ × ℕ, if p.1 < p.2 then S p else 0) +
       (∑' p : ℕ × ℕ, if p.2 < p.1 then S p else 0)) := by
    conv_lhs => rw [hpart]
    rw [hs_diag.tsum_add (hs_upper.add hs_lower), hs_upper.tsum_add hs_lower]
  -- Evaluate diagonal sum
  have hdiag_val : (∑' p : ℕ × ℕ, if p.1 = p.2 then S p else 0) =
      (ρ / (2 - ρ)) * ((q : ℝ) ^ m)⁻¹ * syrL2Sq q ρ m := by
    rw [hs_diag.tsum_prod]
    have hinner : ∀ a : ℕ, (∑' b : ℕ, if a = b then S (a, b) else 0) = S (a, a) := fun a => by
      rw [tsum_eq_single a]
      · simp
      · intro b hb; simp [hb.symm]
    simp_rw [hinner]
    have hSa : ∀ a : ℕ, S (a, a) =
        (geomBiased ρ a * geomBiased ρ (a + 0)) * (((q : ℝ) ^ m)⁻¹ * syrL2Sq q ρ m) := by
      intro a
      dsimp only [S]
      have h0 : a + 0 = a := Nat.add_zero a
      have hsp := sum_stepPushBiased_mul hq ρ m a 0
      rw [h0] at hsp ⊢
      rw [hsp, ite_eq_left (dvd_zero _), Nat.zero_div, syrAffineCorr_zero]
    simp_rw [hSa, tsum_mul_right, (tsum_geomBiased_shift hρ0 hρ1 0).2, pow_zero, mul_one]
    ring
  -- Symmetry: lower = upper
  have hlower_eq_upper : (∑' p : ℕ × ℕ, if p.2 < p.1 then S p else 0) =
      ∑' p : ℕ × ℕ, if p.1 < p.2 then S p else 0 := by
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
    refine tsum_congr fun ⟨a, b⟩ => ?_
    have hScomm : S (b, a) = S (a, b) := by
      dsimp only [S]
      rw [mul_comm (geomBiased ρ b) (geomBiased ρ a)]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    change (if a < b then S (b, a) else 0) = if a < b then S (a, b) else 0
    by_cases h : a < b <;> simp [h, hScomm]
  -- Evaluate upper sum
  have hupper_val : (∑' p : ℕ × ℕ, if p.1 < p.2 then S p else 0) =
      (ρ / (2 - ρ)) * ((q : ℝ) ^ m)⁻¹ *
        ∑' r : ℕ, (1 - ρ) ^ ((r + 1) * ordTwo q) * syrAffineCorr q ρ m (r + 1) := by
    let g : ℕ × ℕ → ℝ := fun p => S (p.1, p.1 + p.2 + 1)
    have htsum_eq : (∑' p : ℕ × ℕ, if p.1 < p.2 then S p else 0) = ∑' p : ℕ × ℕ, g p := by
      rw [hs_upper.tsum_prod]
      have hrow : ∀ a : ℕ, (∑' b : ℕ, if a < b then S (a, b) else 0) = ∑' k : ℕ, S (a, a + k + 1) := by
        intro a
        refine tsum_eq_tsum_of_ne_zero_bij (fun k => a + k.1 + 1) ?_ ?_ ?_
        · intro k₁ k₂ h; dsimp only at h; apply Subtype.ext; omega
        · intro b hb
          simp only [Function.mem_support, ne_eq] at hb
          have hlt : a < b := by
            by_contra hnot; exact hb (ite_eq_right hnot)
          have hmem : b - a - 1 ∈ Function.support (fun k : ℕ => S (a, a + k + 1)) := by
            simp only [Function.mem_support, ne_eq]
            have hba : a + (b - a - 1) + 1 = b := by omega
            rw [hba]
            intro h0; exact hb (by rw [ite_eq_left hlt]; exact h0)
          exact ⟨⟨b - a - 1, hmem⟩, by dsimp; omega⟩
        · intro k; simp [show a < a + k.1 + 1 by omega]
      simp_rw [hrow]
      have hsg : Summable g := by
        have hinj : Function.Injective (fun p : ℕ × ℕ => (p.1, p.1 + p.2 + 1)) := by
          rintro ⟨a₁, k₁⟩ ⟨a₂, k₂⟩ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1 (by omega)
        have hcomp : g = (fun q : ℕ × ℕ => if q.1 < q.2 then S q else 0) ∘
            (fun p : ℕ × ℕ => (p.1, p.1 + p.2 + 1)) := by
          ext ⟨a, k⟩; dsimp only [g, Function.comp_apply]; rw [ite_eq_left (by omega)]
        rw [hcomp]
        exact hs_upper.comp_injective hinj
      exact hsg.tsum_prod.symm
    rw [htsum_eq]
    have hsg : Summable g := by
      have hinj : Function.Injective (fun p : ℕ × ℕ => (p.1, p.1 + p.2 + 1)) := by
        rintro ⟨a₁, k₁⟩ ⟨a₂, k₂⟩ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (by omega)
      have hcomp : g = (fun q : ℕ × ℕ => if q.1 < q.2 then S q else 0) ∘
          (fun p : ℕ × ℕ => (p.1, p.1 + p.2 + 1)) := by
        ext ⟨a, k⟩; dsimp only [g, Function.comp_apply]; rw [ite_eq_left (by omega)]
      rw [hcomp]
      exact hs_upper.comp_injective hinj
    have hsg_swap : Summable (fun p : ℕ × ℕ => g (p.2, p.1)) :=
      (Equiv.prodComm ℕ ℕ).summable_iff.mpr hsg
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
    change ∑' p : ℕ × ℕ, g (p.2, p.1) = _
    rw [hsg_swap.tsum_prod]
    have hcol : ∀ k : ℕ, (∑' a : ℕ, g (a, k)) =
        if ordTwo q ∣ (k + 1) then
          (ρ / (2 - ρ)) * ((q : ℝ) ^ m)⁻¹ *
            ((1 - ρ) ^ (k + 1) * syrAffineCorr q ρ m ((k + 1) / ordTwo q))
        else 0 := by
      intro k
      have hg_eq : ∀ a : ℕ, g (a, k) =
          (geomBiased ρ a * geomBiased ρ (a + (k + 1))) *
            (if ordTwo q ∣ (k + 1) then ((q : ℝ) ^ m)⁻¹ * syrAffineCorr q ρ m ((k + 1) / ordTwo q) else 0) := by
        intro a
        dsimp only [g, S]
        rw [show a + k + 1 = a + (k + 1) by omega, sum_stepPushBiased_mul hq ρ m a (k + 1)]
      simp_rw [hg_eq, tsum_mul_right, (tsum_geomBiased_shift hρ0 hρ1 (k + 1)).2]
      split_ifs <;> ring
    have hcol_tsum : (∑' k : ℕ, ∑' a : ℕ, g (a, k)) =
        ∑' k : ℕ, if ordTwo q ∣ (k + 1) then
          (ρ / (2 - ρ)) * ((q : ℝ) ^ m)⁻¹ *
            ((1 - ρ) ^ (k + 1) * syrAffineCorr q ρ m ((k + 1) / ordTwo q))
        else 0 := tsum_congr hcol
    rw [hcol_tsum]
    -- Reindex `k` with `ordTwo q ∣ k + 1` via `r ↦ (r + 1) * ordTwo q - 1`
    let f : ℕ → ℝ := fun k =>
      if ordTwo q ∣ (k + 1) then
        (ρ / (2 - ρ)) * ((q : ℝ) ^ m)⁻¹ *
          ((1 - ρ) ^ (k + 1) * syrAffineCorr q ρ m ((k + 1) / ordTwo q))
      else 0
    let φ : ℕ → ℕ := fun r => (r + 1) * ordTwo q - 1
    have hφ_inj : Function.Injective φ := by
      intro r₁ r₂ h
      dsimp only [φ] at h
      have h1 : 1 ≤ (r₁ + 1) * ordTwo q := Nat.mul_pos (Nat.succ_pos r₁) hd_pos
      have h2 : 1 ≤ (r₂ + 1) * ordTwo q := Nat.mul_pos (Nat.succ_pos r₂) hd_pos
      have hmul : (r₁ + 1) * ordTwo q = (r₂ + 1) * ordTwo q := by omega
      have := Nat.eq_of_mul_eq_mul_right hd_pos hmul
      omega
    have htsum_phi : ∑' k : ℕ, f k = ∑' r : ℕ, f (φ r) := by
      refine tsum_eq_tsum_of_ne_zero_bij (fun r => φ r.1) ?_ ?_ ?_
      · intro r₁ r₂ h; exact Subtype.ext (hφ_inj h)
      · intro k hk
        have hdvd : ordTwo q ∣ (k + 1) := by
          by_contra hnot
          exact hk (by dsimp only [f]; rw [ite_eq_right hnot])
        obtain ⟨r, hr⟩ := hdvd
        have hr_pos : 1 ≤ r := by
          rcases Nat.eq_zero_or_pos r with rfl | hpos
          · rw [mul_zero] at hr; omega
          · exact hpos
        have hφ_eq : φ (r - 1) = k := by
          dsimp only [φ]
          rw [Nat.sub_add_cancel hr_pos, mul_comm, ← hr]
          exact Nat.add_sub_cancel k 1
        have hmem : r - 1 ∈ Function.support (fun t : ℕ => f (φ t)) := by
          simp only [Function.mem_support]; rw [hφ_eq]; exact hk
        exact ⟨⟨r - 1, hmem⟩, hφ_eq⟩
      · intro r; rfl
    change ∑' k : ℕ, f k = _
    rw [htsum_phi]
    have hfφ : ∀ r : ℕ, f (φ r) =
        ((ρ / (2 - ρ)) * ((q : ℝ) ^ m)⁻¹) *
          ((1 - ρ) ^ ((r + 1) * ordTwo q) * syrAffineCorr q ρ m (r + 1)) := by
      intro r
      dsimp only [f, φ]
      have hge : 1 ≤ (r + 1) * ordTwo q := Nat.mul_pos (Nat.succ_pos r) hd_pos
      rw [Nat.sub_add_cancel hge, ite_eq_left (dvd_mul_left _ _), Nat.mul_div_cancel _ hd_pos]
    simp_rw [hfφ, tsum_mul_left]
  -- Assemble `syrL2Sq q ρ (m + 1)`
  have hqm_ne : (q : ℝ) ^ m ≠ 0 := by positivity
  have h2sum : (∑' r : ℕ, 2 * (1 - ρ) ^ ((r + 1) * ordTwo q) * syrAffineCorr q ρ m (r + 1)) =
      2 * ∑' r : ℕ, (1 - ρ) ^ ((r + 1) * ordTwo q) * syrAffineCorr q ρ m (r + 1) := by
    rw [← tsum_mul_left]; refine tsum_congr fun r => by ring
  conv_lhs => unfold syrL2Sq
  rw [hsum_sq, hS_split, hlower_eq_upper, hdiag_val, hupper_val, h2sum, pow_succ']
  field_simp [hqm_ne]
  ring

/-- **Part 1, Lemma 2b (`lemma_syrL2Sq_exact_diagonal_lower_bound`):**
Unconditional 1-step and `m`-step diagonal lower bounds `α * K_m ≤ K_{m+1}` and `α^m ≤ K_m`. -/
theorem lemma_syrL2Sq_exact_diagonal_lower_bound {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ) :
    ((q : ℝ) * ρ / (2 - ρ)) * syrL2Sq q ρ m ≤ syrL2Sq q ρ (m + 1) ∧
    ((q : ℝ) * ρ / (2 - ρ)) ^ m ≤ syrL2Sq q ρ m := by
  have h1step : ∀ n : ℕ, ((q : ℝ) * ρ / (2 - ρ)) * syrL2Sq q ρ n ≤ syrL2Sq q ρ (n + 1) := by
    intro n
    obtain ⟨_, hrec⟩ := lemma_syrL2Sq_cyclic_recurrence hq hq3 hρ0 hρ1 n
    have hα : 0 ≤ (q : ℝ) * ρ / (2 - ρ) := div_nonneg (mul_nonneg (by positivity) hρ0.le) (by linarith)
    have hts : 0 ≤ ∑' r : ℕ, 2 * (1 - ρ) ^ ((r + 1) * ordTwo q) * syrAffineCorr q ρ n (r + 1) :=
      tsum_nonneg fun r => mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith) _))
        (syrAffineCorr_nonneg q hρ0 hρ1 n (r + 1))
    linarith [mul_nonneg hα hts]
  refine ⟨h1step m, ?_⟩
  induction m with
  | zero => rw [pow_zero, syrL2Sq_zero q hρ0 hρ1]
  | succ m ih =>
    have hα : 0 ≤ (q : ℝ) * ρ / (2 - ρ) := div_nonneg (mul_nonneg (by positivity) hρ0.le) (by linarith)
    calc ((q : ℝ) * ρ / (2 - ρ)) ^ (m + 1)
        = ((q : ℝ) * ρ / (2 - ρ)) * ((q : ℝ) * ρ / (2 - ρ)) ^ m := pow_succ' _ m
      _ ≤ ((q : ℝ) * ρ / (2 - ρ)) * syrL2Sq q ρ m := mul_le_mul_of_nonneg_left ih hα
      _ ≤ syrL2Sq q ρ (m + 1) := h1step m

/-! ### Section 1.3: Unconditional All-Odd-`q ≥ 3` Non-`L^2` Theorems (Subcritical & Exact Critical Boundary) -/

/-- **Part 1, Headline Theorem 1 (`theorem_biased_non_L2_strict_subcritical`):**
For EVERY odd `q ≥ 3` and EVERY `ρ ∈ (2 / (q + 1), 1)`, `syrL2Sq q ρ m → +∞` exponentially. -/
theorem theorem_biased_non_L2_strict_subcritical {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ_lo : 2 / ((q : ℝ) + 1) < ρ) (hρ1 : ρ < 1) :
    Tendsto (fun m => syrL2Sq q ρ m) atTop atTop := by
  have hq_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hρ0 : 0 < ρ := lt_trans (div_pos (by norm_num) hq_pos) hρ_lo
  have h2ρ : 0 < 2 - ρ := by linarith
  have hα_gt : 1 < (q : ℝ) * ρ / (2 - ρ) := by
    rw [one_lt_div h2ρ]
    have hmul : 2 < ρ * ((q : ℝ) + 1) := (div_lt_iff₀ hq_pos).mp hρ_lo
    linarith
  exact tendsto_atTop_mono
    (fun m => (lemma_syrL2Sq_exact_diagonal_lower_bound hq hq3 hρ0 hρ1 m).2)
    (tendsto_pow_atTop_atTop_of_one_lt hα_gt)

/-- Universal odd-`q` LTE congruence: `q ^ (k + 1) ∣ 2 ^ (q ^ k * ordTwo q) - 1` for all `k : ℕ`,
and hence `q ^ k ∣ tShift q (q ^ k)`. Works for EVERY odd `q ≥ 3` (prime, prime power, or composite!). -/
lemma odd_q_lte_pow_two_ordTwo {q : ℕ} (hq : Odd q) (k : ℕ) :
    q ^ (k + 1) ∣ 2 ^ (q ^ k * ordTwo q) - 1 := by
  induction k with
  | zero =>
    rw [zero_add, pow_one, pow_zero, one_mul]
    simpa using q_dvd_two_pow_mul_ordTwo_sub_one q 1
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    have hge : 1 ≤ 2 ^ (q ^ k * ordTwo q) := Nat.one_le_two_pow
    have hbase : 2 ^ (q ^ k * ordTwo q) = 1 + c * q ^ (k + 1) := by
      have h1 := Nat.sub_add_cancel hge
      rw [hc] at h1; linarith
    have hstep : 2 ^ (q ^ (k + 1) * ordTwo q) = (1 + c * q ^ (k + 1)) ^ q := by
      rw [← hbase, ← pow_mul]
      congr 1; rw [pow_succ]; ring
    -- Expand `(1 + c * q^(k+1))^q` via binomial theorem
    have hbin : (1 + c * q ^ (k + 1)) ^ q =
        1 + ∑ j ∈ Finset.Ico 1 (q + 1), (q.choose j) * (c * q ^ (k + 1)) ^ j := by
      rw [add_comm, add_pow, Finset.sum_range_succ']
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.sub_zero, one_mul]
      rw [add_comm]
      congr 1
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
      · intro i₁ _ i₂ _ h; omega
      · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _; simp [mul_comm]
    have hge' : 1 ≤ 2 ^ (q ^ (k + 1) * ordTwo q) := Nat.one_le_two_pow
    have hsub : 2 ^ (q ^ (k + 1) * ordTwo q) - 1 =
        ∑ j ∈ Finset.Ico 1 (q + 1), (q.choose j) * (c * q ^ (k + 1)) ^ j := by
      rw [hstep, hbin, Nat.add_sub_cancel_left]
    rw [hsub]
    refine Finset.dvd_sum fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have hpow_mul : (c * q ^ (k + 1)) ^ j = c ^ j * q ^ ((k + 1) * j) := by
      rw [mul_pow, ← pow_mul]
    rw [hpow_mul]
    by_cases hj1 : j = 1
    · subst hj1
      rw [Nat.choose_one_right, mul_one, pow_one]
      have hrew : q * (c * q ^ (k + 1)) = q ^ (k + 1 + 1) * c := by rw [pow_succ']; ring
      rw [hrew]; exact dvd_mul_right _ _
    · by_cases hj2 : j = 2
      · subst hj2
        -- Since `q` is odd, `q ∣ q.choose 2`
        obtain ⟨t, ht⟩ := hq
        have hch2 : q.choose 2 = q * t := by
          rw [Nat.choose_two_right, ht]
          have : (2 * t + 1) * (2 * t + 1 - 1) / 2 = (2 * t + 1) * t := by
            rw [Nat.add_sub_cancel, show (2 * t + 1) * (2 * t) = 2 * ((2 * t + 1) * t) by ring,
                Nat.mul_div_cancel_left _ (by decide)]
          exact this
        rw [hch2]
        have hexp : k + 1 + 1 ≤ 1 + (k + 1) * 2 := by omega
        have hdvd1 : q ^ (k + 1 + 1) ∣ q ^ (1 + (k + 1) * 2) := Nat.pow_dvd_pow q hexp
        have hrew : q * t * (c ^ 2 * q ^ ((k + 1) * 2)) = q ^ (1 + (k + 1) * 2) * (t * c ^ 2) := by
          rw [pow_add, pow_one]; ring
        rw [hrew]
        exact dvd_mul_of_dvd_left hdvd1 _
      · have hj3 : 3 ≤ j := by omega
        have hexp : k + 1 + 1 ≤ (k + 1) * j := by nlinarith
        have hdvd1 : q ^ (k + 1 + 1) ∣ q ^ ((k + 1) * j) := Nat.pow_dvd_pow q hexp
        have hrew : q.choose j * (c ^ j * q ^ ((k + 1) * j)) =
            q ^ ((k + 1) * j) * (q.choose j * c ^ j) := by ring
        rw [hrew]
        exact dvd_mul_of_dvd_left hdvd1 _

lemma q_pow_dvd_tShift_q_pow {q : ℕ} (hq : Odd q) (k : ℕ) :
    q ^ k ∣ tShift q (q ^ k) := by
  have hdvd := odd_q_lte_pow_two_ordTwo hq k
  have hmul : q * tShift q (q ^ k) = 2 ^ (q ^ k * ordTwo q) - 1 :=
    Nat.mul_div_cancel' (q_dvd_two_pow_mul_ordTwo_sub_one q (q ^ k))
  rw [← hmul, pow_succ'] at hdvd
  exact (Nat.mul_dvd_mul_iff_left hq.pos).mp hdvd

/-- Exact finitary orthogonal-projection lower bound at `r = q^k`:
for EVERY `m ≥ k`, `2 * K_k - K_m ≤ J_m(q^k)`. Zero `L^2(ℤ_q)` measure theory required! -/
lemma syrAffineCorr_q_pow_ge_two_mul_sub {q : ℕ} [NeZero q] (hq : Odd q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {k m : ℕ} (hkm : k ≤ m) :
    2 * syrL2Sq q ρ k - syrL2Sq q ρ m ≤ syrAffineCorr q ρ m (q ^ k) := by
  set T : ZMod (q ^ m) → ZMod (q ^ m) :=
    fun z => (2 : ZMod (q ^ m)) ^ (q ^ k * ordTwo q) * z + (tShift q (q ^ k) : ZMod (q ^ m))
  have hT_bij : Function.Bijective T := by
    have hinv : ∀ z : ZMod (q ^ m),
        (invTwo (q ^ m)) ^ (q ^ k * ordTwo q) * (T z - (tShift q (q ^ k) : ZMod (q ^ m))) = z := by
      intro z; dsimp only [T]; rw [add_sub_cancel_right, ← mul_assoc, pow_invTwo_mul_pow_two hq.pow, one_mul]
    have hinj : Function.Injective T := fun z₁ z₂ h => by
      have := congrArg (fun w => (invTwo (q ^ m)) ^ (q ^ k * ordTwo q) * (w - (tShift q (q ^ k) : ZMod (q ^ m)))) h
      rwa [hinv, hinv] at this
    exact (Finite.injective_iff_bijective).mp hinj
  -- Key congruence: `T` fixes EVERY mod-`q^k` projection!
  have hproj_T : ∀ z : ZMod (q ^ m), projHom q hkm (T z) = projHom q hkm z := by
    intro z
    dsimp only [T]
    rw [map_add, map_mul, map_pow, map_ofNat, map_natCast]
    have ht0 : (tShift q (q ^ k) : ZMod (q ^ k)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (q_pow_dvd_tShift_q_pow hq k)
    have h2_1 : (2 : ZMod (q ^ k)) ^ (q ^ k * ordTwo q) = 1 := by
      have hnat := q_mul_tShift_add_one q (q ^ k)
      have hc := congrArg (fun n : ℕ => (n : ZMod (q ^ k))) hnat
      push_cast at hc
      rw [ht0, mul_zero, add_zero] at hc
      exact hc.symm
    rw [ht0, h2_1, one_mul, add_zero]
  -- Define normalized functions `h(z) = q^m p_m(z)` and lifted `g(z) = q^k p_k(proj_k z)`
  let h : ZMod (q ^ m) → ℝ := fun z => (q : ℝ) ^ m * syrDistBiased q ρ m z
  let g : ZMod (q ^ m) → ℝ := fun z => (q : ℝ) ^ k * syrDistBiased q ρ k (projHom q hkm z)
  let e : ZMod (q ^ m) → ℝ := fun z => h z - g z
  have hqm_pos : (0 : ℝ) < (q : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hq.pos) m
  have hqm_ne : (q : ℝ) ^ m ≠ 0 := hqm_pos.ne'
  have hqmk_ne : (q : ℝ) ^ (m - k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.pos.ne')
  have hqk_ne : (q : ℝ) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.pos.ne')
  have hg_T : ∀ z, g (T z) = g z := fun z => by dsimp only [g]; rw [hproj_T z]
  -- Inner product identities (normalized by `q^{-m}`)
  have h_hh : ((q : ℝ) ^ m)⁻¹ * ∑ z : ZMod (q ^ m), (h z) ^ 2 = syrL2Sq q ρ m := by
    unfold syrL2Sq; dsimp only [h]
    simp_rw [mul_pow, ← Finset.mul_sum]; field_simp [hqm_ne]
  have h_gg : ((q : ℝ) ^ m)⁻¹ * ∑ z : ZMod (q ^ m), (g z) ^ 2 = syrL2Sq q ρ k := by
    unfold syrL2Sq; dsimp only [g]
    have hfib : (∑ z : ZMod (q ^ m), ((q : ℝ) ^ k * syrDistBiased q ρ k (projHom q hkm z)) ^ 2) =
        ∑ y : ZMod (q ^ k),
          ∑ z ∈ Finset.univ.filter (fun z : ZMod (q ^ m) => projHom q hkm z = y),
            ((q : ℝ) ^ k * syrDistBiased q ρ k (projHom q hkm z)) ^ 2 :=
      (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
    rw [hfib]
    have hper : ∀ y : ZMod (q ^ k),
        (∑ z ∈ Finset.univ.filter (fun z : ZMod (q ^ m) => projHom q hkm z = y),
          ((q : ℝ) ^ k * syrDistBiased q ρ k (projHom q hkm z)) ^ 2) =
        (q : ℝ) ^ (m - k) * ((q : ℝ) ^ k * syrDistBiased q ρ k y) ^ 2 := by
      intro y
      have hcon : ∀ z ∈ Finset.univ.filter (fun z : ZMod (q ^ m) => projHom q hkm z = y),
          ((q : ℝ) ^ k * syrDistBiased q ρ k (projHom q hkm z)) ^ 2 =
          ((q : ℝ) ^ k * syrDistBiased q ρ k y) ^ 2 := fun z hz => by
        rw [(Finset.mem_filter.mp hz).2]
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul,
          card_projHom_fiber hkm y, Nat.cast_pow]
    simp_rw [hper, ← Finset.mul_sum, mul_pow, ← Finset.mul_sum]
    have hpow : (q : ℝ) ^ m = (q : ℝ) ^ (m - k) * (q : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkm]
    rw [hpow]; field_simp [hqmk_ne, hqk_ne]
  have h_hg : ((q : ℝ) ^ m)⁻¹ * ∑ z : ZMod (q ^ m), h z * g z = syrL2Sq q ρ k := by
    unfold syrL2Sq; dsimp only [h, g]
    have hfib : (∑ z : ZMod (q ^ m), (q : ℝ) ^ m * syrDistBiased q ρ m z *
          ((q : ℝ) ^ k * syrDistBiased q ρ k (projHom q hkm z))) =
        ∑ y : ZMod (q ^ k),
          ∑ z ∈ Finset.univ.filter (fun z : ZMod (q ^ m) => projHom q hkm z = y),
            (q : ℝ) ^ m * syrDistBiased q ρ m z * ((q : ℝ) ^ k * syrDistBiased q ρ k (projHom q hkm z)) :=
      (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
    rw [hfib]
    have hper : ∀ y : ZMod (q ^ k),
        (∑ z ∈ Finset.univ.filter (fun z : ZMod (q ^ m) => projHom q hkm z = y),
          (q : ℝ) ^ m * syrDistBiased q ρ m z * ((q : ℝ) ^ k * syrDistBiased q ρ k (projHom q hkm z))) =
        (q : ℝ) ^ m * (q : ℝ) ^ k * (syrDistBiased q ρ k y) ^ 2 := by
      intro y
      have hcon : ∀ z ∈ Finset.univ.filter (fun z : ZMod (q ^ m) => projHom q hkm z = y),
          (q : ℝ) ^ m * syrDistBiased q ρ m z * ((q : ℝ) ^ k * syrDistBiased q ρ k (projHom q hkm z)) =
          ((q : ℝ) ^ m * (q : ℝ) ^ k * syrDistBiased q ρ k y) * syrDistBiased q ρ m z := fun z hz => by
        rw [(Finset.mem_filter.mp hz).2]; ring
      rw [Finset.sum_congr rfl hcon, ← Finset.mul_sum, Finset.sum_filter,
          sum_fiber_syrDistBiased hq hρ0 hρ1 hkm y]
      ring
    simp_rw [hper, ← Finset.mul_sum]
    field_simp [hqm_ne]
  have h_hTh : ((q : ℝ) ^ m)⁻¹ * ∑ z : ZMod (q ^ m), h z * h (T z) = syrAffineCorr q ρ m (q ^ k) := by
    unfold syrAffineCorr; dsimp only [h, T]
    have hrew : ∀ z : ZMod (q ^ m),
        (q : ℝ) ^ m * syrDistBiased q ρ m z *
          ((q : ℝ) ^ m * syrDistBiased q ρ m ((2 : ZMod (q ^ m)) ^ (q ^ k * ordTwo q) * z + (tShift q (q ^ k) : ZMod (q ^ m)))) =
        ((q : ℝ) ^ m) ^ 2 * (syrDistBiased q ρ m z *
          syrDistBiased q ρ m ((2 : ZMod (q ^ m)) ^ (q ^ k * ordTwo q) * z + (tShift q (q ^ k) : ZMod (q ^ m)))) :=
      fun _ => by ring
    simp_rw [hrew, ← Finset.mul_sum]
    field_simp [hqm_ne]
  -- Orthogonality `⟨g, e⟩ = 0` and `⟨g, e ∘ T⟩ = 0`, plus `‖e‖₂² = K_m - K_k`
  have h_ge : ∑ z : ZMod (q ^ m), g z * e z = 0 := by
    have h1 : ∑ z : ZMod (q ^ m), g z * e z =
        (∑ z : ZMod (q ^ m), h z * g z) - ∑ z : ZMod (q ^ m), (g z) ^ 2 := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun z _ => by dsimp only [e]; ring
    rw [h1]
    have h2 : ∑ z : ZMod (q ^ m), h z * g z = (q : ℝ) ^ m * syrL2Sq q ρ k := by
      rw [← h_hg]; field_simp [hqm_ne]
    have h3 : ∑ z : ZMod (q ^ m), (g z) ^ 2 = (q : ℝ) ^ m * syrL2Sq q ρ k := by
      rw [← h_gg]; field_simp [hqm_ne]
    linarith
  have h_geT : ∑ z : ZMod (q ^ m), g z * e (T z) = 0 := by
    have h1 : (∑ z : ZMod (q ^ m), g z * e (T z)) = ∑ z : ZMod (q ^ m), g (T z) * e (T z) :=
      Finset.sum_congr rfl fun z _ => by rw [hg_T z]
    have h2 : (∑ z : ZMod (q ^ m), g (T z) * e (T z)) = ∑ w : ZMod (q ^ m), g w * e w :=
      Fintype.sum_bijective T hT_bij (fun z => g (T z) * e (T z)) (fun w => g w * e w) (fun _ => rfl)
    rw [h1, h2, h_ge]
  have h_ee : ((q : ℝ) ^ m)⁻¹ * ∑ z : ZMod (q ^ m), (e z) ^ 2 = syrL2Sq q ρ m - syrL2Sq q ρ k := by
    have hexp : ∑ z : ZMod (q ^ m), (e z) ^ 2 =
        (∑ z : ZMod (q ^ m), (h z) ^ 2) - 2 * (∑ z : ZMod (q ^ m), h z * g z) +
          ∑ z : ZMod (q ^ m), (g z) ^ 2 := by
      have : ∀ z, (e z) ^ 2 = (h z) ^ 2 - 2 * (h z * g z) + (g z) ^ 2 := fun z => by dsimp only [e]; ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, mul_add, mul_sub]
    have h2 : ((q : ℝ) ^ m)⁻¹ * (2 * ∑ z : ZMod (q ^ m), h z * g z) = 2 * syrL2Sq q ρ k := by
      rw [← mul_assoc, mul_comm ((q : ℝ) ^ m)⁻¹ 2, mul_assoc, h_hg]
    rw [h_hh, h2, h_gg]; ring
  have h_eTeT : ∑ z : ZMod (q ^ m), (e (T z)) ^ 2 = ∑ z : ZMod (q ^ m), (e z) ^ 2 :=
    Fintype.sum_bijective T hT_bij _ _ (fun _ => rfl)
  -- Expand `h z * h (T z) = (g z + e z) * (g z + e (T z))`
  have hdecomp : ∑ z : ZMod (q ^ m), h z * h (T z) =
      (∑ z : ZMod (q ^ m), (g z) ^ 2) + ∑ z : ZMod (q ^ m), e z * e (T z) := by
    have hpt : ∀ z, h z * h (T z) = (g z) ^ 2 + g z * e z + g z * e (T z) + e z * e (T z) := by
      intro z
      have h1 : h z = g z + e z := by dsimp only [e]; ring
      have h2 : h (T z) = g z + e (T z) := by rw [← hg_T z]; dsimp only [e]; ring
      rw [h1, h2]; ring
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [h_ge, h_geT]; ring
  -- Bound `∑ e z * e (T z) ≥ - ∑ (e z)^2` via `2 a b ≥ -(a^2 + b^2)`
  have hcs : -(∑ z : ZMod (q ^ m), (e z) ^ 2) ≤ ∑ z : ZMod (q ^ m), e z * e (T z) := by
    have hpt : ∀ z : ZMod (q ^ m), -((e z) ^ 2 + (e (T z)) ^ 2) ≤ 2 * (e z * e (T z)) := fun z => by
      nlinarith [sq_nonneg (e z + e (T z))]
    have hs := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hpt z
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, h_eTeT, ← Finset.mul_sum] at hs
    linarith
  have hfin : ((q : ℝ) ^ m)⁻¹ * ∑ z : ZMod (q ^ m), (g z) ^ 2 -
      ((q : ℝ) ^ m)⁻¹ * ∑ z : ZMod (q ^ m), (e z) ^ 2 ≤
      ((q : ℝ) ^ m)⁻¹ * ∑ z : ZMod (q ^ m), h z * h (T z) := by
    rw [hdecomp, mul_add]
    have hmul := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hqm_pos.le)
    linarith
  rw [h_gg, h_ee, h_hTh] at hfin
  linarith

/-- **Part 1, Headline Theorem 2 (`theorem_biased_non_L2_critical_boundary`):**
For EVERY odd integer `q ≥ 3` (prime, prime power, or composite, including Collatz `q = 3, ρ = 1/2`),
at the EXACT critical boundary `ρ = 2 / (q + 1)` (`s = (q + 1)/2`, `α = 1`),
`Tendsto (fun m => syrL2Sq q (2 / (q + 1)) m) atTop atTop`. -/
theorem theorem_biased_non_L2_critical_boundary {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q) :
    Tendsto (fun m => syrL2Sq q (2 / ((q : ℝ) + 1)) m) atTop atTop := by
  set ρ : ℝ := 2 / ((q : ℝ) + 1)
  have hq3r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hρ0 : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ1 : ρ < 1 := by
    dsimp only [ρ]; rw [div_lt_one (by linarith)]; linarith
  have hα_eq : (q : ℝ) * ρ / (2 - ρ) = 1 := by
    dsimp only [ρ]
    have hqne : (q : ℝ) ≠ 0 := by linarith
    have h1 : (q : ℝ) + 1 ≠ 0 := by linarith
    have h2 : 2 - 2 / ((q : ℝ) + 1) ≠ 0 := by
      have : 2 - 2 / ((q : ℝ) + 1) = 2 * (q : ℝ) / ((q : ℝ) + 1) := by field_simp [h1]; ring
      rw [this]; positivity
    field_simp [hqne, h1, h2]; ring
  have hmono : Monotone (fun m => syrL2Sq q ρ m) :=
    monotone_nat_of_le_succ fun m => lemma_syrL2Sq_mono hq hρ0 hρ1 m
  -- Suppose for contradiction that `syrL2Sq q ρ` does NOT tend to `+∞`; since monotone, it is bounded!
  rw [tendsto_atTop_atTop]
  by_contra hnot
  push Not at hnot
  obtain ⟨M, hM_inf⟩ := hnot
  have hbdd : ∀ m : ℕ, syrL2Sq q ρ m ≤ M := by
    intro m
    obtain ⟨n, hmn, hlt⟩ := hM_inf m
    exact (hmono hmn).trans hlt.le
  -- Let `L = sSup (range (syrL2Sq q ρ))`
  let S : Set ℝ := Set.range (fun m => syrL2Sq q ρ m)
  have hS_ne : S.Nonempty := ⟨syrL2Sq q ρ 0, 0, rfl⟩
  have hS_bdd : BddAbove S := ⟨M, by rintro _ ⟨m, rfl⟩; exact hbdd m⟩
  set L : ℝ := sSup S
  -- Pick `k` with `L - 1/2 < syrL2Sq q ρ k`
  have hk_ex : ∃ k : ℕ, L - 1 / 2 < syrL2Sq q ρ k := by
    have hlt : L - 1 / 2 < L := by linarith
    obtain ⟨y, ⟨k, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hS_ne hlt
    exact ⟨k, hy⟩
  obtain ⟨k, hk⟩ := hk_ex
  have hle_L : ∀ m : ℕ, syrL2Sq q ρ m ≤ L := fun m => le_csSup hS_bdd ⟨m, rfl⟩
  have hqk_pos : 1 ≤ q ^ k := Nat.one_le_pow k q hq.pos
  -- For every `m ≥ k`, the `r = q^k` term forces a uniform strictly positive increment `δ > 0`!
  set δ : ℝ := (1 - ρ) ^ (q ^ k * ordTwo q)
  have hδ_pos : 0 < δ := pow_pos (by linarith) _
  have hstep : ∀ m : ℕ, k ≤ m → syrL2Sq q ρ m + δ ≤ syrL2Sq q ρ (m + 1) := by
    intro m hkm
    obtain ⟨hs_rhs, hrec⟩ := lemma_syrL2Sq_cyclic_recurrence hq hq3 hρ0 hρ1 m
    rw [hα_eq, one_mul, one_mul] at hrec
    have hJ_ge : (1 : ℝ) / 2 ≤ syrAffineCorr q ρ m (q ^ k) := by
      have h1 := syrAffineCorr_q_pow_ge_two_mul_sub hq hρ0 hρ1 hkm
      have hKk1 : 1 ≤ syrL2Sq q ρ k := one_le_syrL2Sq hq hρ0 hρ1 k
      have hKmL : syrL2Sq q ρ m ≤ L := hle_L m
      linarith
    have hterm_le : 2 * (1 - ρ) ^ (((q ^ k - 1) + 1) * ordTwo q) * syrAffineCorr q ρ m ((q ^ k - 1) + 1) ≤
        ∑' r : ℕ, 2 * (1 - ρ) ^ ((r + 1) * ordTwo q) * syrAffineCorr q ρ m (r + 1) :=
      hs_rhs.le_tsum (q ^ k - 1) fun r _ =>
        mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith) _))
          (syrAffineCorr_nonneg q hρ0 hρ1 m (r + 1))
    rw [Nat.sub_add_cancel hqk_pos] at hterm_le
    have hδ_le : δ ≤ 2 * (1 - ρ) ^ (q ^ k * ordTwo q) * syrAffineCorr q ρ m (q ^ k) := by
      dsimp only [δ]; nlinarith
    linarith
  -- Induct `N` steps from `k` to contradict `syrL2Sq q ρ (k + N) ≤ L`
  have hlin : ∀ N : ℕ, syrL2Sq q ρ k + (N : ℝ) * δ ≤ syrL2Sq q ρ (k + N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have h1 := hstep (k + N) (Nat.le_add_right k N)
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
      have : k + (N + 1) = (k + N) + 1 := by omega
      rw [this]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((L - syrL2Sq q ρ k) / δ)
  have h1 := hlin N
  have h2 := hle_L (k + N)
  have h3 : L - syrL2Sq q ρ k < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN
  linarith

/-- **Part 1, Headline Theorem 3 (`theorem_biased_non_L2_all_subcritical_and_critical`):**
Unified non-`L^2` theorem: for EVERY odd integer `q ≥ 3` and EVERY `ρ ∈ [2 / (q + 1), 1)`,
`μ_q^{(ρ)} ∉ L^2(ℤ_q)` (`Tendsto (syrL2Sq q ρ) atTop atTop`). -/
theorem theorem_biased_non_L2_all_subcritical_and_critical {q : ℕ} [NeZero q]
    (hq : Odd q) (hq3 : 3 ≤ q) {ρ : ℝ} (hρ_lo : 2 / ((q : ℝ) + 1) ≤ ρ) (hρ1 : ρ < 1) :
    Tendsto (fun m => syrL2Sq q ρ m) atTop atTop := by
  rcases eq_or_lt_of_le hρ_lo with rfl | hlt
  · exact theorem_biased_non_L2_critical_boundary hq hq3
  · exact theorem_biased_non_L2_strict_subcritical hq hq3 hlt hρ1

/-! ### Section 1.4: Shared-Prefix Cauchy–Schwarz Lower Bound & Exponential Raw-`SFC` Disproof -/

/-- Normalized fixed-sum distribution `ν̃_{r, A}` on `ZMod (q^N)`. -/
noncomputable def fixedSumNormDist (q r A N : ℕ) [NeZero q] (y : ZMod (q ^ N)) : ℝ :=
  (((fixedSumBlock r A).filter (fun u => wordResidue q (q ^ N) u = y)).card : ℝ) /
    ((fixedSumBlock r A).card : ℝ)

/-- Unnormalized (raw biased) fixed-sum distribution `ν_{r, A}` on `ZMod (q^N)`. -/
noncomputable def fixedSumRawDist (q : ℕ) [NeZero q] (ρ : ℝ) (r A N : ℕ) (y : ZMod (q ^ N)) : ℝ :=
  ∑ u ∈ fixedSumBlock r A, if wordResidue q (q ^ N) u = y then wBiased ρ u else 0

/-- Rescaled `L^2` squared norm `‖ν̃_{r, A}‖_{L^2(Z/q^N Z)}^2`. -/
noncomputable def fixedSumNormL2Sq (q r A N : ℕ) [NeZero q] : ℝ :=
  (q : ℝ) ^ N * ∑ y : ZMod (q ^ N), (fixedSumNormDist q r A N y) ^ 2

/-- Rescaled `L^2` squared norm `‖ν_{r, A}‖_{L^2(Z/q^N Z)}^2` (raw biased `SFC` quantity). -/
noncomputable def fixedSumRawL2Sq (q : ℕ) [NeZero q] (ρ : ℝ) (r A N : ℕ) : ℝ :=
  (q : ℝ) ^ N * ∑ y : ZMod (q ^ N), (fixedSumRawDist q ρ r A N y) ^ 2

/-- Binary Syracuse word-count entropy `H(x) = x log x - (x - 1) log (x - 1)` for `x > 1`. -/
noncomputable def syrEnt (x : ℝ) : ℝ :=
  x * Real.log x - (x - 1) * Real.log (x - 1)

/-- Geometric KL divergence `D_KL(Geom(ρ) ‖ Geom(ρ_*)) = log(ρ/ρ_*) + (1/ρ - 1) log((1-ρ)/(1-ρ_*))`. -/
noncomputable def geomKL (ρ ρstar : ℝ) : ℝ :=
  Real.log (ρ / ρstar) + (1 / ρ - 1) * Real.log ((1 - ρ) / (1 - ρstar))

lemma fixedSumRawDist_eq_mul_card {q : ℕ} [NeZero q] (ρ : ℝ) (r A N : ℕ) (y : ZMod (q ^ N)) :
    fixedSumRawDist q ρ r A N y =
      (ρ ^ r * (1 - ρ) ^ (A - r)) *
        (((fixedSumBlock r A).filter (fun u => wordResidue q (q ^ N) u = y)).card : ℝ) := by
  unfold fixedSumRawDist
  rw [← Finset.sum_filter]
  have hconst : ∀ u ∈ (fixedSumBlock r A).filter (fun u => wordResidue q (q ^ N) u = y),
      wBiased ρ u = ρ ^ r * (1 - ρ) ^ (A - r) := by
    intro u hu
    have hS : wordTotalSum u = A := mem_fixedSumBlock.mp (Finset.mem_filter.mp hu).1
    unfold wBiased; rw [hS]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma fixedSumRawL2Sq_mono_level {q : ℕ} [NeZero q] (hq : Odd q) (ρ : ℝ) (r A : ℕ)
    {M N : ℕ} (hMN : M ≤ N) :
    fixedSumRawL2Sq q ρ r A M ≤ fixedSumRawL2Sq q ρ r A N := by
  unfold fixedSumRawL2Sq
  have hproj_sum : ∀ y : ZMod (q ^ M),
      fixedSumRawDist q ρ r A M y =
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (q ^ N) => projHom q hMN x = y),
          fixedSumRawDist q ρ r A N x := by
    intro y
    unfold fixedSumRawDist
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hcast : projHom q hMN (wordResidue q (q ^ N) u) = wordResidue q (q ^ M) u :=
      castHom_wordResidue (Nat.pow_dvd_pow q hMN) hq.pow hq.pow u
    by_cases h : wordResidue q (q ^ M) u = y
    · rw [ite_eq_left h]
      symm
      rw [Finset.sum_eq_single (wordResidue q (q ^ N) u)]
      · rw [ite_eq_left rfl]
      · intro x _ hne; exact ite_eq_right (Ne.symm hne)
      · intro hnot
        exfalso; apply hnot
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hcast.trans h⟩
    · rw [ite_eq_right h]
      symm
      refine Finset.sum_eq_zero fun x hx => ?_
      refine ite_eq_right fun heq => h ?_
      rw [← hcast, heq, (Finset.mem_filter.mp hx).2]
  have hfiber : ∀ y : ZMod (q ^ M),
      (fixedSumRawDist q ρ r A M y) ^ 2 ≤
        (q : ℝ) ^ (N - M) *
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (q ^ N) => projHom q hMN x = y),
            (fixedSumRawDist q ρ r A N x) ^ 2 := by
    intro y
    rw [hproj_sum y]
    have hcard : ((Finset.univ.filter (fun x : ZMod (q ^ N) => projHom q hMN x = y)).card : ℝ) =
        (q : ℝ) ^ (N - M) := by
      rw [card_projHom_fiber hMN y, Nat.cast_pow]
    rw [← hcard]
    exact sq_sum_le_card_mul_sum_sq_local _ _
  calc (q : ℝ) ^ M * ∑ y : ZMod (q ^ M), (fixedSumRawDist q ρ r A M y) ^ 2
      ≤ (q : ℝ) ^ M * ∑ y : ZMod (q ^ M),
          ((q : ℝ) ^ (N - M) *
            ∑ x ∈ Finset.univ.filter (fun x : ZMod (q ^ N) => projHom q hMN x = y),
              (fixedSumRawDist q ρ r A N x) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hfiber y) (by positivity)
    _ = (q : ℝ) ^ N * ∑ y : ZMod (q ^ M),
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (q ^ N) => projHom q hMN x = y),
            (fixedSumRawDist q ρ r A N x) ^ 2 := by
        rw [← Finset.mul_sum, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hMN]
    _ = (q : ℝ) ^ N * ∑ x : ZMod (q ^ N), (fixedSumRawDist q ρ r A N x) ^ 2 := by
        congr 1
        exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

/-- Exact shared-prefix collision bijection on `ZMod (q^r)`:
for fixed prefix `u₁ : Fin j → ℕ+`, `wordResidue q (q^r) (append u₁ u₂) = wordResidue q (q^r) (append u₁ u₂')`
iff `wordResidue q (q^(r - j)) u₂ = wordResidue q (q^(r - j)) u₂'`. -/
lemma wordResidue_append_eq_iff {q j k : ℕ} [NeZero q] (hq : Odd q)
    (u₁ : Fin j → ℕ+) (u₂ u₂' : Fin k → ℕ+) :
    wordResidue q (q ^ (j + k)) (Fin.append u₁ u₂) = wordResidue q (q ^ (j + k)) (Fin.append u₁ u₂') ↔
      wordResidue q (q ^ k) u₂ = wordResidue q (q ^ k) u₂' := by
  have hqjk : Odd (q ^ (j + k)) := hq.pow
  have hqk : Odd (q ^ k) := hq.pow
  rw [wordResidue_append hqjk, wordResidue_append hqjk]
  constructor
  · intro h
    have h1 := add_left_cancel h
    have h2 := congrArg (fun w : ZMod (q ^ (j + k)) => (2 : ZMod (q ^ (j + k))) ^ wordTotalSum u₁ * w) h1
    have hsimp : ∀ v : Fin k → ℕ+,
        (2 : ZMod (q ^ (j + k))) ^ wordTotalSum u₁ *
          ((q : ZMod (q ^ (j + k))) ^ j * (invTwo (q ^ (j + k))) ^ wordTotalSum u₁ * wordResidue q (q ^ (j + k)) v) =
        (q : ZMod (q ^ (j + k))) ^ j * wordResidue q (q ^ (j + k)) v := by
      intro v
      calc (2 : ZMod (q ^ (j + k))) ^ wordTotalSum u₁ *
            ((q : ZMod (q ^ (j + k))) ^ j * (invTwo (q ^ (j + k))) ^ wordTotalSum u₁ * wordResidue q (q ^ (j + k)) v)
          = ((2 : ZMod (q ^ (j + k))) ^ wordTotalSum u₁ * (invTwo (q ^ (j + k))) ^ wordTotalSum u₁) *
              ((q : ZMod (q ^ (j + k))) ^ j * wordResidue q (q ^ (j + k)) v) := by ring
        _ = (q : ZMod (q ^ (j + k))) ^ j * wordResidue q (q ^ (j + k)) v := by
            rw [pow_two_mul_pow_invTwo hqjk, one_mul]
    rw [hsimp u₂, hsimp u₂'] at h2
    -- Cancel `q^j` from `ZMod (q^(j + k))` to `ZMod (q^k)`
    set a := (wordResidue q (q ^ (j + k)) u₂).val
    set b := (wordResidue q (q ^ (j + k)) u₂').val
    have hab : ((((q : ℤ) ^ j * ((a : ℤ) - (b : ℤ))) : ℤ) : ZMod (q ^ (j + k))) = 0 := by
      rw [Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_sub, sub_eq_zero]
      exact h2
    have hdvd : ((q ^ (j + k) : ℕ) : ℤ) ∣ (q : ℤ) ^ j * ((a : ℤ) - (b : ℤ)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ((q : ℤ) ^ j * ((a : ℤ) - (b : ℤ))) (q ^ (j + k))).mp hab
    have hdvd_k : ((q ^ k : ℕ) : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
      rw [pow_add, Nat.cast_mul, Nat.cast_pow] at hdvd
      have hqj_ne : (q : ℤ) ^ j ≠ 0 := pow_ne_zero j (by exact_mod_cast hq.pos.ne')
      exact (mul_dvd_mul_iff_left hqj_ne).mp hdvd
    have hzk : (a : ZMod (q ^ k)) = (b : ZMod (q ^ k)) := by
      have h0 : ((((a : ℤ) - (b : ℤ)) : ℤ) : ZMod (q ^ k)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd ((a : ℤ) - (b : ℤ)) (q ^ k)).mpr hdvd_k
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h0
      exact sub_eq_zero.mp h0
    have hproj : ∀ v : Fin k → ℕ+, ((wordResidue q (q ^ (j + k)) v).val : ZMod (q ^ k)) = wordResidue q (q ^ k) v := by
      intro v
      have := castHom_wordResidue (q := q) (Nat.pow_dvd_pow q (Nat.le_add_left k j)) hqk hqjk v
      rw [← this, ← map_natCast (ZMod.castHom (Nat.pow_dvd_pow q (Nat.le_add_left k j)) (ZMod (q ^ k))),
          ZMod.natCast_zmod_val]
    rw [← hproj u₂, ← hproj u₂']; exact hzk
  · intro h
    congr 1
    have hproj : ∀ v : Fin k → ℕ+, ((wordResidue q (q ^ (j + k)) v).val : ZMod (q ^ k)) = wordResidue q (q ^ k) v := by
      intro v
      have := castHom_wordResidue (q := q) (Nat.pow_dvd_pow q (Nat.le_add_left k j)) hqk hqjk v
      rw [← this, ← map_natCast (ZMod.castHom (Nat.pow_dvd_pow q (Nat.le_add_left k j)) (ZMod (q ^ k))),
          ZMod.natCast_zmod_val]
    set a := (wordResidue q (q ^ (j + k)) u₂).val
    set b := (wordResidue q (q ^ (j + k)) u₂').val
    have hzk : (a : ZMod (q ^ k)) = (b : ZMod (q ^ k)) := by rw [hproj u₂, hproj u₂', h]
    have hdvd_k : ((q ^ k : ℕ) : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hzk, sub_self]
    have hdvd_jk : ((q ^ (j + k) : ℕ) : ℤ) ∣ (q : ℤ) ^ j * ((a : ℤ) - (b : ℤ)) := by
      rw [pow_add, Nat.cast_mul, Nat.cast_pow]; exact mul_dvd_mul_left _ hdvd_k
    have hqeq : (q : ZMod (q ^ (j + k))) ^ j * wordResidue q (q ^ (j + k)) u₂ =
        (q : ZMod (q ^ (j + k))) ^ j * wordResidue q (q ^ (j + k)) u₂' := by
      have h0 : ((((q : ℤ) ^ j * ((a : ℤ) - (b : ℤ))) : ℤ) : ZMod (q ^ (j + k))) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd ((q : ℤ) ^ j * ((a : ℤ) - (b : ℤ))) (q ^ (j + k))).mpr hdvd_jk
      rw [Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_sub] at h0
      exact sub_eq_zero.mp h0
    calc (q : ZMod (q ^ (j + k))) ^ j * (invTwo (q ^ (j + k))) ^ wordTotalSum u₁ * wordResidue q (q ^ (j + k)) u₂
        = (invTwo (q ^ (j + k))) ^ wordTotalSum u₁ *
            ((q : ZMod (q ^ (j + k))) ^ j * wordResidue q (q ^ (j + k)) u₂) := by ring
      _ = (invTwo (q ^ (j + k))) ^ wordTotalSum u₁ *
            ((q : ZMod (q ^ (j + k))) ^ j * wordResidue q (q ^ (j + k)) u₂') := by rw [hqeq]
      _ = _ := by ring

/-- **Part 1, Lemma 3 (`lemma_fixedSum_shared_prefix_lower_bound`):**
Exact unconditional shared-prefix Cauchy–Schwarz lower bound (Wave 252D Eq. (1.6)) for ALL odd `q ≥ 3`,
all `r ≥ 2`, `N ≥ r`, `1 ≤ j < r`, and `j ≤ A₁ ≤ A - (r - j)`. -/
theorem lemma_fixedSum_shared_prefix_lower_bound {q : ℕ} [NeZero q] (hq : Odd q)
    {ρ : ℝ} (_hρ0 : 0 < ρ) (_hρ1 : ρ < 1) {r A N j A₁ : ℕ}
    (hrN : r ≤ N) (hj1 : 1 ≤ j) (hjr : j < r) (hA1_lo : j ≤ A₁) (hA1_hi : A₁ + (r - j) ≤ A) :
    (q : ℝ) ^ j * (((A₁ - 1).choose (j - 1) : ℕ) : ℝ) *
        ((((A - A₁ - 1).choose (r - j - 1) : ℕ) : ℝ)) ^ 2 *
        (ρ ^ r * (1 - ρ) ^ (A - r)) ^ 2 ≤
      fixedSumRawL2Sq q ρ r A N := by
  refine le_trans ?_ (fixedSumRawL2Sq_mono_level hq ρ r A hrN)
  set k := r - j
  have hjk : j + k = r := by omega
  -- Rewrite `fixedSumRawL2Sq q ρ r A r` in terms of collision count `∑ y, (card fiber y)^2`
  have hlhs_eq : fixedSumRawL2Sq q ρ r A r =
      (q : ℝ) ^ r * (ρ ^ r * (1 - ρ) ^ (A - r)) ^ 2 *
        ∑ y : ZMod (q ^ r),
          (((fixedSumBlock r A).filter (fun u => wordResidue q (q ^ r) u = y)).card : ℝ) ^ 2 := by
    unfold fixedSumRawL2Sq
    simp_rw [fixedSumRawDist_eq_mul_card, mul_pow, ← Finset.mul_sum]
    ring
  rw [hlhs_eq]
  -- Collision count = `∑_{u, u' ∈ fixedSumBlock r A} 1_{Y_r(u) = Y_r(u')}`
  have hcoll_eq : (∑ y : ZMod (q ^ r),
        (((fixedSumBlock r A).filter (fun u => wordResidue q (q ^ r) u = y)).card : ℝ) ^ 2) =
      (((fixedSumBlock r A ×ˢ fixedSumBlock r A).filter
        (fun p => wordResidue q (q ^ r) p.1 = wordResidue q (q ^ r) p.2)).card : ℝ) := by
    have hnat : (∑ y : ZMod (q ^ r),
        ((fixedSumBlock r A).filter (fun u => wordResidue q (q ^ r) u = y)).card ^ 2) =
        ((fixedSumBlock r A ×ˢ fixedSumBlock r A).filter
          (fun p => wordResidue q (q ^ r) p.1 = wordResidue q (q ^ r) p.2)).card := by
      have hsq : ∀ y : ZMod (q ^ r),
          ((fixedSumBlock r A).filter (fun u => wordResidue q (q ^ r) u = y)).card ^ 2 =
          (((fixedSumBlock r A).filter (fun u => wordResidue q (q ^ r) u = y)) ×ˢ
            ((fixedSumBlock r A).filter (fun u => wordResidue q (q ^ r) u = y))).card := fun y => by
        rw [Finset.card_product, sq]
      simp_rw [hsq]
      rw [← Finset.card_biUnion]
      · congr 1
        ext ⟨u, u'⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_filter]
        constructor
        · rintro ⟨y, ⟨hu, hy⟩, ⟨hu', hy'⟩⟩
          exact ⟨⟨hu, hu'⟩, hy.trans hy'.symm⟩
        · rintro ⟨⟨hu, hu'⟩, heq⟩
          exact ⟨wordResidue q (q ^ r) u, ⟨hu, rfl⟩, ⟨hu', heq.symm⟩⟩
      · intro y₁ _ y₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        rintro ⟨u, u'⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
        exact hne (h1.1.2.symm.trans h2.1.2)
    exact_mod_cast hnat
  -- Inject shared-prefix colliding triples `(u₁, u₂, u₂')` into colliding pairs `(u, u')`
  let castW : (Fin (j + k) → ℕ+) → (Fin r → ℕ+) := fun w => w ∘ Fin.cast hjk.symm
  let triples := (fixedSumBlock j A₁) ×ˢ
    ((fixedSumBlock k (A - A₁) ×ˢ fixedSumBlock k (A - A₁)).filter
      (fun p => wordResidue q (q ^ k) p.1 = wordResidue q (q ^ k) p.2))
  have htriples_le : (triples.card : ℝ) ≤
      (((fixedSumBlock r A ×ˢ fixedSumBlock r A).filter
        (fun p => wordResidue q (q ^ r) p.1 = wordResidue q (q ^ r) p.2)).card : ℝ) := by
    have hnat : triples.card ≤
        ((fixedSumBlock r A ×ˢ fixedSumBlock r A).filter
          (fun p => wordResidue q (q ^ r) p.1 = wordResidue q (q ^ r) p.2)).card := by
      refine Finset.card_le_card_of_injOn
        (fun (t : (Fin j → ℕ+) × (Fin k → ℕ+) × (Fin k → ℕ+)) =>
          (castW (Fin.append t.1 t.2.1), castW (Fin.append t.1 t.2.2))) ?_ ?_
      · intro t ht
        rcases t with ⟨u₁, u₂, u₂'⟩
        simp only [Finset.mem_coe, triples, Finset.mem_product, Finset.mem_filter, mem_fixedSumBlock] at ht
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, mem_fixedSumBlock]
        have hS1 : wordTotalSum (castW (Fin.append u₁ u₂)) = A := by
          rw [wordTotalSum_cast hjk, wordTotalSum_append, ht.1, ht.2.1.1]; omega
        have hS2 : wordTotalSum (castW (Fin.append u₁ u₂')) = A := by
          rw [wordTotalSum_cast hjk, wordTotalSum_append, ht.1, ht.2.1.2]; omega
        refine ⟨⟨hS1, hS2⟩, ?_⟩
        rw [wordResidue_cast q (q ^ r) hjk, wordResidue_cast q (q ^ r) hjk]
        have heq_jk := (wordResidue_append_eq_iff hq u₁ u₂ u₂').mpr ht.2.2
        have hcast_eq : ∀ {N M : ℕ} (hNM : N = M) {v₁ v₂ : Fin (j + k) → ℕ+},
            wordResidue q N v₁ = wordResidue q N v₂ → wordResidue q M v₁ = wordResidue q M v₂ := by
          intro N M hNM _ _ hv; subst hNM; exact hv
        exact hcast_eq (congrArg (q ^ ·) hjk) heq_jk
      · intro t₁ _ t₂ _ h
        rcases t₁ with ⟨u₁, u₂, u₂'⟩
        rcases t₂ with ⟨v₁, v₂, v₂'⟩
        simp only [Prod.mk.injEq] at h
        have h1 : Fin.append u₁ u₂ = Fin.append v₁ v₂ := by
          ext i
          have := congrFun h.1 (Fin.cast hjk i)
          simpa [castW] using this
        have h2 : Fin.append u₁ u₂' = Fin.append v₁ v₂' := by
          ext i
          have := congrFun h.2 (Fin.cast hjk i)
          simpa [castW] using this
        have hu1 : u₁ = v₁ := funext fun i => by
          have := congrFun h1 (Fin.castAdd k i); simpa [Fin.append_left] using this
        have hu2 : u₂ = v₂ := funext fun i => by
          have := congrFun h1 (Fin.natAdd j i); simpa [Fin.append_right] using this
        have hu2' : u₂' = v₂' := funext fun i => by
          have := congrFun h2 (Fin.natAdd j i); simpa [Fin.append_right] using this
        subst hu1; subst hu2; subst hu2'; rfl
    exact_mod_cast hnat
  -- Lower-bound suffix collision count by Cauchy–Schwarz on `ZMod (q^k)`
  have hsuff_cs : ((((A - A₁ - 1).choose (k - 1) : ℕ) : ℝ)) ^ 2 ≤
      (q : ℝ) ^ k *
        (((fixedSumBlock k (A - A₁) ×ˢ fixedSumBlock k (A - A₁)).filter
          (fun p => wordResidue q (q ^ k) p.1 = wordResidue q (q ^ k) p.2)).card : ℝ) := by
    have hcoll_k : (((fixedSumBlock k (A - A₁) ×ˢ fixedSumBlock k (A - A₁)).filter
          (fun p => wordResidue q (q ^ k) p.1 = wordResidue q (q ^ k) p.2)).card : ℝ) =
        ∑ y : ZMod (q ^ k),
          (((fixedSumBlock k (A - A₁)).filter (fun u => wordResidue q (q ^ k) u = y)).card : ℝ) ^ 2 := by
      have hnat : ((fixedSumBlock k (A - A₁) ×ˢ fixedSumBlock k (A - A₁)).filter
            (fun p => wordResidue q (q ^ k) p.1 = wordResidue q (q ^ k) p.2)).card =
          ∑ y : ZMod (q ^ k),
            ((fixedSumBlock k (A - A₁)).filter (fun u => wordResidue q (q ^ k) u = y)).card ^ 2 := by
        have hsq : ∀ y : ZMod (q ^ k),
            ((fixedSumBlock k (A - A₁)).filter (fun u => wordResidue q (q ^ k) u = y)).card ^ 2 =
            (((fixedSumBlock k (A - A₁)).filter (fun u => wordResidue q (q ^ k) u = y)) ×ˢ
              ((fixedSumBlock k (A - A₁)).filter (fun u => wordResidue q (q ^ k) u = y))).card := fun y => by
          rw [Finset.card_product, sq]
        simp_rw [hsq]
        rw [← Finset.card_biUnion]
        · congr 1; ext ⟨u, u'⟩
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hu, hu'⟩, heq⟩; exact ⟨wordResidue q (q ^ k) u, ⟨hu, rfl⟩, ⟨hu', heq.symm⟩⟩
          · rintro ⟨y, ⟨hu, hy⟩, ⟨hu', hy'⟩⟩; exact ⟨⟨hu, hu'⟩, hy.trans hy'.symm⟩
        · intro y₁ _ y₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          rintro ⟨u, u'⟩ h1 h2
          simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
          exact hne (h1.1.2.symm.trans h2.1.2)
      exact_mod_cast hnat
    rw [hcoll_k]
    have hsum_cards : ∑ y : ZMod (q ^ k),
        (((fixedSumBlock k (A - A₁)).filter (fun u => wordResidue q (q ^ k) u = y)).card : ℝ) =
        (((A - A₁ - 1).choose (k - 1) : ℕ) : ℝ) := by
      have hnat : ∑ y : ZMod (q ^ k),
          ((fixedSumBlock k (A - A₁)).filter (fun u => wordResidue q (q ^ k) u = y)).card =
          (fixedSumBlock k (A - A₁)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext u; simp
        · intro y₁ _ y₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro u h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [← Nat.cast_sum, hnat, card_fixedSumBlock (by omega) (by omega)]
    rw [← hsum_cards]
    have hcard_z : ((Finset.univ : Finset (ZMod (q ^ k))).card : ℝ) = (q : ℝ) ^ k := by
      rw [Finset.card_univ, ZMod.card, Nat.cast_pow]
    rw [← hcard_z]
    exact sq_sum_le_card_mul_sum_sq_local _ _
  -- Combine all pieces
  have htriples_card : (triples.card : ℝ) =
      (((A₁ - 1).choose (j - 1) : ℕ) : ℝ) *
        (((fixedSumBlock k (A - A₁) ×ˢ fixedSumBlock k (A - A₁)).filter
          (fun p => wordResidue q (q ^ k) p.1 = wordResidue q (q ^ k) p.2)).card : ℝ) := by
    dsimp only [triples]
    rw [Finset.card_product, Nat.cast_mul, card_fixedSumBlock hj1 hA1_lo]
  have hqk_pos : (0 : ℝ) < (q : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hq.pos) k
  have hw_nonneg : 0 ≤ (ρ ^ r * (1 - ρ) ^ (A - r)) ^ 2 := sq_nonneg _
  have hmain : (q : ℝ) ^ j * (((A₁ - 1).choose (j - 1) : ℕ) : ℝ) *
      ((((A - A₁ - 1).choose (k - 1) : ℕ) : ℝ)) ^ 2 ≤
      (q : ℝ) ^ r * (triples.card : ℝ) := by
    rw [htriples_card, ← hjk, pow_add]
    have h1 := mul_le_mul_of_nonneg_left hsuff_cs
      (mul_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ j)
        (Nat.cast_nonneg ((A₁ - 1).choose (j - 1))))
    linarith
  calc (q : ℝ) ^ j * (((A₁ - 1).choose (j - 1) : ℕ) : ℝ) *
        ((((A - A₁ - 1).choose (r - j - 1) : ℕ) : ℝ)) ^ 2 * (ρ ^ r * (1 - ρ) ^ (A - r)) ^ 2
      ≤ ((q : ℝ) ^ r * (triples.card : ℝ)) * (ρ ^ r * (1 - ρ) ^ (A - r)) ^ 2 :=
        mul_le_mul_of_nonneg_right hmain hw_nonneg
    _ ≤ ((q : ℝ) ^ r * (((fixedSumBlock r A ×ˢ fixedSumBlock r A).filter
          (fun p => wordResidue q (q ^ r) p.1 = wordResidue q (q ^ r) p.2)).card : ℝ)) *
        (ρ ^ r * (1 - ρ) ^ (A - r)) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htriples_le (by positivity)) hw_nonneg
    _ = (q : ℝ) ^ r * (ρ ^ r * (1 - ρ) ^ (A - r)) ^ 2 *
        ∑ y : ZMod (q ^ r),
          (((fixedSumBlock r A).filter (fun u => wordResidue q (q ^ r) u = y)).card : ℝ) ^ 2 := by
        rw [hcoll_eq]; ring

/-- Elementary Stirling-free binomial lower bound via binomial-mode maximality:
for EVERY `1 ≤ k < n`, `(n + 1)⁻¹ * exp(k * syrEnt (n / k)) ≤ n.choose k`. -/
lemma choose_ge_inv_mul_exp_syrEnt {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ((n + 1 : ℝ))⁻¹ * Real.exp ((k : ℝ) * syrEnt ((n : ℝ) / (k : ℝ))) ≤ (n.choose k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
    have : 1 ≤ n - k := by omega
    exact_mod_cast this
  set p : ℝ := (k : ℝ) / (n : ℝ)
  have hp0 : 0 < p := div_pos hk_pos hn_pos
  have hp1 : p < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hkn)
  have h1p : 1 - p = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
    dsimp only [p]; rw [Nat.cast_sub hkn.le]; field_simp [hn_pos.ne']
  -- Let `t i = (n.choose i) * p^i * (1 - p)^(n - i)`; show `t i ≤ t k` for all `i ≤ n`
  let t : ℕ → ℝ := fun i => (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)
  have ht_step_up : ∀ i : ℕ, i < k → t i ≤ t (i + 1) := by
    intro i hik
    have hin : i < n := lt_trans hik hkn
    dsimp only [t]
    have hch : ((i + 1 : ℕ) : ℝ) * (n.choose (i + 1) : ℝ) = ((n - i : ℕ) : ℝ) * (n.choose i : ℝ) := by
      have := Nat.add_one_mul_choose_eq n i
      have h1 : n.choose (i + 1) * (i + 1) = (n - i) * n.choose i := by
        have h2 := Nat.choose_succ_right_eq n i
        -- `(n.choose (i + 1)) * (i + 1) = n.choose i * (n - i)`
        linarith
      exact_mod_cast (by linarith : (i + 1) * n.choose (i + 1) = (n - i) * n.choose i)
    have hpow1 : p ^ (i + 1) = p ^ i * p := pow_succ p i
    have hpow2 : (1 - p) ^ (n - i) = (1 - p) ^ (n - (i + 1)) * (1 - p) := by
      rw [← pow_succ]; congr 1; omega
    have hcmp : ((i + 1 : ℕ) : ℝ) * (1 - p) ≤ ((n - i : ℕ) : ℝ) * p := by
      dsimp only [p]
      rw [Nat.cast_sub hin.le]
      have hik' : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hik
      have h1 : ((i + 1 : ℕ) : ℝ) * (1 - (k : ℝ) / (n : ℝ)) =
          ((i + 1 : ℕ) : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ) := by field_simp [hn_pos.ne']
      rw [h1, ← mul_div_assoc, div_le_div_iff_of_pos_right hn_pos]
      push_cast; nlinarith
    have hi1_pos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
    rw [hpow1, hpow2]
    have hmul : ((i + 1 : ℕ) : ℝ) * ((n.choose i : ℝ) * p ^ i * ((1 - p) ^ (n - (i + 1)) * (1 - p))) ≤
        ((i + 1 : ℕ) : ℝ) * ((n.choose (i + 1) : ℝ) * (p ^ i * p) * (1 - p) ^ (n - (i + 1))) := by
      have hl : ((i + 1 : ℕ) : ℝ) * ((n.choose i : ℝ) * p ^ i * ((1 - p) ^ (n - (i + 1)) * (1 - p))) =
          ((n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - (i + 1))) * (((i + 1 : ℕ) : ℝ) * (1 - p)) := by ring
      have hr : ((i + 1 : ℕ) : ℝ) * ((n.choose (i + 1) : ℝ) * (p ^ i * p) * (1 - p) ^ (n - (i + 1))) =
          ((n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - (i + 1))) * (((n - i : ℕ) : ℝ) * p) := by
        calc ((i + 1 : ℕ) : ℝ) * ((n.choose (i + 1) : ℝ) * (p ^ i * p) * (1 - p) ^ (n - (i + 1)))
            = (((i + 1 : ℕ) : ℝ) * (n.choose (i + 1) : ℝ)) * (p ^ i * p * (1 - p) ^ (n - (i + 1))) := by ring
          _ = (((n - i : ℕ) : ℝ) * (n.choose i : ℝ)) * (p ^ i * p * (1 - p) ^ (n - (i + 1))) := by rw [hch]
          _ = _ := by ring
      rw [hl, hr]
      exact mul_le_mul_of_nonneg_left hcmp (by positivity)
    exact le_of_mul_le_mul_left hmul hi1_pos
  have ht_step_down : ∀ i : ℕ, k ≤ i → i < n → t (i + 1) ≤ t i := by
    intro i hki hin
    dsimp only [t]
    have hch : ((i + 1 : ℕ) : ℝ) * (n.choose (i + 1) : ℝ) = ((n - i : ℕ) : ℝ) * (n.choose i : ℝ) := by
      have h2 := Nat.choose_succ_right_eq n i
      exact_mod_cast (by linarith : (i + 1) * n.choose (i + 1) = (n - i) * n.choose i)
    have hpow1 : p ^ (i + 1) = p ^ i * p := pow_succ p i
    have hpow2 : (1 - p) ^ (n - i) = (1 - p) ^ (n - (i + 1)) * (1 - p) := by
      rw [← pow_succ]; congr 1; omega
    have hcmp : ((n - i : ℕ) : ℝ) * p ≤ ((i + 1 : ℕ) : ℝ) * (1 - p) := by
      dsimp only [p]
      rw [Nat.cast_sub hin.le]
      have hki' : (k : ℝ) ≤ (i : ℝ) := by exact_mod_cast hki
      have h1 : ((i + 1 : ℕ) : ℝ) * (1 - (k : ℝ) / (n : ℝ)) =
          ((i + 1 : ℕ) : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ) := by field_simp [hn_pos.ne']
      rw [h1, ← mul_div_assoc, div_le_div_iff_of_pos_right hn_pos]
      have hkn' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn.le
      push_cast; nlinarith
    have hi1_pos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
    rw [hpow1, hpow2]
    have hmul : ((i + 1 : ℕ) : ℝ) * ((n.choose (i + 1) : ℝ) * (p ^ i * p) * (1 - p) ^ (n - (i + 1))) ≤
        ((i + 1 : ℕ) : ℝ) * ((n.choose i : ℝ) * p ^ i * ((1 - p) ^ (n - (i + 1)) * (1 - p))) := by
      have hl : ((i + 1 : ℕ) : ℝ) * ((n.choose (i + 1) : ℝ) * (p ^ i * p) * (1 - p) ^ (n - (i + 1))) =
          ((n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - (i + 1))) * (((n - i : ℕ) : ℝ) * p) := by
        calc ((i + 1 : ℕ) : ℝ) * ((n.choose (i + 1) : ℝ) * (p ^ i * p) * (1 - p) ^ (n - (i + 1)))
            = (((i + 1 : ℕ) : ℝ) * (n.choose (i + 1) : ℝ)) * (p ^ i * p * (1 - p) ^ (n - (i + 1))) := by ring
          _ = (((n - i : ℕ) : ℝ) * (n.choose i : ℝ)) * (p ^ i * p * (1 - p) ^ (n - (i + 1))) := by rw [hch]
          _ = _ := by ring
      have hr : ((i + 1 : ℕ) : ℝ) * ((n.choose i : ℝ) * p ^ i * ((1 - p) ^ (n - (i + 1)) * (1 - p))) =
          ((n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - (i + 1))) * (((i + 1 : ℕ) : ℝ) * (1 - p)) := by ring
      rw [hl, hr]
      exact mul_le_mul_of_nonneg_left hcmp (by positivity)
    exact le_of_mul_le_mul_left hmul hi1_pos
  have hup : ∀ a b : ℕ, a ≤ b → b ≤ k → t a ≤ t b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ m _ ih => intro hmk; exact (ih (by omega)).trans (ht_step_up m (by omega))
  have hdown : ∀ a b : ℕ, k ≤ a → a ≤ b → b ≤ n → t b ≤ t a := by
    intro a b hka hab
    induction b, hab using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ m hm ih => intro hmn; exact (ht_step_down m (by omega) (by omega)).trans (ih (by omega))
  have ht_max : ∀ i ∈ Finset.range (n + 1), t i ≤ t k := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hik : i ≤ k
    · exact hup i k hik le_rfl
    · exact hdown k i le_rfl (by omega) hin
  have hsum_t : ∑ i ∈ Finset.range (n + 1), t i = 1 := by
    have hbin := add_pow p (1 - p) n
    rw [add_sub_cancel, one_pow] at hbin
    trans ∑ m ∈ Finset.range (n + 1), p ^ m * (1 - p) ^ (n - m) * (n.choose m : ℝ)
    · refine Finset.sum_congr rfl fun i _ => by dsimp only [t]; ring
    · exact hbin.symm
  have htk_ge : ((n + 1 : ℝ))⁻¹ ≤ t k := by
    have hle : 1 ≤ ((n + 1 : ℕ) : ℝ) * t k := by
      calc (1 : ℝ) = ∑ i ∈ Finset.range (n + 1), t i := hsum_t.symm
        _ ≤ ∑ _i ∈ Finset.range (n + 1), t k := Finset.sum_le_sum ht_max
        _ = ((n + 1 : ℕ) : ℝ) * t k := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    push_cast at hle; linarith
  -- Exact identity: `p^k * (1 - p)^(n - k) = exp(-k * syrEnt(n / k))`
  have hlog_eq : Real.log (p ^ k * (1 - p) ^ (n - k)) = -((k : ℝ) * syrEnt ((n : ℝ) / (k : ℝ))) := by
    have h1 : (n : ℝ) / (k : ℝ) - 1 = ((n - k : ℕ) : ℝ) / (k : ℝ) := by
      rw [Nat.cast_sub hkn.le]; field_simp [hk_pos.ne']
    rw [Real.log_mul (pow_pos hp0 k).ne' (pow_pos (by linarith : 0 < 1 - p) (n - k)).ne',
        Real.log_pow, Real.log_pow, h1p]
    dsimp only [p, syrEnt]
    rw [h1, Real.log_div hk_pos.ne' hn_pos.ne', Real.log_div hnk_pos.ne' hn_pos.ne',
        Real.log_div hn_pos.ne' hk_pos.ne', Real.log_div hnk_pos.ne' hk_pos.ne',
        Nat.cast_sub hkn.le]
    field_simp [hk_pos.ne']
    ring
  have hexp_eq : Real.exp ((k : ℝ) * syrEnt ((n : ℝ) / (k : ℝ))) * (p ^ k * (1 - p) ^ (n - k)) = 1 := by
    have hpos : 0 < p ^ k * (1 - p) ^ (n - k) := mul_pos (pow_pos hp0 k) (pow_pos (by linarith) _)
    rw [← Real.exp_log hpos, hlog_eq, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h1 : ((n + 1 : ℝ))⁻¹ * Real.exp ((k : ℝ) * syrEnt ((n : ℝ) / (k : ℝ))) ≤
      t k * Real.exp ((k : ℝ) * syrEnt ((n : ℝ) / (k : ℝ))) :=
    mul_le_mul_of_nonneg_right htk_ge (Real.exp_pos _).le
  have h2 : t k * Real.exp ((k : ℝ) * syrEnt ((n : ℝ) / (k : ℝ))) = (n.choose k : ℝ) := by
    dsimp only [t]
    calc (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * Real.exp ((k : ℝ) * syrEnt ((n : ℝ) / (k : ℝ)))
        = (n.choose k : ℝ) * (Real.exp ((k : ℝ) * syrEnt ((n : ℝ) / (k : ℝ))) * (p ^ k * (1 - p) ^ (n - k))) := by ring
      _ = (n.choose k : ℝ) := by rw [hexp_eq, mul_one]
  rwa [h2] at h1

/-- Strict positivity of `geomKL` for distinct parameters `ρ ≠ ρstar` in `(0, 1)`. -/
lemma geomKL_pos {ρ ρstar : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hs0 : 0 < ρstar) (hs1 : ρstar < 1) (hne : ρ ≠ ρstar) :
    0 < geomKL ρ ρstar := by
  unfold geomKL
  have h1 : Real.log (ρstar / ρ) < ρstar / ρ - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hs0 hρ0) (by
      intro heq; exact hne ((div_eq_one_iff_eq hρ0.ne').mp heq).symm)
  have h2 : Real.log ((1 - ρstar) / (1 - ρ)) ≤ (1 - ρstar) / (1 - ρ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
  have hcoef : 0 < 1 / ρ - 1 := by rw [sub_pos, one_lt_div hρ0]; exact hρ1
  have hneg1 : Real.log (ρ / ρstar) = -Real.log (ρstar / ρ) := by
    rw [Real.log_div hρ0.ne' hs0.ne', Real.log_div hs0.ne' hρ0.ne']; ring
  have hneg2 : Real.log ((1 - ρ) / (1 - ρstar)) = -Real.log ((1 - ρstar) / (1 - ρ)) := by
    rw [Real.log_div (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]; ring
  have hsum_zero : (ρstar / ρ - 1) + (1 / ρ - 1) * ((1 - ρstar) / (1 - ρ) - 1) = 0 := by
    have hρne : ρ ≠ 0 := hρ0.ne'
    have h1ρne : 1 - ρ ≠ 0 := by linarith
    field_simp [hρne, h1ρne]; ring
  rw [hneg1, hneg2]
  have hmul : (1 / ρ - 1) * Real.log ((1 - ρstar) / (1 - ρ)) ≤
      (1 / ρ - 1) * ((1 - ρstar) / (1 - ρ) - 1) :=
    mul_le_mul_of_nonneg_left h2 hcoef.le
  linarith

/-- Elementary analytic bound `syrEnt ((q + 1)^2 / (4 * q)) < Real.log q` for every `q ≥ 3`,
showing `s₁* = (q + 1)^2 / (4 * q) < s_crit(q)`. -/
lemma syrEnt_s1_lt_log_q {q : ℕ} (hq3 : 3 ≤ q) :
    syrEnt (((q : ℝ) + 1) ^ 2 / (4 * (q : ℝ))) < Real.log (q : ℝ) := by
  have hqr : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  set t : ℝ := 1 / (q : ℝ)
  have ht0 : 0 < t := by positivity
  have ht13 : t ≤ 1 / 3 := by dsimp only [t]; rw [div_le_div_iff₀ hq0 (by norm_num)]; linarith
  have ht1 : t < 1 := by linarith
  -- Rewrite `syrEnt s₁* - log q = ((1 + t)^2 / (2 t)) log((1 + t)/(1 - t)) + 2 log(1 - t) - 2 log 2`
  have hrew : syrEnt (((q : ℝ) + 1) ^ 2 / (4 * (q : ℝ))) - Real.log (q : ℝ) =
      ((1 + t) ^ 2 / (2 * t)) * Real.log ((1 + t) / (1 - t)) + 2 * Real.log (1 - t) - 2 * Real.log 2 := by
    unfold syrEnt
    have hs1 : ((q : ℝ) + 1) ^ 2 / (4 * (q : ℝ)) - 1 = ((q : ℝ) - 1) ^ 2 / (4 * (q : ℝ)) := by
      field_simp [hq0.ne']; ring
    rw [hs1]
    have hq1p : (0 : ℝ) < (q : ℝ) + 1 := by linarith
    have hq1m : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have h1pt : 1 + t = ((q : ℝ) + 1) / (q : ℝ) := by dsimp only [t]; field_simp [hq0.ne']
    have h1mt : 1 - t = ((q : ℝ) - 1) / (q : ℝ) := by dsimp only [t]; field_simp [hq0.ne']
    have hrat : (1 + t) / (1 - t) = ((q : ℝ) + 1) / ((q : ℝ) - 1) := by
      rw [h1pt, h1mt]; field_simp [hq0.ne', hq1m.ne']
    rw [hrat, h1mt,
        Real.log_div (pow_pos hq1p 2).ne' (by positivity),
        Real.log_div (pow_pos hq1m 2).ne' (by positivity),
        Real.log_pow, Real.log_pow,
        Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hq0.ne',
        show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow,
        Real.log_div hq1p.ne' hq1m.ne', Real.log_div hq1m.ne' hq0.ne']
    dsimp only [t]
    push_cast
    field_simp [hq0.ne']
    ring
  -- Bound 1: `log((1 + t)/(1 - t)) ≤ 2 t / (1 - t^2)` on `[0, 1)` via MVT
  have hlog_ub : Real.log ((1 + t) / (1 - t)) ≤ 2 * t / (1 - t ^ 2) := by
    let φ : ℝ → ℝ := fun x => 2 * x / (1 - x ^ 2) - Real.log ((1 + x) / (1 - x))
    have hφ0 : φ 0 = 0 := by dsimp only [φ]; simp
    have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt φ (4 * x ^ 2 / (1 - x ^ 2) ^ 2) x := by
      intro x hx
      have hx0 : 0 ≤ x := hx.1
      have hxt : x ≤ t := hx.2
      have h1mx : 0 < 1 - x := by linarith
      have h1px : 0 < 1 + x := by linarith
      have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith
      have hd1 : HasDerivAt (fun x => 2 * x / (1 - x ^ 2))
          ((2 * (1 - x ^ 2) - 2 * x * (-2 * x)) / (1 - x ^ 2) ^ 2) x := by
        have ha : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
        have hb : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * x) x := by
          have := (hasDerivAt_pow 2 x).const_sub 1
          simpa [Nat.cast_ofNat] using this
        exact ha.div hb h1x2
      have hd2 : HasDerivAt (fun x => Real.log ((1 + x) / (1 - x)))
          (1 / (1 + x) - (-1) / (1 - x)) x := by
        have ha : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x := by
          have h := ((hasDerivAt_id x).const_add 1).log h1px.ne'
          simpa using h
        have hb : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - x)) x := by
          have h := ((hasDerivAt_id x).const_sub 1).log h1mx.ne'
          simpa using h
        have hloc : (fun x => Real.log ((1 + x) / (1 - x))) =ᶠ[nhds x]
            (fun x => Real.log (1 + x) - Real.log (1 - x)) := by
          filter_upwards [eventually_lt_nhds (show x < 1 by linarith),
            eventually_gt_nhds (show (-1 : ℝ) < x by linarith)] with y hy1 hy2
          exact Real.log_div (by linarith) (by linarith)
        exact (ha.sub hb).congr_of_eventuallyEq hloc
      have hsub := hd1.sub hd2
      convert hsub using 1
      field_simp [h1x2, h1px.ne', h1mx.ne']; ring
    have hmono : MonotoneOn φ (Set.Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hderiv x (interior_subset hx)).deriv]; positivity)
    have := hmono ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0.le
    rw [hφ0] at this; dsimp only [φ] at this; linarith
  -- Bound 2: `g(x) = (1 + x)/(1 - x) + 2 log(1 - x) - 2 log 2` is monotone on `[0, 1/3]`
  let g : ℝ → ℝ := fun x => (1 + x) / (1 - x) + 2 * Real.log (1 - x) - 2 * Real.log 2
  have hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 3), HasDerivAt g (2 * x / (1 - x) ^ 2) x := by
    intro x hx
    have h1mx : 0 < 1 - x := by linarith [hx.2]
    have hd1 : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x))
        ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x :=
      ((hasDerivAt_id x).const_add 1).div ((hasDerivAt_id x).const_sub 1) h1mx.ne'
    have hd2 : HasDerivAt (fun x : ℝ => 2 * Real.log (1 - x)) (2 * ((-1) / (1 - x))) x := by
      have h := ((hasDerivAt_id x).const_sub 1).log h1mx.ne'
      simpa using h.const_mul 2
    have hsub := (hd1.add hd2).sub_const (2 * Real.log 2)
    convert hsub using 1
    field_simp [h1mx.ne']; ring
  have hg_mono : MonotoneOn g (Set.Icc 0 (1 / 3)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3))
      (fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hg_deriv x (interior_subset hx)).deriv]
        have hx0 : 0 ≤ x := (interior_subset hx).1
        positivity)
  have hg_le : g t ≤ g (1 / 3) := hg_mono ⟨ht0.le, ht13⟩ ⟨by norm_num, le_rfl⟩ ht13
  have hg_13 : g (1 / 3) < 0 := by
    dsimp only [g]
    have h1 : (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 := by norm_num
    have h2 : (1 - (1 / 3 : ℝ)) = 2 / 3 := by norm_num
    rw [h1, h2, Real.log_div (by norm_num) (by norm_num)]
    have hlog3 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    linarith
  have h1t2 : ((1 + t) ^ 2 / (2 * t)) * (2 * t / (1 - t ^ 2)) = (1 + t) / (1 - t) := by
    have h1mt : 1 - t ≠ 0 := by linarith
    have h1pt : 1 + t ≠ 0 := by linarith
    have h1t2_ne : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [ht0.ne', h1mt, h1pt, h1t2_ne]; ring
  have hstep1 : ((1 + t) ^ 2 / (2 * t)) * Real.log ((1 + t) / (1 - t)) ≤ (1 + t) / (1 - t) :=
    calc ((1 + t) ^ 2 / (2 * t)) * Real.log ((1 + t) / (1 - t))
        ≤ ((1 + t) ^ 2 / (2 * t)) * (2 * t / (1 - t ^ 2)) :=
          mul_le_mul_of_nonneg_left hlog_ub (by positivity)
      _ = (1 + t) / (1 - t) := h1t2
  have hcomb : syrEnt (((q : ℝ) + 1) ^ 2 / (4 * (q : ℝ))) - Real.log (q : ℝ) ≤ g t := by
    rw [hrew]; dsimp only [g]; linarith
  linarith

lemma hasDerivAt_syrEnt {x : ℝ} (hx1 : 1 < x) :
    HasDerivAt syrEnt (Real.log (x / (x - 1))) x := by
  have hx0 : 0 < x := by linarith
  have hxm : 0 < x - 1 := by linarith
  have hd1 : HasDerivAt (fun y : ℝ => y * Real.log y) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0.ne')
  have hd2 : HasDerivAt (fun y : ℝ => (y - 1) * Real.log (y - 1))
      (1 * Real.log (x - 1) + (x - 1) * (x - 1)⁻¹) x := by
    have ha : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have hb : HasDerivAt (fun y : ℝ => Real.log (y - 1)) (1 / (x - 1)) x := by
      simpa using ha.log hxm.ne'
    convert ha.mul hb using 1; ring
  have hsub : HasDerivAt (fun y : ℝ => y * Real.log y - (y - 1) * Real.log (y - 1))
      ((1 * Real.log x + x * x⁻¹) - (1 * Real.log (x - 1) + (x - 1) * (x - 1)⁻¹)) x :=
    hd1.sub hd2
  have hval : (1 * Real.log x + x * x⁻¹) - (1 * Real.log (x - 1) + (x - 1) * (x - 1)⁻¹) =
      Real.log (x / (x - 1)) := by
    rw [Real.log_div hx0.ne' hxm.ne', mul_inv_cancel₀ hx0.ne', mul_inv_cancel₀ hxm.ne']; ring
  rw [hval] at hsub
  exact hsub

/-- Strict monotonicity of `syrEnt` on `(1, ∞)`. -/
lemma strictMonoOn_syrEnt : StrictMonoOn syrEnt (Set.Ioi 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 1)
    (fun x hx => (hasDerivAt_syrEnt hx).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Ioi] at hx
      rw [(hasDerivAt_syrEnt hx).deriv]
      have hx1 : 1 < x := hx
      exact Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith)))

/-- Exact closed-form saddle identity for `Wave 252D` Eq. (1.7)–(1.8):
`θ* log q + θ* H(s₁*) + 2(1 - θ*) H(s₂*) - 2 H(s) = 2 D_KL(Geom(1/s) ‖ Geom(2/(q+1)))`. -/
lemma saddle_exponent_eq_two_geomKL {q : ℕ} (hq3 : 3 ≤ q) {s : ℝ} (hs1 : 1 < s) :
    let s₂ : ℝ := ((q : ℝ) + 1) / 2
    let s₁ : ℝ := ((q : ℝ) + 1) ^ 2 / (4 * (q : ℝ))
    let θ : ℝ := 2 * (q : ℝ) * ((q : ℝ) + 1 - 2 * s) / ((q : ℝ) ^ 2 - 1)
    θ * Real.log (q : ℝ) + θ * syrEnt s₁ + 2 * (1 - θ) * syrEnt s₂ - 2 * syrEnt s =
      2 * geomKL (1 / s) (2 / ((q : ℝ) + 1)) := by
  intro s₂ s₁ θ
  have hqr : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hqp : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  have hqm : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hq2m : (q : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hs0 : 0 < s := by linarith
  have hsm : 0 < s - 1 := by linarith
  have hcomb : θ * s₁ + (1 - θ) * s₂ = s := by
    dsimp only [θ, s₁, s₂]; field_simp [hq0.ne', hq2m]; ring
  -- Expand `syrEnt s₁ + log q`
  have hHs1 : Real.log (q : ℝ) + syrEnt s₁ =
      (((q : ℝ) + 1) ^ 2 / (2 * (q : ℝ))) * Real.log (((q : ℝ) + 1) / 2) -
      (((q : ℝ) - 1) ^ 2 / (2 * (q : ℝ))) * Real.log (((q : ℝ) - 1) / 2) := by
    unfold syrEnt; dsimp only [s₁]
    have hsub : ((q : ℝ) + 1) ^ 2 / (4 * (q : ℝ)) - 1 = ((q : ℝ) - 1) ^ 2 / (4 * (q : ℝ)) := by
      field_simp [hq0.ne']; ring
    rw [hsub,
        Real.log_div (pow_pos hqp 2).ne' (by positivity),
        Real.log_div (pow_pos hqm 2).ne' (by positivity),
        Real.log_pow, Real.log_pow,
        Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hq0.ne',
        show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow,
        Real.log_div hqp.ne' (by norm_num), Real.log_div hqm.ne' (by norm_num)]
    push_cast; field_simp [hq0.ne']; ring
  have hHs2 : syrEnt s₂ =
      (((q : ℝ) + 1) / 2) * Real.log (((q : ℝ) + 1) / 2) -
      (((q : ℝ) - 1) / 2) * Real.log (((q : ℝ) - 1) / 2) := by
    unfold syrEnt; dsimp only [s₂]
    have hsub : ((q : ℝ) + 1) / 2 - 1 = ((q : ℝ) - 1) / 2 := by ring
    rw [hsub]
  have hKL : geomKL (1 / s) (2 / ((q : ℝ) + 1)) =
      -syrEnt s + s * Real.log (((q : ℝ) + 1) / 2) - (s - 1) * Real.log (((q : ℝ) - 1) / 2) := by
    unfold geomKL syrEnt
    have h1 : (1 / s) / (2 / ((q : ℝ) + 1)) = (((q : ℝ) + 1) / 2) / s := by field_simp [hs0.ne', hqp.ne']
    have h2 : (1 - 1 / s) / (1 - 2 / ((q : ℝ) + 1)) = ((s - 1) / s) / (((q : ℝ) - 1) / ((q : ℝ) + 1)) := by
      congr 1
      · field_simp [hs0.ne']
      · field_simp [hqp.ne']; ring
    have h3 : 1 / (1 / s) - 1 = s - 1 := by field_simp [hs0.ne']
    rw [h1, h2, h3,
        Real.log_div (by positivity) hs0.ne',
        Real.log_div (div_pos hsm hs0).ne' (div_pos hqm hqp).ne',
        Real.log_div hsm.ne' hs0.ne',
        Real.log_div hqm.ne' hqp.ne',
        Real.log_div hqp.ne' (by norm_num),
        Real.log_div hqm.ne' (by norm_num)]
    ring
  rw [hKL]
  have hstep : θ * Real.log (q : ℝ) + θ * syrEnt s₁ + 2 * (1 - θ) * syrEnt s₂ =
      θ * (Real.log (q : ℝ) + syrEnt s₁) + 2 * (1 - θ) * syrEnt s₂ := by ring
  rw [hstep, hHs1, hHs2]
  have hc1 : θ * (((q : ℝ) + 1) ^ 2 / (2 * (q : ℝ))) + 2 * (1 - θ) * (((q : ℝ) + 1) / 2) = 2 * s := by
    have : θ * (((q : ℝ) + 1) ^ 2 / (2 * (q : ℝ))) + 2 * (1 - θ) * (((q : ℝ) + 1) / 2) =
        2 * (θ * s₁ + (1 - θ) * s₂) := by dsimp only [s₁, s₂]; ring
    rw [this, hcomb]
  have hc2 : θ * (((q : ℝ) - 1) ^ 2 / (2 * (q : ℝ))) + 2 * (1 - θ) * (((q : ℝ) - 1) / 2) = 2 * (s - 1) := by
    dsimp only [θ]; field_simp [hq0.ne', hq2m]; ring
  calc θ * ((((q : ℝ) + 1) ^ 2 / (2 * (q : ℝ))) * Real.log (((q : ℝ) + 1) / 2) -
            (((q : ℝ) - 1) ^ 2 / (2 * (q : ℝ))) * Real.log (((q : ℝ) - 1) / 2)) +
          2 * (1 - θ) * ((((q : ℝ) + 1) / 2) * Real.log (((q : ℝ) + 1) / 2) -
            (((q : ℝ) - 1) / 2) * Real.log (((q : ℝ) - 1) / 2)) - 2 * syrEnt s
      = (θ * (((q : ℝ) + 1) ^ 2 / (2 * (q : ℝ))) + 2 * (1 - θ) * (((q : ℝ) + 1) / 2)) *
          Real.log (((q : ℝ) + 1) / 2) -
        (θ * (((q : ℝ) - 1) ^ 2 / (2 * (q : ℝ))) + 2 * (1 - θ) * (((q : ℝ) - 1) / 2)) *
          Real.log (((q : ℝ) - 1) / 2) - 2 * syrEnt s := by ring
    _ = 2 * s * Real.log (((q : ℝ) + 1) / 2) - 2 * (s - 1) * Real.log (((q : ℝ) - 1) / 2) - 2 * syrEnt s := by
          rw [hc1, hc2]
    _ = _ := by ring

/-- **Part 1, Headline Theorem 4 (`theorem_raw_SFC_exponential_blowup`):**
For EVERY odd `q ≥ 3` and EVERY `s ∈ (s_crit(q), (q + 1)/2)` (characterized by `Real.log q < syrEnt s`
and `s < (q + 1)/2`), the raw fixed-sum `L^2` collision norm `fixedSumRawL2Sq q (1/s) r ⌊s r⌋₊ N`
blows up exponentially (`≥ c * r^(-5/2) * exp(c₁ * r)`) for all sufficiently large `r` and all `N ≥ r`. -/
theorem theorem_raw_SFC_exponential_blowup {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {s : ℝ} (hs1 : 1 < s) (hs_crit : Real.log (q : ℝ) < syrEnt s)
    (hs_hi : s < ((q : ℝ) + 1) / 2) :
    ∃ c c₁ : ℝ, 0 < c ∧ 0 < c₁ ∧ ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ N ≥ r,
      c * (r : ℝ) ^ (-(5 : ℝ) / 2) * Real.exp (c₁ * (r : ℝ)) ≤
        fixedSumRawL2Sq q (1 / s) r ⌊s * (r : ℝ)⌋₊ N := by
  have hqr : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hs0 : 0 < s := by linarith
  set ρ : ℝ := 1 / s
  set ρstar : ℝ := 2 / ((q : ℝ) + 1)
  have hρ0 : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ1 : ρ < 1 := by dsimp only [ρ]; rw [div_lt_one hs0]; exact hs1
  have hρs0 : 0 < ρstar := by dsimp only [ρstar]; positivity
  have hρs1 : ρstar < 1 := by dsimp only [ρstar]; rw [div_lt_one (by linarith)]; linarith
  have hρ_ne : ρ ≠ ρstar := by
    dsimp only [ρ, ρstar]
    intro heq
    have h1 : 2 * s = (q : ℝ) + 1 := by
      have := (div_eq_div_iff hs0.ne' (by linarith : (q : ℝ) + 1 ≠ 0)).mp heq
      linarith
    linarith
  -- Saddle parameters `(s₁*, s₂*, θ*)`
  set s₂ : ℝ := ((q : ℝ) + 1) / 2
  set s₁ : ℝ := ((q : ℝ) + 1) ^ 2 / (4 * (q : ℝ))
  set θ : ℝ := 2 * (q : ℝ) * ((q : ℝ) + 1 - 2 * s) / ((q : ℝ) ^ 2 - 1)
  have hs1_gt1 : 1 < s₁ := by
    dsimp only [s₁]; rw [one_lt_div (by positivity)]; nlinarith
  have hs2_gt1 : 1 < s₂ := by dsimp only [s₂]; linarith
  have hs1_lt_s : s₁ < s := by
    by_contra hnot
    push Not at hnot
    have hle : syrEnt s ≤ syrEnt s₁ := strictMonoOn_syrEnt.monotoneOn hs1 hs1_gt1 hnot
    linarith [syrEnt_s1_lt_log_q hq3]
  have hθ0 : 0 < θ := by
    dsimp only [θ]
    have hs_hi' : s < ((q : ℝ) + 1) / 2 := hs_hi
    exact div_pos (mul_pos (by positivity) (by linarith)) (by nlinarith)
  have hθ1 : θ < 1 := by
    dsimp only [θ]
    rw [div_lt_one (by nlinarith : (0 : ℝ) < (q : ℝ) ^ 2 - 1)]
    have hs1_lt' : ((q : ℝ) + 1) ^ 2 / (4 * (q : ℝ)) < s := hs1_lt_s
    have h1 : ((q : ℝ) + 1) ^ 2 < s * (4 * (q : ℝ)) := (div_lt_iff₀ (by positivity)).mp hs1_lt'
    nlinarith
  set D : ℝ := geomKL ρ ρstar
  have hD_pos : 0 < D := geomKL_pos hρ0 hρ1 hρs0 hρs1 hρ_ne
  -- Choose `c = 1`, `c₁ = D` (half of the exact `2 D` rate!)
  refine ⟨1, D, by norm_num, hD_pos, ?_⟩
  -- Define `j(r) = ⌊θ r⌋₊`, `A₁(r) = ⌊θ s₁ r⌋₊`, `A(r) = ⌊s r⌋₊`
  let jf : ℕ → ℕ := fun r => ⌊θ * (r : ℝ)⌋₊
  let A1f : ℕ → ℕ := fun r => ⌊θ * s₁ * (r : ℝ)⌋₊
  let Af : ℕ → ℕ := fun r => ⌊s * (r : ℝ)⌋₊
  -- Asymptotic ratios `j/r → θ`, `(A₁ - 1)/(j - 1) → s₁`, `(A - A₁ - 1)/(r - j - 1) → s₂`
  have h_floor_ratio : ∀ {α : ℝ}, 0 ≤ α →
      Tendsto (fun r : ℕ => ((⌊α * (r : ℝ)⌋₊ : ℝ) / (r : ℝ))) atTop (nhds α) := by
    intro α hα
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun r : ℕ => α - 1 / (r : ℝ)) (h := fun _ => α) ?_ tendsto_const_nhds ?_ ?_
    · have := tendsto_const_nhds (x := α) |>.sub (tendsto_one_div_atTop_nhds_zero_nat)
      simpa using this
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
      have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      have hlt : α * (r : ℝ) - 1 < (⌊α * (r : ℝ)⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one (α * (r : ℝ))]
      rw [le_div_iff₀ hrp, sub_mul, one_div_mul_cancel hrp.ne']
      linarith
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
      have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      rw [div_le_iff₀ hrp]
      exact Nat.floor_le (mul_nonneg hα hrp.le)
  have hj_lim : Tendsto (fun r : ℕ => ((jf r : ℝ) / (r : ℝ))) atTop (nhds θ) := h_floor_ratio hθ0.le
  have hA1_lim : Tendsto (fun r : ℕ => ((A1f r : ℝ) / (r : ℝ))) atTop (nhds (θ * s₁)) :=
    h_floor_ratio (mul_nonneg hθ0.le (by linarith))
  have hA_lim : Tendsto (fun r : ℕ => ((Af r : ℝ) / (r : ℝ))) atTop (nhds s) := h_floor_ratio hs0.le
  have hinv_lim : Tendsto (fun r : ℕ => (1 : ℝ) / (r : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hjm1_lim : Tendsto (fun r : ℕ => (((jf r : ℝ) - 1) / (r : ℝ))) atTop (nhds θ) := by
    have := hj_lim.sub hinv_lim
    simpa [sub_div] using this
  have hA1m1_lim : Tendsto (fun r : ℕ => (((A1f r : ℝ) - 1) / (r : ℝ))) atTop (nhds (θ * s₁)) := by
    have := hA1_lim.sub hinv_lim
    simpa [sub_div] using this
  have hrjm1_lim : Tendsto (fun r : ℕ => (((r : ℝ) - (jf r : ℝ) - 1) / (r : ℝ))) atTop (nhds (1 - θ)) := by
    have h1 : Tendsto (fun r : ℕ => 1 - (jf r : ℝ) / (r : ℝ) - 1 / (r : ℝ)) atTop (nhds (1 - θ - 0)) :=
      (tendsto_const_nhds.sub hj_lim).sub hinv_lim
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    have hrp : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hrp]
  have hA2m1_lim : Tendsto (fun r : ℕ => (((Af r : ℝ) - (A1f r : ℝ) - 1) / (r : ℝ))) atTop (nhds ((1 - θ) * s₂)) := by
    have hs_eq : s - θ * s₁ = (1 - θ) * s₂ := by
      dsimp only [θ, s₁, s₂]; field_simp [hq0.ne', (show (q : ℝ) ^ 2 - 1 ≠ 0 by nlinarith)]; ring
    have h1 := (hA_lim.sub hA1_lim).sub hinv_lim
    rw [hs_eq, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    have hrp : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hrp]
  have hx1_lim : Tendsto (fun r : ℕ => ((A1f r : ℝ) - 1) / ((jf r : ℝ) - 1)) atTop (nhds s₁) := by
    have h1 := hA1m1_lim.div hjm1_lim hθ0.ne'
    rw [mul_div_cancel_left₀ s₁ hθ0.ne'] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    have hrp : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact div_div_div_cancel_right₀ hrp _ _
  have hx2_lim : Tendsto (fun r : ℕ => ((Af r : ℝ) - (A1f r : ℝ) - 1) / ((r : ℝ) - (jf r : ℝ) - 1)) atTop (nhds s₂) := by
    have h1 := hA2m1_lim.div hrjm1_lim (by linarith : 1 - θ ≠ 0)
    rw [mul_div_cancel_left₀ s₂ (by linarith : 1 - θ ≠ 0)] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    have hrp : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact div_div_div_cancel_right₀ hrp _ _
  -- Continuity of `syrEnt` on `(1, ∞)`
  have hcont_syrEnt : ∀ x : ℝ, 1 < x → ContinuousAt syrEnt x :=
    fun _ hx => (hasDerivAt_syrEnt hx).continuousAt
  -- Total per-step exponent converges to `2 * D`!
  let E : ℕ → ℝ := fun r =>
    ((jf r : ℝ) / (r : ℝ)) * Real.log (q : ℝ) +
    (((jf r : ℝ) - 1) / (r : ℝ)) * syrEnt (((A1f r : ℝ) - 1) / ((jf r : ℝ) - 1)) +
    2 * (((r : ℝ) - (jf r : ℝ) - 1) / (r : ℝ)) *
      syrEnt (((Af r : ℝ) - (A1f r : ℝ) - 1) / ((r : ℝ) - (jf r : ℝ) - 1)) +
    2 * (Real.log ρ + (((Af r : ℝ) / (r : ℝ)) - 1) * Real.log (1 - ρ)) -
    3 * Real.log (s * (r : ℝ)) / (r : ℝ)
  have hE_lim : Tendsto E atTop (nhds (2 * D)) := by
    have hterm1 : Tendsto (fun r : ℕ => ((jf r : ℝ) / (r : ℝ)) * Real.log (q : ℝ))
        atTop (nhds (θ * Real.log (q : ℝ))) := hj_lim.mul_const _
    have hterm2 : Tendsto (fun r : ℕ => (((jf r : ℝ) - 1) / (r : ℝ)) *
          syrEnt (((A1f r : ℝ) - 1) / ((jf r : ℝ) - 1)))
        atTop (nhds (θ * syrEnt s₁)) :=
      hjm1_lim.mul ((hcont_syrEnt s₁ hs1_gt1).tendsto.comp hx1_lim)
    have hterm3 : Tendsto (fun r : ℕ => 2 * (((r : ℝ) - (jf r : ℝ) - 1) / (r : ℝ)) *
          syrEnt (((Af r : ℝ) - (A1f r : ℝ) - 1) / ((r : ℝ) - (jf r : ℝ) - 1)))
        atTop (nhds (2 * (1 - θ) * syrEnt s₂)) :=
      (tendsto_const_nhds.mul hrjm1_lim).mul ((hcont_syrEnt s₂ hs2_gt1).tendsto.comp hx2_lim)
    have hterm4 : Tendsto (fun r : ℕ => 2 * (Real.log ρ + (((Af r : ℝ) / (r : ℝ)) - 1) * Real.log (1 - ρ)))
        atTop (nhds (-2 * syrEnt s)) := by
      have h4 := (tendsto_const_nhds (x := (2 : ℝ))).mul
        ((tendsto_const_nhds (x := Real.log ρ)).add
          ((hA_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul_const (Real.log (1 - ρ))))
      have heq : 2 * (Real.log ρ + (s - 1) * Real.log (1 - ρ)) = -2 * syrEnt s := by
        unfold syrEnt; dsimp only [ρ]
        have h1ρ : 1 - 1 / s = (s - 1) / s := by field_simp [hs0.ne']
        rw [h1ρ, Real.log_div (by norm_num) hs0.ne', Real.log_one, zero_sub,
            Real.log_div (by linarith : s - 1 ≠ 0) hs0.ne']
        ring
      rwa [heq] at h4
    have hterm5 : Tendsto (fun r : ℕ => 3 * Real.log (s * (r : ℝ)) / (r : ℝ)) atTop (nhds 0) := by
      have hlog_div : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
      have hcomp := hlog_div.comp (Tendsto.const_mul_atTop hs0 tendsto_natCast_atTop_atTop)
      have hmul := (tendsto_const_nhds (x := 3 * s)).mul hcomp
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
      have hrp : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [Function.comp_apply]
      field_simp [hs0.ne', hrp]
    have hall := (((hterm1.add hterm2).add hterm3).add hterm4).sub hterm5
    have hval : θ * Real.log (q : ℝ) + θ * syrEnt s₁ + 2 * (1 - θ) * syrEnt s₂ + -2 * syrEnt s - 0 = 2 * D := by
      have := saddle_exponent_eq_two_geomKL hq3 hs1
      dsimp only [D, ρ, ρstar]; linarith
    rwa [hval] at hall
  -- Eventually: all integer bounds hold AND `D ≤ E r`
  have hev_E : ∀ᶠ r : ℕ in atTop, D ≤ E r :=
    (hE_lim.eventually (Ici_mem_nhds (by linarith : D < 2 * D)))
  have hev_j : ∀ᶠ r : ℕ in atTop, 2 ≤ jf r ∧ jf r + 2 ≤ r := by
    have h1 : ∀ᶠ r : ℕ in atTop, (θ / 2) ≤ (jf r : ℝ) / (r : ℝ) :=
      hj_lim.eventually (Ici_mem_nhds (by linarith))
    have h2 : ∀ᶠ r : ℕ in atTop, (jf r : ℝ) / (r : ℝ) ≤ (1 + θ) / 2 :=
      hj_lim.eventually (Iic_mem_nhds (by linarith))
    filter_upwards [h1, h2, eventually_ge_atTop (Nat.ceil (4 / θ) + Nat.ceil (4 / (1 - θ)) + 2)] with r hr1 hr2 hrb
    have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hlb : 2 ≤ (jf r : ℝ) := by
      have h := (le_div_iff₀ hrp).mp hr1
      have hceil : 4 / θ ≤ (r : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 / θ) ≤ r))
      have : 4 ≤ (r : ℝ) * θ := (div_le_iff₀ hθ0).mp hceil
      linarith
    have hub : (jf r : ℝ) + 2 ≤ (r : ℝ) := by
      have h := (div_le_iff₀ hrp).mp hr2
      have hceil : 4 / (1 - θ) ≤ (r : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 / (1 - θ)) ≤ r))
      have : 4 ≤ (r : ℝ) * (1 - θ) := (div_le_iff₀ (by linarith)).mp hceil
      linarith
    exact ⟨by exact_mod_cast hlb, by exact_mod_cast hub⟩
  have hev_A : ∀ᶠ r : ℕ in atTop, jf r < A1f r ∧ r - jf r < Af r - A1f r ∧ A1f r < Af r ∧ r ≤ Af r := by
    have h1 : ∀ᶠ r : ℕ in atTop, 1 + (s₁ - 1) / 2 ≤ ((A1f r : ℝ) - 1) / ((jf r : ℝ) - 1) :=
      hx1_lim.eventually (Ici_mem_nhds (by linarith))
    have h2 : ∀ᶠ r : ℕ in atTop, 1 + (s₂ - 1) / 2 ≤ ((Af r : ℝ) - (A1f r : ℝ) - 1) / ((r : ℝ) - (jf r : ℝ) - 1) :=
      hx2_lim.eventually (Ici_mem_nhds (by linarith))
    filter_upwards [hev_j, h1, h2, eventually_ge_atTop (Nat.ceil (4 / (s₁ - 1)) + Nat.ceil (4 / (s₂ - 1)) + 4)]
      with r ⟨hj2, hjr2⟩ hr1 hr2 _
    have hjm1_pos : (0 : ℝ) < (jf r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (jf r : ℝ) := by exact_mod_cast hj2
      linarith
    have hrjm1_pos : (0 : ℝ) < (r : ℝ) - (jf r : ℝ) - 1 := by
      have : (jf r : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast hjr2
      linarith
    have hA1_gt : (jf r : ℝ) < (A1f r : ℝ) := by
      have h := (le_div_iff₀ hjm1_pos).mp hr1
      nlinarith
    have hA2_gt : (r : ℝ) - (jf r : ℝ) < (Af r : ℝ) - (A1f r : ℝ) := by
      have h := (le_div_iff₀ hrjm1_pos).mp hr2
      nlinarith
    have hA1_gt_nat : jf r < A1f r := by exact_mod_cast hA1_gt
    have hA1_lt_A : A1f r < Af r := by
      have : (A1f r : ℝ) < (Af r : ℝ) := by linarith
      exact_mod_cast this
    have hA2_gt_nat : r - jf r < Af r - A1f r := by
      have hcast1 : ((r - jf r : ℕ) : ℝ) = (r : ℝ) - (jf r : ℝ) := Nat.cast_sub (by omega)
      have hcast2 : ((Af r - A1f r : ℕ) : ℝ) = (Af r : ℝ) - (A1f r : ℝ) := Nat.cast_sub hA1_lt_A.le
      exact_mod_cast (by linarith : ((r - jf r : ℕ) : ℝ) < ((Af r - A1f r : ℕ) : ℝ))
    exact ⟨hA1_gt_nat, hA2_gt_nat, hA1_lt_A, by omega⟩
  have hev_all := hev_E.and (hev_j.and (hev_A.and (eventually_ge_atTop 2)))
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨r₀, hr₀⟩ := hev_all
  refine ⟨r₀, fun r hr N hrN => ?_⟩
  obtain ⟨hEr, ⟨hj2, hjr2⟩, ⟨hA1_gt, hA2_gt, hA1_lt_A, hrA⟩, hr2⟩ := hr₀ r hr
  have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have h1_le_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  -- Apply `lemma_fixedSum_shared_prefix_lower_bound` + `choose_ge_inv_mul_exp_syrEnt`
  have hlb := lemma_fixedSum_shared_prefix_lower_bound hq hρ0 hρ1 (r := r) (A := Af r) (N := N)
    (j := jf r) (A₁ := A1f r) hrN (by omega) (by omega) (by omega) (by omega)
  have hch1 := choose_ge_inv_mul_exp_syrEnt (n := A1f r - 1) (k := jf r - 1) (by omega) (by omega)
  have hch2 := choose_ge_inv_mul_exp_syrEnt (n := Af r - A1f r - 1) (k := r - jf r - 1) (by omega) (by omega)
  -- Show `exp(E r * r) ≤ LHS of hlb`
  have hA1_pos : (0 : ℝ) < (A1f r : ℝ) := by exact_mod_cast (by omega : 0 < A1f r)
  have hA2_pos : (0 : ℝ) < ((Af r - A1f r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < Af r - A1f r)
  have hA1_le_sr : (A1f r : ℝ) ≤ s * (r : ℝ) :=
    (show (A1f r : ℝ) ≤ (Af r : ℝ) by exact_mod_cast hA1_lt_A.le).trans (Nat.floor_le (by positivity))
  have hA2_le_sr : ((Af r - A1f r : ℕ) : ℝ) ≤ s * (r : ℝ) := by
    have : Af r - A1f r ≤ Af r := Nat.sub_le _ _
    exact (show ((Af r - A1f r : ℕ) : ℝ) ≤ (Af r : ℝ) by exact_mod_cast this).trans (Nat.floor_le (by positivity))
  have hinv_A1 : (s * (r : ℝ))⁻¹ ≤ ((A1f r : ℝ) - 1 + 1)⁻¹ := by
    rw [sub_add_cancel]
    exact inv_anti₀ hA1_pos hA1_le_sr
  have hinv_A2 : (s * (r : ℝ))⁻¹ ≤ ((Af r : ℝ) - (A1f r : ℝ) - 1 + 1)⁻¹ := by
    rw [sub_add_cancel]
    have hA2_eq : (Af r : ℝ) - (A1f r : ℝ) = ((Af r - A1f r : ℕ) : ℝ) := (Nat.cast_sub hA1_lt_A.le).symm
    rw [hA2_eq]
    exact inv_anti₀ hA2_pos hA2_le_sr
  have hcast_j1 : ((jf r - 1 : ℕ) : ℝ) = (jf r : ℝ) - 1 := Nat.cast_sub (by omega)
  have hcast_A1 : ((A1f r - 1 : ℕ) : ℝ) = (A1f r : ℝ) - 1 := Nat.cast_sub (by omega)
  have hcast_rj1 : ((r - jf r - 1 : ℕ) : ℝ) = (r : ℝ) - (jf r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
  have hcast_A2 : ((Af r - A1f r - 1 : ℕ) : ℝ) = (Af r : ℝ) - (A1f r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hA1_lt_A.le]; ring
  have hcast_Ar : ((Af r - r : ℕ) : ℝ) = (Af r : ℝ) - (r : ℝ) := Nat.cast_sub hrA
  have hch1' : (s * (r : ℝ))⁻¹ *
      Real.exp (((jf r : ℝ) - 1) * syrEnt (((A1f r : ℝ) - 1) / ((jf r : ℝ) - 1))) ≤
      (((A1f r - 1).choose (jf r - 1) : ℕ) : ℝ) := by
    rw [hcast_A1, hcast_j1] at hch1
    exact (mul_le_mul_of_nonneg_right hinv_A1 (Real.exp_pos _).le).trans hch1
  have hch2' : (s * (r : ℝ))⁻¹ *
      Real.exp (((r : ℝ) - (jf r : ℝ) - 1) *
        syrEnt (((Af r : ℝ) - (A1f r : ℝ) - 1) / ((r : ℝ) - (jf r : ℝ) - 1))) ≤
      (((Af r - A1f r - 1).choose (r - jf r - 1) : ℕ) : ℝ) := by
    rw [hcast_A2, hcast_rj1] at hch2
    exact (mul_le_mul_of_nonneg_right hinv_A2 (Real.exp_pos _).le).trans hch2
  -- Express `exp(E r * r)` as product of exponentials
  have hExp_eq : Real.exp (E r * (r : ℝ)) =
      (q : ℝ) ^ (jf r) *
      ((s * (r : ℝ))⁻¹ * Real.exp (((jf r : ℝ) - 1) * syrEnt (((A1f r : ℝ) - 1) / ((jf r : ℝ) - 1)))) *
      ((s * (r : ℝ))⁻¹ * Real.exp (((r : ℝ) - (jf r : ℝ) - 1) *
        syrEnt (((Af r : ℝ) - (A1f r : ℝ) - 1) / ((r : ℝ) - (jf r : ℝ) - 1)))) ^ 2 *
      (ρ ^ r * (1 - ρ) ^ (Af r - r)) ^ 2 := by
    have hq_exp : (q : ℝ) ^ (jf r) = Real.exp ((jf r : ℝ) * Real.log (q : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq0]; ring_nf
    have hsr_exp : ((s * (r : ℝ))⁻¹) ^ 3 = Real.exp (-(3 * Real.log (s * (r : ℝ)))) := by
      have hpos : 0 < s * (r : ℝ) := mul_pos hs0 hrp
      have h3 : (3 : ℝ) * Real.log (s * (r : ℝ)) = ((3 : ℕ) : ℝ) * Real.log (s * (r : ℝ)) := by norm_num
      rw [h3, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hpos, inv_pow]
    have hw_exp : (ρ ^ r * (1 - ρ) ^ (Af r - r)) ^ 2 =
        Real.exp (2 * ((r : ℝ) * Real.log ρ + ((Af r : ℝ) - (r : ℝ)) * Real.log (1 - ρ))) := by
      rw [← Real.exp_log (pow_pos (mul_pos (pow_pos hρ0 r) (pow_pos (by linarith) _)) 2)]
      congr 1
      rw [Real.log_pow, Real.log_mul (pow_pos hρ0 r).ne' (pow_pos (by linarith) _).ne',
          Real.log_pow, Real.log_pow, hcast_Ar]
      push_cast; ring
    have hrhs_re : (q : ℝ) ^ (jf r) *
        ((s * (r : ℝ))⁻¹ * Real.exp (((jf r : ℝ) - 1) * syrEnt (((A1f r : ℝ) - 1) / ((jf r : ℝ) - 1)))) *
        ((s * (r : ℝ))⁻¹ * Real.exp (((r : ℝ) - (jf r : ℝ) - 1) *
          syrEnt (((Af r : ℝ) - (A1f r : ℝ) - 1) / ((r : ℝ) - (jf r : ℝ) - 1)))) ^ 2 *
        (ρ ^ r * (1 - ρ) ^ (Af r - r)) ^ 2 =
        (q : ℝ) ^ (jf r) *
        Real.exp (((jf r : ℝ) - 1) * syrEnt (((A1f r : ℝ) - 1) / ((jf r : ℝ) - 1))) *
        (Real.exp (((r : ℝ) - (jf r : ℝ) - 1) *
          syrEnt (((Af r : ℝ) - (A1f r : ℝ) - 1) / ((r : ℝ) - (jf r : ℝ) - 1)))) ^ 2 *
        (ρ ^ r * (1 - ρ) ^ (Af r - r)) ^ 2 *
        ((s * (r : ℝ))⁻¹) ^ 3 := by ring
    rw [hrhs_re, hq_exp, hw_exp, hsr_exp, ← Real.exp_nat_mul,
        ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp only [E]
    push_cast
    field_simp [hrp.ne']
    ring
  have hprod_le : Real.exp (E r * (r : ℝ)) ≤
      (q : ℝ) ^ (jf r) * (((A1f r - 1).choose (jf r - 1) : ℕ) : ℝ) *
        ((((Af r - A1f r - 1).choose (r - jf r - 1) : ℕ) : ℝ)) ^ 2 *
        (ρ ^ r * (1 - ρ) ^ (Af r - r)) ^ 2 := by
    rw [hExp_eq]
    have hsq : ((s * (r : ℝ))⁻¹ * Real.exp (((r : ℝ) - (jf r : ℝ) - 1) *
          syrEnt (((Af r : ℝ) - (A1f r : ℝ) - 1) / ((r : ℝ) - (jf r : ℝ) - 1)))) ^ 2 ≤
        ((((Af r - A1f r - 1).choose (r - jf r - 1) : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hch2' 2
    have h12 : (q : ℝ) ^ (jf r) *
        ((s * (r : ℝ))⁻¹ * Real.exp (((jf r : ℝ) - 1) * syrEnt (((A1f r : ℝ) - 1) / ((jf r : ℝ) - 1)))) ≤
        (q : ℝ) ^ (jf r) * (((A1f r - 1).choose (jf r - 1) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hch1' (by positivity)
    have h123 : (q : ℝ) ^ (jf r) *
        ((s * (r : ℝ))⁻¹ * Real.exp (((jf r : ℝ) - 1) * syrEnt (((A1f r : ℝ) - 1) / ((jf r : ℝ) - 1)))) *
        ((s * (r : ℝ))⁻¹ * Real.exp (((r : ℝ) - (jf r : ℝ) - 1) *
          syrEnt (((Af r : ℝ) - (A1f r : ℝ) - 1) / ((r : ℝ) - (jf r : ℝ) - 1)))) ^ 2 ≤
        (q : ℝ) ^ (jf r) * (((A1f r - 1).choose (jf r - 1) : ℕ) : ℝ) *
        ((((Af r - A1f r - 1).choose (r - jf r - 1) : ℕ) : ℝ)) ^ 2 :=
      mul_le_mul h12 hsq (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right h123 (sq_nonneg _)
  have hrpow_le_one : (r : ℝ) ^ (-(5 : ℝ) / 2) ≤ 1 := by
    have : (r : ℝ) ^ (-(5 : ℝ) / 2) ≤ (r : ℝ) ^ (0 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1_le_r (by norm_num)
    simpa using this
  calc (1 : ℝ) * (r : ℝ) ^ (-(5 : ℝ) / 2) * Real.exp (D * (r : ℝ))
      ≤ 1 * 1 * Real.exp (D * (r : ℝ)) := by
        nlinarith [Real.exp_pos (D * (r : ℝ))]
    _ = Real.exp (D * (r : ℝ)) := by ring
    _ ≤ Real.exp (E r * (r : ℝ)) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hEr hrp.le)
    _ ≤ fixedSumRawL2Sq q (1 / s) r ⌊s * (r : ℝ)⌋₊ N := hprod_le.trans hlb

/-- **Part 1, Corollary (`corollary_raw_SFC_disproved`):**
Direct polynomial-bound refutation of raw `SFC(q, s)` for every odd `q ≥ 3` and every
`s ∈ (s_crit(q), (q + 1)/2)`: for every `B : ℕ` and `C : ℝ`, there exists `r ≥ 1` with
`C * r^B < fixedSumRawL2Sq q (1 / s) r ⌊s r⌋₊ r`. -/
theorem corollary_raw_SFC_disproved {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {s : ℝ} (hs1 : 1 < s) (hs_crit : Real.log (q : ℝ) < syrEnt s)
    (hs_hi : s < ((q : ℝ) + 1) / 2) (B : ℕ) (C : ℝ) :
    ∃ r : ℕ, 1 ≤ r ∧ C * (r : ℝ) ^ B < fixedSumRawL2Sq q (1 / s) r ⌊s * (r : ℝ)⌋₊ r := by
  obtain ⟨c, c₁, hc, hc₁, r₀, hblow⟩ := theorem_raw_SFC_exponential_blowup hq hq3 hs1 hs_crit hs_hi
  -- `c * r^(-5/2) * exp(c₁ r) / r^B → +∞` as `r → ∞`
  have hlim : Tendsto (fun r : ℕ => c * (r : ℝ) ^ (-(5 : ℝ) / 2) * Real.exp (c₁ * (r : ℝ)) / (r : ℝ) ^ B)
      atTop atTop := by
    have hpow : Tendsto (fun x : ℝ => Real.exp x / x ^ (B + 3)) atTop atTop :=
      Real.tendsto_exp_div_pow_atTop (B + 3)
    have hcomp := hpow.comp (Tendsto.const_mul_atTop hc₁ tendsto_natCast_atTop_atTop)
    have hconst : Tendsto (fun r : ℕ => (c * c₁ ^ (B + 3)) *
        (Real.exp (c₁ * (r : ℝ)) / (c₁ * (r : ℝ)) ^ (B + 3))) atTop atTop :=
      Tendsto.const_mul_atTop (mul_pos hc (pow_pos hc₁ _)) hcomp
    refine tendsto_atTop_mono' atTop ?_ hconst
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hrp : (0 : ℝ) < (r : ℝ) := by linarith
    have hpow_le : (r : ℝ) ^ (-(3 : ℝ)) ≤ (r : ℝ) ^ (-(5 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
    have hrew : (c * c₁ ^ (B + 3)) * (Real.exp (c₁ * (r : ℝ)) / (c₁ * (r : ℝ)) ^ (B + 3)) =
        c * (r : ℝ) ^ (-(3 : ℝ)) * Real.exp (c₁ * (r : ℝ)) / (r : ℝ) ^ B := by
      rw [mul_pow, Real.rpow_neg hrp.le, Real.rpow_ofNat, pow_add]
      field_simp [hc₁.ne', hrp.ne']; ring
    rw [hrew]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hc.le) (Real.exp_pos _).le
  have hev := (hlim.eventually_gt_atTop C).and (eventually_ge_atTop (max r₀ 1))
  obtain ⟨r, hgt, hrmax⟩ := hev.exists
  have hr1 : 1 ≤ r := le_trans (le_max_right _ _) hrmax
  have hrr0 : r₀ ≤ r := le_trans (le_max_left _ _) hrmax
  have hrp : (0 : ℝ) < (r : ℝ) ^ B := pow_pos (by exact_mod_cast hr1) B
  refine ⟨r, hr1, ?_⟩
  have h1 : C * (r : ℝ) ^ B < c * (r : ℝ) ^ (-(5 : ℝ) / 2) * Real.exp (c₁ * (r : ℝ)) :=
    (lt_div_iff₀ hrp).mp hgt
  exact lt_of_lt_of_le h1 (hblow r hrr0 r le_rfl)

/-! ## Part 2: Deterministic 2-Step Tail Hits, Zero-Wraparound-on-`{1, 2, 3}`, & Unconditional Bounded-Wraparound Exponential Decay -/

/-! ### Section 2.1: Symmetric Modulo `symMod`, Exact `3`-Adic Walk `walkV` / `walkY`, & Wraparound Integer `wrapK` -/

/-- Symmetric residue of `x : ℤ` modulo `M : ℕ`, lying in `(-M/2, M/2]` (strict `(-M/2, M/2)` for odd `M`). -/
def symMod (x : ℤ) (M : ℕ) : ℤ :=
  let r := x % (M : ℤ)
  if 2 * r > (M : ℤ) then r - (M : ℤ) else r

lemma symMod_dvd_sub (x : ℤ) (M : ℕ) : (M : ℤ) ∣ symMod x M - x := by
  unfold symMod; dsimp only
  have hdiv : (M : ℤ) ∣ x % (M : ℤ) - x := by
    refine ⟨-(x / (M : ℤ)), ?_⟩
    have := Int.emod_add_mul_ediv x (M : ℤ)
    linarith
  split_ifs
  · have : x % (M : ℤ) - (M : ℤ) - x = (x % (M : ℤ) - x) - (M : ℤ) := by ring
    rw [this]; exact dvd_sub hdiv dvd_rfl
  · exact hdiv

lemma symMod_bounds_odd (x : ℤ) {M : ℕ} (hM : Odd M) :
    -(M : ℤ) < 2 * symMod x M ∧ 2 * symMod x M < (M : ℤ) := by
  obtain ⟨t, ht⟩ := hM
  have hMpos : (0 : ℤ) < (M : ℤ) := by omega
  have h0 : 0 ≤ x % (M : ℤ) := Int.emod_nonneg x hMpos.ne'
  have hlt : x % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos x hMpos
  unfold symMod; dsimp only
  split_ifs with h <;> omega

lemma symMod_one (x : ℤ) : symMod x 1 = 0 := by
  unfold symMod; simp

lemma symMod_eq_self_of_bounds {x : ℤ} {M : ℕ} (hlo : -(M : ℤ) < 2 * x) (hhi : 2 * x < (M : ℤ)) :
    symMod x M = x := by
  have hMpos : (0 : ℤ) < (M : ℤ) := by omega
  unfold symMod; dsimp only
  by_cases hx : 0 ≤ x
  · have hmod : x % (M : ℤ) = x := Int.emod_eq_of_lt hx (by omega)
    rw [hmod, ite_eq_right (by omega)]
  · have hmod : x % (M : ℤ) = x + (M : ℤ) := by
      have h1 : (x + (M : ℤ)) % (M : ℤ) = x % (M : ℤ) := Int.add_emod_right x (M : ℤ)
      rw [← h1, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod, ite_eq_left (by omega)]; ring

lemma symMod_not_dvd_three {x : ℤ} {M : ℕ} (h3M : 3 ∣ M) (h3x : ¬ (3 : ℤ) ∣ x) :
    ¬ (3 : ℤ) ∣ symMod x M := by
  intro hd
  have hM : (3 : ℤ) ∣ (M : ℤ) := by exact_mod_cast h3M
  have hsub : (3 : ℤ) ∣ symMod x M - x := dvd_trans hM (symMod_dvd_sub x M)
  have hx : (3 : ℤ) ∣ x := by
    have : x = symMod x M - (symMod x M - x) := by ring
    rw [this]; exact dvd_sub hd hsub
  exact h3x hx

/-- Canonical integer representative of `2⁻¹ mod 3^k`. -/
def invTwoZ (k : ℕ) : ℤ :=
  ((invTwo (3 ^ k)).val : ℤ)

lemma two_mul_invTwoZ_mod (k : ℕ) : ((3 ^ k : ℕ) : ℤ) ∣ 2 * invTwoZ k - 1 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold invTwoZ
  rw [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one,
      ZMod.natCast_zmod_val, two_mul_invTwo ((by decide : Odd 3).pow), sub_self]

lemma invTwoZ_cast_zmod (k : ℕ) : (invTwoZ k : ZMod (3 ^ k)) = invTwo (3 ^ k) := by
  unfold invTwoZ; rw [Int.cast_natCast, ZMod.natCast_zmod_val]

lemma not_dvd_three_invTwoZ {k : ℕ} (hk : 1 ≤ k) : ¬ (3 : ℤ) ∣ invTwoZ k := by
  intro hd
  have h3k : (3 : ℤ) ∣ ((3 ^ k : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self 3 (by omega)
  have h1 : (3 : ℤ) ∣ 2 * invTwoZ k - 1 := dvd_trans h3k (two_mul_invTwoZ_mod k)
  have h2 : (3 : ℤ) ∣ 2 * invTwoZ k := dvd_mul_of_dvd_right hd 2
  have h3 : (3 : ℤ) ∣ (1 : ℤ) := by
    have : (1 : ℤ) = 2 * invTwoZ k - (2 * invTwoZ k - 1) := by ring
    rw [this]; exact dvd_sub h2 h1
  omega

/-- Exact integer `3`-adic Fourier walk `v_t(m, u, b) = (2^{-S_t} u) mod_sym 3^{m - t}`. -/
def walkV (m : ℕ) (u : ℤ) (b : Fin m → ℕ+) (t : ℕ) : ℤ :=
  symMod (u * (invTwoZ (m - t)) ^ (wordPrefixSum b t)) (3 ^ (m - t))

/-- Exact normalized `3`-adic Fourier walk `y_t(m, u, b) = v_t / 3^{m - t} ∈ (-1/2, 1/2)`. -/
noncomputable def walkY (m : ℕ) (u : ℤ) (b : Fin m → ℕ+) (t : ℕ) : ℝ :=
  (walkV m u b t : ℝ) / (3 : ℝ) ^ (m - t)

lemma walkV_m (m : ℕ) (u : ℤ) (b : Fin m → ℕ+) : walkV m u b m = 0 := by
  unfold walkV; rw [Nat.sub_self, pow_zero, symMod_one]

lemma walkV_zero (m : ℕ) (u : ℤ) (b : Fin m → ℕ+) : walkV m u b 0 = symMod u (3 ^ m) := by
  unfold walkV
  have hS0 : wordPrefixSum b 0 = 0 := by unfold wordPrefixSum; simp
  rw [Nat.sub_zero, hS0, pow_zero, mul_one]

lemma walkV_not_dvd_three {m : ℕ} {u : ℤ} (hu : ¬ (3 : ℤ) ∣ u) (b : Fin m → ℕ+) {t : ℕ} (ht : t < m) :
    ¬ (3 : ℤ) ∣ walkV m u b t := by
  unfold walkV
  have hmt : 1 ≤ m - t := by omega
  have h3d : 3 ∣ 3 ^ (m - t) := dvd_pow_self 3 (by omega)
  refine symMod_not_dvd_three h3d ?_
  intro hd
  have hp : Prime (3 : ℤ) := Int.prime_three
  rcases hp.dvd_or_dvd hd with h1 | h2
  · exact hu h1
  · exact not_dvd_three_invTwoZ hmt (hp.dvd_of_dvd_pow h2)

lemma wordPrefixSum_step {m : ℕ} (b : Fin m → ℕ+) (i : Fin m) :
    wordPrefixSum b (i.1 + 1) = wordPrefixSum b i.1 + (b i : ℕ) := by
  unfold wordPrefixSum
  have hsplit : ∀ j : Fin m,
      (if j.1 < i.1 + 1 then (b j : ℕ) else 0) =
        (if j.1 < i.1 then (b j : ℕ) else 0) + (if j = i then (b j : ℕ) else 0) := by
    intro j
    by_cases hlt : j.1 < i.1
    · have hlt1 : j.1 < i.1 + 1 := by omega
      have hne : j ≠ i := fun h => by subst h; omega
      simp [hlt, hlt1, hne]
    · by_cases heq : j = i
      · subst heq; simp
      · have hne_val : j.1 ≠ i.1 := fun h => heq (Fin.ext h)
        have hnot1 : ¬ j.1 < i.1 + 1 := by omega
        simp [hlt, hnot1, heq]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  simp

/-- Exact congruence `3^{m - 1 - i} ∣ 2^{b_i} v_{i+1} - v_i` in `ℤ`. -/
lemma three_pow_dvd_walkV_step_diff {m : ℕ} (u : ℤ) (b : Fin m → ℕ+) (i : Fin m) :
    ((3 ^ (m - 1 - i.1) : ℕ) : ℤ) ∣
      (2 : ℤ) ^ (b i : ℕ) * walkV m u b (i.1 + 1) - walkV m u b i.1 := by
  set k := m - 1 - i.1
  have hk1 : m - (i.1 + 1) = k := by omega
  have hk2 : m - i.1 = k + 1 := by omega
  have h3k_odd : Odd (3 ^ k) := (by decide : Odd 3).pow
  have h3k1_odd : Odd (3 ^ (k + 1)) := (by decide : Odd 3).pow
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  -- Cast `walkV (i+1)` and `walkV i` into `ZMod (3^k)`
  have hv1 : (walkV m u b (i.1 + 1) : ZMod (3 ^ k)) =
      (u : ZMod (3 ^ k)) * (invTwo (3 ^ k)) ^ wordPrefixSum b (i.1 + 1) := by
    unfold walkV
    have hd : ((3 ^ k : ℕ) : ℤ) ∣
        symMod (u * invTwoZ (m - (i.1 + 1)) ^ wordPrefixSum b (i.1 + 1)) (3 ^ (m - (i.1 + 1))) -
          u * invTwoZ (m - (i.1 + 1)) ^ wordPrefixSum b (i.1 + 1) := by
      rw [hk1]; exact symMod_dvd_sub _ _
    have h0 : ((symMod (u * invTwoZ (m - (i.1 + 1)) ^ wordPrefixSum b (i.1 + 1)) (3 ^ (m - (i.1 + 1))) -
        u * invTwoZ (m - (i.1 + 1)) ^ wordPrefixSum b (i.1 + 1) : ℤ) : ZMod (3 ^ k)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    rw [Int.cast_sub, sub_eq_zero] at h0
    rw [h0, Int.cast_mul, Int.cast_pow, hk1, invTwoZ_cast_zmod]
  have hv0 : (walkV m u b i.1 : ZMod (3 ^ k)) =
      (u : ZMod (3 ^ k)) * (invTwo (3 ^ k)) ^ wordPrefixSum b i.1 := by
    unfold walkV
    have hd1 : ((3 ^ k : ℕ) : ℤ) ∣ ((3 ^ (k + 1) : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_dvd_pow 3 (Nat.le_succ k)
    have hd : ((3 ^ k : ℕ) : ℤ) ∣
        symMod (u * invTwoZ (m - i.1) ^ wordPrefixSum b i.1) (3 ^ (m - i.1)) -
          u * invTwoZ (m - i.1) ^ wordPrefixSum b i.1 := by
      rw [hk2]; exact dvd_trans hd1 (symMod_dvd_sub _ _)
    have h0 : ((symMod (u * invTwoZ (m - i.1) ^ wordPrefixSum b i.1) (3 ^ (m - i.1)) -
        u * invTwoZ (m - i.1) ^ wordPrefixSum b i.1 : ℤ) : ZMod (3 ^ k)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    rw [Int.cast_sub, sub_eq_zero] at h0
    rw [h0, Int.cast_mul, Int.cast_pow, hk2]
    have hinv_proj : (invTwoZ (k + 1) : ZMod (3 ^ k)) = invTwo (3 ^ k) := by
      have hcast := castHom_invTwo (Nat.pow_dvd_pow 3 (Nat.le_succ k)) h3k_odd h3k1_odd
      rw [← hcast, ← invTwoZ_cast_zmod (k + 1), map_intCast]
    rw [hinv_proj]
  rw [hv1, hv0, wordPrefixSum_step b i, pow_add]
  calc (2 : ZMod (3 ^ k)) ^ (b i : ℕ) *
        ((u : ZMod (3 ^ k)) * (invTwo (3 ^ k) ^ wordPrefixSum b i.1 * invTwo (3 ^ k) ^ (b i : ℕ))) -
        (u : ZMod (3 ^ k)) * invTwo (3 ^ k) ^ wordPrefixSum b i.1
      = ((2 : ZMod (3 ^ k)) ^ (b i : ℕ) * invTwo (3 ^ k) ^ (b i : ℕ)) *
          ((u : ZMod (3 ^ k)) * invTwo (3 ^ k) ^ wordPrefixSum b i.1) -
        (u : ZMod (3 ^ k)) * invTwo (3 ^ k) ^ wordPrefixSum b i.1 := by ring
    _ = 0 := by rw [pow_two_mul_pow_invTwo h3k_odd, one_mul, sub_self]

/-- Exact integer wraparound `k_{i+1}(m, u, b) = (2^{b_i} v_{i+1} - v_i) / 3^{m - 1 - i} ∈ ℤ`. -/
def wrapK (m : ℕ) (u : ℤ) (b : Fin m → ℕ+) (i : Fin m) : ℤ :=
  ((2 : ℤ) ^ (b i : ℕ) * walkV m u b (i.1 + 1) - walkV m u b i.1) / ((3 ^ (m - 1 - i.1) : ℕ) : ℤ)

lemma walkV_step_eq (m : ℕ) (u : ℤ) (b : Fin m → ℕ+) (i : Fin m) :
    (2 : ℤ) ^ (b i : ℕ) * walkV m u b (i.1 + 1) - walkV m u b i.1 =
      ((3 ^ (m - 1 - i.1) : ℕ) : ℤ) * wrapK m u b i := by
  unfold wrapK
  exact (Int.mul_ediv_cancel' (three_pow_dvd_walkV_step_diff u b i)).symm

lemma walkY_step_eq (m : ℕ) (u : ℤ) (b : Fin m → ℕ+) (i : Fin m) :
    (2 : ℝ) ^ (b i : ℕ) * walkY m u b (i.1 + 1) - 3 * walkY m u b i.1 = (wrapK m u b i : ℝ) := by
  unfold walkY
  have h1 : m - (i.1 + 1) = m - 1 - i.1 := by omega
  have h2 : m - i.1 = (m - 1 - i.1) + 1 := by omega
  have h3ne : (3 : ℝ) ^ (m - 1 - i.1) ≠ 0 := by positivity
  rw [h1, h2, pow_succ]
  have hveq : ((2 : ℝ) ^ (b i : ℕ) * (walkV m u b (i.1 + 1) : ℝ) - (walkV m u b i.1 : ℝ)) =
      (3 : ℝ) ^ (m - 1 - i.1) * (wrapK m u b i : ℝ) := by
    have := congrArg (Int.cast (R := ℝ)) (walkV_step_eq m u b i)
    push_cast at this; exact this
  field_simp [h3ne]
  linarith

/-! ### Section 2.2: Deterministic 2-Step Tail Hits, Zero-Wraparound-on-`{1,2,3}`, Telescoping, & Segment Cap -/

/-- **Part 2, Headline Theorem 1 (`theorem_deterministic_two_step_tail_hits`):**
For EVERY `m ≥ 2`, EVERY `u : ℤ` with `¬ (3 ∣ u)`, and EVERY word `b : Fin m → ℕ+`:
`|y_{m-1}| = 1/3`, `k_m ∈ {1, -1}`, and `1/9 ≤ |y_{m-2}|` (strictly `> 1/12`). -/
theorem theorem_deterministic_two_step_tail_hits {m : ℕ} (hm : 2 ≤ m) {u : ℤ} (hu : ¬ (3 : ℤ) ∣ u)
    (b : Fin m → ℕ+) :
    |walkY m u b (m - 1)| = 1 / 3 ∧
    (wrapK m u b ⟨m - 1, by omega⟩ = 1 ∨ wrapK m u b ⟨m - 1, by omega⟩ = -1) ∧
    (1 : ℝ) / 9 ≤ |walkY m u b (m - 2)| ∧
    (1 : ℝ) / 12 < |walkY m u b (m - 2)| := by
  -- Step 1: `walkV (m - 1) = ±1`
  have hnot3_1 : ¬ (3 : ℤ) ∣ walkV m u b (m - 1) := walkV_not_dvd_three hu b (by omega)
  have hbdd_1 : -(3 : ℤ) < 2 * walkV m u b (m - 1) ∧ 2 * walkV m u b (m - 1) < (3 : ℤ) := by
    unfold walkV
    have hpow : 3 ^ (m - (m - 1)) = 3 := by rw [show m - (m - 1) = 1 by omega, pow_one]
    rw [hpow]
    exact symMod_bounds_odd _ (by decide : Odd 3)
  have hv1_pm : walkV m u b (m - 1) = 1 ∨ walkV m u b (m - 1) = -1 := by
    have hne0 : walkV m u b (m - 1) ≠ 0 := fun h0 => hnot3_1 (by rw [h0]; exact dvd_zero 3)
    omega
  have hy1 : |walkY m u b (m - 1)| = 1 / 3 := by
    unfold walkY
    rw [show m - (m - 1) = 1 by omega, pow_one, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    rcases hv1_pm with h | h <;> rw [h] <;> norm_num
  -- Step 2: `wrapK (m - 1) = -walkV (m - 1) ∈ {1, -1}`
  have hkm : wrapK m u b ⟨m - 1, by omega⟩ = 1 ∨ wrapK m u b ⟨m - 1, by omega⟩ = -1 := by
    have hstep := walkV_step_eq m u b ⟨m - 1, by omega⟩
    simp only [Nat.sub_add_cancel (by omega : 1 ≤ m), show m - 1 - (m - 1) = 0 by omega,
      pow_zero, Nat.cast_one, one_mul, walkV_m, mul_zero, zero_sub] at hstep
    rcases hv1_pm with h | h <;> rw [h] at hstep
    · right; omega
    · left; omega
  -- Step 3: `walkV (m - 2) ≠ 0`, hence `|walkY (m - 2)| ≥ 1/9 > 1/12`
  have hnot3_2 : ¬ (3 : ℤ) ∣ walkV m u b (m - 2) := walkV_not_dvd_three hu b (by omega)
  have hv2_ne0 : walkV m u b (m - 2) ≠ 0 := fun h0 => hnot3_2 (by rw [h0]; exact dvd_zero 3)
  have hv2_abs : (1 : ℝ) ≤ |(walkV m u b (m - 2) : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |walkV m u b (m - 2)| := Int.one_le_abs hv2_ne0
    exact_mod_cast h1
  have hy2 : (1 : ℝ) / 9 ≤ |walkY m u b (m - 2)| := by
    unfold walkY
    rw [show m - (m - 2) = 2 by omega, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3 ^ 2)]
    norm_num; linarith
  exact ⟨hy1, hkm, hy2, by linarith⟩

/-- **Part 2, Headline Theorem 2 (`theorem_zero_wraparound_on_123`):**
Whenever `|y_{i}| < 1/12`, `|y_{i+1}| < 1/12`, and `b_i ∈ {1, 2, 3}`, `wrapK m u b i = 0` identically! -/
theorem theorem_zero_wraparound_on_123 {m : ℕ} (u : ℤ) (b : Fin m → ℕ+) (i : Fin m)
    (hy0 : |walkY m u b i.1| < 1 / 12) (hy1 : |walkY m u b (i.1 + 1)| < 1 / 12)
    (hb : (b i : ℕ) ≤ 3) :
    wrapK m u b i = 0 ∧
    (2 : ℤ) ^ (b i : ℕ) * walkV m u b (i.1 + 1) = walkV m u b i.1 ∧
    (2 : ℝ) ^ (b i : ℕ) * walkY m u b (i.1 + 1) = 3 * walkY m u b i.1 := by
  have hpow_le : (2 : ℝ) ^ (b i : ℕ) ≤ 8 := by
    have h1 : (2 : ℕ) ^ (b i : ℕ) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hb
    exact_mod_cast h1
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (b i : ℕ) := by positivity
  have habs : |(wrapK m u b i : ℝ)| < 1 := by
    rw [← walkY_step_eq m u b i]
    calc |(2 : ℝ) ^ (b i : ℕ) * walkY m u b (i.1 + 1) - 3 * walkY m u b i.1|
        ≤ |(2 : ℝ) ^ (b i : ℕ) * walkY m u b (i.1 + 1)| + |3 * walkY m u b i.1| := abs_sub _ _
      _ = (2 : ℝ) ^ (b i : ℕ) * |walkY m u b (i.1 + 1)| + 3 * |walkY m u b i.1| := by
          rw [abs_mul, abs_mul, abs_of_pos hpow_pos, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ < 8 * (1 / 12) + 3 * (1 / 12) := by nlinarith [abs_nonneg (walkY m u b (i.1 + 1))]
      _ < 1 := by norm_num
  have hk0 : wrapK m u b i = 0 := by
    have hlt : |wrapK m u b i| < 1 := by exact_mod_cast habs
    rcases abs_lt.mp hlt with ⟨h1, h2⟩
    omega
  have hv : (2 : ℤ) ^ (b i : ℕ) * walkV m u b (i.1 + 1) = walkV m u b i.1 := by
    have := walkV_step_eq m u b i
    rw [hk0, mul_zero] at this; omega
  have hy : (2 : ℝ) ^ (b i : ℕ) * walkY m u b (i.1 + 1) = 3 * walkY m u b i.1 := by
    have := walkY_step_eq m u b i
    rw [hk0, Int.cast_zero] at this; linarith
  exact ⟨hk0, hv, hy⟩

/-- **Part 2, Headline Theorem 3 (`theorem_telescoping_wraparound_identity`):**
Exact global telescoping wraparound identity `-v_0 = ∑_{i < m} 3^{m - 1 - i} 2^{S_i} k_{i+1}`. -/
theorem theorem_telescoping_wraparound_identity (m : ℕ) (u : ℤ) (b : Fin m → ℕ+) :
    -walkV m u b 0 =
      ∑ i : Fin m, (3 : ℤ) ^ (m - 1 - i.1) * (2 : ℤ) ^ (wordPrefixSum b i.1) * wrapK m u b i := by
  have hterm : ∀ i : Fin m,
      (3 : ℤ) ^ (m - 1 - i.1) * (2 : ℤ) ^ (wordPrefixSum b i.1) * wrapK m u b i =
        (2 : ℤ) ^ (wordPrefixSum b (i.1 + 1)) * walkV m u b (i.1 + 1) -
        (2 : ℤ) ^ (wordPrefixSum b i.1) * walkV m u b i.1 := by
    intro i
    have hstep := walkV_step_eq m u b i
    rw [Nat.cast_pow, Nat.cast_ofNat] at hstep
    rw [wordPrefixSum_step b i, pow_add]
    calc (3 : ℤ) ^ (m - 1 - i.1) * (2 : ℤ) ^ wordPrefixSum b i.1 * wrapK m u b i
        = (2 : ℤ) ^ wordPrefixSum b i.1 * ((3 : ℤ) ^ (m - 1 - i.1) * wrapK m u b i) := by ring
      _ = (2 : ℤ) ^ wordPrefixSum b i.1 * ((2 : ℤ) ^ (b i : ℕ) * walkV m u b (i.1 + 1) - walkV m u b i.1) := by
            rw [← hstep]
      _ = _ := by ring
  simp_rw [hterm]
  have htel : ∀ k : ℕ, k ≤ m →
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k),
        ((2 : ℤ) ^ (wordPrefixSum b (i.1 + 1)) * walkV m u b (i.1 + 1) -
         (2 : ℤ) ^ (wordPrefixSum b i.1) * walkV m u b i.1)) =
      (2 : ℤ) ^ (wordPrefixSum b k) * walkV m u b k - (2 : ℤ) ^ (wordPrefixSum b 0) * walkV m u b 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.univ.filter (fun i : Fin m => i.1 < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin m => i.1 < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨k, hk⟩ : Fin m) ∉ Finset.univ.filter (fun i : Fin m => i.1 < k) := by
        simp
      rw [hsplit, Finset.sum_insert hnotmem, ih (by omega)]
      ring
  have hall : Finset.univ.filter (fun i : Fin m => i.1 < m) = Finset.univ := by
    ext i; simp
  have hm_eq := htel m le_rfl
  rw [hall] at hm_eq
  rw [hm_eq, walkV_m, mul_zero, zero_sub]
  have hS0 : wordPrefixSum b 0 = 0 := by unfold wordPrefixSum; simp
  rw [hS0, pow_zero, one_mul]

/-- Corollary of `theorem_telescoping_wraparound_identity` when `u` is already in `(-3^m/2, 3^m/2)`. -/
theorem theorem_telescoping_wraparound_identity_sym (m : ℕ) {u : ℤ}
    (hlo : -((3 ^ m : ℕ) : ℤ) < 2 * u) (hhi : 2 * u < ((3 ^ m : ℕ) : ℤ)) (b : Fin m → ℕ+) :
    -u = ∑ i : Fin m, (3 : ℤ) ^ (m - 1 - i.1) * (2 : ℤ) ^ (wordPrefixSum b i.1) * wrapK m u b i := by
  rw [← theorem_telescoping_wraparound_identity m u b, walkV_zero, symMod_eq_self_of_bounds hlo hhi]

lemma wordPrefixSum_mono {m : ℕ} (b : Fin m → ℕ+) {a c : ℕ} (hac : a ≤ c) :
    wordPrefixSum b a ≤ wordPrefixSum b c := by
  unfold wordPrefixSum
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs <;> omega

/-- **Part 2, Headline Theorem 4 (`theorem_hit_independent_zero_wraparound_segment_cap`):**
On EVERY zero-wraparound interval `[a, c)` (`a ≤ c ≤ m - 2`), regardless of hits,
`2^{S_c - S_a} * v_c = v_a` in `ℤ`, `2^{S_c - S_a + 1} < 3^{m - a}`, and
`(S_c - S_a : ℝ) < (m - a) * log₂ 3 - 1`. -/
theorem theorem_hit_independent_zero_wraparound_segment_cap {m : ℕ} (hm : 2 ≤ m)
    {u : ℤ} (hu : ¬ (3 : ℤ) ∣ u) (b : Fin m → ℕ+) {a c : ℕ} (hac : a ≤ c) (hcm : c ≤ m - 2)
    (hzero : ∀ i : Fin m, a ≤ i.1 → i.1 < c → wrapK m u b i = 0) :
    (2 : ℤ) ^ (wordPrefixSum b c - wordPrefixSum b a) * walkV m u b c = walkV m u b a ∧
    2 ^ (wordPrefixSum b c - wordPrefixSum b a + 1) < 3 ^ (m - a) ∧
    ((wordPrefixSum b c - wordPrefixSum b a : ℕ) : ℝ) < ((m - a : ℕ) : ℝ) * Real.logb 2 3 - 1 := by
  have hint : (2 : ℤ) ^ (wordPrefixSum b c - wordPrefixSum b a) * walkV m u b c = walkV m u b a := by
    induction c, hac using Nat.le_induction with
    | base => simp
    | succ k hka ih =>
      have hk_lt : k < m := by omega
      have hk_zero : wrapK m u b ⟨k, hk_lt⟩ = 0 := hzero ⟨k, hk_lt⟩ hka (Nat.lt_succ_self k)
      have hstep := walkV_step_eq m u b ⟨k, hk_lt⟩
      rw [hk_zero, mul_zero, sub_eq_zero] at hstep
      have hpre := wordPrefixSum_step b ⟨k, hk_lt⟩
      dsimp only at hpre
      have hmono := wordPrefixSum_mono b hka
      have hsub : wordPrefixSum b (k + 1) - wordPrefixSum b a =
          (wordPrefixSum b k - wordPrefixSum b a) + (b ⟨k, hk_lt⟩ : ℕ) := by omega
      rw [hsub, pow_add, mul_assoc, hstep]
      exact ih (by omega) (fun i hi1 hi2 => hzero i hi1 (by omega))
  -- Pure integer bound `2^{S_c - S_a + 1} < 3^{m - a}`
  have hvc_ne0 : walkV m u b c ≠ 0 := fun h0 =>
    walkV_not_dvd_three hu b (t := c) (by omega) (by rw [h0]; exact dvd_zero 3)
  have hvc_abs : (1 : ℤ) ≤ |walkV m u b c| := Int.one_le_abs hvc_ne0
  have hva_bdd : 2 * |walkV m u b a| < ((3 ^ (m - a) : ℕ) : ℤ) := by
    have h := symMod_bounds_odd (M := 3 ^ (m - a))
      (u * (invTwoZ (m - a)) ^ (wordPrefixSum b a)) ((by decide : Odd 3).pow)
    change -((3 ^ (m - a) : ℕ) : ℤ) < 2 * walkV m u b a ∧ 2 * walkV m u b a < ((3 ^ (m - a) : ℕ) : ℤ) at h
    have h1 : |2 * walkV m u b a| < ((3 ^ (m - a) : ℕ) : ℤ) := abs_lt.mpr h
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)] at h1
    exact h1
  have hpow_nat : 2 ^ (wordPrefixSum b c - wordPrefixSum b a + 1) < 3 ^ (m - a) := by
    have h1 : (2 : ℤ) ^ (wordPrefixSum b c - wordPrefixSum b a) ≤ |walkV m u b a| := by
      rw [← hint, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ (wordPrefixSum b c - wordPrefixSum b a))]
      exact le_mul_of_one_le_right (by positivity) hvc_abs
    have h2 : (2 : ℤ) ^ (wordPrefixSum b c - wordPrefixSum b a + 1) < ((3 ^ (m - a) : ℕ) : ℤ) := by
      rw [pow_succ']; linarith
    exact_mod_cast h2
  -- Logarithmic form
  have hlog : ((wordPrefixSum b c - wordPrefixSum b a : ℕ) : ℝ) < ((m - a : ℕ) : ℝ) * Real.logb 2 3 - 1 := by
    have hreal : (2 : ℝ) ^ (wordPrefixSum b c - wordPrefixSum b a + 1) < (3 : ℝ) ^ (m - a) := by
      exact_mod_cast hpow_nat
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hln := Real.log_lt_log (by positivity) hreal
    rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one] at hln
    unfold Real.logb
    have hdiv : ((wordPrefixSum b c - wordPrefixSum b a : ℕ) : ℝ) + 1 <
        ((m - a : ℕ) : ℝ) * (Real.log 3 / Real.log 2) := by
      rw [← mul_div_assoc, lt_div_iff₀ hlog2]; exact hln
    linarith
  exact ⟨hint, hpow_nat, hlog⟩

/-! ### Section 2.3: Exact Rate Sequence `cSeq`, Harmonic-Pascal Base Case `r = 0`, & MGF Induction General `r` -/

/-- Set of wraparound indices in `Fin (m - 2)` (steps `1 .. m - 2`). -/
def wrapSet (m : ℕ) (u : ℤ) (b : Fin m → ℕ+) : Finset (Fin (m - 2)) :=
  Finset.univ.filter (fun j : Fin (m - 2) => wrapK m u b ⟨j.1, by omega⟩ ≠ 0)

/-- Number of non-zero wraparounds before the final two steps: `#{t ∈ [1, m - 2] : k_t ≠ 0}`. -/
def wrapCount (m : ℕ) (u : ℤ) (b : Fin m → ℕ+) : ℕ :=
  (wrapSet m u b).card

/-- Probability of an event on `Fin m → ℕ+` under the i.i.d. `Geom(1/2)` product law `pnatWordWeight`. -/
noncomputable def geomProb (m : ℕ) (P : (Fin m → ℕ+) → Prop) : ℝ :=
  ∑' b : Fin m → ℕ+, if P b then pnatWordWeight b else 0

lemma geomProb_nonneg (m : ℕ) (P : (Fin m → ℕ+) → Prop) : 0 ≤ geomProb m P :=
  tsum_nonneg fun b => by split_ifs; exact pnatWordWeight_nonneg b; exact le_rfl

lemma geomProb_le_one (m : ℕ) (P : (Fin m → ℕ+) → Prop) : geomProb m P ≤ 1 := by
  unfold geomProb
  rw [← tsum_pnatWordWeight m]
  exact Summable.tsum_le_tsum (fun b => by split_ifs; exact le_rfl; exact pnatWordWeight_nonneg b)
    (summable_pnatWordWeight_ite m P) (summable_pnatWordWeight m)

lemma geomProb_mono {m : ℕ} {P Q : (Fin m → ℕ+) → Prop} (h : ∀ b, P b → Q b) :
    geomProb m P ≤ geomProb m Q := by
  unfold geomProb
  refine Summable.tsum_le_tsum (fun b => ?_)
    (summable_pnatWordWeight_ite m P) (summable_pnatWordWeight_ite m Q)
  by_cases hP : P b
  · rw [ite_eq_left hP, ite_eq_left (h b hP)]
  · rw [ite_eq_right hP]; split_ifs; exact pnatWordWeight_nonneg b; exact le_rfl

/-- Exact `Geom(1/2)` Cramér rate function `I_Geom(a) = a log 2 + (a - 1) log (a - 1) - a log a`. -/
noncomputable def IGeom (a : ℝ) : ℝ :=
  a * Real.log 2 + (a - 1) * Real.log (a - 1) - a * Real.log a

/-- Exact closed-form bounded-wraparound exponential rate sequence `cSeq r` (Wave 252B Eq. (1.4)). -/
noncomputable def cSeq : ℕ → ℝ
  | 0 => IGeom (Real.logb 2 3)
  | r + 1 => cSeq r - Real.logb 2 3 * Real.log ((1 + Real.exp (cSeq r)) / 2)

lemma logb_two_three_gt : (19 : ℝ) / 12 < Real.logb 2 3 := by
  unfold Real.logb
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_div_iff₀ (by norm_num) hlog2]
  have hpow : (2 : ℝ) ^ 19 < (3 : ℝ) ^ 12 := by norm_num
  have hln := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hln
  push_cast at hln; linarith

lemma logb_two_three_lt : Real.logb 2 3 < (27 : ℝ) / 17 := by
  unfold Real.logb
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_div_iff₀ hlog2 (by norm_num)]
  have hpow : (3 : ℝ) ^ 17 < (2 : ℝ) ^ 27 := by norm_num
  have hln := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hln
  push_cast at hln; linarith

lemma strictAntiOn_IGeom : StrictAntiOn IGeom (Set.Ioo 1 2) := by
  have hderiv : ∀ x ∈ Set.Ioo (1 : ℝ) 2, HasDerivAt IGeom (Real.log (2 * (x - 1) / x)) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hxm : 0 < x - 1 := by linarith [hx.1]
    have hd1 : HasDerivAt (fun y : ℝ => y * Real.log 2) (1 * Real.log 2) x :=
      (hasDerivAt_id x).mul_const _
    have hd2 : HasDerivAt (fun y : ℝ => (y - 1) * Real.log (y - 1))
        (1 * Real.log (x - 1) + (x - 1) * (x - 1)⁻¹) x := by
      have ha : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
      have hb : HasDerivAt (fun y : ℝ => Real.log (y - 1)) (1 / (x - 1)) x := by
        simpa using ha.log hxm.ne'
      convert ha.mul hb using 1; ring
    have hd3 : HasDerivAt (fun y : ℝ => y * Real.log y) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0.ne')
    have hcomb := (hd1.add hd2).sub hd3
    have hval : 1 * Real.log 2 + (1 * Real.log (x - 1) + (x - 1) * (x - 1)⁻¹) - (1 * Real.log x + x * x⁻¹) =
        Real.log (2 * (x - 1) / x) := by
      rw [Real.log_div (by positivity) hx0.ne', Real.log_mul (by norm_num) hxm.ne',
          mul_inv_cancel₀ hxm.ne', mul_inv_cancel₀ hx0.ne']; ring
    rw [hval] at hcomb
    exact hcomb
  refine strictAntiOn_of_deriv_neg (convex_Ioo 1 2)
    (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Ioo] at hx
      rw [(hderiv x hx).deriv]
      have hx1 : 1 < x := hx.1
      have hx2 : x < 2 := hx.2
      exact Real.log_neg (by positivity) ((div_lt_one (by linarith)).mpr (by linarith)))

lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  rw [Real.exp_neg] at h1
  have hpos : 0 < 1 - x := by linarith
  have hexp : 0 < Real.exp x := Real.exp_pos x
  rw [le_inv_comm₀ hexp hpos]
  exact h1

lemma cSeq_zero_gt_one_div_twenty : (1 : ℝ) / 20 < cSeq 0 := by
  change (1 : ℝ) / 20 < IGeom (Real.logb 2 3)
  have hlt : IGeom (27 / 17) < IGeom (Real.logb 2 3) :=
    strictAntiOn_IGeom ⟨by linarith [logb_two_three_gt], by linarith [logb_two_three_lt]⟩
      ⟨by norm_num, by norm_num⟩ logb_two_three_lt
  have hnum : (1 : ℝ) / 20 < IGeom (27 / 17) := by
    unfold IGeom
    have h17 : 17 * ((27 : ℝ) / 17 * Real.log 2 + ((27 : ℝ) / 17 - 1) * Real.log ((27 : ℝ) / 17 - 1) -
        (27 : ℝ) / 17 * Real.log ((27 : ℝ) / 17)) =
        Real.log ((2 : ℝ) ^ 27 * (10 : ℝ) ^ 10 * (17 : ℝ) ^ 17 / (27 : ℝ) ^ 27) := by
      have hsub : (27 : ℝ) / 17 - 1 = 10 / 17 := by norm_num
      rw [hsub, Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
          Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast; ring
    have hexp_ub : Real.exp ((17 : ℝ) / 20) < (2 : ℝ) ^ 27 * (10 : ℝ) ^ 10 * (17 : ℝ) ^ 17 / (27 : ℝ) ^ 27 := by
      have hstep : Real.exp ((17 : ℝ) / 140) ≤ (140 : ℝ) / 123 := by
        have h := exp_le_inv_one_sub (x := (17 : ℝ) / 140) (by norm_num)
        convert h using 1; norm_num
      have hpow : Real.exp ((17 : ℝ) / 20) = (Real.exp ((17 : ℝ) / 140)) ^ 7 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [hpow]
      calc (Real.exp ((17 : ℝ) / 140)) ^ 7
          ≤ ((140 : ℝ) / 123) ^ 7 := pow_le_pow_left₀ (Real.exp_pos _).le hstep 7
        _ < (2 : ℝ) ^ 27 * (10 : ℝ) ^ 10 * (17 : ℝ) ^ 17 / (27 : ℝ) ^ 27 := by norm_num
    have hln := Real.lt_log_iff_exp_lt (by positivity) |>.mpr hexp_ub
    linarith
  linarith

lemma cSeq_zero_lt_three_div_fifty : cSeq 0 < (3 : ℝ) / 50 := by
  change IGeom (Real.logb 2 3) < (3 : ℝ) / 50
  have hlt : IGeom (Real.logb 2 3) < IGeom (19 / 12) :=
    strictAntiOn_IGeom ⟨by norm_num, by norm_num⟩
      ⟨by linarith [logb_two_three_gt], by linarith [logb_two_three_lt]⟩ logb_two_three_gt
  have hnum : IGeom (19 / 12) < (3 : ℝ) / 50 := by
    unfold IGeom
    have h12 : 12 * ((19 : ℝ) / 12 * Real.log 2 + ((19 : ℝ) / 12 - 1) * Real.log ((19 : ℝ) / 12 - 1) -
        (19 : ℝ) / 12 * Real.log ((19 : ℝ) / 12)) =
        Real.log ((2 : ℝ) ^ 19 * (7 : ℝ) ^ 7 * (12 : ℝ) ^ 12 / (19 : ℝ) ^ 19) := by
      have hsub : (19 : ℝ) / 12 - 1 = 7 / 12 := by norm_num
      rw [hsub, Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
          Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast; ring
    have hexp_lb : (2 : ℝ) ^ 19 * (7 : ℝ) ^ 7 * (12 : ℝ) ^ 12 / (19 : ℝ) ^ 19 < Real.exp ((18 : ℝ) / 25) := by
      have hstep : (143 : ℝ) / 125 ≤ Real.exp ((18 : ℝ) / 125) := by
        linarith [Real.add_one_le_exp ((18 : ℝ) / 125)]
      have hpow : Real.exp ((18 : ℝ) / 25) = (Real.exp ((18 : ℝ) / 125)) ^ 5 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [hpow]
      calc (2 : ℝ) ^ 19 * (7 : ℝ) ^ 7 * (12 : ℝ) ^ 12 / (19 : ℝ) ^ 19
          < ((143 : ℝ) / 125) ^ 5 := by norm_num
        _ ≤ (Real.exp ((18 : ℝ) / 125)) ^ 5 := pow_le_pow_left₀ (by norm_num) hstep 5
    have hln := Real.log_lt_iff_lt_exp (by positivity) |>.mpr hexp_lb
    linarith
  linarith

/-- **Part 2, Lemma 5 (`theorem_cSeq_pos_and_strictAnti`):**
For every `r : ℕ`, `0 < cSeq r`, `cSeq (r + 1) ≤ cSeq r / 4`, `cSeq (r + 1) < cSeq r`,
and `cSeq r ≤ cSeq 0 / 4 ^ r`. -/
theorem theorem_cSeq_pos_and_strictAnti :
    ∀ r : ℕ, 0 < cSeq r ∧ cSeq (r + 1) ≤ cSeq r / 4 ∧ cSeq (r + 1) < cSeq r ∧ cSeq r ≤ cSeq 0 / (4 : ℝ) ^ r := by
  set α : ℝ := Real.logb 2 3
  have hα_lo : (19 : ℝ) / 12 < α := logb_two_three_gt
  have hα_hi : α < (27 : ℝ) / 17 := logb_two_three_lt
  let g : ℝ → ℝ := fun c => c - α * Real.log ((1 + Real.exp c) / 2)
  have hg0 : g 0 = 0 := by dsimp only [g]; simp
  have hg_deriv : ∀ c : ℝ, HasDerivAt g (1 - α * Real.exp c / (1 + Real.exp c)) c := by
    intro c
    have hpos : 0 < (1 + Real.exp c) / 2 := by positivity
    have h1 : HasDerivAt (fun x : ℝ => (1 + Real.exp x) / 2) (Real.exp c / 2) c :=
      ((Real.hasDerivAt_exp c).const_add 1).div_const 2
    have h2 : HasDerivAt (fun x : ℝ => Real.log ((1 + Real.exp x) / 2))
        ((Real.exp c / 2) / ((1 + Real.exp c) / 2)) c := h1.log hpos.ne'
    have hsub : HasDerivAt (fun x : ℝ => x - α * Real.log ((1 + Real.exp x) / 2))
        (1 - α * ((Real.exp c / 2) / ((1 + Real.exp c) / 2))) c :=
      (hasDerivAt_id c).sub (h2.const_mul α)
    have hden : 1 + Real.exp c ≠ 0 := by positivity
    have hval : 1 - α * ((Real.exp c / 2) / ((1 + Real.exp c) / 2)) =
        1 - α * Real.exp c / (1 + Real.exp c) := by field_simp [hden]
    rw [hval] at hsub
    exact hsub
  have hstep_bounds : ∀ c : ℝ, 0 < c → c ≤ 3 / 50 → 0 < g c ∧ g c ≤ c / 4 := by
    intro c hc0 hc50
    have hmvt := exists_hasDerivAt_eq_slope g (fun x => 1 - α * Real.exp x / (1 + Real.exp x)) hc0
      (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => hg_deriv x)
    obtain ⟨ξ, ⟨hξ0, hξc⟩, hslope⟩ := hmvt
    rw [hg0, sub_zero, sub_zero] at hslope
    have hgc : g c = (1 - α * Real.exp ξ / (1 + Real.exp ξ)) * c := by
      rw [eq_div_iff hc0.ne'] at hslope; exact hslope.symm
    have hexp_ge1 : 1 ≤ Real.exp ξ := Real.one_le_exp hξ0.le
    have hexp_le : Real.exp ξ ≤ 50 / 47 := by
      have h1 := exp_le_inv_one_sub (x := ξ) (by linarith)
      have h2 : (1 - ξ)⁻¹ ≤ (1 - (3 : ℝ) / 50)⁻¹ :=
        inv_anti₀ (by linarith) (by linarith)
      calc Real.exp ξ ≤ (1 - ξ)⁻¹ := h1
        _ ≤ (1 - (3 : ℝ) / 50)⁻¹ := h2
        _ = 50 / 47 := by norm_num
    have hrat_lo : (1 : ℝ) / 2 ≤ Real.exp ξ / (1 + Real.exp ξ) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have hrat_hi : Real.exp ξ / (1 + Real.exp ξ) ≤ 50 / 97 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hderiv_pos : 0 < 1 - α * Real.exp ξ / (1 + Real.exp ξ) := by
      have : α * Real.exp ξ / (1 + Real.exp ξ) = α * (Real.exp ξ / (1 + Real.exp ξ)) := by ring
      rw [this]; nlinarith
    have hderiv_le : 1 - α * Real.exp ξ / (1 + Real.exp ξ) ≤ 1 / 4 := by
      have : α * Real.exp ξ / (1 + Real.exp ξ) = α * (Real.exp ξ / (1 + Real.exp ξ)) := by ring
      rw [this]; nlinarith
    rw [hgc]
    exact ⟨mul_pos hderiv_pos hc0, by nlinarith⟩
  have hmain : ∀ r : ℕ, 0 < cSeq r ∧ cSeq r ≤ cSeq 0 / (4 : ℝ) ^ r := by
    intro r
    induction r with
    | zero =>
      refine ⟨by linarith [cSeq_zero_gt_one_div_twenty], by simp⟩
    | succ r ih =>
      have hle50 : cSeq r ≤ 3 / 50 := by
        have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ r := one_le_pow₀ (by norm_num)
        have hdiv : cSeq 0 / (4 : ℝ) ^ r ≤ cSeq 0 :=
          div_le_self (by linarith [cSeq_zero_gt_one_div_twenty]) h4
        linarith [ih.2, cSeq_zero_lt_three_div_fifty]
      obtain ⟨hpos, hq4⟩ := hstep_bounds (cSeq r) ih.1 hle50
      change 0 < g (cSeq r) ∧ g (cSeq r) ≤ cSeq 0 / (4 : ℝ) ^ (r + 1)
      refine ⟨hpos, ?_⟩
      calc g (cSeq r) ≤ cSeq r / 4 := hq4
        _ ≤ (cSeq 0 / (4 : ℝ) ^ r) / 4 := div_le_div_of_nonneg_right ih.2 (by norm_num)
        _ = cSeq 0 / (4 : ℝ) ^ (r + 1) := by rw [div_div, pow_succ]
  intro r
  obtain ⟨hpos, hpow⟩ := hmain r
  have hle50 : cSeq r ≤ 3 / 50 := by
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ r := one_le_pow₀ (by norm_num)
    have hdiv : cSeq 0 / (4 : ℝ) ^ r ≤ cSeq 0 :=
      div_le_self (by linarith [cSeq_zero_gt_one_div_twenty]) h4
    linarith [hpow, cSeq_zero_lt_three_div_fifty]
  obtain ⟨_, hq4⟩ := hstep_bounds (cSeq r) hpos hle50
  change cSeq (r + 1) ≤ cSeq r / 4 at hq4
  exact ⟨hpos, hq4, by linarith, hpow⟩

/-- Exact Negative-Binomial CDF `ℙ(S_L ≤ A)` on `Fin L → ℕ+`. -/
noncomputable def negBinCDF (L A : ℕ) : ℝ :=
  geomProb L (fun b => wordTotalSum b ≤ A)

lemma negBinCDF_zero (A : ℕ) : negBinCDF 0 A = 1 := by
  unfold negBinCDF geomProb
  rw [tsum_fintype]
  have hsub : ∀ b : Fin 0 → ℕ+, b = Fin.elim0 := fun b => funext fun i => i.elim0
  rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → ℕ+)]
  · simp [wordTotalSum, pnatWordWeight]
  · intro b _ hb; exact absurd (hsub b) hb
  · intro h; exact absurd (Finset.mem_univ _) h

lemma negBinCDF_succ_zero (L : ℕ) : negBinCDF (L + 1) 0 = 0 := by
  unfold negBinCDF geomProb
  trans (∑' (_b : Fin (L + 1) → ℕ+), (0 : ℝ))
  · refine tsum_congr fun b => ?_
    have hge := wordTotalSum_ge_len b
    exact ite_eq_right (by omega)
  · exact tsum_zero

/-- Exact Pascal recurrence `negBinCDF (L + 1) (A + 1) = (1/2) negBinCDF L A + (1/2) negBinCDF (L + 1) A`. -/
lemma negBinCDF_succ_succ (L A : ℕ) :
    negBinCDF (L + 1) (A + 1) = (1 / 2 : ℝ) * negBinCDF L A + (1 / 2 : ℝ) * negBinCDF (L + 1) A := by
  unfold negBinCDF geomProb; dsimp only
  have hs1 : Summable (fun b : Fin (L + 1) → ℕ+ =>
      if (b 0 : ℕ) = 1 ∧ wordTotalSum b ≤ A + 1 then pnatWordWeight b else 0) :=
    summable_pnatWordWeight_ite (L + 1) _
  have hs2 : Summable (fun b : Fin (L + 1) → ℕ+ =>
      if 2 ≤ (b 0 : ℕ) ∧ wordTotalSum b ≤ A + 1 then pnatWordWeight b else 0) :=
    summable_pnatWordWeight_ite (L + 1) _
  trans ((∑' b : Fin (L + 1) → ℕ+, if (b 0 : ℕ) = 1 ∧ wordTotalSum b ≤ A + 1 then pnatWordWeight b else 0) +
         (∑' b : Fin (L + 1) → ℕ+, if 2 ≤ (b 0 : ℕ) ∧ wordTotalSum b ≤ A + 1 then pnatWordWeight b else 0))
  · rw [← hs1.tsum_add hs2]
    refine tsum_congr fun b => ?_
    have hpos := (b 0).pos
    by_cases h1 : (b 0 : ℕ) = 1
    · by_cases hA : wordTotalSum b ≤ A + 1
      · rw [ite_eq_left hA, ite_eq_left ⟨h1, hA⟩, ite_eq_right (by omega), add_zero]
      · rw [ite_eq_right hA, ite_eq_right (fun hc => hA hc.2), ite_eq_right (fun hc => hA hc.2), add_zero]
    · have h2 : 2 ≤ (b 0 : ℕ) := by omega
      by_cases hA : wordTotalSum b ≤ A + 1
      · rw [ite_eq_left hA, ite_eq_right (fun hc => h1 hc.1), ite_eq_left ⟨h2, hA⟩, zero_add]
      · rw [ite_eq_right hA, ite_eq_right (fun hc => hA hc.2), ite_eq_right (fun hc => hA hc.2), add_zero]
  congr 1
  · -- `b 0 = 1` branch via `Fin.cons 1`
    rw [← tsum_mul_left]
    refine tsum_eq_tsum_of_ne_zero_bij (fun v => Fin.cons (1 : ℕ+) v.1) ?_ ?_ ?_
    · intro v₁ v₂ h
      apply Subtype.ext; funext i
      have := congrFun h i.succ; simpa using this
    · intro b hb
      simp only [Function.mem_support, ne_eq] at hb
      have hcond : (b 0 : ℕ) = 1 ∧ wordTotalSum b ≤ A + 1 := by
        by_contra hnot; exact hb (ite_eq_right hnot)
      have hcons : Fin.cons (1 : ℕ+) (Fin.tail b) = b := by
        funext i; refine Fin.cases ?_ (fun j => rfl) i
        exact PNat.eq hcond.1.symm
      have hS : wordTotalSum (Fin.tail b) ≤ A := by
        have := wordTotalSum_cons b; omega
      refine ⟨⟨Fin.tail b, ?_⟩, hcons⟩
      simp only [Function.mem_support, ne_eq]
      rw [ite_eq_left hS]
      have : (0 : ℝ) < pnatWordWeight (Fin.tail b) := by unfold pnatWordWeight; positivity
      positivity
    · intro v
      have hS : wordTotalSum (Fin.cons (1 : ℕ+) v.1) = 1 + wordTotalSum v.1 := by
        rw [wordTotalSum_cons, Fin.cons_zero, tail_cons_pnat]; rfl
      have h1 : ((Fin.cons (α := fun _ => ℕ+) (1 : ℕ+) v.1 0 : ℕ+) : ℕ) = 1 := by simp
      have hiff : wordTotalSum (Fin.cons (1 : ℕ+) v.1) ≤ A + 1 ↔ wordTotalSum v.1 ≤ A := by omega
      have hw : pnatWordWeight (Fin.cons (1 : ℕ+) v.1) = (1 / 2 : ℝ) * pnatWordWeight v.1 := by
        unfold pnatWordWeight; rw [hS, pow_add, pow_one]; ring
      by_cases hA : wordTotalSum v.1 ≤ A
      · rw [ite_eq_left ⟨h1, hiff.mpr hA⟩, ite_eq_left hA, hw]
      · rw [ite_eq_right (fun hc => hA (hiff.mp hc.2)), ite_eq_right hA, mul_zero]
  · -- `b 0 ≥ 2` branch via incrementing `b 0` by `1`
    let inc0 : (Fin (L + 1) → ℕ+) → (Fin (L + 1) → ℕ+) :=
      fun v i => if i = 0 then ⟨(v 0 : ℕ) + 1, Nat.succ_pos _⟩ else v i
    rw [← tsum_mul_left]
    refine tsum_eq_tsum_of_ne_zero_bij (fun v => inc0 v.1) ?_ ?_ ?_
    · intro v₁ v₂ h
      apply Subtype.ext; funext i
      by_cases hi : i = 0
      · subst hi
        have h0 := congrArg PNat.val (congrFun h 0)
        simp only [inc0, ↓reduceIte, PNat.mk_coe] at h0
        exact PNat.eq (by omega)
      · have hj := congrFun h i
        simpa [inc0, hi] using hj
    · intro b hb
      simp only [Function.mem_support, ne_eq] at hb
      have hcond : 2 ≤ (b 0 : ℕ) ∧ wordTotalSum b ≤ A + 1 := by
        by_contra hnot; exact hb (ite_eq_right hnot)
      let v : Fin (L + 1) → ℕ+ :=
        fun i => if i = 0 then ⟨(b 0 : ℕ) - 1, by omega⟩ else b i
      have hinc : inc0 v = b := by
        funext i
        by_cases hi : i = 0
        · subst hi; apply PNat.eq; simp only [inc0, v, ↓reduceIte, PNat.mk_coe]; omega
        · simp [inc0, v, hi]
      have hSv : wordTotalSum v ≤ A := by
        have h1 := wordTotalSum_cons b
        have h2 := wordTotalSum_cons v
        have hv0 : (v 0 : ℕ) = (b 0 : ℕ) - 1 := by simp [v]
        have hvt : Fin.tail v = Fin.tail b := funext fun j => by
          simp [Fin.tail, v, Fin.succ_ne_zero]
        rw [hv0, hvt] at h2
        omega
      refine ⟨⟨v, ?_⟩, hinc⟩
      simp only [Function.mem_support, ne_eq]
      rw [ite_eq_left hSv]
      have : (0 : ℝ) < pnatWordWeight v := by unfold pnatWordWeight; positivity
      positivity
    · intro v
      have hS : wordTotalSum (inc0 v.1) = 1 + wordTotalSum v.1 := by
        have h1 := wordTotalSum_cons (inc0 v.1)
        have h2 := wordTotalSum_cons v.1
        have h0 : (inc0 v.1 0 : ℕ) = (v.1 0 : ℕ) + 1 := by simp [inc0]
        have ht : Fin.tail (inc0 v.1) = Fin.tail v.1 := funext fun j => by
          simp [Fin.tail, inc0, Fin.succ_ne_zero]
        rw [h0, ht] at h1
        omega
      have hge2 : 2 ≤ (inc0 v.1 0 : ℕ) := by
        have h0 : (inc0 v.1 0 : ℕ) = (v.1 0 : ℕ) + 1 := by simp [inc0]
        have := (v.1 0).pos; omega
      have hiff : wordTotalSum (inc0 v.1) ≤ A + 1 ↔ wordTotalSum v.1 ≤ A := by omega
      have hw : pnatWordWeight (inc0 v.1) = (1 / 2 : ℝ) * pnatWordWeight v.1 := by
        unfold pnatWordWeight; rw [hS, pow_add, pow_one]; ring
      by_cases hA : wordTotalSum v.1 ≤ A
      · rw [ite_eq_left ⟨hge2, hiff.mpr hA⟩, ite_eq_left hA, hw]
      · rw [ite_eq_right (fun hc => hA (hiff.mp hc.2)), ite_eq_right hA, mul_zero]

/-- Exact binomial-tail formula for the Negative-Binomial CDF:
`negBinCDF L A = 1 - (1/2)^A * ∑_{j < L} C(A, j)`. -/
lemma negBinCDF_eq_one_sub_choose (L A : ℕ) :
    negBinCDF L A = 1 - (1 / 2 : ℝ) ^ A * ∑ j ∈ Finset.range L, (A.choose j : ℝ) := by
  induction L generalizing A with
  | zero => rw [negBinCDF_zero]; simp
  | succ k ih =>
    induction A with
    | zero =>
      rw [negBinCDF_succ_zero, Finset.sum_range_succ']
      simp
    | succ B ihB =>
      rw [negBinCDF_succ_succ, ih B, ihB]
      have hsum : ∑ j ∈ Finset.range (k + 1), ((B + 1).choose j : ℝ) =
          (∑ j ∈ Finset.range k, (B.choose j : ℝ)) + ∑ j ∈ Finset.range (k + 1), (B.choose j : ℝ) := by
        rw [Finset.sum_range_succ' (fun j => ((B + 1).choose j : ℝ)) k,
            Finset.sum_range_succ' (fun j => (B.choose j : ℝ)) k]
        simp only [Nat.choose_zero_right, Nat.choose_succ_succ, Nat.cast_add, Finset.sum_add_distrib]
        ring
      rw [hsum, pow_succ]
      ring

/-- Harmonic-Pascal upper bound: for EVERY `L ≥ 5` and EVERY `A : ℕ`,
`negBinCDF L A ≤ (1/2) * (α - 1)^L * t₀⁻¹ ^ A` where `α = log₂ 3` and `t₀ = 2(α - 1)/α`. -/
lemma negBinCDF_le_half_harmonic {L : ℕ} (hL : 5 ≤ L) (A : ℕ) :
    let α := Real.logb 2 3
    let t₀ := 2 * (α - 1) / α
    negBinCDF L A ≤ (1 / 2 : ℝ) * (α - 1) ^ L * (t₀⁻¹) ^ A := by
  intro α t₀
  have hα_lo : (19 : ℝ) / 12 < α := logb_two_three_gt
  have hα_hi : α < (27 : ℝ) / 17 := logb_two_three_lt
  have hα0 : 0 < α := by linarith
  have hαm : 0 < α - 1 := by linarith
  have ht0_pos : 0 < t₀ := by dsimp only [t₀]; positivity
  have ht0_le : t₀ ≤ 20 / 27 := by
    dsimp only [t₀]
    rw [div_le_div_iff₀ hα0 (by norm_num)]; linarith
  have ht0_inv_ge : (27 : ℝ) / 20 ≤ t₀⁻¹ := by
    have := inv_anti₀ ht0_pos ht0_le
    simpa using this
  have hbase5 : ∀ B : ℕ, negBinCDF 5 B ≤ (1 / 2 : ℝ) * (α - 1) ^ 5 * (t₀⁻¹) ^ B := by
    intro B
    have hcoeff : ((7 : ℝ) / 12) ^ 5 ≤ (α - 1) ^ 5 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 5
    have hpow_ge : ((27 : ℝ) / 20) ^ B ≤ (t₀⁻¹) ^ B :=
      pow_le_pow_left₀ (by norm_num) ht0_inv_ge B
    have hlb : (1 / 2 : ℝ) * ((7 : ℝ) / 12) ^ 5 * ((27 : ℝ) / 20) ^ B ≤
        (1 / 2 : ℝ) * (α - 1) ^ 5 * (t₀⁻¹) ^ B := by
      have h1 : (1 / 2 : ℝ) * ((7 : ℝ) / 12) ^ 5 ≤ (1 / 2 : ℝ) * (α - 1) ^ 5 :=
        mul_le_mul_of_nonneg_left hcoeff (by norm_num)
      exact mul_le_mul h1 hpow_ge (by positivity) (by positivity)
    refine le_trans ?_ hlb
    by_cases hB12 : 12 ≤ B
    · have h12 : (1 : ℝ) ≤ (1 / 2 : ℝ) * ((7 : ℝ) / 12) ^ 5 * ((27 : ℝ) / 20) ^ 12 := by norm_num
      have hmono : ((27 : ℝ) / 20) ^ 12 ≤ ((27 : ℝ) / 20) ^ B :=
        pow_le_pow_right₀ (by norm_num) hB12
      exact (geomProb_le_one 5 _).trans (h12.trans (mul_le_mul_of_nonneg_left hmono (by positivity)))
    · have hB_lt : B < 12 := by omega
      rw [negBinCDF_eq_one_sub_choose]
      interval_cases B <;> norm_num [Finset.sum_range_succ, Nat.choose]
  induction L, hL using Nat.le_induction generalizing A with
  | base => exact hbase5 A
  | succ k hk ih =>
    induction A with
    | zero =>
      rw [negBinCDF_succ_zero]; positivity
    | succ B ihB =>
      rw [negBinCDF_succ_succ]
      have hharm : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (α - 1) ^ k * (t₀⁻¹) ^ B) +
          (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (α - 1) ^ (k + 1) * (t₀⁻¹) ^ B) =
          (1 / 2 : ℝ) * (α - 1) ^ (k + 1) * (t₀⁻¹) ^ (B + 1) := by
        dsimp only [t₀]
        rw [pow_succ (α - 1) k, pow_succ _ B]
        field_simp [hα0.ne', hαm.ne']; ring
      have h1 := ih B
      linarith

/-- Sharp `r = 0` Negative-Binomial tail bound: for EVERY `m ≥ 2`,
`ℙ(2^{S_{m-2} + 1} < 3^m) ≤ exp(-cSeq 0 * (m - 2))`. -/
lemma geomProb_zero_wrap_cap_le {m : ℕ} (hm : 2 ≤ m) :
    geomProb (m - 2) (fun b => 2 ^ (wordTotalSum b + 1) < 3 ^ m) ≤
      Real.exp (-cSeq 0 * ((m - 2 : ℕ) : ℝ)) := by
  by_cases hL5 : 5 ≤ m - 2
  · set L := m - 2
    set α := Real.logb 2 3
    set t₀ := 2 * (α - 1) / α
    have hα_lo : (19 : ℝ) / 12 < α := logb_two_three_gt
    have hα_hi : α < (27 : ℝ) / 17 := logb_two_three_lt
    have hα0 : 0 < α := by linarith
    have hαm : 0 < α - 1 := by linarith
    have ht0_pos : 0 < t₀ := by dsimp only [t₀]; positivity
    have ht0_lt1 : t₀ < 1 := by dsimp only [t₀]; rw [div_lt_one hα0]; linarith
    set A := Nat.floor ((m : ℝ) * α - 1)
    have hsub : ∀ b : Fin L → ℕ+, 2 ^ (wordTotalSum b + 1) < 3 ^ m → wordTotalSum b ≤ A := by
      intro b hb
      have hreal : (2 : ℝ) ^ (wordTotalSum b + 1) < (3 : ℝ) ^ m := by exact_mod_cast hb
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hln := Real.log_lt_log (by positivity) hreal
      rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one] at hln
      have hbound : (wordTotalSum b : ℝ) < (m : ℝ) * α - 1 := by
        dsimp only [α]; unfold Real.logb
        have : (wordTotalSum b : ℝ) + 1 < (m : ℝ) * (Real.log 3 / Real.log 2) := by
          rw [← mul_div_assoc, lt_div_iff₀ hlog2]; exact hln
        linarith
      exact Nat.le_floor hbound.le
    have h1 : geomProb L (fun b => 2 ^ (wordTotalSum b + 1) < 3 ^ m) ≤ negBinCDF L A :=
      geomProb_mono hsub
    have h2 : negBinCDF L A ≤ (1 / 2 : ℝ) * (α - 1) ^ L * (t₀⁻¹) ^ A :=
      negBinCDF_le_half_harmonic hL5 A
    have hA_le : (A : ℝ) ≤ (m : ℝ) * α - 1 := Nat.floor_le (by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith)
    have ht0_inv_gt1 : 1 ≤ t₀⁻¹ := one_le_inv₀ ht0_pos |>.mpr ht0_lt1.le
    have hrpow_le : (t₀⁻¹) ^ A ≤ (t₀⁻¹) ^ ((m : ℝ) * α - 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le ht0_inv_gt1 hA_le
    have hexp_L : (α - 1) ^ L * (t₀⁻¹) ^ ((L : ℝ) * α) = Real.exp (-cSeq 0 * (L : ℝ)) := by
      have hpos : 0 < (α - 1) ^ L * (t₀⁻¹) ^ ((L : ℝ) * α) :=
        mul_pos (pow_pos hαm L) (Real.rpow_pos_of_pos (inv_pos.mpr ht0_pos) _)
      rw [← Real.exp_log hpos]
      congr 1
      rw [Real.log_mul (pow_pos hαm L).ne' (Real.rpow_pos_of_pos (inv_pos.mpr ht0_pos) _).ne',
          Real.log_pow, Real.log_rpow (inv_pos.mpr ht0_pos), Real.log_inv]
      dsimp only [t₀, cSeq, IGeom]
      rw [Real.log_div (by positivity) hα0.ne', Real.log_mul (by norm_num) hαm.ne']
      ring
    have hfactor_le : (1 / 2 : ℝ) * (t₀⁻¹) ^ (2 * α - 1) ≤ 1 := by
      have ht0_ge : (14 : ℝ) / 19 ≤ t₀ := by
        dsimp only [t₀]; rw [div_le_div_iff₀ (by norm_num) hα0]; linarith
      have ht0_inv_le : t₀⁻¹ ≤ 19 / 14 := by
        have := inv_anti₀ (by norm_num) ht0_ge; simpa using this
      have h37 : (t₀⁻¹) ^ (2 * α - 1) ≤ ((19 : ℝ) / 14) ^ ((37 : ℝ) / 17) := by
        calc (t₀⁻¹) ^ (2 * α - 1)
            ≤ ((19 : ℝ) / 14) ^ (2 * α - 1) := Real.rpow_le_rpow (inv_pos.mpr ht0_pos).le ht0_inv_le (by linarith)
          _ ≤ ((19 : ℝ) / 14) ^ ((37 : ℝ) / 17) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hlt2 : ((19 : ℝ) / 14) ^ ((37 : ℝ) / 17) ≤ 2 := by
        have hpow17 : (((19 : ℝ) / 14) ^ ((37 : ℝ) / 17)) ^ (17 : ℕ) ≤ (2 : ℝ) ^ (17 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          have h37' : ((37 : ℝ) / 17) * (17 : ℕ) = (37 : ℕ) := by push_cast; ring
          rw [h37', Real.rpow_natCast]
          norm_num
        exact le_of_pow_le_pow_left₀ (by decide) (by norm_num) hpow17
      linarith
    have hm_split : (m : ℝ) * α - 1 = (L : ℝ) * α + (2 * α - 1) := by
      have : (m : ℝ) = (L : ℝ) + 2 := by exact_mod_cast (show m = L + 2 by omega)
      rw [this]; ring
    calc geomProb L (fun b => 2 ^ (wordTotalSum b + 1) < 3 ^ m)
        ≤ (1 / 2 : ℝ) * (α - 1) ^ L * (t₀⁻¹) ^ A := h1.trans h2
      _ ≤ (1 / 2 : ℝ) * (α - 1) ^ L * (t₀⁻¹) ^ ((m : ℝ) * α - 1) :=
          mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      _ = ((1 / 2 : ℝ) * (t₀⁻¹) ^ (2 * α - 1)) * ((α - 1) ^ L * (t₀⁻¹) ^ ((L : ℝ) * α)) := by
          rw [hm_split, Real.rpow_add (inv_pos.mpr ht0_pos)]; ring
      _ ≤ 1 * Real.exp (-cSeq 0 * (L : ℝ)) := by
          rw [hexp_L]; exact mul_le_mul_of_nonneg_right hfactor_le (Real.exp_pos _).le
      _ = Real.exp (-cSeq 0 * (L : ℝ)) := one_mul _
  · have hc50 : cSeq 0 < 3 / 50 := cSeq_zero_lt_three_div_fifty
    have hm_lt : m < 7 := by omega
    have hexp_ge : 1 - cSeq 0 * ((m - 2 : ℕ) : ℝ) ≤ Real.exp (-cSeq 0 * ((m - 2 : ℕ) : ℝ)) := by
      linarith [Real.add_one_le_exp (-cSeq 0 * ((m - 2 : ℕ) : ℝ))]
    interval_cases m
    · have h0 : Real.exp (-cSeq 0 * ((2 - 2 : ℕ) : ℝ)) = 1 := by simp
      rw [h0]; exact geomProb_le_one 0 _
    · have hsub : ∀ b : Fin 1 → ℕ+, 2 ^ (wordTotalSum b + 1) < 3 ^ 3 → wordTotalSum b ≤ 3 := by
        intro b hb; by_contra hnot
        have h4 : 5 ≤ wordTotalSum b + 1 := by omega
        have : 32 ≤ 2 ^ (wordTotalSum b + 1) := le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) h4)
        omega
      have h1 : geomProb 1 (fun b => 2 ^ (wordTotalSum b + 1) < 3 ^ 3) ≤ negBinCDF 1 3 := geomProb_mono hsub
      have hval : negBinCDF 1 3 = 7 / 8 := by
        rw [negBinCDF_eq_one_sub_choose]; norm_num [Finset.sum_range_succ, Nat.choose]
      calc geomProb (3 - 2) (fun b => 2 ^ (wordTotalSum b + 1) < 3 ^ 3)
          ≤ negBinCDF 1 3 := h1
        _ = 7 / 8 := hval
        _ ≤ Real.exp (-cSeq 0 * ((3 - 2 : ℕ) : ℝ)) := by norm_num at hexp_ge ⊢; linarith
    · have hsub : ∀ b : Fin 2 → ℕ+, 2 ^ (wordTotalSum b + 1) < 3 ^ 4 → wordTotalSum b ≤ 5 := by
        intro b hb; by_contra hnot
        have h6 : 7 ≤ wordTotalSum b + 1 := by omega
        have : 128 ≤ 2 ^ (wordTotalSum b + 1) := le_trans (by decide : 128 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by decide) h6)
        omega
      have h1 : geomProb 2 (fun b => 2 ^ (wordTotalSum b + 1) < 3 ^ 4) ≤ negBinCDF 2 5 := geomProb_mono hsub
      have hval : negBinCDF 2 5 = 13 / 16 := by
        rw [negBinCDF_eq_one_sub_choose]; norm_num [Finset.sum_range_succ, Nat.choose]
      calc geomProb (4 - 2) (fun b => 2 ^ (wordTotalSum b + 1) < 3 ^ 4)
          ≤ negBinCDF 2 5 := h1
        _ = 13 / 16 := hval
        _ ≤ Real.exp (-cSeq 0 * ((4 - 2 : ℕ) : ℝ)) := by norm_num at hexp_ge ⊢; linarith
    · have hsub : ∀ b : Fin 3 → ℕ+, 2 ^ (wordTotalSum b + 1) < 3 ^ 5 → wordTotalSum b ≤ 6 := by
        intro b hb; by_contra hnot
        have h7 : 8 ≤ wordTotalSum b + 1 := by omega
        have : 256 ≤ 2 ^ (wordTotalSum b + 1) := le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) h7)
        omega
      have h1 : geomProb 3 (fun b => 2 ^ (wordTotalSum b + 1) < 3 ^ 5) ≤ negBinCDF 3 6 := geomProb_mono hsub
      have hval : negBinCDF 3 6 = 21 / 32 := by
        rw [negBinCDF_eq_one_sub_choose]; norm_num [Finset.sum_range_succ, Nat.choose]
      calc geomProb (5 - 2) (fun b => 2 ^ (wordTotalSum b + 1) < 3 ^ 5)
          ≤ negBinCDF 3 6 := h1
        _ = 21 / 32 := hval
        _ ≤ Real.exp (-cSeq 0 * ((5 - 2 : ℕ) : ℝ)) := by norm_num at hexp_ge ⊢; linarith
    · have hsub : ∀ b : Fin 4 → ℕ+, 2 ^ (wordTotalSum b + 1) < 3 ^ 6 → wordTotalSum b ≤ 8 := by
        intro b hb; by_contra hnot
        have h9 : 10 ≤ wordTotalSum b + 1 := by omega
        have : 1024 ≤ 2 ^ (wordTotalSum b + 1) := le_trans (by decide : 1024 ≤ 2 ^ 10) (Nat.pow_le_pow_right (by decide) h9)
        omega
      have h1 : geomProb 4 (fun b => 2 ^ (wordTotalSum b + 1) < 3 ^ 6) ≤ negBinCDF 4 8 := geomProb_mono hsub
      have hval : negBinCDF 4 8 = 163 / 256 := by
        rw [negBinCDF_eq_one_sub_choose]; norm_num [Finset.sum_range_succ, Nat.choose]
      calc geomProb (6 - 2) (fun b => 2 ^ (wordTotalSum b + 1) < 3 ^ 6)
          ≤ negBinCDF 4 8 := h1
        _ = 163 / 256 := hval
        _ ≤ Real.exp (-cSeq 0 * ((6 - 2 : ℕ) : ℝ)) := by norm_num at hexp_ge ⊢; linarith

/-- Marginalizing out the final two steps `(b_{m-1}, b_m)` for a prefix-sum cap event. -/
lemma geomProb_prefix_cap_eq {m : ℕ} (hm : 2 ≤ m) :
    geomProb m (fun b => 2 ^ (wordPrefixSum b (m - 2) + 1) < 3 ^ m) =
      geomProb (m - 2) (fun b => 2 ^ (wordTotalSum b + 1) < 3 ^ m) := by
  have hm_eq : (m - 2) + 2 = m := by omega
  let e : ((Fin (m - 2) → ℕ+) × (Fin 2 → ℕ+)) ≃ (Fin m → ℕ+) :=
    { toFun := fun p => (Fin.append p.1 p.2) ∘ Fin.cast hm_eq.symm
      invFun := fun b =>
        (fun i => b ⟨i.1, by omega⟩, fun j => b ⟨(m - 2) + j.1, by omega⟩)
      left_inv := fun ⟨u₁, u₂⟩ => Prod.ext
        (funext fun i => by
          have hc : Fin.cast hm_eq.symm ⟨i.1, by omega⟩ = Fin.castAdd 2 i := Fin.ext rfl
          change Fin.append u₁ u₂ (Fin.cast hm_eq.symm ⟨i.1, _⟩) = u₁ i
          rw [hc, Fin.append_left])
        (funext fun j => by
          have hc : Fin.cast hm_eq.symm ⟨(m - 2) + j.1, by omega⟩ = Fin.natAdd (m - 2) j := Fin.ext rfl
          change Fin.append u₁ u₂ (Fin.cast hm_eq.symm ⟨(m - 2) + j.1, _⟩) = u₂ j
          rw [hc, Fin.append_right])
      right_inv := fun b => funext fun i => by
        change Fin.append (fun k : Fin (m - 2) => b ⟨k.1, _⟩)
          (fun j : Fin 2 => b ⟨m - 2 + j.1, _⟩) (Fin.cast hm_eq.symm i) = b i
        by_cases hi : i.1 < m - 2
        · have hc : Fin.cast hm_eq.symm i = Fin.castAdd 2 ⟨i.1, hi⟩ := Fin.ext rfl
          rw [hc, Fin.append_left]
        · have hc : Fin.cast hm_eq.symm i = Fin.natAdd (m - 2) ⟨i.1 - (m - 2), by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hc, Fin.append_right]; congr 1; exact Fin.ext (by dsimp; omega) }
  have hS_pre : ∀ p : (Fin (m - 2) → ℕ+) × (Fin 2 → ℕ+),
      wordPrefixSum (e p) (m - 2) = wordTotalSum p.1 := by
    rintro ⟨u₁, u₂⟩
    unfold wordPrefixSum wordTotalSum
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (fun x : Fin (m - 2) => x.1) h)
    · intro k _; exact ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
    · intro i hi
      have hlt : i.1 < m - 2 := (Finset.mem_filter.mp hi).2
      have hc : Fin.cast hm_eq.symm i = Fin.castAdd 2 ⟨i.1, hlt⟩ := Fin.ext rfl
      change ((Fin.append u₁ u₂ (Fin.cast hm_eq.symm i) : ℕ+) : ℕ) = _
      rw [hc, Fin.append_left]
  have hw_e : ∀ p : (Fin (m - 2) → ℕ+) × (Fin 2 → ℕ+),
      pnatWordWeight (e p) = pnatWordWeight p.1 * pnatWordWeight p.2 := by
    rintro ⟨u₁, u₂⟩
    unfold pnatWordWeight
    change (2 : ℝ)⁻¹ ^ wordTotalSum (Fin.append u₁ u₂ ∘ Fin.cast hm_eq.symm) = _
    rw [wordTotalSum_cast hm_eq, wordTotalSum_append, pow_add]
  unfold geomProb; dsimp only
  rw [← e.tsum_eq]
  trans (∑' p : (Fin (m - 2) → ℕ+) × (Fin 2 → ℕ+),
      (if 2 ^ (wordTotalSum p.1 + 1) < 3 ^ m then pnatWordWeight p.1 else 0) * pnatWordWeight p.2)
  · refine tsum_congr fun p => ?_
    by_cases h : 2 ^ (wordTotalSum p.1 + 1) < 3 ^ m
    · have h' : 2 ^ (wordPrefixSum (e p) (m - 2) + 1) < 3 ^ m := by rwa [hS_pre p]
      rw [ite_eq_left h', ite_eq_left h, hw_e p]
    · have h' : ¬ 2 ^ (wordPrefixSum (e p) (m - 2) + 1) < 3 ^ m := by rwa [hS_pre p]
      rw [ite_eq_right h', ite_eq_right h, zero_mul]
  · have hs1 := summable_pnatWordWeight_ite (m - 2) (fun u₁ => 2 ^ (wordTotalSum u₁ + 1) < 3 ^ m)
    have hs2 := summable_pnatWordWeight 2
    have hprod := Summable.mul_of_nonneg hs1 hs2
      (fun u₁ => by split_ifs; exact pnatWordWeight_nonneg u₁; exact le_rfl)
      pnatWordWeight_nonneg
    rw [← hs1.tsum_mul_tsum hs2 hprod, tsum_pnatWordWeight 2, mul_one]
    refine tsum_congr fun b => ?_
    by_cases h : 2 ^ (wordTotalSum b + 1) < 3 ^ m
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]

/-- **Part 2, Headline Theorem 5 (`theorem_unconditional_zero_wraparound_exp_decay`):**
For EVERY `m ≥ 3` and EVERY `u : ℤ` with `¬ (3 ∣ u)`,
`ℙ(wrapCount(m, u, b) = 0) ≤ exp(-cSeq 0 * (m - 2))` with `cSeq 0 = IGeom (log₂ 3) > 1/20`. -/
theorem theorem_unconditional_zero_wraparound_exp_decay {m : ℕ} (hm : 3 ≤ m)
    {u : ℤ} (hu : ¬ (3 : ℤ) ∣ u) :
    (1 : ℝ) / 20 < cSeq 0 ∧
    geomProb m (fun b => wrapCount m u b = 0) ≤ Real.exp (-cSeq 0 * ((m - 2 : ℕ) : ℝ)) := by
  refine ⟨cSeq_zero_gt_one_div_twenty, ?_⟩
  have himp : ∀ b : Fin m → ℕ+, wrapCount m u b = 0 → 2 ^ (wordPrefixSum b (m - 2) + 1) < 3 ^ m := by
    intro b h0
    have hzero : ∀ i : Fin m, 0 ≤ i.1 → i.1 < m - 2 → wrapK m u b i = 0 := by
      intro i _ hilt
      by_contra hne
      have hmem : (⟨i.1, hilt⟩ : Fin (m - 2)) ∈ wrapSet m u b :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      have hpos : 0 < wrapCount m u b := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    have hcap := (theorem_hit_independent_zero_wraparound_segment_cap (by omega) hu b (Nat.zero_le _) le_rfl hzero).2.1
    have hS0 : wordPrefixSum b 0 = 0 := by unfold wordPrefixSum; simp
    simpa [hS0] using hcap
  exact (geomProb_mono himp).trans ((geomProb_prefix_cap_eq (by omega)).le.trans (geomProb_zero_wrap_cap_le (by omega)))

/-- Segment-cap event associated with a fixed wraparound subset `T ⊆ Fin (m - 2)`:
every maximal zero-wraparound interval `[a, c)` obeys `2^{S_c - S_a + 1} < 3^{m - a}`. -/
def isSegCap (m : ℕ) (T : Finset (Fin (m - 2))) (b : Fin m → ℕ+) : Prop :=
  ∀ a c : ℕ, (a = 0 ∨ ∃ j ∈ T, j.1 + 1 = a) → a ≤ c → c ≤ m - 2 →
    (∀ j ∈ T, ¬ (a ≤ j.1 ∧ j.1 < c)) →
    2 ^ (wordPrefixSum b c - wordPrefixSum b a + 1) < 3 ^ (m - a)

/-- Markov/Chernoff bound for a single prefix segment at parameter `t = 2 / (1 + exp c)`. -/
lemma geomProb_prefix_cap_markov (L m : ℕ) {c : ℝ} (hc : 0 < c) :
    geomProb L (fun b => 2 ^ (wordTotalSum b + 1) < 3 ^ m) ≤
      Real.exp (((m : ℝ) * Real.logb 2 3 - 1) * Real.log ((1 + Real.exp c) / 2)) *
        Real.exp (-c * (L : ℝ)) := by
  set α := Real.logb 2 3
  set t : ℝ := 2 / (1 + Real.exp c)
  have hexp_gt1 : 1 < Real.exp c := Real.one_lt_exp_iff.mpr hc
  have ht0 : 0 < t := by dsimp only [t]; positivity
  have ht1 : t < 1 := by dsimp only [t]; rw [div_lt_one (by linarith)]; linarith
  have ht2 : t < 2 := by linarith
  have hmgf := pnatWordWeight_mgf (m := L) ht0.le ht2
  have hratio : t / (2 - t) = Real.exp (-c) := by
    dsimp only [t]
    have hden1 : 1 + Real.exp c ≠ 0 := by positivity
    have hden2 : 2 - 2 / (1 + Real.exp c) ≠ 0 := by
      have : 2 - 2 / (1 + Real.exp c) = 2 * Real.exp c / (1 + Real.exp c) := by field_simp [hden1]; ring
      rw [this]; positivity
    rw [Real.exp_neg]
    field_simp [hden1, hden2]; ring
  have htsum_eq : ∑' b : Fin L → ℕ+, pnatWordWeight b * t ^ wordTotalSum b = Real.exp (-c * (L : ℝ)) := by
    rw [hmgf, hratio, ← Real.exp_nat_mul]; congr 1; ring
  have hfactor : t⁻¹ ^ ((m : ℝ) * α - 1) =
      Real.exp (((m : ℝ) * α - 1) * Real.log ((1 + Real.exp c) / 2)) := by
    have hinv : t⁻¹ = (1 + Real.exp c) / 2 := by dsimp only [t]; field_simp
    rw [hinv, Real.rpow_def_of_pos (by positivity)]; ring_nf
  have hpt : ∀ b : Fin L → ℕ+,
      (if 2 ^ (wordTotalSum b + 1) < 3 ^ m then pnatWordWeight b else 0) ≤
        t⁻¹ ^ ((m : ℝ) * α - 1) * (pnatWordWeight b * t ^ wordTotalSum b) := by
    intro b
    by_cases hb : 2 ^ (wordTotalSum b + 1) < 3 ^ m
    · rw [ite_eq_left hb]
      have hreal : (2 : ℝ) ^ (wordTotalSum b + 1) < (3 : ℝ) ^ m := by exact_mod_cast hb
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hln := Real.log_lt_log (by positivity) hreal
      rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one] at hln
      have hS_lt : (wordTotalSum b : ℝ) < (m : ℝ) * α - 1 := by
        dsimp only [α]; unfold Real.logb
        have : (wordTotalSum b : ℝ) + 1 < (m : ℝ) * (Real.log 3 / Real.log 2) := by
          rw [← mul_div_assoc, lt_div_iff₀ hlog2]; exact hln
        linarith
      have h1 : (1 : ℝ) ≤ t⁻¹ ^ ((m : ℝ) * α - 1) * t ^ wordTotalSum b := by
        rw [← Real.rpow_natCast t (wordTotalSum b), Real.inv_rpow ht0.le,
            ← Real.rpow_neg ht0.le, ← Real.rpow_add ht0]
        have h2 : (1 : ℝ) ≤ t⁻¹ ^ (((m : ℝ) * α - 1) - (wordTotalSum b : ℝ)) :=
          Real.one_le_rpow ((one_le_inv₀ ht0).mpr ht1.le) (by linarith)
        rw [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le] at h2
        convert h2 using 2; ring
      calc pnatWordWeight b = 1 * pnatWordWeight b := (one_mul _).symm
        _ ≤ (t⁻¹ ^ ((m : ℝ) * α - 1) * t ^ wordTotalSum b) * pnatWordWeight b :=
            mul_le_mul_of_nonneg_right h1 (pnatWordWeight_nonneg b)
        _ = t⁻¹ ^ ((m : ℝ) * α - 1) * (pnatWordWeight b * t ^ wordTotalSum b) := by ring
    · rw [ite_eq_right hb]
      exact mul_nonneg (Real.rpow_nonneg (inv_pos.mpr ht0).le _)
        (mul_nonneg (pnatWordWeight_nonneg b) (pow_nonneg ht0.le _))
  have hs_rhs : Summable (fun b : Fin L → ℕ+ => pnatWordWeight b * t ^ wordTotalSum b) :=
    Summable.of_nonneg_of_le (fun b => mul_nonneg (pnatWordWeight_nonneg b) (pow_nonneg ht0.le _))
      (fun b => mul_le_of_le_one_right (pnatWordWeight_nonneg b) (pow_le_one₀ ht0.le ht1.le))
      (summable_pnatWordWeight L)
  unfold geomProb
  refine (Summable.tsum_le_tsum ?_ ?_ (hs_rhs.mul_left (t⁻¹ ^ ((m : ℝ) * α - 1)))).trans ?_
  · intro b; dsimp only
    by_cases hb : 2 ^ (wordTotalSum b + 1) < 3 ^ m
    · rw [ite_eq_left hb]
      have h0 := hpt b
      rwa [ite_eq_left hb] at h0
    · rw [ite_eq_right hb]
      have h0 := hpt b
      rwa [ite_eq_right hb] at h0
  · exact Summable.of_nonneg_of_le
      (fun b => by split_ifs; exact pnatWordWeight_nonneg b; exact le_rfl)
      (fun b => by split_ifs; exact le_rfl; exact pnatWordWeight_nonneg b)
      (summable_pnatWordWeight L)
  · rw [tsum_mul_left, hfactor, htsum_eq]

/-- Inductive MGF bound for a fixed `r`-element wraparound subset `T ⊆ Fin (m - 2)`:
`ℙ(isSegCap m T) ≤ 2^r * exp(-cSeq r * (m - r - 2))` for every `m ≥ r + 2`! -/
lemma geomProb_isSegCap_le :
    ∀ (r : ℕ) (m : ℕ), r + 2 ≤ m → ∀ (T : Finset (Fin (m - 2))), T.card = r →
      geomProb m (isSegCap m T) ≤ (2 : ℝ) ^ r * Real.exp (-cSeq r * ((m - r - 2 : ℕ) : ℝ))
  | 0, m, hm, T, hcard => by
    rw [pow_zero, one_mul, Nat.sub_zero]
    have hT_empty : T = ∅ := Finset.card_eq_zero.mp hcard
    subst hT_empty
    have himp : ∀ b : Fin m → ℕ+, isSegCap m ∅ b → 2 ^ (wordPrefixSum b (m - 2) + 1) < 3 ^ m := by
      intro b hb
      have h := hb 0 (m - 2) (Or.inl rfl) (Nat.zero_le _) le_rfl (fun j hj => absurd hj (Finset.notMem_empty j))
      have hS0 : wordPrefixSum b 0 = 0 := by unfold wordPrefixSum; simp
      simpa [hS0] using h
    exact (geomProb_mono himp).trans ((geomProb_prefix_cap_eq hm).le.trans (geomProb_zero_wrap_cap_le hm))
  | r + 1, m, hm, T, hcard => by
    have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
    let i₁ : Fin (m - 2) := T.min' hT_ne
    have hi1_mem : i₁ ∈ T := Finset.min'_mem T hT_ne
    have hi1_le : ∀ j ∈ T, i₁.1 ≤ j.1 := fun j hj => Finset.min'_le T j hj
    set L₀ : ℕ := i₁.1
    set t₁ : ℕ := i₁.1 + 1
    have hcard_er : (T.erase i₁).card = r := by rw [Finset.card_erase_of_mem hi1_mem, hcard]; omega
    have hsub_Ioo : T.erase i₁ ⊆ (Finset.univ : Finset (Fin (m - 2))).filter (fun j => t₁ ≤ j.1) := by
      intro j hj
      rw [Finset.mem_erase] at hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hle := hi1_le j hj.2
      have hne : j.1 ≠ i₁.1 := fun h => hj.1 (Fin.ext h)
      omega
    have hcard_tail_fin : ((Finset.univ : Finset (Fin (m - 2))).filter (fun j => t₁ ≤ j.1)).card = m - 2 - t₁ := by
      have hbij : ((Finset.univ : Finset (Fin (m - 2))).filter (fun j => t₁ ≤ j.1)).card =
          (Finset.univ : Finset (Fin (m - 2 - t₁))).card := by
        refine Finset.card_bij (fun j hj => ⟨j.1 - t₁, by
          have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ hj₁ j₂ hj₂ h
          have h1 := (Finset.mem_filter.mp hj₁).2
          have h2 := (Finset.mem_filter.mp hj₂).2
          have hv := congrArg Fin.val h
          exact Fin.ext (by dsimp at hv; omega)
        · intro k _
          refine ⟨⟨t₁ + k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
          exact Fin.ext (by simp)
      rw [hbij, Finset.card_fin]
    have hr_le_rem : r ≤ m - 2 - t₁ := by
      rw [← hcard_er, ← hcard_tail_fin]; exact Finset.card_le_card hsub_Ioo
    have hm'_ge : r + 2 ≤ m - t₁ := by omega
    let shiftEmb : { j : Fin (m - 2) // j ∈ T.erase i₁ } → Fin ((m - t₁) - 2) :=
      fun j => ⟨j.1.1 - t₁, by
        have hj := Finset.mem_filter.mp (hsub_Ioo j.2)
        have hlt := j.1.2
        omega⟩
    let T' : Finset (Fin ((m - t₁) - 2)) := (T.erase i₁).attach.image shiftEmb
    have hT'_card : T'.card = r := by
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_attach, hcard_er]
      · intro a b hab
        have ha := (Finset.mem_filter.mp (hsub_Ioo a.2)).2
        have hb := (Finset.mem_filter.mp (hsub_Ioo b.2)).2
        have hv := congrArg Fin.val hab
        dsimp only [shiftEmb] at hv
        exact Subtype.ext (Fin.ext (by omega))
    have hm_split : (L₀ + 1) + (m - t₁) = m := by omega
    let e3 : ((Fin L₀ → ℕ+) × ℕ+ × (Fin (m - t₁) → ℕ+)) ≃ (Fin m → ℕ+) :=
      { toFun := fun p =>
          (Fin.append (Fin.snoc p.1 p.2.1) p.2.2) ∘ Fin.cast hm_split.symm
        invFun := fun b =>
          (fun k => b ⟨k.1, by omega⟩, b ⟨L₀, by omega⟩, fun k => b ⟨t₁ + k.1, by omega⟩)
        left_inv := fun ⟨u₀, mid, u₂⟩ => by
          refine Prod.ext (funext fun k => ?_) (Prod.ext ?_ (funext fun k => ?_))
          · have hc : Fin.cast hm_split.symm ⟨k.1, by omega⟩ = Fin.castAdd (m - t₁) k.castSucc := Fin.ext rfl
            change Fin.append (Fin.snoc u₀ mid) u₂ (Fin.cast hm_split.symm ⟨k.1, _⟩) = u₀ k
            rw [hc, Fin.append_left, Fin.snoc_castSucc]
          · have hc : Fin.cast hm_split.symm ⟨L₀, by omega⟩ = Fin.castAdd (m - t₁) (Fin.last L₀) := Fin.ext rfl
            change Fin.append (Fin.snoc u₀ mid) u₂ (Fin.cast hm_split.symm ⟨L₀, _⟩) = mid
            rw [hc, Fin.append_left, Fin.snoc_last]
          · have hc : Fin.cast hm_split.symm ⟨t₁ + k.1, by omega⟩ = Fin.natAdd (L₀ + 1) k :=
              Fin.ext (by simp [t₁, L₀])
            change Fin.append (Fin.snoc u₀ mid) u₂ (Fin.cast hm_split.symm ⟨t₁ + k.1, _⟩) = u₂ k
            rw [hc, Fin.append_right]
        right_inv := fun b => funext fun i => by
          change Fin.append (Fin.snoc (fun k : Fin L₀ => b ⟨k.1, _⟩) (b ⟨L₀, _⟩))
            (fun k : Fin (m - t₁) => b ⟨t₁ + k.1, _⟩) (Fin.cast hm_split.symm i) = b i
          by_cases h1 : i.1 < L₀
          · have hc : Fin.cast hm_split.symm i = Fin.castAdd (m - t₁) (Fin.castSucc ⟨i.1, h1⟩) := Fin.ext rfl
            rw [hc, Fin.append_left, Fin.snoc_castSucc]
          · by_cases h2 : i.1 = L₀
            · have hc : Fin.cast hm_split.symm i = Fin.castAdd (m - t₁) (Fin.last L₀) := Fin.ext (by simp [h2])
              rw [hc, Fin.append_left, Fin.snoc_last]; congr 1; exact Fin.ext h2.symm
            · have hc : Fin.cast hm_split.symm i = Fin.natAdd (L₀ + 1) ⟨i.1 - t₁, by omega⟩ :=
                Fin.ext (by simp [t₁, L₀]; omega)
              rw [hc, Fin.append_right]; congr 1; exact Fin.ext (by dsimp; omega) }
    have hw_e3 : ∀ p : (Fin L₀ → ℕ+) × ℕ+ × (Fin (m - t₁) → ℕ+),
        pnatWordWeight (e3 p) = pnatWordWeight p.1 * pnatGeomWeight p.2.1 * pnatWordWeight p.2.2 := by
      rintro ⟨u₀, mid, u₂⟩
      unfold pnatWordWeight pnatGeomWeight
      change (2 : ℝ)⁻¹ ^ wordTotalSum (Fin.append (Fin.snoc u₀ mid) u₂ ∘ Fin.cast hm_split.symm) = _
      rw [wordTotalSum_cast hm_split, wordTotalSum_append, wordTotalSum_succ]
      have hinit : Fin.init (Fin.snoc (α := fun _ => ℕ+) u₀ mid) = u₀ :=
        funext fun k => Fin.snoc_castSucc (α := fun _ => ℕ+) mid u₀ k
      have hlast : Fin.snoc (α := fun _ => ℕ+) u₀ mid (Fin.last L₀) = mid :=
        Fin.snoc_last (α := fun _ => ℕ+) mid u₀
      rw [hinit, hlast, pow_add, pow_add]
    have hpre_eq : ∀ (u₀ : Fin L₀ → ℕ+) (mid : ℕ+) (u₂ : Fin (m - t₁) → ℕ+),
        wordPrefixSum (e3 (u₀, mid, u₂)) L₀ = wordTotalSum u₀ := by
      intro u₀ mid u₂
      unfold wordPrefixSum wordTotalSum
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (fun x : Fin L₀ => x.1) h)
      · intro k _; exact ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
      · intro i hi
        have hlt : i.1 < L₀ := (Finset.mem_filter.mp hi).2
        have hc : Fin.cast hm_split.symm i = Fin.castAdd (m - t₁) (Fin.castSucc ⟨i.1, hlt⟩) := Fin.ext rfl
        change ((Fin.append (Fin.snoc u₀ mid) u₂ (Fin.cast hm_split.symm i) : ℕ+) : ℕ) = _
        rw [hc, Fin.append_left, Fin.snoc_castSucc]
    have hsuf_eq : ∀ (u₀ : Fin L₀ → ℕ+) (mid : ℕ+) (u₂ : Fin (m - t₁) → ℕ+) (k : ℕ),
        k ≤ m - t₁ → wordPrefixSum (e3 (u₀, mid, u₂)) (t₁ + k) =
          wordTotalSum u₀ + (mid : ℕ) + wordPrefixSum u₂ k := by
      intro u₀ mid u₂ k hk
      unfold wordPrefixSum wordTotalSum
      have hpart : ∀ i : Fin m,
          (if i.1 < t₁ + k then (e3 (u₀, mid, u₂) i : ℕ) else 0) =
            (if i.1 < L₀ then (e3 (u₀, mid, u₂) i : ℕ) else 0) +
            ((if i.1 = L₀ then (e3 (u₀, mid, u₂) i : ℕ) else 0) +
             (if t₁ ≤ i.1 ∧ i.1 < t₁ + k then (e3 (u₀, mid, u₂) i : ℕ) else 0)) := by
        intro i
        by_cases h1 : i.1 < L₀
        · have h2 : i.1 < t₁ + k := by omega
          have h3 : i.1 ≠ L₀ := by omega
          have h4 : ¬ (t₁ ≤ i.1 ∧ i.1 < t₁ + k) := by omega
          rw [ite_eq_left h2, ite_eq_left h1, ite_eq_right h3, ite_eq_right h4]; omega
        · by_cases h2 : i.1 = L₀
          · have h3 : i.1 < t₁ + k := by omega
            have h4 : ¬ (t₁ ≤ i.1 ∧ i.1 < t₁ + k) := by omega
            rw [ite_eq_left h3, ite_eq_right h1, ite_eq_left h2, ite_eq_right h4]; omega
          · have h3 : t₁ ≤ i.1 := by omega
            by_cases h4 : i.1 < t₁ + k
            · rw [ite_eq_left h4, ite_eq_right h1, ite_eq_right h2, ite_eq_left ⟨h3, h4⟩]; omega
            · rw [ite_eq_right h4, ite_eq_right h1, ite_eq_right h2, ite_eq_right (fun hc => h4 hc.2)]
      simp_rw [hpart, Finset.sum_add_distrib]
      have h1 : (∑ i : Fin m, if i.1 < L₀ then (e3 (u₀, mid, u₂) i : ℕ) else 0) =
          ∑ x : Fin L₀, (u₀ x : ℕ) := hpre_eq u₀ mid u₂
      have h2 : (∑ i : Fin m, if i.1 = L₀ then (e3 (u₀, mid, u₂) i : ℕ) else 0) = (mid : ℕ) := by
        rw [Finset.sum_eq_single (⟨L₀, by omega⟩ : Fin m)]
        · rw [ite_eq_left rfl]
          have hc : Fin.cast hm_split.symm ⟨L₀, by omega⟩ = Fin.castAdd (m - t₁) (Fin.last L₀) := Fin.ext rfl
          change ((Fin.append (Fin.snoc u₀ mid) u₂ (Fin.cast hm_split.symm ⟨L₀, _⟩) : ℕ+) : ℕ) = _
          rw [hc, Fin.append_left, Fin.snoc_last]
        · intro i _ hne; exact ite_eq_right fun heq => hne (Fin.ext heq)
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have h3 : (∑ i : Fin m, if t₁ ≤ i.1 ∧ i.1 < t₁ + k then (e3 (u₀, mid, u₂) i : ℕ) else 0) =
          ∑ x : Fin (m - t₁), if x.1 < k then (u₂ x : ℕ) else 0 := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_bij (fun i hi => ⟨i.1 - t₁, by omega⟩) ?_ ?_ ?_ ?_
        · intro i hi
          have h := (Finset.mem_filter.mp hi).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        · intro i₁ hi₁ i₂ hi₂ h
          have h1 := (Finset.mem_filter.mp hi₁).2.1
          have h2 := (Finset.mem_filter.mp hi₂).2.1
          have hv := congrArg Fin.val h
          exact Fin.ext (by dsimp at hv; omega)
        · intro x hx
          have hx_lt := (Finset.mem_filter.mp hx).2
          refine ⟨⟨t₁ + x.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, ?_⟩
          exact Fin.ext (by simp)
        · intro i hi
          have h1 := (Finset.mem_filter.mp hi).2.1
          have hc : Fin.cast hm_split.symm i = Fin.natAdd (L₀ + 1) ⟨i.1 - t₁, by omega⟩ :=
            Fin.ext (by simp [t₁]; omega)
          change ((Fin.append (Fin.snoc u₀ mid) u₂ (Fin.cast hm_split.symm i) : ℕ+) : ℕ) = _
          rw [hc, Fin.append_right]
      rw [h1, h2, h3]; ring
    have hsplit_imp : ∀ p : (Fin L₀ → ℕ+) × ℕ+ × (Fin (m - t₁) → ℕ+),
        isSegCap m T (e3 p) →
        (2 ^ (wordTotalSum p.1 + 1) < 3 ^ m ∧ isSegCap (m - t₁) T' p.2.2) := by
      rintro ⟨u₀, mid, u₂⟩ hseg
      refine ⟨?_, ?_⟩
      · have h0 := hseg 0 L₀ (Or.inl rfl) (Nat.zero_le _) (by omega)
          (fun j hj => by have := hi1_le j hj; omega)
        have hS0 : wordPrefixSum (e3 (u₀, mid, u₂)) 0 = 0 := by unfold wordPrefixSum; simp
        rwa [hpre_eq, hS0, Nat.sub_zero, Nat.sub_zero] at h0
      · intro a' c' ha' hac' hc' hno'
        have ha_orig : t₁ + a' = 0 ∨ ∃ j ∈ T, j.1 + 1 = t₁ + a' := by
          rcases ha' with rfl | ⟨j', hj', hj'eq⟩
          · exact Or.inr ⟨i₁, hi1_mem, by omega⟩
          · rw [Finset.mem_image] at hj'
            obtain ⟨⟨j, hj_er⟩, _, rfl⟩ := hj'
            have hj_t1 := (Finset.mem_filter.mp (hsub_Ioo hj_er)).2
            have hj_mem := (Finset.mem_erase.mp hj_er).2
            refine Or.inr ⟨j, hj_mem, ?_⟩
            dsimp only [shiftEmb] at hj'eq; omega
        have hno_orig : ∀ j ∈ T, ¬ (t₁ + a' ≤ j.1 ∧ j.1 < t₁ + c') := by
          intro j hj ⟨h1, h2⟩
          have hj_ne : j ≠ i₁ := fun h => by subst h; omega
          have hj_er : j ∈ T.erase i₁ := Finset.mem_erase.mpr ⟨hj_ne, hj⟩
          have hj'_mem : shiftEmb ⟨j, hj_er⟩ ∈ T' :=
            Finset.mem_image.mpr ⟨⟨j, hj_er⟩, Finset.mem_attach _ _, rfl⟩
          exact hno' (shiftEmb ⟨j, hj_er⟩) hj'_mem ⟨by dsimp [shiftEmb]; omega, by dsimp [shiftEmb]; omega⟩
        have hcap := hseg (t₁ + a') (t₁ + c') ha_orig (by omega) (by omega) hno_orig
        rw [hsuf_eq u₀ mid u₂ c' (by omega), hsuf_eq u₀ mid u₂ a' (by omega)] at hcap
        have hsub_eq : wordTotalSum u₀ + (mid : ℕ) + wordPrefixSum u₂ c' -
            (wordTotalSum u₀ + (mid : ℕ) + wordPrefixSum u₂ a') =
            wordPrefixSum u₂ c' - wordPrefixSum u₂ a' := by omega
        have hm_eq' : m - (t₁ + a') = (m - t₁) - a' := by omega
        rwa [hsub_eq, hm_eq'] at hcap
    have hfactor_prob : geomProb m (isSegCap m T) ≤
        geomProb L₀ (fun u₀ => 2 ^ (wordTotalSum u₀ + 1) < 3 ^ m) *
        geomProb (m - t₁) (isSegCap (m - t₁) T') := by
      unfold geomProb
      rw [← e3.tsum_eq]
      have hpt : ∀ p : (Fin L₀ → ℕ+) × ℕ+ × (Fin (m - t₁) → ℕ+),
          (if isSegCap m T (e3 p) then pnatWordWeight (e3 p) else 0) ≤
            (if 2 ^ (wordTotalSum p.1 + 1) < 3 ^ m then pnatWordWeight p.1 else 0) *
            (pnatGeomWeight p.2.1 *
              if isSegCap (m - t₁) T' p.2.2 then pnatWordWeight p.2.2 else 0) := by
        intro p
        by_cases h : isSegCap m T (e3 p)
        · obtain ⟨h1, h2⟩ := hsplit_imp p h
          rw [ite_eq_left h, ite_eq_left h1, ite_eq_left h2, hw_e3 p]; ring_nf; exact le_rfl
        · rw [ite_eq_right h]
          have h1 : 0 ≤ if 2 ^ (wordTotalSum p.1 + 1) < 3 ^ m then pnatWordWeight p.1 else 0 := by
            split_ifs; exact pnatWordWeight_nonneg _; exact le_rfl
          have h2 : 0 ≤ pnatGeomWeight p.2.1 := by unfold pnatGeomWeight; positivity
          have h3 : 0 ≤ if isSegCap (m - t₁) T' p.2.2 then pnatWordWeight p.2.2 else 0 := by
            split_ifs; exact pnatWordWeight_nonneg _; exact le_rfl
          positivity
      have hs_pre := summable_pnatWordWeight_ite L₀ (fun u₀ => 2 ^ (wordTotalSum u₀ + 1) < 3 ^ m)
      have hs_mid : Summable pnatGeomWeight := by
        have h : pnatGeomWeight = fun (b : ℕ+) => geomBiased (1 / 2) ((b : ℕ) - 1) := by
          ext b; unfold pnatGeomWeight geomBiased
          have h12 : (1 : ℝ) - 1 / 2 = 2⁻¹ := by norm_num
          have h12' : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
          rw [h12, h12', ← pow_succ', Nat.sub_add_cancel b.pos]
        rw [h]
        exact (natEquivPNat.symm.summable_iff (f := geomBiased (1 / 2))).mpr
          (summable_geomBiased (by norm_num) (by norm_num))
      have htsum_mid : ∑' b : ℕ+, pnatGeomWeight b = 1 := by
        have h : pnatGeomWeight = fun (b : ℕ+) => geomBiased (1 / 2) ((b : ℕ) - 1) := by
          ext b; unfold pnatGeomWeight geomBiased
          have h12 : (1 : ℝ) - 1 / 2 = 2⁻¹ := by norm_num
          have h12' : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
          rw [h12, h12', ← pow_succ', Nat.sub_add_cancel b.pos]
        rw [h]
        have heq := natEquivPNat.symm.tsum_eq (geomBiased (1 / 2))
        exact heq.trans (tsum_geomBiased (by norm_num) (by norm_num))
      have hs_suf := summable_pnatWordWeight_ite (m - t₁) (isSegCap (m - t₁) T')
      have hs_ms := Summable.mul_of_nonneg hs_mid hs_suf
        (fun b => by unfold pnatGeomWeight; positivity)
        (fun u₂ => by split_ifs; exact pnatWordWeight_nonneg _; exact le_rfl)
      have hs_all := Summable.mul_of_nonneg hs_pre hs_ms
        (fun u₀ => by split_ifs; exact pnatWordWeight_nonneg _; exact le_rfl)
        (fun q => mul_nonneg (by unfold pnatGeomWeight; positivity)
          (by split_ifs; exact pnatWordWeight_nonneg _; exact le_rfl))
      have hs_lhs : Summable (fun p : (Fin L₀ → ℕ+) × ℕ+ × (Fin (m - t₁) → ℕ+) =>
          if isSegCap m T (e3 p) then pnatWordWeight (e3 p) else 0) :=
        (e3.summable_iff (f := fun b => if isSegCap m T b then pnatWordWeight b else 0)).mpr
          (summable_pnatWordWeight_ite m _)
      dsimp only
      refine (Summable.tsum_le_tsum hpt hs_lhs hs_all).trans ?_
      rw [← hs_pre.tsum_mul_tsum hs_ms hs_all, ← hs_mid.tsum_mul_tsum hs_suf hs_ms, htsum_mid, one_mul]
      refine le_of_eq (congrArg₂ (· * ·) ?_ ?_)
      · refine tsum_congr fun u₀ => by congr 1
      · refine tsum_congr fun u₂ => by congr 1
    obtain ⟨hcr_pos, _, _, hcr_pow⟩ := theorem_cSeq_pos_and_strictAnti r
    have hpre_ub := geomProb_prefix_cap_markov L₀ m hcr_pos
    have hsuf_ub := geomProb_isSegCap_le r (m - t₁) hm'_ge T' hT'_card
    have hcancel_nat : ((m - t₁ - r - 2 : ℕ) : ℝ) + (L₀ : ℝ) = ((m - (r + 1) - 2 : ℕ) : ℝ) := by
      exact_mod_cast (show m - t₁ - r - 2 + L₀ = m - (r + 1) - 2 by omega)
    have hm_decomp : (m : ℝ) = ((m - (r + 1) - 2 : ℕ) : ℝ) + ((r : ℝ) + 3) := by
      have : m = (m - (r + 1) - 2) + (r + 3) := by omega
      exact_mod_cast this
    have hextra_le : Real.exp ((((r : ℝ) + 3) * Real.logb 2 3 - 1) * Real.log ((1 + Real.exp (cSeq r)) / 2)) ≤ 2 := by
      have hcr50 : cSeq r ≤ 3 / 50 := by
        have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ r := one_le_pow₀ (by norm_num)
        have hdiv : cSeq 0 / (4 : ℝ) ^ r ≤ cSeq 0 :=
          div_le_self (by linarith [cSeq_zero_gt_one_div_twenty]) h4
        linarith [hcr_pow, hdiv, cSeq_zero_lt_three_div_fifty]
      have hlam_le : Real.log ((1 + Real.exp (cSeq r)) / 2) ≤ cSeq r := by
        have h1 : Real.log ((1 + Real.exp (cSeq r)) / 2) ≤ (1 + Real.exp (cSeq r)) / 2 - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have h2 : Real.exp (cSeq r) ≤ 1 + 2 * cSeq r := by
          have hex := exp_le_inv_one_sub (x := cSeq r) (by linarith)
          have hinv : (1 - cSeq r)⁻¹ ≤ 1 + 2 * cSeq r := by
            rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
          exact hex.trans hinv
        linarith
      have hlin_pow : ((r : ℝ) + 3) ≤ 3 * (2 : ℝ) ^ r := by
        have hnat : ∀ n : ℕ, n + 3 ≤ 3 * 2 ^ n := fun n => by
          induction n with
          | zero => decide
          | succ k ih => rw [pow_succ]; omega
        exact_mod_cast hnat r
      have h2_le_4 : (2 : ℝ) ^ r / (4 : ℝ) ^ r ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) r
      have hα_lt2 : Real.logb 2 3 < 2 := by linarith [logb_two_three_lt]
      have hexp_arg : (((r : ℝ) + 3) * Real.logb 2 3 - 1) * Real.log ((1 + Real.exp (cSeq r)) / 2) ≤ Real.log 2 := by
        have hlam_nn : 0 ≤ Real.log ((1 + Real.exp (cSeq r)) / 2) :=
          Real.log_nonneg (by linarith [Real.one_lt_exp_iff.mpr hcr_pos])
        have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
          have hexp12 : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
            have hsq : (Real.exp ((1 : ℝ) / 2)) ^ 2 ≤ 2 ^ 2 := by
              rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num]
              linarith [Real.exp_one_lt_d9]
            nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
          exact (Real.le_log_iff_exp_le (by norm_num)).mpr hexp12
        calc (((r : ℝ) + 3) * Real.logb 2 3 - 1) * Real.log ((1 + Real.exp (cSeq r)) / 2)
            ≤ (3 * (2 : ℝ) ^ r * 2) * (cSeq 0 / (4 : ℝ) ^ r) := by
              refine mul_le_mul ?_ (hlam_le.trans hcr_pow) hlam_nn (by positivity)
              have : ((r : ℝ) + 3) * Real.logb 2 3 ≤ (3 * (2 : ℝ) ^ r) * 2 :=
                mul_le_mul hlin_pow hα_lt2.le (by linarith [logb_two_three_gt]) (by positivity)
              linarith
          _ = 6 * cSeq 0 * ((2 : ℝ) ^ r / (4 : ℝ) ^ r) := by ring
          _ ≤ 6 * (3 / 50) * 1 := by
              have h1 : 6 * cSeq 0 ≤ 6 * (3 / 50) := by linarith [cSeq_zero_lt_three_div_fifty]
              exact mul_le_mul h1 h2_le_4 (by positivity) (by norm_num)
          _ ≤ Real.log 2 := by linarith
      calc Real.exp ((((r : ℝ) + 3) * Real.logb 2 3 - 1) * Real.log ((1 + Real.exp (cSeq r)) / 2))
          ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hexp_arg
        _ = 2 := Real.exp_log (by norm_num)
    have hprod_eq :
        (Real.exp (((m : ℝ) * Real.logb 2 3 - 1) * Real.log ((1 + Real.exp (cSeq r)) / 2)) *
          Real.exp (-cSeq r * (L₀ : ℝ))) *
        ((2 : ℝ) ^ r * Real.exp (-cSeq r * ((m - t₁ - r - 2 : ℕ) : ℝ))) =
        (2 : ℝ) ^ r *
          Real.exp ((((r : ℝ) + 3) * Real.logb 2 3 - 1) * Real.log ((1 + Real.exp (cSeq r)) / 2)) *
          Real.exp (-cSeq (r + 1) * ((m - (r + 1) - 2 : ℕ) : ℝ)) := by
      have hre : (Real.exp (((m : ℝ) * Real.logb 2 3 - 1) * Real.log ((1 + Real.exp (cSeq r)) / 2)) *
          Real.exp (-cSeq r * (L₀ : ℝ))) *
          ((2 : ℝ) ^ r * Real.exp (-cSeq r * ((m - t₁ - r - 2 : ℕ) : ℝ))) =
          (2 : ℝ) ^ r *
          (Real.exp (((m : ℝ) * Real.logb 2 3 - 1) * Real.log ((1 + Real.exp (cSeq r)) / 2)) *
           (Real.exp (-cSeq r * (L₀ : ℝ)) * Real.exp (-cSeq r * ((m - t₁ - r - 2 : ℕ) : ℝ)))) := by ring
      rw [hre, ← Real.exp_add, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2
      change (((m : ℝ) * Real.logb 2 3 - 1) * Real.log ((1 + Real.exp (cSeq r)) / 2) +
          (-cSeq r * (L₀ : ℝ) + -cSeq r * ((m - t₁ - r - 2 : ℕ) : ℝ))) =
        (((r : ℝ) + 3) * Real.logb 2 3 - 1) * Real.log ((1 + Real.exp (cSeq r)) / 2) +
          -(cSeq r - Real.logb 2 3 * Real.log ((1 + Real.exp (cSeq r)) / 2)) * ((m - (r + 1) - 2 : ℕ) : ℝ)
      rw [hm_decomp]
      have hsum : -cSeq r * (L₀ : ℝ) + -cSeq r * ((m - t₁ - r - 2 : ℕ) : ℝ) =
          -cSeq r * ((m - (r + 1) - 2 : ℕ) : ℝ) := by
        rw [← hcancel_nat]; ring
      rw [hsum]; ring
    calc geomProb m (isSegCap m T)
        ≤ geomProb L₀ (fun u₀ => 2 ^ (wordTotalSum u₀ + 1) < 3 ^ m) *
            geomProb (m - t₁) (isSegCap (m - t₁) T') := hfactor_prob
      _ ≤ (Real.exp (((m : ℝ) * Real.logb 2 3 - 1) * Real.log ((1 + Real.exp (cSeq r)) / 2)) *
            Real.exp (-cSeq r * (L₀ : ℝ))) *
          ((2 : ℝ) ^ r * Real.exp (-cSeq r * ((m - t₁ - r - 2 : ℕ) : ℝ))) :=
          mul_le_mul hpre_ub hsuf_ub (geomProb_nonneg _ _) (by positivity)
      _ = (2 : ℝ) ^ r *
            Real.exp ((((r : ℝ) + 3) * Real.logb 2 3 - 1) * Real.log ((1 + Real.exp (cSeq r)) / 2)) *
            Real.exp (-cSeq (r + 1) * ((m - (r + 1) - 2 : ℕ) : ℝ)) := hprod_eq
      _ ≤ (2 : ℝ) ^ r * 2 * Real.exp (-cSeq (r + 1) * ((m - (r + 1) - 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hextra_le (by positivity))
            (Real.exp_pos _).le
      _ = (2 : ℝ) ^ (r + 1) * Real.exp (-cSeq (r + 1) * ((m - (r + 1) - 2 : ℕ) : ℝ)) := by
          rw [pow_succ]

/-- **Part 2, Headline Theorem 6 (`theorem_unconditional_bounded_wraparound_exp_decay`):**
For EVERY `r : ℕ`, EVERY `m ≥ r + 3`, and EVERY `u : ℤ` with `¬ (3 ∣ u)`:
`ℙ(wrapCount(m, u, b) = r) ≤ choose (m - 2) r * 2^r * exp(-cSeq r * (m - r - 2))`! -/
theorem theorem_unconditional_bounded_wraparound_exp_decay (r : ℕ) {m : ℕ} (hm : r + 3 ≤ m)
    {u : ℤ} (hu : ¬ (3 : ℤ) ∣ u) :
    geomProb m (fun b => wrapCount m u b = r) ≤
      (((m - 2).choose r : ℕ) : ℝ) * (2 : ℝ) ^ r *
        Real.exp (-cSeq r * ((m - r - 2 : ℕ) : ℝ)) := by
  let S : Finset (Finset (Fin (m - 2))) := Finset.powersetCard r (Finset.univ : Finset (Fin (m - 2)))
  have hS_card : S.card = (m - 2).choose r := by
    dsimp only [S]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hpart : ∀ b : Fin m → ℕ+,
      (if wrapCount m u b = r then pnatWordWeight b else 0) =
        ∑ T ∈ S, if wrapSet m u b = T then pnatWordWeight b else 0 := by
    intro b
    by_cases h : wrapCount m u b = r
    · rw [ite_eq_left h]
      symm
      rw [Finset.sum_eq_single (wrapSet m u b)]
      · rw [ite_eq_left rfl]
      · intro T _ hne; exact ite_eq_right (Ne.symm hne)
      · intro hnot
        exfalso; apply hnot
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h⟩
    · rw [ite_eq_right h]
      symm
      refine Finset.sum_eq_zero fun T hT => ?_
      refine ite_eq_right fun heq => h ?_
      unfold wrapCount; rw [heq]; exact (Finset.mem_powersetCard.mp hT).2
  have hsum_eq : geomProb m (fun b => wrapCount m u b = r) =
      ∑ T ∈ S, geomProb m (fun b => wrapSet m u b = T) := by
    unfold geomProb
    trans (∑' b : Fin m → ℕ+, ∑ T ∈ S, if wrapSet m u b = T then pnatWordWeight b else 0)
    · refine tsum_congr fun b => ?_
      rw [← hpart b]; congr 1
    · refine Eq.trans (Summable.tsum_finsetSum fun T _ => ?_) ?_
      · exact Summable.of_nonneg_of_le
          (fun b => by split_ifs; exact pnatWordWeight_nonneg b; exact le_rfl)
          (fun b => by split_ifs; exact le_rfl; exact pnatWordWeight_nonneg b)
          (summable_pnatWordWeight m)
      · exact Finset.sum_congr rfl fun T _ => tsum_congr fun b => by congr 1
  rw [hsum_eq]
  have hperT : ∀ T ∈ S, geomProb m (fun b => wrapSet m u b = T) ≤
      (2 : ℝ) ^ r * Real.exp (-cSeq r * ((m - r - 2 : ℕ) : ℝ)) := by
    intro T hT
    have hcardT : T.card = r := (Finset.mem_powersetCard.mp hT).2
    have himp : ∀ b : Fin m → ℕ+, wrapSet m u b = T → isSegCap m T b := by
      intro b heq a c _ hac hc hno
      have hzero : ∀ i : Fin m, a ≤ i.1 → i.1 < c → wrapK m u b i = 0 := by
        intro i hi1 hi2
        by_contra hne
        have hmem : (⟨i.1, by omega⟩ : Fin (m - 2)) ∈ T := by
          rw [← heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        exact hno ⟨i.1, by omega⟩ hmem ⟨hi1, hi2⟩
      exact (theorem_hit_independent_zero_wraparound_segment_cap (by omega) hu b hac hc hzero).2.1
    exact (geomProb_mono himp).trans (geomProb_isSegCap_le r m (by omega) T hcardT)
  calc ∑ T ∈ S, geomProb m (fun b => wrapSet m u b = T)
      ≤ ∑ _T ∈ S, ((2 : ℝ) ^ r * Real.exp (-cSeq r * ((m - r - 2 : ℕ) : ℝ))) :=
        Finset.sum_le_sum hperT
    _ = (S.card : ℝ) * ((2 : ℝ) ^ r * Real.exp (-cSeq r * ((m - r - 2 : ℕ) : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (((m - 2).choose r : ℕ) : ℝ) * (2 : ℝ) ^ r * Real.exp (-cSeq r * ((m - r - 2 : ℕ) : ℝ)) := by
        rw [hS_card]; ring

end Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay

/-! ## Axiom Verification (`#print axioms` on ALL Headline Theorems) -/

#print axioms Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.lemma_syrL2Sq_mono
#print axioms Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.lemma_syrL2Sq_cyclic_recurrence
#print axioms Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.lemma_syrL2Sq_exact_diagonal_lower_bound
#print axioms Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.theorem_biased_non_L2_strict_subcritical
#print axioms Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.theorem_biased_non_L2_critical_boundary
#print axioms Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.theorem_biased_non_L2_all_subcritical_and_critical
#print axioms Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.lemma_fixedSum_shared_prefix_lower_bound
#print axioms Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.theorem_raw_SFC_exponential_blowup
#print axioms Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.corollary_raw_SFC_disproved
#print axioms Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.theorem_deterministic_two_step_tail_hits
#print axioms Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.theorem_zero_wraparound_on_123
#print axioms Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.theorem_telescoping_wraparound_identity
#print axioms Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.theorem_telescoping_wraparound_identity_sym
#print axioms Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.theorem_hit_independent_zero_wraparound_segment_cap
#print axioms Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.theorem_cSeq_pos_and_strictAnti
#print axioms Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.theorem_unconditional_zero_wraparound_exp_decay
#print axioms Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay.theorem_unconditional_bounded_wraparound_exp_decay
