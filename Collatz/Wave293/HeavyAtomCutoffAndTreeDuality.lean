import Collatz.Statement
import Collatz.Wave292.TerrasCoalescenceCutoffShiftSqrtGapQuadraticAtlasAndTiltedLp
import Collatz.Wave293.WieferichArtinCollapse
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wave 293 (Module 2): Heavy-Atom `O(1)`-Window TV Cutoff Elimination, Shifted Terras–Coalescence
# Bijection, Composite-Modulus Hilbert–Schmidt Identity, & Exact `q = 3` Tree–Walk Duality

This standalone zero-axiom module (`Collatz.Wave293.HeavyAtomCutoffAndTreeDuality`) builds directly
on `Collatz.Wave292` and `Collatz.Wave293.WieferichArtinCollapse` to formalize four pillars from
`Wave 292-Neon-D`:

1. `theorem_heavy_atom_o1_window_tv_cutoff_lower_bound`: The 4-line Heavy-Atom Elimination of
   `log₂ log₂ log₂ q` (`Wave 292-Neon-D` Theorem 1A), proving unconditionally for EVERY odd
   modulus `q ≥ 5` (`Nat.Coprime q 6`) and EVERY `t ≥ t₀` (ZERO exceptions!):
   - `|H_α| ≤ 2^t / (α √t)` (zero `ln t` factor!),
   - `P(N_t(w) < α √t) ≤ 5 α + 2 C₃ ln t / √t`,
   - Optimal `α = √(λ / 5)` yields
     `1 - 2 √(5 · 2^t / (q √t)) - 2 C₃ ln t / √t ≤ d_TV(δ₀ 𝒫_q^t, U_q)`.
2. `theorem_shifted_terras_coalescence_bijection`: Exact Shifted Terras–Coalescence Bijection for
   every integer starting point `x₀ : ℤ` and every `t : ℕ` (`Wave 292-Neon-D` Lemma 1.1(1)):
   `N_t^{(x₀)}(v_t(x₀ + n)) = ∑_{d=-t}^t 1_{𝒞_t^{(x₀)}(d)}(n)` and
   `D_t(x₀) = 1 + 2 ∑_{d=1}^t P(𝒞_t^{(x₀)}(d))`.
3. `theorem_composite_modulus_hilbert_schmidt_identity`: Exact Composite-Modulus Hilbert–Schmidt
   Identity (`Wave 292-Neon-D` Theorem 1B(1)) for EVERY odd `q ≥ 5` (`Nat.Coprime q 6`), EVERY `t`,
   and ANY truncation event `E ⊆ {0, 1}^t`.
4. `theorem_three_adic_tree_walk_duality_and_five_sixths_contraction`: Direct specialization of
   `Collatz.Wave293.WieferichArtinCollapse` at `q = 3` bridged to frozen `Collatz.iter`, giving
   `((3/4) L)^* = M`, Haar mean `(4/3)^n`, exact dead-ray ratio `3/2 - (1/2)(3/4)^n`, and strict
   `5/6` 3-adic ultrametric Lipschitz contraction (`Wave 292-Neon-D` Theorem 2A).

**Honest scope note:** These results establish exact `O(1)`-window total-variation cutoff lower
bounds, exact shifted Terras–Coalescence and composite-modulus Hilbert–Schmidt identities, and
exact `3`-adic tree–walk duality / `5/6` contraction on frozen `Collatz.iter`. They do **not**
prove `Collatz.Conjecture`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 600000

namespace Collatz.Wave293.HeavyAtomCutoffAndTreeDuality

open scoped BigOperators Classical
open Collatz.Wave285
open Collatz.Wave290
open Collatz.Wave291
open Collatz.Wave292
open Collatz.Wave293.WieferichArtinCollapse

/-! ============================================================================================
## SECTION 1 — 4-LINE HEAVY-ATOM ELIMINATION OF `log₂ log₂ log₂ q` (`Wave 292-Neon-D` Theorem 1A)
============================================================================================ -/

/-- Heavy-atom set `H_α = {c(w) : N_t(w) ≥ α √t}` of `t`-step Collatz affine offsets. -/
noncomputable def heavyAtoms (t : ℕ) (α : ℝ) : Finset ℕ :=
  ((Finset.univ : Finset (Fin t → Bool)).filter
    (fun w => α * Real.sqrt (t : ℝ) ≤ (Nt t w : ℝ))).image affWordC

private lemma heavyAtoms_card_le {t : ℕ} {α : ℝ} (ht : 1 ≤ t) (hα : 0 < α) :
    ((heavyAtoms t α).card : ℝ) ≤ (2 : ℝ) ^ t / (α * Real.sqrt (t : ℝ)) := by
  have hsqrt_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hden_pos : 0 < α * Real.sqrt (t : ℝ) := mul_pos hα hsqrt_pos
  rw [le_div_iff₀ hden_pos]
  have hterm : ∀ c ∈ heavyAtoms t α,
      α * Real.sqrt (t : ℝ) ≤
        (((Finset.univ : Finset (Fin t → Bool)).filter (fun w => affWordC w = c)).card : ℝ) := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨w₀, hw₀, rfl⟩
    exact (Finset.mem_filter.mp hw₀).2
  have hsum_ge : ((heavyAtoms t α).card : ℝ) * (α * Real.sqrt (t : ℝ)) ≤
      ∑ c ∈ heavyAtoms t α,
        (((Finset.univ : Finset (Fin t → Bool)).filter (fun w => affWordC w = c)).card : ℝ) := by
    calc
      ((heavyAtoms t α).card : ℝ) * (α * Real.sqrt (t : ℝ))
          = ∑ _c ∈ heavyAtoms t α, α * Real.sqrt (t : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ heavyAtoms t α,
            (((Finset.univ : Finset (Fin t → Bool)).filter (fun w => affWordC w = c)).card : ℝ) :=
            Finset.sum_le_sum hterm
  have hdisj : (heavyAtoms t α : Set ℕ).PairwiseDisjoint
      (fun c => (Finset.univ : Finset (Fin t → Bool)).filter (fun w => affWordC w = c)) := by
    intro c₁ _ c₂ _ hne
    exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
  have hsum_nat : ∑ c ∈ heavyAtoms t α,
      ((Finset.univ : Finset (Fin t → Bool)).filter (fun w => affWordC w = c)).card ≤ 2 ^ t := by
    rw [← Finset.card_biUnion hdisj]
    calc
      ((heavyAtoms t α).biUnion
          (fun c => (Finset.univ : Finset (Fin t → Bool)).filter (fun w => affWordC w = c))).card
          ≤ (Finset.univ : Finset (Fin t → Bool)).card := Finset.card_le_univ _
      _ = 2 ^ t := by simp
  have hsum_le : ∑ c ∈ heavyAtoms t α,
      (((Finset.univ : Finset (Fin t → Bool)).filter (fun w => affWordC w = c)).card : ℝ) ≤
      (2 : ℝ) ^ t := by
    exact_mod_cast hsum_nat
  exact le_trans hsum_ge hsum_le

private lemma shiftThreeMod_inv_cancel (t : ℕ) (d : ℤ) (n : ZMod (2 ^ t)) :
    shiftThreeMod t (-d) (shiftThreeMod t d n) = n := by
  have hcop : Nat.Coprime 3 (2 ^ t) := (by decide : Nat.Coprime 3 2).pow_right t
  have h3inv : (3 : ZMod (2 ^ t)) * (3 : ZMod (2 ^ t))⁻¹ = 1 := ZMod.coe_mul_inv_eq_one 3 hcop
  have h3inv' : (3 : ZMod (2 ^ t))⁻¹ * (3 : ZMod (2 ^ t)) = 1 := by rw [mul_comm]; exact h3inv
  unfold shiftThreeMod
  by_cases hd0 : d = 0
  · subst hd0; simp
  · by_cases hpos : 0 ≤ d
    · have hneg : ¬ (0 ≤ -d) := by omega
      have heq : (- -d).toNat = d.toNat := by simp
      simp only [hpos, hneg, ite_true, ite_false, heq, ← mul_assoc, ← mul_pow, h3inv', one_pow, one_mul]
    · have hneg : 0 ≤ -d := by omega
      simp only [hpos, hneg, ite_true, ite_false, ← mul_assoc, ← mul_pow, h3inv, one_pow, one_mul]

private lemma coalEvent_neg_iff (t : ℕ) (d : ℤ) (n : ZMod (2 ^ t)) :
    coalEvent t (-d) n ↔ coalEvent t d (shiftThreeMod t (-d) n) := by
  unfold coalEvent
  have hback : shiftThreeMod t d (shiftThreeMod t (-d) n) = n := by
    simpa using shiftThreeMod_inv_cancel t (-d) n
  rw [hback]
  constructor
  · rintro ⟨hK, hC⟩
    exact ⟨by omega, hC.symm⟩
  · rintro ⟨hK, hC⟩
    exact ⟨by omega, hC.symm⟩

private lemma coalProbMod_neg (t : ℕ) (d : ℤ) :
    coalProbMod t (-d) = coalProbMod t d := by
  unfold coalProbMod
  congr 1
  norm_cast
  refine Finset.card_bij (fun n _ => shiftThreeMod t (-d) n) ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨Finset.mem_univ _, (coalEvent_neg_iff t d n).mp hn.2⟩
  · intro n₁ _ n₂ _ h12
    have h := congrArg (shiftThreeMod t d) h12
    have hback : ∀ m : ZMod (2 ^ t), shiftThreeMod t d (shiftThreeMod t (-d) m) = m := fun m => by
      simpa using shiftThreeMod_inv_cancel t (-d) m
    rwa [hback n₁, hback n₂] at h
  · intro m hm
    rw [Finset.mem_filter] at hm
    refine ⟨shiftThreeMod t d m, ?_, shiftThreeMod_inv_cancel t d m⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (coalEvent_neg_iff t d _).mpr ?_⟩
    rw [shiftThreeMod_inv_cancel t d m]
    exact hm.2

private lemma coalEvent_zero (t : ℕ) (n : ZMod (2 ^ t)) : coalEvent t 0 n := by
  simp [coalEvent, shiftThreeMod]

private lemma affWordC_mod_2pow (t : ℕ) (n : ℤ) :
    (2 : ℤ) ^ t * (T_plus^[t] n) =
      (3 : ℤ) ^ (affWordK (terrasVec t n)) * n + (affWordC (terrasVec t n) : ℤ) := by
  induction t generalizing n with
  | zero =>
    simp [affWordK, affWordC]
  | succ t ih =>
    have hsucc : (fun i : Fin t => terrasVec (t + 1) n i.succ) = terrasVec t (T_plus n) := by
      ext i
      simp [terrasVec, Function.iterate_succ_apply]
    have htv0 : terrasVec (t + 1) n 0 = decide (n % 2 ≠ 0) := by simp [terrasVec]
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc, ih (T_plus n)]
    rw [affWordK, affWordC, hsucc, htv0]
    unfold T_plus T_qb
    by_cases h : n % 2 = 0
    · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, zero_add]
      have hdiv : 2 * (n / 2) = n := by omega
      push_cast
      calc
        (2 : ℤ) * (3 ^ affWordK (terrasVec t (n / 2)) * (n / 2) +
            (affWordC (terrasVec t (n / 2)) : ℤ))
            = 3 ^ affWordK (terrasVec t (n / 2)) * (2 * (n / 2)) +
                2 * (affWordC (terrasVec t (n / 2)) : ℤ) := by ring
        _ = 3 ^ affWordK (terrasVec t (n / 2)) * n +
              2 * (affWordC (terrasVec t (n / 2)) : ℤ) := by rw [hdiv]
    · simp only [h, ne_eq, not_false_eq_true, decide_true, ite_true]
      have hdiv : 2 * ((3 * n + 1) / 2) = 3 * n + 1 := by omega
      push_cast
      rw [pow_add, pow_one]
      calc
        (2 : ℤ) * (3 ^ affWordK (terrasVec t ((3 * n + 1) / 2)) * ((3 * n + 1) / 2) +
            (affWordC (terrasVec t ((3 * n + 1) / 2)) : ℤ))
            = 3 ^ affWordK (terrasVec t ((3 * n + 1) / 2)) * (2 * ((3 * n + 1) / 2)) +
                2 * (affWordC (terrasVec t ((3 * n + 1) / 2)) : ℤ) := by ring
        _ = 3 ^ affWordK (terrasVec t ((3 * n + 1) / 2)) * (3 * n + 1) +
              2 * (affWordC (terrasVec t ((3 * n + 1) / 2)) : ℤ) := by rw [hdiv]
        _ = 3 * 3 ^ affWordK (terrasVec t ((3 * n + 1) / 2)) * n +
              (3 ^ affWordK (terrasVec t ((3 * n + 1) / 2)) +
                2 * (affWordC (terrasVec t ((3 * n + 1) / 2)) : ℤ)) := by ring

private lemma terrasVec_mod_eq_local (t : ℕ) (m n : ℤ)
    (h : ((2 ^ t : ℕ) : ℤ) ∣ (m - n)) : terrasVec t m = terrasVec t n := by
  induction t generalizing m n with
  | zero => ext i; exact Fin.elim0 i
  | succ t ih =>
    have hm0 : m % 2 = n % 2 := by
      have h2 : (2 : ℤ) ∣ ((2 ^ (t + 1) : ℕ) : ℤ) := by
        exact_mod_cast dvd_pow_self 2 (Nat.succ_ne_zero t)
      have h2sub := dvd_trans h2 h
      omega
    have hT : ((2 ^ t : ℕ) : ℤ) ∣ (T_plus m - T_plus n) := by
      rcases h with ⟨q, hq⟩
      have hpow : ((2 ^ (t + 1) : ℕ) : ℤ) = 2 * ((2 ^ t : ℕ) : ℤ) := by
        push_cast; rw [pow_succ']
      rw [hpow] at hq
      have hmn : m = n + 2 * (((2 ^ t : ℕ) : ℤ) * q) := by linarith
      unfold T_plus T_qb
      by_cases hp : n % 2 = 0
      · have hp' : m % 2 = 0 := by omega
        simp only [hp, hp', ite_true]
        refine ⟨q, ?_⟩
        omega
      · have hp' : m % 2 ≠ 0 := by omega
        simp only [hp, hp', ite_false]
        refine ⟨3 * q, ?_⟩
        have hrew : (3 * m + 1) - (3 * n + 1) = 2 * (((2 ^ t : ℕ) : ℤ) * (3 * q)) := by
          rw [hmn]; ring
        omega
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [terrasVec, hm0]
    · intro j
      have hstep := congrFun (ih (T_plus m) (T_plus n) hT) j
      simpa [terrasVec, Function.iterate_succ_apply] using hstep

private lemma terrasVec_bijective_local (t : ℕ) :
    Function.Bijective (fun n : ZMod (2 ^ t) => terrasVec t (n.val : ℤ)) := by
  have hinj : Function.Injective (fun n : ZMod (2 ^ t) => terrasVec t (n.val : ℤ)) := by
    intro n₁ n₂ heq
    dsimp only at heq
    have h1 := affWordC_mod_2pow t (n₁.val : ℤ)
    have h2 := affWordC_mod_2pow t (n₂.val : ℤ)
    rw [heq] at h1
    have hsub : ((2 ^ t : ℕ) : ℤ) ∣
        (3 : ℤ) ^ (affWordK (terrasVec t (n₂.val : ℤ))) * ((n₁.val : ℤ) - (n₂.val : ℤ)) := by
      refine ⟨T_plus^[t] (n₁.val : ℤ) - T_plus^[t] (n₂.val : ℤ), ?_⟩
      push_cast
      linarith
    have hz : (((3 : ℤ) ^ (affWordK (terrasVec t (n₂.val : ℤ))) *
        ((n₁.val : ℤ) - (n₂.val : ℤ)) : ℤ) : ZMod (2 ^ t)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hsub
    have hmul0 : (3 : ZMod (2 ^ t)) ^ (affWordK (terrasVec t (n₂.val : ℤ))) * (n₁ - n₂) = 0 := by
      push_cast at hz
      rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hz
    have hcop : Nat.Coprime 3 (2 ^ t) := (by decide : Nat.Coprime 3 2).pow_right t
    have h3inv : (3 : ZMod (2 ^ t)) * (3 : ZMod (2 ^ t))⁻¹ = 1 := ZMod.coe_mul_inv_eq_one 3 hcop
    have hcancel := congrArg (fun z => ((3 : ZMod (2 ^ t))⁻¹) ^ (affWordK (terrasVec t (n₂.val : ℤ))) * z) hmul0
    rw [mul_zero, ← mul_assoc, ← mul_pow, mul_comm ((3 : ZMod (2 ^ t))⁻¹), h3inv, one_pow, one_mul] at hcancel
    exact sub_eq_zero.mp hcancel
  have hcard : Fintype.card (ZMod (2 ^ t)) = Fintype.card (Fin t → Bool) := by
    simp [ZMod.card]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

private lemma affTVMod_ge_sub_card {q t : ℕ} [NeZero q] (x₀ : ZMod q) (A : Finset (ZMod q)) :
    (∑ y ∈ A, affLawMod q x₀ t y) - (A.card : ℝ) / (q : ℝ) ≤ affTVMod q x₀ t := by
  have hsum_one : ∑ y : ZMod q, affLawMod q x₀ t y = 1 := by
    unfold affLawMod wordProb
    rw [← Finset.sum_div]
    have hpart : ∑ y : ZMod q, ((Finset.univ : Finset (Fin t → Bool)).filter
        (fun w => affWordValMod q w x₀ = y)).card = 2 ^ t := by
      rw [← Finset.card_biUnion]
      · have huniv : (Finset.univ : Finset (ZMod q)).biUnion
            (fun y => (Finset.univ : Finset (Fin t → Bool)).filter (fun w => affWordValMod q w x₀ = y)) =
            Finset.univ := by
          ext w; simp
        rw [huniv]; simp
      · intro y₁ _ y₂ _ hne
        exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
    have hnum : (∑ y : ZMod q, (((Finset.univ : Finset (Fin t → Bool)).filter
        (fun w => affWordValMod q w x₀ = y)).card : ℝ)) = (2 : ℝ) ^ t := by
      simpa [Nat.cast_sum] using congrArg (Nat.cast (R := ℝ)) hpart
    exact (div_eq_one_iff_eq (by positivity)).mpr (by convert hnum)
  have hcomp_sum : ∑ y ∈ Finset.univ \ A, affLawMod q x₀ t y = 1 - ∑ y ∈ A, affLawMod q x₀ t y := by
    have hadd := Finset.sum_sdiff (Finset.subset_univ A) (f := affLawMod q x₀ t)
    linarith
  have h1 : (∑ y ∈ A, affLawMod q x₀ t y) - (A.card : ℝ) / (q : ℝ) ≤
      ∑ y ∈ A, |affLawMod q x₀ t y - 1 / (q : ℝ)| := by
    calc
      (∑ y ∈ A, affLawMod q x₀ t y) - (A.card : ℝ) / (q : ℝ)
          = ∑ y ∈ A, (affLawMod q x₀ t y - 1 / (q : ℝ)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ y ∈ A, |affLawMod q x₀ t y - 1 / (q : ℝ)| :=
            Finset.sum_le_sum fun _ _ => le_abs_self _
  have h2 : (∑ y ∈ A, affLawMod q x₀ t y) - (A.card : ℝ) / (q : ℝ) ≤
      ∑ y ∈ Finset.univ \ A, |affLawMod q x₀ t y - 1 / (q : ℝ)| := by
    have hcard_sdiff : ((Finset.univ \ A).card : ℝ) = (q : ℝ) - (A.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, ZMod.card,
          Nat.cast_sub (Finset.card_le_univ A |>.trans (by simp))]
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
    calc
      (∑ y ∈ A, affLawMod q x₀ t y) - (A.card : ℝ) / (q : ℝ)
          = ((q : ℝ) - (A.card : ℝ)) / (q : ℝ) - (1 - ∑ y ∈ A, affLawMod q x₀ t y) := by
            field_simp [hq_pos.ne']; ring
      _ = ∑ y ∈ Finset.univ \ A, (1 / (q : ℝ) - affLawMod q x₀ t y) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div,
                hcard_sdiff, hcomp_sum]
      _ ≤ ∑ y ∈ Finset.univ \ A, |affLawMod q x₀ t y - 1 / (q : ℝ)| :=
            Finset.sum_le_sum fun y _ => by
              rw [abs_sub_comm]
              exact le_abs_self _
  unfold affTVMod
  have hsplit : ∑ y : ZMod q, |affLawMod q x₀ t y - 1 / (q : ℝ)| =
      ∑ y ∈ A, |affLawMod q x₀ t y - 1 / (q : ℝ)| +
      ∑ y ∈ Finset.univ \ A, |affLawMod q x₀ t y - 1 / (q : ℝ)| :=
    (Finset.sum_sdiff (Finset.subset_univ A)).symm.trans (add_comm _ _)
  linarith

private lemma nat_two_mul_sum_Icc (k : ℕ) :
    2 * ∑ d ∈ Finset.Icc 1 k, d = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmem : k + 1 ∉ Finset.Icc 1 k := by simp
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert hmem, mul_add, ih]
    ring

/-- **Headline Theorem 1 (`Wave 292-Neon-D` Theorem 1A — 4-Line Heavy-Atom Elimination of `log₂ log₂ log₂ q`):**
There exist absolute constants `C₃ > 0` and `t₀ ≥ 400` such that:
1. For every `t ≥ 1` and `α > 0`, `|(heavyAtoms t α)| ≤ 2^t / (α √t)` (zero `ln t` factor!).
2. For every `t ≥ t₀` and `α > 0`, `P(N_t(w) < α √t) ≤ 5 α + 2 C₃ ln t / √t`.
3. For EVERY odd modulus `q ≥ 5` (`Nat.Coprime q 6`) and EVERY `t ≥ t₀`, optimizing `α = √(λ / 5)`
   (`λ = 2^t / (q √t)`) proves unconditionally:
   `1 - 2 √(5 · 2^t / (q √t)) - 2 C₃ ln t / √t ≤ affTVMod q 0 t`,
   completely eliminating the `log₂ log₂ log₂ q` gap of Wave 291D for EVERY odd `q`! -/
theorem theorem_heavy_atom_o1_window_tv_cutoff_lower_bound :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∃ t₀ : ℕ, 400 ≤ t₀ ∧
      (∀ t : ℕ, 1 ≤ t → ∀ α : ℝ, 0 < α →
        ((heavyAtoms t α).card : ℝ) ≤ (2 : ℝ) ^ t / (α * Real.sqrt (t : ℝ))) ∧
      (∀ t : ℕ, t₀ ≤ t → ∀ α : ℝ, 0 < α →
        wordProb (t := t) (fun w => (Nt t w : ℝ) < α * Real.sqrt (t : ℝ)) ≤
          5 * α + 2 * C₃ * Real.log (t : ℝ) / Real.sqrt (t : ℝ)) ∧
      (∀ (q : ℕ) [NeZero q], 5 ≤ q → Nat.Coprime q 6 → ∀ t : ℕ, t₀ ≤ t →
        1 - 2 * Real.sqrt (5 * ((2 : ℝ) ^ t / ((q : ℝ) * Real.sqrt (t : ℝ)))) -
          2 * C₃ * Real.log (t : ℝ) / Real.sqrt (t : ℝ) ≤ affTVMod q 0 t) := by
  have h292 := Collatz.Wave292.theorem_terras_coalescence_bijection_sqrt_dt_support_shrinkage_and_cutoff_shift
  obtain ⟨_, hbij_all, ⟨C₃, hC3_pos, t₀, ht₀, hcoal_lb⟩, _, _, _⟩ := h292
  have htail : ∀ t : ℕ, t₀ ≤ t → ∀ α : ℝ, 0 < α →
      wordProb (t := t) (fun w => (Nt t w : ℝ) < α * Real.sqrt (t : ℝ)) ≤
        5 * α + 2 * C₃ * Real.log (t : ℝ) / Real.sqrt (t : ℝ) := by
    intro t ht α hα
    have ht_pos : 0 < t := by omega
    have hsqrt_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hlog_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t))
    set kstar : ℕ := Nat.ceil (α * Real.sqrt (t : ℝ)) - 1
    -- Case kstar = 0: every word has Nt t w ≥ 1 ≥ α * √t, so LHS = 0
    by_cases hk0 : kstar = 0
    · have hα_le : α * Real.sqrt (t : ℝ) ≤ 1 := by
        have hceil : Nat.ceil (α * Real.sqrt (t : ℝ)) ≤ 1 := by omega
        exact (Nat.ceil_le.mp hceil).trans (by norm_num)
      have hzero : wordProb (t := t) (fun w => (Nt t w : ℝ) < α * Real.sqrt (t : ℝ)) = 0 := by
        unfold wordProb
        have hemp : (Finset.univ : Finset (Fin t → Bool)).filter
            (fun w => (Nt t w : ℝ) < α * Real.sqrt (t : ℝ)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro w _
          have hge1 : 1 ≤ Nt t w := Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          have hge1r : (1 : ℝ) ≤ (Nt t w : ℝ) := by exact_mod_cast hge1
          linarith
        simp [hemp]
      rw [hzero]
      positivity
    · -- Case kstar ≥ t: 5 * α ≥ 5 * √t ≥ 100 > 1 ≥ wordProb
      by_cases hkt : t < kstar
      · have hprob_le1 : wordProb (t := t) (fun w => (Nt t w : ℝ) < α * Real.sqrt (t : ℝ)) ≤ 1 := by
          unfold wordProb
          rw [div_le_one (by positivity)]
          have : ((Finset.univ : Finset (Fin t → Bool)).filter
              (fun w => (Nt t w : ℝ) < α * Real.sqrt (t : ℝ))).card ≤ 2 ^ t := by
            calc _ ≤ (Finset.univ : Finset (Fin t → Bool)).card := Finset.card_le_univ _
              _ = 2 ^ t := by simp
          exact_mod_cast this
        have hlt_k : (kstar : ℝ) < α * Real.sqrt (t : ℝ) := by
          have hkpos : 1 ≤ kstar := Nat.pos_of_ne_zero hk0
          have hceil_eq : kstar + 1 = Nat.ceil (α * Real.sqrt (t : ℝ)) := by omega
          have hlt := Nat.lt_ceil.mp (show kstar < Nat.ceil (α * Real.sqrt (t : ℝ)) by omega)
          exact hlt
        have ht_le_k : (t : ℝ) ≤ (kstar : ℝ) := by exact_mod_cast (Nat.le_of_lt hkt)
        have hsqrt_le_t : Real.sqrt (t : ℝ) ≤ (t : ℝ) := by
          have h1 : (1 : ℝ) ≤ Real.sqrt (t : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ t))
          nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ (t : ℝ) by positivity)]
        have h1_le_α : 1 ≤ α := by nlinarith
        have hterm2 : 0 ≤ 2 * C₃ * Real.log (t : ℝ) / Real.sqrt (t : ℝ) := by positivity
        linarith
      · -- Main regime: 1 ≤ kstar ≤ t
        have hk_pos : 1 ≤ kstar := Nat.pos_of_ne_zero hk0
        have hk_le_t : kstar ≤ t := Nat.le_of_not_lt hkt
        have hceil_pos : 1 ≤ Nat.ceil (α * Real.sqrt (t : ℝ)) := by omega
        have hk_lt_α : (kstar : ℝ) < α * Real.sqrt (t : ℝ) := by
          have : kstar < Nat.ceil (α * Real.sqrt (t : ℝ)) := by omega
          exact Nat.lt_ceil.mp this
        have hiff_le : ∀ w : Fin t → Bool,
            ((Nt t w : ℝ) < α * Real.sqrt (t : ℝ)) ↔ Nt t w ≤ kstar := by
          intro w
          have : (Nt t w : ℝ) < α * Real.sqrt (t : ℝ) ↔ Nt t w < Nat.ceil (α * Real.sqrt (t : ℝ)) :=
            Nat.lt_ceil.symm
          rw [this]
          omega
        -- Rewrite wordProb via terrasVec bijection on ZMod (2^t)
        have hcard_bij : ((Finset.univ : Finset (Fin t → Bool)).filter
            (fun w => (Nt t w : ℝ) < α * Real.sqrt (t : ℝ))).card =
            ((Finset.univ : Finset (ZMod (2 ^ t))).filter
              (fun n => Nt t (terrasVec t (n.val : ℤ)) ≤ kstar)).card := by
          symm
          refine Finset.card_bij (fun n _ => terrasVec t (n.val : ℤ)) ?_ ?_ ?_
          · intro n hn
            rw [Finset.mem_filter] at hn ⊢
            exact ⟨Finset.mem_univ _, (hiff_le _).mpr hn.2⟩
          · intro n₁ _ n₂ _ h12
            exact (terrasVec_bijective_local t).1 h12
          · intro w hw
            rw [Finset.mem_filter] at hw
            rcases (terrasVec_bijective_local t).2 w with ⟨n, rfl⟩
            exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff_le _).mp hw.2⟩, rfl⟩
        -- Pointwise Markov inequality on ZMod (2^t)
        have hpt_markov : ∀ n : ZMod (2 ^ t),
            Nt t (terrasVec t (n.val : ℤ)) ≤ kstar →
            kstar + 1 ≤ ∑ d ∈ Finset.Icc 1 kstar,
              ((if coalEvent t (d : ℤ) n then 0 else 1) +
               (if coalEvent t (-(d : ℤ)) n then 0 else 1)) := by
          intro n hle
          have hNt := (hbij_all t).1 n
          -- Subset of Icc (-t) t: {0} ∪ {d : 1 ≤ d ≤ kstar} ∪ {-d : 1 ≤ d ≤ kstar}
          have hsub_sum : 1 + ∑ d ∈ Finset.Icc 1 kstar,
              ((if coalEvent t (d : ℤ) n then 1 else 0) +
               (if coalEvent t (-(d : ℤ)) n then 1 else 0)) ≤
              ∑ d ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), if coalEvent t d n then 1 else 0 := by
            let S0 : Finset ℤ := {0}
            let Sp : Finset ℤ := (Finset.Icc 1 kstar).image (fun d : ℕ => (d : ℤ))
            let Sm : Finset ℤ := (Finset.Icc 1 kstar).image (fun d : ℕ => -(d : ℤ))
            have hdisj_pm : Disjoint Sp Sm := by
              rw [Finset.disjoint_left]
              intro z hz1 hz2
              rcases Finset.mem_image.mp hz1 with ⟨d1, hd1, rfl⟩
              rcases Finset.mem_image.mp hz2 with ⟨d2, hd2, heq⟩
              rw [Finset.mem_Icc] at hd1 hd2
              omega
            have hdisj_0 : Disjoint S0 (Sp ∪ Sm) := by
              rw [Finset.disjoint_left]
              intro z hz1 hz2
              simp only [S0, Finset.mem_singleton] at hz1
              subst hz1
              rcases Finset.mem_union.mp hz2 with hp | hm
              · rcases Finset.mem_image.mp hp with ⟨d, hd, heq⟩
                rw [Finset.mem_Icc] at hd; omega
              · rcases Finset.mem_image.mp hm with ⟨d, hd, heq⟩
                rw [Finset.mem_Icc] at hd; omega
            have hsub : S0 ∪ (Sp ∪ Sm) ⊆ Finset.Icc (-(t : ℤ)) (t : ℤ) := by
              intro z hz
              rw [Finset.mem_Icc]
              rcases Finset.mem_union.mp hz with h0 | hpm
              · simp only [S0, Finset.mem_singleton] at h0; subst h0; omega
              · rcases Finset.mem_union.mp hpm with hp | hm
                · rcases Finset.mem_image.mp hp with ⟨d, hd, rfl⟩
                  rw [Finset.mem_Icc] at hd; omega
                · rcases Finset.mem_image.mp hm with ⟨d, hd, rfl⟩
                  rw [Finset.mem_Icc] at hd; omega
            have hSp : ∑ z ∈ Sp, (if coalEvent t z n then 1 else 0) =
                ∑ d ∈ Finset.Icc 1 kstar, if coalEvent t (d : ℤ) n then 1 else 0 := by
              dsimp only [Sp]
              exact Finset.sum_image (fun a _ b _ h => Int.ofNat.inj h)
            have hSm : ∑ z ∈ Sm, (if coalEvent t z n then 1 else 0) =
                ∑ d ∈ Finset.Icc 1 kstar, if coalEvent t (-(d : ℤ)) n then 1 else 0 := by
              dsimp only [Sm]
              exact Finset.sum_image (fun a _ b _ h => Int.ofNat.inj (neg_inj.mp h))
            have hS0 : ∑ z ∈ S0, (if coalEvent t z n then 1 else 0) = 1 := by
              dsimp only [S0]
              simp only [Finset.sum_singleton, coalEvent_zero, ite_true]
            have htot := Finset.sum_le_sum_of_subset (f := fun z => if coalEvent t z n then 1 else 0) hsub
            rw [Finset.sum_union hdisj_0, Finset.sum_union hdisj_pm, hS0, hSp, hSm,
                ← Finset.sum_add_distrib] at htot
            exact htot
          have hcomp : ∑ d ∈ Finset.Icc 1 kstar,
              ((if coalEvent t (d : ℤ) n then 1 else 0) +
               (if coalEvent t (-(d : ℤ)) n then 1 else 0)) +
              ∑ d ∈ Finset.Icc 1 kstar,
              ((if coalEvent t (d : ℤ) n then 0 else 1) +
               (if coalEvent t (-(d : ℤ)) n then 0 else 1)) = 2 * kstar := by
            rw [← Finset.sum_add_distrib]
            have h2 : ∀ d ∈ Finset.Icc 1 kstar,
                ((if coalEvent t (d : ℤ) n then 1 else 0) +
                 (if coalEvent t (-(d : ℤ)) n then 1 else 0)) +
                ((if coalEvent t (d : ℤ) n then 0 else 1) +
                 (if coalEvent t (-(d : ℤ)) n then 0 else 1)) = 2 := by
              intro d _; split_ifs <;> omega
            rw [Finset.sum_congr rfl h2, Finset.sum_const, Nat.card_Icc]
            have : kstar + 1 - 1 = kstar := by omega
            rw [this, smul_eq_mul, mul_comm]
          omega
        -- Sum over ZMod (2^t)
        have hsum_nat : (kstar + 1) *
            ((Finset.univ : Finset (ZMod (2 ^ t))).filter
              (fun n => Nt t (terrasVec t (n.val : ℤ)) ≤ kstar)).card ≤
            ∑ d ∈ Finset.Icc 1 kstar,
              (((Finset.univ : Finset (ZMod (2 ^ t))).filter (fun n => ¬ coalEvent t (d : ℤ) n)).card +
               ((Finset.univ : Finset (ZMod (2 ^ t))).filter (fun n => ¬ coalEvent t (-(d : ℤ)) n)).card) := by
          calc
            (kstar + 1) * ((Finset.univ : Finset (ZMod (2 ^ t))).filter
                (fun n => Nt t (terrasVec t (n.val : ℤ)) ≤ kstar)).card
                = ∑ _n ∈ (Finset.univ : Finset (ZMod (2 ^ t))).filter
                    (fun n => Nt t (terrasVec t (n.val : ℤ)) ≤ kstar), (kstar + 1) := by
                  rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ n ∈ (Finset.univ : Finset (ZMod (2 ^ t))).filter
                  (fun n => Nt t (terrasVec t (n.val : ℤ)) ≤ kstar),
                  ∑ d ∈ Finset.Icc 1 kstar,
                    ((if coalEvent t (d : ℤ) n then 0 else 1) +
                     (if coalEvent t (-(d : ℤ)) n then 0 else 1)) :=
                  Finset.sum_le_sum fun n hn => hpt_markov n (Finset.mem_filter.mp hn).2
            _ ≤ ∑ n : ZMod (2 ^ t),
                  ∑ d ∈ Finset.Icc 1 kstar,
                    ((if coalEvent t (d : ℤ) n then 0 else 1) +
                     (if coalEvent t (-(d : ℤ)) n then 0 else 1)) :=
                  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            _ = ∑ d ∈ Finset.Icc 1 kstar,
                  ∑ n : ZMod (2 ^ t),
                    ((if coalEvent t (d : ℤ) n then 0 else 1) +
                     (if coalEvent t (-(d : ℤ)) n then 0 else 1)) := Finset.sum_comm
            _ = ∑ d ∈ Finset.Icc 1 kstar,
                  (((Finset.univ : Finset (ZMod (2 ^ t))).filter (fun n => ¬ coalEvent t (d : ℤ) n)).card +
                   ((Finset.univ : Finset (ZMod (2 ^ t))).filter (fun n => ¬ coalEvent t (-(d : ℤ)) n)).card) := by
                  refine Finset.sum_congr rfl fun d _ => ?_
                  rw [Finset.sum_add_distrib, Finset.card_filter, Finset.card_filter]
                  congr 1
                  · refine Finset.sum_congr rfl fun n _ => by
                      by_cases h : coalEvent t (d : ℤ) n <;> simp [h]
                  · refine Finset.sum_congr rfl fun n _ => by
                      by_cases h : coalEvent t (-(d : ℤ)) n <;> simp [h]
        have hsum_real : ((kstar : ℝ) + 1) *
            wordProb (t := t) (fun w => (Nt t w : ℝ) < α * Real.sqrt (t : ℝ)) ≤
            2 * ∑ d ∈ Finset.Icc 1 kstar, (1 - coalProbMod t (d : ℤ)) := by
          unfold wordProb
          rw [hcard_bij]
          have hdiv_le : (((kstar + 1) *
              ((Finset.univ : Finset (ZMod (2 ^ t))).filter
                (fun n => Nt t (terrasVec t (n.val : ℤ)) ≤ kstar)).card : ℕ) : ℝ) / (2 : ℝ) ^ t ≤
              ((∑ d ∈ Finset.Icc 1 kstar,
                (((Finset.univ : Finset (ZMod (2 ^ t))).filter (fun n => ¬ coalEvent t (d : ℤ) n)).card +
                 ((Finset.univ : Finset (ZMod (2 ^ t))).filter (fun n => ¬ coalEvent t (-(d : ℤ)) n)).card) : ℕ) : ℝ) /
              (2 : ℝ) ^ t :=
            div_le_div_of_nonneg_right (by exact_mod_cast hsum_nat) (by positivity)
          have hlhs : (((kstar + 1) *
              ((Finset.univ : Finset (ZMod (2 ^ t))).filter
                (fun n => Nt t (terrasVec t (n.val : ℤ)) ≤ kstar)).card : ℕ) : ℝ) / (2 : ℝ) ^ t =
              ((kstar : ℝ) + 1) *
                ((((Finset.univ : Finset (ZMod (2 ^ t))).filter
                  (fun n => Nt t (terrasVec t (n.val : ℤ)) ≤ kstar)).card : ℝ) / (2 : ℝ) ^ t) := by
            push_cast; ring
          have hrhs : ((∑ d ∈ Finset.Icc 1 kstar,
              (((Finset.univ : Finset (ZMod (2 ^ t))).filter (fun n => ¬ coalEvent t (d : ℤ) n)).card +
               ((Finset.univ : Finset (ZMod (2 ^ t))).filter (fun n => ¬ coalEvent t (-(d : ℤ)) n)).card) : ℕ) : ℝ) /
              (2 : ℝ) ^ t =
              2 * ∑ d ∈ Finset.Icc 1 kstar, (1 - coalProbMod t (d : ℤ)) := by
            rw [Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            have hcomp_prob : ∀ z : ℤ,
                (((Finset.univ : Finset (ZMod (2 ^ t))).filter (fun n => ¬ coalEvent t z n)).card : ℝ) /
                  (2 : ℝ) ^ t = 1 - coalProbMod t z := by
              intro z
              have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod (2 ^ t))))
                (coalEvent t z)
              have hcard_u : (Finset.univ : Finset (ZMod (2 ^ t))).card = 2 ^ t := by simp [ZMod.card]
              rw [hcard_u] at hpart
              have hpart_r : (((Finset.univ : Finset (ZMod (2 ^ t))).filter (coalEvent t z)).card : ℝ) +
                  (((Finset.univ : Finset (ZMod (2 ^ t))).filter (fun n => ¬ coalEvent t z n)).card : ℝ) =
                  (2 : ℝ) ^ t := by exact_mod_cast hpart
              unfold coalProbMod
              have h2t : (2 : ℝ) ^ t ≠ 0 := by positivity
              field_simp [h2t]
              linarith
            push_cast
            rw [add_div, hcomp_prob (d : ℤ), hcomp_prob (-(d : ℤ)), coalProbMod_neg]
            ring
          linarith
        have hbound_sum : 2 * ∑ d ∈ Finset.Icc 1 kstar, (1 - coalProbMod t (d : ℤ)) ≤
            2 * ∑ d ∈ Finset.Icc 1 kstar, (5 * (d : ℝ) + C₃ * Real.log (t : ℝ)) / Real.sqrt (t : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d hd => ?_) (by norm_num)
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          linarith [hcoal_lb t ht d hd1]
        have heval_sum : 2 * ∑ d ∈ Finset.Icc 1 kstar,
            (5 * (d : ℝ) + C₃ * Real.log (t : ℝ)) / Real.sqrt (t : ℝ) =
            (5 * (kstar : ℝ) * ((kstar : ℝ) + 1) +
              2 * (kstar : ℝ) * (C₃ * Real.log (t : ℝ))) / Real.sqrt (t : ℝ) := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Nat.card_Icc, show kstar + 1 - 1 = kstar by omega, nsmul_eq_mul]
          have hsum_d : (2 : ℝ) * ∑ d ∈ Finset.Icc 1 kstar, (d : ℝ) = (kstar : ℝ) * ((kstar : ℝ) + 1) := by
            have h := congrArg (Nat.cast (R := ℝ)) (nat_two_mul_sum_Icc kstar)
            simpa [Nat.cast_sum] using h
          have hsqrt_ne : Real.sqrt (t : ℝ) ≠ 0 := hsqrt_pos.ne'
          field_simp [hsqrt_ne]
          linarith
        have hk1_pos : (0 : ℝ) < (kstar : ℝ) + 1 := by positivity
        have hstep1 : wordProb (t := t) (fun w => (Nt t w : ℝ) < α * Real.sqrt (t : ℝ)) ≤
            ((5 * (kstar : ℝ) * ((kstar : ℝ) + 1) +
              2 * (kstar : ℝ) * (C₃ * Real.log (t : ℝ))) / Real.sqrt (t : ℝ)) / ((kstar : ℝ) + 1) := by
          rw [le_div_iff₀ hk1_pos]
          linarith
        have hstep2 : ((5 * (kstar : ℝ) * ((kstar : ℝ) + 1) +
              2 * (kstar : ℝ) * (C₃ * Real.log (t : ℝ))) / Real.sqrt (t : ℝ)) / ((kstar : ℝ) + 1) =
            5 * ((kstar : ℝ) / Real.sqrt (t : ℝ)) +
              ((kstar : ℝ) / ((kstar : ℝ) + 1)) * (2 * C₃ * Real.log (t : ℝ) / Real.sqrt (t : ℝ)) := by
          field_simp [hk1_pos.ne', hsqrt_pos.ne']
        have hfrac1 : (kstar : ℝ) / Real.sqrt (t : ℝ) ≤ α := (div_le_iff₀ hsqrt_pos).mpr hk_lt_α.le
        have hfrac2 : (kstar : ℝ) / ((kstar : ℝ) + 1) ≤ 1 := by
          rw [div_le_one hk1_pos]; linarith
        have hlog_term_nn : 0 ≤ 2 * C₃ * Real.log (t : ℝ) / Real.sqrt (t : ℝ) := by positivity
        calc
          wordProb (t := t) (fun w => (Nt t w : ℝ) < α * Real.sqrt (t : ℝ))
              ≤ 5 * ((kstar : ℝ) / Real.sqrt (t : ℝ)) +
                  ((kstar : ℝ) / ((kstar : ℝ) + 1)) * (2 * C₃ * Real.log (t : ℝ) / Real.sqrt (t : ℝ)) :=
                hstep2 ▸ hstep1
          _ ≤ 5 * α + 1 * (2 * C₃ * Real.log (t : ℝ) / Real.sqrt (t : ℝ)) :=
                add_le_add (mul_le_mul_of_nonneg_left hfrac1 (by norm_num))
                  (mul_le_mul_of_nonneg_right hfrac2 hlog_term_nn)
          _ = 5 * α + 2 * C₃ * Real.log (t : ℝ) / Real.sqrt (t : ℝ) := by ring
  refine ⟨C₃, hC3_pos, t₀, ht₀, fun t ht α hα => heavyAtoms_card_le ht hα, htail, ?_⟩
  intro q _ hq _ t ht
  have ht1 : 1 ≤ t := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (by positivity)
  set lam : ℝ := (2 : ℝ) ^ t / ((q : ℝ) * Real.sqrt (t : ℝ))
  have hlam_pos : 0 < lam := by positivity
  set α : ℝ := Real.sqrt (lam / 5)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  let A : Finset (ZMod q) :=
    Finset.image (fun c : ℕ => ((2 : ZMod q)⁻¹) ^ t * (c : ZMod q)) (heavyAtoms t α)
  have hA_card : (A.card : ℝ) ≤ (2 : ℝ) ^ t / (α * Real.sqrt (t : ℝ)) := by
    have hle_nat : A.card ≤ (heavyAtoms t α).card := Finset.card_image_le
    exact le_trans (by exact_mod_cast hle_nat) (heavyAtoms_card_le ht1 hα_pos)
  have hA_div : (A.card : ℝ) / (q : ℝ) ≤ lam / α := by
    have h1 := div_le_div_of_nonneg_right hA_card hq_pos.le
    have heq : (2 : ℝ) ^ t / (α * Real.sqrt (t : ℝ)) / (q : ℝ) = lam / α := by
      simp only [lam]
      field_simp [hq_pos.ne', hsqrt_pos.ne', hα_pos.ne']
    exact heq ▸ h1
  -- Mass of affLawMod q 0 t on A is at least wordProb (α √t ≤ Nt t w)
  have hmass : 1 - wordProb (t := t) (fun w => (Nt t w : ℝ) < α * Real.sqrt (t : ℝ)) ≤
      ∑ y ∈ A, affLawMod q 0 t y := by
    have hcomp : wordProb (t := t) (fun w => α * Real.sqrt (t : ℝ) ≤ (Nt t w : ℝ)) =
        1 - wordProb (t := t) (fun w => (Nt t w : ℝ) < α * Real.sqrt (t : ℝ)) := by
      unfold wordProb
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin t → Bool)))
        (fun w => α * Real.sqrt (t : ℝ) ≤ (Nt t w : ℝ))
      have hnot_eq : (Finset.univ : Finset (Fin t → Bool)).filter
          (fun w => ¬ α * Real.sqrt (t : ℝ) ≤ (Nt t w : ℝ)) =
          (Finset.univ : Finset (Fin t → Bool)).filter
          (fun w => (Nt t w : ℝ) < α * Real.sqrt (t : ℝ)) := by
        ext w; simp [not_le]
      rw [hnot_eq] at hpart
      have hu : (Finset.univ : Finset (Fin t → Bool)).card = 2 ^ t := by simp
      rw [hu] at hpart
      have hpart_r : (((Finset.univ : Finset (Fin t → Bool)).filter
          (fun w => α * Real.sqrt (t : ℝ) ≤ (Nt t w : ℝ))).card : ℝ) +
          (((Finset.univ : Finset (Fin t → Bool)).filter
          (fun w => (Nt t w : ℝ) < α * Real.sqrt (t : ℝ))).card : ℝ) = (2 : ℝ) ^ t := by
        exact_mod_cast hpart
      have h2t : (2 : ℝ) ^ t ≠ 0 := by positivity
      field_simp [h2t]
      linarith
    rw [← hcomp]
    unfold affLawMod wordProb
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hdisj : (A : Set (ZMod q)).PairwiseDisjoint
        (fun y => (Finset.univ : Finset (Fin t → Bool)).filter (fun w => affWordValMod q w 0 = y)) := by
      intro y₁ _ y₂ _ hne
      exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
    have hsub : (Finset.univ : Finset (Fin t → Bool)).filter
        (fun w => α * Real.sqrt (t : ℝ) ≤ (Nt t w : ℝ)) ⊆
        A.biUnion (fun y => (Finset.univ : Finset (Fin t → Bool)).filter (fun w => affWordValMod q w 0 = y)) := by
      intro w hw
      rw [Finset.mem_biUnion]
      refine ⟨affWordValMod q w 0, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      dsimp only [A]
      rw [Finset.mem_image]
      refine ⟨affWordC w, ?_, by simp [affWordValMod]⟩
      exact Finset.mem_image.mpr ⟨w, hw, rfl⟩
    have hcard_le : ((Finset.univ : Finset (Fin t → Bool)).filter
        (fun w => α * Real.sqrt (t : ℝ) ≤ (Nt t w : ℝ))).card ≤
        ∑ y ∈ A, ((Finset.univ : Finset (Fin t → Bool)).filter (fun w => affWordValMod q w 0 = y)).card := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hsub
    exact_mod_cast hcard_le
  have hopt : 5 * α + lam / α = 2 * Real.sqrt (5 * lam) := by
    have hsq : α * α = lam / 5 := Real.mul_self_sqrt (by positivity)
    have h5sq : 5 * α = Real.sqrt (5 * lam) := by
      rw [show (5 : ℝ) * α = Real.sqrt 25 * Real.sqrt (lam / 5) by norm_num [α],
          ← Real.sqrt_mul (by norm_num)]
      congr 1; ring
    have hlam_div : lam / α = Real.sqrt (5 * lam) := by
      rw [div_eq_iff hα_pos.ne', ← h5sq]
      linarith
    linarith
  have htv := affTVMod_ge_sub_card (q := q) (t := t) 0 A
  have htail_t := htail t ht α hα_pos
  linarith

/-! ============================================================================================
## SECTION 2 — EXACT SHIFTED TERRAS–COALESCENCE BIJECTION (`Wave 292-Neon-D` Lemma 1.1(1))
============================================================================================ -/

/-- Exact integer numerator `3^{|w|} x₀ + c(w)` of `g_w(x₀)` for `x₀ : ℤ`. -/
def affWordValInt (x₀ : ℤ) {t : ℕ} (w : Fin t → Bool) : ℤ :=
  (3 : ℤ) ^ affWordK w * x₀ + (affWordC w : ℤ)

/-- Shifted fiber multiplicity `N_t^{(x₀)}(w) = #{w' ∈ {0, 1}^t : g_{w'}(x₀) = g_w(x₀)}`. -/
def NtShift (t : ℕ) (x₀ : ℤ) (w : Fin t → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin t → Bool)).filter (fun w' => affWordValInt x₀ w' = affWordValInt x₀ w)).card

/-- Shifted collision count `D_t(x₀) = 2^t ‖δ_{x₀} 𝒫_∞^t‖₂²`. -/
noncomputable def DtShift (t : ℕ) (x₀ : ℤ) : ℝ :=
  (((Finset.univ : Finset ((Fin t → Bool) × (Fin t → Bool))).filter
    (fun p => affWordValInt x₀ p.1 = affWordValInt x₀ p.2)).card : ℝ) / (2 : ℝ) ^ t

/-- Shifted coalescence event `𝒞_t^{(x₀)}(d)` on `ZMod (2^t)`. -/
def coalEventShift (t : ℕ) (x₀ : ℤ) (d : ℤ) (n : ZMod (2 ^ t)) : Prop :=
  (affWordK (terrasVec t (x₀ + (n.val : ℤ))) : ℤ) -
      (affWordK (terrasVec t (x₀ + ((shiftThreeMod t d n).val : ℤ))) : ℤ) = d ∧
    affWordValInt x₀ (terrasVec t (x₀ + (n.val : ℤ))) =
      affWordValInt x₀ (terrasVec t (x₀ + ((shiftThreeMod t d n).val : ℤ)))

/-- Shifted coalescence probability `P_{n ∈ ℤ/2^tℤ}(𝒞_t^{(x₀)}(d))`. -/
noncomputable def coalProbShift (t : ℕ) (x₀ : ℤ) (d : ℤ) : ℝ :=
  (((Finset.univ : Finset (ZMod (2 ^ t))).filter (coalEventShift t x₀ d)).card : ℝ) / (2 : ℝ) ^ t

private lemma affWordC_inj_same_K {t : ℕ} {w₁ w₂ : Fin t → Bool}
    (hK : affWordK w₁ = affWordK w₂) (hC : affWordC w₁ = affWordC w₂) : w₁ = w₂ := by
  induction t with
  | zero => ext i; exact Fin.elim0 i
  | succ t ih =>
    have h3odd : ∀ m : ℕ, (3 ^ m) % 2 = 1 := fun m => by
      induction m with
      | zero => rfl
      | succ m ihm => rw [pow_succ, Nat.mul_mod, ihm]
    have h0eq : w₁ 0 = w₂ 0 := by
      simp only [affWordC] at hC
      cases hw1 : w₁ 0 <;> cases hw2 : w₂ 0
      · rfl
      · simp [hw1, hw2] at hC; have := h3odd (affWordK (fun i => w₂ i.succ)); omega
      · simp [hw1, hw2] at hC; have := h3odd (affWordK (fun i => w₁ i.succ)); omega
      · rfl
    have hK' : affWordK (fun i => w₁ i.succ) = affWordK (fun i => w₂ i.succ) := by
      simp only [affWordK] at hK; rw [h0eq] at hK; omega
    have hC' : affWordC (fun i => w₁ i.succ) = affWordC (fun i => w₂ i.succ) := by
      simp only [affWordC] at hC; rw [h0eq, hK'] at hC; omega
    have htail := ih hK' hC'
    ext i; refine Fin.cases h0eq (fun j => congrFun htail j) i

private lemma terrasVecShift_bijective (t : ℕ) (x₀ : ℤ) :
    Function.Bijective (fun n : ZMod (2 ^ t) => terrasVec t (x₀ + (n.val : ℤ))) := by
  have heq : (fun n : ZMod (2 ^ t) => terrasVec t (x₀ + (n.val : ℤ))) =
      (fun m : ZMod (2 ^ t) => terrasVec t (m.val : ℤ)) ∘ (fun n : ZMod (2 ^ t) => (x₀ : ZMod (2 ^ t)) + n) := by
    ext n
    dsimp only [Function.comp_apply]
    apply congrFun
    apply terrasVec_mod_eq_local t
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]
  rw [heq]
  exact (terrasVec_bijective_local t).comp (Equiv.addLeft (x₀ : ZMod (2 ^ t))).bijective

private lemma coalEventShift_neg_iff (t : ℕ) (x₀ : ℤ) (d : ℤ) (n : ZMod (2 ^ t)) :
    coalEventShift t x₀ (-d) n ↔ coalEventShift t x₀ d (shiftThreeMod t (-d) n) := by
  unfold coalEventShift
  have hback : shiftThreeMod t d (shiftThreeMod t (-d) n) = n := by
    simpa using shiftThreeMod_inv_cancel t (-d) n
  rw [hback]
  constructor
  · rintro ⟨hK, hV⟩; exact ⟨by omega, hV.symm⟩
  · rintro ⟨hK, hV⟩; exact ⟨by omega, hV.symm⟩

private lemma coalProbShift_neg (t : ℕ) (x₀ : ℤ) (d : ℤ) :
    coalProbShift t x₀ (-d) = coalProbShift t x₀ d := by
  unfold coalProbShift
  congr 1
  norm_cast
  refine Finset.card_bij (fun n _ => shiftThreeMod t (-d) n) ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨Finset.mem_univ _, (coalEventShift_neg_iff t x₀ d n).mp hn.2⟩
  · intro n₁ _ n₂ _ h12
    have h := congrArg (shiftThreeMod t d) h12
    have hback : ∀ m : ZMod (2 ^ t), shiftThreeMod t d (shiftThreeMod t (-d) m) = m := fun m => by
      simpa using shiftThreeMod_inv_cancel t (-d) m
    rwa [hback n₁, hback n₂] at h
  · intro m hm
    rw [Finset.mem_filter] at hm
    refine ⟨shiftThreeMod t d m, ?_, shiftThreeMod_inv_cancel t d m⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (coalEventShift_neg_iff t x₀ d _).mpr ?_⟩
    rw [shiftThreeMod_inv_cancel t d m]
    exact hm.2

/-- **Headline Theorem 2 (`Wave 292-Neon-D` Lemma 1.1(1) — Exact Shifted Terras–Coalescence Bijection):**
For EVERY starting point `x₀ : ℤ` and EVERY `t : ℕ`:
1. Pointwise shifted bijection:
   `NtShift t x₀ (terrasVec t (x₀ + n.val)) = ∑ d ∈ Finset.Icc (-t) t, if coalEventShift t x₀ d n then 1 else 0`.
2. Exact reflection symmetry `coalProbShift t x₀ (-d) = coalProbShift t x₀ d`.
3. Exact shifted collision formula:
   `DtShift t x₀ = 1 + 2 * ∑ d ∈ Finset.Icc (1 : ℤ) (t : ℤ), coalProbShift t x₀ d`. -/
theorem theorem_shifted_terras_coalescence_bijection (t : ℕ) (x₀ : ℤ) :
    (∀ n : ZMod (2 ^ t),
      NtShift t x₀ (terrasVec t (x₀ + (n.val : ℤ))) =
        ∑ d ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), if coalEventShift t x₀ d n then 1 else 0) ∧
    (∀ d : ℤ, coalProbShift t x₀ (-d) = coalProbShift t x₀ d) ∧
    DtShift t x₀ = 1 + 2 * ∑ d ∈ Finset.Icc (1 : ℤ) (t : ℤ), coalProbShift t x₀ d := by
  have hK_le : ∀ (s : ℕ) (w : Fin s → Bool), affWordK w ≤ s := by
    intro s; induction s with
    | zero => intro w; simp [affWordK]
    | succ s ih =>
      intro w; simp only [affWordK]
      have := ih (fun i => w i.succ)
      cases w 0 <;> simp <;> omega
  have hbij := terrasVecShift_bijective t x₀
  have hpt : ∀ n : ZMod (2 ^ t),
      NtShift t x₀ (terrasVec t (x₀ + (n.val : ℤ))) =
        ∑ d ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), if coalEventShift t x₀ d n then 1 else 0 := by
    intro n
    set w₁ := terrasVec t (x₀ + (n.val : ℤ))
    rw [← Finset.card_filter]
    unfold NtShift
    refine Finset.card_bij (fun w₂ _ => (affWordK w₁ : ℤ) - (affWordK w₂ : ℤ)) ?_ ?_ ?_
    · intro w₂ hw₂
      rw [Finset.mem_filter] at hw₂ ⊢
      have hK1 := hK_le t w₁
      have hK2 := hK_le t w₂
      set d : ℤ := (affWordK w₁ : ℤ) - (affWordK w₂ : ℤ)
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      -- Show w₂ = terrasVec t (x₀ + (shiftThreeMod t d n).val)
      have hw₂_eq : w₂ = terrasVec t (x₀ + ((shiftThreeMod t d n).val : ℤ)) := by
        rcases hbij.2 w₂ with ⟨m, hm⟩
        dsimp only at hm
        have h1 := affWordC_mod_2pow t (x₀ + (n.val : ℤ))
        have h2 := affWordC_mod_2pow t (x₀ + (m.val : ℤ))
        have hm_zmod : (3 : ZMod (2 ^ t)) ^ affWordK w₂ * m = (3 : ZMod (2 ^ t)) ^ affWordK w₁ * n := by
          have hz1 : (((3 : ℤ) ^ affWordK w₁ * (x₀ + (n.val : ℤ)) + (affWordC w₁ : ℤ) : ℤ) : ZMod (2 ^ t)) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨T_plus^[t] (x₀ + (n.val : ℤ)), by push_cast; linarith⟩
          have hz2 : (((3 : ℤ) ^ affWordK w₂ * (x₀ + (m.val : ℤ)) + (affWordC w₂ : ℤ) : ℤ) : ZMod (2 ^ t)) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨T_plus^[t] (x₀ + (m.val : ℤ)), by
              rw [hm] at h2; push_cast; linarith⟩
          have hv_eq : ((affWordValInt x₀ w₂ : ℤ) : ZMod (2 ^ t)) = ((affWordValInt x₀ w₁ : ℤ) : ZMod (2 ^ t)) :=
            congrArg (fun z : ℤ => (z : ZMod (2 ^ t))) hw₂.2
          have h1' : ((affWordValInt x₀ w₁ : ℤ) : ZMod (2 ^ t)) +
              (3 : ZMod (2 ^ t)) ^ affWordK w₁ * n = 0 := by
            unfold affWordValInt
            push_cast at hz1 ⊢
            rw [ZMod.natCast_zmod_val] at hz1
            linear_combination hz1
          have h2' : ((affWordValInt x₀ w₂ : ℤ) : ZMod (2 ^ t)) +
              (3 : ZMod (2 ^ t)) ^ affWordK w₂ * m = 0 := by
            unfold affWordValInt
            push_cast at hz2 ⊢
            rw [ZMod.natCast_zmod_val] at hz2
            linear_combination hz2
          rw [hv_eq] at h2'
          linear_combination h2' - h1'
        have hm_eq : m = shiftThreeMod t d n := by
          have hcop : Nat.Coprime 3 (2 ^ t) := (by decide : Nat.Coprime 3 2).pow_right t
          have h3inv : (3 : ZMod (2 ^ t)) * (3 : ZMod (2 ^ t))⁻¹ = 1 := ZMod.coe_mul_inv_eq_one 3 hcop
          have h3inv' : (3 : ZMod (2 ^ t))⁻¹ * (3 : ZMod (2 ^ t)) = 1 := by rw [mul_comm]; exact h3inv
          unfold shiftThreeMod
          by_cases hd_nn : 0 ≤ d
          · simp only [hd_nn, ite_true]
            have hadd : affWordK w₁ = affWordK w₂ + d.toNat := by omega
            rw [hadd, pow_add, mul_assoc] at hm_zmod
            have hc := congrArg (fun z => ((3 : ZMod (2 ^ t))⁻¹) ^ affWordK w₂ * z) hm_zmod
            simpa only [← mul_assoc, ← mul_pow, h3inv', one_pow, one_mul] using hc
          · simp only [hd_nn, ite_false]
            have hadd : affWordK w₂ = affWordK w₁ + (-d).toNat := by omega
            rw [hadd, pow_add, mul_assoc] at hm_zmod
            have hc := congrArg (fun z => ((3 : ZMod (2 ^ t))⁻¹) ^ affWordK w₁ * z) hm_zmod
            simp only [← mul_assoc, ← mul_pow, h3inv', one_pow, one_mul] at hc
            have hc2 := congrArg (fun z => ((3 : ZMod (2 ^ t))⁻¹) ^ (-d).toNat * z) hc
            simpa only [← mul_assoc, ← mul_pow, h3inv', one_pow, one_mul] using hc2
        rw [← hm_eq, hm]
      unfold coalEventShift
      rw [← hw₂_eq]
      exact ⟨rfl, hw₂.2.symm⟩
    · intro w₂ hw₂ w₂' hw₂' hdiff
      rw [Finset.mem_filter] at hw₂ hw₂'
      have hK_eq : affWordK w₂ = affWordK w₂' := by omega
      have hval_eq : affWordValInt x₀ w₂ = affWordValInt x₀ w₂' := hw₂.2.trans hw₂'.2.symm
      have hC_eq : affWordC w₂ = affWordC w₂' := by
        unfold affWordValInt at hval_eq
        rw [hK_eq] at hval_eq
        omega
      exact affWordC_inj_same_K hK_eq hC_eq
    · intro d hd
      rw [Finset.mem_filter] at hd
      refine ⟨terrasVec t (x₀ + ((shiftThreeMod t d n).val : ℤ)), ?_, hd.2.1⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hd.2.2.symm⟩
  refine ⟨hpt, coalProbShift_neg t x₀, ?_⟩
  -- Sum hpt over all n : ZMod (2^t)
  have hDt_sum : DtShift t x₀ =
      (∑ n : ZMod (2 ^ t), (NtShift t x₀ (terrasVec t (x₀ + (n.val : ℤ))) : ℝ)) / (2 : ℝ) ^ t := by
    unfold DtShift
    congr 1
    have hcard_prod : ((Finset.univ : Finset ((Fin t → Bool) × (Fin t → Bool))).filter
        (fun p => affWordValInt x₀ p.1 = affWordValInt x₀ p.2)).card =
        ∑ w : Fin t → Bool, NtShift t x₀ w := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w _ => ?_
      unfold NtShift
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun w' _ => by by_cases h : affWordValInt x₀ w = affWordValInt x₀ w' <;> simp [h, eq_comm]
    have hbij_sum : ∑ n : ZMod (2 ^ t), NtShift t x₀ (terrasVec t (x₀ + (n.val : ℤ))) =
        ∑ w : Fin t → Bool, NtShift t x₀ w :=
      Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)
    rw [hcard_prod, ← hbij_sum]
    push_cast
    rfl
  rw [hDt_sum]
  have hswap : (∑ n : ZMod (2 ^ t), (NtShift t x₀ (terrasVec t (x₀ + (n.val : ℤ))) : ℝ)) / (2 : ℝ) ^ t =
      ∑ d ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), coalProbShift t x₀ d := by
    have h1 : ∀ n : ZMod (2 ^ t), (NtShift t x₀ (terrasVec t (x₀ + (n.val : ℤ))) : ℝ) =
        ∑ d ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), if coalEventShift t x₀ d n then (1 : ℝ) else 0 := by
      intro n
      rw [hpt n]
      push_cast
      refine Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold coalProbShift
    congr 1
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
  rw [hswap]
  -- Split Icc (-t) t into {0}, Icc 1 t, and image neg (Icc 1 t)
  have hsplit_Icc : Finset.Icc (-(t : ℤ)) (t : ℤ) =
      insert (0 : ℤ) (Finset.Icc (1 : ℤ) (t : ℤ) ∪ (Finset.Icc (1 : ℤ) (t : ℤ)).image Neg.neg) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    constructor
    · intro ⟨hlo, hhi⟩
      by_cases hz : z = 0
      · exact Or.inl hz
      · right
        by_cases hp : 0 < z
        · exact Or.inl ⟨by omega, hhi⟩
        · exact Or.inr ⟨-z, ⟨by omega, by omega⟩, neg_neg z⟩
    · rintro (rfl | ⟨h1, h2⟩ | ⟨a, ⟨h1, h2⟩, rfl⟩) <;> omega
  have hdisj_pm : Disjoint (Finset.Icc (1 : ℤ) (t : ℤ)) ((Finset.Icc (1 : ℤ) (t : ℤ)).image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [Finset.mem_Icc] at hz1
    rcases Finset.mem_image.mp hz2 with ⟨a, ha, rfl⟩
    rw [Finset.mem_Icc] at ha
    omega
  have h0_not : (0 : ℤ) ∉ Finset.Icc (1 : ℤ) (t : ℤ) ∪ (Finset.Icc (1 : ℤ) (t : ℤ)).image Neg.neg := by
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
    rintro (⟨h1, _⟩ | ⟨a, ⟨h1, _⟩, ha⟩) <;> omega
  rw [hsplit_Icc, Finset.sum_insert h0_not, Finset.sum_union hdisj_pm,
      Finset.sum_image (fun a _ b _ h => neg_inj.mp h)]
  have hprob0 : coalProbShift t x₀ 0 = 1 := by
    unfold coalProbShift
    have hall : (Finset.univ : Finset (ZMod (2 ^ t))).filter (coalEventShift t x₀ 0) = Finset.univ := by
      ext n; simp [coalEventShift, shiftThreeMod]
    rw [hall, Finset.card_univ, ZMod.card]
    push_cast
    exact div_self (by positivity)
  have hneg_eq : ∑ d ∈ Finset.Icc (1 : ℤ) (t : ℤ), coalProbShift t x₀ (-d) =
      ∑ d ∈ Finset.Icc (1 : ℤ) (t : ℤ), coalProbShift t x₀ d :=
    Finset.sum_congr rfl fun d _ => coalProbShift_neg t x₀ d
  rw [hprob0, hneg_eq]
  ring

/-! ============================================================================================
## SECTION 3 — EXACT COMPOSITE-MODULUS HILBERT–SCHMIDT IDENTITY (`Wave 292-Neon-D` Theorem 1B(1))
============================================================================================ -/

/-- Truncated `t`-step law `μ_{x₀}^{(E)}(y) = P(E(w) ∧ affWordValMod q w x₀ = y)`. -/
noncomputable def muTrunc (q : ℕ) [NeZero q] {t : ℕ} (E : (Fin t → Bool) → Prop)
    (x₀ : ZMod q) (y : ZMod q) : ℝ :=
  wordProb (t := t) (fun w => E w ∧ affWordValMod q w x₀ = y)

/-- Truncated fixed-weight law `ν_{q, t, k}^{(E)}(y) = P(E(w) ∧ |w| = k ∧ affWordValMod q w 0 = y)`. -/
noncomputable def nuTrunc (q : ℕ) [NeZero q] {t : ℕ} (E : (Fin t → Bool) → Prop)
    (k : ℕ) (y : ZMod q) : ℝ :=
  wordProb (t := t) (fun w => E w ∧ affWordK w = k ∧ affWordValMod q w 0 = y)

/-- Composite-modulus weight-gap gcd `d_{k₁, k₂} = gcd(|3^{k₁} - 3^{k₂}|, q)`. -/
def dGap (q k₁ k₂ : ℕ) : ℕ :=
  Nat.gcd (Int.natAbs ((3 : ℤ) ^ k₁ - (3 : ℤ) ^ k₂)) q

private lemma card_linear_congr_zmod {q : ℕ} [NeZero q] (a c : ℤ) :
    ((Finset.univ : Finset (ZMod q)).filter (fun x : ZMod q => (a : ZMod q) * x = (c : ZMod q))).card =
      if ((Nat.gcd a.natAbs q : ℤ) ∣ c) then Nat.gcd a.natAbs q else 0 := by
  set d := Nat.gcd a.natAbs q
  have hq_pos : 0 < q := NeZero.pos q
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ hq_pos
  have hd_dvd_a : (d : ℤ) ∣ a := by
    have : d ∣ a.natAbs := Nat.gcd_dvd_left _ _
    exact Int.ofNat_dvd_left.mpr this
  have hd_dvd_q : d ∣ q := Nat.gcd_dvd_right _ _
  by_cases hdc : (d : ℤ) ∣ c
  · simp only [hdc, ite_true]
    rcases hd_dvd_a with ⟨a', ha'⟩
    rcases hd_dvd_q with ⟨q', hq'⟩
    rcases hdc with ⟨c', hc'⟩
    have hq'_pos : 0 < q' := by
      by_contra h0
      have hq'0 : q' = 0 := Nat.eq_zero_of_not_pos h0
      rw [hq'0, mul_zero] at hq'
      omega
    have : NeZero q' := ⟨by omega⟩
    have hcop_nat : Nat.Coprime a'.natAbs q' := by
      have ha_abs : a.natAbs = d * a'.natAbs := by
        rw [ha', Int.natAbs_mul, Int.natAbs_natCast]
      have hgcd_eq : d = d * Nat.gcd a'.natAbs q' := by
        calc d = Nat.gcd a.natAbs q := rfl
          _ = Nat.gcd (d * a'.natAbs) (d * q') := by rw [ha_abs, hq']
          _ = d * Nat.gcd a'.natAbs q' := Nat.gcd_mul_left d a'.natAbs q'
      have h1 : Nat.gcd a'.natAbs q' = 1 := by nlinarith
      exact h1
    have hunit_a' : IsUnit (a' : ZMod q') := by
      have hu_abs : IsUnit ((a'.natAbs : ℕ) : ZMod q') :=
        (ZMod.isUnit_iff_coprime a'.natAbs q').mpr hcop_nat
      rcases Int.natAbs_eq a' with hpos | hneg
      · rw [hpos]
        simpa using hu_abs
      · rw [hneg]
        simpa using hu_abs.neg
    rcases hunit_a' with ⟨ua, hua⟩
    set x0 : ZMod q' := ((ua⁻¹ : (ZMod q')ˣ) : ZMod q') * (c' : ZMod q')
    have hsol_iff : ∀ x : ZMod q,
        ((a : ZMod q) * x = (c : ZMod q)) ↔ ((x.val : ℕ) : ZMod q') = x0 := by
      intro x
      have h1 : (a : ZMod q) * x = (c : ZMod q) ↔ ((q : ℤ) ∣ (a * (x.val : ℤ) - c)) := by
        rw [← sub_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val]
      have h2 : ((q : ℤ) ∣ (a * (x.val : ℤ) - c)) ↔ ((q' : ℤ) ∣ (a' * (x.val : ℤ) - c')) := by
        have hdne : (d : ℤ) ≠ 0 := by omega
        have hq_cast : (q : ℤ) = (d : ℤ) * (q' : ℤ) := by exact_mod_cast hq'
        rw [hq_cast, ha', hc']
        constructor
        · rintro ⟨t, ht⟩
          refine ⟨t, mul_left_cancel₀ hdne ?_⟩
          linarith
        · rintro ⟨t, ht⟩
          refine ⟨t, ?_⟩
          calc
            (d : ℤ) * a' * (x.val : ℤ) - (d : ℤ) * c' = (d : ℤ) * (a' * (x.val : ℤ) - c') := by ring
            _ = (d : ℤ) * ((q' : ℤ) * t) := by rw [ht]
            _ = (d : ℤ) * (q' : ℤ) * t := by ring
      have h3 : ((q' : ℤ) ∣ (a' * (x.val : ℤ) - c')) ↔
          (a' : ZMod q') * ((x.val : ℕ) : ZMod q') = (c' : ZMod q') := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        exact sub_eq_zero
      have h4 : (a' : ZMod q') * ((x.val : ℕ) : ZMod q') = (c' : ZMod q') ↔
          ((x.val : ℕ) : ZMod q') = x0 := by
        constructor
        · intro h
          have hc := congrArg (fun z => ((ua⁻¹ : (ZMod q')ˣ) : ZMod q') * z) h
          rw [← hua] at hc
          simp only [← mul_assoc, Units.inv_mul, one_mul] at hc
          exact hc
        · intro h
          rw [h, ← hua]
          simp only [x0, ← mul_assoc, Units.mul_inv, one_mul]
      exact h1.trans (h2.trans (h3.trans h4))
    -- Bijection with Fin d via j ↦ x0.val + j * q'
    trans (Finset.univ : Finset (Fin d)).card
    · symm
      refine Finset.card_bij
        (fun (j : Fin d) _ => ((x0.val + (j : ℕ) * q' : ℕ) : ZMod q))
        ?_ ?_ ?_
      · intro j _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, (hsol_iff _).mpr ?_⟩
        have hlt : x0.val + (j : ℕ) * q' < q := by
          have hx0 := ZMod.val_lt x0
          have hj := j.isLt
          rw [hq']
          nlinarith
        rw [ZMod.val_natCast_of_lt hlt]
        push_cast
        rw [ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]
      · intro j₁ _ j₂ _ h12
        have hx0 := ZMod.val_lt x0
        have hlt1 : x0.val + (j₁ : ℕ) * q' < q := by have hj := j₁.isLt; rw [hq']; nlinarith
        have hlt2 : x0.val + (j₂ : ℕ) * q' < q := by have hj := j₂.isLt; rw [hq']; nlinarith
        have hval : x0.val + (j₁ : ℕ) * q' = x0.val + (j₂ : ℕ) * q' := by
          have := congrArg ZMod.val h12
          rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at this
        ext
        exact Nat.eq_of_mul_eq_mul_right hq'_pos (Nat.add_left_cancel hval)
      · intro x hx
        rw [Finset.mem_filter] at hx
        have hmod := (hsol_iff x).mp hx.2
        have hxlt := ZMod.val_lt x
        have hdivlt : x.val / q' < d := by
          rw [Nat.div_lt_iff_lt_mul hq'_pos, ← hq']
          exact hxlt
        refine ⟨⟨x.val / q', hdivlt⟩, Finset.mem_univ _, ?_⟩
        have hrem : x0.val = x.val % q' := by
          rw [← hmod, ZMod.val_natCast]
        have hrecon : x.val % q' + (x.val / q') * q' = x.val := by
          rw [add_comm, mul_comm]
          exact Nat.div_add_mod x.val q'
        rw [hrem, hrecon, ZMod.natCast_zmod_val]
    · simp
  · simp only [hdc, ite_false]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hax
    have hdvd_q : ((q : ℕ) : ℤ) ∣ (a * (x.val : ℤ) - c) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, hax, sub_self]
    have hdvd_d : (d : ℤ) ∣ (a * (x.val : ℤ) - c) :=
      dvd_trans (by exact_mod_cast hd_dvd_q) hdvd_q
    have hdvd_ax : (d : ℤ) ∣ (a * (x.val : ℤ)) := dvd_mul_of_dvd_left hd_dvd_a _
    have : (d : ℤ) ∣ c := by
      have := dvd_sub hdvd_ax hdvd_d
      rwa [show a * (x.val : ℤ) - (a * (x.val : ℤ) - c) = c by ring] at this
    exact hdc this

/-- **Headline Theorem 3 (`Wave 292-Neon-D` Theorem 1B(1) — Exact Composite-Modulus Hilbert–Schmidt Identity):**
For EVERY odd modulus `q ≥ 5` (`Nat.Coprime q 6`), EVERY `t : ℕ`, and ANY truncation event
`E : (Fin t → Bool) → Prop`, the start-averaged scaled `L²` norm decomposes identically into the
equal-weight diagonal sum plus the exact composite-gcd off-diagonal sum. -/
theorem theorem_composite_modulus_hilbert_schmidt_identity {q t : ℕ} [NeZero q]
    (hq : 5 ≤ q) (hcop6 : Nat.Coprime q 6) (E : (Fin t → Bool) → Prop) :
    (1 / (q : ℝ)) * ∑ x₀ : ZMod q, (q : ℝ) *
        ∑ y : ZMod q, (muTrunc q E x₀ y - wordProb (t := t) E / (q : ℝ)) ^ 2 =
      (∑ k ∈ Finset.range (t + 1), (q : ℝ) *
        ∑ y : ZMod q,
          (nuTrunc q E k y - wordProb (t := t) (fun w => E w ∧ affWordK w = k) / (q : ℝ)) ^ 2) +
      ∑ k₁ ∈ Finset.range (t + 1), ∑ k₂ ∈ (Finset.range (t + 1)).filter (· ≠ k₁),
        ((dGap q k₁ k₂ : ℝ) *
          (((Finset.univ : Finset ((Fin t → Bool) × (Fin t → Bool))).filter
            (fun p => E p.1 ∧ E p.2 ∧ affWordK p.1 = k₁ ∧ affWordK p.2 = k₂ ∧
              ((dGap q k₁ k₂ : ℤ) ∣ ((affWordC p.1 : ℤ) - (affWordC p.2 : ℤ))))).card : ℝ) /
            ((2 : ℝ) ^ t * (2 : ℝ) ^ t) -
          wordProb (t := t) (fun w => E w ∧ affWordK w = k₁) *
            wordProb (t := t) (fun w => E w ∧ affWordK w = k₂)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have hcop2 : Nat.Coprime 2 q := by
    have h2dvd : 2 ∣ 6 := by decide
    exact (Nat.Coprime.coprime_dvd_right h2dvd hcop6).symm
  have h2inv : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one 2 hcop2
  have hK_le : ∀ w : Fin t → Bool, affWordK w ≤ t := by
    have hgen : ∀ (s : ℕ) (w : Fin s → Bool), affWordK w ≤ s := by
      intro s; induction s with
      | zero => intro w; simp [affWordK]
      | succ s ih => intro w; simp only [affWordK]; have := ih (fun i => w i.succ); cases w 0 <;> simp <;> omega
    exact hgen t
  -- Helper: expand ∑_y (f y - S / q)^2 = ∑_y (f y)^2 - S^2 / q when ∑_y f y = S
  have hexpand_l2 : ∀ (f : ZMod q → ℝ) (S : ℝ), (∑ y : ZMod q, f y = S) →
      (q : ℝ) * ∑ y : ZMod q, (f y - S / (q : ℝ)) ^ 2 = (q : ℝ) * (∑ y : ZMod q, (f y) ^ 2) - S ^ 2 := by
    intro f S hS
    have h1 : ∑ y : ZMod q, (f y - S / (q : ℝ)) ^ 2 =
        (∑ y : ZMod q, (f y) ^ 2) - 2 * (S / (q : ℝ)) * (∑ y : ZMod q, f y) +
          (q : ℝ) * (S / (q : ℝ)) ^ 2 := by
      have hterm : ∀ y : ZMod q, (f y - S / (q : ℝ)) ^ 2 =
          (f y) ^ 2 - 2 * (S / (q : ℝ)) * f y + (S / (q : ℝ)) ^ 2 := fun y => by ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [h1, hS]
    field_simp [hq_pos.ne']
    ring
  -- Sum of muTrunc over y is wordProb E
  have hmu_sum : ∀ x₀ : ZMod q, ∑ y : ZMod q, muTrunc q E x₀ y = wordProb (t := t) E := by
    intro x₀
    unfold muTrunc wordProb
    rw [← Finset.sum_div]
    congr 1
    have hcard : ∑ y : ZMod q, ((Finset.univ : Finset (Fin t → Bool)).filter
        (fun w => E w ∧ affWordValMod q w x₀ = y)).card =
        ((Finset.univ : Finset (Fin t → Bool)).filter E).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext w; simp
      · intro y₁ _ y₂ _ hne
        exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.2.symm.trans h2.2)
    have hr : (∑ y : ZMod q, (((Finset.univ : Finset (Fin t → Bool)).filter
        (fun w => E w ∧ affWordValMod q w x₀ = y)).card : ℝ)) =
        (((Finset.univ : Finset (Fin t → Bool)).filter E).card : ℝ) := by
      simpa [Nat.cast_sum] using congrArg (Nat.cast (R := ℝ)) hcard
    convert hr
  -- Sum of nuTrunc over y is pEk k
  have hnu_sum : ∀ k : ℕ, ∑ y : ZMod q, nuTrunc q E k y =
      wordProb (t := t) (fun w => E w ∧ affWordK w = k) := by
    intro k
    unfold nuTrunc wordProb
    rw [← Finset.sum_div]
    congr 1
    have hcard : ∑ y : ZMod q, ((Finset.univ : Finset (Fin t → Bool)).filter
        (fun w => E w ∧ affWordK w = k ∧ affWordValMod q w 0 = y)).card =
        ((Finset.univ : Finset (Fin t → Bool)).filter (fun w => E w ∧ affWordK w = k)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext w; simp
      · intro y₁ _ y₂ _ hne
        exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.2.2.symm.trans h2.2.2)
    have hr : (∑ y : ZMod q, (((Finset.univ : Finset (Fin t → Bool)).filter
        (fun w => E w ∧ affWordK w = k ∧ affWordValMod q w 0 = y)).card : ℝ)) =
        (((Finset.univ : Finset (Fin t → Bool)).filter (fun w => E w ∧ affWordK w = k)).card : ℝ) := by
      simpa [Nat.cast_sum] using congrArg (Nat.cast (R := ℝ)) hcard
    convert hr
  -- Exact sum of squares ∑_y (muTrunc q E x₀ y)^2 = #{(w1, w2) : E w1 ∧ E w2 ∧ val w1 x0 = val w2 x0} / 2^(2t)
  have hmu_sq : ∀ x₀ : ZMod q, ∑ y : ZMod q, (muTrunc q E x₀ y) ^ 2 =
      (((Finset.univ : Finset ((Fin t → Bool) × (Fin t → Bool))).filter
        (fun p => E p.1 ∧ E p.2 ∧ affWordValMod q p.1 x₀ = affWordValMod q p.2 x₀)).card : ℝ) /
      ((2 : ℝ) ^ t * (2 : ℝ) ^ t) := by
    intro x₀
    have hsq_term : ∀ y : ZMod q, (muTrunc q E x₀ y) ^ 2 =
        ((((Finset.univ : Finset (Fin t → Bool)).filter
          (fun w => E w ∧ affWordValMod q w x₀ = y)).card *
          ((Finset.univ : Finset (Fin t → Bool)).filter
          (fun w => E w ∧ affWordValMod q w x₀ = y)).card : ℕ) : ℝ) / ((2 : ℝ) ^ t * (2 : ℝ) ^ t) := by
      intro y
      unfold muTrunc wordProb
      rw [div_pow, sq, sq]
      push_cast
      congr 1
      convert rfl
    rw [Finset.sum_congr rfl fun y _ => hsq_term y, ← Finset.sum_div]
    congr 1
    have hnat : ∑ y : ZMod q,
        ((Finset.univ : Finset (Fin t → Bool)).filter (fun w => E w ∧ affWordValMod q w x₀ = y)).card *
        ((Finset.univ : Finset (Fin t → Bool)).filter (fun w => E w ∧ affWordValMod q w x₀ = y)).card =
        ((Finset.univ : Finset ((Fin t → Bool) × (Fin t → Bool))).filter
          (fun p => E p.1 ∧ E p.2 ∧ affWordValMod q p.1 x₀ = affWordValMod q p.2 x₀)).card := by
      simp_rw [← Finset.card_product]
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨w₁, w₂⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_filter]
        exact ⟨fun ⟨y, ⟨h1, hy1⟩, ⟨h2, hy2⟩⟩ => ⟨h1, h2, hy1.trans hy2.symm⟩,
               fun ⟨h1, h2, heq⟩ => ⟨affWordValMod q w₁ x₀, ⟨h1, rfl⟩, ⟨h2, heq.symm⟩⟩⟩
      · intro y₁ _ y₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_product, Finset.mem_filter] at hp1 hp2
        exact hne (hp1.1.2.2.symm.trans hp2.1.2.2)
    simpa [Nat.cast_sum] using congrArg (Nat.cast (R := ℝ)) hnat
  -- Same for nuTrunc
  have hnu_sq : ∀ k : ℕ, ∑ y : ZMod q, (nuTrunc q E k y) ^ 2 =
      (((Finset.univ : Finset ((Fin t → Bool) × (Fin t → Bool))).filter
        (fun p => E p.1 ∧ E p.2 ∧ affWordK p.1 = k ∧ affWordK p.2 = k ∧
          affWordValMod q p.1 0 = affWordValMod q p.2 0)).card : ℝ) /
      ((2 : ℝ) ^ t * (2 : ℝ) ^ t) := by
    intro k
    have hsq_term : ∀ y : ZMod q, (nuTrunc q E k y) ^ 2 =
        ((((Finset.univ : Finset (Fin t → Bool)).filter
          (fun w => E w ∧ affWordK w = k ∧ affWordValMod q w 0 = y)).card *
          ((Finset.univ : Finset (Fin t → Bool)).filter
          (fun w => E w ∧ affWordK w = k ∧ affWordValMod q w 0 = y)).card : ℕ) : ℝ) /
          ((2 : ℝ) ^ t * (2 : ℝ) ^ t) := by
      intro y
      unfold nuTrunc wordProb
      rw [div_pow, sq, sq]
      push_cast
      congr 1
      convert rfl
    rw [Finset.sum_congr rfl fun y _ => hsq_term y, ← Finset.sum_div]
    congr 1
    have hnat : ∑ y : ZMod q,
        ((Finset.univ : Finset (Fin t → Bool)).filter
          (fun w => E w ∧ affWordK w = k ∧ affWordValMod q w 0 = y)).card *
        ((Finset.univ : Finset (Fin t → Bool)).filter
          (fun w => E w ∧ affWordK w = k ∧ affWordValMod q w 0 = y)).card =
        ((Finset.univ : Finset ((Fin t → Bool) × (Fin t → Bool))).filter
          (fun p => E p.1 ∧ E p.2 ∧ affWordK p.1 = k ∧ affWordK p.2 = k ∧
            affWordValMod q p.1 0 = affWordValMod q p.2 0)).card := by
      simp_rw [← Finset.card_product]
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨w₁, w₂⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_filter]
        exact ⟨fun ⟨y, ⟨h1, hk1, hy1⟩, ⟨h2, hk2, hy2⟩⟩ => ⟨h1, h2, hk1, hk2, hy1.trans hy2.symm⟩,
               fun ⟨h1, h2, hk1, hk2, heq⟩ => ⟨affWordValMod q w₁ 0, ⟨h1, hk1, rfl⟩, ⟨h2, hk2, heq.symm⟩⟩⟩
      · intro y₁ _ y₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_product, Finset.mem_filter] at hp1 hp2
        exact hne (hp1.1.2.2.2.symm.trans hp2.1.2.2.2)
    simpa [Nat.cast_sum] using congrArg (Nat.cast (R := ℝ)) hnat
  -- Step 1: Simplify LHS using hexpand_l2
  have hlhs_simp : (1 / (q : ℝ)) * ∑ x₀ : ZMod q, (q : ℝ) *
      ∑ y : ZMod q, (muTrunc q E x₀ y - wordProb (t := t) E / (q : ℝ)) ^ 2 =
      (∑ x₀ : ZMod q, ∑ y : ZMod q, (muTrunc q E x₀ y) ^ 2) - (wordProb (t := t) E) ^ 2 := by
    have h1 : ∀ x₀ : ZMod q, (q : ℝ) * ∑ y : ZMod q, (muTrunc q E x₀ y - wordProb (t := t) E / (q : ℝ)) ^ 2 =
        (q : ℝ) * (∑ y : ZMod q, (muTrunc q E x₀ y) ^ 2) - (wordProb (t := t) E) ^ 2 :=
      fun x₀ => hexpand_l2 _ _ (hmu_sum x₀)
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul]
    field_simp [hq_pos.ne']
  -- Step 2: Express ∑_x0 ∑_y (muTrunc x0 y)^2 by swapping x0 and (w1, w2) and splitting by (k1, k2)
  have hval_iff : ∀ (w₁ w₂ : Fin t → Bool) (x₀ : ZMod q),
      affWordValMod q w₁ x₀ = affWordValMod q w₂ x₀ ↔
        ((((3 : ℤ) ^ affWordK w₁ - (3 : ℤ) ^ affWordK w₂ : ℤ) : ZMod q) * x₀ =
          (((affWordC w₂ : ℤ) - (affWordC w₁ : ℤ) : ℤ) : ZMod q)) := by
    intro w₁ w₂ x₀
    unfold affWordValMod
    have hunit : ∀ a b : ZMod q, ((2 : ZMod q)⁻¹) ^ t * a = ((2 : ZMod q)⁻¹) ^ t * b ↔ a = b := by
      intro a b
      constructor
      · intro h
        have hc := congrArg (fun z => (2 : ZMod q) ^ t * z) h
        simpa only [← mul_assoc, ← mul_pow, h2inv, one_pow, one_mul] using hc
      · intro h; rw [h]
    rw [hunit]
    push_cast
    constructor <;> intro h
    · linear_combination h
    · linear_combination h
  have hsum_x0_pair : ∑ x₀ : ZMod q, ∑ y : ZMod q, (muTrunc q E x₀ y) ^ 2 =
      (∑ k ∈ Finset.range (t + 1), (q : ℝ) * ∑ y : ZMod q, (nuTrunc q E k y) ^ 2) +
      ∑ k₁ ∈ Finset.range (t + 1), ∑ k₂ ∈ (Finset.range (t + 1)).filter (· ≠ k₁),
        ((dGap q k₁ k₂ : ℝ) *
          (((Finset.univ : Finset ((Fin t → Bool) × (Fin t → Bool))).filter
            (fun p => E p.1 ∧ E p.2 ∧ affWordK p.1 = k₁ ∧ affWordK p.2 = k₂ ∧
              ((dGap q k₁ k₂ : ℤ) ∣ ((affWordC p.1 : ℤ) - (affWordC p.2 : ℤ))))).card : ℝ) /
            ((2 : ℝ) ^ t * (2 : ℝ) ^ t)) := by
    simp_rw [hmu_sq, hnu_sq, ← Finset.sum_div]
    -- Rewrite the numerator sum over x₀ as a sum over (k₁, k₂)
    have hnum_nat : ∑ x₀ : ZMod q,
        ((Finset.univ : Finset ((Fin t → Bool) × (Fin t → Bool))).filter
          (fun p => E p.1 ∧ E p.2 ∧ affWordValMod q p.1 x₀ = affWordValMod q p.2 x₀)).card =
        (∑ k ∈ Finset.range (t + 1), q *
          ((Finset.univ : Finset ((Fin t → Bool) × (Fin t → Bool))).filter
            (fun p => E p.1 ∧ E p.2 ∧ affWordK p.1 = k ∧ affWordK p.2 = k ∧
              affWordValMod q p.1 0 = affWordValMod q p.2 0)).card) +
        ∑ k₁ ∈ Finset.range (t + 1), ∑ k₂ ∈ (Finset.range (t + 1)).filter (· ≠ k₁),
          dGap q k₁ k₂ *
            ((Finset.univ : Finset ((Fin t → Bool) × (Fin t → Bool))).filter
              (fun p => E p.1 ∧ E p.2 ∧ affWordK p.1 = k₁ ∧ affWordK p.2 = k₂ ∧
                ((dGap q k₁ k₂ : ℤ) ∣ ((affWordC p.1 : ℤ) - (affWordC p.2 : ℤ))))).card := by
      -- Swap sum over x₀ and p
      have hswap_nat : ∑ x₀ : ZMod q,
          ((Finset.univ : Finset ((Fin t → Bool) × (Fin t → Bool))).filter
            (fun p => E p.1 ∧ E p.2 ∧ affWordValMod q p.1 x₀ = affWordValMod q p.2 x₀)).card =
          ∑ p : (Fin t → Bool) × (Fin t → Bool),
            if E p.1 ∧ E p.2 then
              ((Finset.univ : Finset (ZMod q)).filter
                (fun x₀ => affWordValMod q p.1 x₀ = affWordValMod q p.2 x₀)).card
            else 0 := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hE : E p.1 ∧ E p.2
        · simp [hE]
        · have h0 : ∀ x₀ : ZMod q, ¬ (E p.1 ∧ E p.2 ∧ affWordValMod q p.1 x₀ = affWordValMod q p.2 x₀) :=
            fun _ h => hE ⟨h.1, h.2.1⟩
          simp [hE, h0]
      rw [hswap_nat]
      -- Partition pairs p by (affWordK p.1, affWordK p.2) ∈ range (t+1) × range (t+1)
      have hpart_k : ∑ p : (Fin t → Bool) × (Fin t → Bool),
          (if E p.1 ∧ E p.2 then
            ((Finset.univ : Finset (ZMod q)).filter
              (fun x₀ => affWordValMod q p.1 x₀ = affWordValMod q p.2 x₀)).card
          else 0) =
          ∑ k₁ ∈ Finset.range (t + 1), ∑ k₂ ∈ Finset.range (t + 1),
            ∑ p ∈ (Finset.univ : Finset ((Fin t → Bool) × (Fin t → Bool))).filter
                (fun p => affWordK p.1 = k₁ ∧ affWordK p.2 = k₂),
              if E p.1 ∧ E p.2 then
                ((Finset.univ : Finset (ZMod q)).filter
                  (fun x₀ => affWordValMod q p.1 x₀ = affWordValMod q p.2 x₀)).card
              else 0 := by
        have h1 := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset ((Fin t → Bool) × (Fin t → Bool))))
          (t := Finset.range (t + 1) ×ˢ Finset.range (t + 1))
          (g := fun p : (Fin t → Bool) × (Fin t → Bool) => (affWordK p.1, affWordK p.2))
          (f := fun p => if E p.1 ∧ E p.2 then
              ((Finset.univ : Finset (ZMod q)).filter
                (fun x₀ => affWordValMod q p.1 x₀ = affWordValMod q p.2 x₀)).card else 0)
          (fun p _ => Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hK_le p.1)),
            Finset.mem_range.mpr (Nat.lt_succ_of_le (hK_le p.2))⟩)
        rw [← h1, Finset.sum_product]
        refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext p; simp [Prod.ext_iff]
      rw [hpart_k]
      -- Split inner sum over k₂ into k₂ = k₁ and k₂ ≠ k₁
      have hsplit_diag : ∀ k₁ ∈ Finset.range (t + 1),
          (∑ k₂ ∈ Finset.range (t + 1),
            ∑ p ∈ (Finset.univ : Finset ((Fin t → Bool) × (Fin t → Bool))).filter
                (fun p => affWordK p.1 = k₁ ∧ affWordK p.2 = k₂),
              if E p.1 ∧ E p.2 then
                ((Finset.univ : Finset (ZMod q)).filter
                  (fun x₀ => affWordValMod q p.1 x₀ = affWordValMod q p.2 x₀)).card
              else 0) =
          (∑ p ∈ (Finset.univ : Finset ((Fin t → Bool) × (Fin t → Bool))).filter
              (fun p => affWordK p.1 = k₁ ∧ affWordK p.2 = k₁),
            if E p.1 ∧ E p.2 then
              ((Finset.univ : Finset (ZMod q)).filter
                (fun x₀ => affWordValMod q p.1 x₀ = affWordValMod q p.2 x₀)).card
            else 0) +
          ∑ k₂ ∈ (Finset.range (t + 1)).filter (· ≠ k₁),
            ∑ p ∈ (Finset.univ : Finset ((Fin t → Bool) × (Fin t → Bool))).filter
                (fun p => affWordK p.1 = k₁ ∧ affWordK p.2 = k₂),
              if E p.1 ∧ E p.2 then
                ((Finset.univ : Finset (ZMod q)).filter
                  (fun x₀ => affWordValMod q p.1 x₀ = affWordValMod q p.2 x₀)).card
              else 0 := by
        intro k₁ hk₁
        have herase : (Finset.range (t + 1)).filter (· ≠ k₁) = (Finset.range (t + 1)).erase k₁ := by
          ext k₂; simp [and_comm]
        rw [herase]
        exact (Finset.add_sum_erase _ _ hk₁).symm
      rw [Finset.sum_congr rfl hsplit_diag, Finset.sum_add_distrib]
      congr 1
      · -- Diagonal k₁ = k₂
        refine Finset.sum_congr rfl fun k _ => ?_
        have hdiag_term : ∀ p ∈ (Finset.univ : Finset ((Fin t → Bool) × (Fin t → Bool))).filter
            (fun p => affWordK p.1 = k ∧ affWordK p.2 = k),
            (if E p.1 ∧ E p.2 then
              ((Finset.univ : Finset (ZMod q)).filter
                (fun x₀ => affWordValMod q p.1 x₀ = affWordValMod q p.2 x₀)).card
            else 0) =
            if E p.1 ∧ E p.2 ∧ affWordValMod q p.1 0 = affWordValMod q p.2 0 then q else 0 := by
          intro p hp
          rcases (Finset.mem_filter.mp hp).2 with ⟨hk1, hk2⟩
          by_cases hE : E p.1 ∧ E p.2
          · simp only [hE, true_and, ite_true]
            have hall_iff : ∀ x₀ : ZMod q,
                affWordValMod q p.1 x₀ = affWordValMod q p.2 x₀ ↔
                affWordValMod q p.1 0 = affWordValMod q p.2 0 := by
              intro x₀
              rw [hval_iff p.1 p.2 x₀, hval_iff p.1 p.2 0, hk1, hk2]
              simp
            by_cases h0 : affWordValMod q p.1 0 = affWordValMod q p.2 0
            · simp only [h0, ite_true]
              have hfilt : (Finset.univ : Finset (ZMod q)).filter
                  (fun x₀ => affWordValMod q p.1 x₀ = affWordValMod q p.2 x₀) = Finset.univ := by
                ext x₀; simp [hall_iff, h0]
              rw [hfilt, Finset.card_univ, ZMod.card]
            · simp only [h0, ite_false]
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro x₀ _
              rwa [hall_iff]
          · have hna : ¬ (E p.1 ∧ E p.2 ∧ affWordValMod q p.1 0 = affWordValMod q p.2 0) :=
              fun h => hE ⟨h.1, h.2.1⟩
            simp [hE, hna]
        rw [Finset.sum_congr rfl hdiag_term, Finset.sum_filter,
            Finset.card_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h1 : affWordK p.1 = k ∧ affWordK p.2 = k <;>
          by_cases h2 : E p.1 ∧ E p.2 ∧ affWordValMod q p.1 0 = affWordValMod q p.2 0
        · simp [h1, h2]
        · simp [h1, h2]
        · have hnot : ¬ (E p.1 ∧ E p.2 ∧ affWordK p.1 = k ∧ affWordK p.2 = k ∧
              affWordValMod q p.1 0 = affWordValMod q p.2 0) :=
            fun h => h1 ⟨h.2.2.1, h.2.2.2.1⟩
          simp [h1, hnot]
        · have hnot : ¬ (E p.1 ∧ E p.2 ∧ affWordK p.1 = k ∧ affWordK p.2 = k ∧
              affWordValMod q p.1 0 = affWordValMod q p.2 0) :=
            fun h => h1 ⟨h.2.2.1, h.2.2.2.1⟩
          simp [h1, hnot]
      · -- Off-diagonal k₁ ≠ k₂
        refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
        have hoff_term : ∀ p ∈ (Finset.univ : Finset ((Fin t → Bool) × (Fin t → Bool))).filter
            (fun p => affWordK p.1 = k₁ ∧ affWordK p.2 = k₂),
            (if E p.1 ∧ E p.2 then
              ((Finset.univ : Finset (ZMod q)).filter
                (fun x₀ => affWordValMod q p.1 x₀ = affWordValMod q p.2 x₀)).card
            else 0) =
            if E p.1 ∧ E p.2 ∧ ((dGap q k₁ k₂ : ℤ) ∣ ((affWordC p.1 : ℤ) - (affWordC p.2 : ℤ)))
            then dGap q k₁ k₂ else 0 := by
          intro p hp
          rcases (Finset.mem_filter.mp hp).2 with ⟨hk1, hk2⟩
          by_cases hE : E p.1 ∧ E p.2
          · simp only [hE, true_and, ite_true]
            have hcard_eq : ((Finset.univ : Finset (ZMod q)).filter
                (fun x₀ => affWordValMod q p.1 x₀ = affWordValMod q p.2 x₀)).card =
                ((Finset.univ : Finset (ZMod q)).filter
                  (fun x₀ : ZMod q =>
                    (((3 : ℤ) ^ k₁ - (3 : ℤ) ^ k₂ : ℤ) : ZMod q) * x₀ =
                      (((affWordC p.2 : ℤ) - (affWordC p.1 : ℤ) : ℤ) : ZMod q))).card := by
              congr 1; ext x₀
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [hval_iff p.1 p.2 x₀, hk1, hk2]
            rw [hcard_eq, card_linear_congr_zmod]
            have hdvd_neg : ((dGap q k₁ k₂ : ℤ) ∣ ((affWordC p.2 : ℤ) - (affWordC p.1 : ℤ))) ↔
                ((dGap q k₁ k₂ : ℤ) ∣ ((affWordC p.1 : ℤ) - (affWordC p.2 : ℤ))) := by
              rw [show (affWordC p.2 : ℤ) - (affWordC p.1 : ℤ) =
                  -((affWordC p.1 : ℤ) - (affWordC p.2 : ℤ)) by ring, dvd_neg]
            change (if (dGap q k₁ k₂ : ℤ) ∣ ((affWordC p.2 : ℤ) - (affWordC p.1 : ℤ)) then dGap q k₁ k₂ else 0) = _
            simp only [hdvd_neg]
          · have hna : ¬ (E p.1 ∧ E p.2 ∧
                ((dGap q k₁ k₂ : ℤ) ∣ ((affWordC p.1 : ℤ) - (affWordC p.2 : ℤ)))) :=
              fun h => hE ⟨h.1, h.2.1⟩
            simp [hE, hna]
        rw [Finset.sum_congr rfl hoff_term, Finset.sum_filter,
            Finset.card_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h1 : affWordK p.1 = k₁ ∧ affWordK p.2 = k₂ <;>
          by_cases h2 : E p.1 ∧ E p.2 ∧
            ((dGap q k₁ k₂ : ℤ) ∣ ((affWordC p.1 : ℤ) - (affWordC p.2 : ℤ)))
        · simp [h1, h2]
        · simp [h1, h2]
        · have hnot : ¬ (E p.1 ∧ E p.2 ∧ affWordK p.1 = k₁ ∧ affWordK p.2 = k₂ ∧
              ((dGap q k₁ k₂ : ℤ) ∣ ((affWordC p.1 : ℤ) - (affWordC p.2 : ℤ)))) :=
            fun h => h1 ⟨h.2.2.1, h.2.2.2.1⟩
          simp [h1, hnot]
        · have hnot : ¬ (E p.1 ∧ E p.2 ∧ affWordK p.1 = k₁ ∧ affWordK p.2 = k₂ ∧
              ((dGap q k₁ k₂ : ℤ) ∣ ((affWordC p.1 : ℤ) - (affWordC p.2 : ℤ)))) :=
            fun h => h1 ⟨h.2.2.1, h.2.2.2.1⟩
          simp [h1, hnot]
    -- Cast hnum_nat to ℝ and divide by 2^(2t)
    have hnum_real : (∑ x₀ : ZMod q,
        (((Finset.univ : Finset ((Fin t → Bool) × (Fin t → Bool))).filter
          (fun p => E p.1 ∧ E p.2 ∧ affWordValMod q p.1 x₀ = affWordValMod q p.2 x₀)).card : ℝ)) =
        (∑ k ∈ Finset.range (t + 1), (q : ℝ) *
          (((Finset.univ : Finset ((Fin t → Bool) × (Fin t → Bool))).filter
            (fun p => E p.1 ∧ E p.2 ∧ affWordK p.1 = k ∧ affWordK p.2 = k ∧
              affWordValMod q p.1 0 = affWordValMod q p.2 0)).card : ℝ)) +
        ∑ k₁ ∈ Finset.range (t + 1), ∑ k₂ ∈ (Finset.range (t + 1)).filter (· ≠ k₁),
          (dGap q k₁ k₂ : ℝ) *
            (((Finset.univ : Finset ((Fin t → Bool) × (Fin t → Bool))).filter
              (fun p => E p.1 ∧ E p.2 ∧ affWordK p.1 = k₁ ∧ affWordK p.2 = k₂ ∧
                ((dGap q k₁ k₂ : ℤ) ∣ ((affWordC p.1 : ℤ) - (affWordC p.2 : ℤ))))).card : ℝ) := by
      exact_mod_cast hnum_nat
    rw [hnum_real, add_div, Finset.sum_div, Finset.sum_div]
    simp_rw [Finset.sum_div, mul_div_assoc]
  -- Step 3: Partition (wordProb E)^2 = ∑_{k₁, k₂} pEk k₁ * pEk k₂ into diagonal + off-diagonal
  have hpE_part : wordProb (t := t) E =
      ∑ k ∈ Finset.range (t + 1), wordProb (t := t) (fun w => E w ∧ affWordK w = k) := by
    unfold wordProb
    rw [← Finset.sum_div]
    congr 1
    have hnat : ((Finset.univ : Finset (Fin t → Bool)).filter E).card =
        ∑ k ∈ Finset.range (t + 1),
          ((Finset.univ : Finset (Fin t → Bool)).filter (fun w => E w ∧ affWordK w = k)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
        exact ⟨fun h => ⟨affWordK w, Nat.lt_succ_of_le (hK_le w), h, rfl⟩,
               fun ⟨_, _, h, _⟩ => h⟩
      · intro k₁ _ k₂ _ hne
        exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.2.symm.trans h2.2)
    have hr : (((Finset.univ : Finset (Fin t → Bool)).filter E).card : ℝ) =
        ∑ k ∈ Finset.range (t + 1),
          (((Finset.univ : Finset (Fin t → Bool)).filter (fun w => E w ∧ affWordK w = k)).card : ℝ) := by
      simpa [Nat.cast_sum] using congrArg (Nat.cast (R := ℝ)) hnat
    convert hr
  have hpE_sq : (wordProb (t := t) E) ^ 2 =
      (∑ k ∈ Finset.range (t + 1), (wordProb (t := t) (fun w => E w ∧ affWordK w = k)) ^ 2) +
      ∑ k₁ ∈ Finset.range (t + 1), ∑ k₂ ∈ (Finset.range (t + 1)).filter (· ≠ k₁),
        wordProb (t := t) (fun w => E w ∧ affWordK w = k₁) *
          wordProb (t := t) (fun w => E w ∧ affWordK w = k₂) := by
    rw [sq, hpE_part, Finset.sum_mul]
    have hsplit : ∀ k₁ ∈ Finset.range (t + 1),
        wordProb (t := t) (fun w => E w ∧ affWordK w = k₁) *
          (∑ k₂ ∈ Finset.range (t + 1), wordProb (t := t) (fun w => E w ∧ affWordK w = k₂)) =
        (wordProb (t := t) (fun w => E w ∧ affWordK w = k₁)) ^ 2 +
        ∑ k₂ ∈ (Finset.range (t + 1)).filter (· ≠ k₁),
          wordProb (t := t) (fun w => E w ∧ affWordK w = k₁) *
            wordProb (t := t) (fun w => E w ∧ affWordK w = k₂) := by
      intro k₁ hk₁
      rw [Finset.mul_sum]
      have herase : (Finset.range (t + 1)).filter (· ≠ k₁) = (Finset.range (t + 1)).erase k₁ := by
        ext k₂; simp [and_comm]
      rw [herase, ← Finset.add_sum_erase _ _ hk₁, sq]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  -- Step 4: Combine everything!
  rw [hlhs_simp, hsum_x0_pair, hpE_sq]
  have hdiag_eq : (∑ k ∈ Finset.range (t + 1), (q : ℝ) *
      ∑ y : ZMod q,
        (nuTrunc q E k y - wordProb (t := t) (fun w => E w ∧ affWordK w = k) / (q : ℝ)) ^ 2) =
      (∑ k ∈ Finset.range (t + 1), (q : ℝ) * ∑ y : ZMod q, (nuTrunc q E k y) ^ 2) -
      ∑ k ∈ Finset.range (t + 1), (wordProb (t := t) (fun w => E w ∧ affWordK w = k)) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => hexpand_l2 _ _ (hnu_sum k)
  have hoff_eq : (∑ k₁ ∈ Finset.range (t + 1), ∑ k₂ ∈ (Finset.range (t + 1)).filter (· ≠ k₁),
      ((dGap q k₁ k₂ : ℝ) *
        (((Finset.univ : Finset ((Fin t → Bool) × (Fin t → Bool))).filter
          (fun p => E p.1 ∧ E p.2 ∧ affWordK p.1 = k₁ ∧ affWordK p.2 = k₂ ∧
            ((dGap q k₁ k₂ : ℤ) ∣ ((affWordC p.1 : ℤ) - (affWordC p.2 : ℤ))))).card : ℝ) /
          ((2 : ℝ) ^ t * (2 : ℝ) ^ t) -
        wordProb (t := t) (fun w => E w ∧ affWordK w = k₁) *
          wordProb (t := t) (fun w => E w ∧ affWordK w = k₂))) =
      (∑ k₁ ∈ Finset.range (t + 1), ∑ k₂ ∈ (Finset.range (t + 1)).filter (· ≠ k₁),
        (dGap q k₁ k₂ : ℝ) *
          (((Finset.univ : Finset ((Fin t → Bool) × (Fin t → Bool))).filter
            (fun p => E p.1 ∧ E p.2 ∧ affWordK p.1 = k₁ ∧ affWordK p.2 = k₂ ∧
              ((dGap q k₁ k₂ : ℤ) ∣ ((affWordC p.1 : ℤ) - (affWordC p.2 : ℤ))))).card : ℝ) /
            ((2 : ℝ) ^ t * (2 : ℝ) ^ t)) -
      ∑ k₁ ∈ Finset.range (t + 1), ∑ k₂ ∈ (Finset.range (t + 1)).filter (· ≠ k₁),
        wordProb (t := t) (fun w => E w ∧ affWordK w = k₁) *
          wordProb (t := t) (fun w => E w ∧ affWordK w = k₂) := by
    simp_rw [Finset.sum_sub_distrib]
  rw [hdiag_eq, hoff_eq]
  ring

/-! ============================================================================================
## SECTION 4 — EXACT `3`-ADIC TREE–WALK DUALITY `((3/4) L)^* = M` & `5/6` CONTRACTION (`Wave 292D` 2A)
============================================================================================ -/

/-- **Headline Theorem 4 (`Wave 292-Neon-D` Theorem 2A — Exact `3`-adic Tree–Walk Duality
    `((3/4) L)^* = M`, Haar Eigenmeasure `(4/3)^n`, Dead-Ray Ratio `3/2`, & `5/6` Contraction):**
Direct specialization of `Collatz.Wave293.WieferichArtinCollapse` at `q = 3`, bridged directly
to frozen `Collatz.iter`. -/
theorem theorem_three_adic_tree_walk_duality_and_five_sixths_contraction :
    (∀ b h g,
      ((3 : ℝ) / 4) * haarAvg 3 (b + 1) (fun x => Lq 3 b h x * g x) =
        haarAvg 3 b (fun y => h y * Mq 3 b g y)) ∧
    (∀ b g₀ y, Mq 3 b (fun x => g₀ (projStep 3 b x)) y = MqCyl 3 b g₀ y) ∧
    (∀ n, haarAvg 3 n (fun x => (actTreeCount 3 (x.val : ℤ) n : ℝ)) = ((4 : ℝ) / 3) ^ n) ∧
    (∀ n, haarAvg 3 n (fun x => (preTreeCount 3 (x.val : ℤ) n : ℝ)) / ((4 : ℝ) / 3) ^ n =
      (3 : ℝ) / 2 - (1 / 2 : ℝ) * ((3 : ℝ) / 4) ^ n) ∧
    (∀ b (g₀ : ZMod (3 ^ (b + 1)) → ℝ) (L : ℝ), 0 ≤ L →
      (∀ x y, |g₀ x - g₀ y| ≤ L * qDistMod 3 b x y) →
      ∀ x y, |MqCyl 3 b g₀ x - MqCyl 3 b g₀ y| ≤ ((5 / 6 : ℝ) * L) * qDistMod 3 b x y) ∧
    (∀ n m : ℕ, m ∈ preTreeLevel 3 8 n → 3 ≤ m ∧ ∃ k : ℕ, Collatz.iter k m = 1) := by
  have h3 := theorem_universal_q_adic_tree_walk_duality_and_contraction (q := 3) (by decide) (by decide)
  have hbridge := theorem_collatz_iter_preimage_tree_bridge
  have hord3 : ord2 3 = 2 := by
    rw [ord2, orderOf_eq_iff (by decide : 0 < 2)]
    refine ⟨by decide, fun m hm hlt => ?_⟩
    have hm1 : m = 1 := by omega
    subst hm1
    decide
  refine ⟨?_, h3.2.1, ?_, ?_, ?_, hbridge.2.2.1⟩
  · intro b h g
    simpa [show ((3 : ℝ) + 1) = 4 by norm_num] using h3.1 b h g
  · intro n
    simpa [show ((3 : ℝ) + 1) = 4 by norm_num] using h3.2.2.1 n
  · intro n
    have hn := h3.2.2.2.1 n
    rw [hord3] at hn
    norm_num at hn ⊢
    exact hn
  · intro b g₀ L hL hg x y
    have hlip := h3.2.2.2.2.1 b g₀ L hL hg x y
    norm_num at hlip ⊢
    exact hlip

end Collatz.Wave293.HeavyAtomCutoffAndTreeDuality

#print axioms Collatz.Wave293.HeavyAtomCutoffAndTreeDuality.theorem_heavy_atom_o1_window_tv_cutoff_lower_bound
#print axioms Collatz.Wave293.HeavyAtomCutoffAndTreeDuality.theorem_shifted_terras_coalescence_bijection
#print axioms Collatz.Wave293.HeavyAtomCutoffAndTreeDuality.theorem_composite_modulus_hilbert_schmidt_identity
#print axioms Collatz.Wave293.HeavyAtomCutoffAndTreeDuality.theorem_three_adic_tree_walk_duality_and_five_sixths_contraction
