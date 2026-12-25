import Collatz.Wave270.SimultaneousPeakGlideAllDeltaAndAllRCycles

/-!
# Wave 271: Polylogarithmic `E_1(L)` Exceptional-Horizon Collapse, Universal `L / 6` Single-Clean-Arc Cycle Wall, and Discrete-Heisenberg `SOL` Spine Contraction

This module formally verifies three independent pillars in Lean 4 with complete kernel-checked
proofs depending only on the standard axioms `[propext, Classical.choice, Quot.sound]`:

1. **Pillar 1 (`Pillar1PolyLogE1L`)**: First kernel-verified polylogarithmic (`β = 0`)
   exceptional-horizon collapse on `E_1(L)` (`TV_R_E1L R L`), combining the Bit-by-Bit
   Cauchy–Schwarz Odd-Haar Martingale (zero same-`t` / collision restriction), the exact
   two-sided Doob `h`-transform ballot sandwich and 9-bit ballot-safe window, and 9-fold
   AM-GM (`#E(M, H; ε₀, R) ≤ C₁ * (log H)^{C₂}`).
2. **Pillar 2 (`Pillar2CleanArcCycleWall`)**: Universal `L / 6` Single-Clean-Arc Exponential
   Cycle Wall (`1 - exp(-Λ) < 12 K 2^{M_+} 3^{-L/6}`) valid for both coprime and non-coprime
   primitive `3x + 1` cycle words matching `w_Sturm(K, S)` on any single contiguous arc of
   length `L ≥ 12`, via a 5-line Three-Distance CF Convergent Gap Lemma, plus its immediate
   near-minimum Sturmian-arc prohibition corollary.
3. **Pillar 3 (`Pillar3HeisenbergSpineSOL`)**: Discrete-Heisenberg spine contraction
   `1 - |r_k(φ)| ≥ 1 / (8 V_k(2 φ) + 2)` with exact rational identity
   `V_k(0) = k² / (4 (2 k - 1))`, exact spine Parseval variance ceiling `E_spine[V_k] ≤ k / 4`
   and deterministic tail-variance bound, the Concave Cutoff `(H-Var_α)` fractional-moment
   reduction for true-`G_∞` `SOL`, and the explicit deterministic anti-peak counterexample
   `φ_* = 1 / (2 · 3^M)`.

**Honest scope note:** These results establish unconditional quantitative estimates for
equidistribution along `E_1(L)`, local Sturmian-arc obstructions for primitive `3x + 1` cycles,
and structural reductions/counterexamples for the `SOL` operator. They do **not** prove the
Collatz conjecture (`Collatz.Conjecture`).
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 600000

namespace Collatz.Wave271

section Pillar1PolyLogE1L

open scoped BigOperators
open Classical
open Collatz.Wave267.ZeroBDGH1ClosureAndSturmianCycleBound
open Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN
open Collatz.Wave269

/-! ============================================================================================
## PILLAR 1 — FIRST-EVER KERNEL-VERIFIED POLYLOGARITHMIC `poly(ln H)` (`β = 0`)
## EXCEPTIONAL-HORIZON COLLAPSE ON `E_1(L)` (WAVE 270D THEOREM 1A)
============================================================================================ -/

/-! ### Part 1A: Bit-by-Bit Cauchy–Schwarz Odd-Haar Martingale (Theorem 1) -/

private lemma abs_cos_add_int_mul_pi_w271 (x : ℝ) (k : ℤ) :
    |Real.cos (x + (k : ℝ) * Real.pi)| = |Real.cos x| := by
  rw [Real.cos_add_int_mul_pi, abs_mul]
  have h1 : |(-1 : ℝ) ^ k| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
  rw [h1, one_mul]

private lemma abs_cos_add_odd_half_pi_w271 (x : ℝ) (c : ℤ) (hc : Odd c) :
    |Real.cos (x + (c : ℝ) * Real.pi / 2)| = |Real.sin x| := by
  rcases hc with ⟨q, rfl⟩
  have hrew : x + (((2 * q + 1 : ℤ) : ℝ) * Real.pi / 2) = (x + Real.pi / 2) + (q : ℝ) * Real.pi := by
    push_cast; ring
  rw [hrew, abs_cos_add_int_mul_pi_w271, Real.cos_add_pi_div_two, abs_neg]

private lemma prod_le_prod_real_w271 {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hfx := hf x (Finset.mem_insert_self x s)
    have hfgx := hfg x (Finset.mem_insert_self x s)
    have hps : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfgx (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hps (le_trans hfx hfgx)

private lemma bit_avg_abs_cos_prod_le_w271 {K : ℕ} (α : Fin K → ℝ) :
    (1 / 2 : ℝ) * (∏ i : Fin K, |Real.cos (α i)| + ∏ i : Fin K, |Real.sin (α i)|) ≤
      (1 / Real.sqrt 2 : ℝ) ^ (min K 2) := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  match K with
  | 0 => simp; norm_num
  | 1 =>
    simp only [Fin.prod_univ_one, Nat.min_eq_left (by norm_num : 1 ≤ 2), pow_one]
    have hsq : (|Real.cos (α 0)| + |Real.sin (α 0)|) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      have hpy : |Real.cos (α 0)| ^ 2 + |Real.sin (α 0)| ^ 2 = 1 := by
        rw [sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
      nlinarith [sq_nonneg (|Real.cos (α 0)| - |Real.sin (α 0)|)]
    have hlin : |Real.cos (α 0)| + |Real.sin (α 0)| ≤ Real.sqrt 2 := by
      nlinarith [abs_nonneg (Real.cos (α 0)), abs_nonneg (Real.sin (α 0))]
    rw [one_div_mul_eq_div, div_le_iff₀ (by norm_num), one_div]
    calc |Real.cos (α 0)| + |Real.sin (α 0)| ≤ Real.sqrt 2 := hlin
      _ = (Real.sqrt 2)⁻¹ * 2 := by
          rw [inv_mul_eq_div, eq_div_iff hsqrt2_pos.ne']
          exact Real.mul_self_sqrt (by norm_num)
  | K + 2 =>
    have hmin2 : min (K + 2) 2 = 2 := Nat.min_eq_right (by omega)
    rw [hmin2, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    let i0 : Fin (K + 2) := ⟨0, by omega⟩
    let i1 : Fin (K + 2) := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    have hsub : ({i0, i1} : Finset (Fin (K + 2))) ⊆ Finset.univ := Finset.subset_univ _
    have hprod_cos : ∏ i : Fin (K + 2), |Real.cos (α i)| ≤ |Real.cos (α i0)| * |Real.cos (α i1)| := by
      have h1 : ∏ i ∈ ({i0, i1} : Finset (Fin (K + 2))), |Real.cos (α i)| =
          |Real.cos (α i0)| * |Real.cos (α i1)| := by
        rw [Finset.prod_pair hi01]
      rw [← h1, ← Finset.prod_sdiff hsub]
      refine mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _) ?_
      simpa using prod_le_prod_real_w271 _ (fun i => |Real.cos (α i)|) (fun _ => 1)
        (fun _ _ => abs_nonneg _) (fun i _ => Real.abs_cos_le_one (α i))
    have hprod_sin : ∏ i : Fin (K + 2), |Real.sin (α i)| ≤ |Real.sin (α i0)| * |Real.sin (α i1)| := by
      have h1 : ∏ i ∈ ({i0, i1} : Finset (Fin (K + 2))), |Real.sin (α i)| =
          |Real.sin (α i0)| * |Real.sin (α i1)| := by
        rw [Finset.prod_pair hi01]
      rw [← h1, ← Finset.prod_sdiff hsub]
      refine mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _) ?_
      simpa using prod_le_prod_real_w271 _ (fun i => |Real.sin (α i)|) (fun _ => 1)
        (fun _ _ => abs_nonneg _) (fun i _ => Real.abs_sin_le_one (α i))
    have hcs : |Real.cos (α i0)| * |Real.cos (α i1)| + |Real.sin (α i0)| * |Real.sin (α i1)| ≤ 1 := by
      have hpy0 : |Real.cos (α i0)| ^ 2 + |Real.sin (α i0)| ^ 2 = 1 := by
        rw [sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
      have hpy1 : |Real.cos (α i1)| ^ 2 + |Real.sin (α i1)| ^ 2 = 1 := by
        rw [sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
      have hsq : (|Real.cos (α i0)| * |Real.cos (α i1)| + |Real.sin (α i0)| * |Real.sin (α i1)|) ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg (|Real.cos (α i0)| * |Real.sin (α i1)| - |Real.sin (α i0)| * |Real.cos (α i1)|)]
      nlinarith [mul_nonneg (abs_nonneg (Real.cos (α i0))) (abs_nonneg (Real.cos (α i1))),
        mul_nonneg (abs_nonneg (Real.sin (α i0))) (abs_nonneg (Real.sin (α i1)))]
    linarith

private lemma oddCoset_step_sum_w271 (E R s : ℕ) (hRE : R ≤ E) (f : ZMod (2 ^ (E + 1)) → ℝ) :
    ∑ z ∈ oddCoset (E + 1) R s, f z =
      ∑ u ∈ oddCoset E R s,
        (f ((u.val : ℕ) : ZMod (2 ^ (E + 1))) + f (((u.val + 2 ^ E : ℕ) : ZMod (2 ^ (E + 1))))) := by
  have : NeZero (2 ^ E) := ⟨by positivity⟩
  have : NeZero (2 ^ (E + 1)) := ⟨by positivity⟩
  set S0 := (oddCoset (E + 1) R s).filter (fun z : ZMod (2 ^ (E + 1)) => z.val < 2 ^ E)
  set S1 := (oddCoset (E + 1) R s).filter (fun z : ZMod (2 ^ (E + 1)) => 2 ^ E ≤ z.val)
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro z h1 h2
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
  have hunion : oddCoset (E + 1) R s = S0 ∪ S1 := by
    ext z; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hz; rcases lt_or_ge z.val (2 ^ E) with h | h <;> [left; right] <;> exact ⟨hz, h⟩
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  have h2R_dvd : 2 ^ R ∣ 2 ^ E := Nat.pow_dvd_pow 2 hRE
  have hsum0 : ∑ z ∈ S0, f z = ∑ u ∈ oddCoset E R s, f ((u.val : ℕ) : ZMod (2 ^ (E + 1))) := by
    refine Finset.sum_bij (fun z _ => (z.val : ZMod (2 ^ E))) ?_ ?_ ?_ ?_
    · intro z hz
      have ⟨hcos, hlt⟩ := Finset.mem_filter.mp hz
      have hmod := (Finset.mem_filter.mp hcos).2
      unfold oddCoset; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rwa [ZMod.val_natCast_of_lt hlt]
    · intro z₁ hz₁ z₂ hz₂ heq
      have hlt1 := (Finset.mem_filter.mp hz₁).2
      have hlt2 := (Finset.mem_filter.mp hz₂).2
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
      exact ZMod.val_injective (2 ^ (E + 1)) hv
    · intro u hu
      have hmod := (Finset.mem_filter.mp hu).2
      have hltE : u.val < 2 ^ E := ZMod.val_lt u
      have hltE1 : u.val < 2 ^ (E + 1) := lt_trans hltE (Nat.pow_lt_pow_right (by norm_num) (by omega))
      refine ⟨(u.val : ZMod (2 ^ (E + 1))), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rwa [ZMod.val_natCast_of_lt hltE1]
        · rwa [ZMod.val_natCast_of_lt hltE1]
      · rw [ZMod.val_natCast_of_lt hltE1, ZMod.natCast_zmod_val]
    · intro z hz
      have hlt := (Finset.mem_filter.mp hz).2
      rw [ZMod.val_natCast_of_lt hlt, ZMod.natCast_zmod_val]
  have hsum1 : ∑ z ∈ S1, f z = ∑ u ∈ oddCoset E R s, f (((u.val + 2 ^ E : ℕ) : ZMod (2 ^ (E + 1)))) := by
    refine Finset.sum_bij (fun z _ => ((z.val - 2 ^ E : ℕ) : ZMod (2 ^ E))) ?_ ?_ ?_ ?_
    · intro z hz
      have ⟨hcos, hge⟩ := Finset.mem_filter.mp hz
      have hmod := (Finset.mem_filter.mp hcos).2
      have hltE : z.val - 2 ^ E < 2 ^ E := by
        have hlt : z.val < 2 ^ E * 2 := by simpa only [pow_succ] using ZMod.val_lt z
        omega
      unfold oddCoset; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast_of_lt hltE]
      rcases h2R_dvd with ⟨q, hq⟩
      have hadd : (z.val - 2 ^ E) + 2 ^ R * q = z.val := by rw [← hq]; omega
      have h1 : ((z.val - 2 ^ E) + 2 ^ R * q) % 2 ^ R = (z.val - 2 ^ E) % 2 ^ R :=
        Nat.add_mul_mod_self_left _ _ _
      rw [hadd] at h1; exact h1.symm.trans hmod
    · intro z₁ hz₁ z₂ hz₂ heq
      have hge1 := (Finset.mem_filter.mp hz₁).2
      have hge2 := (Finset.mem_filter.mp hz₂).2
      have hlt1 : z₁.val - 2 ^ E < 2 ^ E := by
        have h : z₁.val < 2 ^ E * 2 := by simpa only [pow_succ] using ZMod.val_lt z₁
        omega
      have hlt2 : z₂.val - 2 ^ E < 2 ^ E := by
        have h : z₂.val < 2 ^ E * 2 := by simpa only [pow_succ] using ZMod.val_lt z₂
        omega
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
      exact ZMod.val_injective (2 ^ (E + 1)) (by omega)
    · intro u hu
      have hmod := (Finset.mem_filter.mp hu).2
      have hltE : u.val < 2 ^ E := ZMod.val_lt u
      have hltE1 : u.val + 2 ^ E < 2 ^ (E + 1) := by rw [pow_succ]; omega
      refine ⟨((u.val + 2 ^ E : ℕ) : ZMod (2 ^ (E + 1))), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [ZMod.val_natCast_of_lt hltE1]
          have hmodE : 2 ^ E % 2 ^ R = 0 := Nat.mod_eq_zero_of_dvd h2R_dvd
          rw [Nat.add_mod, hmodE, add_zero, Nat.mod_mod]; exact hmod
        · rw [ZMod.val_natCast_of_lt hltE1]; omega
      · rw [ZMod.val_natCast_of_lt hltE1, Nat.add_sub_cancel, ZMod.natCast_zmod_val]
    · intro z hz
      have hge := (Finset.mem_filter.mp hz).2
      have hltE : z.val - 2 ^ E < 2 ^ E := by
        have h : z.val < 2 ^ E * 2 := by simpa only [pow_succ] using ZMod.val_lt z
        omega
      rw [ZMod.val_natCast_of_lt hltE, Nat.sub_add_cancel hge, ZMod.natCast_zmod_val]
  rw [hunion, Finset.sum_union hdisj, hsum0, hsum1, Finset.sum_add_distrib]

private lemma odd_haar_martingale_add_w271
    (m R s : ℕ)
    (k : Fin m → ℕ)
    (c : (j : Fin m) → Fin (k j) → ℤ)
    (hc_odd : ∀ j i, Odd (c j i)) :
    (1 / (2 ^ m : ℝ)) * ∑ z ∈ oddCoset (R + m) R s,
      ∏ j : Fin m, ∏ i : Fin (k j),
        |Real.cos (Real.pi * (c j i : ℝ) * (z.val : ℝ) / (2 ^ (R + 1 + j.val) : ℝ))| ≤
    ∏ j : Fin m, (1 / Real.sqrt 2 : ℝ) ^ (min (k j) 2) := by
  induction m with
  | zero =>
    simp only [pow_zero, div_one, one_mul, Finset.univ_eq_empty, Finset.prod_empty,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (oddCoset R R s).card = 1 := by
      have : NeZero (2 ^ R) := ⟨by positivity⟩
      have hset : oddCoset R R s = {((s % 2 ^ R : ℕ) : ZMod (2 ^ R))} := by
        ext z; unfold oddCoset; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · intro h
          have h1 : z.val = s % 2 ^ R := by rwa [Nat.mod_eq_of_lt (ZMod.val_lt z)] at h
          exact ZMod.val_injective (2 ^ R) (by rw [h1, ZMod.val_natCast_of_lt (Nat.mod_lt s (by positivity))])
        · intro h; subst h; rw [ZMod.val_natCast_of_lt (Nat.mod_lt s (by positivity)), Nat.mod_mod]
      rw [hset, Finset.card_singleton]
    rw [Nat.add_zero, hcard]; norm_num
  | succ m ih =>
    have hE_eq : R + (m + 1) = (R + m) + 1 := by omega
    rw [hE_eq]
    rw [oddCoset_step_sum_w271 (R + m) R s (by omega)]
    have : NeZero (2 ^ (R + m)) := ⟨by positivity⟩
    have : NeZero (2 ^ (R + m + 1)) := ⟨by positivity⟩
    -- Peel off top scale `j = Fin.last m` (`2^(R + 1 + m) = 2^(R + m + 1)`).
    have hpeel : ∀ u ∈ oddCoset (R + m) R s,
        (∏ j : Fin (m + 1), ∏ i : Fin (k j),
          |Real.cos (Real.pi * (c j i : ℝ) * ((((u.val : ℕ) : ZMod (2 ^ (R + m + 1))).val : ℕ) : ℝ) /
            (2 ^ (R + 1 + j.val) : ℝ))|) +
        (∏ j : Fin (m + 1), ∏ i : Fin (k j),
          |Real.cos (Real.pi * (c j i : ℝ) * ((((u.val + 2 ^ (R + m) : ℕ) : ZMod (2 ^ (R + m + 1))).val : ℕ) : ℝ) /
            (2 ^ (R + 1 + j.val) : ℝ))|) ≤
        (2 * (1 / Real.sqrt 2 : ℝ) ^ (min (k (Fin.last m)) 2)) *
        (∏ j : Fin m, ∏ i : Fin (k j.castSucc),
          |Real.cos (Real.pi * (c j.castSucc i : ℝ) * (u.val : ℝ) / (2 ^ (R + 1 + j.val) : ℝ))|) := by
      intro u _
      have hu_lt : u.val < 2 ^ (R + m) := ZMod.val_lt u
      have hu_lt1 : u.val < 2 ^ (R + m + 1) := lt_trans hu_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
      have hu_add_lt : u.val + 2 ^ (R + m) < 2 ^ (R + m + 1) := by rw [pow_succ]; omega
      have hval0 : (((u.val : ℕ) : ZMod (2 ^ (R + m + 1))).val : ℝ) = (u.val : ℝ) := by
        rw [ZMod.val_natCast_of_lt hu_lt1]
      have hval1 : ((((u.val + 2 ^ (R + m) : ℕ) : ZMod (2 ^ (R + m + 1))).val : ℕ) : ℝ) =
          (u.val : ℝ) + (2 ^ (R + m) : ℝ) := by
        rw [ZMod.val_natCast_of_lt hu_add_lt]; push_cast; rfl
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp_rw [hval0, hval1]
      -- Lower scales `j : Fin m` are invariant under `u.val ↦ u.val + 2^(R + m)`!
      have hlower : ∀ j : Fin m, ∀ i : Fin (k j.castSucc),
          |Real.cos (Real.pi * (c j.castSucc i : ℝ) * ((u.val : ℝ) + (2 ^ (R + m) : ℝ)) /
            (2 ^ (R + 1 + j.castSucc.val) : ℝ))| =
          |Real.cos (Real.pi * (c j.castSucc i : ℝ) * (u.val : ℝ) / (2 ^ (R + 1 + j.val) : ℝ))| := by
        intro j i
        have hle : R + 1 + j.val ≤ R + m := by omega
        have hpow_split : (2 ^ (R + m) : ℝ) = (2 ^ (R + 1 + j.val) : ℝ) * (2 ^ (R + m - (R + 1 + j.val)) : ℝ) := by
          rw [← pow_add, Nat.add_sub_cancel' hle]
        have harg : Real.pi * (c j.castSucc i : ℝ) * ((u.val : ℝ) + (2 ^ (R + m) : ℝ)) /
              (2 ^ (R + 1 + j.castSucc.val) : ℝ) =
            Real.pi * (c j.castSucc i : ℝ) * (u.val : ℝ) / (2 ^ (R + 1 + j.val) : ℝ) +
              ((c j.castSucc i * (2 : ℤ) ^ (R + m - (R + 1 + j.val)) : ℤ) : ℝ) * Real.pi := by
          simp only [Fin.val_castSucc]
          rw [hpow_split]; push_cast
          have hne : (2 : ℝ) ^ (R + 1 + j.val) ≠ 0 := by positivity
          field_simp [hne]
        rw [harg, abs_cos_add_int_mul_pi_w271]
      -- Top scale `Fin.last m`: `u.val + 2^(R + m)` shifts angle by odd multiple of `π / 2`, turning `|cos|` into `|sin|`!
      have htop : ∀ i : Fin (k (Fin.last m)),
          |Real.cos (Real.pi * (c (Fin.last m) i : ℝ) * ((u.val : ℝ) + (2 ^ (R + m) : ℝ)) /
            (2 ^ (R + 1 + (Fin.last m).val) : ℝ))| =
          |Real.sin (Real.pi * (c (Fin.last m) i : ℝ) * (u.val : ℝ) / (2 ^ (R + 1 + m) : ℝ))| := by
        intro i
        have harg : Real.pi * (c (Fin.last m) i : ℝ) * ((u.val : ℝ) + (2 ^ (R + m) : ℝ)) /
              (2 ^ (R + 1 + (Fin.last m).val) : ℝ) =
            Real.pi * (c (Fin.last m) i : ℝ) * (u.val : ℝ) / (2 ^ (R + 1 + m) : ℝ) +
              (c (Fin.last m) i : ℝ) * Real.pi / 2 := by
          simp only [Fin.val_last]
          have hpow : (2 : ℝ) ^ (R + 1 + m) = 2 * (2 : ℝ) ^ (R + m) := by
            rw [show R + 1 + m = (R + m) + 1 by omega, pow_succ']
          rw [hpow]
          have hne : (2 : ℝ) ^ (R + m) ≠ 0 := by positivity
          field_simp [hne]
        rw [harg, abs_cos_add_odd_half_pi_w271 _ _ (hc_odd (Fin.last m) i)]
      have hlower_prod :
          (∏ j : Fin m, ∏ i : Fin (k j.castSucc),
            |Real.cos (Real.pi * (c j.castSucc i : ℝ) * ((u.val : ℝ) + (2 ^ (R + m) : ℝ)) /
              (2 ^ (R + 1 + j.castSucc.val) : ℝ))|) =
          (∏ j : Fin m, ∏ i : Fin (k j.castSucc),
            |Real.cos (Real.pi * (c j.castSucc i : ℝ) * (u.val : ℝ) / (2 ^ (R + 1 + j.val) : ℝ))|) :=
        Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => hlower j i
      rw [hlower_prod]
      have htop_prod :
          (∏ i : Fin (k (Fin.last m)),
            |Real.cos (Real.pi * (c (Fin.last m) i : ℝ) * ((u.val : ℝ) + (2 ^ (R + m) : ℝ)) /
              (2 ^ (R + 1 + (Fin.last m).val) : ℝ))|) =
          (∏ i : Fin (k (Fin.last m)),
            |Real.sin (Real.pi * (c (Fin.last m) i : ℝ) * (u.val : ℝ) / (2 ^ (R + 1 + m) : ℝ))|) :=
        Finset.prod_congr rfl fun i _ => htop i
      rw [htop_prod]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← mul_add]
      have havg := bit_avg_abs_cos_prod_le_w271
        (fun i : Fin (k (Fin.last m)) =>
          Real.pi * (c (Fin.last m) i : ℝ) * (u.val : ℝ) / (2 ^ (R + 1 + m) : ℝ))
      have hnn : 0 ≤ ∏ j : Fin m, ∏ i : Fin (k j.castSucc),
          |Real.cos (Real.pi * (c j.castSucc i : ℝ) * (u.val : ℝ) / (2 ^ (R + 1 + j.val) : ℝ))| :=
        Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _
      have htop_le : (∏ i : Fin (k (Fin.last m)),
            |Real.cos (Real.pi * (c (Fin.last m) i : ℝ) * (u.val : ℝ) / (2 ^ (R + 1 + m) : ℝ))|) +
          (∏ i : Fin (k (Fin.last m)),
            |Real.sin (Real.pi * (c (Fin.last m) i : ℝ) * (u.val : ℝ) / (2 ^ (R + 1 + m) : ℝ))|) ≤
          2 * (1 / Real.sqrt 2 : ℝ) ^ (min (k (Fin.last m)) 2) := by linarith
      calc _ ≤ (∏ j : Fin m, ∏ i : Fin (k j.castSucc),
              |Real.cos (Real.pi * (c j.castSucc i : ℝ) * (u.val : ℝ) / (2 ^ (R + 1 + j.val) : ℝ))|) *
            (2 * (1 / Real.sqrt 2 : ℝ) ^ (min (k (Fin.last m)) 2)) :=
            mul_le_mul_of_nonneg_left htop_le hnn
        _ = _ := by ring
    have hih := ih (fun j => k j.castSucc) (fun j i => c j.castSucc i) (fun j i => hc_odd j.castSucc i)
    rw [Fin.prod_univ_castSucc]
    calc (1 / (2 ^ (m + 1) : ℝ)) * ∑ u ∈ oddCoset (R + m) R s, _
        ≤ (1 / (2 ^ (m + 1) : ℝ)) * ∑ u ∈ oddCoset (R + m) R s,
            ((2 * (1 / Real.sqrt 2 : ℝ) ^ (min (k (Fin.last m)) 2)) *
              (∏ j : Fin m, ∏ i : Fin (k j.castSucc),
                |Real.cos (Real.pi * (c j.castSucc i : ℝ) * (u.val : ℝ) / (2 ^ (R + 1 + j.val) : ℝ))|)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpeel) (by positivity)
      _ = ((1 / (2 ^ m : ℝ)) * ∑ u ∈ oddCoset (R + m) R s,
            ∏ j : Fin m, ∏ i : Fin (k j.castSucc),
              |Real.cos (Real.pi * (c j.castSucc i : ℝ) * (u.val : ℝ) / (2 ^ (R + 1 + j.val) : ℝ))|) *
            (1 / Real.sqrt 2 : ℝ) ^ (min (k (Fin.last m)) 2) := by
          rw [← Finset.mul_sum, pow_succ]; ring
      _ ≤ (∏ j : Fin m, (1 / Real.sqrt 2 : ℝ) ^ (min (k j.castSucc) 2)) *
            (1 / Real.sqrt 2 : ℝ) ^ (min (k (Fin.last m)) 2) :=
          mul_le_mul_of_nonneg_right hih (by positivity)

/-- **Pillar 1, Theorem 1 (`theorem_bit_by_bit_cs_odd_haar_martingale`).**
Bit-by-Bit Cauchy–Schwarz Odd-Haar Martingale (Wave 270D Lemma 1.1): for EVERY `R ≤ E`, `s : ℕ`,
arbitrary multiplicities `k : Fin (E - R) → ℕ` (at dyadic scales `n = R + 1, ..., E`), and
ARBITRARY odd multipliers `c : (j : Fin (E - R)) → Fin (k j) → ℤ` (ZERO same-`t` matching,
ZERO collision restriction!):
`(1 / 2^(E - R)) * ∑_{z ∈ oddCoset E R s} ∏_{j, i} |cos(π c_{j, i} z / 2^{R + 1 + j})| ≤ ∏_j (1 / √2)^(min (k j) 2)`! -/
theorem theorem_bit_by_bit_cs_odd_haar_martingale
    (E R s : ℕ) (hRE : R ≤ E)
    (k : Fin (E - R) → ℕ)
    (c : (j : Fin (E - R)) → Fin (k j) → ℤ)
    (hc_odd : ∀ j i, Odd (c j i)) :
    (1 / (2 ^ (E - R) : ℝ)) * ∑ z ∈ oddCoset E R s,
      ∏ j : Fin (E - R), ∏ i : Fin (k j),
        |Real.cos (Real.pi * (c j i : ℝ) * (z.val : ℝ) / (2 ^ (R + 1 + j.val) : ℝ))| ≤
    ∏ j : Fin (E - R), (1 / Real.sqrt 2 : ℝ) ^ (min (k j) 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hRE
  have hm : R + m - R = m := Nat.add_sub_cancel_left R m
  let e : Fin m ≃ Fin (R + m - R) := finCongr hm.symm
  have hmain := odd_haar_martingale_add_w271 m R s (fun j => k (e j)) (fun j i => c (e j) i)
    (fun j i => hc_odd (e j) i)
  have h1 : (1 / (2 ^ (R + m - R) : ℝ)) * ∑ z ∈ oddCoset (R + m) R s,
        ∏ j : Fin (R + m - R), ∏ i : Fin (k j),
          |Real.cos (Real.pi * (c j i : ℝ) * (z.val : ℝ) / (2 ^ (R + 1 + j.val) : ℝ))| =
      (1 / (2 ^ m : ℝ)) * ∑ z ∈ oddCoset (R + m) R s,
        ∏ j : Fin m, ∏ i : Fin (k (e j)),
          |Real.cos (Real.pi * (c (e j) i : ℝ) * (z.val : ℝ) / (2 ^ (R + 1 + j.val) : ℝ))| :=
    congrArg₂ (· * ·) (by rw [hm]) (Finset.sum_congr rfl fun z _ =>
      (Fintype.prod_equiv e _ _ (fun j => by simp [e])).symm)
  have h2 : ∏ j : Fin (R + m - R), (1 / Real.sqrt 2 : ℝ) ^ (min (k j) 2) =
      ∏ j : Fin m, (1 / Real.sqrt 2 : ℝ) ^ (min (k (e j)) 2) := by
    symm; exact Fintype.prod_equiv e _ _ (fun j => rfl)
  rw [h1, h2]; exact hmain

/-! ### Part 1B: Stopping-Time Doob `h`-Transform Sandwich & 9-Bit Ballot-Safe Window (Theorem 2) -/

private lemma theta_p_q_brackets_w271 :
    (3 / 2 : ℝ) < θ_c ∧ θ_c < 8 / 5 ∧
    (5 / 8 : ℝ) < p_c ∧ p_c < 2 / 3 ∧
    (1 / 3 : ℝ) < q_c ∧ q_c < 3 / 8 ∧
    p_c * θ_c = 1 ∧ p_c + q_c = 1 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hth_lo : (3 / 2 : ℝ) < θ_c := by
    unfold θ_c; rw [div_lt_div_iff₀ (by norm_num) hlog2_pos]
    have h1 := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ))
    rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1; linarith
  have hth_hi : θ_c < 8 / 5 := by
    unfold θ_c; rw [div_lt_div_iff₀ hlog2_pos (by norm_num)]
    have h1 := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ (5 : ℕ) < (2 : ℝ) ^ (8 : ℕ))
    rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1; linarith
  have hpth : p_c * θ_c = 1 := by
    unfold p_c θ_c; field_simp [hlog2_pos.ne', hlog3_pos.ne']
  have hpq : p_c + q_c = 1 := by unfold q_c; ring
  have hp_lo : (5 / 8 : ℝ) < p_c := by nlinarith
  have hp_hi : p_c < 2 / 3 := by nlinarith
  exact ⟨hth_lo, hth_hi, hp_lo, hp_hi, by linarith, by linarith, hpth, hpq⟩

/-- Exact finite-horizon / stopping-time Doob `h`-transform `doobG rem postB par x`:
for the critical Bernoulli(`p_c`) walk `H(t + 1) = H(t) + 1 - Z_t * θ_c` killed at `H ≤ 0`,
with linear harmonic function `h(x) = x + 1`. -/
noncomputable def doobG : ℕ → Bool → Bool → ℝ → ℝ
  | 0, _, _, x => if 0 < x then x + 1 else 0
  | rem + 1, postB, par, x =>
    if 0 < x then
      q_c * doobG rem postB par (x + 1) +
      p_c * (if postB = true ∧ par = false then
               if 0 < x + 1 - θ_c then (x + 1 - θ_c) + 1 else 0
             else doobG rem postB (!par) (x + 1 - θ_c))
    else 0

/-- Uniform 9-bit ballot-safe window probability `ρ_9 = 2 * p_c^3 * q_c^6`. -/
noncomputable def rho9 : ℝ := 2 * p_c ^ 3 * q_c ^ 6

private lemma rho9_bounds_w271 : (1 / 2000 : ℝ) < rho9 ∧ rho9 < 1 / 2 := by
  obtain ⟨_, _, hp_lo, hp_hi, hq_lo, hq_hi, _, _⟩ := theta_p_q_brackets_w271
  unfold rho9
  have hp3_lo : (5 / 8 : ℝ) ^ 3 < p_c ^ 3 := pow_lt_pow_left₀ hp_lo (by norm_num) (by norm_num)
  have hq6_lo : (1 / 3 : ℝ) ^ 6 < q_c ^ 6 := pow_lt_pow_left₀ hq_lo (by norm_num) (by norm_num)
  have hp3_hi : p_c ^ 3 < (2 / 3 : ℝ) ^ 3 := pow_lt_pow_left₀ hp_hi (by linarith) (by norm_num)
  have hq6_hi : q_c ^ 6 < (3 / 8 : ℝ) ^ 6 := pow_lt_pow_left₀ hq_hi (by linarith) (by norm_num)
  constructor
  · have hprod : (5 / 8 : ℝ) ^ 3 * (1 / 3 : ℝ) ^ 6 < p_c ^ 3 * q_c ^ 6 :=
      mul_lt_mul'' hp3_lo hq6_lo (by positivity) (by positivity)
    linarith
  · have hprod : p_c ^ 3 * q_c ^ 6 < (2 / 3 : ℝ) ^ 3 * (3 / 8 : ℝ) ^ 6 :=
      mul_lt_mul'' hp3_hi hq6_hi (by positivity) (by positivity)
    linarith

private lemma doobG_nonneg_w271 (rem : ℕ) (postB par : Bool) (x : ℝ) : 0 ≤ doobG rem postB par x := by
  obtain ⟨_, _, hp_lo, _, hq_lo, _, _, _⟩ := theta_p_q_brackets_w271
  induction rem generalizing par x with
  | zero => unfold doobG; split_ifs with h <;> linarith
  | succ rem ih =>
    unfold doobG; split_ifs with h1 h2 h3
    · exact add_nonneg (mul_nonneg (by linarith) (ih _ _)) (mul_nonneg (by linarith) (by linarith))
    · exact add_nonneg (mul_nonneg (by linarith) (ih _ _)) (by simp)
    · exact add_nonneg (mul_nonneg (by linarith) (ih _ _)) (mul_nonneg (by linarith) (ih _ _))
    · exact le_rfl

private lemma doobG_zero_of_nonpos_w271 (rem : ℕ) (postB par : Bool) {x : ℝ} (hx : x ≤ 0) :
    doobG rem postB par x = 0 := by
  cases rem <;> simp [doobG, not_lt.mpr hx]

/-- **Pillar 1, Theorem 2 (`theorem_doob_h_transform_ballot_sandwich`).**
Exact two-sided optional-stopping Doob `h`-transform sandwich and uniform 9-bit ballot-safe window
(Wave 270D Lemma 1.2):
1. For EVERY `rem : ℕ`, `postB par : Bool`, and EVERY `x > 0`:
   `x < doobG rem postB par x ∧ doobG rem postB par x ≤ x + 1`.
2. For EVERY `rem : ℕ`, `par : Bool`, and EVERY `x > 0`: the 9-bit ballot-safe window
   (`00000` + `{1101, 1011}` for `par = false` with `ΔH = 9 - 3 θ_c > 1`;
    `00001` + `{1101, 1011}` for `par = true` with `ΔH = 9 - 4 θ_c > 1`)
   stays strictly positive at every step and has Doob `h`-transformed conditional probability
   strictly greater than `rho9 = 2 * p_c^3 * q_c^6`! -/
theorem theorem_doob_h_transform_ballot_sandwich :
    (∀ (rem : ℕ) (postB par : Bool) (x : ℝ), 0 < x →
      x < doobG rem postB par x ∧ doobG rem postB par x ≤ x + 1) ∧
    (∀ (rem : ℕ) (par : Bool) (x : ℝ), 0 < x →
      let ΔH : ℝ := if par = false then 9 - 3 * θ_c else 9 - 4 * θ_c
      let pWin : ℝ := if par = false then 2 * p_c ^ 3 * q_c ^ 6 else 2 * p_c ^ 4 * q_c ^ 5
      1 < ΔH ∧ rho9 < pWin * doobG rem false true (x + ΔH) / doobG (rem + 9) false par x) := by
  obtain ⟨hth_lo, hth_hi, hp_lo, hp_hi, hq_lo, hq_hi, hpth, hpq⟩ := theta_p_q_brackets_w271
  have hsand : ∀ (rem : ℕ) (postB par : Bool) (x : ℝ), 0 < x →
      x < doobG rem postB par x ∧ doobG rem postB par x ≤ x + 1 := by
    intro rem postB
    induction rem with
    | zero => intro par x hx; simp [doobG, hx]
    | succ rem ih =>
      intro par x hx
      unfold doobG; rw [ite_eq_left hx]
      have ⟨hlo1, hhi1⟩ := ih par (x + 1) (by linarith)
      by_cases hy : 0 < x + 1 - θ_c
      · have hbranch : x + 1 - θ_c < (if postB = true ∧ par = false then
            if 0 < x + 1 - θ_c then (x + 1 - θ_c) + 1 else 0
          else doobG rem postB (!par) (x + 1 - θ_c)) ∧
          (if postB = true ∧ par = false then
            if 0 < x + 1 - θ_c then (x + 1 - θ_c) + 1 else 0
          else doobG rem postB (!par) (x + 1 - θ_c)) ≤ (x + 1 - θ_c) + 1 := by
          split_ifs with hstop
          · constructor <;> linarith
          · exact ih (!par) (x + 1 - θ_c) hy
        constructor
        · have h1 : q_c * (x + 1) + p_c * (x + 1 - θ_c) = x := by linear_combination (x + 1) * hpq - hpth
          nlinarith
        · have h2 : q_c * (x + 2) + p_c * (x + 2 - θ_c) = x + 1 := by linear_combination (x + 2) * hpq - hpth
          nlinarith
      · have hy_le : x + 1 - θ_c ≤ 0 := not_lt.mp hy
        have hbranch0 : (if postB = true ∧ par = false then
            if 0 < x + 1 - θ_c then (x + 1 - θ_c) + 1 else 0
          else doobG rem postB (!par) (x + 1 - θ_c)) = 0 := by
          split_ifs
          · rfl
          · exact doobG_zero_of_nonpos_w271 rem postB (!par) hy_le
        rw [hbranch0, mul_zero, add_zero]
        constructor
        · have hpx : p_c * (x + 1) ≤ 1 := by nlinarith
          have hqx : x ≤ q_c * (x + 1) := by nlinarith
          nlinarith
        · have h2 : q_c * (x + 2) + p_c * (x + 2 - θ_c) = x + 1 := by linear_combination (x + 2) * hpq - hpth
          have hpos2 : 0 < x + 2 - θ_c := by linarith
          nlinarith
  refine ⟨hsand, ?_⟩
  intro rem par x hx ΔH pWin
  have hΔH_gt1 : 1 < ΔH := by dsimp [ΔH]; split_ifs <;> linarith
  have hpWin_ge : rho9 ≤ pWin := by
    dsimp only [pWin, rho9]; split_ifs
    · exact le_rfl
    · have hp_gt_q : q_c < p_c := by linarith
      have : 2 * p_c ^ 3 * q_c ^ 5 * q_c ≤ 2 * p_c ^ 3 * q_c ^ 5 * p_c :=
        mul_le_mul_of_nonneg_left hp_gt_q.le (by positivity)
      linarith [show 2 * p_c ^ 3 * q_c ^ 5 * q_c = 2 * p_c ^ 3 * q_c ^ 6 by ring,
        show 2 * p_c ^ 3 * q_c ^ 5 * p_c = 2 * p_c ^ 4 * q_c ^ 5 by ring]
  have ⟨hlo_num, _⟩ := hsand rem false true (x + ΔH) (by linarith)
  have ⟨hlo_den, hhi_den⟩ := hsand (rem + 9) false par x hx
  have hratio_gt1 : 1 < doobG rem false true (x + ΔH) / doobG (rem + 9) false par x := by
    rw [one_lt_div (by linarith)]; linarith
  have hrho_pos : 0 < rho9 := lt_trans (by norm_num) rho9_bounds_w271.1
  refine ⟨hΔH_gt1, ?_⟩
  rw [mul_div_assoc]
  calc rho9 = rho9 * 1 := (mul_one _).symm
    _ < rho9 * (doobG rem false true (x + ΔH) / doobG (rem + 9) false par x) :=
        mul_lt_mul_of_pos_left hratio_gt1 hrho_pos
    _ ≤ pWin * (doobG rem false true (x + ΔH) / doobG (rem + 9) false par x) :=
        mul_le_mul_of_nonneg_right hpWin_ge (by positivity)

/-! ### Part 1C: 9-Fold AM-GM & End-to-End Unconditional `poly(ln H)` Collapse on `Wave269.TV_R_E1L` (Theorem 3) -/

/-- Exact 9-fold AM-GM inequality (zero Hölder, zero measure theory):
`∏_{a : Fin 9} X a ≤ (1 / 9) * ∑_{a : Fin 9} (X a)^9`. -/
private lemma nine_fold_amgm_w271 (X : Fin 9 → ℝ) (hX : ∀ a, 0 ≤ X a) :
    ∏ a : Fin 9, X a ≤ (1 / 9 : ℝ) * ∑ a : Fin 9, (X a) ^ 9 := by
  have hgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin 9))
    (fun _ => (1 / 9 : ℝ)) (fun a => (X a) ^ 9)
    (fun _ _ => by norm_num) (by simp) (fun a _ => pow_nonneg (hX a) 9)
  have hlhs : ∏ a : Fin 9, ((X a) ^ 9) ^ ((1 : ℝ) / 9) = ∏ a : Fin 9, X a := by
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hX a)]
    norm_num
  rw [hlhs, ← Finset.mul_sum] at hgm
  exact hgm

/-! #### Exact Finite-Bit Doob `h`-Transform & Self-Non-Overlapping 9-Bit Window Engine -/

/-- Parity-free fixed-horizon Doob `h`-transform `doobH rem x := doobG rem false false x`. -/
private noncomputable def doobH (rem : ℕ) (x : ℝ) : ℝ := doobG rem false false x

/-- Survival predicate for a reversed `B`-bit prefix `b : Fin B → Bool` starting at height `x`. -/
private noncomputable def prefHeight {B : ℕ} (x : ℝ) (b : Fin B → Bool) (s : ℕ) : ℝ :=
  x + (s : ℝ) - ((Finset.univ.filter (fun i : Fin B => i.val < s ∧ b i = true)).card : ℝ) * θ_c

private lemma doobG_false_eq_doobH_w271 (rem : ℕ) (par : Bool) (x : ℝ) :
    doobG rem false par x = doobH rem x := by
  induction rem generalizing par x with
  | zero => unfold doobH doobG; rfl
  | succ rem ih =>
    unfold doobH doobG
    by_cases hx : 0 < x
    · simp only [hx, ↓reduceIte, Bool.false_eq_true, false_and]
      rw [ih par (x + 1), ih (!par) (x + 1 - θ_c), ih false (x + 1), ih (!false) (x + 1 - θ_c)]
    · simp only [hx, ↓reduceIte]

private def prefSurv {B : ℕ} (x : ℝ) (b : Fin B → Bool) : Prop :=
  ∀ s ≤ B, 0 < prefHeight x b s

/-- Exact Bernoulli(`p_c`) probability weight of a `B`-bit string `b : Fin B → Bool`. -/
private noncomputable def bitProb {B : ℕ} (b : Fin B → Bool) : ℝ :=
  ∏ i : Fin B, if b i = true then p_c else q_c

private lemma bitProb_nonneg_w271 {B : ℕ} (b : Fin B → Bool) : 0 ≤ bitProb b := by
  obtain ⟨_, _, hp_lo, _, hq_lo, _, _, _⟩ := theta_p_q_brackets_w271
  exact Finset.prod_nonneg fun i _ => by split_ifs <;> linarith

/-- Exact self-non-overlapping 9-bit active window at position `y` (`5 ≤ y` and `y + 3 < B`):
`b[y-5 .. y-1] = (0,0,0,0,0)`, `b[y] = 1`, `{b[y+1], b[y+2]} = {1, 0}`, `b[y+3] = 1`. -/
private def isActiveWin9 {B : ℕ} (b : Fin B → Bool) (y : ℕ) : Prop :=
  ∃ (h1 : 5 ≤ y) (h2 : y + 3 < B),
    b ⟨y - 5, by omega⟩ = false ∧ b ⟨y - 4, by omega⟩ = false ∧
    b ⟨y - 3, by omega⟩ = false ∧ b ⟨y - 2, by omega⟩ = false ∧
    b ⟨y - 1, by omega⟩ = false ∧ b ⟨y, by omega⟩ = true ∧
    b ⟨y + 1, by omega⟩ ≠ b ⟨y + 2, by omega⟩ ∧
    b ⟨y + 3, by omega⟩ = true

/-- **Bifix-free self-non-overlapping property:** any two active 9-bit windows on the same string
have pairwise distance `≥ 9`! -/
private lemma isActiveWin9_disjoint_w271 {B : ℕ} (b : Fin B → Bool) (y₁ y₂ : ℕ)
    (h1 : isActiveWin9 b y₁) (h2 : isActiveWin9 b y₂) (hne : y₁ ≠ y₂) :
    y₁ + 9 ≤ y₂ ∨ y₂ + 9 ≤ y₁ := by
  -- Helper: if `y₁ < y₂` and both active, then `y₁ + 9 ≤ y₂`.
  have hord : ∀ a c : ℕ, a < c → isActiveWin9 b a → isActiveWin9 b c → a + 9 ≤ c := by
    intro a c hac ⟨ha1, ha2, _, _, _, _, _, ha_y, _, ha_y3⟩ ⟨hc1, hc2, hc0, hc1', hc2', hc3', hc4', _, _, _⟩
    by_contra hlt
    have hd : c - a ≤ 8 := by omega
    -- Either `a ∈ [c - 5, c - 1]` (if `1 ≤ c - a ≤ 5`) or `a + 3 ∈ [c - 5, c - 1]` (if `6 ≤ c - a ≤ 8`)!
    have hcontra : ∀ (idx : ℕ) (hidx : idx < B),
        (idx = c - 5 ∨ idx = c - 4 ∨ idx = c - 3 ∨ idx = c - 2 ∨ idx = c - 1) →
        b ⟨idx, hidx⟩ = true → False := by
      intro idx hidx hor htrue
      rcases hor with rfl | rfl | rfl | rfl | rfl
      · rw [hc0] at htrue; cases htrue
      · rw [hc1'] at htrue; cases htrue
      · rw [hc2'] at htrue; cases htrue
      · rw [hc3'] at htrue; cases htrue
      · rw [hc4'] at htrue; cases htrue
    by_cases h5 : c - a ≤ 5
    · exact hcontra a (by omega) (by omega) ha_y
    · exact hcontra (a + 3) (by omega) (by omega) ha_y3
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left; exact hord y₁ y₂ hlt h1 h2
  · right; exact hord y₂ y₁ hgt h2 h1

/-- Exact Doob `h`-transform representation as a finite sum over `Fin B → Bool`:
`doobH B x = ∑ b : Fin B → Bool, if prefSurv x b then bitProb b * (prefHeight x b B + 1) else 0`! -/
private lemma doobH_eq_sum_w271 (B : ℕ) (x : ℝ) :
    doobH B x = ∑ b : Fin B → Bool,
      if prefSurv x b then bitProb b * (prefHeight x b B + 1) else 0 := by
  induction B generalizing x with
  | zero =>
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext b; simp [funext_iff]
    rw [huniv, Finset.sum_singleton]
    have hsurv : prefSurv x (Fin.elim0 : Fin 0 → Bool) ↔ 0 < x := by
      unfold prefSurv prefHeight; simp
    unfold doobH doobG bitProb prefHeight
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Finset.filter_empty,
      Finset.card_empty, Nat.cast_zero, zero_mul, add_zero, sub_zero]
    by_cases hx : 0 < x
    · rw [ite_eq_left hx, ite_eq_left (hsurv.mpr hx)]
    · rw [ite_eq_right hx, ite_eq_right (fun h => hx (hsurv.mp h))]
  | succ B ih =>
    -- Split `Fin (B + 1) → Bool` by the first bit `b 0 ∈ {false, true}`!
    have hsplit_sum : ∀ F : (Fin (B + 1) → Bool) → ℝ,
        ∑ b : Fin (B + 1) → Bool, F b =
          (∑ b' : Fin B → Bool, F (Fin.cons false b')) +
          (∑ b' : Fin B → Bool, F (Fin.cons true b')) := by
      intro F
      have hη : ∀ b : Fin (B + 1) → Bool,
          Fin.cons (α := fun _ => Bool) (b 0) (fun i => b i.succ) = b := fun b => by
        ext i; cases i using Fin.cases with
        | zero => rfl
        | succ j => rfl
      let eCons : (Fin (B + 1) → Bool) ≃ Bool × (Fin B → Bool) :=
        { toFun := fun b => (b 0, fun i => b i.succ)
          invFun := fun p => Fin.cons (α := fun _ => Bool) p.1 p.2
          left_inv := hη
          right_inv := fun p => by ext <;> simp }
      have hbi : ∑ b : Fin (B + 1) → Bool, F b =
          ∑ p : Bool × (Fin B → Bool), F (Fin.cons (α := fun _ => Bool) p.1 p.2) :=
        Fintype.sum_equiv eCons F (fun p => F (Fin.cons (α := fun _ => Bool) p.1 p.2))
          (fun b => congrArg F (hη b).symm)
      rw [hbi, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    rw [hsplit_sum]
    -- Helper relating `prefHeight` and `prefSurv` of `Fin.cons bit b'` to `b'`.
    have hheight_cons : ∀ (bit : Bool) (b' : Fin B → Bool) (s : ℕ),
        prefHeight x (Fin.cons (α := fun _ => Bool) bit b') (s + 1) =
          prefHeight (x + 1 - if bit = true then θ_c else 0) b' s := by
      intro bit b' s
      unfold prefHeight
      have hcard : (Finset.univ.filter (fun i : Fin (B + 1) =>
            i.val < s + 1 ∧ Fin.cons (α := fun _ => Bool) bit b' i = true)).card =
          (if bit = true then 1 else 0) +
          (Finset.univ.filter (fun i : Fin B => i.val < s ∧ b' i = true)).card := by
        have hsum1 : (Finset.univ.filter (fun i : Fin (B + 1) =>
              i.val < s + 1 ∧ Fin.cons (α := fun _ => Bool) bit b' i = true)).card =
            ∑ i : Fin (B + 1), if i.val < s + 1 ∧ Fin.cons (α := fun _ => Bool) bit b' i = true then 1 else 0 := by
          rw [Finset.sum_boole, Nat.cast_id]
        have hsum2 : (Finset.univ.filter (fun i : Fin B => i.val < s ∧ b' i = true)).card =
            ∑ i : Fin B, if i.val < s ∧ b' i = true then 1 else 0 := by
          rw [Finset.sum_boole, Nat.cast_id]
        rw [hsum1, hsum2, Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.succ_pos, true_and, Fin.cons_zero, Fin.val_succ,
          Nat.add_lt_add_iff_right, Fin.cons_succ]
      rw [hcard]; push_cast; split_ifs <;> ring
    have hsurv_cons : ∀ (bit : Bool) (b' : Fin B → Bool),
        prefSurv x (Fin.cons bit b') ↔
          (0 < x ∧ prefSurv (x + 1 - if bit = true then θ_c else 0) b') := by
      intro bit b'; unfold prefSurv; constructor
      · intro h
        refine ⟨by simpa [prefHeight] using h 0 (Nat.zero_le _), fun s hs => ?_⟩
        rw [← hheight_cons bit b' s]; exact h (s + 1) (by omega)
      · rintro ⟨hx, h'⟩ s hs
        cases s with
        | zero => simpa [prefHeight] using hx
        | succ s => rw [hheight_cons bit b' s]; exact h' s (by omega)
    have hprob_cons : ∀ (bit : Bool) (b' : Fin B → Bool),
        bitProb (Fin.cons bit b') = (if bit = true then p_c else q_c) * bitProb b' := by
      intro bit b'; unfold bitProb; rw [Fin.prod_univ_succ]; simp
    unfold doobH doobG
    by_cases hx : 0 < x
    · rw [ite_eq_left hx]
      have hf : ∑ b' : Fin B → Bool, (if prefSurv x (Fin.cons false b') then
            bitProb (Fin.cons false b') * (prefHeight x (Fin.cons false b') (B + 1) + 1) else 0) =
          q_c * doobH B (x + 1) := by
        rw [ih (x + 1), Finset.mul_sum]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [hsurv_cons false b', hprob_cons false b', hheight_cons false b' B]
        simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, hx, true_and]
        split_ifs <;> ring
      have ht : ∑ b' : Fin B → Bool, (if prefSurv x (Fin.cons true b') then
            bitProb (Fin.cons true b') * (prefHeight x (Fin.cons true b') (B + 1) + 1) else 0) =
          p_c * doobH B (x + 1 - θ_c) := by
        rw [ih (x + 1 - θ_c), Finset.mul_sum]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [hsurv_cons true b', hprob_cons true b', hheight_cons true b' B]
        simp only [↓reduceIte, hx, true_and]
        split_ifs <;> ring
      rw [hf, ht]
      simp only [Bool.false_eq_true, false_and, ↓reduceIte, doobG_false_eq_doobH_w271]
    · rw [ite_eq_right hx]
      have hz0 : ∀ (bit : Bool) (b' : Fin B → Bool), ¬ prefSurv x (Fin.cons bit b') := by
        intro bit b' h; exact hx ((hsurv_cons bit b').mp h).1
      simp [hz0]

/-- Key induction step for disjoint 9-bit windows: given ANY finite list of positions `ys` with
strictly increasing gaps `≥ 9` (`y₁ + 9 ≤ y₂`) and all `5 ≤ y`, `y + 3 < B`, and `p ≥ 1`
independent Doob `h`-transformed `B`-bit walks `b : Fin p → Fin B → Bool`, the `9`-th power
missed-window exponential moment satisfies:
`∑_{b : Fin p → (Fin B → Bool)} (∏ r, doobW x (b r)) * ∏_{y ∈ ys} 2^(9 * U_y(b)) ≤ (doobH B x)^p * (1 + 511 * q_9(p))^(ys.length)`! -/
private noncomputable def doobW {B : ℕ} (x : ℝ) (b : Fin B → Bool) : ℝ :=
  if prefSurv x b then bitProb b * (prefHeight x b B + 1) else 0

private lemma doobW_nonneg_w271 {B : ℕ} (x : ℝ) (b : Fin B → Bool) : 0 ≤ doobW x b := by
  unfold doobW; split_ifs with h
  · have hB := h B le_rfl
    exact mul_nonneg (bitProb_nonneg_w271 b) (by linarith)
  · exact le_rfl

private noncomputable def q9Fail (p : ℕ) : ℝ :=
  (1 - rho9) ^ p + (p : ℝ) * rho9 * (1 - rho9) ^ (p - 1)

private lemma single_window_doob_lower_w271 {B : ℕ} (x : ℝ) (y : ℕ) (hy1 : 5 ≤ y) (hy2 : y + 3 < B)
    (b_pre : Fin (y - 5) → Bool)
    (hpre_surv : ∀ s ≤ y - 5, 0 < prefHeight x b_pre s) :
    -- Sum of `doobW x b` over all extensions `b` of `b_pre` that hit `isActiveWin9 b y`
    -- is `≥ rho9` times the sum of `doobW x b` over ALL extensions `b` of `b_pre`!
    rho9 * (∑ b ∈ Finset.univ.filter (fun b : Fin B → Bool => ∀ i : Fin (y - 5), b ⟨i.val, by omega⟩ = b_pre i),
        doobW x b) ≤
      ∑ b ∈ Finset.univ.filter (fun b : Fin B → Bool =>
          (∀ i : Fin (y - 5), b ⟨i.val, by omega⟩ = b_pre i) ∧ isActiveWin9 b y),
        doobW x b := by
  let k := y - 5
  set rem := B - k
  have hBk : k + rem = B := by omega
  have hrem9 : 9 ≤ rem := by omega
  set x_k := prefHeight x b_pre k
  have hxk_pos : 0 < x_k := hpre_surv k le_rfl
  -- Bijection between extensions of `b_pre` and `Fin rem → Bool`.
  let glue : (Fin rem → Bool) → (Fin B → Bool) := fun s i =>
    if h : i.val < k then b_pre ⟨i.val, h⟩ else s ⟨i.val - k, by omega⟩
  have hglue_height : ∀ (s : Fin rem → Bool) (t : ℕ), t ≤ rem →
      prefHeight x (glue s) (k + t) = prefHeight x_k s t := by
    intro s t ht
    unfold prefHeight
    have hcard : (Finset.univ.filter (fun i : Fin B => i.val < k + t ∧ glue s i = true)).card =
        (Finset.univ.filter (fun i : Fin k => i.val < k ∧ b_pre i = true)).card +
        (Finset.univ.filter (fun j : Fin rem => j.val < t ∧ s j = true)).card := by
      have h1 : (Finset.univ.filter (fun i : Fin B => i.val < k + t ∧ glue s i = true)).card =
          ∑ i : Fin B, if i.val < k + t ∧ glue s i = true then 1 else 0 := by
        rw [Finset.sum_boole, Nat.cast_id]
      have h2 : (Finset.univ.filter (fun i : Fin k => i.val < k ∧ b_pre i = true)).card =
          ∑ i : Fin k, if i.val < k ∧ b_pre i = true then 1 else 0 := by
        rw [Finset.sum_boole, Nat.cast_id]
      have h3 : (Finset.univ.filter (fun j : Fin rem => j.val < t ∧ s j = true)).card =
          ∑ j : Fin rem, if j.val < t ∧ s j = true then 1 else 0 := by
        rw [Finset.sum_boole, Nat.cast_id]
      rw [h1, h2, h3]
      have heqB : B = k + rem := hBk.symm
      have hsum_add := Fin.sum_univ_add (a := k) (b := rem)
        (fun i : Fin (k + rem) =>
          if (Fin.cast heqB.symm i).val < k + t ∧ glue s (Fin.cast heqB.symm i) = true then 1 else 0)
      have hsum_eq := Fintype.sum_equiv (finCongr heqB.symm)
        (fun i : Fin (k + rem) =>
          if (Fin.cast heqB.symm i).val < k + t ∧ glue s (Fin.cast heqB.symm i) = true then 1 else 0)
        (fun i : Fin B => if i.val < k + t ∧ glue s i = true then 1 else 0) (fun _ => rfl)
      rw [← hsum_eq, hsum_add]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hlt : i.val < k := i.isLt
        simp [glue, hlt, show i.val < k + t by omega]
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hnlt : ¬ (k + j.val < k) := by omega
        simp [glue, hnlt]
    rw [hcard]; dsimp only [x_k, prefHeight]; push_cast; ring
  have hglue_surv : ∀ s : Fin rem → Bool, prefSurv x (glue s) ↔ prefSurv x_k s := by
    intro s; unfold prefSurv; constructor
    · intro h t ht; rw [← hglue_height s t ht]; exact h (k + t) (by omega)
    · intro h t ht
      by_cases htk : t ≤ k
      · have hpeq : prefHeight x (glue s) t = prefHeight x b_pre t := by
          unfold prefHeight; congr 2; congr 1
          refine Finset.card_bij (fun i hi => ⟨i.val, by have := (Finset.mem_filter.mp hi).2.1; omega⟩) ?_ ?_ ?_
          · intro i hi; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, h1, ?_⟩
            simpa [glue, show i.val < k by omega] using h2
          · intro i₁ _ i₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
          · intro j hj; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
            have hj_lt : j.val < k := j.isLt
            refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩, by ext; rfl⟩
            simpa [glue, hj_lt] using h2
        rw [hpeq]; exact hpre_surv t htk
      · rw [show t = k + (t - k) by omega, hglue_height s (t - k) (by omega)]
        exact h (t - k) (by omega)
  have hglue_prob : ∀ s : Fin rem → Bool, bitProb (glue s) = bitProb b_pre * bitProb s := by
    intro s; unfold bitProb
    have heqB : B = k + rem := hBk.symm
    have hprod_add := Fin.prod_univ_add (a := k) (b := rem)
      (fun i : Fin (k + rem) => if glue s (Fin.cast heqB.symm i) = true then p_c else q_c)
    have hprod_eq := Fintype.prod_equiv (finCongr heqB.symm)
      (fun i : Fin (k + rem) => if glue s (Fin.cast heqB.symm i) = true then p_c else q_c)
      (fun i : Fin B => if glue s i = true then p_c else q_c) (fun _ => rfl)
    rw [← hprod_eq, hprod_add]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun i _ => by simp [glue, i.isLt]
    · refine Finset.prod_congr rfl fun j _ => by
        simp [glue, show ¬ (k + j.val < k) by omega]
  have hglue_doobW : ∀ s : Fin rem → Bool, doobW x (glue s) = bitProb b_pre * doobW x_k s := by
    intro s; unfold doobW
    have hH : prefHeight x (glue s) B = prefHeight x_k s rem := by
      have := hglue_height s rem le_rfl
      rwa [hBk] at this
    rw [hglue_surv s, hglue_prob s, hH]
    split_ifs <;> ring
  -- Total sum over all extensions of `b_pre` equals `bitProb b_pre * doobH rem x_k`.
  have hsum_all : ∑ b ∈ Finset.univ.filter (fun b : Fin B → Bool => ∀ i : Fin k, b ⟨i.val, by omega⟩ = b_pre i),
      doobW x b = bitProb b_pre * doobH rem x_k := by
    rw [doobH_eq_sum_w271, Finset.mul_sum]
    refine Finset.sum_bij (fun b _ => fun j : Fin rem => b ⟨k + j.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro b₁ hb₁ b₂ hb₂ heq
      have h1 := (Finset.mem_filter.mp hb₁).2
      have h2 := (Finset.mem_filter.mp hb₂).2
      ext i
      by_cases hi : i.val < k
      · exact (h1 ⟨i.val, hi⟩).trans (h2 ⟨i.val, hi⟩).symm
      · have := congrFun heq ⟨i.val - k, by omega⟩
        simpa [show k + (i.val - k) = i.val by omega] using this
    · intro s _
      refine ⟨glue s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by simp [glue, i.isLt]⟩, ?_⟩
      ext j; simp [glue, show ¬ (k + j.val < k) by omega]
    · intro b hb
      have hb_eq : b = glue (fun j : Fin rem => b ⟨k + j.val, by omega⟩) := by
        ext i; dsimp only [glue]; split_ifs with hi
        · exact (Finset.mem_filter.mp hb).2 ⟨i.val, hi⟩
        · congr 1; exact Fin.ext (by dsimp only; omega)
      have hgb := hglue_doobW (fun j : Fin rem => b ⟨k + j.val, by omega⟩)
      rw [← hb_eq] at hgb
      exact hgb
  -- Lower bound the active sum by the two explicit 9-bit prefixes `000001101` and `000001011` + arbitrary `rem - 9` tail!
  obtain ⟨hth_lo, hth_hi, hp_lo, _, hq_lo, _, _, _⟩ := theta_p_q_brackets_w271
  set rem2 := rem - 9
  have hrem_eq : 9 + rem2 = rem := by omega
  let patA : Fin 9 → Bool := ![false, false, false, false, false, true, true, false, true]
  let patB : Fin 9 → Bool := ![false, false, false, false, false, true, false, true, true]
  let mkExt : (Fin 9 → Bool) → (Fin rem2 → Bool) → (Fin B → Bool) := fun pat tail =>
    glue (fun j : Fin rem => if h : j.val < 9 then pat ⟨j.val, h⟩ else tail ⟨j.val - 9, by omega⟩)
  have hmk_prop : ∀ (pat : Fin 9 → Bool), (pat = patA ∨ pat = patB) → ∀ tail : Fin rem2 → Bool,
      (∀ i : Fin k, mkExt pat tail ⟨i.val, by omega⟩ = b_pre i) ∧
      isActiveWin9 (mkExt pat tail) y ∧
      doobW x (mkExt pat tail) = bitProb b_pre * (p_c ^ 3 * q_c ^ 6) * doobW (x_k + 9 - 3 * θ_c) tail := by
    intro pat hpat tail
    set s : Fin rem → Bool := fun j => if h : j.val < 9 then pat ⟨j.val, h⟩ else tail ⟨j.val - 9, by omega⟩
    have hpre_ok : ∀ i : Fin k, mkExt pat tail ⟨i.val, by omega⟩ = b_pre i := fun i => by
      simp [mkExt, glue, i.isLt]
    have hwin_ok : isActiveWin9 (mkExt pat tail) y := by
      have hmk_at : ∀ (d : ℕ) (hd : d < 9), mkExt pat tail ⟨k + d, by omega⟩ = pat ⟨d, hd⟩ := fun d hd => by
        simp only [mkExt, glue, show ¬ (k + d < k) by omega, ↓reduceDIte, Nat.add_sub_cancel_left, hd]
      have hidx : ∀ (idx d : ℕ) (hidx : idx < B) (hd : d < 9), idx = k + d →
          mkExt pat tail ⟨idx, hidx⟩ = pat ⟨d, hd⟩ := fun idx d hidx hd heq => by
        have : (⟨idx, hidx⟩ : Fin B) = ⟨k + d, by omega⟩ := Fin.ext heq
        rw [this]; exact hmk_at d hd
      refine ⟨hy1, hy2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hidx _ 0 _ (by omega) (by omega)]; rcases hpat with rfl | rfl <;> rfl
      · rw [hidx _ 1 _ (by omega) (by omega)]; rcases hpat with rfl | rfl <;> rfl
      · rw [hidx _ 2 _ (by omega) (by omega)]; rcases hpat with rfl | rfl <;> rfl
      · rw [hidx _ 3 _ (by omega) (by omega)]; rcases hpat with rfl | rfl <;> rfl
      · rw [hidx _ 4 _ (by omega) (by omega)]; rcases hpat with rfl | rfl <;> rfl
      · rw [hidx _ 5 _ (by omega) (by omega)]; rcases hpat with rfl | rfl <;> rfl
      · rw [hidx _ 6 _ (by omega) (by omega), hidx _ 7 _ (by omega) (by omega)]
        rcases hpat with rfl | rfl <;> simp [patA, patB]
      · rw [hidx _ 8 _ (by omega) (by omega)]; rcases hpat with rfl | rfl <;> rfl
    -- Check `bitProb pat = p_c^3 * q_c^6` and `prefSurv x_k s ↔ prefSurv (x_k + 9 - 3 * θ_c) tail`.
    have hpat_prob : bitProb pat = p_c ^ 3 * q_c ^ 6 := by
      rcases hpat with rfl | rfl <;>
        (unfold bitProb; rw [Fin.prod_univ_succ, Fin.prod_univ_eight]; simp [patA, patB]; ring)
    have hprob_s : bitProb s = bitProb pat * bitProb tail := by
      unfold bitProb
      have hprod_add := Fin.prod_univ_add (a := 9) (b := rem2)
        (fun j : Fin (9 + rem2) => if s (Fin.cast hrem_eq j) = true then p_c else q_c)
      have hprod_eq := Fintype.prod_equiv (finCongr hrem_eq)
        (fun j : Fin (9 + rem2) => if s (Fin.cast hrem_eq j) = true then p_c else q_c)
        (fun j : Fin rem => if s j = true then p_c else q_c) (fun _ => rfl)
      rw [← hprod_eq, hprod_add]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun j _ => by simp [s, j.isLt]
      · refine Finset.prod_congr rfl fun j _ => by
          simp [s, show ¬ (9 + j.val < 9) by omega]
    -- Count trues in `pat` at each step `t ≤ 9`: always `≤ 3`, and equals `3` at `t = 9`!
    have hpat_cnt9 : (Finset.univ.filter (fun j : Fin 9 => pat j = true)).card = 3 := by
      rcases hpat with rfl | rfl <;> decide
    have hpat_surv : ∀ t ≤ 9, 0 < prefHeight x_k s t := by
      intro t ht
      unfold prefHeight
      have hcnt_le : (Finset.univ.filter (fun j : Fin rem => j.val < t ∧ s j = true)).card ≤
          if t ≤ 5 then 0 else if t ≤ 6 then 1 else if t ≤ 8 then 2 else 3 := by
        have hbij : (Finset.univ.filter (fun j : Fin rem => j.val < t ∧ s j = true)).card =
            (Finset.univ.filter (fun j : Fin 9 => j.val < t ∧ pat j = true)).card := by
          refine Finset.card_bij (fun j hj => ⟨j.val, by have := (Finset.mem_filter.mp hj).2.1; omega⟩) ?_ ?_ ?_
          · intro j hj; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, h1, ?_⟩
            simpa [s, show j.val < 9 by omega] using h2
          · intro j₁ _ j₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
          · intro j hj; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
            refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩, by ext; rfl⟩
            simpa [s, j.isLt] using h2
        rw [hbij]
        rcases hpat with rfl | rfl <;> (interval_cases t <;> decide)
      have hcnt_r : ((Finset.univ.filter (fun j : Fin rem => j.val < t ∧ s j = true)).card : ℝ) ≤
          ((if t ≤ 5 then 0 else if t ≤ 6 then 1 else if t ≤ 8 then 2 else 3 : ℕ) : ℝ) := by
        exact_mod_cast hcnt_le
      have ht_r : (t : ℝ) = ((t : ℕ) : ℝ) := rfl
      split_ifs at hcnt_r with h5 h6 h8
      · have h0 : ((Finset.univ.filter (fun j : Fin rem => j.val < t ∧ s j = true)).card : ℝ) ≤ 0 := by
          simpa using hcnt_r
        nlinarith [show (0 : ℝ) ≤ (t : ℝ) by positivity]
      · have : (6 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 6 ≤ t by omega)
        push_cast at hcnt_r; nlinarith
      · have : (7 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 7 ≤ t by omega)
        push_cast at hcnt_r; nlinarith
      · have : (9 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 9 ≤ t by omega)
        push_cast at hcnt_r; nlinarith
    have hs_height : ∀ t ≤ rem2, prefHeight x_k s (9 + t) = prefHeight (x_k + 9 - 3 * θ_c) tail t := by
      intro t ht
      unfold prefHeight
      have hcard : (Finset.univ.filter (fun j : Fin rem => j.val < 9 + t ∧ s j = true)).card =
          3 + (Finset.univ.filter (fun j : Fin rem2 => j.val < t ∧ tail j = true)).card := by
        have h1 : (Finset.univ.filter (fun j : Fin rem => j.val < 9 + t ∧ s j = true)).card =
            ∑ j : Fin rem, if j.val < 9 + t ∧ s j = true then 1 else 0 := by
          rw [Finset.sum_boole, Nat.cast_id]
        have h2 : (Finset.univ.filter (fun j : Fin rem2 => j.val < t ∧ tail j = true)).card =
            ∑ j : Fin rem2, if j.val < t ∧ tail j = true then 1 else 0 := by
          rw [Finset.sum_boole, Nat.cast_id]
        rw [h1, h2]
        have hsum_add := Fin.sum_univ_add (a := 9) (b := rem2)
          (fun j : Fin (9 + rem2) => if (Fin.cast hrem_eq j).val < 9 + t ∧ s (Fin.cast hrem_eq j) = true then 1 else 0)
        have hsum_eq := Fintype.sum_equiv (finCongr hrem_eq)
          (fun j : Fin (9 + rem2) => if (Fin.cast hrem_eq j).val < 9 + t ∧ s (Fin.cast hrem_eq j) = true then 1 else 0)
          (fun j : Fin rem => if j.val < 9 + t ∧ s j = true then 1 else 0) (fun _ => rfl)
        rw [← hsum_eq, hsum_add]
        refine congrArg₂ (· + ·) ?_ ?_
        · have hleft : ∑ j : Fin 9, (if j.val < 9 + t ∧ pat j = true then 1 else 0) =
              (Finset.univ.filter (fun j : Fin 9 => pat j = true)).card := by
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun j _ => by simp [show j.val < 9 + t by omega]
          rw [← hpat_cnt9, ← hleft]
          refine Finset.sum_congr rfl fun j _ => by simp [s, j.isLt]
        · refine Finset.sum_congr rfl fun j _ => by
            simp [s, show ¬ (9 + j.val < 9) by omega]
      rw [hcard]; push_cast; ring
    have hs_surv : prefSurv x_k s ↔ prefSurv (x_k + 9 - 3 * θ_c) tail := by
      unfold prefSurv; constructor
      · intro h t ht; rw [← hs_height t ht]; exact h (9 + t) (by omega)
      · intro h t ht
        by_cases ht9 : t ≤ 9
        · exact hpat_surv t ht9
        · rw [show t = 9 + (t - 9) by omega, hs_height (t - 9) (by omega)]; exact h (t - 9) (by omega)
    refine ⟨hpre_ok, hwin_ok, ?_⟩
    rw [show mkExt pat tail = glue s from rfl, hglue_doobW s]
    unfold doobW
    have hHrem : prefHeight x_k s rem = prefHeight (x_k + 9 - 3 * θ_c) tail rem2 := by
      have := hs_height rem2 le_rfl; rwa [hrem_eq] at this
    rw [hs_surv, hprob_s, hpat_prob, hHrem]
    split_ifs <;> ring
  -- Sum over the disjoint images of `mkExt patA` and `mkExt patB` inside the active filter!
  set S_act := Finset.univ.filter (fun b : Fin B → Bool =>
      (∀ i : Fin k, b ⟨i.val, by omega⟩ = b_pre i) ∧ isActiveWin9 b y)
  set ImA := Finset.univ.image (mkExt patA)
  set ImB := Finset.univ.image (mkExt patB)
  have hsubA : ImA ⊆ S_act := by
    intro b hb; rcases Finset.mem_image.mp hb with ⟨tail, _, rfl⟩
    have hp := hmk_prop patA (Or.inl rfl) tail
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1, hp.2.1⟩
  have hsubB : ImB ⊆ S_act := by
    intro b hb; rcases Finset.mem_image.mp hb with ⟨tail, _, rfl⟩
    have hp := hmk_prop patB (Or.inr rfl) tail
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1, hp.2.1⟩
  have hdisjAB : Disjoint ImA ImB := by
    rw [Finset.disjoint_left]; intro b hA hB
    rcases Finset.mem_image.mp hA with ⟨tA, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨tB, _, heq⟩
    have hval := congrFun heq ⟨y + 1, by omega⟩
    simp [mkExt, glue, patA, patB, k, show ¬ (y + 1 < y - 5) by omega,
      show y + 1 - (y - 5) = 6 by omega] at hval
  have hinj : ∀ pat : Fin 9 → Bool, Function.Injective (mkExt pat) := by
    intro pat t1 t2 heq; ext j
    have hval := congrFun heq ⟨k + (9 + j.val), by omega⟩
    simp [mkExt, glue, show ¬ (k + (9 + j.val) < k) by omega,
      show ¬ (9 + j.val < 9) by omega] at hval
    exact hval
  have hsumA : ∑ b ∈ ImA, doobW x b = bitProb b_pre * (p_c ^ 3 * q_c ^ 6) * doobH rem2 (x_k + 9 - 3 * θ_c) := by
    rw [Finset.sum_image (fun _ _ _ _ h => hinj patA h), doobH_eq_sum_w271, Finset.mul_sum]
    refine Finset.sum_congr rfl fun tail _ => (hmk_prop patA (Or.inl rfl) tail).2.2
  have hsumB : ∑ b ∈ ImB, doobW x b = bitProb b_pre * (p_c ^ 3 * q_c ^ 6) * doobH rem2 (x_k + 9 - 3 * θ_c) := by
    rw [Finset.sum_image (fun _ _ _ _ h => hinj patB h), doobH_eq_sum_w271, Finset.mul_sum]
    refine Finset.sum_congr rfl fun tail _ => (hmk_prop patB (Or.inr rfl) tail).2.2
  have hge_AB : bitProb b_pre * rho9 * doobH rem2 (x_k + 9 - 3 * θ_c) ≤ ∑ b ∈ S_act, doobW x b := by
    calc bitProb b_pre * rho9 * doobH rem2 (x_k + 9 - 3 * θ_c)
        = (∑ b ∈ ImA, doobW x b) + (∑ b ∈ ImB, doobW x b) := by
            rw [hsumA, hsumB]; unfold rho9; ring
      _ = ∑ b ∈ ImA ∪ ImB, doobW x b := (Finset.sum_union hdisjAB).symm
      _ ≤ ∑ b ∈ S_act, doobW x b :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hsubA hsubB)
              (fun b _ _ => doobW_nonneg_w271 x b)
  -- Compare `doobH rem2 (x_k + 9 - 3 * θ_c) > x_k + 1 ≥ doobH rem x_k`!
  have hdoob_cmp : doobH rem x_k ≤ doobH rem2 (x_k + 9 - 3 * θ_c) := by
    have ⟨_, hhi⟩ := theorem_doob_h_transform_ballot_sandwich.1 rem false false x_k hxk_pos
    have ⟨hlo, _⟩ := theorem_doob_h_transform_ballot_sandwich.1 rem2 false false (x_k + 9 - 3 * θ_c) (by linarith)
    change doobH rem x_k ≤ x_k + 1 at hhi
    change x_k + 9 - 3 * θ_c < doobH rem2 (x_k + 9 - 3 * θ_c) at hlo
    linarith
  rw [hsum_all]
  have hrho_nn : 0 ≤ rho9 := le_of_lt (lt_trans (by norm_num) rho9_bounds_w271.1)
  calc rho9 * (bitProb b_pre * doobH rem x_k)
      = bitProb b_pre * rho9 * doobH rem x_k := by ring
    _ ≤ bitProb b_pre * rho9 * doobH rem2 (x_k + 9 - 3 * θ_c) :=
        mul_le_mul_of_nonneg_left hdoob_cmp (mul_nonneg (bitProb_nonneg_w271 b_pre) hrho_nn)
    _ ≤ ∑ b ∈ S_act, doobW x b := hge_AB

/-- **Exact Sequential Tower Bound on Disjoint 9-Bit Windows (`p` Independent Doob Walks):**
For ANY `B`, `x > 0`, `p ≥ 1`, and ANY list `ys : List ℕ` that is strictly increasing with
pairwise gap `≥ 9` (`y₁ + 9 ≤ y₂`) and all `5 ≤ y`, `y + 3 < B`, define for `bs : Fin p → Fin B → Bool`:
`U y bs := if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card ≤ 1 then 1 else 0`.
Then:
`∑ bs : Fin p → Fin B → Bool, (∏ r : Fin p, doobW x (bs r)) * ∏ y ∈ ys.toFinset, (512 : ℝ) ^ (U y bs) ≤ (doobH B x) ^ p * (1 + 511 * q9Fail p) ^ ys.length`! -/
private lemma sum_piFinset_prod_w271 {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (s : ι → Finset α) (f : ι → α → ℝ) :
    ∑ x ∈ Fintype.piFinset s, ∏ i : ι, f i (x i) = ∏ i : ι, ∑ a ∈ s i, f i a := by
  symm
  have h1 : ∀ i : ι, ∑ a ∈ s i, f i a = ∑ a : α, if a ∈ s i then f i a else 0 := fun i => by
    rw [← Finset.sum_filter]; simp
  simp_rw [h1]
  rw [Fintype.prod_sum]
  have hfilt : (Finset.univ : Finset (ι → α)).filter (fun x => ∀ i, x i ∈ s i) = Fintype.piFinset s := by
    ext x; simp [Fintype.mem_piFinset]
  rw [← hfilt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : ∀ i, x i ∈ s i
  · rw [ite_eq_left hx]; exact Finset.prod_congr rfl fun i _ => ite_eq_left (hx i)
  · rw [ite_eq_right hx]; push Not at hx; rcases hx with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)

private lemma disjoint_windows_tower_bound_w271 (B p : ℕ) (x : ℝ) (_hx : 0 < x) (_hp : 1 ≤ p)
    (ys : List ℕ) (hpw : ys.Pairwise (fun a b => a + 9 ≤ b))
    (hbounds : ∀ y ∈ ys, 5 ≤ y ∧ y + 3 < B) :
    ∑ bs : Fin p → Fin B → Bool,
      (∏ r : Fin p, doobW x (bs r)) *
        (ys.map (fun y => if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card ≤ 1
          then (512 : ℝ) else 1)).prod ≤
    (doobH B x) ^ p * (1 + 511 * q9Fail p) ^ ys.length := by
  induction ys using List.reverseRecOn with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one, List.length_nil, pow_zero]
    rw [← Fintype.prod_sum (fun (_ : Fin p) (b : Fin B → Bool) => doobW x b)]
    have hsum_eq : (∑ b : Fin B → Bool, doobW x b) = doobH B x := (doobH_eq_sum_w271 B x).symm
    simp_rw [hsum_eq]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  | append_singleton ys y ih =>
    have hpw_ys : ys.Pairwise (fun a b => a + 9 ≤ b) := (List.pairwise_append.mp hpw).1
    have hy_all_le : ∀ y' ∈ ys, y' + 9 ≤ y := fun y' hy' =>
      (List.pairwise_append.mp hpw).2.2 y' hy' y (List.mem_singleton_self y)
    have hbounds_ys : ∀ y' ∈ ys, 5 ≤ y' ∧ y' + 3 < B := fun y' hy' =>
      hbounds y' (List.mem_append_left _ hy')
    have ⟨hy1, hy2⟩ := hbounds y (List.mem_append_right _ (List.mem_singleton_self y))
    have hih := ih hpw_ys hbounds_ys
    -- Partition `bs : Fin p → Fin B → Bool` by the joint prefix `pre : Fin p → Fin (y - 5) → Bool`!
    set k := y - 5
    let proj : (Fin p → Fin B → Bool) → (Fin p → Fin k → Bool) := fun bs r i => bs r ⟨i.val, by omega⟩
    let prevProd : (Fin p → Fin B → Bool) → ℝ := fun bs =>
      (ys.map (fun y' => if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y')).card ≤ 1
        then (512 : ℝ) else 1)).prod
    -- Observe `prevProd bs` depends ONLY on `proj bs` because every `y' ∈ ys` has `y' + 3 < y - 5 = k`!
    have hprev_eq : ∀ bs₁ bs₂ : Fin p → Fin B → Bool, proj bs₁ = proj bs₂ → prevProd bs₁ = prevProd bs₂ := by
      intro bs₁ bs₂ hproj
      dsimp only [prevProd]; congr 1
      refine List.map_congr_left fun y' hy' => ?_
      have hy'9 := hy_all_le y' hy'
      have ⟨hy'1, hy'2⟩ := hbounds_ys y' hy'
      have hiff : ∀ r : Fin p, isActiveWin9 (bs₁ r) y' ↔ isActiveWin9 (bs₂ r) y' := by
        intro r
        have hbit : ∀ idx : ℕ, (hidx : idx < k) → bs₁ r ⟨idx, by omega⟩ = bs₂ r ⟨idx, by omega⟩ := fun idx hidx =>
          congrFun (congrFun hproj r) ⟨idx, hidx⟩
        unfold isActiveWin9
        constructor <;> (rintro ⟨a, c, h0, h1, h2, h3, h4, h5, h6, h7⟩; refine ⟨a, c, ?_⟩)
        · exact ⟨by rw [← hbit (y' - 5) (by omega)]; exact h0,
            by rw [← hbit (y' - 4) (by omega)]; exact h1,
            by rw [← hbit (y' - 3) (by omega)]; exact h2,
            by rw [← hbit (y' - 2) (by omega)]; exact h3,
            by rw [← hbit (y' - 1) (by omega)]; exact h4,
            by rw [← hbit y' (by omega)]; exact h5,
            by rw [← hbit (y' + 1) (by omega), ← hbit (y' + 2) (by omega)]; exact h6,
            by rw [← hbit (y' + 3) (by omega)]; exact h7⟩
        · exact ⟨by rw [hbit (y' - 5) (by omega)]; exact h0,
            by rw [hbit (y' - 4) (by omega)]; exact h1,
            by rw [hbit (y' - 3) (by omega)]; exact h2,
            by rw [hbit (y' - 2) (by omega)]; exact h3,
            by rw [hbit (y' - 1) (by omega)]; exact h4,
            by rw [hbit y' (by omega)]; exact h5,
            by rw [hbit (y' + 1) (by omega), hbit (y' + 2) (by omega)]; exact h6,
            by rw [hbit (y' + 3) (by omega)]; exact h7⟩
      simp_rw [hiff]
    -- Fiberwise bound over each joint prefix `pre : Fin p → Fin k → Bool`!
    have hfiber : ∀ pre : Fin p → Fin k → Bool,
        ∑ bs ∈ Finset.univ.filter (fun bs => proj bs = pre),
          (∏ r : Fin p, doobW x (bs r)) *
            (if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card ≤ 1 then (512 : ℝ) else 1) ≤
        (1 + 511 * q9Fail p) *
          ∑ bs ∈ Finset.univ.filter (fun bs => proj bs = pre), ∏ r : Fin p, doobW x (bs r) := by
      intro pre
      -- For each coordinate `r : Fin p`, let `T_r = ∑_{b ext pre r} doobW x b` and `A_r = ∑_{b ext pre r ∧ act} doobW x b`.
      let Fib (r : Fin p) : Finset (Fin B → Bool) :=
        Finset.univ.filter (fun b : Fin B → Bool => ∀ i : Fin k, b ⟨i.val, by omega⟩ = pre r i)
      let T_tot (r : Fin p) : ℝ := ∑ b ∈ Fib r, doobW x b
      let A_act (r : Fin p) : ℝ := ∑ b ∈ (Fib r).filter (fun b => isActiveWin9 b y), doobW x b
      let M_miss (r : Fin p) : ℝ := ∑ b ∈ (Fib r).filter (fun b => ¬ isActiveWin9 b y), doobW x b
      have hAM_eq : ∀ r : Fin p, A_act r + M_miss r = T_tot r := fun r => by
        dsimp only [A_act, M_miss, T_tot]
        exact Finset.sum_filter_add_sum_filter_not (Fib r) (fun b => isActiveWin9 b y) (doobW x)
      have hA_nn : ∀ r, 0 ≤ A_act r := fun r => Finset.sum_nonneg fun b _ => doobW_nonneg_w271 x b
      have hM_nn : ∀ r, 0 ≤ M_miss r := fun r => Finset.sum_nonneg fun b _ => doobW_nonneg_w271 x b
      have hT_nn : ∀ r, 0 ≤ T_tot r := fun r => Finset.sum_nonneg fun b _ => doobW_nonneg_w271 x b
      -- Key bound: `M_miss r ≤ (1 - rho9) * T_tot r` for EVERY `r`!
      have hM_le : ∀ r : Fin p, M_miss r ≤ (1 - rho9) * T_tot r := by
        intro r
        by_cases hpre_s : ∀ s ≤ k, 0 < prefHeight x (pre r) s
        · have hlow := single_window_doob_lower_w271 x y hy1 hy2 (pre r) hpre_s
          have hA_eq : A_act r = ∑ b ∈ Finset.univ.filter (fun b : Fin B → Bool =>
              (∀ i : Fin k, b ⟨i.val, by omega⟩ = pre r i) ∧ isActiveWin9 b y), doobW x b := by
            dsimp only [A_act, Fib]; rw [Finset.filter_filter]
          rw [← hA_eq] at hlow
          linarith [hAM_eq r]
        · -- If `pre r` already died, EVERY extension `b ∈ Fib r` has `doobW x b = 0`, so `T_tot r = M_miss r = 0`!
          have h0 : ∀ b ∈ Fib r, doobW x b = 0 := by
            intro b hb
            have hbe := (Finset.mem_filter.mp hb).2
            unfold doobW; rw [ite_eq_right]
            intro hsurv; apply hpre_s; intro s hs
            have hpeq : prefHeight x b s = prefHeight x (pre r) s := by
              unfold prefHeight; congr 2; congr 1
              refine Finset.card_bij (fun i hi => ⟨i.val, by have := (Finset.mem_filter.mp hi).2.1; omega⟩) ?_ ?_ ?_
              · intro i hi; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
                rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, h1, ?_⟩
                rw [← hbe ⟨i.val, by omega⟩]; exact h2
              · intro i₁ _ i₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
              · intro j hj; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
                refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩, by ext; rfl⟩
                rw [hbe j]; exact h2
            rw [← hpeq]; exact hsurv s (by omega)
          have hT0 : T_tot r = 0 := Finset.sum_eq_zero h0
          have hM0 : M_miss r = 0 := Finset.sum_eq_zero fun b hb => h0 b (Finset.mem_filter.mp hb).1
          rw [hT0, hM0, mul_zero]
      -- Split `(if card ≤ 1 then 512 else 1) = 1 + 511 * (if card ≤ 1 then 1 else 0)`.
      have hsplit511 : ∀ bs : Fin p → Fin B → Bool,
          (if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card ≤ 1 then (512 : ℝ) else 1) =
          1 + 511 * (if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card ≤ 1 then (1 : ℝ) else 0) := by
        intro bs; split_ifs <;> norm_num
      simp_rw [hsplit511, mul_add, Finset.sum_add_distrib, mul_one, ← mul_assoc, mul_comm _ (511 : ℝ),
        mul_assoc, ← Finset.mul_sum]
      -- Express `∑_{proj bs = pre} ∏ r, doobW x (bs r) = ∏ r, T_tot r`!
      have hprod_tot : ∑ bs ∈ Finset.univ.filter (fun bs => proj bs = pre), ∏ r : Fin p, doobW x (bs r) =
          ∏ r : Fin p, T_tot r := by
        have hpi : Finset.univ.filter (fun bs => proj bs = pre) = Fintype.piFinset Fib := by
          ext bs; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, Fib,
            proj, funext_iff]
        rw [hpi, sum_piFinset_prod_w271]
      -- Bound the `card ≤ 1` sum (`card = 0` + `∑_{r₀} card = 1 at r₀`)!
      have hbad_le : ∑ bs ∈ Finset.univ.filter (fun bs => proj bs = pre),
            (∏ r : Fin p, doobW x (bs r)) *
              (if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card ≤ 1 then (1 : ℝ) else 0) ≤
          q9Fail p * ∏ r : Fin p, T_tot r := by
        -- Pointwise: `1_{card ≤ 1} = 1_{all miss} + ∑_{r₀ : Fin p} 1_{only r₀ hits}`!
        have hpw_ind : ∀ bs : Fin p → Fin B → Bool,
            (if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card ≤ 1 then (1 : ℝ) else 0) =
            (∏ r : Fin p, if ¬ isActiveWin9 (bs r) y then (1 : ℝ) else 0) +
            ∑ r₀ : Fin p, ∏ r : Fin p,
              if r = r₀ then (if isActiveWin9 (bs r) y then (1 : ℝ) else 0)
              else (if ¬ isActiveWin9 (bs r) y then (1 : ℝ) else 0) := by
          intro bs
          set S := Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)
          have hzero : (∏ r : Fin p, if ¬ isActiveWin9 (bs r) y then (1 : ℝ) else 0) =
              if S = ∅ then 1 else 0 := by
            by_cases hS : S = ∅
            · rw [ite_eq_left hS]
              refine Finset.prod_eq_one fun r _ => ?_
              have hnr : ¬ isActiveWin9 (bs r) y := fun h => by
                have : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
                rw [hS] at this; exact Finset.notMem_empty _ this
              rw [ite_eq_left hnr]
            · rw [ite_eq_right hS]
              obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hS
              have hact := (Finset.mem_filter.mp hr).2
              exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hact])
          have hone : ∀ r₀ : Fin p, (∏ r : Fin p,
              if r = r₀ then (if isActiveWin9 (bs r) y then (1 : ℝ) else 0)
              else (if ¬ isActiveWin9 (bs r) y then (1 : ℝ) else 0)) =
              if S = {r₀} then 1 else 0 := by
            intro r₀
            by_cases hS : S = {r₀}
            · rw [ite_eq_left hS]
              refine Finset.prod_eq_one fun r _ => ?_
              by_cases hr : r = r₀
              · subst hr; rw [ite_eq_left rfl]
                have hact : isActiveWin9 (bs r) y := by
                  have : r ∈ S := by rw [hS]; exact Finset.mem_singleton_self r
                  exact (Finset.mem_filter.mp this).2
                rw [ite_eq_left hact]
              · rw [ite_eq_right hr]
                have hna : ¬ isActiveWin9 (bs r) y := fun h => by
                  have : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
                  rw [hS, Finset.mem_singleton] at this; exact hr this
                rw [ite_eq_left hna]
            · rw [ite_eq_right hS]
              by_cases hr0 : isActiveWin9 (bs r₀) y
              · have hex : ∃ r₁ : Fin p, r₁ ≠ r₀ ∧ isActiveWin9 (bs r₁) y := by
                  by_contra hall; push Not at hall; apply hS
                  ext r; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                  constructor
                  · intro h; by_contra hne; exact hall r hne h
                  · rintro rfl; exact hr0
                rcases hex with ⟨r₁, hne1, hact1⟩
                exact Finset.prod_eq_zero (Finset.mem_univ r₁) (by simp [hne1, hact1])
              · exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr0])
          rw [hzero]; simp_rw [hone]
          by_cases hc : S.card ≤ 1
          · rw [ite_eq_left hc]
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1
            · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
              rw [ite_eq_left hSe]
              have hsum0 : ∑ r₀ : Fin p, (if S = {r₀} then (1 : ℝ) else 0) = 0 :=
                Finset.sum_eq_zero fun r₀ _ => by rw [hSe]; simp
              linarith
            · obtain ⟨r₀, hSr0⟩ := Finset.card_eq_one.mp h1
              have hne_e : S ≠ ∅ := by rw [hSr0]; exact Finset.singleton_ne_empty r₀
              rw [ite_eq_right hne_e, zero_add, hSr0]
              have hsum1 : ∑ r : Fin p, (if ({r₀} : Finset (Fin p)) = {r} then (1 : ℝ) else 0) = 1 := by
                have hrew : ∀ r : Fin p, (if ({r₀} : Finset (Fin p)) = {r} then (1 : ℝ) else 0) =
                    if r = r₀ then 1 else 0 := fun r => by
                  by_cases h : r = r₀
                  · subst h; simp
                  · have hne : ({r₀} : Finset (Fin p)) ≠ {r} := fun heq => h (Finset.singleton_injective heq).symm
                    simp [h, hne]
                simp_rw [hrew]; simp
              exact hsum1.symm
          · rw [ite_eq_right hc]
            have hne_e : S ≠ ∅ := fun h => hc (by rw [h]; simp)
            have hne_s : ∀ r₀ : Fin p, S ≠ {r₀} := fun r₀ h => hc (by rw [h]; simp)
            simp [hne_e, hne_s]
        have hpi : Finset.univ.filter (fun bs => proj bs = pre) = Fintype.piFinset Fib := by
          ext bs; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, Fib,
            proj, funext_iff]
        simp_rw [hpw_ind, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        rw [Finset.sum_comm (s := Finset.univ.filter (fun bs => proj bs = pre))]
        rw [hpi]
        -- Term 0: `∏ r, M_miss r ≤ (1 - rho9)^p * ∏ r, T_tot r`.
        have hterm0 : ∑ bs ∈ Fintype.piFinset Fib, (∏ r : Fin p, doobW x (bs r)) *
              (∏ r : Fin p, if ¬ isActiveWin9 (bs r) y then (1 : ℝ) else 0) =
            ∏ r : Fin p, M_miss r := by
          have h1 : ∀ bs : Fin p → Fin B → Bool, (∏ r : Fin p, doobW x (bs r)) *
              (∏ r : Fin p, if ¬ isActiveWin9 (bs r) y then (1 : ℝ) else 0) =
              ∏ r : Fin p, (if ¬ isActiveWin9 (bs r) y then doobW x (bs r) else 0) := by
            intro bs; rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun r _ => by split_ifs <;> ring
          simp_rw [h1]
          rw [sum_piFinset_prod_w271 Fib (fun _ b => if ¬ isActiveWin9 b y then doobW x b else 0)]
          refine Finset.prod_congr rfl fun r _ => ?_
          symm; dsimp only [M_miss]; rw [Finset.sum_filter]
        -- Term 1 at `r₀`: `A_act r₀ * ∏_{r ≠ r₀} M_miss r`!
        have hterm1 : ∀ r₀ : Fin p, ∑ bs ∈ Fintype.piFinset Fib, (∏ r : Fin p, doobW x (bs r)) *
              (∏ r : Fin p, if r = r₀ then (if isActiveWin9 (bs r) y then (1 : ℝ) else 0)
                else (if ¬ isActiveWin9 (bs r) y then (1 : ℝ) else 0)) =
            A_act r₀ * ∏ r ∈ Finset.univ.erase r₀, M_miss r := by
          intro r₀
          have h1 : ∀ bs : Fin p → Fin B → Bool, (∏ r : Fin p, doobW x (bs r)) *
              (∏ r : Fin p, if r = r₀ then (if isActiveWin9 (bs r) y then (1 : ℝ) else 0)
                else (if ¬ isActiveWin9 (bs r) y then (1 : ℝ) else 0)) =
              ∏ r : Fin p, (if r = r₀ then (if isActiveWin9 (bs r) y then doobW x (bs r) else 0)
                else (if ¬ isActiveWin9 (bs r) y then doobW x (bs r) else 0)) := by
            intro bs; rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun r _ => by split_ifs <;> ring
          simp_rw [h1]
          rw [sum_piFinset_prod_w271 Fib (fun r b => if r = r₀ then (if isActiveWin9 b y then doobW x b else 0)
            else (if ¬ isActiveWin9 b y then doobW x b else 0))]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀)]
          refine congrArg₂ (· * ·) ?_ ?_
          · simp only [↓reduceIte]; symm; dsimp only [A_act]; rw [Finset.sum_filter]
          · refine Finset.prod_congr rfl fun r hr => ?_
            have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
            simp only [hne, ↓reduceIte]; symm; dsimp only [M_miss]; rw [Finset.sum_filter]
        rw [hterm0]; simp_rw [hterm1]
        -- Monotonicity of `1 - (1 - a) * (1 - b)`: using `M_miss r ≤ (1 - rho9) * T_tot r` and `A_act r = T_tot r - M_miss r`!
        -- Wait: `∏ M_r + ∑_{r₀} A_{r₀} ∏_{r ≠ r₀} M_r`: let `u_r := M_r / T_r ∈ [0, 1 - rho9]`!
        -- Notice `f(u_0, ..., u_{p-1}) := ∏ u_r + ∑_{r₀} (1 - u_{r₀}) ∏_{r ≠ r₀} u_r` is INCREASING in EACH `u_j ∈ [0, 1]`!
        -- Check partial derivative in `u_j`: `∏_{r ≠ j} u_r - ∏_{r ≠ j} u_r + ∑_{r₀ ≠ j} (1 - u_{r₀}) ∏_{r ≠ r₀, j} u_r ≥ 0`!!
        -- OH! THAT'S SO CLEAN! Let's prove `∏ M_r + ∑_{r₀} (T_{r₀} - M_{r₀}) ∏_{r ≠ r₀} M_r ≤ ((1 - rho9)^p + p * rho9 * (1 - rho9)^(p-1)) * ∏ T_r`
        -- by 1-line induction on `Finset.univ` replacing one `M_r` by `(1 - rho9) * T_r` at a time!!
        have hmono_step : ∀ (S : Finset (Fin p)) (M' : Fin p → ℝ),
            (∀ r, 0 ≤ M' r) → (∀ r, M' r ≤ T_tot r) →
            ∀ r₁ : Fin p, ∀ m_new : ℝ, M' r₁ ≤ m_new → m_new ≤ T_tot r₁ →
            (∏ r : Fin p, M' r) + ∑ r₀ : Fin p, (T_tot r₀ - M' r₀) * ∏ r ∈ Finset.univ.erase r₀, M' r ≤
            (∏ r : Fin p, Function.update M' r₁ m_new r) +
              ∑ r₀ : Fin p, (T_tot r₀ - Function.update M' r₁ m_new r₀) *
                ∏ r ∈ Finset.univ.erase r₀, Function.update M' r₁ m_new r := by
          intro _ M' hM'_nn hM'_le r₁ m_new hle1 hle2
          -- Split `∑ r₀` at `r₀ = r₁` vs `r₀ ≠ r₁`!
          have hsplit_old : (∏ r : Fin p, M' r) +
              ∑ r₀ : Fin p, (T_tot r₀ - M' r₀) * ∏ r ∈ Finset.univ.erase r₀, M' r =
              T_tot r₁ * ∏ r ∈ Finset.univ.erase r₁, M' r +
              ∑ r₀ ∈ Finset.univ.erase r₁, (T_tot r₀ - M' r₀) *
                (M' r₁ * ∏ r ∈ (Finset.univ.erase r₀).erase r₁, M' r) := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₁),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ r₁)]
            have h1 : M' r₁ * ∏ r ∈ Finset.univ.erase r₁, M' r +
                ((T_tot r₁ - M' r₁) * ∏ r ∈ Finset.univ.erase r₁, M' r +
                  ∑ r₀ ∈ Finset.univ.erase r₁, (T_tot r₀ - M' r₀) * ∏ r ∈ Finset.univ.erase r₀, M' r) =
                T_tot r₁ * ∏ r ∈ Finset.univ.erase r₁, M' r +
                ∑ r₀ ∈ Finset.univ.erase r₁, (T_tot r₀ - M' r₀) * ∏ r ∈ Finset.univ.erase r₀, M' r := by ring
            rw [h1]; congr 1
            refine Finset.sum_congr rfl fun r₀ hr₀ => ?_
            have hmem : r₁ ∈ Finset.univ.erase r₀ := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr₀).1.symm, Finset.mem_univ _⟩
            rw [← Finset.mul_prod_erase _ _ hmem]
          set M'' := Function.update M' r₁ m_new
          have hsplit_new : (∏ r : Fin p, M'' r) +
              ∑ r₀ : Fin p, (T_tot r₀ - M'' r₀) * ∏ r ∈ Finset.univ.erase r₀, M'' r =
              T_tot r₁ * ∏ r ∈ Finset.univ.erase r₁, M' r +
              ∑ r₀ ∈ Finset.univ.erase r₁, (T_tot r₀ - M' r₀) *
                (m_new * ∏ r ∈ (Finset.univ.erase r₀).erase r₁, M' r) := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₁),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ r₁)]
            have her1 : ∏ r ∈ Finset.univ.erase r₁, M'' r = ∏ r ∈ Finset.univ.erase r₁, M' r :=
              Finset.prod_congr rfl fun r hr => Function.update_of_ne (Finset.mem_erase.mp hr).1 _ _
            have h1 : M'' r₁ * ∏ r ∈ Finset.univ.erase r₁, M'' r +
                ((T_tot r₁ - M'' r₁) * ∏ r ∈ Finset.univ.erase r₁, M'' r +
                  ∑ r₀ ∈ Finset.univ.erase r₁, (T_tot r₀ - M'' r₀) * ∏ r ∈ Finset.univ.erase r₀, M'' r) =
                T_tot r₁ * ∏ r ∈ Finset.univ.erase r₁, M' r +
                ∑ r₀ ∈ Finset.univ.erase r₁, (T_tot r₀ - M'' r₀) * ∏ r ∈ Finset.univ.erase r₀, M'' r := by
              rw [her1]; ring
            rw [h1]; congr 1
            refine Finset.sum_congr rfl fun r₀ hr₀ => ?_
            have hne : r₀ ≠ r₁ := (Finset.mem_erase.mp hr₀).1
            have hmem : r₁ ∈ Finset.univ.erase r₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
            dsimp only [M'']
            rw [Function.update_of_ne hne, ← Finset.mul_prod_erase _ _ hmem, Function.update_self]
            congr 2
            exact Finset.prod_congr rfl fun r hr => Function.update_of_ne (Finset.mem_erase.mp hr).1 _ _
          rw [hsplit_old, hsplit_new]
          refine add_le_add le_rfl (Finset.sum_le_sum fun r₀ hr₀ => ?_)
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle1
            (Finset.prod_nonneg fun r _ => hM'_nn r)) (by linarith [hM'_le r₀])
        -- Replace ALL `M_miss r` by `(1 - rho9) * T_tot r` one coordinate at a time via `Finset.induction_on`!
        have hreplace : ∀ S : Finset (Fin p),
            (∏ r : Fin p, M_miss r) + ∑ r₀ : Fin p, (T_tot r₀ - M_miss r₀) * ∏ r ∈ Finset.univ.erase r₀, M_miss r ≤
            let M_S : Fin p → ℝ := fun r => if r ∈ S then (1 - rho9) * T_tot r else M_miss r
            (∏ r : Fin p, M_S r) + ∑ r₀ : Fin p, (T_tot r₀ - M_S r₀) * ∏ r ∈ Finset.univ.erase r₀, M_S r := by
          intro S; induction S using Finset.induction_on with
          | empty => simp
          | @insert r₁ S hr₁ ihS =>
            dsimp only at ihS ⊢
            set M_S : Fin p → ℝ := fun r => if r ∈ S then (1 - rho9) * T_tot r else M_miss r
            have hrho_lo := rho9_bounds_w271.1
            have hrho_hi := rho9_bounds_w271.2
            have hMS_nn : ∀ r, 0 ≤ M_S r := fun r => by
              dsimp only [M_S]; split_ifs
              · exact mul_nonneg (by linarith) (hT_nn r)
              · exact hM_nn r
            have hMS_le : ∀ r, M_S r ≤ T_tot r := fun r => by
              dsimp only [M_S]; split_ifs
              · nlinarith [hT_nn r]
              · linarith [hAM_eq r, hA_nn r]
            have hupd : Function.update M_S r₁ ((1 - rho9) * T_tot r₁) =
                (fun r => if r ∈ insert r₁ S then (1 - rho9) * T_tot r else M_miss r) := by
              ext r; by_cases hr : r = r₁
              · subst hr; simp [Function.update_self]
              · simp [M_S, hr]
            have hst := hmono_step S M_S hMS_nn hMS_le r₁ ((1 - rho9) * T_tot r₁)
              (by simp [M_S, hr₁, hM_le r₁]) (by nlinarith [hT_nn r₁])
            rw [hupd] at hst
            exact le_trans ihS hst
        have hfinal := hreplace Finset.univ
        have hA_sub : ∀ r₀, A_act r₀ = T_tot r₀ - M_miss r₀ := fun r₀ => by linarith [hAM_eq r₀]
        simp_rw [hA_sub]
        refine le_trans hfinal (le_of_eq ?_)
        simp only [Finset.mem_univ, ↓reduceIte]
        have h1 : ∏ r : Fin p, (1 - rho9) * T_tot r = (1 - rho9) ^ p * ∏ r : Fin p, T_tot r := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have h2 : ∑ r₀ : Fin p, (T_tot r₀ - (1 - rho9) * T_tot r₀) *
              ∏ r ∈ Finset.univ.erase r₀, (1 - rho9) * T_tot r =
            (p : ℝ) * rho9 * (1 - rho9) ^ (p - 1) * ∏ r : Fin p, T_tot r := by
          have hterm : ∀ r₀ : Fin p, (T_tot r₀ - (1 - rho9) * T_tot r₀) *
                ∏ r ∈ Finset.univ.erase r₀, (1 - rho9) * T_tot r =
              rho9 * (1 - rho9) ^ (p - 1) * ∏ r : Fin p, T_tot r := by
            intro r₀
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r₀),
              Finset.card_univ, Fintype.card_fin]
            have hTprod : T_tot r₀ * ∏ r ∈ Finset.univ.erase r₀, T_tot r = ∏ r : Fin p, T_tot r :=
              Finset.mul_prod_erase _ _ (Finset.mem_univ r₀)
            calc (T_tot r₀ - (1 - rho9) * T_tot r₀) * ((1 - rho9) ^ (p - 1) * ∏ r ∈ Finset.univ.erase r₀, T_tot r)
                = rho9 * (1 - rho9) ^ (p - 1) * (T_tot r₀ * ∏ r ∈ Finset.univ.erase r₀, T_tot r) := by ring
              _ = rho9 * (1 - rho9) ^ (p - 1) * ∏ r : Fin p, T_tot r := by rw [hTprod]
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        rw [h1, h2]; unfold q9Fail; ring
      rw [hprod_tot]
      linarith
    -- Assemble by summing `hfiber` over all joint prefixes `pre : Fin p → Fin k → Bool`!
    have hmap_append : ∀ bs : Fin p → Fin B → Bool,
        ((ys ++ [y]).map (fun y' => if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y')).card ≤ 1
          then (512 : ℝ) else 1)).prod =
        prevProd bs * (if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card ≤ 1
          then (512 : ℝ) else 1) := by
      intro bs; simp [prevProd]
    simp_rw [hmap_append]
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin p → Fin B → Bool)) proj]
    have hstep_fib : ∀ pre : Fin p → Fin k → Bool,
        ∑ bs ∈ Finset.univ.filter (fun bs => proj bs = pre),
          (∏ r : Fin p, doobW x (bs r)) * (prevProd bs *
            (if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card ≤ 1 then (512 : ℝ) else 1)) ≤
        (1 + 511 * q9Fail p) * ∑ bs ∈ Finset.univ.filter (fun bs => proj bs = pre),
          (∏ r : Fin p, doobW x (bs r)) * prevProd bs := by
      intro pre
      by_cases hem : (Finset.univ.filter (fun bs => proj bs = pre)).Nonempty
      · obtain ⟨bs₀, hbs₀⟩ := hem
        have hp0 := (Finset.mem_filter.mp hbs₀).2
        have hconst : ∀ bs ∈ Finset.univ.filter (fun bs => proj bs = pre), prevProd bs = prevProd bs₀ :=
          fun bs hbs => hprev_eq bs bs₀ ((Finset.mem_filter.mp hbs).2.trans hp0.symm)
        have hl : ∑ bs ∈ Finset.univ.filter (fun bs => proj bs = pre),
              (∏ r : Fin p, doobW x (bs r)) * (prevProd bs *
                (if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card ≤ 1 then (512 : ℝ) else 1)) =
            prevProd bs₀ * ∑ bs ∈ Finset.univ.filter (fun bs => proj bs = pre),
              (∏ r : Fin p, doobW x (bs r)) *
                (if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card ≤ 1 then (512 : ℝ) else 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun bs hbs => by rw [hconst bs hbs]; ring
        have hr : ∑ bs ∈ Finset.univ.filter (fun bs => proj bs = pre),
              (∏ r : Fin p, doobW x (bs r)) * prevProd bs =
            prevProd bs₀ * ∑ bs ∈ Finset.univ.filter (fun bs => proj bs = pre), ∏ r : Fin p, doobW x (bs r) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun bs hbs => by rw [hconst bs hbs]; ring
        have hprev_nn : 0 ≤ prevProd bs₀ := by
          dsimp only [prevProd]; exact List.prod_nonneg fun v hv => by
            rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; split_ifs <;> norm_num
        rw [hl, hr, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hfiber pre) hprev_nn
      · rw [Finset.not_nonempty_iff_eq_empty.mp hem]; simp
    calc ∑ pre : Fin p → Fin k → Bool, ∑ bs ∈ Finset.univ.filter (fun bs => proj bs = pre), _
        ≤ ∑ pre : Fin p → Fin k → Bool, (1 + 511 * q9Fail p) *
            ∑ bs ∈ Finset.univ.filter (fun bs => proj bs = pre), (∏ r : Fin p, doobW x (bs r)) * prevProd bs :=
          Finset.sum_le_sum fun pre _ => hstep_fib pre
      _ = (1 + 511 * q9Fail p) * ∑ bs : Fin p → Fin B → Bool, (∏ r : Fin p, doobW x (bs r)) * prevProd bs := by
          rw [← Finset.mul_sum, Finset.sum_fiberwise]
      _ ≤ (1 + 511 * q9Fail p) * ((doobH B x) ^ p * (1 + 511 * q9Fail p) ^ ys.length) := by
          have hq9_nn : 0 ≤ q9Fail p := by
            unfold q9Fail; have ⟨h1, h2⟩ := rho9_bounds_w271
            exact add_nonneg (pow_nonneg (by linarith) _)
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (pow_nonneg (by linarith) _))
          exact mul_le_mul_of_nonneg_left hih (by linarith)
      _ = (doobH B x) ^ p * (1 + 511 * q9Fail p) ^ (ys ++ [y]).length := by
          rw [List.length_append, List.length_singleton, pow_succ]; ring

/-- **9-Fold AM-GM Master `p`-th Moment Bound on ALL Scales `y ∈ [A₀, B_eff]`!**
Combines Theorem 1 (`theorem_bit_by_bit_cs_odd_haar_martingale`), Theorem 2 (via
`disjoint_windows_tower_bound_w271`), and 9-Fold AM-GM (`nine_fold_amgm_w271`)! -/
private noncomputable def YE_polylog (E B_end A₀ B_eff R_pow v u : ℕ) (c_odd : ℤ) (z : ZMod (2 ^ E)) : ℝ :=
  ∑ b : Fin B_end → Bool,
    (if prefSurv (((u : ℝ) + 1) * θ_c) b then
      bitProb b * ((prefHeight (((u : ℝ) + 1) * θ_c) b B_end + 1) / ((u : ℝ) * θ_c + 1)) *
        ∏ y ∈ (Finset.Icc A₀ B_eff).filter (fun y => isActiveWin9 b y),
          |Real.cos (Real.pi * ((c_odd * (3 : ℤ) ^
            (Finset.univ.filter (fun i : Fin B_end => i.val ≤ y ∧ b i = true)).card : ℤ) : ℝ) *
            (z.val : ℝ) / (2 ^ (y + 3 + R_pow - v) : ℝ))|
     else 0)

private lemma YE_polylog_nonneg_w271 (E B_end A₀ B_eff R_pow v u : ℕ) (c_odd : ℤ) (z : ZMod (2 ^ E)) :
    0 ≤ YE_polylog E B_end A₀ B_eff R_pow v u c_odd z := by
  obtain ⟨hth_lo, _, _, _, _, _, _, _⟩ := theta_p_q_brackets_w271
  refine Finset.sum_nonneg fun b _ => ?_
  split_ifs with hsurv
  · have hB := hsurv B_end le_rfl
    exact mul_nonneg (mul_nonneg (bitProb_nonneg_w271 b)
      (div_nonneg (by linarith) (by positivity))) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  · exact le_rfl

private lemma YE_polylog_pth_moment_w271
    (E R_cos s B_end A₀ B_eff R_pow v u p : ℕ) (c_odd : ℤ)
    (hR_cos : 1 ≤ R_cos) (hRE : R_cos ≤ E) (hp : 1 ≤ p)
    (hA0_ge5 : 5 ≤ A₀) (hBeff_lt : B_eff + 3 < B_end) (hAB : A₀ ≤ B_eff)
    (hscale_lo : R_cos + 1 + v ≤ A₀ + 3 + R_pow)
    (hscale_hi : B_eff + 3 + R_pow - v ≤ E)
    (hc_odd : Odd c_odd) :
    (1 / (2 ^ (E - R_cos) : ℝ)) * ∑ z ∈ oddCoset E R_cos s,
      (YE_polylog E B_end A₀ B_eff R_pow v u c_odd z) ^ p ≤
    (θ_c + 1) ^ p * (1 / (2 : ℝ)) ^ (B_eff - A₀ + 1) *
      Real.exp (511 * (((B_eff - A₀ + 1 : ℕ) / 9 + 1 : ℕ) : ℝ) * q9Fail p) := by
  obtain ⟨hth_lo, hth_hi, _, _, _, _, _, _⟩ := theta_p_q_brackets_w271
  set x0 : ℝ := ((u : ℝ) + 1) * θ_c
  have hx0_pos : 0 < x0 := by dsimp [x0]; positivity
  set denom : ℝ := (u : ℝ) * θ_c + 1
  have hden_pos : 0 < denom := by dsimp [denom]; positivity
  -- Rewrite `YE_polylog ... z = (1 / denom) * ∑ b, doobW x0 b * cosProd b z`.
  let cosProd : (Fin B_end → Bool) → ZMod (2 ^ E) → ℝ := fun b z =>
    ∏ y ∈ (Finset.Icc A₀ B_eff).filter (fun y => isActiveWin9 b y),
      |Real.cos (Real.pi * ((c_odd * (3 : ℤ) ^
        (Finset.univ.filter (fun i : Fin B_end => i.val ≤ y ∧ b i = true)).card : ℤ) : ℝ) *
        (z.val : ℝ) / (2 ^ (y + 3 + R_pow - v) : ℝ))|
  have hYE_eq : ∀ z : ZMod (2 ^ E), YE_polylog E B_end A₀ B_eff R_pow v u c_odd z =
      (1 / denom) * ∑ b : Fin B_end → Bool, doobW x0 b * cosProd b z := by
    intro z; unfold YE_polylog doobW; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  -- Expand `Y(z)^p = (1 / denom)^p * ∑_{bs : Fin p → Fin B_end → Bool} (∏ r, doobW x0 (bs r)) * ∏ r, cosProd (bs r) z`.
  have hpow_exp : ∀ z : ZMod (2 ^ E), (YE_polylog E B_end A₀ B_eff R_pow v u c_odd z) ^ p =
      (1 / denom) ^ p * ∑ bs : Fin p → Fin B_end → Bool,
        (∏ r : Fin p, doobW x0 (bs r)) * ∏ r : Fin p, cosProd (bs r) z := by
    intro z; rw [hYE_eq z, mul_pow]; congr 1
    calc (∑ b : Fin B_end → Bool, doobW x0 b * cosProd b z) ^ p
        = ∏ _r : Fin p, ∑ b : Fin B_end → Bool, doobW x0 b * cosProd b z := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ∑ bs : Fin p → Fin B_end → Bool, ∏ r : Fin p, (doobW x0 (bs r) * cosProd (bs r) z) :=
            Fintype.prod_sum _
      _ = ∑ bs : Fin p → Fin B_end → Bool, (∏ r : Fin p, doobW x0 (bs r)) * ∏ r : Fin p, cosProd (bs r) z :=
            Finset.sum_congr rfl fun bs _ => Finset.prod_mul_distrib
  simp_rw [hpow_exp, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  -- Apply Theorem 1 (`theorem_bit_by_bit_cs_odd_haar_martingale`) to the inner `z`-average for each `bs`!
  have hinner_cs : ∀ bs : Fin p → Fin B_end → Bool,
      (1 / (2 ^ (E - R_cos) : ℝ)) * ∑ z ∈ oddCoset E R_cos s, ∏ r : Fin p, cosProd (bs r) z ≤
      (1 / (2 : ℝ)) ^ (B_eff - A₀ + 1) *
        ∏ y ∈ Finset.Icc A₀ B_eff,
          (if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card ≤ 1 then (2 : ℝ) else 1) := by
    intro bs
    -- Map each scale `j : Fin (E - R_cos)` (corresponding to `n = R_cos + 1 + j.val`) to the unique `y` (if any) with `y + 3 + R_pow - v = n`!
    let activeAt (j : Fin (E - R_cos)) : Finset (Fin p) :=
      if R_cos + 1 + j.val + v ≥ A₀ + 3 + R_pow ∧ R_cos + 1 + j.val + v ≤ B_eff + 3 + R_pow then
        Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) (R_cos + 1 + j.val + v - 3 - R_pow))
      else ∅
    let k_sc : Fin (E - R_cos) → ℕ := fun j => (activeAt j).card
    let equivAt (j : Fin (E - R_cos)) : Fin (k_sc j) ≃ activeAt j := (Fintype.equivFinOfCardEq (by simp [k_sc])).symm
    let c_sc : (j : Fin (E - R_cos)) → Fin (k_sc j) → ℤ := fun j i =>
      let r : Fin p := (equivAt j i).val
      let y : ℕ := R_cos + 1 + j.val + v - 3 - R_pow
      c_odd * (3 : ℤ) ^ (Finset.univ.filter (fun idx : Fin B_end => idx.val ≤ y ∧ bs r idx = true)).card
    have hc_sc_odd : ∀ j i, Odd (c_sc j i) := fun j i =>
      Odd.mul hc_odd (Odd.pow ⟨1, by norm_num⟩)
    have hprod_eq : ∀ z : ZMod (2 ^ E),
        ∏ r : Fin p, cosProd (bs r) z =
        ∏ j : Fin (E - R_cos), ∏ i : Fin (k_sc j),
          |Real.cos (Real.pi * (c_sc j i : ℝ) * (z.val : ℝ) / (2 ^ (R_cos + 1 + j.val) : ℝ))| := by
      intro z
      -- First rewrite LHS as `∏ y ∈ Icc A₀ B_eff, ∏ r ∈ active_y, |cos(...)|`.
      have hswap : ∏ r : Fin p, cosProd (bs r) z =
          ∏ y ∈ Finset.Icc A₀ B_eff, ∏ r ∈ Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y),
            |Real.cos (Real.pi * ((c_odd * (3 : ℤ) ^
              (Finset.univ.filter (fun idx : Fin B_end => idx.val ≤ y ∧ bs r idx = true)).card : ℤ) : ℝ) *
              (z.val : ℝ) / (2 ^ (y + 3 + R_pow - v) : ℝ))| := by
        dsimp only [cosProd]
        have h1 : ∀ r : Fin p,
            ∏ y ∈ (Finset.Icc A₀ B_eff).filter (fun y => isActiveWin9 (bs r) y),
              |Real.cos (Real.pi * ((c_odd * (3 : ℤ) ^
                (Finset.univ.filter (fun idx : Fin B_end => idx.val ≤ y ∧ bs r idx = true)).card : ℤ) : ℝ) *
                (z.val : ℝ) / (2 ^ (y + 3 + R_pow - v) : ℝ))| =
            ∏ y ∈ Finset.Icc A₀ B_eff,
              if isActiveWin9 (bs r) y then
                |Real.cos (Real.pi * ((c_odd * (3 : ℤ) ^
                  (Finset.univ.filter (fun idx : Fin B_end => idx.val ≤ y ∧ bs r idx = true)).card : ℤ) : ℝ) *
                  (z.val : ℝ) / (2 ^ (y + 3 + R_pow - v) : ℝ))|
              else 1 := fun r => by rw [Finset.prod_filter]
        simp_rw [h1]; rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun y _ => by rw [Finset.prod_filter]
      rw [hswap]
      -- Match each `j : Fin (E - R_cos)` with `y = R_cos + 1 + j.val + v - 3 - R_pow ∈ Icc A₀ B_eff` (outside `Icc`, `activeAt j = ∅` gives `1`!).
      let J_in : Finset (Fin (E - R_cos)) := Finset.univ.filter (fun j =>
        R_cos + 1 + j.val + v ≥ A₀ + 3 + R_pow ∧ R_cos + 1 + j.val + v ≤ B_eff + 3 + R_pow)
      have hprod_J : ∏ j : Fin (E - R_cos), ∏ i : Fin (k_sc j),
            |Real.cos (Real.pi * (c_sc j i : ℝ) * (z.val : ℝ) / (2 ^ (R_cos + 1 + j.val) : ℝ))| =
          ∏ j ∈ J_in, ∏ i : Fin (k_sc j),
            |Real.cos (Real.pi * (c_sc j i : ℝ) * (z.val : ℝ) / (2 ^ (R_cos + 1 + j.val) : ℝ))| := by
        symm; refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
        have hnot : ¬ (R_cos + 1 + j.val + v ≥ A₀ + 3 + R_pow ∧ R_cos + 1 + j.val + v ≤ B_eff + 3 + R_pow) := by
          intro h; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hk0 : k_sc j = 0 := by dsimp [k_sc, activeAt]; rw [ite_eq_right hnot]; rfl
        have hem : (Finset.univ : Finset (Fin (k_sc j))) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro i; have := i.isLt; omega
        rw [hem, Finset.prod_empty]
      rw [hprod_J]
      refine Finset.prod_bij (fun y hy => ⟨y + 3 + R_pow - v - (R_cos + 1), by
        have ⟨h1, h2⟩ := Finset.mem_Icc.mp hy; omega⟩) ?_ ?_ ?_ ?_
      · intro y hy
        have ⟨h1, h2⟩ := Finset.mem_Icc.mp hy
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
      · intro y₁ hy₁ y₂ hy₂ heq
        have ⟨a1, _⟩ := Finset.mem_Icc.mp hy₁; have ⟨a2, _⟩ := Finset.mem_Icc.mp hy₂
        have hv := congrArg Fin.val heq; dsimp at hv; omega
      · intro j hj
        have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
        have hj_lt := j.isLt
        refine ⟨R_cos + 1 + j.val + v - 3 - R_pow, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        ext; dsimp; omega
      · intro y hy
        have ⟨h1, h2⟩ := Finset.mem_Icc.mp hy
        set j : Fin (E - R_cos) := ⟨y + 3 + R_pow - v - (R_cos + 1), by omega⟩
        have hcond : R_cos + 1 + j.val + v ≥ A₀ + 3 + R_pow ∧ R_cos + 1 + j.val + v ≤ B_eff + 3 + R_pow := by
          dsimp [j]; omega
        have hy_eq : R_cos + 1 + j.val + v - 3 - R_pow = y := by dsimp [j]; omega
        have hn_eq : R_cos + 1 + j.val = y + 3 + R_pow - v := by dsimp [j]; omega
        have hact_eq : activeAt j = Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y) := by
          dsimp only [activeAt]; rw [ite_eq_left hcond, hy_eq]
        symm
        rw [Fintype.prod_equiv (equivAt j) _
          (fun r : activeAt j => |Real.cos (Real.pi * ((c_odd * (3 : ℤ) ^
            (Finset.univ.filter (fun idx : Fin B_end => idx.val ≤ y ∧ bs r.val idx = true)).card : ℤ) : ℝ) *
            (z.val : ℝ) / (2 ^ (y + 3 + R_pow - v) : ℝ))|)
          (fun i => by dsimp only [c_sc]; rw [hy_eq, hn_eq])]
        rw [Finset.prod_coe_sort (s := activeAt j) (f := fun r => |Real.cos (Real.pi * ((c_odd * (3 : ℤ) ^
          (Finset.univ.filter (fun idx : Fin B_end => idx.val ≤ y ∧ bs r idx = true)).card : ℤ) : ℝ) *
          (z.val : ℝ) / (2 ^ (y + 3 + R_pow - v) : ℝ))|), hact_eq]
    simp_rw [hprod_eq]
    have hcs := theorem_bit_by_bit_cs_odd_haar_martingale E R_cos s hRE k_sc c_sc hc_sc_odd
    refine le_trans hcs ?_
    -- Compare `∏_{j : Fin (E - R_cos)} (1 / √2)^(min (k_sc j) 2)` with `(1/2)^(B_eff - A₀ + 1) * ∏_{y ∈ Icc A₀ B_eff} (if k_y ≤ 1 then 2 else 1)`.
    let J_in : Finset (Fin (E - R_cos)) := Finset.univ.filter (fun j =>
      R_cos + 1 + j.val + v ≥ A₀ + 3 + R_pow ∧ R_cos + 1 + j.val + v ≤ B_eff + 3 + R_pow)
    have hprod_J2 : ∏ j : Fin (E - R_cos), (1 / Real.sqrt 2 : ℝ) ^ (min (k_sc j) 2) =
        ∏ j ∈ J_in, (1 / Real.sqrt 2 : ℝ) ^ (min (k_sc j) 2) := by
      symm; refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
      have hnot : ¬ (R_cos + 1 + j.val + v ≥ A₀ + 3 + R_pow ∧ R_cos + 1 + j.val + v ≤ B_eff + 3 + R_pow) :=
        fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hk0 : k_sc j = 0 := by dsimp [k_sc, activeAt]; rw [ite_eq_right hnot]; rfl
      simp [hk0]
    rw [hprod_J2]
    have hbij2 : ∏ j ∈ J_in, (1 / Real.sqrt 2 : ℝ) ^ (min (k_sc j) 2) =
        ∏ y ∈ Finset.Icc A₀ B_eff,
          (1 / Real.sqrt 2 : ℝ) ^ (min (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card 2) := by
      symm; refine Finset.prod_bij (fun y hy => ⟨y + 3 + R_pow - v - (R_cos + 1), by
        have ⟨h1, h2⟩ := Finset.mem_Icc.mp hy; omega⟩) ?_ ?_ ?_ ?_
      · intro y hy; have ⟨h1, h2⟩ := Finset.mem_Icc.mp hy
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
      · intro y₁ hy₁ y₂ hy₂ heq
        have ⟨_, _⟩ := Finset.mem_Icc.mp hy₁; have ⟨_, _⟩ := Finset.mem_Icc.mp hy₂
        have hv := congrArg Fin.val heq; dsimp at hv; omega
      · intro j hj; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
        have hj_lt := j.isLt
        refine ⟨R_cos + 1 + j.val + v - 3 - R_pow, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        ext; dsimp; omega
      · intro y hy; have ⟨h1, h2⟩ := Finset.mem_Icc.mp hy
        set j : Fin (E - R_cos) := ⟨y + 3 + R_pow - v - (R_cos + 1), by omega⟩
        have hcond : R_cos + 1 + j.val + v ≥ A₀ + 3 + R_pow ∧ R_cos + 1 + j.val + v ≤ B_eff + 3 + R_pow := by
          dsimp [j]; omega
        have hy_eq : R_cos + 1 + j.val + v - 3 - R_pow = y := by dsimp [j]; omega
        dsimp only [k_sc, activeAt]; rw [ite_eq_left hcond, hy_eq]
    rw [hbij2]
    have hcard_Icc : (Finset.Icc A₀ B_eff).card = B_eff - A₀ + 1 := by rw [Nat.card_Icc]; omega
    have hfactor : (1 / (2 : ℝ)) ^ (B_eff - A₀ + 1) *
        ∏ y ∈ Finset.Icc A₀ B_eff,
          (if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card ≤ 1 then (2 : ℝ) else 1) =
        ∏ y ∈ Finset.Icc A₀ B_eff,
          ((1 / (2 : ℝ)) * if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card ≤ 1 then 2 else 1) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard_Icc]
    rw [hfactor]
    refine prod_le_prod_real_w271 _ _ _ (fun _ _ => by positivity) fun y _ => ?_
    set k_y := (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card
    by_cases hk1 : k_y ≤ 1
    · rw [ite_eq_left hk1, show (1 / (2 : ℝ)) * 2 = 1 by norm_num]
      exact pow_le_one₀ (by positivity) (by
        rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
        exact Real.one_le_sqrt.mpr (by norm_num))
    · rw [ite_eq_right hk1, mul_one, Nat.min_eq_right (by omega : 2 ≤ k_y),
        div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  -- Pull `(1 / 2)^(B_eff - A₀ + 1)` out and apply 9-fold AM-GM across residue classes `a : Fin 9`!
  have hamgm_step : ∑ bs : Fin p → Fin B_end → Bool, (∏ r : Fin p, doobW x0 (bs r)) *
        ∏ y ∈ Finset.Icc A₀ B_eff,
          (if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card ≤ 1 then (2 : ℝ) else 1) ≤
      (doobH B_end x0) ^ p * Real.exp (511 * (((B_eff - A₀ + 1 : ℕ) / 9 + 1 : ℕ) : ℝ) * q9Fail p) := by
    let classSet (a : Fin 9) : Finset ℕ := (Finset.Icc A₀ B_eff).filter (fun y => y % 9 = a.val)
    have hpart : ∀ bs : Fin p → Fin B_end → Bool,
        ∏ y ∈ Finset.Icc A₀ B_eff,
          (if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card ≤ 1 then (2 : ℝ) else 1) ≤
        (1 / 9 : ℝ) * ∑ a : Fin 9,
          ∏ y ∈ classSet a,
            (if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card ≤ 1 then (512 : ℝ) else 1) := by
      intro bs
      have hsplit9 : ∏ y ∈ Finset.Icc A₀ B_eff,
          (if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card ≤ 1 then (2 : ℝ) else 1) =
          ∏ a : Fin 9, ∏ y ∈ classSet a,
            (if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card ≤ 1 then (2 : ℝ) else 1) := by
        have hfib := Finset.prod_fiberwise_of_maps_to
          (s := Finset.Icc A₀ B_eff) (t := (Finset.univ : Finset (Fin 9)))
          (g := fun y => (⟨y % 9, Nat.mod_lt y (by norm_num)⟩ : Fin 9))
          (fun _ _ => Finset.mem_univ _)
          (fun y => if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card ≤ 1 then (2 : ℝ) else 1)
        rw [← hfib]
        refine Finset.prod_congr rfl fun a _ => ?_
        have hfeq : (Finset.Icc A₀ B_eff).filter (fun y => (⟨y % 9, Nat.mod_lt y (by norm_num)⟩ : Fin 9) = a) =
            classSet a := by ext y; simp [classSet, Fin.ext_iff]
        rw [hfeq]
      rw [hsplit9]
      have h9 := nine_fold_amgm_w271
        (fun a : Fin 9 => ∏ y ∈ classSet a,
          if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card ≤ 1 then (2 : ℝ) else 1)
        (fun a => Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num)
      refine le_trans h9 (le_of_eq ?_)
      congr 1; refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun y _ => by split_ifs <;> norm_num
    -- For each `a : Fin 9`, sort `classSet a` into a chain with pairwise gaps `≥ 9` and apply `disjoint_windows_tower_bound_w271`!
    have hclass_bound : ∀ a : Fin 9,
        ∑ bs : Fin p → Fin B_end → Bool, (∏ r : Fin p, doobW x0 (bs r)) *
          ∏ y ∈ classSet a,
            (if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card ≤ 1 then (512 : ℝ) else 1) ≤
        (doobH B_end x0) ^ p * Real.exp (511 * (((B_eff - A₀ + 1 : ℕ) / 9 + 1 : ℕ) : ℝ) * q9Fail p) := by
      intro a
      set ys := (classSet a).sort (· ≤ ·)
      have hnodup : ys.Nodup := Finset.sort_nodup _ _
      have hsorted : ys.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
      have hmem_iff : ∀ y, y ∈ ys ↔ y ∈ classSet a := fun y => Finset.mem_sort _
      have hpw : ys.Pairwise (fun u w => u + 9 ≤ w) :=
        List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
          have hle := List.pairwise_iff_getElem.mp hsorted i j hi hj hij
          have hne : ys[i] ≠ ys[j] := fun h => by
            have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega
          have hmi : ys[i] ∈ classSet a := (hmem_iff _).mp (List.getElem_mem hi)
          have hmj : ys[j] ∈ classSet a := (hmem_iff _).mp (List.getElem_mem hj)
          have hri := (Finset.mem_filter.mp hmi).2
          have hrj := (Finset.mem_filter.mp hmj).2
          omega
      have hbounds : ∀ y ∈ ys, 5 ≤ y ∧ y + 3 < B_end := fun y hy => by
        have hI := (Finset.mem_filter.mp ((hmem_iff y).mp hy)).1
        have ⟨h1, h2⟩ := Finset.mem_Icc.mp hI; omega
      have hprod_eq : ∀ bs : Fin p → Fin B_end → Bool,
          ∏ y ∈ classSet a,
            (if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card ≤ 1 then (512 : ℝ) else 1) =
          (ys.map (fun y => if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card ≤ 1
            then (512 : ℝ) else 1)).prod := by
        intro bs
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]; rfl
      simp_rw [hprod_eq]
      have htw := disjoint_windows_tower_bound_w271 B_end p x0 hx0_pos hp ys hpw hbounds
      have hlen_le : ys.length ≤ (B_eff - A₀ + 1) / 9 + 1 := by
        rw [Finset.length_sort]
        have hinj : (classSet a).card ≤ (Finset.range ((B_eff - A₀ + 1) / 9 + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun y => (y - A₀) / 9) ?_ ?_
          · intro y hy
            have hI := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1
            have ⟨h1, h2⟩ := Finset.mem_Icc.mp hI
            simp only [Finset.mem_coe, Finset.mem_range]; omega
          · intro y₁ hy₁ y₂ hy₂ heq
            have ⟨hI1, hm1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy₁)
            have ⟨hI2, hm2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy₂)
            have ⟨ha1, _⟩ := Finset.mem_Icc.mp hI1
            have ⟨ha2, _⟩ := Finset.mem_Icc.mp hI2
            dsimp only at heq; omega
        simpa [Finset.card_range] using hinj
      have hq9_nn : 0 ≤ q9Fail p := by
        unfold q9Fail; have ⟨h1, h2⟩ := rho9_bounds_w271
        exact add_nonneg (pow_nonneg (by linarith) _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (pow_nonneg (by linarith) _))
      have hexp_le : (1 + 511 * q9Fail p) ^ ys.length ≤
          Real.exp (511 * (((B_eff - A₀ + 1 : ℕ) / 9 + 1 : ℕ) : ℝ) * q9Fail p) := by
        calc (1 + 511 * q9Fail p) ^ ys.length
            ≤ (1 + 511 * q9Fail p) ^ ((B_eff - A₀ + 1) / 9 + 1) :=
              pow_le_pow_right₀ (by linarith) hlen_le
          _ ≤ (Real.exp (511 * q9Fail p)) ^ ((B_eff - A₀ + 1) / 9 + 1) :=
              pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (511 * q9Fail p)]) _
          _ = Real.exp ((((B_eff - A₀ + 1) / 9 + 1 : ℕ) : ℝ) * (511 * q9Fail p)) :=
              (Real.exp_nat_mul _ _).symm
          _ = Real.exp (511 * (((B_eff - A₀ + 1 : ℕ) / 9 + 1 : ℕ) : ℝ) * q9Fail p) := by congr 1; ring
      exact le_trans htw (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg (doobG_nonneg_w271 _ _ _ _) _))
    calc ∑ bs : Fin p → Fin B_end → Bool, (∏ r : Fin p, doobW x0 (bs r)) * _
        ≤ ∑ bs : Fin p → Fin B_end → Bool, (∏ r : Fin p, doobW x0 (bs r)) *
            ((1 / 9 : ℝ) * ∑ a : Fin 9, ∏ y ∈ classSet a,
              if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card ≤ 1 then (512 : ℝ) else 1) :=
          Finset.sum_le_sum fun bs _ =>
            mul_le_mul_of_nonneg_left (hpart bs) (Finset.prod_nonneg fun r _ => doobW_nonneg_w271 x0 (bs r))
      _ = (1 / 9 : ℝ) * ∑ a : Fin 9, ∑ bs : Fin p → Fin B_end → Bool, (∏ r : Fin p, doobW x0 (bs r)) *
            ∏ y ∈ classSet a,
              if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card ≤ 1 then (512 : ℝ) else 1 := by
          have hrew : ∀ bs : Fin p → Fin B_end → Bool, (∏ r : Fin p, doobW x0 (bs r)) *
              ((1 / 9 : ℝ) * ∑ a : Fin 9, ∏ y ∈ classSet a,
                if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card ≤ 1 then (512 : ℝ) else 1) =
              (1 / 9 : ℝ) * ∑ a : Fin 9, (∏ r : Fin p, doobW x0 (bs r)) *
                ∏ y ∈ classSet a,
                  if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card ≤ 1 then (512 : ℝ) else 1 := by
            intro bs; rw [← Finset.mul_sum]; ring
          simp_rw [hrew]; rw [← Finset.mul_sum]; congr 1; exact Finset.sum_comm
      _ ≤ (1 / 9 : ℝ) * ∑ _a : Fin 9, ((doobH B_end x0) ^ p *
            Real.exp (511 * (((B_eff - A₀ + 1 : ℕ) / 9 + 1 : ℕ) : ℝ) * q9Fail p)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hclass_bound a) (by norm_num)
      _ = (doobH B_end x0) ^ p * Real.exp (511 * (((B_eff - A₀ + 1 : ℕ) / 9 + 1 : ℕ) : ℝ) * q9Fail p) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Bound `(doobH B_end x0 / denom)^p ≤ (θ_c + 1)^p` using Theorem 2 (`doobH B_end x0 ≤ x0 + 1`)!
  have hdoob_ratio : doobH B_end x0 / denom ≤ θ_c + 1 := by
    have ⟨_, hhi⟩ := theorem_doob_h_transform_ballot_sandwich.1 B_end false false x0 hx0_pos
    change doobH B_end x0 ≤ x0 + 1 at hhi
    rw [div_le_iff₀ hden_pos]; dsimp only [x0, denom]; nlinarith
  have hdoob_ratio_pow : (1 / denom) ^ p * (doobH B_end x0) ^ p ≤ (θ_c + 1) ^ p := by
    rw [← mul_pow, one_div_mul_eq_div]
    exact pow_le_pow_left₀ (div_nonneg (doobG_nonneg_w271 _ _ _ _) hden_pos.le) hdoob_ratio p
  calc (1 / (2 ^ (E - R_cos) : ℝ)) * ((1 / denom) ^ p *
        ∑ bs : Fin p → Fin B_end → Bool, ∑ z ∈ oddCoset E R_cos s,
          (∏ r : Fin p, doobW x0 (bs r)) * ∏ r : Fin p, cosProd (bs r) z)
      = (1 / denom) ^ p * ∑ bs : Fin p → Fin B_end → Bool, (∏ r : Fin p, doobW x0 (bs r)) *
          ((1 / (2 ^ (E - R_cos) : ℝ)) * ∑ z ∈ oddCoset E R_cos s, ∏ r : Fin p, cosProd (bs r) z) := by
        rw [mul_left_comm, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun bs _ => by rw [← Finset.mul_sum]; ring
    _ ≤ (1 / denom) ^ p * ∑ bs : Fin p → Fin B_end → Bool, (∏ r : Fin p, doobW x0 (bs r)) *
          ((1 / (2 : ℝ)) ^ (B_eff - A₀ + 1) * ∏ y ∈ Finset.Icc A₀ B_eff,
            if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card ≤ 1 then (2 : ℝ) else 1) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun bs _ =>
          mul_le_mul_of_nonneg_left (hinner_cs bs) (Finset.prod_nonneg fun r _ => doobW_nonneg_w271 x0 (bs r)))
          (by positivity)
    _ = (1 / denom) ^ p * (1 / (2 : ℝ)) ^ (B_eff - A₀ + 1) *
          ∑ bs : Fin p → Fin B_end → Bool, (∏ r : Fin p, doobW x0 (bs r)) *
            ∏ y ∈ Finset.Icc A₀ B_eff,
              if (Finset.univ.filter (fun r : Fin p => isActiveWin9 (bs r) y)).card ≤ 1 then (2 : ℝ) else 1 := by
        rw [mul_assoc]; congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun bs _ => by ring
    _ ≤ (1 / denom) ^ p * (1 / (2 : ℝ)) ^ (B_eff - A₀ + 1) *
          ((doobH B_end x0) ^ p * Real.exp (511 * (((B_eff - A₀ + 1 : ℕ) / 9 + 1 : ℕ) : ℝ) * q9Fail p)) :=
        mul_le_mul_of_nonneg_left hamgm_step (by positivity)
    _ = ((1 / denom) ^ p * (doobH B_end x0) ^ p) * (1 / (2 : ℝ)) ^ (B_eff - A₀ + 1) *
          Real.exp (511 * (((B_eff - A₀ + 1 : ℕ) / 9 + 1 : ℕ) : ℝ) * q9Fail p) := by ring
    _ ≤ (θ_c + 1) ^ p * (1 / (2 : ℝ)) ^ (B_eff - A₀ + 1) *
          Real.exp (511 * (((B_eff - A₀ + 1 : ℕ) / 9 + 1 : ℕ) : ℝ) * q9Fail p) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdoob_ratio_pow (by positivity))
          (Real.exp_pos _).le

/-! ### Part 1C: End-to-End Wiring onto `Wave269.TV_R_E1L` (`poly(ln H)` Exceptional Horizons) -/

private lemma eTorus_add_w271 (x y : ℝ) : eTorus (x + y) = eTorus x * eTorus y := by
  unfold eTorus; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma eTorus_zero_w271 : eTorus 0 = 1 := by
  unfold eTorus; simp

private lemma eTorus_int_w271 (n : ℤ) : eTorus (n : ℝ) = 1 := by
  unfold eTorus
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) : ℂ) = (n : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma eTorus_norm_w271 (x : ℝ) : ‖eTorus x‖ = 1 := by
  unfold eTorus
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_one_add_eTorus_div_two_w271 (θ : ℝ) :
    ‖(1 + eTorus θ) / 2‖ = |Real.cos (Real.pi * θ)| := by
  have hfac : (1 + eTorus θ) / 2 =
      Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) * ((Real.cos (Real.pi * θ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    unfold eTorus
    have h1 : Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((Real.pi * θ : ℝ) : ℂ)) * Complex.I) = 1 := by
      rw [← Complex.exp_add, show (((Real.pi * θ : ℝ) : ℂ) * Complex.I) + (-(((Real.pi * θ : ℝ) : ℂ)) * Complex.I) = 0 by ring,
        Complex.exp_zero]
    rw [mul_div_assoc', mul_add, h1, h2]; ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Exact Fourier inversion bound on `ZMod (2^R)`: `TV_R_E1L R L ≤ (1/2) ∑_{a=1}^{2^R-1} ‖S_a(L)‖`. -/
private lemma TV_R_E1L_le_sum_char_w271 (R L : ℕ) (_hR : 1 ≤ R) (hne : (E1_set L).Nonempty) :
    TV_R_E1L R L ≤ (1 / 2 : ℝ) * ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
      ‖(1 / ((E1_set L).card : ℂ)) *
        ∑ Z ∈ E1_set L, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ := by
  have h2R_pos : 0 < 2 ^ R := by positivity
  have : NeZero (2 ^ R) := ⟨h2R_pos.ne'⟩
  have hcard_pos : (0 : ℝ) < ((E1_set L).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have h2RC_ne : (2 ^ R : ℂ) ≠ 0 := pow_ne_zero R two_ne_zero
  have horth : ∀ (m : ℕ) (r : ZMod (2 ^ R)),
      ((1 / (2 ^ R : ℂ)) * ∑ a ∈ Finset.range (2 ^ R),
        eTorus ((a : ℝ) * ((m : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ))) =
      if (m : ZMod (2 ^ R)) = r then (1 : ℂ) else 0 := by
    intro m r
    set ζ : ℂ := eTorus (((m : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ))
    have hpow : ∀ a : ℕ, eTorus ((a : ℝ) * ((m : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ)) = ζ ^ a := by
      intro a; dsimp only [ζ]; unfold eTorus; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    simp_rw [hpow]
    by_cases hmr : (m : ZMod (2 ^ R)) = r
    · rw [ite_eq_left hmr]
      have hdiv : ((2 ^ R : ℕ) : ℤ) ∣ ((m : ℤ) - (r.val : ℤ)) := by
        have h1 : (m : ZMod (2 ^ R)) = (r.val : ZMod (2 ^ R)) := by
          simpa [ZMod.natCast_zmod_val] using hmr
        have h2 : (((m : ℤ) - (r.val : ℤ) : ℤ) : ZMod (2 ^ R)) = 0 := by
          push_cast; exact sub_eq_zero.mpr h1
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2
      obtain ⟨k, hk⟩ := hdiv
      have hζ1 : ζ = 1 := by
        dsimp only [ζ]
        have hq : ((m : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ) = (k : ℝ) := by
          have hkR : (m : ℝ) - (r.val : ℝ) = (2 ^ R : ℝ) * (k : ℝ) := by exact_mod_cast hk
          rw [hkR, mul_div_cancel_left₀ _ (by positivity)]
        rw [hq]; exact eTorus_int_w271 k
      simp [hζ1, h2RC_ne]
    · rw [ite_eq_right hmr]
      have hζ_ne1 : ζ ≠ 1 := by
        intro h1; apply hmr
        dsimp only [ζ, eTorus] at h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have hkR : ((m : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ) = (k : ℝ) := by
          have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
            refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
            exact_mod_cast Real.pi_ne_zero
          have heqC : ((((m : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ) : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
            apply mul_left_cancel₀ h2piI
            calc 2 * (Real.pi : ℂ) * Complex.I * ((((m : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ) : ℝ) : ℂ)
                = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
              _ = _ := by push_cast; ring
          exact_mod_cast heqC
        have hdvd : ((2 ^ R : ℕ) : ℤ) ∣ ((m : ℤ) - (r.val : ℤ)) := by
          refine ⟨k, ?_⟩
          have hR : (m : ℝ) - (r.val : ℝ) = (2 ^ R : ℝ) * (k : ℝ) := by
            have := (div_eq_iff (by positivity : (2 ^ R : ℝ) ≠ 0)).mp hkR; linarith
          exact_mod_cast hR
        have h0 : (((m : ℤ) - (r.val : ℤ) : ℤ) : ZMod (2 ^ R)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
        push_cast at h0
        have := sub_eq_zero.mp h0
        simpa [ZMod.natCast_zmod_val] using this
      have hζ_pow : ζ ^ (2 ^ R) = 1 := by
        dsimp only [ζ]; unfold eTorus; rw [← Complex.exp_nat_mul]
        have harg : (2 ^ R : ℕ) * (2 * (Real.pi : ℂ) * Complex.I * ((((m : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ) : ℝ) : ℂ)) =
            (((m : ℤ) - (r.val : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          push_cast; field_simp [h2RC_ne]
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      rw [geom_sum_eq hζ_ne1, hζ_pow, sub_self, zero_div, mul_zero]
  have hpoint : ∀ r : ZMod (2 ^ R),
      |(((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) /
        ((E1_set L).card : ℝ) - 1 / (2 ^ R : ℝ)| ≤
      (1 / (2 ^ R : ℝ)) * ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
        ‖(1 / ((E1_set L).card : ℂ)) *
          ∑ Z ∈ E1_set L, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ := by
    intro r
    have hCeq : ((((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) /
          ((E1_set L).card : ℝ) - 1 / (2 ^ R : ℝ) : ℂ) =
        (1 / (2 ^ R : ℂ)) * ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
          eTorus (-((a : ℝ) * (r.val : ℝ) / (2 ^ R : ℝ))) *
            ((1 / ((E1_set L).card : ℂ)) *
              ∑ Z ∈ E1_set L, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))) := by
      have hcard_sum : (((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℂ) =
          ∑ Z ∈ E1_set L, if (y0Terras Z : ZMod (2 ^ R)) = r then (1 : ℂ) else 0 := by
        rw [Finset.sum_boole]
      have h1 : (((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℂ) /
            ((E1_set L).card : ℂ) =
          (1 / (2 ^ R : ℂ)) * ∑ a ∈ Finset.range (2 ^ R),
            eTorus (-((a : ℝ) * (r.val : ℝ) / (2 ^ R : ℝ))) *
              ((1 / ((E1_set L).card : ℂ)) *
                ∑ Z ∈ E1_set L, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))) := by
        rw [hcard_sum, div_eq_mul_inv, mul_comm, ← one_div]
        simp_rw [← horth _ r, ← Finset.mul_sum]
        rw [Finset.sum_comm, mul_left_comm, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Z _ => ?_
        have hsplit : eTorus ((a : ℝ) * ((y0Terras Z : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ)) =
            eTorus (-((a : ℝ) * (r.val : ℝ) / (2 ^ R : ℝ))) *
            eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ)) := by
          rw [← eTorus_add_w271]; congr 1; ring
        rw [hsplit]; ring
      have hsplit_range : Finset.range (2 ^ R) = insert 0 (Finset.Ico (1 : ℕ) (2 ^ R)) := by
        ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit_range, Finset.sum_insert (by simp)] at h1
      have ha0 : eTorus (-(((0 : ℕ) : ℝ) * (r.val : ℝ) / (2 ^ R : ℝ))) *
          ((1 / ((E1_set L).card : ℂ)) *
            ∑ Z ∈ E1_set L, eTorus (((0 : ℕ) : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))) = 1 := by
        simp [eTorus_zero_w271, (by exact_mod_cast hcard_pos.ne' : ((E1_set L).card : ℂ) ≠ 0)]
      rw [ha0, mul_add, mul_one] at h1
      have hcast : ((((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) /
            ((E1_set L).card : ℝ) - 1 / (2 ^ R : ℝ) : ℂ) =
          (((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℂ) /
            ((E1_set L).card : ℂ) - 1 / (2 ^ R : ℂ) := by push_cast; rfl
      rw [hcast, h1]; ring
    have hnorm : |(((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) /
        ((E1_set L).card : ℝ) - 1 / (2 ^ R : ℝ)| =
        ‖(1 / (2 ^ R : ℂ)) * ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
          eTorus (-((a : ℝ) * (r.val : ℝ) / (2 ^ R : ℝ))) *
            ((1 / ((E1_set L).card : ℂ)) *
              ∑ Z ∈ E1_set L, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ)))‖ := by
      have hcast : (((((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) /
            ((E1_set L).card : ℝ) - 1 / (2 ^ R : ℝ) : ℝ) : ℂ) =
          (((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℂ) /
            ((E1_set L).card : ℂ) - 1 / (2 ^ R : ℂ) := by push_cast; rfl
      push_cast at hCeq
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast, hCeq]
    rw [hnorm, norm_mul, one_div, norm_inv, Complex.norm_pow, Complex.norm_ofNat, ← one_div]
    refine mul_le_mul_of_nonneg_left (le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a _ => ?_)) (by positivity)
    rw [norm_mul, eTorus_norm_w271, one_mul]
  unfold TV_R_E1L
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ r : ZMod (2 ^ R), _ ≤ ∑ _r : ZMod (2 ^ R),
          (1 / (2 ^ R : ℝ)) * ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
            ‖(1 / ((E1_set L).card : ℂ)) *
              ∑ Z ∈ E1_set L, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ :=
        Finset.sum_le_sum fun r _ => hpoint r
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
          ← mul_assoc, mul_one_div_cancel (by positivity), one_mul]

/-- Tail bound `u + 1 ≤ 2 * (4 / 3)^u` for geometric `K`-tail summation. -/
private lemma nat_succ_le_two_mul_four_thirds_pow_w271 (u : ℕ) :
    (u : ℝ) + 1 ≤ 2 * (4 / 3 : ℝ) ^ u := by
  induction u with
  | zero => norm_num
  | succ n ih =>
    rcases n with _ | _ | m
    · norm_num
    · norm_num
    · push_cast at ih ⊢
      have h1 : (m : ℝ) + 1 + 1 + 1 + 1 ≤ (4 / 3 : ℝ) * ((m : ℝ) + 1 + 1 + 1) := by
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      calc (m : ℝ) + 1 + 1 + 1 + 1 ≤ (4 / 3 : ℝ) * ((m : ℝ) + 1 + 1 + 1) := h1
        _ ≤ (4 / 3 : ℝ) * (2 * (4 / 3 : ℝ) ^ (m + 1 + 1)) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 2 * (4 / 3 : ℝ) ^ (m + 1 + 1 + 1) := by rw [pow_succ']; ring

/-- Geometric tail of `EKL_set L (K_star L + u)` for `u > U`. -/
private lemma EKL_tail_sum_le_w271 (L U : ℕ) (hL : 100 ≤ L) :
    ∑ K ∈ (Finset.Icc (K_star L) L).filter (fun K => K_star L + U < K),
      ((EKL_set L K).card : ℝ) / ((E1_set L).card : ℝ) ≤ 240 * (4 / 5 : ℝ) ^ (U + 1) := by
  obtain ⟨_, hth_hi, _, _, _, _, _, _⟩ := theta_p_q_brackets_w271
  have hdisj : Set.PairwiseDisjoint (Finset.Icc (K_star L) L : Set ℕ) (EKL_set L) := by
    intro K₁ _ K₂ _ hne
    show Disjoint (EKL_set L K₁) (EKL_set L K₂)
    rw [Finset.disjoint_left]; intro Z h1 h2
    have c1 := (Finset.mem_filter.mp h1).2.1
    have c2 := (Finset.mem_filter.mp h2).2.1
    exact hne (c1.symm.trans c2)
  have hcard_E1 : ((E1_set L).card : ℝ) = ∑ K ∈ Finset.Icc (K_star L) L, ((EKL_set L K).card : ℝ) := by
    unfold E1_set; rw [Finset.card_biUnion hdisj]; push_cast; rfl
  rw [hcard_E1]
  have hsub : ((Finset.Icc (K_star L) L).filter (fun K => K_star L + U < K)) =
      (Finset.Icc (U + 1) (L - K_star L)).image (fun u => K_star L + u) := by
    ext K; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · intro ⟨⟨h1, h2⟩, h3⟩; exact ⟨K - K_star L, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
  rw [hsub, Finset.sum_image (fun u₁ _ u₂ _ h => by omega)]
  have hterm : ∀ u ∈ Finset.Icc (U + 1) (L - K_star L),
      ((EKL_set L (K_star L + u)).card : ℝ) / (∑ K ∈ Finset.Icc (K_star L) L, ((EKL_set L K).card : ℝ)) ≤
      48 * (4 / 5 : ℝ) ^ u := by
    intro u hu
    have hu2 := (Finset.mem_Icc.mp hu).2
    have htail := Wave268.SturmianDualBezoutAndZeroLLTBallotRN.theorem_explicit_ballot_RN_and_geom_K_tail.2 L u hL hu2
    have hbase : 0 ≤ θ_c - 1 := by
      have := theta_p_q_brackets_w271.1; linarith
    have hpow : (θ_c - 1) ^ u ≤ (3 / 5 : ℝ) ^ u := pow_le_pow_left₀ hbase (by linarith) u
    have hu1 := nat_succ_le_two_mul_four_thirds_pow_w271 u
    calc _ ≤ 24 * ((u : ℝ) + 1) * (θ_c - 1) ^ u := htail
      _ ≤ 24 * (2 * (4 / 3 : ℝ) ^ u) * (3 / 5 : ℝ) ^ u :=
          mul_le_mul (mul_le_mul_of_nonneg_left hu1 (by norm_num)) hpow (by positivity) (by positivity)
      _ = 48 * ((4 / 3 : ℝ) * (3 / 5 : ℝ)) ^ u := by rw [mul_pow]; ring
      _ = 48 * (4 / 5 : ℝ) ^ u := by norm_num
  calc ∑ u ∈ Finset.Icc (U + 1) (L - K_star L), _
      ≤ ∑ u ∈ Finset.Icc (U + 1) (L - K_star L), 48 * (4 / 5 : ℝ) ^ u := Finset.sum_le_sum hterm
    _ = 48 * ∑ u ∈ Finset.Icc (U + 1) (L - K_star L), (4 / 5 : ℝ) ^ u := by rw [Finset.mul_sum]
    _ ≤ 48 * (5 * (4 / 5 : ℝ) ^ (U + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        by_cases hle : U + 1 ≤ L - K_star L
        · set m := L - K_star L - (U + 1) + 1
          have hbij : ∑ u ∈ Finset.Icc (U + 1) (L - K_star L), (4 / 5 : ℝ) ^ u =
              (4 / 5 : ℝ) ^ (U + 1) * ∑ j ∈ Finset.range m, (4 / 5 : ℝ) ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun u _ => u - (U + 1)) ?_ ?_ ?_ ?_
            · intro u hu; have ⟨a, b⟩ := Finset.mem_Icc.mp hu; simp only [Finset.mem_range, m]; omega
            · intro u₁ hu₁ u₂ hu₂ h; have ⟨a1, _⟩ := Finset.mem_Icc.mp hu₁
              have ⟨a2, _⟩ := Finset.mem_Icc.mp hu₂; omega
            · intro j hj; simp only [Finset.mem_range, m] at hj
              exact ⟨U + 1 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro u hu; have ⟨a, _⟩ := Finset.mem_Icc.mp hu
              rw [← pow_add, Nat.add_sub_cancel' a]
          rw [hbij, geom_sum_eq (by norm_num : (4 / 5 : ℝ) ≠ 1)]
          have hnum : (4 / 5 : ℝ) ^ m - 1 ≥ -1 := by linarith [show (0 : ℝ) ≤ (4 / 5 : ℝ) ^ m by positivity]
          have hquot : ((4 / 5 : ℝ) ^ m - 1) / ((4 / 5 : ℝ) - 1) ≤ 5 := by
            have hrew : ((4 / 5 : ℝ) ^ m - 1) / ((4 / 5 : ℝ) - 1) = 5 * (1 - (4 / 5 : ℝ) ^ m) := by ring
            rw [hrew]; linarith [show (0 : ℝ) ≤ (4 / 5 : ℝ) ^ m by positivity]
          nlinarith [show (0 : ℝ) ≤ (4 / 5 : ℝ) ^ (U + 1) by positivity]
        · have hem : Finset.Icc (U + 1) (L - K_star L) = ∅ := Finset.Icc_eq_empty hle
          rw [hem, Finset.sum_empty]; positivity
    _ = 240 * (4 / 5 : ℝ) ^ (U + 1) := by ring

/-- Irrationality of `θ_c = log 3 / log 2`: `K * θ_c ≠ L` for every `L ≥ 1`. -/
private lemma K_mul_theta_ne_L_w271 (K L : ℕ) (hL : 1 ≤ L) : (K : ℝ) * θ_c ≠ (L : ℝ) := by
  intro heq
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (K : ℝ) * Real.log 3 = (L : ℝ) * Real.log 2 := by
    unfold θ_c at heq; rw [mul_div_assoc', div_eq_iff hlog2_pos.ne'] at heq; exact heq
  have h2 : Real.log ((3 : ℝ) ^ K) = Real.log ((2 : ℝ) ^ L) := by
    rw [Real.log_pow, Real.log_pow]; exact h1
  have h3 : (3 : ℝ) ^ K = (2 : ℝ) ^ L :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) h2
  have hnat : 3 ^ K = 2 ^ L := by exact_mod_cast h3
  have hdvd : 2 ∣ 3 ^ K := by rw [hnat]; exact dvd_pow_self 2 (by omega)
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd; omega

/-- Reversed-prefix + suffix assembly `Fin B → Bool × Fin (L - B) → Bool → (Fin L → Bool)`. -/
private def assembleZ (L B : ℕ) (hBL : B ≤ L) (b : Fin B → Bool) (suf : Fin (L - B) → Bool) :
    Fin L → Bool :=
  fun i => if h : i.val < L - B then suf ⟨i.val, h⟩ else b ⟨L - 1 - i.val, by omega⟩

private lemma countTrue_assembleZ_w271 (L B : ℕ) (hBL : B ≤ L) (b : Fin B → Bool)
    (suf : Fin (L - B) → Bool) :
    countTrue (assembleZ L B hBL b suf) = countTrue suf + countTrue b := by
  unfold countTrue
  have h1 : ∀ {n : ℕ} (f : Fin n → Bool),
      (Finset.univ.filter (fun i : Fin n => f i = true)).card =
      ∑ i : Fin n, if f i = true then 1 else 0 := fun f => by rw [Finset.sum_boole, Nat.cast_id]
  rw [h1, h1, h1]
  have hLeq : L = (L - B) + B := (Nat.sub_add_cancel hBL).symm
  have hadd := Fin.sum_univ_add (a := L - B) (b := B)
    (fun i : Fin ((L - B) + B) => if assembleZ L B hBL b suf (Fin.cast hLeq.symm i) = true then 1 else 0)
  have heq := Fintype.sum_equiv (finCongr hLeq.symm)
    (fun i : Fin ((L - B) + B) => if assembleZ L B hBL b suf (Fin.cast hLeq.symm i) = true then 1 else 0)
    (fun i : Fin L => if assembleZ L B hBL b suf i = true then 1 else 0) (fun _ => rfl)
  rw [← heq, hadd]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ => by simp [assembleZ, j.isLt]
  · refine Fintype.sum_equiv (Equiv.ofBijective (fun j : Fin B => (⟨B - 1 - j.val, by omega⟩ : Fin B))
      ⟨fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega),
       fun j => ⟨⟨B - 1 - j.val, by omega⟩, Fin.ext (by dsimp; omega)⟩⟩) _ _ fun j => ?_
    have hnlt : ¬ (L - B + j.val < L - B) := by omega
    show (if assembleZ L B hBL b suf ⟨L - B + j.val, by omega⟩ = true then 1 else 0) =
      if b ⟨B - 1 - j.val, by omega⟩ = true then 1 else 0
    simp only [assembleZ, hnlt, ↓reduceDIte]
    have hidx : (⟨L - 1 - (L - B + j.val), by omega⟩ : Fin B) = ⟨B - 1 - j.val, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx]

private lemma bernWeight_assembleZ_w271 (L B : ℕ) (hBL : B ≤ L) (b : Fin B → Bool)
    (suf : Fin (L - B) → Bool) :
    bernWeight p_c (assembleZ L B hBL b suf) = bitProb b * bernWeight p_c suf := by
  have hbit : bitProb b = bernWeight p_c b := by
    unfold bitProb bernWeight q_c countTrue
    have hpart : ∏ i : Fin B, (if b i = true then p_c else 1 - p_c) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin B => b i = true), p_c) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin B => b i ≠ true), (1 - p_c)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin B)) (fun i => b i = true)]
      refine congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2])
        (Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2])
    rw [hpart, Finset.prod_const, Finset.prod_const]
    have hcomp : (Finset.univ.filter (fun i : Fin B => b i ≠ true)).card =
        B - (Finset.univ.filter (fun i : Fin B => b i = true)).card := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin B)))
        (p := fun i => b i = true)
      rw [Finset.card_univ, Fintype.card_fin] at htot
      simp only [ne_eq]; omega
    rw [hcomp]
  rw [hbit]; unfold bernWeight
  rw [countTrue_assembleZ_w271 L B hBL b suf]
  have hsub : L - (countTrue suf + countTrue b) = (B - countTrue b) + (L - B - countTrue suf) := by
    have h1 : countTrue b ≤ B := by
      unfold countTrue; exact le_trans (Finset.card_le_univ _) (by simp)
    have h2 : countTrue suf ≤ L - B := by
      unfold countTrue; exact le_trans (Finset.card_le_univ _) (by simp)
    omega
  rw [hsub, pow_add, pow_add]; ring

private lemma mem_EKL_assembleZ_iff_w271 (L B K : ℕ) (hBL : B < L) (hd : 0 < (K : ℝ) * θ_c - (L : ℝ))
    (b : Fin B → Bool) (suf : Fin (L - B) → Bool) :
    assembleZ L B (le_of_lt hBL) b suf ∈ EKL_set L K ↔
      countTrue b ≤ K ∧ prefSurv ((K : ℝ) * θ_c - (L : ℝ)) b ∧
      suf ∈ EKL_set (L - B) (K - countTrue b) := by
  have hth_pos : 0 < θ_c := lt_trans (by norm_num) theta_p_q_brackets_w271.1
  have hpc_eq : p_c * θ_c = 1 := by
    unfold p_c θ_c
    have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have h3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [h2, h3]
  have hpref_lo : ∀ t ≤ L - B, countTruePrefix (assembleZ L B (le_of_lt hBL) b suf) t = countTruePrefix suf t := by
    intro t ht; unfold countTruePrefix
    refine Finset.card_bij (fun i hi => ⟨i.val, by have := (Finset.mem_filter.mp hi).2.1; omega⟩) ?_ ?_ ?_
    · intro i hi; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, h1, ?_⟩
      simpa [assembleZ, show i.val < L - B by omega] using h2
    · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
      refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩, by ext; rfl⟩
      simpa [assembleZ, j.isLt] using h2
  have hpref_hi : ∀ s ≤ B,
      countTruePrefix (assembleZ L B (le_of_lt hBL) b suf) (L - s) +
        (Finset.univ.filter (fun j : Fin B => j.val < s ∧ b j = true)).card =
      countTrue (assembleZ L B (le_of_lt hBL) b suf) := by
    intro s hs; unfold countTruePrefix countTrue
    have hbij : (Finset.univ.filter (fun j : Fin B => j.val < s ∧ b j = true)).card =
        (Finset.univ.filter (fun i : Fin L => ¬ (i.val < L - s) ∧ assembleZ L B (le_of_lt hBL) b suf i = true)).card := by
      refine Finset.card_bij (fun j _ => ⟨L - 1 - j.val, by omega⟩) ?_ ?_ ?_
      · intro j hj; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, by dsimp only; omega, ?_⟩
        have hnlt : ¬ (L - 1 - j.val < L - B) := by omega
        simp only [assembleZ, hnlt, ↓reduceDIte]
        have hidx : (⟨L - 1 - (L - 1 - j.val), by omega⟩ : Fin B) = j := Fin.ext (by dsimp only; omega)
        rwa [hidx]
      · intro j₁ _ j₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro i hi; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
        have hnlt : ¬ (i.val < L - B) := by omega
        simp only [assembleZ, hnlt, ↓reduceDIte] at h2
        refine ⟨⟨L - 1 - i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, h2⟩, ?_⟩
        ext; dsimp; omega
    rw [hbij, ← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    · rw [Finset.disjoint_left]; intro i h1 h2
      exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  unfold EKL_set prefSurv prefHeight
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro ⟨hcnt, hsurv⟩
    have hcnt_eq : countTrue suf + countTrue b = K := by rwa [countTrue_assembleZ_w271] at hcnt
    refine ⟨by omega, ?_, ⟨by omega, ?_⟩⟩
    · intro s hs
      by_cases hs0 : s = 0
      · subst hs0; simp [hd]
      · have ht_lt : L - s - 1 < L := by omega
        have hst := hsurv ⟨L - s - 1, ht_lt⟩
        have hidx : L - s - 1 + 1 = L - s := by omega
        rw [hidx] at hst
        have hph := hpref_hi s hs; rw [hcnt] at hph
        have hsub_r : ((countTruePrefix (assembleZ L B (le_of_lt hBL) b suf) (L - s) : ℕ) : ℝ) =
            (K : ℝ) - ((Finset.univ.filter (fun j : Fin B => j.val < s ∧ b j = true)).card : ℝ) := by
          have : (countTruePrefix (assembleZ L B (le_of_lt hBL) b suf) (L - s) : ℝ) +
              ((Finset.univ.filter (fun j : Fin B => j.val < s ∧ b j = true)).card : ℝ) = (K : ℝ) := by
            exact_mod_cast hph
          linarith
        have hLs_r : ((L - s : ℕ) : ℝ) = (L : ℝ) - (s : ℝ) := Nat.cast_sub (by omega)
        have hmul := mul_lt_mul_of_pos_right hst hth_pos
        have hval_eq : (((⟨L - s - 1, ht_lt⟩ : Fin L).val : ℝ) + 1) = (L : ℝ) - (s : ℝ) := by
          dsimp only; rw [← hLs_r]; exact_mod_cast hidx
        rw [hsub_r, hval_eq] at hmul
        have hpc1 : p_c * ((L : ℝ) - (s : ℝ)) * θ_c = (L : ℝ) - (s : ℝ) := by
          calc p_c * ((L : ℝ) - (s : ℝ)) * θ_c = (p_c * θ_c) * ((L : ℝ) - (s : ℝ)) := by ring
            _ = (L : ℝ) - (s : ℝ) := by rw [hpc_eq, one_mul]
        rw [hpc1] at hmul; linarith
    · intro t
      have hst := hsurv ⟨t.val, by omega⟩
      rwa [hpref_lo (t.val + 1) (by omega)] at hst
  · intro ⟨hbK, hps, hsuf_cnt, hsuf_surv⟩
    refine ⟨by rw [countTrue_assembleZ_w271]; omega, ?_⟩
    intro t
    by_cases ht : t.val + 1 ≤ L - B
    · rw [hpref_lo (t.val + 1) ht]; exact hsuf_surv ⟨t.val, by omega⟩
    · set s := L - (t.val + 1)
      have hs_le : s ≤ B := by omega
      have hLs : L - s = t.val + 1 := by omega
      have hph := hpref_hi s hs_le
      rw [countTrue_assembleZ_w271, hsuf_cnt, Nat.sub_add_cancel hbK, hLs] at hph
      have hsub_r : ((countTruePrefix (assembleZ L B (le_of_lt hBL) b suf) (t.val + 1) : ℕ) : ℝ) =
          (K : ℝ) - ((Finset.univ.filter (fun j : Fin B => j.val < s ∧ b j = true)).card : ℝ) := by
        have : (countTruePrefix (assembleZ L B (le_of_lt hBL) b suf) (t.val + 1) : ℝ) +
            ((Finset.univ.filter (fun j : Fin B => j.val < s ∧ b j = true)).card : ℝ) = (K : ℝ) := by
          exact_mod_cast hph
        linarith
      have hpos := hps s hs_le
      have hLs_r : (t.val : ℝ) + 1 = (L : ℝ) - (s : ℝ) := by
        have : (t.val + 1 : ℕ) + s = L := by omega
        have hr : ((t.val : ℝ) + 1) + (s : ℝ) = (L : ℝ) := by exact_mod_cast this
        linarith
      rw [gt_iff_lt, hsub_r, hLs_r]
      have hmul : p_c * ((L : ℝ) - (s : ℝ)) * θ_c <
          ((K : ℝ) - ((Finset.univ.filter (fun j : Fin B => j.val < s ∧ b j = true)).card : ℝ)) * θ_c := by
        have hpc1 : p_c * ((L : ℝ) - (s : ℝ)) * θ_c = (L : ℝ) - (s : ℝ) := by
          calc p_c * ((L : ℝ) - (s : ℝ)) * θ_c = (p_c * θ_c) * ((L : ℝ) - (s : ℝ)) := by ring
            _ = (L : ℝ) - (s : ℝ) := by rw [hpc_eq, one_mul]
        rw [hpc1]; linarith
      exact lt_of_mul_lt_mul_right hmul hth_pos.le

/-- Swap bits `{y + 1, y + 2}` of `b` for every `y ∈ T`. -/
private def flipOn {B : ℕ} (b : Fin B → Bool) (T : Finset ℕ) : Fin B → Bool :=
  fun i => if ∃ y ∈ T, i.val = y + 1 ∨ i.val = y + 2 then !(b i) else b i

private lemma flipOn_invol_w271 {B : ℕ} (b : Fin B → Bool) (T : Finset ℕ) :
    flipOn (flipOn b T) T = b := by
  ext i; unfold flipOn; split_ifs <;> simp

/-- Active 9-bit windows are 100% invariant under `flipOn b T` for any subset `T` of active windows! -/
private lemma isActiveWin9_flipOn_iff_w271 {B : ℕ} (b : Fin B → Bool) (T : Finset ℕ)
    (hT : ∀ y ∈ T, isActiveWin9 b y) (y' : ℕ) :
    isActiveWin9 (flipOn b T) y' ↔ isActiveWin9 b y' := by
  -- First note: for any `y ∈ T`, `flipOn b T` agrees with `b` at all `i` outside `⋃_{y ∈ T} {y+1, y+2}`!
  have hflip_at : ∀ (y : ℕ) (hy : y ∈ T),
      flipOn b T ⟨y + 1, by have := (hT y hy).2.1; omega⟩ = !(b ⟨y + 1, by have := (hT y hy).2.1; omega⟩) ∧
      flipOn b T ⟨y + 2, by have := (hT y hy).2.1; omega⟩ = !(b ⟨y + 2, by have := (hT y hy).2.1; omega⟩) := by
    intro y hy; constructor <;> (unfold flipOn; simp only [ite_eq_left_iff]; intro h; exfalso; apply h; exact ⟨y, hy, by omega⟩)
  -- Helper: if `y ∈ T` and `i.val ∉ {y + 1, y + 2}` for all `y ∈ T`, then `flipOn b T i = b i`.
  have hkeep : ∀ i : Fin B, (∀ y ∈ T, i.val ≠ y + 1 ∧ i.val ≠ y + 2) → flipOn b T i = b i := by
    intro i hi; unfold flipOn
    have hnot : ¬ (∃ y ∈ T, i.val = y + 1 ∨ i.val = y + 2) := by
      rintro ⟨y, hy, h | h⟩; exact (hi y hy).1 h; exact (hi y hy).2 h
    rw [ite_eq_right hnot]
  -- Helper: for any `y ∈ T`, `y` and `y + 3` are NEVER in `{z + 1, z + 2}` for any `z ∈ T` (since `|y - z| ≥ 9`).
  have hanchor : ∀ (y : ℕ) (hy : y ∈ T),
      flipOn b T ⟨y, by have := (hT y hy).2.1; omega⟩ = true ∧
      flipOn b T ⟨y + 3, by have := (hT y hy).2.1; omega⟩ = true := by
    intro y hy
    have hact := hT y hy
    have hne : ∀ z ∈ T, (y ≠ z + 1 ∧ y ≠ z + 2) ∧ (y + 3 ≠ z + 1 ∧ y + 3 ≠ z + 2) := by
      intro z hz
      by_cases hyz : y = z
      · subst hyz; omega
      · have hgap := isActiveWin9_disjoint_w271 b y z hact (hT z hz) hyz; omega
    constructor
    · rw [hkeep _ (fun z hz => (hne z hz).1)]; exact hact.2.2.2.2.2.2.2.1
    · rw [hkeep _ (fun z hz => (hne z hz).2)]; exact hact.2.2.2.2.2.2.2.2.2
  constructor
  · intro hact'
    by_cases hmem : y' ∈ T
    · exact hT y' hmem
    · have hno_ov : ∀ y ∈ T, y' + 3 < y + 1 ∨ y + 2 < y' - 5 := by
        intro y hy
        by_contra hov; push Not at hov
        obtain ⟨hy0, hy3⟩ := hanchor y hy
        obtain ⟨h5, h3, hz5, hz4, hz3, hz2, hz1, ho0, _, _⟩ := hact'
        have hzero_y : ∀ d ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
            flipOn b T ⟨y - d, by have := (hT y hy).2.1; omega⟩ = false := by
          intro d hd
          have hno_z : ∀ z ∈ T, y - d ≠ z + 1 ∧ y - d ≠ z + 2 := by
            intro z hz
            by_cases hyz : y = z
            · subst hyz; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
              rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
            · have hgap := isActiveWin9_disjoint_w271 b y z (hT y hy) (hT z hz) hyz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hd
              rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
          rw [hkeep _ hno_z]
          obtain ⟨_, _, a5, a4, a3, a2, a1, _⟩ := hT y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl
          · exact a1
          · exact a2
          · exact a3
          · exact a4
          · exact a5
        by_cases hc : y' = y
        · exact hmem (hc ▸ hy)
        · by_cases h1 : y' = y - 2 ∨ y' = y - 1
          · rcases h1 with rfl | rfl
            · have := hzero_y 2 (by decide); rw [this] at ho0; cases ho0
            · have := hzero_y 1 (by decide); rw [this] at ho0; cases ho0
          · by_cases h2 : y' = y + 1 ∨ y' = y + 2 ∨ y' = y + 3 ∨ y' = y + 4 ∨ y' = y + 5
            · rcases h2 with rfl | rfl | rfl | rfl | rfl
              · have : (⟨y + 1 - 1, by omega⟩ : Fin B) = ⟨y, by omega⟩ := by ext; simp
                rw [this, hy0] at hz1; cases hz1
              · have : (⟨y + 2 - 2, by omega⟩ : Fin B) = ⟨y, by omega⟩ := by ext; simp
                rw [this, hy0] at hz2; cases hz2
              · have : (⟨y + 3 - 3, by omega⟩ : Fin B) = ⟨y, by omega⟩ := by ext; simp
                rw [this, hy0] at hz3; cases hz3
              · have : (⟨y + 4 - 4, by omega⟩ : Fin B) = ⟨y, by omega⟩ := by ext; simp
                rw [this, hy0] at hz4; cases hz4
              · have : (⟨y + 5 - 5, by omega⟩ : Fin B) = ⟨y, by omega⟩ := by ext; simp
                rw [this, hy0] at hz5; cases hz5
            · have h3 : y' = y + 6 ∨ y' = y + 7 := by omega
              rcases h3 with rfl | rfl
              · have : (⟨y + 6 - 3, by omega⟩ : Fin B) = ⟨y + 3, by omega⟩ := by ext; simp
                rw [this, hy3] at hz3; cases hz3
              · have : (⟨y + 7 - 4, by omega⟩ : Fin B) = ⟨y + 3, by omega⟩ := by ext; simp
                rw [this, hy3] at hz4; cases hz4
      have heq_on : ∀ (idx : ℕ) (hidx : idx < B), y' - 5 ≤ idx → idx ≤ y' + 3 →
          flipOn b T ⟨idx, hidx⟩ = b ⟨idx, hidx⟩ := fun idx hidx hi1 hi2 =>
        hkeep ⟨idx, hidx⟩ (fun y hy => by dsimp only; rcases hno_ov y hy with h | h <;> omega)
      obtain ⟨h5, h3, hz5, hz4, hz3, hz2, hz1, ho0, hne, ho3⟩ := hact'
      refine ⟨h5, h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rwa [heq_on (y' - 5) _ (by omega) (by omega)] at hz5
      · rwa [heq_on (y' - 4) _ (by omega) (by omega)] at hz4
      · rwa [heq_on (y' - 3) _ (by omega) (by omega)] at hz3
      · rwa [heq_on (y' - 2) _ (by omega) (by omega)] at hz2
      · rwa [heq_on (y' - 1) _ (by omega) (by omega)] at hz1
      · rwa [heq_on y' _ (by omega) (by omega)] at ho0
      · rwa [heq_on (y' + 1) _ (by omega) (by omega), heq_on (y' + 2) _ (by omega) (by omega)] at hne
      · rwa [heq_on (y' + 3) _ (by omega) (by omega)] at ho3
  · intro hact
    have hact0 := hact
    obtain ⟨h5, h3, hz5, hz4, hz3, hz2, hz1, ho0, hne, ho3⟩ := hact
    by_cases hmem : y' ∈ T
    · have hkeep_y : ∀ (idx : ℕ) (hidx : idx < B), (y' - 5 ≤ idx ∧ idx ≤ y' + 3) →
          idx ≠ y' + 1 → idx ≠ y' + 2 → flipOn b T ⟨idx, hidx⟩ = b ⟨idx, hidx⟩ :=
        fun idx hidx hi h1 h2 =>
          hkeep ⟨idx, hidx⟩ (fun z hz => by
            dsimp only
            by_cases hzy : y' = z
            · subst hzy; exact ⟨h1, h2⟩
            · have hgap := isActiveWin9_disjoint_w271 b y' z hact0 (hT z hz) hzy; omega)
      obtain ⟨hf1, hf2⟩ := hflip_at y' hmem
      refine ⟨h5, h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hkeep_y (y' - 5) _ (by omega) (by omega) (by omega)]; exact hz5
      · rw [hkeep_y (y' - 4) _ (by omega) (by omega) (by omega)]; exact hz4
      · rw [hkeep_y (y' - 3) _ (by omega) (by omega) (by omega)]; exact hz3
      · rw [hkeep_y (y' - 2) _ (by omega) (by omega) (by omega)]; exact hz2
      · rw [hkeep_y (y' - 1) _ (by omega) (by omega) (by omega)]; exact hz1
      · rw [hkeep_y y' _ (by omega) (by omega) (by omega)]; exact ho0
      · rw [hf1, hf2]; intro heq; exact hne (Bool.not_inj heq)
      · rw [hkeep_y (y' + 3) _ (by omega) (by omega) (by omega)]; exact ho3
    · have hkeep_all : ∀ (idx : ℕ) (hidx : idx < B), y' - 5 ≤ idx → idx ≤ y' + 3 →
          flipOn b T ⟨idx, hidx⟩ = b ⟨idx, hidx⟩ := fun idx hidx hi1 hi2 =>
        hkeep ⟨idx, hidx⟩ (fun z hz => by
          dsimp only
          have hgap := isActiveWin9_disjoint_w271 b y' z hact0 (hT z hz) (fun h => hmem (h ▸ hz)); omega)
      refine ⟨h5, h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hkeep_all (y' - 5) _ (by omega) (by omega)]; exact hz5
      · rw [hkeep_all (y' - 4) _ (by omega) (by omega)]; exact hz4
      · rw [hkeep_all (y' - 3) _ (by omega) (by omega)]; exact hz3
      · rw [hkeep_all (y' - 2) _ (by omega) (by omega)]; exact hz2
      · rw [hkeep_all (y' - 1) _ (by omega) (by omega)]; exact hz1
      · rw [hkeep_all y' _ (by omega) (by omega)]; exact ho0
      · rw [hkeep_all (y' + 1) _ (by omega) (by omega), hkeep_all (y' + 2) _ (by omega) (by omega)]; exact hne
      · rw [hkeep_all (y' + 3) _ (by omega) (by omega)]; exact ho3

/-- `flipOn b T` preserves `countTrue`, `bitProb`, and `prefSurv d` for every `d > 0`! -/
private lemma flipOn_preserves_stats_w271 {B : ℕ} (b : Fin B → Bool) (T : Finset ℕ)
    (hT : ∀ y ∈ T, isActiveWin9 b y) :
    countTrue (flipOn b T) = countTrue b ∧
    bitProb (flipOn b T) = bitProb b ∧
    (∀ y ∈ T, (Finset.univ.filter (fun i : Fin B => i.val ≤ y ∧ flipOn b T i = true)).card =
      (Finset.univ.filter (fun i : Fin B => i.val ≤ y ∧ b i = true)).card) ∧
    (∀ d : ℝ, 0 < d → (prefSurv d (flipOn b T) ↔ prefSurv d b)) := by
  -- Helper: count of trues in `flipOn b T` on `[0, t)` equals count of trues in `b` on `[0, t)`,
  -- EXCEPT when `t = y + 2` for some (unique) `y ∈ T`, where it differs by `±1`!
  have hcount_prefix : ∀ t ≤ B,
      (∀ y ∈ T, t ≠ y + 2) →
      (Finset.univ.filter (fun i : Fin B => i.val < t ∧ flipOn b T i = true)).card =
      (Finset.univ.filter (fun i : Fin B => i.val < t ∧ b i = true)).card := by
    intro t ht hnot
    -- Swap involution on `Fin B`: swap `y + 1 ↔ y + 2` for every `y ∈ T` with `y + 2 < t`!
    let sw : Fin B → Fin B := fun i =>
      if h : ∃ y ∈ T, y + 2 < t ∧ (i.val = y + 1 ∨ i.val = y + 2) then
        let y := Classical.choose h
        have hy := Classical.choose_spec h
        ⟨if i.val = y + 1 then y + 2 else y + 1, by have := (hT y hy.1).2.1; split_ifs <;> omega⟩
      else i
    have hdisj : ∀ y₁ ∈ T, ∀ y₂ ∈ T, y₁ ≠ y₂ → y₁ + 8 < y₂ ∨ y₂ + 8 < y₁ := fun y₁ h1 y₂ h2 hne => by
      have := isActiveWin9_disjoint_w271 b y₁ y₂ (hT y₁ h1) (hT y₂ h2) hne; omega
    have hsw_val : ∀ i : Fin B, i.val < t →
        (sw i).val < t ∧ flipOn b T (sw i) = b i := by
      intro i hi
      by_cases hex : ∃ y ∈ T, y + 2 < t ∧ (i.val = y + 1 ∨ i.val = y + 2)
      · set y := Classical.choose hex
        have ⟨hyT, hy2t, hyi⟩ := Classical.choose_spec hex
        have hsw_eq : sw i = ⟨if i.val = y + 1 then y + 2 else y + 1, by have := (hT y hyT).2.1; split_ifs <;> omega⟩ := by
          simp only [sw, hex, ↓reduceDIte]; rfl
        rw [hsw_eq]
        have hact := hT y hyT
        have hfl_in : ∃ z ∈ T, (if i.val = y + 1 then y + 2 else y + 1) = z + 1 ∨
            (if i.val = y + 1 then y + 2 else y + 1) = z + 2 := by
          refine ⟨y, hyT, ?_⟩; split_ifs <;> [right; left] <;> rfl
        have hne_bits := hact.2.2.2.2.2.2.2.2.1
        refine ⟨by dsimp; split_ifs <;> omega, ?_⟩
        unfold flipOn; dsimp only; rw [ite_eq_left hfl_in]
        rcases hyi with hi1 | hi2
        · have harg : (⟨if i.val = y + 1 then y + 2 else y + 1, by have := (hT y hyT).2.1; split_ifs <;> omega⟩ : Fin B) =
              ⟨y + 2, by have := hact.2.1; omega⟩ := Fin.ext (ite_eq_left hi1)
          have hbi : b i = b ⟨y + 1, by have := hact.2.1; omega⟩ := congrArg b (Fin.ext hi1)
          rw [harg, hbi]
          cases h1 : b ⟨y + 1, by have := hact.2.1; omega⟩ <;>
            cases h2 : b ⟨y + 2, by have := hact.2.1; omega⟩
          · exact absurd (h1.trans h2.symm) hne_bits
          · rfl
          · rfl
          · exact absurd (h1.trans h2.symm) hne_bits
        · have hne1 : i.val ≠ y + 1 := by omega
          have harg : (⟨if i.val = y + 1 then y + 2 else y + 1, by have := (hT y hyT).2.1; split_ifs <;> omega⟩ : Fin B) =
              ⟨y + 1, by have := hact.2.1; omega⟩ := Fin.ext (ite_eq_right hne1)
          have hbi : b i = b ⟨y + 2, by have := hact.2.1; omega⟩ := congrArg b (Fin.ext hi2)
          rw [harg, hbi]
          cases h1 : b ⟨y + 1, by have := hact.2.1; omega⟩ <;>
            cases h2 : b ⟨y + 2, by have := hact.2.1; omega⟩
          · exact absurd (h1.trans h2.symm) hne_bits
          · rfl
          · rfl
          · exact absurd (h1.trans h2.symm) hne_bits
      · have hsw_eq : sw i = i := by simp only [sw, hex, ↓reduceDIte]
        rw [hsw_eq]; refine ⟨hi, ?_⟩
        unfold flipOn
        have hnot2 : ¬ (∃ y ∈ T, i.val = y + 1 ∨ i.val = y + 2) := by
          rintro ⟨y, hyT, h | h⟩
          · exact hex ⟨y, hyT, by have := hnot y hyT; omega, Or.inl h⟩
          · exact hex ⟨y, hyT, by omega, Or.inr h⟩
        rw [ite_eq_right hnot2]
    have hsw_invol : ∀ i : Fin B, i.val < t → sw (sw i) = i := by
      intro i hi
      by_cases hex : ∃ y ∈ T, y + 2 < t ∧ (i.val = y + 1 ∨ i.val = y + 2)
      · set y := Classical.choose hex
        have ⟨hyT, hy2t, hyi⟩ := Classical.choose_spec hex
        have hsw1 : sw i = ⟨if i.val = y + 1 then y + 2 else y + 1, by have := (hT y hyT).2.1; split_ifs <;> omega⟩ := by
          simp only [sw, hex, ↓reduceDIte]; rfl
        rw [hsw1]
        have hex2 : ∃ z ∈ T, z + 2 < t ∧
            ((if i.val = y + 1 then y + 2 else y + 1) = z + 1 ∨
             (if i.val = y + 1 then y + 2 else y + 1) = z + 2) :=
          ⟨y, hyT, hy2t, by split_ifs <;> [right; left] <;> rfl⟩
        have hz_eq : Classical.choose hex2 = y := by
          set z := Classical.choose hex2
          have ⟨hzT, _, hzi⟩ := Classical.choose_spec hex2
          set w := if i.val = y + 1 then y + 2 else y + 1
          have hw_in : w = y + 2 ∨ w = y + 1 := by dsimp only [w]; split_ifs <;> simp
          have hzi' : w = z + 1 ∨ w = z + 2 := hzi
          by_contra hne
          rcases hdisj y hyT z hzT (Ne.symm hne) with h | h <;> omega
        simp only [sw, hex2, ↓reduceDIte, hz_eq]
        exact Fin.ext (by dsimp only; rcases hyi with h | h <;> split_ifs <;> omega)
      · have hsw1 : sw i = i := by simp only [sw, hex, ↓reduceDIte]
        rw [hsw1, hsw1]
    symm
    refine Finset.card_bij (fun i _ => sw i) ?_ ?_ ?_
    · intro i hi; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
      have ⟨h3, h4⟩ := hsw_val i h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3, h4.trans h2⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := (Finset.mem_filter.mp hi₁).2.1
      have h2 := (Finset.mem_filter.mp hi₂).2.1
      rw [← hsw_invol i₁ h1, ← hsw_invol i₂ h2, heq]
    · intro j hj; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
      have ⟨h3, h4⟩ := hsw_val j h1
      refine ⟨sw j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3, ?_⟩, hsw_invol j h1⟩
      have ⟨_, h5⟩ := hsw_val (sw j) h3
      rw [hsw_invol j h1] at h5; exact h5.symm.trans h2
  have hcnt : countTrue (flipOn b T) = countTrue b := by
    have hnot : ∀ y ∈ T, B ≠ y + 2 := fun y hy => by have := (hT y hy).2.1; omega
    have h1 := hcount_prefix B le_rfl hnot
    unfold countTrue
    have heq1 : (Finset.univ.filter (fun i : Fin B => i.val < B ∧ flipOn b T i = true)) =
        Finset.univ.filter (fun i : Fin B => flipOn b T i = true) := by ext i; simp
    have heq2 : (Finset.univ.filter (fun i : Fin B => i.val < B ∧ b i = true)) =
        Finset.univ.filter (fun i : Fin B => b i = true) := by ext i; simp
    rwa [heq1, heq2] at h1
  have hprob : bitProb (flipOn b T) = bitProb b := by
    have hbit : ∀ f : Fin B → Bool, bitProb f = p_c ^ countTrue f * q_c ^ (B - countTrue f) := by
      intro f; unfold bitProb countTrue
      have hpart : ∏ i : Fin B, (if f i = true then p_c else q_c) =
          (∏ i ∈ Finset.univ.filter (fun i : Fin B => f i = true), p_c) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin B => f i ≠ true), q_c) := by
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin B)) (fun i => f i = true)]
        refine congrArg₂ (· * ·)
          (Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2])
          (Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2])
      rw [hpart, Finset.prod_const, Finset.prod_const]
      have hcomp : (Finset.univ.filter (fun i : Fin B => f i ≠ true)).card =
          B - (Finset.univ.filter (fun i : Fin B => f i = true)).card := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin B)))
          (p := fun i => f i = true)
        rw [Finset.card_univ, Fintype.card_fin] at htot; simp only [ne_eq]; omega
      rw [hcomp]
    rw [hbit, hbit, hcnt]
  have hry : ∀ y ∈ T, (Finset.univ.filter (fun i : Fin B => i.val ≤ y ∧ flipOn b T i = true)).card =
      (Finset.univ.filter (fun i : Fin B => i.val ≤ y ∧ b i = true)).card := by
    intro y hy
    have hnot : ∀ z ∈ T, y + 1 ≠ z + 2 := fun z hz => by
      by_cases hzy : y = z
      · subst hzy; omega
      · have := isActiveWin9_disjoint_w271 b y z (hT y hy) (hT z hz) hzy; omega
    have h1 := hcount_prefix (y + 1) (by have := (hT y hy).2.1; omega) hnot
    have heq1 : (Finset.univ.filter (fun i : Fin B => i.val < y + 1 ∧ flipOn b T i = true)) =
        Finset.univ.filter (fun i : Fin B => i.val ≤ y ∧ flipOn b T i = true) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
    have heq2 : (Finset.univ.filter (fun i : Fin B => i.val < y + 1 ∧ b i = true)) =
        Finset.univ.filter (fun i : Fin B => i.val ≤ y ∧ b i = true) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
    rwa [heq1, heq2] at h1
  have hsurv_one_way : ∀ d : ℝ, prefSurv d b → prefSurv d (flipOn b T) := by
    intro d hsb t ht
    obtain ⟨_, hth_hi, _, _, _, _, _, _⟩ := theta_p_q_brackets_w271
    by_cases hex : ∃ y ∈ T, t = y + 2
    · obtain ⟨y, hyT, rfl⟩ := hex
      have hact' := (isActiveWin9_flipOn_iff_w271 b T hT y).mpr (hT y hyT)
      have hnot5 : ∀ z ∈ T, y - 5 ≠ z + 2 := fun z hz => by
        by_cases hzy : y = z
        · subst hzy; omega
        · have := isActiveWin9_disjoint_w271 b y z (hT y hyT) (hT z hz) hzy; omega
      have h5_eq := hcount_prefix (y - 5) (by have := hact'.2.1; omega) hnot5
      have hcnt_step : (Finset.univ.filter (fun i : Fin B => i.val < y + 2 ∧ flipOn b T i = true)).card ≤
          (Finset.univ.filter (fun i : Fin B => i.val < y - 5 ∧ flipOn b T i = true)).card + 2 := by
        have hsub : Finset.univ.filter (fun i : Fin B => i.val < y + 2 ∧ flipOn b T i = true) ⊆
            Finset.univ.filter (fun i : Fin B => i.val < y - 5 ∧ flipOn b T i = true) ∪
            {⟨y, by have := hact'.2.1; omega⟩, ⟨y + 1, by have := hact'.2.1; omega⟩} := by
          intro i hi
          have ⟨hlt, htr⟩ := (Finset.mem_filter.mp hi).2
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          by_cases h5 : i.val < y - 5
          · left; exact ⟨Finset.mem_univ _, h5, htr⟩
          · right
            obtain ⟨h5y, _, hz5, hz4, hz3, hz2, hz1, _, _, _⟩ := hact'
            have hcases : i.val = y - 5 ∨ i.val = y - 4 ∨ i.val = y - 3 ∨ i.val = y - 2 ∨
                i.val = y - 1 ∨ i.val = y ∨ i.val = y + 1 := by omega
            rcases hcases with h | h | h | h | h | h | h
            · have : i = ⟨y - 5, by omega⟩ := Fin.ext h; rw [this, hz5] at htr; cases htr
            · have : i = ⟨y - 4, by omega⟩ := Fin.ext h; rw [this, hz4] at htr; cases htr
            · have : i = ⟨y - 3, by omega⟩ := Fin.ext h; rw [this, hz3] at htr; cases htr
            · have : i = ⟨y - 2, by omega⟩ := Fin.ext h; rw [this, hz2] at htr; cases htr
            · have : i = ⟨y - 1, by omega⟩ := Fin.ext h; rw [this, hz1] at htr; cases htr
            · left; exact Fin.ext h
            · right; exact Fin.ext h
        have hcard := Finset.card_le_card hsub
        have hu := Finset.card_union_le
          (Finset.univ.filter (fun i : Fin B => i.val < y - 5 ∧ flipOn b T i = true))
          {⟨y, by have := hact'.2.1; omega⟩, ⟨y + 1, by have := hact'.2.1; omega⟩}
        have hpair : ({⟨y, by have := hact'.2.1; omega⟩, ⟨y + 1, by have := hact'.2.1; omega⟩} : Finset (Fin B)).card ≤ 2 :=
          Finset.card_le_two
        omega
      have hpos5 : 0 < prefHeight d b (y - 5) := hsb (y - 5) (by have := hact'.2.1; omega)
      unfold prefHeight at hpos5 ⊢
      have hcnt_r : ((Finset.univ.filter (fun i : Fin B => i.val < y + 2 ∧ flipOn b T i = true)).card : ℝ) ≤
          ((Finset.univ.filter (fun i : Fin B => i.val < y - 5 ∧ b i = true)).card : ℝ) + 2 := by
        rw [← h5_eq]; exact_mod_cast hcnt_step
      have hy2_r : ((y + 2 : ℕ) : ℝ) = ((y - 5 : ℕ) : ℝ) + 7 := by
        have := hact'.1; exact_mod_cast (by omega : y + 2 = (y - 5) + 7)
      rw [hy2_r]; nlinarith
    · push Not at hex
      have heq := hcount_prefix t ht hex
      unfold prefHeight; rw [heq]; exact hsb t ht
  refine ⟨hcnt, hprob, hry, fun d _ => ⟨?_, hsurv_one_way d⟩⟩
  -- Reverse direction: apply `hsurv_one_way`-style? Wait: we need the SAME proof with `b' := flipOn b T`!
  -- Actually let's prove `prefSurv d (flipOn b T) → prefSurv d b` directly from `hcount_prefix`!
  intro hsf t ht
  obtain ⟨_, hth_hi, _, _, _, _, _, _⟩ := theta_p_q_brackets_w271
  by_cases hex : ∃ y ∈ T, t = y + 2
  · obtain ⟨y, hyT, rfl⟩ := hex
    have hact := hT y hyT
    have hnot5 : ∀ z ∈ T, y - 5 ≠ z + 2 := fun z hz => by
      by_cases hzy : y = z
      · subst hzy; omega
      · have := isActiveWin9_disjoint_w271 b y z hact (hT z hz) hzy; omega
    have h5_eq := hcount_prefix (y - 5) (by have := hact.2.1; omega) hnot5
    have hcnt_step : (Finset.univ.filter (fun i : Fin B => i.val < y + 2 ∧ b i = true)).card ≤
        (Finset.univ.filter (fun i : Fin B => i.val < y - 5 ∧ b i = true)).card + 2 := by
      have hsub : Finset.univ.filter (fun i : Fin B => i.val < y + 2 ∧ b i = true) ⊆
          Finset.univ.filter (fun i : Fin B => i.val < y - 5 ∧ b i = true) ∪
          {⟨y, by have := hact.2.1; omega⟩, ⟨y + 1, by have := hact.2.1; omega⟩} := by
        intro i hi
        have ⟨hlt, htr⟩ := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        by_cases h5 : i.val < y - 5
        · left; exact ⟨Finset.mem_univ _, h5, htr⟩
        · right
          obtain ⟨_, _, hz5, hz4, hz3, hz2, hz1, _, _, _⟩ := hact
          have hcases : i.val = y - 5 ∨ i.val = y - 4 ∨ i.val = y - 3 ∨ i.val = y - 2 ∨
              i.val = y - 1 ∨ i.val = y ∨ i.val = y + 1 := by omega
          rcases hcases with h | h | h | h | h | h | h
          · have : i = ⟨y - 5, by omega⟩ := Fin.ext h; rw [this, hz5] at htr; cases htr
          · have : i = ⟨y - 4, by omega⟩ := Fin.ext h; rw [this, hz4] at htr; cases htr
          · have : i = ⟨y - 3, by omega⟩ := Fin.ext h; rw [this, hz3] at htr; cases htr
          · have : i = ⟨y - 2, by omega⟩ := Fin.ext h; rw [this, hz2] at htr; cases htr
          · have : i = ⟨y - 1, by omega⟩ := Fin.ext h; rw [this, hz1] at htr; cases htr
          · left; exact Fin.ext h
          · right; exact Fin.ext h
      have hcard := Finset.card_le_card hsub
      have hu := Finset.card_union_le
        (Finset.univ.filter (fun i : Fin B => i.val < y - 5 ∧ b i = true))
        {⟨y, by have := hact.2.1; omega⟩, ⟨y + 1, by have := hact.2.1; omega⟩}
      have hpair : ({⟨y, by have := hact.2.1; omega⟩, ⟨y + 1, by have := hact.2.1; omega⟩} : Finset (Fin B)).card ≤ 2 :=
        Finset.card_le_two
      omega
    have hpos5 : 0 < prefHeight d (flipOn b T) (y - 5) := hsf (y - 5) (by have := hact.2.1; omega)
    unfold prefHeight at hpos5 ⊢
    have hcnt_r : ((Finset.univ.filter (fun i : Fin B => i.val < y + 2 ∧ b i = true)).card : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin B => i.val < y - 5 ∧ flipOn b T i = true)).card : ℝ) + 2 := by
      rw [h5_eq]; exact_mod_cast hcnt_step
    have hy2_r : ((y + 2 : ℕ) : ℝ) = ((y - 5 : ℕ) : ℝ) + 7 := by
      have := hact.1; exact_mod_cast (by omega : y + 2 = (y - 5) + 7)
    rw [hy2_r]; nlinarith
  · push Not at hex
    have heq := hcount_prefix t ht hex
    have hpos := hsf t ht
    unfold prefHeight at hpos ⊢; rwa [heq] at hpos

/-- Single-window Terras shift: flipping `{y + 1, y + 2}` shifts `y0Terras` mod `3^K` by
`± 3^{r_y} * 2^{-(y + 3)}`! -/
private lemma y0Terras_flipSingle_w271 (L B K y : ℕ) (hBL : B ≤ L)
    (b : Fin B → Bool) (suf : Fin (L - B) → Bool)
    (hact : isActiveWin9 b y) (hK_eq : K = countTrue suf + countTrue b) :
    let Z := assembleZ L B hBL b suf
    let Z' := assembleZ L B hBL (flipOn b {y}) suf
    let r_y := (Finset.univ.filter (fun i : Fin B => i.val ≤ y ∧ b i = true)).card
    let σ : ℤ := if b ⟨y + 1, by have := hact.2.1; omega⟩ = false then 1 else -1
    (y0Terras Z' : ZMod (3 ^ K)) = (y0Terras Z : ZMod (3 ^ K)) +
      (σ : ZMod (3 ^ K)) * (3 : ZMod (3 ^ K)) ^ r_y * (((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹) := by
  intro Z Z' r_y σ
  have hy3 : y + 3 < B := hact.2.1
  have hcnt_b : countTrue (flipOn b {y}) = countTrue b :=
    (flipOn_preserves_stats_w271 b {y} (by simpa using hact)).1
  have hcntZ : countTrue Z = K := by rw [countTrue_assembleZ_w271]; omega
  have hcntZ' : countTrue Z' = K := by rw [countTrue_assembleZ_w271, hcnt_b]; omega
  have hy0Z : (y0Terras Z : ZMod (3 ^ K)) =
      (carryTerras Z : ZMod (3 ^ K)) * (((2 : ZMod (3 ^ K))⁻¹) ^ L) := by
    unfold y0Terras; rw [hcntZ]; exact ZMod.natCast_zmod_val _
  have hy0Z' : (y0Terras Z' : ZMod (3 ^ K)) =
      (carryTerras Z' : ZMod (3 ^ K)) * (((2 : ZMod (3 ^ K))⁻¹) ^ L) := by
    unfold y0Terras; rw [hcntZ']; exact ZMod.natCast_zmod_val _
  rw [hy0Z, hy0Z']
  set i₁ : Fin L := ⟨L - 1 - (y + 2), by omega⟩
  set i₂ : Fin L := ⟨L - 1 - (y + 1), by omega⟩
  have hi12 : i₁.val + 1 = i₂.val := by dsimp [i₁, i₂]; omega
  have hne12 : i₁ ≠ i₂ := fun h => by have := congrArg Fin.val h; omega
  have hZ_i1 : Z i₁ = b ⟨y + 2, by omega⟩ := by
    have hnlt : ¬ (i₁.val < L - B) := by dsimp [i₁]; omega
    simp only [Z, assembleZ, hnlt, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp [i₁]; omega)
  have hZ_i2 : Z i₂ = b ⟨y + 1, by omega⟩ := by
    have hnlt : ¬ (i₂.val < L - B) := by dsimp [i₂]; omega
    simp only [Z, assembleZ, hnlt, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp [i₂]; omega)
  have hZ'_i1 : Z' i₁ = !(b ⟨y + 2, by omega⟩) := by
    have hnlt : ¬ (i₁.val < L - B) := by dsimp [i₁]; omega
    simp only [Z', assembleZ, hnlt, ↓reduceDIte]
    have hidx : (⟨L - 1 - i₁.val, by omega⟩ : Fin B) = ⟨y + 2, by omega⟩ := Fin.ext (by dsimp [i₁]; omega)
    rw [hidx]; unfold flipOn; simp
  have hZ'_i2 : Z' i₂ = !(b ⟨y + 1, by omega⟩) := by
    have hnlt : ¬ (i₂.val < L - B) := by dsimp [i₂]; omega
    simp only [Z', assembleZ, hnlt, ↓reduceDIte]
    have hidx : (⟨L - 1 - i₂.val, by omega⟩ : Fin B) = ⟨y + 1, by omega⟩ := Fin.ext (by dsimp [i₂]; omega)
    rw [hidx]; unfold flipOn; simp
  have hZ_eq_other : ∀ i : Fin L, i ≠ i₁ → i ≠ i₂ → Z' i = Z i := by
    intro i h1 h2; dsimp only [Z, Z', assembleZ]
    split_ifs with hlt
    · rfl
    · unfold flipOn
      have hnot : ¬ (∃ z ∈ ({y} : Finset ℕ), L - 1 - i.val = z + 1 ∨ L - 1 - i.val = z + 2) := by
        rintro ⟨z, hz, heq | heq⟩
        · rw [Finset.mem_singleton] at hz; subst hz
          exact h2 (Fin.ext (by dsimp [i₂]; omega))
        · rw [Finset.mem_singleton] at hz; subst hz
          exact h1 (Fin.ext (by dsimp [i₁]; omega))
      rw [ite_eq_right hnot]
  have hne_b := hact.2.2.2.2.2.2.2.2.1
  have hpref_other : ∀ i : Fin L, i ≠ i₁ → i ≠ i₂ → countTruePrefix Z' i.val = countTruePrefix Z i.val := by
    intro i h1 h2; unfold countTruePrefix
    by_cases hlt : i.val < i₁.val
    · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun hj => ?_
      rw [hZ_eq_other j (fun h => by rw [h] at hj; omega) (fun h => by rw [h] at hj; omega)]
    · have hgt : i₂.val < i.val := by
        have h1v : i.val ≠ i₁.val := fun h => h1 (Fin.ext h)
        have h2v : i.val ≠ i₂.val := fun h => h2 (Fin.ext h)
        omega
      -- Swap `i₁ ↔ i₂` bijection!
      let sw : Fin L → Fin L := fun j => if j = i₁ then i₂ else if j = i₂ then i₁ else j
      refine Finset.card_bij (fun j _ => sw j) ?_ ?_ ?_
      · intro j hj; have ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · dsimp only [sw]; split_ifs <;> omega
        · dsimp only [sw]; split_ifs with hc1 hc2
          · subst hc1; rw [hZ'_i1] at hj2; rw [hZ_i2]
            cases hb1 : b ⟨y + 1, by omega⟩ <;> cases hb2 : b ⟨y + 2, by omega⟩ <;> simp_all
          · subst hc2; rw [hZ'_i2] at hj2; rw [hZ_i1]
            cases hb1 : b ⟨y + 1, by omega⟩ <;> cases hb2 : b ⟨y + 2, by omega⟩ <;> simp_all
          · rwa [hZ_eq_other j hc1 hc2] at hj2
      · intro j₁ _ j₂ _ heq
        have hinv : ∀ j : Fin L, sw (sw j) = j := fun j => by
          dsimp only [sw]; split_ifs with h1 h2 <;> simp_all [hne12.symm]
        rw [← hinv j₁, ← hinv j₂, heq]
      · intro j hj; have ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
        have hinv : ∀ u : Fin L, sw (sw u) = u := fun u => by
          dsimp only [sw]; split_ifs with h1 h2 <;> simp_all [hne12.symm]
        refine ⟨sw j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hinv j⟩
        · dsimp only [sw]; split_ifs <;> omega
        · dsimp only [sw]; split_ifs with hc1 hc2
          · subst hc1; rw [hZ_i1] at hj2; rw [hZ'_i2]
            cases hb1 : b ⟨y + 1, by omega⟩ <;> cases hb2 : b ⟨y + 2, by omega⟩ <;> simp_all
          · subst hc2; rw [hZ_i2] at hj2; rw [hZ'_i1]
            cases hb1 : b ⟨y + 1, by omega⟩ <;> cases hb2 : b ⟨y + 2, by omega⟩ <;> simp_all
          · rw [hZ_eq_other j hc1 hc2]; exact hj2
  -- Compute `K - 1 - countTruePrefix Z i₁.val = r_y` (and `countTruePrefix Z' i₁.val = countTruePrefix Z i₁.val`).
  have hpref_i1_eq : countTruePrefix Z' i₁.val = countTruePrefix Z i₁.val := by
    unfold countTruePrefix; congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun hj => ?_
    rw [hZ_eq_other j (fun h => by rw [h] at hj; omega) (fun h => by rw [h] at hj; omega)]
  have hK_sub_c : K - 1 - countTruePrefix Z i₁.val = r_y := by
    -- `K = countTruePrefix Z i₁.val + 1 + #{j > i₂ : Z j = true}`, and `#{j > i₂ : Z j = true} = r_y`!
    have hbij_gt : (Finset.univ.filter (fun j : Fin L => i₂.val < j.val ∧ Z j = true)).card = r_y := by
      symm; refine Finset.card_bij (fun k _ => ⟨L - 1 - k.val, by omega⟩) ?_ ?_ ?_
      · intro k hk; have ⟨hk1, hk2⟩ := (Finset.mem_filter.mp hk).2
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, by dsimp [i₂]; omega, ?_⟩
        have hnlt : ¬ (L - 1 - k.val < L - B) := by omega
        simp only [Z, assembleZ, hnlt, ↓reduceDIte]
        have hidx : (⟨L - 1 - (L - 1 - k.val), by omega⟩ : Fin B) = k := Fin.ext (by dsimp only; omega)
        rwa [hidx]
      · intro k₁ _ k₂ _ heq; exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
      · intro j hj; have ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
        have hnlt : ¬ (j.val < L - B) := by dsimp [i₂] at hj1; omega
        simp only [Z, assembleZ, hnlt, ↓reduceDIte] at hj2
        refine ⟨⟨L - 1 - j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [i₂] at hj1 ⊢; omega, hj2⟩, ?_⟩
        ext; dsimp; omega
    have hmid : (Finset.univ.filter (fun j : Fin L => (j = i₁ ∨ j = i₂) ∧ Z j = true)).card = 1 := by
      cases hb1 : b ⟨y + 1, _⟩ <;> cases hb2 : b ⟨y + 2, _⟩
      · exact absurd (hb1.trans hb2.symm) hne_b
      · have heq : Finset.univ.filter (fun j : Fin L => (j = i₁ ∨ j = i₂) ∧ Z j = true) = {i₁} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, htr⟩; rfl; rw [hZ_i2, hb1] at htr; cases htr
          · rintro rfl; exact ⟨Or.inl rfl, by rw [hZ_i1, hb2]⟩
        rw [heq, Finset.card_singleton]
      · have heq : Finset.univ.filter (fun j : Fin L => (j = i₁ ∨ j = i₂) ∧ Z j = true) = {i₂} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, htr⟩; rw [hZ_i1, hb2] at htr; cases htr; rfl
          · rintro rfl; exact ⟨Or.inr rfl, by rw [hZ_i2, hb1]⟩
        rw [heq, Finset.card_singleton]
      · exact absurd (hb1.trans hb2.symm) hne_b
    have htot : countTruePrefix Z i₁.val + 1 + r_y = K := by
      rw [← hcntZ, ← hbij_gt, ← hmid]; unfold countTrue countTruePrefix
      rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
      · congr 1; ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
        · intro h
          by_cases h1 : j.val < i₁.val
          · left; left; exact ⟨h1, h⟩
          · by_cases h2 : j.val = i₁.val
            · left; right; exact ⟨Or.inl (Fin.ext h2), h⟩
            · by_cases h3 : j.val = i₂.val
              · left; right; exact ⟨Or.inr (Fin.ext h3), h⟩
              · right; exact ⟨by omega, h⟩
      · rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
        rcases h1 with ⟨_, hlt, _⟩ | ⟨_, rfl | rfl, _⟩ <;> omega
      · rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_filter] at h1 h2
        rcases h2.2.1 with rfl | rfl <;> omega
    omega
  -- Split `carryTerras Z'` and `carryTerras Z` into `{i₁, i₂}` + complement!
  have hcarry_diff : (carryTerras Z' : ℤ) - (carryTerras Z : ℤ) =
      σ * (3 : ℤ) ^ r_y * (2 : ℤ) ^ i₁.val := by
    unfold carryTerras; push_cast
    rw [← Finset.sum_sub_distrib]
    have hsplit : ∀ f : Fin L → ℤ,
        ∑ i : Fin L, f i = f i₁ + f i₂ + ∑ i ∈ (Finset.univ.erase i₁).erase i₂, f i := by
      intro f
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ i₂⟩), add_assoc]
    rw [hsplit]
    have hrest0 : ∑ i ∈ (Finset.univ.erase i₁).erase i₂,
        ((if Z' i = true then (3 : ℤ) ^ (countTrue Z' - 1 - countTruePrefix Z' i.val) * (2 : ℤ) ^ i.val else 0) -
         (if Z i = true then (3 : ℤ) ^ (countTrue Z - 1 - countTruePrefix Z i.val) * (2 : ℤ) ^ i.val else 0)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have h2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
      have h1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [hZ_eq_other i h1 h2, hcntZ', hcntZ, hpref_other i h1 h2, sub_self]
    rw [hrest0, add_zero, hcntZ', hcntZ]
    -- Compute `countTruePrefix` at `i₂` for both `Z` and `Z'`.
    have hpref_i2_of : ∀ (f : Fin L → Bool), f i₁ = false → countTruePrefix f i₂.val = countTruePrefix f i₁.val := by
      intro f hf; unfold countTruePrefix; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨h1, h2⟩; refine ⟨?_, h2⟩
        by_contra hge; have heq : j = i₁ := Fin.ext (by omega)
        rw [heq, hf] at h2; cases h2
      · intro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    have h2pow : (2 : ℤ) ^ i₂.val = 2 * (2 : ℤ) ^ i₁.val := by rw [← hi12, pow_succ']
    cases hb1 : b ⟨y + 1, _⟩ <;> cases hb2 : b ⟨y + 2, _⟩
    · exact absurd (hb1.trans hb2.symm) hne_b
    · have hσ : σ = 1 := by simp [σ, hb1]
      have hZi1 : Z i₁ = true := by rw [hZ_i1, hb2]
      have hZi2 : Z i₂ = false := by rw [hZ_i2, hb1]
      have hZ'i1 : Z' i₁ = false := by rw [hZ'_i1, hb2]; rfl
      have hZ'i2 : Z' i₂ = true := by rw [hZ'_i2, hb1]; rfl
      rw [hσ, hZi1, hZi2, hZ'i1, hZ'i2, hpref_i2_of Z' hZ'i1, hpref_i1_eq, hK_sub_c, h2pow]; simp; ring
    · have hσ : σ = -1 := by simp [σ, hb1]
      have hZi1 : Z i₁ = false := by rw [hZ_i1, hb2]
      have hZi2 : Z i₂ = true := by rw [hZ_i2, hb1]
      have hZ'i1 : Z' i₁ = true := by rw [hZ'_i1, hb2]; rfl
      have hZ'i2 : Z' i₂ = false := by rw [hZ'_i2, hb1]; rfl
      rw [hσ, hZi1, hZi2, hZ'i1, hZ'i2, hpref_i2_of Z hZi1, hpref_i1_eq, hK_sub_c, h2pow]; simp; ring
    · exact absurd (hb1.trans hb2.symm) hne_b
  have hcarry_zmod : (carryTerras Z' : ZMod (3 ^ K)) =
      (carryTerras Z : ZMod (3 ^ K)) + (σ : ZMod (3 ^ K)) * (3 : ZMod (3 ^ K)) ^ r_y * (2 : ZMod (3 ^ K)) ^ i₁.val := by
    have hz : (((carryTerras Z' : ℤ) - (carryTerras Z : ℤ) : ℤ) : ZMod (3 ^ K)) =
        (((σ * (3 : ℤ) ^ r_y * (2 : ℤ) ^ i₁.val : ℤ)) : ZMod (3 ^ K)) :=
      congrArg (fun x : ℤ => (x : ZMod (3 ^ K))) hcarry_diff
    push_cast at hz; exact eq_add_of_sub_eq' hz
  have hu2 : IsUnit (2 : ZMod (3 ^ K)) :=
    (ZMod.isUnit_iff_coprime 2 (3 ^ K)).mpr ((by decide : Nat.Coprime 2 3).pow_right K)
  have h2_cancel : (2 : ZMod (3 ^ K)) ^ i₁.val * ((2 : ZMod (3 ^ K))⁻¹) ^ L =
      ((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹ := by
    have hL_split : L = i₁.val + (y + 3) := by dsimp [i₁]; omega
    have hL_pow : ((2 : ZMod (3 ^ K))⁻¹) ^ L =
        ((2 : ZMod (3 ^ K))⁻¹) ^ i₁.val * ((2 : ZMod (3 ^ K))⁻¹) ^ (y + 3) := by
      rw [← pow_add, ← hL_split]
    rw [hL_pow, ← mul_assoc, ← mul_pow, ZMod.mul_inv_of_unit _ hu2, one_pow, one_mul]
    apply (hu2.pow (y + 3)).mul_left_cancel
    rw [← mul_pow, ZMod.mul_inv_of_unit _ hu2, one_pow, ZMod.mul_inv_of_unit _ (hu2.pow (y + 3))]
  rw [hcarry_zmod, add_mul, mul_assoc, mul_assoc, h2_cancel, ← mul_assoc]

/-- Multi-window Terras shift: `flipOn b T` adds `∑_{y ∈ T} σ_y * 3^{r_y} * 2^{-(y+3)}` to `y0Terras` mod `3^K`! -/
private lemma y0Terras_flipOn_w271 (L B K : ℕ) (hBL : B ≤ L)
    (b : Fin B → Bool) (suf : Fin (L - B) → Bool) (T : Finset ℕ)
    (hT : ∀ y ∈ T, isActiveWin9 b y) (hK_eq : K = countTrue suf + countTrue b) :
    (y0Terras (assembleZ L B hBL (flipOn b T) suf) : ZMod (3 ^ K)) =
    (y0Terras (assembleZ L B hBL b suf) : ZMod (3 ^ K)) +
    ∑ y ∈ T, ((if ∃ h : y + 1 < B, b ⟨y + 1, h⟩ = false then (1 : ℤ) else -1 : ℤ) : ZMod (3 ^ K)) *
      (3 : ZMod (3 ^ K)) ^ (Finset.univ.filter (fun i : Fin B => i.val ≤ y ∧ b i = true)).card *
      (((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹) := by
  induction T using Finset.induction_on with
  | empty =>
    have hf0 : flipOn b ∅ = b := by ext i; unfold flipOn; simp
    rw [hf0, Finset.sum_empty, add_zero]
  | @insert y T' hyT' ih =>
    have hT' : ∀ z ∈ T', isActiveWin9 b z := fun z hz => hT z (Finset.mem_insert_of_mem hz)
    have hact_y : isActiveWin9 b y := hT y (Finset.mem_insert_self y T')
    have hflip_step : flipOn b (insert y T') = flipOn (flipOn b T') {y} := by
      ext i; unfold flipOn
      by_cases hiy : i.val = y + 1 ∨ i.val = y + 2
      · have hnotT' : ¬ (∃ z ∈ T', i.val = z + 1 ∨ i.val = z + 2) := by
          rintro ⟨z, hz, hiz⟩
          have hgap := isActiveWin9_disjoint_w271 b y z hact_y (hT' z hz) (fun h => hyT' (h ▸ hz))
          rcases hiy with h1 | h1 <;> rcases hiz with h2 | h2 <;> omega
        simp [hiy, hnotT']
      · have hiff : (∃ z ∈ insert y T', i.val = z + 1 ∨ i.val = z + 2) ↔
            (∃ z ∈ T', i.val = z + 1 ∨ i.val = z + 2) := by
          constructor
          · rintro ⟨z, hz, hiz⟩
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact absurd hiz hiy
            · exact ⟨z, hz', hiz⟩
          · rintro ⟨z, hz, hiz⟩; exact ⟨z, Finset.mem_insert_of_mem hz, hiz⟩
        have hnoty : ¬ (∃ z ∈ ({y} : Finset ℕ), i.val = z + 1 ∨ i.val = z + 2) := by
          simpa using hiy
        simp only [hnoty, ↓reduceIte, hiff]
    have hact_y' : isActiveWin9 (flipOn b T') y := (isActiveWin9_flipOn_iff_w271 b T' hT' y).mpr hact_y
    have hK' : K = countTrue suf + countTrue (flipOn b T') := by
      rw [(flipOn_preserves_stats_w271 b T' hT').1]; exact hK_eq
    rw [hflip_step, y0Terras_flipSingle_w271 L B K y hBL (flipOn b T') suf hact_y' hK', ih hT',
      Finset.sum_insert hyT']
    -- Show `flipOn b T'` has the same `r_y` and same bit at `y + 1` as `b`!
    have hry_eq : (Finset.univ.filter (fun i : Fin B => i.val ≤ y ∧ flipOn b T' i = true)).card =
        (Finset.univ.filter (fun i : Fin B => i.val ≤ y ∧ b i = true)).card := by
      have hstats := (flipOn_preserves_stats_w271 b (insert y T') hT).2.2.1 y (Finset.mem_insert_self y T')
      -- Also `flipOn b (insert y T')` agrees with `flipOn b T'` on `i.val ≤ y`!
      have hle_eq : ∀ i : Fin B, i.val ≤ y → flipOn b (insert y T') i = flipOn b T' i := by
        intro i hi; rw [hflip_step]; unfold flipOn
        have hnot : ¬ (∃ z ∈ ({y} : Finset ℕ), i.val = z + 1 ∨ i.val = z + 2) := by
          simp only [Finset.mem_singleton, exists_eq_left]; omega
        rw [ite_eq_right hnot]
      rw [← hstats]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun hi => by rw [hle_eq i hi]
    have hb1_eq : flipOn b T' ⟨y + 1, by have := hact_y.2.1; omega⟩ = b ⟨y + 1, by have := hact_y.2.1; omega⟩ := by
      unfold flipOn
      have hnot : ¬ (∃ z ∈ T', y + 1 = z + 1 ∨ y + 1 = z + 2) := by
        rintro ⟨z, hz, h | h⟩
        · have h_eq : y = z := by omega
          exact hyT' (h_eq.symm ▸ hz)
        · have := isActiveWin9_disjoint_w271 b y z hact_y (hT' z hz) (fun heq => hyT' (heq ▸ hz)); omega
      rw [ite_eq_right hnot]
    have hcond_eq : (if flipOn b T' ⟨y + 1, by have := hact_y.2.1; omega⟩ = false then (1 : ℤ) else -1) =
        (if ∃ h : y + 1 < B, b ⟨y + 1, h⟩ = false then (1 : ℤ) else -1) := by
      rw [hb1_eq]; by_cases hb : b ⟨y + 1, by have := hact_y.2.1; omega⟩ = false
      · simp [hb, show y + 1 < B by have := hact_y.2.1; omega]
      · simp [hb]
    rw [hry_eq, hcond_eq]; ring

/-- 5-line Reciprocity Cosine Difference Lemma (`q = 2^n`, `m = 3^K`). -/
private lemma reciprocity_cos_diff_w271 (E K R_pow v y r_y : ℕ) (ξ c_odd : ℤ)
    (hK : 1 ≤ K) (_hn_lo : 1 ≤ y + 3 + R_pow - v) (hn_hi : y + 3 + R_pow - v ≤ E)
    (hv_le : v ≤ y + 3 + R_pow)
    (hcong : (2 : ZMod (3 ^ K)) ^ R_pow * (ξ : ZMod (3 ^ K)) =
      (c_odd : ZMod (3 ^ K)) * (2 : ZMod (3 ^ K)) ^ v) :
    let n := y + 3 + R_pow - v
    let z₀ : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ K
    let u_inv := (((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val
    |(|Real.cos (Real.pi * ((ξ : ℝ) * (3 : ℝ) ^ r_y * (u_inv : ℝ) / (3 ^ K : ℝ)))| -
      |Real.cos (Real.pi * ((c_odd * (3 : ℤ) ^ r_y : ℤ) : ℝ) * (z₀.val : ℝ) / (2 ^ n : ℝ))|)| ≤
    4 * |(c_odd : ℝ)| * (3 : ℝ) ^ r_y / (3 : ℝ) ^ K := by
  intro n z₀ u_inv
  have h3K_pos : 0 < 3 ^ K := by positivity
  have h2n_pos : 0 < 2 ^ n := by positivity
  have h2E_pos : 0 < 2 ^ E := by positivity
  have : NeZero (3 ^ K) := ⟨h3K_pos.ne'⟩
  have : NeZero (2 ^ n) := ⟨h2n_pos.ne'⟩
  have : NeZero (2 ^ E) := ⟨h2E_pos.ne'⟩
  have hu2_3K : IsUnit (2 : ZMod (3 ^ K)) :=
    (ZMod.isUnit_iff_coprime 2 (3 ^ K)).mpr ((by decide : Nat.Coprime 2 3).pow_right K)
  have hu3_2n : IsUnit (3 : ZMod (2 ^ n)) :=
    (ZMod.isUnit_iff_coprime 3 (2 ^ n)).mpr ((by decide : Nat.Coprime 3 2).pow_right n)
  -- Step 1: `ξ * (2^{y+3})⁻¹ = c_odd * (2^n)⁻¹` in `ZMod (3^K)`.
  have hstep1 : (ξ : ZMod (3 ^ K)) * ((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹ =
      (c_odd : ZMod (3 ^ K)) * ((2 : ZMod (3 ^ K)) ^ n)⁻¹ := by
    have hpow_eq : (2 : ZMod (3 ^ K)) ^ (y + 3) * (2 : ZMod (3 ^ K)) ^ R_pow =
        (2 : ZMod (3 ^ K)) ^ n * (2 : ZMod (3 ^ K)) ^ v := by
      rw [← pow_add, ← pow_add]; congr 1; dsimp [n]; omega
    have hu_lhs : IsUnit ((2 : ZMod (3 ^ K)) ^ (y + 3) * (2 : ZMod (3 ^ K)) ^ R_pow) :=
      (hu2_3K.pow _).mul (hu2_3K.pow _)
    have hmul : ((2 : ZMod (3 ^ K)) ^ (y + 3) * (2 : ZMod (3 ^ K)) ^ R_pow) *
        ((ξ : ZMod (3 ^ K)) * ((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹) =
        ((2 : ZMod (3 ^ K)) ^ (y + 3) * (2 : ZMod (3 ^ K)) ^ R_pow) *
        ((c_odd : ZMod (3 ^ K)) * ((2 : ZMod (3 ^ K)) ^ n)⁻¹) := by
      have hl : ((2 : ZMod (3 ^ K)) ^ (y + 3) * (2 : ZMod (3 ^ K)) ^ R_pow) *
          ((ξ : ZMod (3 ^ K)) * ((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹) =
          (2 : ZMod (3 ^ K)) ^ R_pow * (ξ : ZMod (3 ^ K)) := by
        calc _ = ((2 : ZMod (3 ^ K)) ^ (y + 3) * ((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹) *
              ((2 : ZMod (3 ^ K)) ^ R_pow * (ξ : ZMod (3 ^ K))) := by ring
          _ = 1 * _ := by rw [ZMod.mul_inv_of_unit _ (hu2_3K.pow _)]
          _ = _ := one_mul _
      have hr : ((2 : ZMod (3 ^ K)) ^ (y + 3) * (2 : ZMod (3 ^ K)) ^ R_pow) *
          ((c_odd : ZMod (3 ^ K)) * ((2 : ZMod (3 ^ K)) ^ n)⁻¹) =
          (c_odd : ZMod (3 ^ K)) * (2 : ZMod (3 ^ K)) ^ v := by
        rw [hpow_eq]
        calc _ = ((2 : ZMod (3 ^ K)) ^ n * ((2 : ZMod (3 ^ K)) ^ n)⁻¹) *
              ((c_odd : ZMod (3 ^ K)) * (2 : ZMod (3 ^ K)) ^ v) := by ring
          _ = 1 * _ := by rw [ZMod.mul_inv_of_unit _ (hu2_3K.pow _)]
          _ = _ := one_mul _
      rw [hl, hr]; exact hcong
    exact hu_lhs.mul_left_cancel hmul
  -- Step 2: 5-line reciprocity for `w_inv = ((2^n : ZMod (3^K))⁻¹).val`: `2^n * w_inv = 1 + w_rec * 3^K`.
  set w_inv : ℕ := (((2 : ZMod (3 ^ K)) ^ n)⁻¹).val
  have hw_mul : ((2 ^ n * w_inv : ℕ) : ZMod (3 ^ K)) = 1 := by
    push_cast; dsimp only [w_inv]; rw [ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ (hu2_3K.pow n)]
  have hw_pos : 1 ≤ 2 ^ n * w_inv := by
    by_contra h0; have hz : 2 ^ n * w_inv = 0 := by omega
    rw [hz, Nat.cast_zero] at hw_mul
    have : Fact (1 < 3 ^ K) := ⟨by have : 3 ≤ 3 ^ K := le_self_pow₀ (by norm_num) (by omega); omega⟩
    have hv := congrArg ZMod.val hw_mul
    rw [ZMod.val_zero, ZMod.val_one] at hv; omega
  have hdvd_3K : 3 ^ K ∣ (2 ^ n * w_inv - 1) := by
    have h0 : ((2 ^ n * w_inv - 1 : ℕ) : ZMod (3 ^ K)) = 0 := by
      rw [Nat.cast_sub hw_pos, hw_mul, Nat.cast_one, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ _).mp h0
  obtain ⟨w_rec, hw_rec⟩ := hdvd_3K
  have hrec_eq : 2 ^ n * w_inv = 1 + w_rec * 3 ^ K := by rw [mul_comm w_rec]; omega
  -- Step 3: `w_rec ≡ z₀.val (mod 2^n)`.
  have hw_mod_2n : (w_rec : ZMod (2 ^ n)) = (z₀.val : ZMod (2 ^ n)) := by
    have hz_cast : (z₀.val : ZMod (2 ^ n)) = -((3 : ZMod (2 ^ n))⁻¹) ^ K := by
      have hdvd : 2 ^ n ∣ 2 ^ E := pow_dvd_pow 2 hn_hi
      have h1 := map_natCast (ZMod.castHom hdvd (ZMod (2 ^ n))) z₀.val
      rw [ZMod.natCast_zmod_val] at h1
      rw [← h1]; dsimp only [z₀]
      rw [map_neg, map_pow]
      have hinv : ZMod.castHom hdvd (ZMod (2 ^ n)) ((3 : ZMod (2 ^ E))⁻¹) = (3 : ZMod (2 ^ n))⁻¹ := by
        have hu3E : IsUnit (3 : ZMod (2 ^ E)) :=
          (ZMod.isUnit_iff_coprime 3 (2 ^ E)).mpr ((by decide : Nat.Coprime 3 2).pow_right E)
        apply hu3_2n.mul_left_cancel
        have h3 := congrArg (ZMod.castHom hdvd (ZMod (2 ^ n))) (ZMod.mul_inv_of_unit (3 : ZMod (2 ^ E)) hu3E)
        rw [map_mul, map_one, map_ofNat] at h3
        rw [h3, ZMod.mul_inv_of_unit _ hu3_2n]
      rw [hinv]
    rw [hz_cast]
    have hmul3 : (w_rec : ZMod (2 ^ n)) * (3 : ZMod (2 ^ n)) ^ K = -1 := by
      have h := congrArg (fun m : ℕ => (m : ZMod (2 ^ n))) hrec_eq
      push_cast at h
      rw [show (2 : ZMod (2 ^ n)) ^ n = ((2 ^ n : ℕ) : ZMod (2 ^ n)) by push_cast; rfl,
        ZMod.natCast_self, zero_mul] at h
      exact eq_neg_of_add_eq_zero_right h.symm
    have := congrArg (· * ((3 : ZMod (2 ^ n))⁻¹) ^ K) hmul3
    rw [mul_assoc, ← mul_pow, ZMod.mul_inv_of_unit _ hu3_2n, one_pow, mul_one, neg_one_mul] at this
    exact this
  -- Step 4: Difference of angles modulo `ℤ` equals `c_odd * 3^{r_y} / (2^n * 3^K)`!
  have hint_diff : ∃ k : ℤ,
      ((ξ : ℝ) * (3 : ℝ) ^ r_y * (u_inv : ℝ) / (3 ^ K : ℝ)) -
      (((c_odd * (3 : ℤ) ^ r_y : ℤ) : ℝ) * (z₀.val : ℝ) / (2 ^ n : ℝ)) =
      (k : ℝ) + ((c_odd : ℝ) * (3 : ℝ) ^ r_y) / ((2 ^ n : ℝ) * (3 ^ K : ℝ)) := by
    have hd1 : ((3 ^ K : ℕ) : ℤ) ∣ (ξ * (u_inv : ℤ) - c_odd * (w_inv : ℤ)) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast; dsimp only [u_inv, w_inv]
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hstep1, sub_self]
    obtain ⟨k₁, hk₁⟩ := hd1
    have hd2 : ((2 ^ n : ℕ) : ℤ) ∣ ((w_rec : ℤ) - (z₀.val : ℤ)) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast; exact sub_eq_zero.mpr hw_mod_2n
    obtain ⟨k₂, hk₂⟩ := hd2
    refine ⟨k₁ * (3 : ℤ) ^ r_y + c_odd * (3 : ℤ) ^ r_y * k₂, ?_⟩
    have hrec_R : (w_inv : ℝ) / (3 ^ K : ℝ) = (w_rec : ℝ) / (2 ^ n : ℝ) + 1 / ((2 ^ n : ℝ) * (3 ^ K : ℝ)) := by
      have hR : (2 ^ n : ℝ) * (w_inv : ℝ) = 1 + (w_rec : ℝ) * (3 ^ K : ℝ) := by exact_mod_cast hrec_eq
      field_simp [(by positivity : (3 ^ K : ℝ) ≠ 0), (by positivity : (2 ^ n : ℝ) ≠ 0)]
      linarith
    have hk1_R : (ξ : ℝ) * (u_inv : ℝ) = (c_odd : ℝ) * (w_inv : ℝ) + (3 ^ K : ℝ) * (k₁ : ℝ) := by
      have h1 : (ξ : ℝ) * (u_inv : ℝ) - (c_odd : ℝ) * (w_inv : ℝ) = (3 ^ K : ℝ) * (k₁ : ℝ) := by
        exact_mod_cast hk₁
      linarith
    have hk2_R : (w_rec : ℝ) = (z₀.val : ℝ) + (2 ^ n : ℝ) * (k₂ : ℝ) := by
      have h2 : (w_rec : ℝ) - (z₀.val : ℝ) = (2 ^ n : ℝ) * (k₂ : ℝ) := by exact_mod_cast hk₂
      linarith
    have h1 : (ξ : ℝ) * (3 : ℝ) ^ r_y * (u_inv : ℝ) / (3 ^ K : ℝ) =
        (k₁ : ℝ) * (3 : ℝ) ^ r_y + (c_odd : ℝ) * (3 : ℝ) ^ r_y * ((w_inv : ℝ) / (3 ^ K : ℝ)) := by
      have h3K_ne : (3 ^ K : ℝ) ≠ 0 := by positivity
      calc (ξ : ℝ) * (3 : ℝ) ^ r_y * (u_inv : ℝ) / (3 ^ K : ℝ)
          = ((ξ : ℝ) * (u_inv : ℝ)) * (3 : ℝ) ^ r_y / (3 ^ K : ℝ) := by ring
        _ = ((c_odd : ℝ) * (w_inv : ℝ) + (3 ^ K : ℝ) * (k₁ : ℝ)) * (3 : ℝ) ^ r_y / (3 ^ K : ℝ) := by rw [hk1_R]
        _ = _ := by field_simp [h3K_ne]; ring
    rw [h1, hrec_R, hk2_R]; push_cast
    field_simp [(by positivity : (2 ^ n : ℝ) ≠ 0), (by positivity : (3 ^ K : ℝ) ≠ 0)]; ring
  obtain ⟨k, hk⟩ := hint_diff
  set θ₁ : ℝ := (ξ : ℝ) * (3 : ℝ) ^ r_y * (u_inv : ℝ) / (3 ^ K : ℝ)
  set θ₂ : ℝ := ((c_odd * (3 : ℤ) ^ r_y : ℤ) : ℝ) * (z₀.val : ℝ) / (2 ^ n : ℝ)
  set δ : ℝ := ((c_odd : ℝ) * (3 : ℝ) ^ r_y) / ((2 ^ n : ℝ) * (3 ^ K : ℝ))
  have hθ1 : θ₁ = θ₂ + (k : ℝ) + δ := by linarith
  have hcos_per : |Real.cos (Real.pi * (θ₂ + (k : ℝ)))| = |Real.cos (Real.pi * θ₂)| := by
    rw [mul_add, mul_comm Real.pi (k : ℝ), Real.cos_add_int_mul_pi, abs_mul]
    have h1 : |(-1 : ℝ) ^ k| = 1 := by
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [show m + m = 2 * m by omega, zpow_mul, zpow_two]; norm_num
      · rw [zpow_add₀ (by norm_num), zpow_mul, zpow_two, zpow_one]; norm_num
    rw [h1, one_mul]
  have hθ2_eq : Real.pi * ((c_odd * (3 : ℤ) ^ r_y : ℤ) : ℝ) * (z₀.val : ℝ) / (2 ^ n : ℝ) = Real.pi * θ₂ := by
    dsimp [θ₂]; ring
  rw [hθ2_eq, hθ1, ← hcos_per]
  calc |(|Real.cos (Real.pi * (θ₂ + (k : ℝ) + δ))| - |Real.cos (Real.pi * (θ₂ + (k : ℝ)))|)|
      ≤ |Real.cos (Real.pi * (θ₂ + (k : ℝ) + δ)) - Real.cos (Real.pi * (θ₂ + (k : ℝ)))| :=
        abs_abs_sub_abs_le_abs_sub _ _
    _ ≤ |Real.pi * (θ₂ + (k : ℝ) + δ) - Real.pi * (θ₂ + (k : ℝ))| := Real.abs_cos_sub_cos_le _ _
    _ = Real.pi * |δ| := by rw [show Real.pi * (θ₂ + (k : ℝ) + δ) - Real.pi * (θ₂ + (k : ℝ)) = Real.pi * δ by ring,
        abs_mul, abs_of_pos Real.pi_pos]
    _ ≤ 4 * (|(c_odd : ℝ)| * (3 : ℝ) ^ r_y / (3 : ℝ) ^ K) := by
        have hδ : |δ| ≤ |(c_odd : ℝ)| * (3 : ℝ) ^ r_y / (3 : ℝ) ^ K := by
          dsimp only [δ]
          rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ r_y),
            abs_of_pos (by positivity : (0 : ℝ) < (2 ^ n : ℝ) * (3 ^ K : ℝ))]
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          have h2n1 : (1 : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ n)
          nlinarith [show (0 : ℝ) < (3 : ℝ) ^ K by positivity]
        have hpi4 : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
        calc Real.pi * |δ| ≤ 4 * |δ| := mul_le_mul_of_nonneg_right hpi4 (abs_nonneg _)
          _ ≤ 4 * (|(c_odd : ℝ)| * (3 : ℝ) ^ r_y / (3 : ℝ) ^ K) := mul_le_mul_of_nonneg_left hδ (by norm_num)
    _ = 4 * |(c_odd : ℝ)| * (3 : ℝ) ^ r_y / (3 : ℝ) ^ K := by ring

/-- Product Lipschitz inequality for factors in `[0, 1]`: `|∏ a_i - ∏ b_i| ≤ ∑ |a_i - b_i|`. -/
private lemma abs_prod_sub_prod_le_sum_w271 {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have ha' : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1 := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hb' : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1 := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hpa1 : |∏ i ∈ s, a i| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun i hi => (ha' i hi).1)]
      simpa using prod_le_prod_real_w271 s a (fun _ => 1) (fun i hi => (ha' i hi).1) (fun i hi => (ha' i hi).2)
    have hbx1 : |b x| ≤ 1 := by
      have ⟨h1, h2⟩ := hb x (Finset.mem_insert_self x s); rw [abs_of_nonneg h1]; exact h2
    have hsplit : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        (a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [hsplit]
    calc |(a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)|
        ≤ |(a x - b x) * ∏ i ∈ s, a i| + |b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| := abs_add_le _ _
      _ = |a x - b x| * |∏ i ∈ s, a i| + |b x| * |∏ i ∈ s, a i - ∏ i ∈ s, b i| := by rw [abs_mul, abs_mul]
      _ ≤ |a x - b x| * 1 + 1 * ∑ i ∈ s, |a i - b i| :=
          add_le_add (mul_le_mul_of_nonneg_left hpa1 (abs_nonneg _))
            (mul_le_mul hbx1 (ih ha' hb') (abs_nonneg _) (by norm_num))
      _ = |a x - b x| + ∑ i ∈ s, |a i - b i| := by ring

/-- **Master `EKL_set L K` Swap-Hypercube + 5-Line Reciprocity → `YE_polylog` Upper Bound!**
Unifies BOTH main frequencies (`R_pow = R`) and edge frequencies (`R_pow = 0`)! -/
private lemma EKL_swap_reciprocity_YE_bound_w271
    (E L B_end A₀ B_eff R_pow v u : ℕ) (ξ c_odd : ℤ)
    (hL : 100 ≤ L) (hB_half : 2 * B_end ≤ L) (hA0_ge5 : 5 ≤ A₀) (hBeff_lt : B_eff + 3 < B_end)
    (hAB : A₀ ≤ B_eff) (hscale_lo : 1 + v ≤ A₀ + 3 + R_pow) (hscale_hi : B_eff + 3 + R_pow - v ≤ E)
    (hKL : K_star L + u < L) (hu_small : 8 * (u + 1) ^ 2 ≤ L)
    (hcong : (2 : ZMod (3 ^ (K_star L + u))) ^ R_pow * (ξ : ZMod (3 ^ (K_star L + u))) =
      (c_odd : ZMod (3 ^ (K_star L + u))) * (2 : ZMod (3 ^ (K_star L + u))) ^ v) :
    let K := K_star L + u
    let z₀ : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ K
    ‖(1 / ((EKL_set L K).card : ℂ)) *
      ∑ Z ∈ EKL_set L K, eTorus ((ξ : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ))‖ ≤
    800 * YE_polylog E B_end A₀ B_eff R_pow v u c_odd z₀ +
      3200 * (θ_c + 1) * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K := by
  intro K z₀
  obtain ⟨hth_lo, hth_hi, hp_lo, hp_hi, hq_lo, _, _, _⟩ := theta_p_q_brackets_w271
  have hth_pos : 0 < θ_c := by linarith
  have hBL_lt : B_end < L := by omega
  have hBL_le : B_end ≤ L := le_of_lt hBL_lt
  set d₀ : ℝ := (K : ℝ) * θ_c - (L : ℝ)
  set x₀ : ℝ := ((u : ℝ) + 1) * θ_c
  have hd0_lo : (u : ℝ) * θ_c < d₀ := by
    have hceil : (L : ℝ) / θ_c ≤ (K_star L : ℝ) := Nat.le_ceil _
    have hKst : (L : ℝ) ≤ (K_star L : ℝ) * θ_c := (div_le_iff₀ hth_pos).mp hceil
    have hne := K_mul_theta_ne_L_w271 (K_star L) L (by omega)
    have hlt : (L : ℝ) < (K_star L : ℝ) * θ_c := lt_of_le_of_ne hKst hne.symm
    dsimp only [d₀, K]; push_cast; linarith
  have hd0_pos : 0 < d₀ := lt_of_le_of_lt (by positivity) hd0_lo
  have hd0_hi : d₀ < x₀ := by
    have hlt : (K_star L : ℝ) < (L : ℝ) / θ_c + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (K_star L : ℝ) * θ_c < (L : ℝ) + θ_c := by
      have := mul_lt_mul_of_pos_right hlt hth_pos
      rwa [add_mul, div_mul_cancel₀ _ hth_pos.ne', one_mul] at this
    dsimp only [d₀, x₀, K]; push_cast; linarith
  have hK_pos : 1 ≤ K := by
    have : 0 < (K : ℝ) * θ_c := by linarith [show (0 : ℝ) < (L : ℝ) by positivity]
    have hK0 : 0 < (K : ℝ) := pos_of_mul_pos_left this hth_pos.le
    exact_mod_cast Nat.pos_of_ne_zero (by intro h0; rw [h0, Nat.cast_zero] at hK0; linarith)
  have hEKL_prob_pos : 0 < EKL_prob L K := by
    have hlo := (Wave268.SturmianDualBezoutAndZeroLLTBallotRN.theorem_skip_free_cycle_lemma_EKL_lower
      L K (by omega) hKL hd0_pos).2
    exact lt_of_lt_of_le (by positivity) hlo
  -- Constant `bernWeight p_c Z = wK` on `EKL_set L K`!
  set wK : ℝ := p_c ^ K * (1 - p_c) ^ (L - K)
  have hwK_pos : 0 < wK := by dsimp [wK]; exact mul_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _)
  have hEKL_prob_eq : EKL_prob L K = ((EKL_set L K).card : ℝ) * wK := by
    unfold EKL_prob
    have hconst : ∀ Z ∈ EKL_set L K, bernWeight p_c Z = wK := fun Z hZ => by
      have hc := (Finset.mem_filter.mp hZ).2.1
      unfold bernWeight; rw [hc]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  -- Rewrite `(1 / card) * ∑_{Z ∈ EKL_set L K} eTorus(...)` via `(1 / EKL_prob L K) * ∑_{b, suf}`!
  have hrewrite_sum : (1 / ((EKL_set L K).card : ℂ)) *
        ∑ Z ∈ EKL_set L K, eTorus ((ξ : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ)) =
      (1 / (EKL_prob L K : ℂ)) *
        ∑ b : Fin B_end → Bool,
          if countTrue b ≤ K ∧ prefSurv d₀ b then
            (bitProb b : ℂ) * ∑ suf ∈ EKL_set (L - B_end) (K - countTrue b),
              (bernWeight p_c suf : ℂ) *
                eTorus ((ξ : ℝ) * (y0Terras (assembleZ L B_end hBL_le b suf) : ℝ) / (3 ^ K : ℝ))
          else 0 := by
    have hcard_ne : ((EKL_set L K).card : ℂ) ≠ 0 := by
      intro h0
      have h0R : ((EKL_set L K).card : ℝ) = 0 := by exact_mod_cast h0
      rw [h0R, zero_mul] at hEKL_prob_eq; linarith
    have hwK_ne : (wK : ℂ) ≠ 0 := by exact_mod_cast hwK_pos.ne'
    have hprob_eq_C : (EKL_prob L K : ℂ) = ((EKL_set L K).card : ℂ) * (wK : ℂ) := by exact_mod_cast hEKL_prob_eq
    rw [hprob_eq_C, show (1 : ℂ) / (((EKL_set L K).card : ℂ) * (wK : ℂ)) *
        (∑ b : Fin B_end → Bool, if countTrue b ≤ K ∧ prefSurv d₀ b then
          (bitProb b : ℂ) * ∑ suf ∈ EKL_set (L - B_end) (K - countTrue b),
            (bernWeight p_c suf : ℂ) *
              eTorus ((ξ : ℝ) * (y0Terras (assembleZ L B_end hBL_le b suf) : ℝ) / (3 ^ K : ℝ))
         else 0) =
      (1 / ((EKL_set L K).card : ℂ)) * ((1 / (wK : ℂ)) *
        ∑ b : Fin B_end → Bool, if countTrue b ≤ K ∧ prefSurv d₀ b then
          (bitProb b : ℂ) * ∑ suf ∈ EKL_set (L - B_end) (K - countTrue b),
            (bernWeight p_c suf : ℂ) *
              eTorus ((ξ : ℝ) * (y0Terras (assembleZ L B_end hBL_le b suf) : ℝ) / (3 ^ K : ℝ))
         else 0) by ring]
    congr 1
    rw [eq_comm, mul_comm, ← div_eq_mul_one_div, div_eq_iff hwK_ne, Finset.sum_mul]
    -- Bijection `(b, suf) ↦ assembleZ L B_end hBL_le b suf`!
    have hsum_eq : ∑ b : Fin B_end → Bool,
        (if countTrue b ≤ K ∧ prefSurv d₀ b then
          (bitProb b : ℂ) * ∑ suf ∈ EKL_set (L - B_end) (K - countTrue b),
            (bernWeight p_c suf : ℂ) *
              eTorus ((ξ : ℝ) * (y0Terras (assembleZ L B_end hBL_le b suf) : ℝ) / (3 ^ K : ℝ))
         else 0) =
        ∑ p : (Fin B_end → Bool) × (Fin (L - B_end) → Bool),
          if assembleZ L B_end hBL_le p.1 p.2 ∈ EKL_set L K then
            (bernWeight p_c (assembleZ L B_end hBL_le p.1 p.2) : ℂ) *
              eTorus ((ξ : ℝ) * (y0Terras (assembleZ L B_end hBL_le p.1 p.2) : ℝ) / (3 ^ K : ℝ))
          else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : countTrue b ≤ K ∧ prefSurv d₀ b
      · rw [ite_eq_left hb, Finset.mul_sum]
        have hfilt_suf : EKL_set (L - B_end) (K - countTrue b) =
            Finset.univ.filter (fun suf => suf ∈ EKL_set (L - B_end) (K - countTrue b)) := by ext s; simp
        rw [hfilt_suf, Finset.sum_filter]
        refine Finset.sum_congr rfl fun suf _ => ?_
        have hmem_iff := mem_EKL_assembleZ_iff_w271 L B_end K hBL_lt hd0_pos b suf
        by_cases hsuf : suf ∈ EKL_set (L - B_end) (K - countTrue b)
        · have hmem : assembleZ L B_end hBL_le b suf ∈ EKL_set L K := hmem_iff.mpr ⟨hb.1, hb.2, hsuf⟩
          simp only [hsuf, hmem, ↓reduceIte]
          rw [bernWeight_assembleZ_w271 L B_end hBL_le b suf]; push_cast; ring
        · have hnot : assembleZ L B_end hBL_le b suf ∉ EKL_set L K := fun h => hsuf (hmem_iff.mp h).2.2
          simp only [hsuf, hnot, ↓reduceIte]
      · rw [ite_eq_right hb]; symm
        refine Finset.sum_eq_zero fun suf _ => ?_
        have hnot : assembleZ L B_end hBL_le b suf ∉ EKL_set L K := by
          rw [mem_EKL_assembleZ_iff_w271 L B_end K hBL_lt hd0_pos b suf]
          exact fun h => hb ⟨h.1, h.2.1⟩
        simp only [hnot, ↓reduceIte]
    rw [hsum_eq]
    -- Apply `Equiv` `(b, suf) ≃ Fin L → Bool`!
    let eAsm : ((Fin B_end → Bool) × (Fin (L - B_end) → Bool)) ≃ (Fin L → Bool) :=
      { toFun := fun p => assembleZ L B_end hBL_le p.1 p.2
        invFun := fun Z => (fun i => Z ⟨L - 1 - i.val, by omega⟩, fun j => Z ⟨j.val, by omega⟩)
        left_inv := fun ⟨b, suf⟩ => by
          ext i
          · dsimp only [assembleZ]
            have hnlt : ¬ (L - 1 - i.val < L - B_end) := by omega
            simp only [hnlt, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp only; omega)
          · dsimp only [assembleZ]; simp [i.isLt]
        right_inv := fun Z => by
          ext i; dsimp only [assembleZ]; split_ifs with hlt
          · rfl
          · congr 1; exact Fin.ext (by dsimp only; omega) }
    rw [Fintype.sum_equiv eAsm
      (fun p => if assembleZ L B_end hBL_le p.1 p.2 ∈ EKL_set L K then
        (bernWeight p_c (assembleZ L B_end hBL_le p.1 p.2) : ℂ) *
          eTorus ((ξ : ℝ) * (y0Terras (assembleZ L B_end hBL_le p.1 p.2) : ℝ) / (3 ^ K : ℝ)) else 0)
      (fun Z : Fin L → Bool =>
        if Z ∈ EKL_set L K then (bernWeight p_c Z : ℂ) * eTorus ((ξ : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ)) else 0)
      (fun _ => rfl)]
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun Z : Fin L → Bool => Z ∈ EKL_set L K) = EKL_set L K := by
      ext Z; simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun Z hZ => ?_
    have hc := (Finset.mem_filter.mp hZ).2.1
    have hbw : bernWeight p_c Z = wK := by unfold bernWeight; rw [hc]
    rw [hbw]; ring
  rw [hrewrite_sum]
  -- Now apply the 5-line double-counting swap-hypercube identity to the `b`-sum!
  let S_act (b : Fin B_end → Bool) : Finset ℕ := (Finset.Icc A₀ B_eff).filter (fun y => isActiveWin9 b y)
  have hSact_inv : ∀ (b : Fin B_end → Bool) (T : Finset ℕ), T ⊆ S_act b → S_act (flipOn b T) = S_act b := by
    intro b T hT; ext y; simp only [S_act, Finset.mem_filter, Finset.mem_Icc]
    refine and_congr_right fun _ => isActiveWin9_flipOn_iff_w271 b T
      (fun z hz => (Finset.mem_filter.mp (hT hz)).2) y
  let F_b (b : Fin B_end → Bool) : ℂ :=
    if countTrue b ≤ K ∧ prefSurv d₀ b then
      (bitProb b : ℂ) * ∑ suf ∈ EKL_set (L - B_end) (K - countTrue b),
        (bernWeight p_c suf : ℂ) *
          eTorus ((ξ : ℝ) * (y0Terras (assembleZ L B_end hBL_le b suf) : ℝ) / (3 ^ K : ℝ))
    else 0
  have hdouble : ∑ b : Fin B_end → Bool, F_b b =
      ∑ b : Fin B_end → Bool, (1 / (2 ^ (S_act b).card : ℂ)) *
        ∑ T ∈ (S_act b).powerset, F_b (flipOn b T) := by
    calc ∑ b : Fin B_end → Bool, F_b b
        = ∑ b : Fin B_end → Bool, ∑ T ∈ (Finset.Icc A₀ B_eff).powerset,
            if T ⊆ S_act b then (1 / (2 ^ (S_act b).card : ℂ)) * F_b b else 0 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.sum_filter]
          have hfilt : (Finset.Icc A₀ B_eff).powerset.filter (fun T => T ⊆ S_act b) = (S_act b).powerset := by
            ext T; simp only [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨fun h => h.2, fun h => ⟨le_trans h (Finset.filter_subset _ _), h⟩⟩
          rw [hfilt, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
            ← mul_assoc, mul_one_div_cancel (pow_ne_zero _ two_ne_zero : (2 : ℂ) ^ (S_act b).card ≠ 0), one_mul]
      _ = ∑ T ∈ (Finset.Icc A₀ B_eff).powerset, ∑ b : Fin B_end → Bool,
            if T ⊆ S_act b then (1 / (2 ^ (S_act b).card : ℂ)) * F_b b else 0 := Finset.sum_comm
      _ = ∑ T ∈ (Finset.Icc A₀ B_eff).powerset, ∑ b : Fin B_end → Bool,
            if T ⊆ S_act b then (1 / (2 ^ (S_act b).card : ℂ)) * F_b (flipOn b T) else 0 := by
          refine Finset.sum_congr rfl fun T _ => ?_
          let eFlip : (Fin B_end → Bool) ≃ (Fin B_end → Bool) :=
            { toFun := fun b => flipOn b T
              invFun := fun b => flipOn b T
              left_inv := fun b => flipOn_invol_w271 b T
              right_inv := fun b => flipOn_invol_w271 b T }
          refine Fintype.sum_equiv eFlip _ _ fun b => ?_
          dsimp only [eFlip, Equiv.coe_fn_mk]
          by_cases hT : T ⊆ S_act b
          · have hS := hSact_inv b T hT
            have hT' : T ⊆ S_act (flipOn b T) := hS.symm ▸ hT
            rw [ite_eq_left hT, ite_eq_left hT', hS, flipOn_invol_w271]
          · have hT' : ¬ (T ⊆ S_act (flipOn b T)) := fun h => by
              have hS := hSact_inv (flipOn b T) T h
              rw [flipOn_invol_w271] at hS; exact hT (hS ▸ h)
            rw [ite_eq_right hT, ite_eq_right hT']
      _ = ∑ b : Fin B_end → Bool, ∑ T ∈ (Finset.Icc A₀ B_eff).powerset,
            if T ⊆ S_act b then (1 / (2 ^ (S_act b).card : ℂ)) * F_b (flipOn b T) else 0 := Finset.sum_comm
      _ = ∑ b : Fin B_end → Bool, (1 / (2 ^ (S_act b).card : ℂ)) *
            ∑ T ∈ (S_act b).powerset, F_b (flipOn b T) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.sum_filter, Finset.mul_sum]
          have hfilt : (Finset.Icc A₀ B_eff).powerset.filter (fun T => T ⊆ S_act b) = (S_act b).powerset := by
            ext T; simp only [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨fun h => h.2, fun h => ⟨le_trans h (Finset.filter_subset _ _), h⟩⟩
          rw [hfilt]
  -- Bound the norm of each `b`-orbit average!
  have horbit_bound : ∀ b : Fin B_end → Bool,
      ‖(1 / (2 ^ (S_act b).card : ℂ)) * ∑ T ∈ (S_act b).powerset, F_b (flipOn b T)‖ ≤
      if countTrue b ≤ K ∧ prefSurv d₀ b then
        bitProb b * EKL_prob (L - B_end) (K - countTrue b) *
          ∏ y ∈ S_act b,
            |Real.cos (Real.pi * ((ξ : ℝ) * (3 : ℝ) ^
              (Finset.univ.filter (fun i : Fin B_end => i.val ≤ y ∧ b i = true)).card *
              ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℝ) / (3 ^ K : ℝ)))|
      else 0 := by
    intro b
    by_cases hb : countTrue b ≤ K ∧ prefSurv d₀ b
    · rw [ite_eq_left hb]
      -- For every `T ∈ (S_act b).powerset`, `flipOn b T` has the SAME `countTrue`, `bitProb`, and `prefSurv d₀`!
      have hF_T : ∀ T ∈ (S_act b).powerset, F_b (flipOn b T) =
          (bitProb b : ℂ) * ∑ suf ∈ EKL_set (L - B_end) (K - countTrue b),
            (bernWeight p_c suf : ℂ) *
              eTorus ((ξ : ℝ) * (y0Terras (assembleZ L B_end hBL_le (flipOn b T) suf) : ℝ) / (3 ^ K : ℝ)) := by
        intro T hT
        have hTact : ∀ y ∈ T, isActiveWin9 b y := fun y hy => (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hy)).2
        have ⟨hcnt, hprob, _, hsurv⟩ := flipOn_preserves_stats_w271 b T hTact
        dsimp only [F_b]
        rw [hcnt, hprob, hsurv d₀ hd0_pos, ite_eq_left hb]
      rw [Finset.sum_congr rfl hF_T, ← Finset.mul_sum, Finset.sum_comm, ← mul_assoc, mul_comm (1 / _), mul_assoc]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bitProb_nonneg_w271 b), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (bitProb_nonneg_w271 b)
      rw [Finset.mul_sum]
      refine le_trans (norm_sum_le _ _) ?_
      have hEKL_sum : EKL_prob (L - B_end) (K - countTrue b) *
            ∏ y ∈ S_act b,
              |Real.cos (Real.pi * ((ξ : ℝ) * (3 : ℝ) ^
                (Finset.univ.filter (fun i : Fin B_end => i.val ≤ y ∧ b i = true)).card *
                ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℝ) / (3 ^ K : ℝ)))| =
          ∑ suf ∈ EKL_set (L - B_end) (K - countTrue b), bernWeight p_c suf *
            ∏ y ∈ S_act b,
              |Real.cos (Real.pi * ((ξ : ℝ) * (3 : ℝ) ^
                (Finset.univ.filter (fun i : Fin B_end => i.val ≤ y ∧ b i = true)).card *
                ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℝ) / (3 ^ K : ℝ)))| := by
        unfold EKL_prob; rw [Finset.sum_mul]
      rw [hEKL_sum]
      refine Finset.sum_le_sum fun suf hsuf => ?_
      have hsuf_cnt : countTrue suf = K - countTrue b := (Finset.mem_filter.mp hsuf).2.1
      have hK_eq : K = countTrue suf + countTrue b := by have := hb.1; omega
      have hbw_nn : 0 ≤ bernWeight p_c suf := by
        unfold bernWeight; exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
      -- Factor `∑_{T ∈ (S_act b).powerset} eTorus (...)` via `y0Terras_flipOn_w271` and `Finset.prod_one_add`!
      let θ_of (y : ℕ) : ℝ :=
        ((if ∃ h : y + 1 < B_end, b ⟨y + 1, h⟩ = false then (1 : ℤ) else -1 : ℤ) : ℝ) *
        ((ξ : ℝ) * (3 : ℝ) ^ (Finset.univ.filter (fun i : Fin B_end => i.val ≤ y ∧ b i = true)).card *
          ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℝ) / (3 ^ K : ℝ))
      have heT_T : ∀ T ∈ (S_act b).powerset,
          eTorus ((ξ : ℝ) * (y0Terras (assembleZ L B_end hBL_le (flipOn b T) suf) : ℝ) / (3 ^ K : ℝ)) =
          eTorus ((ξ : ℝ) * (y0Terras (assembleZ L B_end hBL_le b suf) : ℝ) / (3 ^ K : ℝ)) *
            ∏ y ∈ T, eTorus (θ_of y) := by
        intro T hT
        have hTact : ∀ y ∈ T, isActiveWin9 b y := fun y hy => (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hy)).2
        have hy0 := y0Terras_flipOn_w271 L B_end K hBL_le b suf T hTact hK_eq
        have hdiff_zmod : ((ξ : ZMod (3 ^ K)) * (y0Terras (assembleZ L B_end hBL_le (flipOn b T) suf) : ZMod (3 ^ K))) -
            ((ξ : ZMod (3 ^ K)) * (y0Terras (assembleZ L B_end hBL_le b suf) : ZMod (3 ^ K)) +
              ∑ y ∈ T, (ξ : ZMod (3 ^ K)) *
                ((if ∃ h : y + 1 < B_end, b ⟨y + 1, h⟩ = false then (1 : ℤ) else -1 : ℤ) : ZMod (3 ^ K)) *
                (3 : ZMod (3 ^ K)) ^ (Finset.univ.filter (fun i : Fin B_end => i.val ≤ y ∧ b i = true)).card *
                (((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹)) = 0 := by
          rw [hy0, mul_add, Finset.mul_sum]; simp_rw [← mul_assoc]; exact sub_self _
        have hdvd : ((3 ^ K : ℕ) : ℤ) ∣
            (ξ * (y0Terras (assembleZ L B_end hBL_le (flipOn b T) suf) : ℤ) -
              (ξ * (y0Terras (assembleZ L B_end hBL_le b suf) : ℤ) +
                ∑ y ∈ T, ξ * (if ∃ h : y + 1 < B_end, b ⟨y + 1, h⟩ = false then (1 : ℤ) else -1) *
                  (3 : ℤ) ^ (Finset.univ.filter (fun i : Fin B_end => i.val ≤ y ∧ b i = true)).card *
                  ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℤ))) := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
          push_cast; simp_rw [ZMod.natCast_zmod_val]
          convert hdiff_zmod using 2
          congr 1; refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
        obtain ⟨k_int, hk_int⟩ := hdvd
        have hangle : (ξ : ℝ) * (y0Terras (assembleZ L B_end hBL_le (flipOn b T) suf) : ℝ) / (3 ^ K : ℝ) =
            (k_int : ℝ) + ((ξ : ℝ) * (y0Terras (assembleZ L B_end hBL_le b suf) : ℝ) / (3 ^ K : ℝ) +
              ∑ y ∈ T, θ_of y) := by
          have hkR : (ξ : ℝ) * (y0Terras (assembleZ L B_end hBL_le (flipOn b T) suf) : ℝ) =
              (3 ^ K : ℝ) * (k_int : ℝ) +
              ((ξ : ℝ) * (y0Terras (assembleZ L B_end hBL_le b suf) : ℝ) +
                ∑ y ∈ T, (ξ : ℝ) * ((if ∃ h : y + 1 < B_end, b ⟨y + 1, h⟩ = false then (1 : ℤ) else -1 : ℤ) : ℝ) *
                  (3 : ℝ) ^ (Finset.univ.filter (fun i : Fin B_end => i.val ≤ y ∧ b i = true)).card *
                  ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℝ)) := by
            have h1 : (ξ : ℝ) * (y0Terras (assembleZ L B_end hBL_le (flipOn b T) suf) : ℝ) -
                ((ξ : ℝ) * (y0Terras (assembleZ L B_end hBL_le b suf) : ℝ) +
                  ∑ y ∈ T, (ξ : ℝ) * ((if ∃ h : y + 1 < B_end, b ⟨y + 1, h⟩ = false then (1 : ℤ) else -1 : ℤ) : ℝ) *
                    (3 : ℝ) ^ (Finset.univ.filter (fun i : Fin B_end => i.val ≤ y ∧ b i = true)).card *
                    ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℝ)) = (3 ^ K : ℝ) * (k_int : ℝ) := by
              exact_mod_cast hk_int
            linarith
          rw [hkR, add_div, mul_div_cancel_left₀ _ (by positivity), add_div, Finset.sum_div]
          congr 2; refine Finset.sum_congr rfl fun y _ => by dsimp only [θ_of]; ring
        have hprod_eT : ∀ S : Finset ℕ, eTorus (∑ y ∈ S, θ_of y) = ∏ y ∈ S, eTorus (θ_of y) := fun S => by
          induction S using Finset.induction_on with
          | empty => simp [eTorus_zero_w271]
          | @insert y s hys ihs =>
            rw [Finset.sum_insert hys, Finset.prod_insert hys, eTorus_add_w271, ihs]
        rw [hangle, eTorus_add_w271, eTorus_int_w271, one_mul, eTorus_add_w271, hprod_eT T]
      have hfac_suf : (1 / (2 ^ (S_act b).card : ℂ)) *
            ∑ T ∈ (S_act b).powerset, (bernWeight p_c suf : ℂ) *
              eTorus ((ξ : ℝ) * (y0Terras (assembleZ L B_end hBL_le (flipOn b T) suf) : ℝ) / (3 ^ K : ℝ)) =
          (bernWeight p_c suf : ℂ) *
            eTorus ((ξ : ℝ) * (y0Terras (assembleZ L B_end hBL_le b suf) : ℝ) / (3 ^ K : ℝ)) *
            ∏ y ∈ S_act b, ((1 + eTorus (θ_of y)) / 2) := by
        rw [Finset.sum_congr rfl fun T hT => by rw [heT_T T hT]]
        simp_rw [← mul_assoc, ← Finset.mul_sum, ← Finset.prod_one_add]
        rw [Finset.prod_div_distrib, Finset.prod_const]
        ring
      rw [hfac_suf, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hbw_nn,
        eTorus_norm_w271, mul_one, norm_prod]
      refine mul_le_mul_of_nonneg_left (le_of_eq (Finset.prod_congr rfl fun y _ => ?_)) hbw_nn
      rw [norm_one_add_eTorus_div_two_w271]
      dsimp only [θ_of]
      by_cases hsign : ∃ h : y + 1 < B_end, b ⟨y + 1, h⟩ = false
      · simp [hsign]
      · simp [hsign, Real.cos_neg]
    · rw [ite_eq_right hb]
      have hzero : ∑ T ∈ (S_act b).powerset, F_b (flipOn b T) = 0 := by
        refine Finset.sum_eq_zero fun T hT => ?_
        have hTact : ∀ y ∈ T, isActiveWin9 b y := fun y hy => (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hy)).2
        have ⟨hcnt, _, _, hsurv⟩ := flipOn_preserves_stats_w271 b T hTact
        dsimp only [F_b]; rw [hcnt, hsurv d₀ hd0_pos, ite_eq_right hb]
      rw [hzero, mul_zero, norm_zero]
  -- Apply `Wave268.theorem_explicit_ballot_RN_and_geom_K_tail.1` + `reciprocity_cos_diff_w271` to each `b`!
  have hRN_const : ∀ b : Fin B_end → Bool, countTrue b ≤ K → prefSurv d₀ b →
      EKL_prob (L - B_end) (K - countTrue b) / EKL_prob L K ≤
      800 * ((prefHeight x₀ b B_end + 1) / ((u : ℝ) * θ_c + 1)) := by
    intro b hbK hsurv
    have hm_pos : 0 < ((K - countTrue b : ℕ) : ℝ) * θ_c - ((L - B_end : ℕ) : ℝ) := by
      have hB := hsurv B_end le_rfl
      unfold prefHeight at hB
      have hcnt_eq : (Finset.univ.filter (fun i : Fin B_end => i.val < B_end ∧ b i = true)).card = countTrue b := by
        unfold countTrue; congr 1; ext i; simp
      rw [hcnt_eq] at hB
      rw [Nat.cast_sub hbK, Nat.cast_sub hBL_le]; dsimp only [d₀] at hB; linarith
    by_cases hm_le : K - countTrue b ≤ L - B_end
    · have hm1 : 1 ≤ K - countTrue b := by
        by_contra h0; have hm0 : K - countTrue b = 0 := by omega
        rw [hm0, Nat.cast_zero, zero_mul] at hm_pos
        have : (0 : ℝ) < ((L - B_end : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L - B_end)
        linarith
      have hRN := Wave268.SturmianDualBezoutAndZeroLLTBallotRN.theorem_explicit_ballot_RN_and_geom_K_tail.1
        L K (L - B_end) (K - countTrue b) (by omega) hKL hd0_pos (by omega) hm1 hm_le hm_pos
      have hL_ratio : ((L : ℝ) / ((L - B_end : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) ≤ 3 := by
        have hle2 : (L : ℝ) / ((L - B_end : ℕ) : ℝ) ≤ 2 := by
          rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < L - B_end))]
          have : L ≤ 2 * (L - B_end) := by omega
          exact_mod_cast this
        calc ((L : ℝ) / ((L - B_end : ℕ) : ℝ)) ^ ((3 : ℝ) / 2)
            ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hle2 (by norm_num)
          _ ≤ 3 := by
              rw [show (3 : ℝ) / 2 = (3 : ℝ) * (1 / 2) by norm_num, Real.rpow_mul (by norm_num)]
              have h8 : (2 : ℝ) ^ (3 : ℝ) ≤ (3 : ℝ) ^ (2 : ℝ) := by norm_num
              calc ((2 : ℝ) ^ (3 : ℝ)) ^ (1 / 2 : ℝ) ≤ ((3 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
                    Real.rpow_le_rpow (by positivity) h8 (by norm_num)
                _ = 3 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      have hexp_le : Real.exp (p_c * d₀ ^ 2 / (q_c * (L : ℝ))) ≤ 3 := by
        have harg : p_c * d₀ ^ 2 / (q_c * (L : ℝ)) ≤ 1 := by
          rw [div_le_one (by exact mul_pos (by linarith) (by positivity))]
          have hd0_sq : d₀ ^ 2 ≤ 4 * ((u : ℝ) + 1) ^ 2 := by
            have h1 : d₀ ≤ 2 * ((u : ℝ) + 1) := by dsimp only [x₀] at hd0_hi; nlinarith
            nlinarith
          have huL : 8 * ((u : ℝ) + 1) ^ 2 ≤ (L : ℝ) := by exact_mod_cast hu_small
          nlinarith
        exact le_trans (Real.exp_le_exp.mpr harg) (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num)))
      have hfrac_le : ((((K - countTrue b : ℕ) : ℝ) * θ_c - ((L - B_end : ℕ) : ℝ)) + 1) / (d₀ + 1) ≤
          (prefHeight x₀ b B_end + 1) / ((u : ℝ) * θ_c + 1) := by
        have hnum_le : (((K - countTrue b : ℕ) : ℝ) * θ_c - ((L - B_end : ℕ) : ℝ)) + 1 ≤
            prefHeight x₀ b B_end + 1 := by
          unfold prefHeight
          have hcnt_eq : (Finset.univ.filter (fun i : Fin B_end => i.val < B_end ∧ b i = true)).card = countTrue b := by
            unfold countTrue; congr 1; ext i; simp
          rw [hcnt_eq, Nat.cast_sub hbK, Nat.cast_sub hBL_le]; dsimp only [d₀] at hd0_hi; linarith
        exact div_le_div₀ (by linarith) hnum_le (by positivity) (by linarith)
      have hconst : (41 / (47 / 100 : ℝ)) * ((L : ℝ) / ((L - B_end : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) *
          Real.exp (p_c * d₀ ^ 2 / (q_c * (L : ℝ))) ≤ 800 := by
        have h1 : (41 / (47 / 100 : ℝ)) * 3 * 3 ≤ 800 := by norm_num
        have h2 := mul_le_mul hL_ratio hexp_le (Real.exp_pos _).le (by norm_num)
        nlinarith
      exact le_trans hRN (mul_le_mul hconst hfrac_le (div_nonneg (by linarith) (by linarith)) (by norm_num))
    · -- If `K - countTrue b > L - B_end`, then `EKL_set (L - B_end) (K - countTrue b) = ∅`, so `EKL_prob = 0`!
      have hem : EKL_set (L - B_end) (K - countTrue b) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro suf hsuf
        have hc := (Finset.mem_filter.mp hsuf).2.1
        have hle : countTrue suf ≤ L - B_end := by
          unfold countTrue; exact le_trans (Finset.card_le_univ _) (by simp)
        omega
      have hp0 : EKL_prob (L - B_end) (K - countTrue b) = 0 := by unfold EKL_prob; rw [hem, Finset.sum_empty]
      rw [hp0, zero_div]
      have hB := hsurv B_end le_rfl
      have hBx : 0 < prefHeight x₀ b B_end := by unfold prefHeight at hB ⊢; linarith
      exact mul_nonneg (by norm_num) (div_nonneg (by linarith) (by positivity))
  -- Put everything together!
  rw [hdouble, norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hEKL_prob_pos, ← one_div]
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun b _ => horbit_bound b))
    (by positivity)) ?_
  rw [Finset.mul_sum]
  -- Split each `b` term into `800 * YE_polylog term + 800 * err_b`!
  have hterm_b : ∀ b : Fin B_end → Bool,
      (1 / EKL_prob L K) * (if countTrue b ≤ K ∧ prefSurv d₀ b then
        bitProb b * EKL_prob (L - B_end) (K - countTrue b) *
          ∏ y ∈ S_act b,
            |Real.cos (Real.pi * ((ξ : ℝ) * (3 : ℝ) ^
              (Finset.univ.filter (fun i : Fin B_end => i.val ≤ y ∧ b i = true)).card *
              ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℝ) / (3 ^ K : ℝ)))|
      else 0) ≤
      800 * (if prefSurv x₀ b then
        bitProb b * ((prefHeight x₀ b B_end + 1) / ((u : ℝ) * θ_c + 1)) *
          ∏ y ∈ S_act b,
            |Real.cos (Real.pi * ((c_odd * (3 : ℤ) ^
              (Finset.univ.filter (fun i : Fin B_end => i.val ≤ y ∧ b i = true)).card : ℤ) : ℝ) *
              (z₀.val : ℝ) / (2 ^ (y + 3 + R_pow - v) : ℝ))|
      else 0) +
      (3200 * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K) *
        (doobW x₀ b / ((u : ℝ) * θ_c + 1)) := by
    intro b
    by_cases hb : countTrue b ≤ K ∧ prefSurv d₀ b
    · have hsurv_x0 : prefSurv x₀ b := fun t ht => by
        have h1 := hb.2 t ht; unfold prefHeight at h1 ⊢; linarith
      rw [ite_eq_left hb, ite_eq_left hsurv_x0]
      have hprod_diff :
          ∏ y ∈ S_act b,
            |Real.cos (Real.pi * ((ξ : ℝ) * (3 : ℝ) ^
              (Finset.univ.filter (fun i : Fin B_end => i.val ≤ y ∧ b i = true)).card *
              ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℝ) / (3 ^ K : ℝ)))| ≤
          (∏ y ∈ S_act b,
            |Real.cos (Real.pi * ((c_odd * (3 : ℤ) ^
              (Finset.univ.filter (fun i : Fin B_end => i.val ≤ y ∧ b i = true)).card : ℤ) : ℝ) *
              (z₀.val : ℝ) / (2 ^ (y + 3 + R_pow - v) : ℝ))|) +
          4 * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K := by
        have hlip := abs_prod_sub_prod_le_sum_w271 (S_act b)
          (fun y => |Real.cos (Real.pi * ((ξ : ℝ) * (3 : ℝ) ^
            (Finset.univ.filter (fun i : Fin B_end => i.val ≤ y ∧ b i = true)).card *
            ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℝ) / (3 ^ K : ℝ)))|)
          (fun y => |Real.cos (Real.pi * ((c_odd * (3 : ℤ) ^
            (Finset.univ.filter (fun i : Fin B_end => i.val ≤ y ∧ b i = true)).card : ℤ) : ℝ) *
            (z₀.val : ℝ) / (2 ^ (y + 3 + R_pow - v) : ℝ))|)
          (fun _ _ => ⟨abs_nonneg _, Real.abs_cos_le_one _⟩)
          (fun _ _ => ⟨abs_nonneg _, Real.abs_cos_le_one _⟩)
        have hsum_le : ∑ y ∈ S_act b,
            |(|Real.cos (Real.pi * ((ξ : ℝ) * (3 : ℝ) ^
              (Finset.univ.filter (fun i : Fin B_end => i.val ≤ y ∧ b i = true)).card *
              ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℝ) / (3 ^ K : ℝ)))| -
              |Real.cos (Real.pi * ((c_odd * (3 : ℤ) ^
              (Finset.univ.filter (fun i : Fin B_end => i.val ≤ y ∧ b i = true)).card : ℤ) : ℝ) *
              (z₀.val : ℝ) / (2 ^ (y + 3 + R_pow - v) : ℝ))|)| ≤
            4 * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K := by
          have hcard_S : (S_act b).card ≤ E := by
            have h1 : (S_act b).card ≤ (Finset.Icc A₀ B_eff).card := Finset.card_le_card (Finset.filter_subset _ _)
            rw [Nat.card_Icc] at h1; omega
          calc ∑ y ∈ S_act b, _
              ≤ ∑ _y ∈ S_act b, (4 * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K) := by
                refine Finset.sum_le_sum fun y hy => ?_
                have ⟨hI1, hI2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1
                have hrec := reciprocity_cos_diff_w271 E K R_pow v y
                  (Finset.univ.filter (fun i : Fin B_end => i.val ≤ y ∧ b i = true)).card
                  ξ c_odd hK_pos (by omega) (by omega) (by omega) hcong
                refine le_trans hrec (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
                    (le_trans (Finset.card_le_univ _) (by simp))) (by positivity)) (by positivity))
            _ = ((S_act b).card : ℝ) * (4 * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (E : ℝ) * (4 * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_S) (by positivity)
            _ = 4 * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K := by ring
        linarith [(abs_le.mp hlip).2]
      have hRN := hRN_const b hb.1 hb.2
      have hdw : doobW x₀ b / ((u : ℝ) * θ_c + 1) =
          bitProb b * ((prefHeight x₀ b B_end + 1) / ((u : ℝ) * θ_c + 1)) := by
        unfold doobW; rw [ite_eq_left hsurv_x0]; ring
      rw [hdw]
      have hfactor_nn : 0 ≤ bitProb b * ((prefHeight x₀ b B_end + 1) / ((u : ℝ) * θ_c + 1)) :=
        mul_nonneg (bitProb_nonneg_w271 b) (div_nonneg (by linarith [hsurv_x0 B_end le_rfl]) (by positivity))
      calc (1 / EKL_prob L K) * (bitProb b * EKL_prob (L - B_end) (K - countTrue b) * _)
          = bitProb b * (EKL_prob (L - B_end) (K - countTrue b) / EKL_prob L K) * _ := by ring
        _ ≤ bitProb b * (800 * ((prefHeight x₀ b B_end + 1) / ((u : ℝ) * θ_c + 1))) * _ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRN (bitProb_nonneg_w271 b))
              (Finset.prod_nonneg fun _ _ => abs_nonneg _)
        _ = 800 * (bitProb b * ((prefHeight x₀ b B_end + 1) / ((u : ℝ) * θ_c + 1))) * _ := by ring
        _ ≤ 800 * (bitProb b * ((prefHeight x₀ b B_end + 1) / ((u : ℝ) * θ_c + 1))) *
            ((∏ y ∈ S_act b, _) + 4 * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K) :=
            mul_le_mul_of_nonneg_left hprod_diff (by positivity)
        _ = _ := by ring
    · rw [ite_eq_right hb, mul_zero]
      refine add_nonneg (mul_nonneg (by norm_num) ?_)
        (mul_nonneg (by positivity) (div_nonneg (doobW_nonneg_w271 x₀ b) (by positivity)))
      split_ifs with hs
      · exact mul_nonneg (mul_nonneg (bitProb_nonneg_w271 b)
          (div_nonneg (by linarith [hs B_end le_rfl]) (by positivity)))
          (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      · exact le_rfl
  refine le_trans (Finset.sum_le_sum fun b _ => hterm_b b) ?_
  have hsum_doob : ∑ b : Fin B_end → Bool, doobW x₀ b = doobH B_end x₀ := (doobH_eq_sum_w271 B_end x₀).symm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div, hsum_doob]
  have hdoob_le : doobH B_end x₀ / ((u : ℝ) * θ_c + 1) ≤ θ_c + 1 := by
    have ⟨_, hhi⟩ := theorem_doob_h_transform_ballot_sandwich.1 B_end false false x₀ (by positivity)
    change doobH B_end x₀ ≤ x₀ + 1 at hhi
    rw [div_le_iff₀ (by positivity)]; dsimp only [x₀]; nlinarith
  refine add_le_add (le_of_eq rfl) ?_
  calc (3200 * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K) * (doobH B_end x₀ / ((u : ℝ) * θ_c + 1))
      ≤ (3200 * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K) * (θ_c + 1) :=
        mul_le_mul_of_nonneg_left hdoob_le (by positivity)
    _ = 3200 * (θ_c + 1) * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K := by ring

/-- Fiber bound: `K_star L = k` has at most `2` solutions `L : ℕ` (since `θ_c < 2`). -/
private lemma K_star_fiber_le_two_w271 (M H k : ℕ) :
    ((Finset.Ico M (M + H)).filter (fun L => K_star L = k)).card ≤ 2 := by
  obtain ⟨hth_lo, hth_hi, _, _, _, _, _, _⟩ := theta_p_q_brackets_w271
  set S := (Finset.Ico M (M + H)).filter (fun L => K_star L = k)
  by_contra hgt; push Not at hgt
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  set L₀ := S.min' hne
  have hL0_mem : L₀ ∈ S := Finset.min'_mem S hne
  have hsub : S ⊆ {L₀, L₀ + 1} := by
    intro L hL
    have hge : L₀ ≤ L := Finset.min'_le S L hL
    have hK0 : K_star L₀ = k := (Finset.mem_filter.mp hL0_mem).2
    have hKL : K_star L = k := (Finset.mem_filter.mp hL).2
    have hlt2 : L < L₀ + 2 := by
      by_contra hge2; push Not at hge2
      have h1 : (L₀ : ℝ) / θ_c + 1 < (L : ℝ) / θ_c := by
        have hL2 : (L₀ : ℝ) + 2 ≤ (L : ℝ) := by exact_mod_cast hge2
        rw [← div_add_same (by linarith : θ_c ≠ 0), div_lt_div_iff_of_pos_right (by linarith)]
        linarith
      have h2 : (K_star L₀ : ℝ) < (L₀ : ℝ) / θ_c + 1 := Nat.ceil_lt_add_one (by positivity)
      have h3 : (L : ℝ) / θ_c ≤ (K_star L : ℝ) := Nat.le_ceil _
      rw [hK0] at h2; rw [hKL] at h3; linarith
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hle2 := le_trans (Finset.card_le_card hsub) Finset.card_le_two
  omega

/-- Exponential bound on `q9Fail p`: `q9Fail p ≤ 5000 * Real.exp (-p / 4000)` for all `p ≥ 1`. -/
private lemma q9Fail_exp_bound_w271 (p : ℕ) (hp : 1 ≤ p) :
    q9Fail p ≤ 5000 * Real.exp (-((p : ℝ) / 4000)) := by
  obtain ⟨hrho_lo, hrho_hi⟩ := rho9_bounds_w271
  unfold q9Fail
  have h1 : (1 - rho9) ^ p + (p : ℝ) * rho9 * (1 - rho9) ^ (p - 1) =
      (1 - rho9) ^ (p - 1) * (1 - rho9 + (p : ℝ) * rho9) := by
    conv_lhs => arg 1; rw [show p = (p - 1) + 1 by omega, pow_succ]
    ring
  rw [h1]
  have hbase_le : (1 - rho9) ^ (p - 1) ≤ Real.exp (-(((p : ℝ) - 1) / 2000)) := by
    have hstep : 1 - rho9 ≤ Real.exp (-(1 / 2000 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2000 : ℝ))]
    calc (1 - rho9) ^ (p - 1) ≤ (Real.exp (-(1 / 2000 : ℝ))) ^ (p - 1) :=
          pow_le_pow_left₀ (by linarith) hstep (p - 1)
      _ = Real.exp (((p - 1 : ℕ) : ℝ) * (-(1 / 2000 : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-(((p : ℝ) - 1) / 2000)) := by rw [Nat.cast_sub hp, Nat.cast_one]; congr 1; ring
  have hlin_le : 1 - rho9 + (p : ℝ) * rho9 ≤ 4001 * Real.exp ((p : ℝ) / 4000) := by
    have hp_exp : (p : ℝ) / 4000 + 1 ≤ Real.exp ((p : ℝ) / 4000) := by
      linarith [Real.add_one_le_exp ((p : ℝ) / 4000)]
    have hpos_exp : 1 ≤ Real.exp ((p : ℝ) / 4000) := Real.one_le_exp (by positivity)
    nlinarith
  have hexp_1 : Real.exp (1 / 2000 : ℝ) ≤ 5000 / 4001 := by
    -- Use `exp(x) ≤ 1 / (1 - x)` via `1 - x ≤ exp(-x)`!
    have h2 : 1 - (1 / 2000 : ℝ) ≤ Real.exp (-(1 / 2000 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2000 : ℝ))]
    rw [Real.exp_neg] at h2
    have h3 : Real.exp (1 / 2000 : ℝ) ≤ (1 - (1 / 2000 : ℝ))⁻¹ := by
      rw [← inv_inv (Real.exp _)]
      exact inv_anti₀ (by norm_num) h2
    linarith [show ((1 - (1 / 2000 : ℝ))⁻¹ : ℝ) ≤ 5000 / 4001 by norm_num]
  calc (1 - rho9) ^ (p - 1) * (1 - rho9 + (p : ℝ) * rho9)
      ≤ Real.exp (-(((p : ℝ) - 1) / 2000)) * (4001 * Real.exp ((p : ℝ) / 4000)) :=
        mul_le_mul hbase_le hlin_le (add_nonneg (sub_nonneg.mpr (by linarith)) (by positivity)) (Real.exp_pos _).le
    _ = 4001 * Real.exp (1 / 2000 : ℝ) * Real.exp (-((p : ℝ) / 4000)) := by
        rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ 5000 * Real.exp (-((p : ℝ) / 4000)) := by
        refine mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- Polylogarithmic exceptional-horizon count for a single `(c_odd(s), v, u, R_cos)` family! -/
private lemma single_family_polylog_card_w271
    (R_cos R_pow v u A₀ M H E : ℕ) (ε₁ : ℝ)
    (c_of_s : ℕ → ℤ)
    (hR_cos : 1 ≤ R_cos) (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ 1)
    (hA0_ge5 : 5 ≤ A₀) (hscale_lo : R_cos + 1 + v ≤ A₀ + 3 + R_pow)
    (hE_ge : A₀ + 3 + R_pow + 20 ≤ E)
    (hH_lo : 2 ^ (E - 2) ≤ H) (hH_hi : H < 2 ^ (E - 1))
    (hc_odd : ∀ s : ℕ, s % 2 = 1 → Odd (c_of_s s)) :
    let B_eff := E + v - 3 - R_pow
    let B_end := B_eff + 4
    let zOf (L : ℕ) : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)
    (((Finset.Ico M (M + H)).filter (fun L =>
      ε₁ < YE_polylog E B_end A₀ B_eff R_pow v u (c_of_s ((zOf L).val % 2 ^ R_cos)) (zOf L))).card : ℝ) ≤
    (2 ^ (A₀ + R_pow + 6) * Real.exp 511 * ((θ_c + 1) / ε₁) *
      (15000 : ℝ) ^ (4000 * Real.log ((θ_c + 1) / ε₁))) *
      (Real.log (H : ℝ)) ^ (4000 * Real.log ((θ_c + 1) / ε₁)) := by
  intro B_eff B_end zOf
  obtain ⟨hth_lo, hth_hi, _, _, _, _, _, _⟩ := theta_p_q_brackets_w271
  have hE_ge20 : 20 ≤ E := by omega
  have hRE : R_cos ≤ E := by omega
  set p : ℕ := Nat.ceil (4000 * Real.log (5000 * (E : ℝ)))
  have h5000E_gt : (10 : ℝ) < 5000 * (E : ℝ) := by
    have : (20 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE_ge20
    linarith
  have hlog_5000E_pos : 1 < Real.log (5000 * (E : ℝ)) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (5000 * (E : ℝ)) := Real.log_lt_log (Real.exp_pos _) (lt_trans Real.exp_one_lt_d9 (by linarith))
  have hp_ge1 : 1 ≤ p := Nat.ceil_pos.mpr (by positivity)
  -- Define nonnegative function `F : ZMod (2^E) → ℝ` on odd residues.
  let F : ZMod (2 ^ E) → ℝ := fun z =>
    (YE_polylog E B_end A₀ B_eff R_pow v u (c_of_s (z.val % 2 ^ R_cos)) z) ^ p
  have hF_nn : ∀ z, 0 ≤ F z := fun z => pow_nonneg (YE_polylog_nonneg_w271 _ _ _ _ _ _ _ _ _) _
  -- Map `L ∈ [M, M + H)` to `k = K_star L - K_star M ∈ [0, H)` (with fibers `≤ 2`!).
  set K₀ := K_star M + u
  set S_bad := (Finset.Ico M (M + H)).filter (fun L =>
    ε₁ < YE_polylog E B_end A₀ B_eff R_pow v u (c_of_s ((zOf L).val % 2 ^ R_cos)) (zOf L))
  have hK_range : ∀ L ∈ Finset.Ico M (M + H), K_star L - K_star M < H := by
    intro L hL
    have ⟨hML, hLMH⟩ := Finset.mem_Ico.mp hL
    have hK_mono : K_star M ≤ K_star L := Nat.ceil_mono (div_le_div_of_nonneg_right (by exact_mod_cast hML) (by linarith))
    have hdiff : (K_star L : ℝ) - (K_star M : ℝ) < (H : ℝ) := by
      have h1 : (K_star L : ℝ) < (L : ℝ) / θ_c + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (M : ℝ) / θ_c ≤ (K_star M : ℝ) := Nat.le_ceil _
      have h3 : (L : ℝ) + 1 ≤ (M : ℝ) + (H : ℝ) := by exact_mod_cast (show L + 1 ≤ M + H by omega)
      have hH2 : (2 : ℝ) ≤ (H : ℝ) := by
        have : 2 ≤ 2 ^ (E - 2) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (E - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast (by omega : 2 ≤ H)
      have h4 : ((L : ℝ) - (M : ℝ)) / θ_c + 1 < (H : ℝ) := by
        rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by linarith)]
        nlinarith
      rw [sub_div] at h4; linarith
    have : ((K_star L - K_star M : ℕ) : ℝ) < (H : ℝ) := by rwa [Nat.cast_sub hK_mono]
    exact_mod_cast this
  -- Markov on `S_bad`: `(S_bad.card : ℝ) * ε₁^p ≤ 2 * ∑ k < H, F (-((3 : ZMod (2^E))⁻¹)^(K₀ + k))`.
  have hmarkov : (S_bad.card : ℝ) * ε₁ ^ p ≤
      2 * ∑ k ∈ Finset.range H, F (-((3 : ZMod (2 ^ E))⁻¹) ^ (K₀ + k)) := by
    have h1 : (S_bad.card : ℝ) * ε₁ ^ p ≤ ∑ L ∈ S_bad, F (zOf L) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun L hL => ?_
      have hgt := (Finset.mem_filter.mp hL).2
      exact pow_le_pow_left₀ hε₁_pos.le hgt.le p
    have h2 : ∑ L ∈ S_bad, F (zOf L) ≤ 2 * ∑ k ∈ Finset.range H, F (-((3 : ZMod (2 ^ E))⁻¹) ^ (K₀ + k)) := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := S_bad) (t := Finset.range H)
        (g := fun L => K_star L - K_star M)
        (fun L hL => Finset.mem_range.mpr (hK_range L (Finset.mem_filter.mp hL).1))
        (fun L => F (zOf L))
      rw [← hfib, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hconst : ∀ L ∈ S_bad.filter (fun L => K_star L - K_star M = k),
          F (zOf L) = F (-((3 : ZMod (2 ^ E))⁻¹) ^ (K₀ + k)) := by
        intro L hL
        have ⟨hL_bad, hk_eq⟩ := Finset.mem_filter.mp hL
        have hML := (Finset.mem_Ico.mp (Finset.mem_filter.mp hL_bad).1).1
        have hK_mono : K_star M ≤ K_star L := Nat.ceil_mono (div_le_div_of_nonneg_right (by exact_mod_cast hML) (by linarith))
        have hKu : K_star L + u = K₀ + k := by dsimp [K₀]; omega
        dsimp only [zOf]; rw [hKu]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard_le2 : (S_bad.filter (fun L => K_star L - K_star M = k)).card ≤ 2 := by
        have hsub : S_bad.filter (fun L => K_star L - K_star M = k) ⊆
            (Finset.Ico M (M + H)).filter (fun L => K_star L = K_star M + k) := by
          intro L hL
          have ⟨h1, h2⟩ := Finset.mem_filter.mp hL
          have hI := (Finset.mem_filter.mp h1).1
          have hML := (Finset.mem_Ico.mp hI).1
          have hK_mono : K_star M ≤ K_star L := Nat.ceil_mono (div_le_div_of_nonneg_right (by exact_mod_cast hML) (by linarith))
          exact Finset.mem_filter.mpr ⟨hI, by omega⟩
        exact le_trans (Finset.card_le_card hsub) (K_star_fiber_le_two_w271 M H (K_star M + k))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le2) (hF_nn _)
    exact le_trans h1 h2
  -- Apply `Wave267.theorem_period_2pow_haar_reduction.2`!
  have hhaar := Wave267.ZeroBDGH1ClosureAndSturmianCycleBound.theorem_period_2pow_haar_reduction.2
    E H K₀ H (by omega) hH_lo hH_hi le_rfl F hF_nn
  -- Partition `oddSet` (`z.val % 2 = 1`) into `2^(R_cos - 1)` odd cosets `oddCoset E R_cos s`!
  set oddRes : Finset ℕ := (Finset.range (2 ^ R_cos)).filter (fun s => s % 2 = 1)
  have hoddRes_card : oddRes.card = 2 ^ (R_cos - 1) := by
    have hbij : oddRes.card = (Finset.range (2 ^ (R_cos - 1))).card := by
      refine Finset.card_bij (fun s _ => s / 2) ?_ ?_ ?_
      · intro s hs; have ⟨h1, _⟩ := Finset.mem_filter.mp hs; rw [Finset.mem_range] at h1 ⊢
        have h2pow : 2 ^ R_cos = 2 * 2 ^ (R_cos - 1) := by
          conv_lhs => rw [show R_cos = (R_cos - 1) + 1 by omega, pow_succ']
        omega
      · intro s₁ hs₁ s₂ hs₂ hdiv
        have m1 := (Finset.mem_filter.mp hs₁).2; have m2 := (Finset.mem_filter.mp hs₂).2; omega
      · intro j hj; rw [Finset.mem_range] at hj
        have h2pow : 2 ^ R_cos = 2 * 2 ^ (R_cos - 1) := by
          conv_lhs => rw [show R_cos = (R_cos - 1) + 1 by omega, pow_succ']
        exact ⟨2 * j + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    rwa [Finset.card_range] at hbij
  have hodd_avg : (∑ z ∈ Finset.univ.filter (fun z : ZMod (2 ^ E) => z.val % 2 = 1), F z) / (2 ^ (E - 1) : ℝ) ≤
      (θ_c + 1) ^ p * (1 / (2 : ℝ)) ^ (B_eff - A₀ + 1) * Real.exp 511 := by
    have hpart : ∑ z ∈ Finset.univ.filter (fun z : ZMod (2 ^ E) => z.val % 2 = 1), F z =
        ∑ s ∈ oddRes, ∑ z ∈ oddCoset E R_cos s, F z := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun z : ZMod (2 ^ E) => z.val % 2 = 1)) (t := oddRes)
        (g := fun z : ZMod (2 ^ E) => z.val % 2 ^ R_cos)
        (fun z hz => by
          have hz1 := (Finset.mem_filter.mp hz).2
          have h2dvd : 2 ∣ 2 ^ R_cos := dvd_pow_self 2 (by omega)
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),
            by rw [Nat.mod_mod_of_dvd _ h2dvd]; exact hz1⟩) F
      rw [← hfib]
      refine Finset.sum_congr rfl fun s hs => ?_
      congr 1; ext z
      have hs1 := (Finset.mem_filter.mp hs).2
      have hslt := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
      have h2dvd : 2 ∣ 2 ^ R_cos := dvd_pow_self 2 (by omega)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, oddCoset, Nat.mod_eq_of_lt hslt]
      constructor
      · intro ⟨_, h2⟩; exact h2
      · intro h2; exact ⟨by rw [← Nat.mod_mod_of_dvd z.val h2dvd, h2]; exact hs1, h2⟩
    have hcoset_ub : ∀ s ∈ oddRes,
        (1 / (2 ^ (E - R_cos) : ℝ)) * ∑ z ∈ oddCoset E R_cos s, F z ≤
        (θ_c + 1) ^ p * (1 / (2 : ℝ)) ^ (B_eff - A₀ + 1) * Real.exp 511 := by
      intro s hs
      have hs1 := (Finset.mem_filter.mp hs).2
      have hslt := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
      have hF_const : ∀ z ∈ oddCoset E R_cos s,
          F z = (YE_polylog E B_end A₀ B_eff R_pow v u (c_of_s s) z) ^ p := by
        intro z hz
        have hm := (Finset.mem_filter.mp hz).2
        rw [Nat.mod_eq_of_lt hslt] at hm
        dsimp only [F]; rw [hm]
      rw [Finset.sum_congr rfl hF_const]
      have hmom := YE_polylog_pth_moment_w271 E R_cos s B_end A₀ B_eff R_pow v u p (c_of_s s)
        hR_cos hRE hp_ge1 hA0_ge5 (by dsimp [B_end]; omega) (by dsimp [B_eff]; omega)
        hscale_lo (by dsimp [B_eff]; omega) (hc_odd s hs1)
      refine le_trans hmom (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      -- Show `(((B_eff - A₀ + 1) / 9 + 1) : ℝ) * q9Fail p ≤ 1`!
      have hcnt_le : (((B_eff - A₀ + 1 : ℕ) / 9 + 1 : ℕ) : ℝ) ≤ (E : ℝ) := by
        have : (B_eff - A₀ + 1) / 9 + 1 ≤ E := by dsimp [B_eff]; omega
        exact_mod_cast this
      have hq9_le : q9Fail p ≤ 1 / (E : ℝ) := by
        have h1 := q9Fail_exp_bound_w271 p hp_ge1
        have hp_lo : 4000 * Real.log (5000 * (E : ℝ)) ≤ (p : ℝ) := Nat.le_ceil _
        have hexp : Real.exp (-((p : ℝ) / 4000)) ≤ 1 / (5000 * (E : ℝ)) := by
          calc Real.exp (-((p : ℝ) / 4000))
              ≤ Real.exp (-Real.log (5000 * (E : ℝ))) := Real.exp_le_exp.mpr (by linarith)
            _ = (5000 * (E : ℝ))⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
            _ = 1 / (5000 * (E : ℝ)) := (one_div _).symm
        calc q9Fail p ≤ 5000 * (1 / (5000 * (E : ℝ))) := le_trans h1 (mul_le_mul_of_nonneg_left hexp (by norm_num))
          _ = 1 / (E : ℝ) := by field_simp [(by positivity : (E : ℝ) ≠ 0)]
      have hq9_nn : 0 ≤ q9Fail p := by
        unfold q9Fail; have ⟨h1, h2⟩ := rho9_bounds_w271
        exact add_nonneg (pow_nonneg (by linarith) _)
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (pow_nonneg (by linarith) _))
      have hprod1 : (((B_eff - A₀ + 1 : ℕ) / 9 + 1 : ℕ) : ℝ) * q9Fail p ≤ 1 := by
        calc (((B_eff - A₀ + 1 : ℕ) / 9 + 1 : ℕ) : ℝ) * q9Fail p
            ≤ (E : ℝ) * (1 / (E : ℝ)) :=
              mul_le_mul hcnt_le hq9_le hq9_nn (by positivity)
          _ = 1 := mul_one_div_cancel (by positivity)
      linarith
    rw [hpart, div_eq_mul_inv]
    have hsplit_pow : (2 ^ (E - 1) : ℝ)⁻¹ = (1 / (2 ^ (R_cos - 1) : ℝ)) * (1 / (2 ^ (E - R_cos) : ℝ)) := by
      rw [one_div, one_div, ← mul_inv, ← pow_add, show (R_cos - 1) + (E - R_cos) = E - 1 by omega]
    rw [hsplit_pow, mul_comm _ ((1 / _) * _), mul_assoc, Finset.mul_sum]
    calc (1 / (2 ^ (R_cos - 1) : ℝ)) * ∑ s ∈ oddRes, (1 / (2 ^ (E - R_cos) : ℝ)) * ∑ z ∈ oddCoset E R_cos s, F z
        ≤ (1 / (2 ^ (R_cos - 1) : ℝ)) * ∑ _s ∈ oddRes,
            ((θ_c + 1) ^ p * (1 / (2 : ℝ)) ^ (B_eff - A₀ + 1) * Real.exp 511) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcoset_ub) (by positivity)
      _ = (θ_c + 1) ^ p * (1 / (2 : ℝ)) ^ (B_eff - A₀ + 1) * Real.exp 511 := by
          rw [Finset.sum_const, hoddRes_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
            one_div_mul_cancel (by positivity), one_mul]
  -- Combine Markov + Haar + `hodd_avg` and convert `((θ_c + 1) / ε₁)^p` to `poly(Real.log H)`!
  have hcard_p : (S_bad.card : ℝ) ≤
      8 * (H : ℝ) * (1 / (2 : ℝ)) ^ (B_eff - A₀ + 1) * Real.exp 511 * ((θ_c + 1) / ε₁) ^ p := by
    have hcomb : (S_bad.card : ℝ) * ε₁ ^ p ≤
        8 * (H : ℝ) * ((θ_c + 1) ^ p * (1 / (2 : ℝ)) ^ (B_eff - A₀ + 1) * Real.exp 511) := by
      calc (S_bad.card : ℝ) * ε₁ ^ p
          ≤ 2 * ∑ k ∈ Finset.range H, F (-((3 : ZMod (2 ^ E))⁻¹) ^ (K₀ + k)) := hmarkov
        _ ≤ 2 * (4 * (H : ℝ) * ((∑ z ∈ Finset.univ.filter (fun z : ZMod (2 ^ E) => z.val % 2 = 1), F z) / (2 ^ (E - 1) : ℝ))) :=
            mul_le_mul_of_nonneg_left hhaar (by norm_num)
        _ ≤ 2 * (4 * (H : ℝ) * ((θ_c + 1) ^ p * (1 / (2 : ℝ)) ^ (B_eff - A₀ + 1) * Real.exp 511)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hodd_avg (by positivity)) (by norm_num)
        _ = _ := by ring
    have hdiv := (le_div_iff₀ (pow_pos hε₁_pos p)).mpr hcomb
    calc (S_bad.card : ℝ)
        ≤ 8 * (H : ℝ) * ((θ_c + 1) ^ p * (1 / (2 : ℝ)) ^ (B_eff - A₀ + 1) * Real.exp 511) / ε₁ ^ p := hdiv
      _ = 8 * (H : ℝ) * (1 / (2 : ℝ)) ^ (B_eff - A₀ + 1) * Real.exp 511 * ((θ_c + 1) ^ p / ε₁ ^ p) := by ring
      _ = 8 * (H : ℝ) * (1 / (2 : ℝ)) ^ (B_eff - A₀ + 1) * Real.exp 511 * ((θ_c + 1) / ε₁) ^ p := by rw [← div_pow]
  have h8H_const : 8 * (H : ℝ) * (1 / (2 : ℝ)) ^ (B_eff - A₀ + 1) ≤ (2 : ℝ) ^ (A₀ + R_pow + 6) := by
    have hH_r : (H : ℝ) ≤ (2 : ℝ) ^ (E - 1) := by exact_mod_cast le_of_lt hH_hi
    have hexp_le : E - 1 + 3 ≤ (B_eff - A₀ + 1) + (A₀ + R_pow + 6) := by dsimp [B_eff]; omega
    calc 8 * (H : ℝ) * (1 / (2 : ℝ)) ^ (B_eff - A₀ + 1)
        ≤ (2 : ℝ) ^ 3 * (2 : ℝ) ^ (E - 1) * (1 / (2 : ℝ)) ^ (B_eff - A₀ + 1) := by
          have : 8 = (2 : ℝ) ^ 3 := by norm_num
          rw [this]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH_r (by positivity)) (by positivity)
      _ = (2 : ℝ) ^ (E - 1 + 3) * (1 / (2 : ℝ)) ^ (B_eff - A₀ + 1) := by rw [← pow_add, add_comm 3]
      _ ≤ (2 : ℝ) ^ ((B_eff - A₀ + 1) + (A₀ + R_pow + 6)) * (1 / (2 : ℝ)) ^ (B_eff - A₀ + 1) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hexp_le) (by positivity)
      _ = (2 : ℝ) ^ (A₀ + R_pow + 6) := by
          rw [pow_add, one_div_pow, mul_right_comm, mul_one_div_cancel (by positivity), one_mul]
  -- Bound `E ≤ 3 * Real.log H` (since `2^(E - 2) ≤ H` and `E ≥ 20`)!
  have hE_le_3logH : (E : ℝ) ≤ 3 * Real.log (H : ℝ) := by
    have hlog := Real.log_le_log (by positivity) (by exact_mod_cast hH_lo : (2 : ℝ) ^ (E - 2) ≤ (H : ℝ))
    rw [Real.log_pow, Nat.cast_sub (by omega : 2 ≤ E), Nat.cast_ofNat] at hlog
    have hlog2 := Real.log_two_gt_d9
    have hE20 : (20 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE_ge20
    nlinarith
  have hlogH_pos : 0 < Real.log (H : ℝ) := by
    have : (20 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE_ge20
    linarith
  -- Convert `((θ_c + 1) / ε₁)^p ≤ ((θ_c + 1) / ε₁) * (15000 * Real.log H)^(4000 * Real.log ((θ_c + 1) / ε₁))`!
  set base : ℝ := (θ_c + 1) / ε₁
  have hbase_gt1 : 1 < base := by dsimp [base]; rw [one_lt_div hε₁_pos]; linarith
  have hlog_base_pos : 0 < Real.log base := Real.log_pos hbase_gt1
  have hbase_pow : base ^ p ≤ base * ((15000 : ℝ) ^ (4000 * Real.log base) * (Real.log (H : ℝ)) ^ (4000 * Real.log base)) := by
    have hp_ub : (p : ℝ) ≤ 4000 * Real.log (5000 * (E : ℝ)) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have h5000 : 5000 * (E : ℝ) ≤ 15000 * Real.log (H : ℝ) := by linarith
    have hpow_r : base ^ p ≤ base ^ (4000 * Real.log (15000 * Real.log (H : ℝ)) + 1) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hbase_gt1.le ?_
      have hlog_le := Real.log_le_log (by positivity) h5000
      linarith
    refine le_trans hpow_r (le_of_eq ?_)
    rw [Real.rpow_add (by positivity), Real.rpow_one, mul_comm _ base,
      Real.rpow_def_of_pos (by positivity : 0 < base),
      show Real.log base * (4000 * Real.log (15000 * Real.log (H : ℝ))) =
        Real.log (15000 * Real.log (H : ℝ)) * (4000 * Real.log base) by ring,
      ← Real.rpow_def_of_pos (by positivity : 0 < 15000 * Real.log (H : ℝ)),
      Real.mul_rpow (by norm_num) hlogH_pos.le]
  calc (S_bad.card : ℝ)
      ≤ (2 : ℝ) ^ (A₀ + R_pow + 6) * Real.exp 511 * base ^ p :=
        le_trans hcard_p (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h8H_const (Real.exp_pos _).le) (by positivity))
    _ ≤ (2 : ℝ) ^ (A₀ + R_pow + 6) * Real.exp 511 *
          (base * ((15000 : ℝ) ^ (4000 * Real.log base) * (Real.log (H : ℝ)) ^ (4000 * Real.log base))) :=
        mul_le_mul_of_nonneg_left hbase_pow (by positivity)
    _ = _ := by ring

/-- Per-slice character-sum bound `‖S_{a, K_star L + u}(L)‖ ≤ (3 / 8) * ε₀ / 2^R` via Bézout smoothing +
swap-hypercube reciprocity + non-membership in `mainBad` / `edgeBad` (extracted for crisp heartbeat budget). -/
private lemma polylog_SaK_ub_w271
    (R E L u U A₀_max a : ℕ) (ε₀ η ε₁ : ℝ)
    (hR : 1 ≤ R) (hε₀_pos : 0 < ε₀) (hη_pos : 0 < η) (hη_le4 : η ≤ 1 / 4)
    (h10η : 10 * η ≤ ε₀ / (4 * (2 ^ R : ℝ)))
    (hε₁_pos : 0 < ε₁)
    (hA0_geR : R + 5 ≤ A₀_max) (hA0_geT : Nat.ceil (η⁻¹ ^ 2) + 6 ≤ A₀_max)
    (hE_ge : A₀_max + 3 + R + 20 ≤ E)
    (hL_ge_2E2 : 2 ^ (E - 2) ≤ L) (hL100 : 100 ≤ L)
    (h8U2 : 8 * (U + 1) ^ 2 ≤ 2 ^ (E - 2))
    (h2B : 2 * (E + Nat.ceil (η⁻¹ ^ 2) + 5) ≤ 2 ^ (E - 2))
    (ha1 : 1 ≤ a) (ha2 : a < 2 ^ R) (hu : u ≤ U) (hK_lt : K_star L + u < L)
    (hEKL_ne : (EKL_set L (K_star L + u)).Nonempty)
    (h800_ε1 : 800 * ε₁ ≤ (ε₀ / (16 * (2 ^ R : ℝ) * (3 * Real.log (1 / η) + 5))) / 2)
    (herr_small : (3200 * (θ_c + 1) * ((2 ^ R : ℝ) * ((Nat.ceil (η⁻¹ ^ 2) : ℝ) + 1)) *
        (3 : ℝ) ^ (Nat.ceil (η⁻¹ ^ 2) + 5)) * (E : ℝ) * (3 : ℝ) ^ E / (3 : ℝ) ^ (2 ^ (E - 3)) ≤
      (ε₀ / (16 * (2 ^ R : ℝ) * (3 * Real.log (1 / η) + 5))) / 2)
    (hmain_ok : ∀ t ∈ Finset.Icc (-(Nat.ceil (η⁻¹ ^ 2) : ℤ)) (Nat.ceil (η⁻¹ ^ 2) : ℤ),
      let zL : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)
      let s : ℕ := zL.val % 2 ^ R
      let a' : ℕ := ((a : ZMod (2 ^ R)) * ((s : ZMod (2 ^ R))⁻¹)).val
      let c_m : ℤ := (a' : ℤ) + (2 ^ R : ℤ) * t
      let v : ℕ := c_m.natAbs.factorization 2
      let c_odd : ℤ := c_m / (2 : ℤ) ^ v
      let B_eff := E + v - 3 - R
      YE_polylog E (B_eff + 4) A₀_max B_eff R v u c_odd zL ≤ ε₁)
    (hedge_ok : ∀ t ∈ (Finset.Icc (-(Nat.ceil (η⁻¹ ^ 2) : ℤ)) (Nat.ceil (η⁻¹ ^ 2) : ℤ)).erase 0,
      let zL : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)
      let v : ℕ := t.natAbs.factorization 2
      let c_odd : ℤ := t / (2 : ℤ) ^ v
      let B_eff := E + v - 3
      YE_polylog E (B_eff + 4) A₀_max B_eff 0 v u c_odd zL ≤ ε₁) :
    ‖(1 / ((EKL_set L (K_star L + u)).card : ℂ)) *
      ∑ Z ∈ EKL_set L (K_star L + u), eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
    (3 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ) := by
  obtain ⟨hth_lo, hth_hi, _, _, _, _, _, _⟩ := theta_p_q_brackets_w271
  set T_sm : ℕ := Nat.ceil (η⁻¹ ^ 2)
  set log_fac : ℝ := 3 * Real.log (1 / η) + 5
  have hlog_fac_ge5 : 5 ≤ log_fac := by
    have h1 : (4 : ℝ) ≤ 1 / η := by rw [le_div_iff₀ hη_pos]; linarith
    have h2 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by linarith)
    dsimp [log_fac]; linarith
  set ε_thr : ℝ := ε₀ / (16 * (2 ^ R : ℝ) * log_fac)
  have hε_thr_pos : 0 < ε_thr := by dsimp [ε_thr]; positivity
  set M_coeff : ℝ := 3200 * (θ_c + 1) * ((2 ^ R : ℝ) * ((T_sm : ℝ) + 1)) * (3 : ℝ) ^ (T_sm + 5)
  set K := K_star L + u
  have hy0_lt : ∀ Z ∈ EKL_set L K, y0Terras Z < 3 ^ K := fun Z hZ => by
    have hc := (Finset.mem_filter.mp hZ).2.1
    rw [← hc]; unfold y0Terras; have : NeZero (3 ^ countTrue Z) := ⟨by positivity⟩; exact ZMod.val_lt _
  have hbez := theorem_bezout_smoothing_explicit_l1
    (EKL_set L K) hEKL_ne y0Terras K R a hR ha1 ha2 hy0_lt η hη_pos hη_le4
  obtain ⟨hdiv_prop, hramp_sum, hchi_sum, hS_le⟩ := hbez
  set a' := bezoutAPrime K R a
  set ξ_R := bezoutXi K R
  set zL : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ K
  have hzL_mod : zL.val % 2 ^ R = bezoutS K R := by
    have hdvd : 2 ^ R ∣ 2 ^ E := pow_dvd_pow 2 (by omega)
    have hu3R : IsUnit (3 : ZMod (2 ^ R)) :=
      (ZMod.isUnit_iff_coprime 3 (2 ^ R)).mpr ((by decide : Nat.Coprime 3 2).pow_right R)
    have hu3E : IsUnit (3 : ZMod (2 ^ E)) :=
      (ZMod.isUnit_iff_coprime 3 (2 ^ E)).mpr ((by decide : Nat.Coprime 3 2).pow_right E)
    have h1 : (zL.val : ZMod (2 ^ R)) = -(((3 : ZMod (2 ^ R)) ^ K)⁻¹) := by
      have hc := map_natCast (ZMod.castHom hdvd (ZMod (2 ^ R))) zL.val
      rw [ZMod.natCast_zmod_val] at hc
      rw [← hc]; dsimp only [zL]; rw [map_neg, map_pow]
      have hinv : ZMod.castHom hdvd (ZMod (2 ^ R)) ((3 : ZMod (2 ^ E))⁻¹) = (3 : ZMod (2 ^ R))⁻¹ := by
        apply hu3R.mul_left_cancel
        have h3 := congrArg (ZMod.castHom hdvd (ZMod (2 ^ R))) (ZMod.mul_inv_of_unit (3 : ZMod (2 ^ E)) hu3E)
        rw [map_mul, map_one, map_ofNat] at h3
        rw [h3, ZMod.mul_inv_of_unit _ hu3R]
      rw [hinv]; congr 1
      apply (hu3R.pow K).mul_left_cancel
      rw [← mul_pow, ZMod.mul_inv_of_unit _ hu3R, one_pow, ZMod.mul_inv_of_unit _ (hu3R.pow K)]
    have hv := congrArg ZMod.val h1
    have : NeZero (2 ^ R) := ⟨by positivity⟩
    rw [ZMod.val_natCast] at hv; exact hv
  have hbez_id : 2 ^ R * ξ_R = 1 + bezoutS K R * 3 ^ K := by
    have : NeZero (2 ^ R) := ⟨by positivity⟩
    have hu3K : IsUnit ((3 : ZMod (2 ^ R)) ^ K) :=
      ((ZMod.isUnit_iff_coprime 3 (2 ^ R)).mpr ((by decide : Nat.Coprime 3 2).pow_right R)).pow K
    have h0 : ((1 + bezoutS K R * 3 ^ K : ℕ) : ZMod (2 ^ R)) = 0 := by
      push_cast; unfold bezoutS; rw [ZMod.natCast_zmod_val, neg_mul, ZMod.inv_mul_of_unit _ hu3K, add_neg_cancel]
    have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp h0
    unfold ξ_R bezoutXi; exact Nat.mul_div_cancel' hdvd
  have hK_ge : 2 ^ (E - 3) ≤ K := by
    have h1 : (L : ℝ) / θ_c ≤ (K : ℝ) := by
      have hceil : (L : ℝ) / θ_c ≤ (K_star L : ℝ) := Nat.le_ceil ((L : ℝ) / θ_c)
      dsimp only [K]; push_cast; linarith
    have h2 : ((2 ^ (E - 3) : ℕ) : ℝ) ≤ (L : ℝ) / θ_c := by
      have h2E : 2 * 2 ^ (E - 3) = 2 ^ (E - 2) := by
        rw [show E - 2 = (E - 3) + 1 by omega, pow_succ']
      have hL_ge : 2 * ((2 ^ (E - 3) : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 2 * 2 ^ (E - 3) ≤ L)
      rw [le_div_iff₀ (by linarith)]; nlinarith
    exact_mod_cast le_trans h2 h1
  have h8uL : 8 * (u + 1) ^ 2 ≤ L :=
    le_trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 2)) (le_trans h8U2 hL_ge_2E2)
  have hmain_ub : ∀ t ∈ Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ),
      ‖(1 / ((EKL_set L K).card : ℂ)) *
        ∑ Z ∈ EKL_set L K, eTorus ((((a' * ξ_R : ℕ) + t : ℤ) : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ))‖ ≤
      ε_thr := by
    intro t ht
    set c_m : ℤ := (a' : ℤ) + (2 ^ R : ℤ) * t
    set v : ℕ := c_m.natAbs.factorization 2
    set c_odd : ℤ := c_m / (2 : ℤ) ^ v
    have hv_lt_R : v < R := by
      by_contra hge; push Not at hge
      have h2v : 2 ^ v ∣ c_m.natAbs := Nat.ordProj_dvd c_m.natAbs 2
      have h2R : 2 ^ R ∣ c_m.natAbs := dvd_trans (pow_dvd_pow 2 hge) h2v
      exact (hdiv_prop t).1 (Int.natCast_dvd.mpr h2R)
    have hcm_eq : c_m = c_odd * (2 : ℤ) ^ v := by
      have h2vz : (2 : ℤ) ^ v ∣ c_m := Int.natCast_dvd.mpr (Nat.ordProj_dvd c_m.natAbs 2)
      exact (Int.ediv_mul_cancel h2vz).symm
    have hcong : (2 : ZMod (3 ^ K)) ^ R * ((((a' * ξ_R : ℕ) + t : ℤ)) : ZMod (3 ^ K)) =
        (c_odd : ZMod (3 ^ K)) * (2 : ZMod (3 ^ K)) ^ v := by
      have h1 : (2 : ZMod (3 ^ K)) ^ R * ((((a' * ξ_R : ℕ) + t : ℤ)) : ZMod (3 ^ K)) = (c_m : ZMod (3 ^ K)) := by
        push_cast
        have h2xi : (2 : ZMod (3 ^ K)) ^ R * (ξ_R : ZMod (3 ^ K)) = 1 := by
          have h := congrArg (fun m : ℕ => (m : ZMod (3 ^ K))) hbez_id
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
            ZMod.natCast_self, mul_zero, add_zero] at h
          exact h
        calc (2 : ZMod (3 ^ K)) ^ R * ((a' : ZMod (3 ^ K)) * (ξ_R : ZMod (3 ^ K)) + (t : ZMod (3 ^ K)))
            = (a' : ZMod (3 ^ K)) * ((2 : ZMod (3 ^ K)) ^ R * (ξ_R : ZMod (3 ^ K))) +
              (2 : ZMod (3 ^ K)) ^ R * (t : ZMod (3 ^ K)) := by ring
          _ = (a' : ZMod (3 ^ K)) + (2 : ZMod (3 ^ K)) ^ R * (t : ZMod (3 ^ K)) := by rw [h2xi, mul_one]
          _ = (c_m : ZMod (3 ^ K)) := by dsimp only [c_m]; push_cast; rfl
      rw [h1, hcm_eq]; push_cast; rfl
    set B_eff := E + v - 3 - R
    set B_end := B_eff + 4
    have hYE_ub := EKL_swap_reciprocity_YE_bound_w271 E L B_end A₀_max B_eff R v u
      ((a' * ξ_R : ℕ) + t) c_odd hL100 (by dsimp [B_end, B_eff]; omega) (by omega) (by dsimp [B_end]; omega)
      (by dsimp [B_eff]; omega) (by omega) (by dsimp [B_eff]; omega) hK_lt h8uL hcong
    have hYE_le_ε1 : YE_polylog E B_end A₀_max B_eff R v u c_odd zL ≤ ε₁ := by
      have hm := hmain_ok t ht
      dsimp only [B_end, B_eff, c_odd, v, c_m, a', bezoutAPrime, zL, K] at hm ⊢
      rwa [hzL_mod] at hm
    have herr_le : 3200 * (θ_c + 1) * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K ≤ ε_thr / 2 := by
      have hc_le : |(c_odd : ℝ)| ≤ (2 ^ R : ℝ) * ((T_sm : ℝ) + 1) := by
        have h1 : |(c_odd : ℝ)| ≤ |(c_m : ℝ)| := by
          rw [hcm_eq]; push_cast; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ v)]
          exact le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ v))
        have ha'_lt : (a' : ℝ) ≤ (2 ^ R : ℝ) := by
          have : NeZero (2 ^ R) := ⟨by positivity⟩
          exact_mod_cast le_of_lt (ZMod.val_lt _)
        have ht_abs : |(t : ℝ)| ≤ (T_sm : ℝ) := by
          have ⟨h1, h2⟩ := Finset.mem_Icc.mp ht
          rw [abs_le]; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
        have htri : |(c_m : ℝ)| ≤ (a' : ℝ) + (2 ^ R : ℝ) * |(t : ℝ)| := by
          dsimp only [c_m]; push_cast
          calc |(a' : ℝ) + (2 ^ R : ℝ) * (t : ℝ)|
              ≤ |(a' : ℝ)| + |(2 ^ R : ℝ) * (t : ℝ)| := abs_add_le _ _
            _ = (a' : ℝ) + (2 ^ R : ℝ) * |(t : ℝ)| := by
                rw [abs_of_nonneg (Nat.cast_nonneg _), abs_mul, abs_of_pos (by positivity)]
        nlinarith
      have h3B : (3 : ℝ) ^ B_end ≤ (3 : ℝ) ^ (T_sm + 5) * (3 : ℝ) ^ E := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by dsimp [B_end, B_eff]; omega)
      have h3K : (3 : ℝ) ^ (2 ^ (E - 3)) ≤ (3 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hK_ge
      calc 3200 * (θ_c + 1) * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K
          ≤ 3200 * (θ_c + 1) * (E : ℝ) * ((2 ^ R : ℝ) * ((T_sm : ℝ) + 1)) *
              ((3 : ℝ) ^ (T_sm + 5) * (3 : ℝ) ^ E) / (3 : ℝ) ^ (2 ^ (E - 3)) :=
            div_le_div₀ (by positivity)
              (mul_le_mul (mul_le_mul_of_nonneg_left hc_le (by positivity)) h3B (by positivity) (by positivity))
              (by positivity) h3K
        _ = M_coeff * (E : ℝ) * (3 : ℝ) ^ E / (3 : ℝ) ^ (2 ^ (E - 3)) := by dsimp [M_coeff]; ring
        _ ≤ ε_thr / 2 := herr_small
    calc _ ≤ 800 * YE_polylog E B_end A₀_max B_eff R v u c_odd zL +
            3200 * (θ_c + 1) * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K := hYE_ub
      _ ≤ 800 * ε₁ + ε_thr / 2 := add_le_add (mul_le_mul_of_nonneg_left hYE_le_ε1 (by norm_num)) herr_le
      _ ≤ ε_thr := by linarith
  have hedge_ub : ∀ t ∈ (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0,
      ‖(1 / ((EKL_set L K).card : ℂ)) *
        ∑ Z ∈ EKL_set L K, eTorus ((t : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ))‖ ≤
      ε_thr := by
    intro t ht
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    have htI := (Finset.mem_erase.mp ht).2
    set v : ℕ := t.natAbs.factorization 2
    set c_odd : ℤ := t / (2 : ℤ) ^ v
    have hv_le : v ≤ T_sm := by
      have h2v : 2 ^ v ≤ t.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr ht0) (Nat.ordProj_dvd t.natAbs 2)
      have ht_le : t.natAbs ≤ T_sm := by have ⟨h1, h2⟩ := Finset.mem_Icc.mp htI; omega
      have hv_lt : v < 2 ^ v := Nat.lt_two_pow_self
      omega
    have ht_eq : t = c_odd * (2 : ℤ) ^ v := by
      have h2vz : (2 : ℤ) ^ v ∣ t := Int.natCast_dvd.mpr (Nat.ordProj_dvd t.natAbs 2)
      exact (Int.ediv_mul_cancel h2vz).symm
    have hcong : (2 : ZMod (3 ^ K)) ^ 0 * (t : ZMod (3 ^ K)) =
        (c_odd : ZMod (3 ^ K)) * (2 : ZMod (3 ^ K)) ^ v := by
      rw [pow_zero, one_mul, ht_eq]; push_cast; rfl
    set B_eff := E + v - 3
    set B_end := B_eff + 4
    have hYE_ub := EKL_swap_reciprocity_YE_bound_w271 E L B_end A₀_max B_eff 0 v u t c_odd
      hL100 (by dsimp [B_end, B_eff]; omega) (by omega) (by dsimp [B_end]; omega)
      (by dsimp [B_eff]; omega) (by omega) (by dsimp [B_eff]; omega) hK_lt h8uL hcong
    have hYE_le_ε1 : YE_polylog E B_end A₀_max B_eff 0 v u c_odd zL ≤ ε₁ := hedge_ok t ht
    have herr_le : 3200 * (θ_c + 1) * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K ≤ ε_thr / 2 := by
      have hc_le : |(c_odd : ℝ)| ≤ (2 ^ R : ℝ) * ((T_sm : ℝ) + 1) := by
        have h1 : |(c_odd : ℝ)| ≤ |(t : ℝ)| := by
          rw [ht_eq]; push_cast; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ v)]
          exact le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ v))
        have ht_abs : |(t : ℝ)| ≤ (T_sm : ℝ) := by
          have ⟨h1, h2⟩ := Finset.mem_Icc.mp htI; rw [abs_le]; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
        have h2R1 : (1 : ℝ) ≤ (2 ^ R : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ R)
        nlinarith
      have h3B : (3 : ℝ) ^ B_end ≤ (3 : ℝ) ^ (T_sm + 5) * (3 : ℝ) ^ E := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by dsimp [B_end, B_eff]; omega)
      have h3K : (3 : ℝ) ^ (2 ^ (E - 3)) ≤ (3 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hK_ge
      calc _ ≤ 3200 * (θ_c + 1) * (E : ℝ) * ((2 ^ R : ℝ) * ((T_sm : ℝ) + 1)) *
              ((3 : ℝ) ^ (T_sm + 5) * (3 : ℝ) ^ E) / (3 : ℝ) ^ (2 ^ (E - 3)) :=
            div_le_div₀ (by positivity)
              (mul_le_mul (mul_le_mul_of_nonneg_left hc_le (by positivity)) h3B (by positivity) (by positivity))
              (by positivity) h3K
        _ = M_coeff * (E : ℝ) * (3 : ℝ) ^ E / (3 : ℝ) ^ (2 ^ (E - 3)) := by dsimp [M_coeff]; ring
        _ ≤ ε_thr / 2 := herr_small
    calc _ ≤ 800 * YE_polylog E B_end A₀_max B_eff 0 v u c_odd zL +
            3200 * (θ_c + 1) * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K := hYE_ub
      _ ≤ 800 * ε₁ + ε_thr / 2 := add_le_add (mul_le_mul_of_nonneg_left hYE_le_ε1 (by norm_num)) herr_le
      _ ≤ ε_thr := by linarith
  have hramp_nn : ∀ t : ℤ, 0 ≤ rampMaj η t := fun t => by
    unfold rampMaj; split_ifs
    · norm_num
    · exact le_min (div_nonneg (by positivity) (abs_nonneg _)) (div_nonneg (by norm_num) (by positivity))
  have hchi_nn : ∀ t : ℤ, 0 ≤ (Real.sin (2 * Real.pi * (t : ℝ) * η)) ^ 2 / (2 * Real.pi ^ 2 * (t : ℝ) ^ 2 * η) :=
    fun t => div_nonneg (sq_nonneg _) (by positivity)
  have hsum1 : ∑ t ∈ Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ),
      rampMaj η t * ‖(1 / ((EKL_set L K).card : ℂ)) *
        ∑ Z ∈ EKL_set L K, eTorus ((((a' * ξ_R : ℕ) + t : ℤ) : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ))‖ ≤
      log_fac * ε_thr := by
    calc _ ≤ ∑ t ∈ Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ), rampMaj η t * ε_thr :=
          Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hmain_ub t ht) (hramp_nn t)
      _ = (∑ t ∈ Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ), rampMaj η t) * ε_thr := (Finset.sum_mul ..).symm
      _ ≤ log_fac * ε_thr := mul_le_mul_of_nonneg_right hramp_sum hε_thr_pos.le
  have hsum2 : ∑ t ∈ (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0,
      ((Real.sin (2 * Real.pi * (t : ℝ) * η)) ^ 2 / (2 * Real.pi ^ 2 * (t : ℝ) ^ 2 * η)) *
        ‖(1 / ((EKL_set L K).card : ℂ)) *
          ∑ Z ∈ EKL_set L K, eTorus ((t : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ))‖ ≤
      ε_thr := by
    calc _ ≤ ∑ t ∈ (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0,
            ((Real.sin (2 * Real.pi * (t : ℝ) * η)) ^ 2 / (2 * Real.pi ^ 2 * (t : ℝ) ^ 2 * η)) * ε_thr :=
          Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hedge_ub t ht) (hchi_nn t)
      _ = (∑ t ∈ (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0, _) * ε_thr := (Finset.sum_mul ..).symm
      _ ≤ 1 * ε_thr := mul_le_mul_of_nonneg_right hchi_sum hε_thr_pos.le
      _ = ε_thr := one_mul _
  have hlog_thr : log_fac * ε_thr = ε₀ / (16 * (2 ^ R : ℝ)) := by
    dsimp only [ε_thr]; field_simp [(by linarith : log_fac ≠ 0), (by positivity : (2 ^ R : ℝ) ≠ 0)]
  have h4thr_le : 4 * ε_thr ≤ ε₀ / (16 * (2 ^ R : ℝ)) := by
    rw [← hlog_thr]; nlinarith [hlog_fac_ge5, hε_thr_pos]
  have hS_step : ‖(1 / ((EKL_set L K).card : ℂ)) *
        ∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
      10 * η + log_fac * ε_thr + 4 * ε_thr := by
    refine le_trans hS_le (add_le_add (add_le_add le_rfl ?_) (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    · exact hsum1
    · exact hsum2
  calc _ ≤ 10 * η + log_fac * ε_thr + 4 * ε_thr := hS_step
    _ ≤ ε₀ / (4 * (2 ^ R : ℝ)) + ε₀ / (16 * (2 ^ R : ℝ)) + ε₀ / (16 * (2 ^ R : ℝ)) :=
        add_le_add (add_le_add h10η (le_of_eq hlog_thr)) h4thr_le
    _ = (3 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ) := by ring

/-- **Pillar 1, Theorem 3 (`theorem_nine_fold_amgm_and_polylog_exceptional_horizons`).**
Conjunction of:
1. **Zero-Hölder 9-Fold AM-GM**: for any `X : Fin 9 → ℝ` with `∀ a, 0 ≤ X a`,
   `∏ a : Fin 9, X a ≤ (1 / 9) * ∑ a : Fin 9, (X a) ^ 9`.
2. **FIRST-EVER KERNEL-VERIFIED POLYLOGARITHMIC (`β = 0`) EXCEPTIONAL-HORIZON COLLAPSE ON `E_1(L)`**:
   For EVERY fixed `R ≥ 1` and `0 < ε₀ < 1 / 2`, there exist explicit positive constants
   `C₁, C₂ > 0` (depending ONLY on `R` and `ε₀`) such that for EVERY starting horizon `M` and
   EVERY window width `3 ≤ H ≤ M`:
   `(((Finset.Ico M (M + H)).filter (fun L => ε₀ < TV_R_E1L R L)).card : ℝ) ≤ C₁ * (Real.log (H : ℝ)) ^ C₂`! -/
theorem theorem_nine_fold_amgm_and_polylog_exceptional_horizons :
    (∀ (X : Fin 9 → ℝ), (∀ a, 0 ≤ X a) →
      ∏ a : Fin 9, X a ≤ (1 / 9 : ℝ) * ∑ a : Fin 9, (X a) ^ 9) ∧
    (∀ (R : ℕ) (ε₀ : ℝ), 1 ≤ R → 0 < ε₀ → ε₀ < 1 / 2 →
      ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
        ∀ (M H : ℕ), 3 ≤ H → H ≤ M →
          (((Finset.Ico M (M + H)).filter (fun L => ε₀ < TV_R_E1L R L)).card : ℝ) ≤
            C₁ * (Real.log (H : ℝ)) ^ C₂) := by
  refine ⟨nine_fold_amgm_w271, ?_⟩
  intro R ε₀ hR hε₀_pos hε₀_lt
  obtain ⟨hth_lo, hth_hi, _, _, _, _, _, _⟩ := theta_p_q_brackets_w271
  -- Fixed `(R, ε₀)` parameters!
  set η : ℝ := min (1 / 4 : ℝ) (ε₀ / (40 * (2 ^ R : ℝ)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le4 : η ≤ 1 / 4 := min_le_left _ _
  have h10η : 10 * η ≤ ε₀ / (4 * (2 ^ R : ℝ)) := by
    have h1 : η ≤ ε₀ / (40 * (2 ^ R : ℝ)) := min_le_right _ _
    have h2 : 10 * (ε₀ / (40 * (2 ^ R : ℝ))) = ε₀ / (4 * (2 ^ R : ℝ)) := by ring
    linarith
  set T_sm : ℕ := Nat.ceil (η⁻¹ ^ 2)
  set log_fac : ℝ := 3 * Real.log (1 / η) + 5
  have hlog_fac_ge5 : 5 ≤ log_fac := by
    have h1 : (4 : ℝ) ≤ 1 / η := by rw [le_div_iff₀ hη_pos]; linarith
    have h2 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by linarith)
    dsimp [log_fac]; linarith
  -- Choose `U : ℕ` so `240 * (4 / 5)^(U + 1) ≤ ε₀ / (4 * 2^R)`.
  have hex_U : ∃ U : ℕ, 240 * (4 / 5 : ℝ) ^ (U + 1) ≤ ε₀ / (4 * (2 ^ R : ℝ)) := by
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num : (4 / 5 : ℝ) < 1)
    have hpos_t : 0 < ε₀ / (960 * (2 ^ R : ℝ)) := by positivity
    obtain ⟨U, hU⟩ := (Metric.tendsto_atTop.mp hlim) (ε₀ / (960 * (2 ^ R : ℝ))) hpos_t
    refine ⟨U, ?_⟩
    have h1 := hU (U + 1) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have h2 : 240 * (ε₀ / (960 * (2 ^ R : ℝ))) = ε₀ / (4 * (2 ^ R : ℝ)) := by ring
    nlinarith
  obtain ⟨U, hU_tail⟩ := hex_U
  set ε_thr : ℝ := ε₀ / (16 * (2 ^ R : ℝ) * log_fac)
  have hε_thr_pos : 0 < ε_thr := by dsimp [ε_thr]; positivity
  set ε₁ : ℝ := min 1 (ε_thr / 1600)
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (by positivity)
  have hε₁_le1 : ε₁ ≤ 1 := min_le_left _ _
  have h800_ε1 : 800 * ε₁ ≤ ε_thr / 2 := by have : ε₁ ≤ ε_thr / 1600 := min_le_right _ _; linarith
  set A₀_max : ℕ := max (R + 5) (T_sm + 6)
  set C₂ : ℝ := 4000 * Real.log ((θ_c + 1) / ε₁)
  have hbase_gt1 : 1 < (θ_c + 1) / ε₁ := by rw [one_lt_div hε₁_pos]; linarith
  have hC2_pos : 0 < C₂ := mul_pos (by norm_num) (Real.log_pos hbase_gt1)
  -- Large threshold `E₀` (depending ONLY on `R, ε₀`) so that for all `E ≥ E₀` (`H ≥ 2^(E₀ - 2)`):
  -- (i) `L ≥ 2^(E - 2) ≥ max 100 (8 * (U + 1)^2)` and `2 * (E + T_sm + 5) ≤ L` and `K_star L + U < L`,
  -- (ii) Reciprocity error `3200 * (θ_c + 1) * E * (2^R * (T_sm + 1)) * 3^(E + T_sm + 5) / 3^(L / 2) ≤ ε_thr / 2`!
  set M_coeff : ℝ := 3200 * (θ_c + 1) * ((2 ^ R : ℝ) * ((T_sm : ℝ) + 1)) * (3 : ℝ) ^ (T_sm + 5)
  have hex_E0 : ∃ E₀ : ℕ, A₀_max + 3 + R + 20 ≤ E₀ ∧
      (∀ E : ℕ, E₀ ≤ E →
        100 ≤ 2 ^ (E - 2) ∧
        8 * (U + 1) ^ 2 ≤ 2 ^ (E - 2) ∧
        2 * (E + T_sm + 5) ≤ 2 ^ (E - 2) ∧
        8 * (U + 1) ≤ 2 ^ (E - 2) ∧
        M_coeff * (E : ℝ) * (3 : ℝ) ^ E / (3 : ℝ) ^ (2 ^ (E - 3)) ≤ ε_thr / 2) := by
    -- Elementary growth: for `E ≥ E₀`, `2^(E - 3) ≥ 4 * E`, so `3^E / 3^(2^(E-3)) ≤ 3^(-3 E)` → 0!
    -- Even simpler: `E ≤ 2^(E - 5)` for `E ≥ 10`, so `2^(E - 3) ≥ 4 * E` for `E ≥ 10`!
    have hpow_ge : ∀ n : ℕ, 10 ≤ n → 4 * n ≤ 2 ^ (n - 3) := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        by_cases hm : m < 10
        · have : m = 9 := by omega
          subst this; norm_num
        · have h1 := ih (by omega)
          have h2 : 2 ^ (m + 1 - 3) = 2 * 2 ^ (m - 3) := by
            rw [show m + 1 - 3 = (m - 3) + 1 by omega, pow_succ']
          omega
    -- Pick `E₁` so `M_coeff * (1 / 2)^E₁ ≤ ε_thr / 2` (using `E * 3^(-3 E) ≤ (1/2)^E`!).
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hpos_t : 0 < (ε_thr / 2) / (M_coeff + 1) := by positivity
    obtain ⟨E₁, hE₁⟩ := (Metric.tendsto_atTop.mp hlim) ((ε_thr / 2) / (M_coeff + 1)) hpos_t
    set E₀ : ℕ := max (max (A₀_max + 3 + R + 20) E₁) (max 20 (max (8 * (U + 1) ^ 2) (2 * T_sm + 100)))
    refine ⟨E₀, by omega, fun E hE => ?_⟩
    have hE10 : 10 ≤ E := by omega
    have h4E : 4 * E ≤ 2 ^ (E - 3) := hpow_ge E hE10
    have h2E2 : 2 ^ (E - 2) = 2 * 2 ^ (E - 3) := by
      rw [show E - 2 = (E - 3) + 1 by omega, pow_succ']
    have h8E : 8 * E ≤ 2 ^ (E - 2) := by omega
    have hU_sq : U + 1 ≤ (U + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    have h1 := hE₁ E (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have hE_le_2E : (E : ℝ) ≤ (2 : ℝ) ^ E := by
      have : E ≤ 2 ^ E := le_of_lt (Nat.lt_two_pow_self (n := E))
      exact_mod_cast this
    have h3_bound : (E : ℝ) * (3 : ℝ) ^ E / (3 : ℝ) ^ (2 ^ (E - 3)) ≤ (1 / 2 : ℝ) ^ E := by
      have h3pow : (3 : ℝ) ^ (4 * E) ≤ (3 : ℝ) ^ (2 ^ (E - 3)) := pow_le_pow_right₀ (by norm_num) h4E
      have h4 : (E : ℝ) * (3 : ℝ) ^ E * (2 : ℝ) ^ E ≤ (3 : ℝ) ^ (4 * E) := by
        calc (E : ℝ) * (3 : ℝ) ^ E * (2 : ℝ) ^ E
            ≤ (2 : ℝ) ^ E * (3 : ℝ) ^ E * (2 : ℝ) ^ E :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE_le_2E (by positivity)) (by positivity)
          _ = (12 : ℝ) ^ E := by rw [← mul_pow, ← mul_pow]; norm_num
          _ ≤ (81 : ℝ) ^ E := pow_le_pow_left₀ (by norm_num) (by norm_num) E
          _ = (3 : ℝ) ^ (4 * E) := by rw [pow_mul]; norm_num
      rw [one_div_pow, div_le_iff₀ (by positivity), one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      exact le_trans h4 h3pow
    have hM_nn : 0 ≤ M_coeff := by dsimp [M_coeff]; positivity
    calc M_coeff * (E : ℝ) * (3 : ℝ) ^ E / (3 : ℝ) ^ (2 ^ (E - 3))
        = M_coeff * ((E : ℝ) * (3 : ℝ) ^ E / (3 : ℝ) ^ (2 ^ (E - 3))) := by ring
      _ ≤ M_coeff * (1 / 2 : ℝ) ^ E := mul_le_mul_of_nonneg_left h3_bound hM_nn
      _ ≤ (M_coeff + 1) * ((ε_thr / 2) / (M_coeff + 1)) :=
          mul_le_mul (by linarith) h1.le (by positivity) (by linarith)
      _ = ε_thr / 2 := mul_div_cancel₀ _ (by linarith)
  obtain ⟨E₀, hE0_lo, hE0_props⟩ := hex_E0
  set H₀ : ℕ := 2 ^ (E₀ - 2)
  set C_single : ℝ := 2 ^ (A₀_max + R + 6) * Real.exp 511 * ((θ_c + 1) / ε₁) *
    (15000 : ℝ) ^ (4000 * Real.log ((θ_c + 1) / ε₁))
  set N_fam : ℝ := ((2 ^ R : ℕ) : ℝ) * ((U + 1 : ℕ) : ℝ) * (4 * (T_sm : ℝ) + 4)
  set C₁ : ℝ := max (N_fam * C_single) ((H₀ : ℝ) + 1)
  refine ⟨C₁, C₂, lt_of_lt_of_le (by positivity) (le_max_right _ _), hC2_pos, ?_⟩
  intro M H hH3 hHM
  -- Small `H < H₀` branch: trivial since `Real.log H ≥ Real.log 3 > 1`!
  by_cases hH_small : H < H₀
  · have hlog3_gt1 : (1 : ℝ) < Real.log (H : ℝ) := by
      have h3H : (3 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH3
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log 3 := Real.log_lt_log (Real.exp_pos _) (lt_trans Real.exp_one_lt_d9 (by norm_num))
        _ ≤ Real.log (H : ℝ) := Real.log_le_log (by norm_num) h3H
    have hpow_ge1 : (1 : ℝ) ≤ (Real.log (H : ℝ)) ^ C₂ := Real.one_le_rpow hlog3_gt1.le hC2_pos.le
    have hcard_le : (((Finset.Ico M (M + H)).filter (fun L => ε₀ < TV_R_E1L R L)).card : ℝ) ≤ (H : ℝ) := by
      have h1 := Finset.card_le_card (Finset.filter_subset (fun L => ε₀ < TV_R_E1L R L) (Finset.Ico M (M + H)))
      rw [Nat.card_Ico, Nat.add_sub_cancel_left] at h1; exact_mod_cast h1
    have hH_le : (H : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast le_of_lt hH_small
    have hH_lt : (H : ℝ) ≤ C₁ := le_trans hH_le (le_trans (by linarith) (le_max_right _ _))
    calc _ ≤ (H : ℝ) := hcard_le
      _ ≤ C₁ * 1 := by linarith
      _ ≤ C₁ * (Real.log (H : ℝ)) ^ C₂ :=
          mul_le_mul_of_nonneg_left hpow_ge1 (lt_of_lt_of_le (by positivity) (le_max_right _ _)).le
  · -- Main large-`H` branch (`H₀ ≤ H`)!
    push Not at hH_small
    set E : ℕ := Nat.log 2 H + 2
    have hH_lo : 2 ^ (E - 2) ≤ H := by
      dsimp only [E]; rw [Nat.add_sub_cancel]; exact Nat.pow_log_le_self 2 (by omega)
    have hH_hi : H < 2 ^ (E - 1) := by
      dsimp only [E]; rw [show Nat.log 2 H + 2 - 1 = Nat.log 2 H + 1 by omega]
      exact Nat.lt_pow_succ_log_self (by norm_num) H
    have hE_ge_E0 : E₀ ≤ E := by
      by_contra hlt; push Not at hlt
      have hle : E - 1 ≤ E₀ - 2 := by omega
      have hpow : 2 ^ (E - 1) ≤ 2 ^ (E₀ - 2) := Nat.pow_le_pow_right (by norm_num) hle
      omega
    obtain ⟨h100, h8U2, h2B, h8U, herr_small⟩ := hE0_props E hE_ge_E0
    -- Define the finite union of bad sets across main `(a, u, t)` and edge `(u, t ≠ 0)`!
    let mainBad (a u : ℕ) (t : ℤ) : Finset ℕ :=
      (Finset.Ico M (M + H)).filter (fun L =>
        let zL : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)
        let s : ℕ := zL.val % 2 ^ R
        let a' : ℕ := ((a : ZMod (2 ^ R)) * ((s : ZMod (2 ^ R))⁻¹)).val
        let c_m : ℤ := (a' : ℤ) + (2 ^ R : ℤ) * t
        let v : ℕ := c_m.natAbs.factorization 2
        let c_odd : ℤ := c_m / (2 : ℤ) ^ v
        let B_eff := E + v - 3 - R
        ε₁ < YE_polylog E (B_eff + 4) A₀_max B_eff R v u c_odd zL)
    let edgeBad (u : ℕ) (t : ℤ) : Finset ℕ :=
      (Finset.Ico M (M + H)).filter (fun L =>
        let zL : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)
        let v : ℕ := t.natAbs.factorization 2
        let c_odd : ℤ := t / (2 : ℤ) ^ v
        let B_eff := E + v - 3
        ε₁ < YE_polylog E (B_eff + 4) A₀_max B_eff 0 v u c_odd zL)
    -- Step 1: Every `L ∈ [M, M + H)` with `ε₀ < TV_R_E1L R L` lies in SOME `mainBad a u t` or `edgeBad u t`!
    have hcover : (Finset.Ico M (M + H)).filter (fun L => ε₀ < TV_R_E1L R L) ⊆
        ((Finset.Ico (1 : ℕ) (2 ^ R)).biUnion fun a =>
          (Finset.range (U + 1)).biUnion fun u =>
            (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).biUnion fun t => mainBad a u t) ∪
        ((Finset.range (U + 1)).biUnion fun u =>
          ((Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0).biUnion fun t => edgeBad u t) := by
      intro L hL
      have ⟨hLI, hTV⟩ := Finset.mem_filter.mp hL
      have hL_ge_H : H ≤ L := le_trans hHM (Finset.mem_Ico.mp hLI).1
      have hL_ge_2E2 : 2 ^ (E - 2) ≤ L := le_trans hH_lo hL_ge_H
      have hL100 : 100 ≤ L := le_trans h100 hL_ge_2E2
      -- Prove by contradiction: if `L` is in NONE of `mainBad` / `edgeBad`, then `TV_R_E1L R L ≤ ε₀`!
      by_contra hnot_mem
      rw [Finset.mem_union] at hnot_mem; push Not at hnot_mem
      obtain ⟨hno_main, hno_edge⟩ := hnot_mem
      -- Nonemptiness of `EKL_set L (K_star L + u)` for `u ≤ U`, and of `E1_set L`.
      have hK_lt_L : ∀ u ≤ U, K_star L + u < L := by
        intro u hu
        have h1 : (K_star L : ℝ) < (L : ℝ) / θ_c + 1 := Nat.ceil_lt_add_one (by positivity)
        have h2 : (K_star L : ℝ) + (u : ℝ) < (L : ℝ) := by
          have hL8 : 8 * ((U : ℝ) + 1) ≤ (L : ℝ) := by exact_mod_cast le_trans h8U hL_ge_2E2
          have huU : (u : ℝ) ≤ (U : ℝ) := by exact_mod_cast hu
          have hdiv : (L : ℝ) / θ_c ≤ (2 / 3 : ℝ) * (L : ℝ) := by
            rw [div_le_iff₀ (by linarith)]; nlinarith
          linarith
        exact_mod_cast h2
      have hEKL_ne : ∀ u ≤ U, (EKL_set L (K_star L + u)).Nonempty := by
        intro u hu
        have hd : 0 < ((K_star L + u : ℕ) : ℝ) * θ_c - (L : ℝ) := by
          have h1 : (L : ℝ) / θ_c ≤ (K_star L : ℝ) := Nat.le_ceil _
          have h2 : (L : ℝ) ≤ (K_star L : ℝ) * θ_c := (div_le_iff₀ (by linarith)).mp h1
          have hne := K_mul_theta_ne_L_w271 (K_star L) L (by omega)
          push_cast; nlinarith [lt_of_le_of_ne h2 hne.symm]
        have hlo := (Wave268.SturmianDualBezoutAndZeroLLTBallotRN.theorem_skip_free_cycle_lemma_EKL_lower
          L (K_star L + u) (by omega) (hK_lt_L u hu) hd).1
        have hch_pos : (0 : ℝ) < (L.choose (K_star L + u) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (le_of_lt (hK_lt_L u hu)))
        have hcard_pos : (0 : ℝ) < ((EKL_set L (K_star L + u)).card : ℝ) :=
          lt_of_lt_of_le (mul_pos (div_pos (by linarith) (by positivity)) hch_pos) hlo
        exact Finset.card_pos.mp (Nat.cast_pos.mp hcard_pos)
      have hE1_ne : (E1_set L).Nonempty := by
        obtain ⟨Z, hZ⟩ := hEKL_ne 0 (Nat.zero_le U)
        exact ⟨Z, Finset.mem_biUnion.mpr ⟨K_star L, Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt (hK_lt_L 0 (Nat.zero_le U))⟩,
          by simpa using hZ⟩⟩
      -- Bound `‖S_{a, K_star L + u}(L)‖ ≤ (3 / 8) * ε₀ / 2^R` for every `a ∈ [1, 2^R)`, `u ≤ U`!
      have hSaK_ub : ∀ a ∈ Finset.Ico (1 : ℕ) (2 ^ R), ∀ u ≤ U,
          ‖(1 / ((EKL_set L (K_star L + u)).card : ℂ)) *
            ∑ Z ∈ EKL_set L (K_star L + u), eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
          (3 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ) := by
        intro a ha u hu
        have ⟨ha1, ha2⟩ := Finset.mem_Ico.mp ha
        refine polylog_SaK_ub_w271 R E L u U A₀_max a ε₀ η ε₁ hR hε₀_pos hη_pos hη_le4 h10η hε₁_pos
          (by dsimp [A₀_max]; omega) (by dsimp [A₀_max, T_sm]; omega) (by omega)
          hL_ge_2E2 hL100 h8U2 h2B ha1 ha2 hu (hK_lt_L u hu) (hEKL_ne u hu) h800_ε1 herr_small ?_ ?_
        · intro t ht
          have hnot_in : L ∉ mainBad a u t := fun hmem =>
            hno_main (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_biUnion.mpr
              ⟨u, Finset.mem_range.mpr (by omega), Finset.mem_biUnion.mpr ⟨t, ht, hmem⟩⟩⟩)
          dsimp only; by_contra hgt; push Not at hgt
          exact hnot_in (Finset.mem_filter.mpr ⟨hLI, hgt⟩)
        · intro t ht
          have hnot_in : L ∉ edgeBad u t := fun hmem =>
            hno_edge (Finset.mem_biUnion.mpr ⟨u, Finset.mem_range.mpr (by omega),
              Finset.mem_biUnion.mpr ⟨t, ht, hmem⟩⟩)
          dsimp only; by_contra hgt; push Not at hgt
          exact hnot_in (Finset.mem_filter.mpr ⟨hLI, hgt⟩)
      -- Assemble `TV_R_E1L R L ≤ ε₀` from `TV_R_E1L_le_sum_char_w271`, `hSaK_ub`, and `EKL_tail_sum_le_w271`!
      have hSa_ub : ∀ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
          ‖(1 / ((E1_set L).card : ℂ)) *
            ∑ Z ∈ E1_set L, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
          (5 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ) := by
        intro a ha
        have hdisj : Set.PairwiseDisjoint (Finset.Icc (K_star L) L : Set ℕ) (EKL_set L) := by
          intro K₁ _ K₂ _ hne
          show Disjoint (EKL_set L K₁) (EKL_set L K₂)
          rw [Finset.disjoint_left]; intro Z h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
        have hsum_bi : ∑ Z ∈ E1_set L, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ)) =
            ∑ K ∈ Finset.Icc (K_star L) L, ∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ)) := by
          unfold E1_set; exact Finset.sum_biUnion hdisj
        rw [hsum_bi, Finset.mul_sum]
        refine le_trans (norm_sum_le _ _) ?_
        have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Icc (K_star L) L)
          (fun K => K ≤ K_star L + U)
          (fun K => ‖(1 / ((E1_set L).card : ℂ)) *
            ∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖)).symm
        rw [hpart]
        have hhead : ∑ K ∈ (Finset.Icc (K_star L) L).filter (fun K => K ≤ K_star L + U),
            ‖(1 / ((E1_set L).card : ℂ)) *
              ∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
            (3 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ) := by
          have hterm : ∀ K ∈ (Finset.Icc (K_star L) L).filter (fun K => K ≤ K_star L + U),
              ‖(1 / ((E1_set L).card : ℂ)) *
                ∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
              (((EKL_set L K).card : ℝ) / ((E1_set L).card : ℝ)) * ((3 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ)) := by
            intro K hK
            have ⟨hKI, hKU⟩ := Finset.mem_filter.mp hK
            have ⟨hK1, _⟩ := Finset.mem_Icc.mp hKI
            set u := K - K_star L
            have hK_eq : K = K_star L + u := by omega
            have hneK := hEKL_ne u (by omega)
            have hcardK_ne : ((EKL_set L K).card : ℂ) ≠ 0 := by
              rw [hK_eq]; exact Nat.cast_ne_zero.mpr hneK.card_pos.ne'
            have hrew : (1 / ((E1_set L).card : ℂ)) * ∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ)) =
                (((EKL_set L K).card : ℂ) / ((E1_set L).card : ℂ)) *
                  ((1 / ((EKL_set L K).card : ℂ)) * ∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))) := by
              rw [← mul_assoc]; congr 1
              rw [div_mul_div_comm, mul_comm ((E1_set L).card : ℂ), mul_div_mul_left _ _ hcardK_ne]
            rw [hrew, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
            exact mul_le_mul_of_nonneg_left (by rw [hK_eq]; exact hSaK_ub a ha u (by omega))
              (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          have hsum_w : ∑ K ∈ (Finset.Icc (K_star L) L).filter (fun K => K ≤ K_star L + U),
              ((EKL_set L K).card : ℝ) / ((E1_set L).card : ℝ) ≤ 1 := by
            rw [← Finset.sum_div, div_le_one (Nat.cast_pos.mpr hE1_ne.card_pos)]
            have hcardE1 : ((E1_set L).card : ℝ) = ∑ K ∈ Finset.Icc (K_star L) L, ((EKL_set L K).card : ℝ) := by
              unfold E1_set; rw [Finset.card_biUnion hdisj]; push_cast; rfl
            rw [hcardE1]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
          calc _ ≤ ∑ K ∈ (Finset.Icc (K_star L) L).filter (fun K => K ≤ K_star L + U),
                  (((EKL_set L K).card : ℝ) / ((E1_set L).card : ℝ)) * ((3 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ)) :=
                Finset.sum_le_sum hterm
            _ = (∑ K ∈ (Finset.Icc (K_star L) L).filter (fun K => K ≤ K_star L + U), _) * ((3 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ)) :=
                (Finset.sum_mul ..).symm
            _ ≤ 1 * ((3 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ)) := mul_le_mul_of_nonneg_right hsum_w (by positivity)
            _ = _ := one_mul _
        have htail : ∑ K ∈ (Finset.Icc (K_star L) L).filter (fun K => ¬ K ≤ K_star L + U),
            ‖(1 / ((E1_set L).card : ℂ)) *
              ∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
            ε₀ / (4 * (2 ^ R : ℝ)) := by
          have hfilt_eq : (Finset.Icc (K_star L) L).filter (fun K => ¬ K ≤ K_star L + U) =
              (Finset.Icc (K_star L) L).filter (fun K => K_star L + U < K) := by
            ext K; simp [not_le]
          rw [hfilt_eq]
          have hterm : ∀ K ∈ (Finset.Icc (K_star L) L).filter (fun K => K_star L + U < K),
              ‖(1 / ((E1_set L).card : ℂ)) *
                ∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
              ((EKL_set L K).card : ℝ) / ((E1_set L).card : ℝ) := by
            intro K _
            rw [norm_mul, one_div, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            calc ‖∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖
                ≤ ∑ Z ∈ EKL_set L K, ‖eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ := norm_sum_le _ _
              _ = ((EKL_set L K).card : ℝ) := by simp [eTorus_norm_w271]
          exact le_trans (Finset.sum_le_sum hterm) (le_trans (EKL_tail_sum_le_w271 L U hL100) hU_tail)
        have hsum58 : (3 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ) + ε₀ / (4 * (2 ^ R : ℝ)) = (5 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ) := by ring
        linarith
      have hTV_le : TV_R_E1L R L ≤ ε₀ := by
        calc TV_R_E1L R L
            ≤ (1 / 2 : ℝ) * ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
                ‖(1 / ((E1_set L).card : ℂ)) *
                  ∑ Z ∈ E1_set L, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ :=
              TV_R_E1L_le_sum_char_w271 R L hR hE1_ne
          _ ≤ (1 / 2 : ℝ) * ∑ _a ∈ Finset.Ico (1 : ℕ) (2 ^ R), ((5 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hSa_ub) (by norm_num)
          _ = (1 / 2 : ℝ) * (((2 ^ R - 1 : ℕ) : ℝ) * ((5 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ))) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ (1 / 2 : ℝ) * ((2 ^ R : ℝ) * ((5 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by norm_num)
              exact_mod_cast Nat.sub_le (2 ^ R) 1
          _ = (5 / 16 : ℝ) * ε₀ := by field_simp [(by positivity : (2 ^ R : ℝ) ≠ 0)]; ring
          _ ≤ ε₀ := by linarith
      linarith
    -- Step 2: Bound EACH `mainBad a u t` and `edgeBad u t` by `C_single * (Real.log H)^C₂`!
    have hmain_card : ∀ a ∈ Finset.Ico (1 : ℕ) (2 ^ R), ∀ u ≤ U, ∀ t ∈ Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ),
        ((mainBad a u t).card : ℝ) ≤ C_single * (Real.log (H : ℝ)) ^ C₂ := by
      intro a ha u _ t _
      have ⟨ha1, ha2⟩ := Finset.mem_Ico.mp ha
      -- Notice `v = v_2(a'(s) + 2^R * t) = v_2(a'(s)) = v_2(a)` is CONSTANT across ALL odd `s`!!
      -- WAIT A SECOND!! CHECK THAT!!
      -- Since `s` is ODD, `(s : ZMod (2^R))⁻¹` is ODD, so `a'(s) = (a * s⁻¹) mod 2^R` has THE EXACT SAME
      -- 2-adic valuation `v = a.factorization 2 < R` for EVERY odd `s`!!
      set v : ℕ := a.factorization 2
      have hv_lt_R : v < R := by
        by_contra hge; push Not at hge
        have h2a : 2 ^ R ∣ a := dvd_trans (pow_dvd_pow 2 hge) (Nat.ordProj_dvd a 2)
        have := Nat.le_of_dvd (by omega) h2a; omega
      let c_of_s : ℕ → ℤ := fun s =>
        let a' : ℕ := ((a : ZMod (2 ^ R)) * ((s : ZMod (2 ^ R))⁻¹)).val
        ((a' : ℤ) + (2 ^ R : ℤ) * t) / (2 : ℤ) ^ v
      have hv_eq_s : ∀ s : ℕ, s % 2 = 1 →
          let a' : ℕ := ((a : ZMod (2 ^ R)) * ((s : ZMod (2 ^ R))⁻¹)).val
          ((a' : ℤ) + (2 ^ R : ℤ) * t).natAbs.factorization 2 = v ∧ Odd (c_of_s s) := by
        intro s hs1
        have : NeZero (2 ^ R) := ⟨by positivity⟩
        have hcop_s : Nat.Coprime s (2 ^ R) :=
          Nat.Coprime.pow_right R (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hs1))
        have hu_s : IsUnit (s : ZMod (2 ^ R)) := (ZMod.isUnit_iff_coprime s (2 ^ R)).mpr hcop_s
        set a' : ℕ := ((a : ZMod (2 ^ R)) * ((s : ZMod (2 ^ R))⁻¹)).val
        have ha'_lt : a' < 2 ^ R := ZMod.val_lt _
        -- `s * a' ≡ a (mod 2^R)` with `s` odd, so `∀ k ≤ R, 2^k ∣ a' ↔ 2^k ∣ a`!
        have hdvd_iff : ∀ k ≤ R, (2 ^ k ∣ a' ↔ 2 ^ k ∣ a) := by
          intro k hk
          have hcong : ((s * a' : ℕ) : ZMod (2 ^ R)) = (a : ZMod (2 ^ R)) := by
            push_cast; dsimp only [a']; rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_comm (s : ZMod (2 ^ R)),
              mul_assoc, ZMod.mul_inv_of_unit _ hu_s, mul_one]
          have hdvdR : ((2 ^ R : ℕ) : ℤ) ∣ ((s * a' : ℤ) - (a : ℤ)) := by
            apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
            push_cast at hcong ⊢; exact sub_eq_zero.mpr hcong
          have hdvdk : ((2 ^ k : ℕ) : ℤ) ∣ ((s * a' : ℤ) - (a : ℤ)) :=
            dvd_trans (Int.natCast_dvd_natCast.mpr (pow_dvd_pow 2 hk)) hdvdR
          have hcop_sk : Nat.Coprime s (2 ^ k) :=
            Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hs1))
          constructor
          · intro h1
            have h2 : ((2 ^ k : ℕ) : ℤ) ∣ (s * a' : ℤ) := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr h1) _
            have h3 := dvd_sub h2 hdvdk; rw [sub_sub_cancel] at h3
            exact Int.natCast_dvd_natCast.mp h3
          · intro h1
            have h2 : ((2 ^ k : ℕ) : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.mpr h1
            have h3 := dvd_add hdvdk h2; rw [sub_add_cancel] at h3
            exact hcop_sk.symm.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp h3)
        -- Hence `2^v ∣ c_m` and `¬ (2^(v + 1) ∣ c_m)`!
        have h2v_cm : (2 : ℤ) ^ v ∣ ((a' : ℤ) + (2 ^ R : ℤ) * t) := by
          have h1 : 2 ^ v ∣ a' := (hdvd_iff v (le_of_lt hv_lt_R)).mpr (Nat.ordProj_dvd a 2)
          have h2 : (2 : ℤ) ^ v ∣ (2 ^ R : ℤ) := by
            exact_mod_cast (pow_dvd_pow 2 (le_of_lt hv_lt_R))
          exact dvd_add (by exact_mod_cast h1) (dvd_mul_of_dvd_left h2 t)
        have hnot_v1 : ¬ ((2 : ℤ) ^ (v + 1) ∣ ((a' : ℤ) + (2 ^ R : ℤ) * t)) := by
          intro hd
          have h2R : (2 : ℤ) ^ (v + 1) ∣ (2 ^ R : ℤ) * t :=
            dvd_mul_of_dvd_left (by exact_mod_cast (pow_dvd_pow 2 (by omega : v + 1 ≤ R))) t
          have ha'd : (2 : ℤ) ^ (v + 1) ∣ (a' : ℤ) := by
            have := dvd_sub hd h2R; rwa [add_sub_cancel_right] at this
          have had : 2 ^ (v + 1) ∣ a := (hdvd_iff (v + 1) (by omega)).mp (by exact_mod_cast ha'd)
          exact Nat.pow_succ_factorization_not_dvd (by omega) Nat.prime_two had
        have hcm_ne0 : (a' : ℤ) + (2 ^ R : ℤ) * t ≠ 0 := fun h0 => hnot_v1 (h0 ▸ dvd_zero _)
        have h2v_nat : 2 ^ v ∣ ((a' : ℤ) + (2 ^ R : ℤ) * t).natAbs := Int.natCast_dvd.mp h2v_cm
        have hnot_nat : ¬ (2 ^ (v + 1) ∣ ((a' : ℤ) + (2 ^ R : ℤ) * t).natAbs) := fun h => hnot_v1 (Int.natCast_dvd.mpr h)
        have hv_eq : ((a' : ℤ) + (2 ^ R : ℤ) * t).natAbs.factorization 2 = v := by
          have hle : v ≤ ((a' : ℤ) + (2 ^ R : ℤ) * t).natAbs.factorization 2 :=
            (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Int.natAbs_ne_zero.mpr hcm_ne0)).mp h2v_nat
          have hlt : ¬ (v + 1 ≤ ((a' : ℤ) + (2 ^ R : ℤ) * t).natAbs.factorization 2) := fun h =>
            hnot_nat ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Int.natAbs_ne_zero.mpr hcm_ne0)).mpr h)
          omega
        have hodd_c : Odd (c_of_s s) := by
          apply Int.not_even_iff_odd.mp
          intro ⟨m, hm⟩
          apply hnot_v1; refine ⟨m, ?_⟩
          have heq := Int.ediv_mul_cancel h2v_cm
          dsimp only [c_of_s, a'] at hm
          rw [← heq, hm, pow_succ]; ring
        exact ⟨hv_eq, hodd_c⟩
      have hsub : mainBad a u t ⊆ (Finset.Ico M (M + H)).filter (fun L =>
          let zL : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)
          ε₁ < YE_polylog E (E + v - 3 - R + 4) A₀_max (E + v - 3 - R) R v u (c_of_s (zL.val % 2 ^ R)) zL) := by
        intro L hL
        have ⟨hLI, hgt⟩ := Finset.mem_filter.mp hL
        rw [Finset.mem_filter]; refine ⟨hLI, ?_⟩
        set zL : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)
        have hzL_odd : zL.val % 2 = 1 := by
          have hcop : Nat.Coprime (3 ^ (K_star L + u)) (2 ^ E) :=
            ((by decide : Nat.Coprime 3 2).pow_left _).pow_right E
          have hu : IsUnit zL := by
            dsimp only [zL]
            have hu3 : IsUnit (3 : ZMod (2 ^ E)) := (ZMod.isUnit_iff_coprime 3 (2 ^ E)).mpr ((by decide : Nat.Coprime 3 2).pow_right E)
            exact ((isUnit_iff_exists_inv.mpr ⟨3, ZMod.inv_mul_of_unit 3 hu3⟩).pow _).neg
          have : NeZero (2 ^ E) := ⟨by positivity⟩
          have hcop_z : Nat.Coprime zL.val (2 ^ E) := by
            rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact hu
          have hcop2 : Nat.Coprime zL.val 2 := hcop_z.coprime_dvd_right (dvd_pow_self 2 (by omega))
          exact Nat.odd_iff.mp (Nat.coprime_two_right.mp hcop2)
        have hs1 : (zL.val % 2 ^ R) % 2 = 1 := by
          rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]; exact hzL_odd
        have hv_eq := (hv_eq_s (zL.val % 2 ^ R) hs1).1
        dsimp only at hgt; rw [hv_eq] at hgt; exact hgt
      have hsf := single_family_polylog_card_w271 R R v u A₀_max M H E ε₁ c_of_s hR hε₁_pos hε₁_le1
        (by dsimp [A₀_max]; omega) (by dsimp [A₀_max]; omega) (by omega) hH_lo hH_hi
        (fun s hs => (hv_eq_s s hs).2)
      exact le_trans (by exact_mod_cast Finset.card_le_card hsub) hsf
    have hedge_card : ∀ u ≤ U, ∀ t ∈ (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0,
        ((edgeBad u t).card : ℝ) ≤ C_single * (Real.log (H : ℝ)) ^ C₂ := by
      intro u _ t ht
      have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
      have htI := (Finset.mem_erase.mp ht).2
      set v : ℕ := t.natAbs.factorization 2
      set c_odd : ℤ := t / (2 : ℤ) ^ v
      have hv_le : v ≤ T_sm := by
        have h2v : 2 ^ v ≤ t.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr ht0) (Nat.ordProj_dvd t.natAbs 2)
        have ht_le : t.natAbs ≤ T_sm := by have ⟨h1, h2⟩ := Finset.mem_Icc.mp htI; omega
        have hv_lt : v < 2 ^ v := Nat.lt_two_pow_self
        omega
      have hodd_c : Odd c_odd := by
        apply Int.not_even_iff_odd.mp; intro ⟨m, hm⟩
        have h2vz : (2 : ℤ) ^ v ∣ t := Int.natCast_dvd.mpr (Nat.ordProj_dvd t.natAbs 2)
        have heq := Int.ediv_mul_cancel h2vz
        have hdvd1 : (2 : ℤ) ^ (v + 1) ∣ t := ⟨m, by dsimp only [c_odd] at hm; rw [← heq, hm, pow_succ]; ring⟩
        exact Nat.pow_succ_factorization_not_dvd (Int.natAbs_ne_zero.mpr ht0) Nat.prime_two
          (Int.natCast_dvd.mp hdvd1)
      have hsf := single_family_polylog_card_w271 1 0 v u A₀_max M H E ε₁ (fun _ => c_odd) le_rfl hε₁_pos hε₁_le1
        (by dsimp [A₀_max]; omega) (by dsimp [A₀_max]; omega) (by omega) hH_lo hH_hi (fun _ _ => hodd_c)
      refine le_trans hsf (mul_le_mul_of_nonneg_right ?_ (by positivity))
      dsimp only [C_single]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega)) (Real.exp_pos _).le) (by positivity)) (by positivity)
    have hlogH_nn : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H))
    have hC_single_nn : 0 ≤ C_single := by dsimp [C_single]; positivity
    have hC_log_nn : 0 ≤ C_single * (Real.log (H : ℝ)) ^ C₂ :=
      mul_nonneg hC_single_nn (Real.rpow_nonneg hlogH_nn C₂)
    -- Step 3: Union bound over all `(a, u, t)` (main) and `(u, t ≠ 0)` (edge)!
    have hcard_union : (((Finset.Ico M (M + H)).filter (fun L => ε₀ < TV_R_E1L R L)).card : ℝ) ≤
        N_fam * (C_single * (Real.log (H : ℝ)) ^ C₂) := by
      have hle := Finset.card_le_card hcover
      have hu := Finset.card_union_le
        ((Finset.Ico (1 : ℕ) (2 ^ R)).biUnion fun a => (Finset.range (U + 1)).biUnion fun u =>
          (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).biUnion fun t => mainBad a u t)
        ((Finset.range (U + 1)).biUnion fun u => ((Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0).biUnion fun t =>
          edgeBad u t)
      have h1 : (((Finset.Ico (1 : ℕ) (2 ^ R)).biUnion fun a => (Finset.range (U + 1)).biUnion fun u =>
            (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).biUnion fun t => mainBad a u t).card : ℝ) ≤
          ((2 ^ R : ℕ) : ℝ) * ((U + 1 : ℕ) : ℝ) * (2 * (T_sm : ℝ) + 1) * (C_single * (Real.log (H : ℝ)) ^ C₂) := by
        have hbi1 := Finset.card_biUnion_le (s := Finset.Ico (1 : ℕ) (2 ^ R))
          (t := fun a => (Finset.range (U + 1)).biUnion fun u =>
            (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).biUnion fun t => mainBad a u t)
        have hbi2 : ∀ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
            (((Finset.range (U + 1)).biUnion fun u =>
              (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).biUnion fun t => mainBad a u t).card : ℝ) ≤
            ((U + 1 : ℕ) : ℝ) * (2 * (T_sm : ℝ) + 1) * (C_single * (Real.log (H : ℝ)) ^ C₂) := by
          intro a ha
          calc _ ≤ ∑ u ∈ Finset.range (U + 1), (((Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).biUnion fun t =>
                    mainBad a u t).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
            _ ≤ ∑ _u ∈ Finset.range (U + 1), ((2 * (T_sm : ℝ) + 1) * (C_single * (Real.log (H : ℝ)) ^ C₂)) := by
                refine Finset.sum_le_sum fun u hu => ?_
                have huU : u ≤ U := by have := Finset.mem_range.mp hu; omega
                calc _ ≤ ∑ t ∈ Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ), ((mainBad a u t).card : ℝ) := by
                      exact_mod_cast Finset.card_biUnion_le
                  _ ≤ ∑ _t ∈ Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ), (C_single * (Real.log (H : ℝ)) ^ C₂) :=
                      Finset.sum_le_sum fun t ht => hmain_card a ha u huU t ht
                  _ = (2 * (T_sm : ℝ) + 1) * (C_single * (Real.log (H : ℝ)) ^ C₂) := by
                      rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
                      have hcardI : (((T_sm : ℤ) + 1 - -(T_sm : ℤ)).toNat : ℝ) = 2 * (T_sm : ℝ) + 1 := by
                        have : ((T_sm : ℤ) + 1 - -(T_sm : ℤ)).toNat = 2 * T_sm + 1 := by omega
                        exact_mod_cast this
                      rw [hcardI]
            _ = ((U + 1 : ℕ) : ℝ) * (2 * (T_sm : ℝ) + 1) * (C_single * (Real.log (H : ℝ)) ^ C₂) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        calc _ ≤ ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R), (((Finset.range (U + 1)).biUnion fun u =>
                  (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).biUnion fun t => mainBad a u t).card : ℝ) := by
                exact_mod_cast hbi1
          _ ≤ ∑ _a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
                (((U + 1 : ℕ) : ℝ) * (2 * (T_sm : ℝ) + 1) * (C_single * (Real.log (H : ℝ)) ^ C₂)) :=
              Finset.sum_le_sum hbi2
          _ = ((2 ^ R - 1 : ℕ) : ℝ) * (((U + 1 : ℕ) : ℝ) * (2 * (T_sm : ℝ) + 1) * (C_single * (Real.log (H : ℝ)) ^ C₂)) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ ((2 ^ R : ℕ) : ℝ) * ((U + 1 : ℕ) : ℝ) * (2 * (T_sm : ℝ) + 1) * (C_single * (Real.log (H : ℝ)) ^ C₂) := by
              have hsub_R : ((2 ^ R - 1 : ℕ) : ℝ) ≤ ((2 ^ R : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le (2 ^ R) 1
              have hmul_nn : 0 ≤ ((U + 1 : ℕ) : ℝ) * (2 * (T_sm : ℝ) + 1) * (C_single * (Real.log (H : ℝ)) ^ C₂) :=
                mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) hC_log_nn
              have hstep := mul_le_mul_of_nonneg_right hsub_R hmul_nn
              linarith
      have h2 : (((Finset.range (U + 1)).biUnion fun u =>
            ((Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0).biUnion fun t => edgeBad u t).card : ℝ) ≤
          ((U + 1 : ℕ) : ℝ) * (2 * (T_sm : ℝ) + 1) * (C_single * (Real.log (H : ℝ)) ^ C₂) := by
        calc _ ≤ ∑ u ∈ Finset.range (U + 1), ((((Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0).biUnion fun t =>
                  edgeBad u t).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ Finset.range (U + 1), ((2 * (T_sm : ℝ) + 1) * (C_single * (Real.log (H : ℝ)) ^ C₂)) := by
              refine Finset.sum_le_sum fun u hu => ?_
              have huU : u ≤ U := by have := Finset.mem_range.mp hu; omega
              calc _ ≤ ∑ t ∈ (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0, ((edgeBad u t).card : ℝ) := by
                    exact_mod_cast Finset.card_biUnion_le
                _ ≤ ∑ _t ∈ (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0, (C_single * (Real.log (H : ℝ)) ^ C₂) :=
                    Finset.sum_le_sum fun t ht => hedge_card u huU t ht
                _ ≤ (2 * (T_sm : ℝ) + 1) * (C_single * (Real.log (H : ℝ)) ^ C₂) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                    refine mul_le_mul_of_nonneg_right ?_ hC_log_nn
                    have hle_er : (((Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0).card : ℝ) ≤
                        ((Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).card : ℝ) := by
                      exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
                    rw [Int.card_Icc] at hle_er
                    have hcardI : (((T_sm : ℤ) + 1 - -(T_sm : ℤ)).toNat : ℝ) = 2 * (T_sm : ℝ) + 1 := by
                      have : ((T_sm : ℤ) + 1 - -(T_sm : ℤ)).toNat = 2 * T_sm + 1 := by omega
                      exact_mod_cast this
                    rwa [hcardI] at hle_er
          _ = ((U + 1 : ℕ) : ℝ) * (2 * (T_sm : ℝ) + 1) * (C_single * (Real.log (H : ℝ)) ^ C₂) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have hsum_le : (((Finset.Ico M (M + H)).filter (fun L => ε₀ < TV_R_E1L R L)).card : ℝ) ≤
          (((Finset.Ico (1 : ℕ) (2 ^ R)).biUnion fun a => (Finset.range (U + 1)).biUnion fun u =>
            (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).biUnion fun t => mainBad a u t).card : ℝ) +
          (((Finset.range (U + 1)).biUnion fun u => ((Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0).biUnion fun t =>
            edgeBad u t).card : ℝ) := by exact_mod_cast le_trans hle hu
      have h2R_ge1 : (1 : ℝ) ≤ ((2 ^ R : ℕ) : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ R)
      have hcomb_N : ((2 ^ R : ℕ) : ℝ) * ((U + 1 : ℕ) : ℝ) * (2 * (T_sm : ℝ) + 1) +
          ((U + 1 : ℕ) : ℝ) * (2 * (T_sm : ℝ) + 1) ≤ N_fam := by
        dsimp only [N_fam]
        have hpos : (0 : ℝ) ≤ ((U + 1 : ℕ) : ℝ) * (2 * (T_sm : ℝ) + 1) := by positivity
        nlinarith
      calc _ ≤ (((2 ^ R : ℕ) : ℝ) * ((U + 1 : ℕ) : ℝ) * (2 * (T_sm : ℝ) + 1) +
                ((U + 1 : ℕ) : ℝ) * (2 * (T_sm : ℝ) + 1)) * (C_single * (Real.log (H : ℝ)) ^ C₂) := by
              linarith [hsum_le, h1, h2]
        _ ≤ N_fam * (C_single * (Real.log (H : ℝ)) ^ C₂) :=
              mul_le_mul_of_nonneg_right hcomb_N hC_log_nn
    calc (((Finset.Ico M (M + H)).filter (fun L => ε₀ < TV_R_E1L R L)).card : ℝ)
        ≤ (N_fam * C_single) * (Real.log (H : ℝ)) ^ C₂ := by linarith [hcard_union]
      _ ≤ C₁ * (Real.log (H : ℝ)) ^ C₂ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hlogH_nn C₂)

end Pillar1PolyLogE1L

section Pillar2CleanArcCycleWall

open scoped BigOperators
open Classical
open Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN
open Collatz.Wave270

/-! ============================================================================================
## PILLAR 2 — UNIVERSAL `L / 6` SINGLE-CLEAN-ARC EXPONENTIAL CYCLE WALL
## (THREE-DISTANCE CF GAP LEMMA + SINGLE-CLEAN-ARC WALL + NEAR-MINIMUM PROHIBITION)
============================================================================================ -/

/-! ### Part 2A: 5-Line Exact `L / 6 - 1` Three-Distance CF Convergent Gap Lemma -/

private lemma int_le_abs_of_dvd_w271 {a : ℕ} {b : ℤ} (hb : b ≠ 0) (hd : (a : ℤ) ∣ b) :
    (a : ℤ) ≤ |b| := by
  have hnat : a ∣ Int.natAbs b := by
    have := Int.natAbs_dvd_natAbs.mpr hd
    simpa [Int.natAbs_natCast] using this
  have hle : a ≤ Int.natAbs b := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hnat
  have hleZ : (a : ℤ) ≤ (Int.natAbs b : ℤ) := by exact_mod_cast hle
  rwa [Int.natCast_natAbs] at hleZ

/-- Lagrange best-approximation spacing: if `q_curr * r_prev + q_prev * r_curr = K`,
`q_curr * h₁ - p_curr * K = sgn * r_curr`, `q_prev * h₁ - p_prev * K = -sgn * r_prev`,
and `1 ≤ d < q_curr`, then for EVERY `m : ℤ`, `r_prev ≤ |d * h₁ - m * K|`. -/
private lemma lagrange_spacing_w271 (K h₁ q_prev q_curr p_prev p_curr r_prev r_curr : ℕ) (sgn : ℤ)
    (hsgn : sgn = 1 ∨ sgn = -1) (hK_pos : 0 < K)
    (hinv_K : q_curr * r_prev + q_prev * r_curr = K)
    (hinv_curr : (q_curr : ℤ) * (h₁ : ℤ) - (p_curr : ℤ) * (K : ℤ) = sgn * (r_curr : ℤ))
    (hinv_prev : (q_prev : ℤ) * (h₁ : ℤ) - (p_prev : ℤ) * (K : ℤ) = -sgn * (r_prev : ℤ))
    (_hq_prev_lt : q_prev ≤ q_curr)
    (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d < q_curr) (m : ℤ) :
    (r_prev : ℤ) ≤ |(d : ℤ) * (h₁ : ℤ) - m * (K : ℤ)| := by
  have hdet : (q_curr : ℤ) * (p_prev : ℤ) - (q_prev : ℤ) * (p_curr : ℤ) = sgn := by
    have h1 : ((q_curr : ℤ) * (p_prev : ℤ) - (q_prev : ℤ) * (p_curr : ℤ)) * (K : ℤ) =
        sgn * (K : ℤ) := by
      have hK_z : (q_curr : ℤ) * (r_prev : ℤ) + (q_prev : ℤ) * (r_curr : ℤ) = (K : ℤ) := by
        exact_mod_cast hinv_K
      linear_combination (q_prev : ℤ) * hinv_curr - (q_curr : ℤ) * hinv_prev + sgn * hK_z
    exact mul_right_cancel₀ (by exact_mod_cast hK_pos.ne' : (K : ℤ) ≠ 0) h1
  set α : ℤ := sgn * ((q_curr : ℤ) * m - (p_curr : ℤ) * (d : ℤ))
  set β : ℤ := sgn * ((p_prev : ℤ) * (d : ℤ) - (q_prev : ℤ) * m)
  have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hd_eq : (d : ℤ) = α * (q_prev : ℤ) + β * (q_curr : ℤ) := by
    dsimp only [α, β]
    linear_combination -(d : ℤ) * hsgn_sq - sgn * (d : ℤ) * hdet
  have hm_eq : m = α * (p_prev : ℤ) + β * (p_curr : ℤ) := by
    dsimp only [α, β]
    linear_combination -m * hsgn_sq - sgn * m * hdet
  have hu_eq : (d : ℤ) * (h₁ : ℤ) - m * (K : ℤ) =
      sgn * (β * (r_curr : ℤ) - α * (r_prev : ℤ)) := by
    rw [hd_eq, hm_eq]
    linear_combination α * hinv_prev + β * hinv_curr
  have hα_ne0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_add] at hd_eq
    have hq_pos : (0 : ℤ) < (q_curr : ℤ) := by omega
    have hβ_pos : 1 ≤ β := by nlinarith
    nlinarith
  have hdiff_ge : (r_prev : ℤ) ≤ |β * (r_curr : ℤ) - α * (r_prev : ℤ)| := by
    rcases lt_or_gt_of_ne hα_ne0 with hα_neg | hα_pos
    · have hβ_ge1 : 1 ≤ β := by nlinarith
      have hnonneg : 0 ≤ β * (r_curr : ℤ) - α * (r_prev : ℤ) := by nlinarith
      rw [abs_of_nonneg hnonneg]; nlinarith
    · have hβ_le0 : β ≤ 0 := by nlinarith
      have hnonpos : β * (r_curr : ℤ) - α * (r_prev : ℤ) ≤ 0 := by nlinarith
      rw [abs_of_nonpos hnonpos]; nlinarith
  rw [hu_eq, abs_mul]
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  rw [hsgn_abs, one_mul]; exact hdiff_ge

/-- Reusable spacing helper: if `0 < delta` and `(a + i₁) % K = (y₁ * h₁ + shift_b) % K` and
`(a + i₁ + delta) % K = (y₂ * h₁ + shift_b) % K` with `y₁, y₂ < q_curr`, then `r_prev ≤ delta`! -/
private lemma hit_dist_ge_of_lagrange_w271
    (K h₁ q_prev q_curr p_prev p_curr r_prev r_curr : ℕ) (sgn : ℤ)
    (hsgn : sgn = 1 ∨ sgn = -1) (hK_pos : 0 < K)
    (hinv_K : q_curr * r_prev + q_prev * r_curr = K)
    (hinv_curr : (q_curr : ℤ) * (h₁ : ℤ) - (p_curr : ℤ) * (K : ℤ) = sgn * (r_curr : ℤ))
    (hinv_prev : (q_prev : ℤ) * (h₁ : ℤ) - (p_prev : ℤ) * (K : ℤ) = -sgn * (r_prev : ℤ))
    (hq_pos : 1 ≤ q_curr) (hq_mono : q_prev ≤ q_curr)
    (shift_b a i₁ delta y₁ y₂ : ℕ) (hdelta_pos : 0 < delta)
    (hy1 : y₁ < q_curr) (hy2 : y₂ < q_curr)
    (he1 : (a + i₁) % K = (y₁ * h₁ + shift_b) % K)
    (he2 : (a + (i₁ + delta)) % K = (y₂ * h₁ + shift_b) % K) :
    r_prev ≤ delta := by
  by_cases hy_eq : y₁ = y₂
  · subst hy_eq
    have hmod : (a + i₁) % K = (a + (i₁ + delta)) % K := he1.trans he2.symm
    have h1 : ((a + i₁ : ℕ) : ℤ) ≡ ((a + (i₁ + delta) : ℕ) : ℤ) [ZMOD (K : ℤ)] := by
      rw [Int.ModEq]; exact_mod_cast hmod
    have hdvd := Int.modEq_iff_dvd.mp h1
    have hsub : ((a + (i₁ + delta) : ℕ) : ℤ) - ((a + i₁ : ℕ) : ℤ) = (delta : ℤ) := by
      push_cast; ring
    rw [hsub] at hdvd
    have hle := Int.le_of_dvd (by exact_mod_cast hdelta_pos) hdvd
    have hrp_le : r_prev ≤ K := by nlinarith
    omega
  · have hcong : (delta : ℤ) ≡ ((y₂ : ℤ) - (y₁ : ℤ)) * (h₁ : ℤ) [ZMOD (K : ℤ)] := by
      have h1 : ((a + i₁ : ℕ) : ℤ) ≡ ((y₁ * h₁ + shift_b : ℕ) : ℤ) [ZMOD (K : ℤ)] := by
        rw [Int.ModEq]; exact_mod_cast he1
      have h2 : ((a + (i₁ + delta) : ℕ) : ℤ) ≡ ((y₂ * h₁ + shift_b : ℕ) : ℤ) [ZMOD (K : ℤ)] := by
        rw [Int.ModEq]; exact_mod_cast he2
      have hsub := h2.sub h1
      have hl : ((a + (i₁ + delta) : ℕ) : ℤ) - ((a + i₁ : ℕ) : ℤ) = (delta : ℤ) := by
        push_cast; ring
      have hr : ((y₂ * h₁ + shift_b : ℕ) : ℤ) - ((y₁ * h₁ + shift_b : ℕ) : ℤ) =
          ((y₂ : ℤ) - (y₁ : ℤ)) * (h₁ : ℤ) := by push_cast; ring
      rwa [hl, hr] at hsub
    obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hcong
    rcases lt_or_gt_of_ne hy_eq with hlt | hgt
    · have hlag := lagrange_spacing_w271 K h₁ q_prev q_curr p_prev p_curr r_prev r_curr sgn
        hsgn hK_pos hinv_K hinv_curr hinv_prev hq_mono (y₂ - y₁) (by omega) (by omega) m
      have hval : ((y₂ - y₁ : ℕ) : ℤ) * (h₁ : ℤ) - m * (K : ℤ) = (delta : ℤ) := by
        rw [Nat.cast_sub hlt.le]; linear_combination hm
      rw [hval, abs_of_nonneg (Nat.cast_nonneg _)] at hlag
      exact_mod_cast hlag
    · have hlag := lagrange_spacing_w271 K h₁ q_prev q_curr p_prev p_curr r_prev r_curr sgn
        hsgn hK_pos hinv_K hinv_curr hinv_prev hq_mono (y₁ - y₂) (by omega) (by omega) (-m)
      have hval : ((y₁ - y₂ : ℕ) : ℤ) * (h₁ : ℤ) - (-m) * (K : ℤ) = -(delta : ℤ) := by
        rw [Nat.cast_sub hgt.le]; linear_combination -hm
      rw [hval, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)] at hlag
      exact_mod_cast hlag

/-- General minimum-spacing arc lemma: if `P` on `[0, L)` has pairwise spacing `≥ D`,
then `[0, L) \ P` contains a contiguous interval of length `g` with `min (L / 2) D - 1 ≤ g`. -/
private lemma arc_gap_of_spacing_w271 (L D : ℕ) (P : ℕ → Prop)
    (hsp : ∀ i₁ i₂ : ℕ, i₁ < i₂ → i₂ < L → P i₁ → P i₂ → D ≤ i₂ - i₁) :
    ∃ i₀ g : ℕ, i₀ + g ≤ L ∧ (∀ t < g, ¬ P (i₀ + t)) ∧
      min ((L : ℝ) / 2) (D : ℝ) - 1 ≤ (g : ℝ) := by
  set S : Finset ℕ := (Finset.range L).filter P
  by_cases h0 : S = ∅
  · refine ⟨0, L, by omega, ?_, ?_⟩
    · intro t ht hPt
      have hmem : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, by simpa using hPt⟩
      rw [h0] at hmem; exact Finset.notMem_empty _ hmem
    · have h1 : min ((L : ℝ) / 2) (D : ℝ) ≤ (L : ℝ) / 2 := min_le_left _ _
      have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
      linarith
  · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
    set i₁ := S.min' hne
    have hi1_mem : i₁ ∈ S := Finset.min'_mem S hne
    have hi1_lt : i₁ < L := Finset.mem_range.mp (Finset.mem_filter.mp hi1_mem).1
    have hi1_P : P i₁ := (Finset.mem_filter.mp hi1_mem).2
    have hi1_min : ∀ t < i₁, ¬ P t := by
      intro t ht hPt
      have hle := Finset.min'_le S t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hPt⟩)
      omega
    set S_rest := S.erase i₁
    by_cases h1 : S_rest = ∅
    · have hno_gt : ∀ t, i₁ < t → t < L → ¬ P t := by
        intro t ht1 ht2 hPt
        have hmem : t ∈ S_rest := Finset.mem_erase.mpr
          ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht2, hPt⟩⟩
        rw [h1] at hmem; exact Finset.notMem_empty _ hmem
      by_cases hcmp : L - 1 - i₁ ≤ i₁
      · refine ⟨0, i₁, by omega, fun t ht => by simpa using hi1_min t ht, ?_⟩
        have hL_r : (L : ℝ) - 1 ≤ 2 * (i₁ : ℝ) := by
          have : L - 1 ≤ 2 * i₁ := by omega
          have hr : ((L - 1 : ℕ) : ℝ) ≤ 2 * (i₁ : ℝ) := by exact_mod_cast this
          rwa [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one] at hr
        linarith [min_le_left ((L : ℝ) / 2) (D : ℝ)]
      · refine ⟨i₁ + 1, L - 1 - i₁, by omega, fun t ht => hno_gt (i₁ + 1 + t) (by omega) (by omega), ?_⟩
        have hL_r : (L : ℝ) - 1 ≤ 2 * ((L - 1 - i₁ : ℕ) : ℝ) := by
          have : L - 1 ≤ 2 * (L - 1 - i₁) := by omega
          have hr : ((L - 1 : ℕ) : ℝ) ≤ 2 * ((L - 1 - i₁ : ℕ) : ℝ) := by exact_mod_cast this
          rwa [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one] at hr
        linarith [min_le_left ((L : ℝ) / 2) (D : ℝ)]
    · have hne2 : S_rest.Nonempty := Finset.nonempty_iff_ne_empty.mpr h1
      set i₂ := S_rest.min' hne2
      have hi2_mem : i₂ ∈ S_rest := Finset.min'_mem S_rest hne2
      have hi2_ne : i₂ ≠ i₁ := (Finset.mem_erase.mp hi2_mem).1
      have hi2_S : i₂ ∈ S := (Finset.mem_erase.mp hi2_mem).2
      have hi2_lt : i₂ < L := Finset.mem_range.mp (Finset.mem_filter.mp hi2_S).1
      have hi2_P : P i₂ := (Finset.mem_filter.mp hi2_S).2
      have hi1_lt_i2 : i₁ < i₂ := lt_of_le_of_ne (Finset.min'_le S i₂ hi2_S) (Ne.symm hi2_ne)
      have hgap_ge : D ≤ i₂ - i₁ := hsp i₁ i₂ hi1_lt_i2 hi2_lt hi1_P hi2_P
      refine ⟨i₁ + 1, i₂ - i₁ - 1, by omega, ?_, ?_⟩
      · intro t ht hPt
        have hle := Finset.min'_le S_rest _ (Finset.mem_erase.mpr
          ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hPt⟩⟩)
        omega
      · have hsub : (D : ℝ) - 1 ≤ ((i₂ - i₁ - 1 : ℕ) : ℝ) := by
          have : D ≤ (i₂ - i₁ - 1) + 1 := by omega
          have hr : (D : ℝ) ≤ ((i₂ - i₁ - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast this
          linarith
        linarith [min_le_right ((L : ℝ) / 2) (D : ℝ)]

/-- Two-gap alternation arc lemma. -/
private lemma arc_gap_of_alternation_w271 (L D_sm D_big : ℕ) (P : ℕ → Prop)
    (hstep : ∀ i₁ i₂ : ℕ, i₁ < i₂ → i₂ < L → P i₁ → P i₂ →
      (∀ t, i₁ < t → t < i₂ → ¬ P t) → i₂ - i₁ = D_sm ∨ D_big ≤ i₂ - i₁)
    (halt : ∀ i₁ i₂ i₃ : ℕ, i₁ < i₂ → i₂ < i₃ → i₃ < L → P i₁ → P i₂ → P i₃ →
      (∀ t, i₁ < t → t < i₂ → ¬ P t) → (∀ t, i₂ < t → t < i₃ → ¬ P t) →
      D_big ≤ i₂ - i₁ ∨ D_big ≤ i₃ - i₂) :
    ∃ i₀ g : ℕ, i₀ + g ≤ L ∧ (∀ t < g, ¬ P (i₀ + t)) ∧
      min (D_big : ℝ) (((L : ℝ) - (D_sm : ℝ)) / 2) - 1 ≤ (g : ℝ) := by
  set S : Finset ℕ := (Finset.range L).filter P
  by_cases h0 : S = ∅
  · refine ⟨0, L, by omega, ?_, ?_⟩
    · intro t ht hPt
      have hmem : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, by simpa using hPt⟩
      rw [h0] at hmem; exact Finset.notMem_empty _ hmem
    · have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
      have hD0 : (0 : ℝ) ≤ (D_sm : ℝ) := Nat.cast_nonneg _
      linarith [min_le_right (D_big : ℝ) (((L : ℝ) - (D_sm : ℝ)) / 2)]
  · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
    set i₁ := S.min' hne
    have hi1_mem : i₁ ∈ S := Finset.min'_mem S hne
    have hi1_lt : i₁ < L := Finset.mem_range.mp (Finset.mem_filter.mp hi1_mem).1
    have hi1_P : P i₁ := (Finset.mem_filter.mp hi1_mem).2
    have hi1_min : ∀ t < i₁, ¬ P t := by
      intro t ht hPt
      have hle := Finset.min'_le S t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hPt⟩)
      omega
    set S1 := S.erase i₁
    by_cases h1 : S1 = ∅
    · have hno_gt : ∀ t, i₁ < t → t < L → ¬ P t := by
        intro t ht1 ht2 hPt
        have hmem : t ∈ S1 := Finset.mem_erase.mpr
          ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht2, hPt⟩⟩
        rw [h1] at hmem; exact Finset.notMem_empty _ hmem
      by_cases hcmp : L - 1 - i₁ ≤ i₁
      · refine ⟨0, i₁, by omega, fun t ht => by simpa using hi1_min t ht, ?_⟩
        have hL_r : (L : ℝ) - 1 ≤ 2 * (i₁ : ℝ) := by
          have : L - 1 ≤ 2 * i₁ := by omega
          have hr : ((L - 1 : ℕ) : ℝ) ≤ 2 * (i₁ : ℝ) := by exact_mod_cast this
          rwa [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one] at hr
        have hD0 : (0 : ℝ) ≤ (D_sm : ℝ) := Nat.cast_nonneg _
        linarith [min_le_right (D_big : ℝ) (((L : ℝ) - (D_sm : ℝ)) / 2)]
      · refine ⟨i₁ + 1, L - 1 - i₁, by omega, fun t ht => hno_gt (i₁ + 1 + t) (by omega) (by omega), ?_⟩
        have hL_r : (L : ℝ) - 1 ≤ 2 * ((L - 1 - i₁ : ℕ) : ℝ) := by
          have : L - 1 ≤ 2 * (L - 1 - i₁) := by omega
          have hr : ((L - 1 : ℕ) : ℝ) ≤ 2 * ((L - 1 - i₁ : ℕ) : ℝ) := by exact_mod_cast this
          rwa [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one] at hr
        have hD0 : (0 : ℝ) ≤ (D_sm : ℝ) := Nat.cast_nonneg _
        linarith [min_le_right (D_big : ℝ) (((L : ℝ) - (D_sm : ℝ)) / 2)]
    · have hne1 : S1.Nonempty := Finset.nonempty_iff_ne_empty.mpr h1
      set i₂ := S1.min' hne1
      have hi2_mem : i₂ ∈ S1 := Finset.min'_mem S1 hne1
      have hi2_ne : i₂ ≠ i₁ := (Finset.mem_erase.mp hi2_mem).1
      have hi2_S : i₂ ∈ S := (Finset.mem_erase.mp hi2_mem).2
      have hi2_lt : i₂ < L := Finset.mem_range.mp (Finset.mem_filter.mp hi2_S).1
      have hi2_P : P i₂ := (Finset.mem_filter.mp hi2_S).2
      have hi12 : i₁ < i₂ := lt_of_le_of_ne (Finset.min'_le S i₂ hi2_S) (Ne.symm hi2_ne)
      have hbtw12 : ∀ t, i₁ < t → t < i₂ → ¬ P t := by
        intro t ht1 ht2 hPt
        have hle := Finset.min'_le S1 t (Finset.mem_erase.mpr
          ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hPt⟩⟩)
        omega
      set S2 := S1.erase i₂
      by_cases h2 : S2 = ∅
      · have hno_gt2 : ∀ t, i₂ < t → t < L → ¬ P t := by
          intro t ht1 ht2 hPt
          have hmem : t ∈ S2 := Finset.mem_erase.mpr
            ⟨by omega, Finset.mem_erase.mpr
              ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht2, hPt⟩⟩⟩
          rw [h2] at hmem; exact Finset.notMem_empty _ hmem
        rcases hstep i₁ i₂ hi12 hi2_lt hi1_P hi2_P hbtw12 with hsm | hbig
        · by_cases hcmp : L - 1 - i₂ ≤ i₁
          · refine ⟨0, i₁, by omega, fun t ht => by simpa using hi1_min t ht, ?_⟩
            have hnat : L ≤ 2 * i₁ + D_sm + 1 := by omega
            have hr : (L : ℝ) ≤ 2 * (i₁ : ℝ) + (D_sm : ℝ) + 1 := by exact_mod_cast hnat
            linarith [min_le_right (D_big : ℝ) (((L : ℝ) - (D_sm : ℝ)) / 2)]
          · refine ⟨i₂ + 1, L - 1 - i₂, by omega, fun t ht => hno_gt2 (i₂ + 1 + t) (by omega) (by omega), ?_⟩
            have hnat : L ≤ 2 * (L - 1 - i₂) + D_sm + 1 := by omega
            have hr : (L : ℝ) ≤ 2 * ((L - 1 - i₂ : ℕ) : ℝ) + (D_sm : ℝ) + 1 := by exact_mod_cast hnat
            linarith [min_le_right (D_big : ℝ) (((L : ℝ) - (D_sm : ℝ)) / 2)]
        · refine ⟨i₁ + 1, i₂ - i₁ - 1, by omega, fun t ht => hbtw12 (i₁ + 1 + t) (by omega) (by omega), ?_⟩
          have hr : (D_big : ℝ) ≤ ((i₂ - i₁ - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : D_big ≤ (i₂ - i₁ - 1) + 1)
          linarith [min_le_left (D_big : ℝ) (((L : ℝ) - (D_sm : ℝ)) / 2)]
      · have hne2 : S2.Nonempty := Finset.nonempty_iff_ne_empty.mpr h2
        set i₃ := S2.min' hne2
        have hi3_mem : i₃ ∈ S2 := Finset.min'_mem S2 hne2
        have hi3_ne2 : i₃ ≠ i₂ := (Finset.mem_erase.mp hi3_mem).1
        have hi3_S1 : i₃ ∈ S1 := (Finset.mem_erase.mp hi3_mem).2
        have hi3_S : i₃ ∈ S := (Finset.mem_erase.mp hi3_S1).2
        have hi3_lt : i₃ < L := Finset.mem_range.mp (Finset.mem_filter.mp hi3_S).1
        have hi3_P : P i₃ := (Finset.mem_filter.mp hi3_S).2
        have hi23 : i₂ < i₃ := lt_of_le_of_ne (Finset.min'_le S1 i₃ hi3_S1) (Ne.symm hi3_ne2)
        have hbtw23 : ∀ t, i₂ < t → t < i₃ → ¬ P t := by
          intro t ht1 ht2 hPt
          have hle := Finset.min'_le S2 t (Finset.mem_erase.mpr
            ⟨by omega, Finset.mem_erase.mpr
              ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hPt⟩⟩⟩)
          omega
        rcases halt i₁ i₂ i₃ hi12 hi23 hi3_lt hi1_P hi2_P hi3_P hbtw12 hbtw23 with hbig1 | hbig2
        · refine ⟨i₁ + 1, i₂ - i₁ - 1, by omega, fun t ht => hbtw12 (i₁ + 1 + t) (by omega) (by omega), ?_⟩
          have hr : (D_big : ℝ) ≤ ((i₂ - i₁ - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : D_big ≤ (i₂ - i₁ - 1) + 1)
          linarith [min_le_left (D_big : ℝ) (((L : ℝ) - (D_sm : ℝ)) / 2)]
        · refine ⟨i₂ + 1, i₃ - i₂ - 1, by omega, fun t ht => hbtw23 (i₂ + 1 + t) (by omega) (by omega), ?_⟩
          have hr : (D_big : ℝ) ≤ ((i₃ - i₂ - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : D_big ≤ (i₃ - i₂ - 1) + 1)
          linarith [min_le_left (D_big : ℝ) (((L : ℝ) - (D_sm : ℝ)) / 2)]

/-- Two-gap alternation for `{y * h₁ + shift_b mod K | y < q_curr}` when `a_curr = 1`. -/
private lemma cf_a1_alternation_arc_w271
    (K h₁ q_pp q_prev q_curr p_prev p_curr r_prev r_curr : ℕ) (sgn : ℤ)
    (hsgn : sgn = 1 ∨ sgn = -1) (hcop : Nat.Coprime K h₁)
    (hK_pos : 0 < K) (hq_pos : 1 ≤ q_curr) (hq_sum : q_curr = q_prev + q_pp) (hq_le : q_pp ≤ q_prev)
    (hr_lt : r_curr < r_prev) (hr_pos : 0 < r_curr)
    (hinv_K : q_curr * r_prev + q_prev * r_curr = K)
    (hinv_curr : (q_curr : ℤ) * (h₁ : ℤ) - (p_curr : ℤ) * (K : ℤ) = sgn * (r_curr : ℤ))
    (hinv_prev : (q_prev : ℤ) * (h₁ : ℤ) - (p_prev : ℤ) * (K : ℤ) = -sgn * (r_prev : ℤ))
    (L shift_b a : ℕ) :
    ∃ i₀ g : ℕ, i₀ + g ≤ L ∧
      (∀ t < g, ∀ y < q_curr, (a + i₀ + t) % K ≠ (y * h₁ + shift_b) % K) ∧
      min ((r_prev + r_curr : ℕ) : ℝ) (((L : ℝ) - (r_prev : ℝ)) / 2) - 1 ≤ (g : ℝ) := by
  let P : ℕ → Prop := fun i => ∃ y < q_curr, (a + i) % K = (y * h₁ + shift_b) % K
  have huniq : ∀ y₁ < q_curr, ∀ y₂ < q_curr, (y₁ * h₁ + shift_b) % K = (y₂ * h₁ + shift_b) % K → y₁ = y₂ := by
    intro y₁ hy1 y₂ hy2 heq
    by_contra hne
    have hK_dvd : (K : ℤ) ∣ (((y₁ : ℤ) - (y₂ : ℤ)) * (h₁ : ℤ)) := by
      have h1 : ((y₁ * h₁ + shift_b : ℕ) : ℤ) ≡ ((y₂ * h₁ + shift_b : ℕ) : ℤ) [ZMOD (K : ℤ)] := by
        rw [Int.ModEq]; exact_mod_cast heq
      have h2 := Int.modEq_iff_dvd.mp h1
      have hrew : ((y₂ * h₁ + shift_b : ℕ) : ℤ) - ((y₁ * h₁ + shift_b : ℕ) : ℤ) =
          -(((y₁ : ℤ) - (y₂ : ℤ)) * (h₁ : ℤ)) := by push_cast; ring
      rw [hrew, dvd_neg] at h2; exact h2
    have hcop_z : IsCoprime (K : ℤ) (h₁ : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    have hdvd_diff : (K : ℤ) ∣ ((y₁ : ℤ) - (y₂ : ℤ)) := hcop_z.dvd_of_dvd_mul_right hK_dvd
    have hq_le_K : q_curr ≤ K := by nlinarith
    have hne0 : (y₁ : ℤ) - (y₂ : ℤ) ≠ 0 := by omega
    have hle := int_le_abs_of_dvd_w271 hne0 hdvd_diff
    have habs : |(y₁ : ℤ) - (y₂ : ℤ)| < (K : ℤ) := by rw [abs_lt]; constructor <;> omega
    omega
  have hdist := hit_dist_ge_of_lagrange_w271 K h₁ q_prev q_curr p_prev p_curr r_prev r_curr sgn
    hsgn hK_pos hinv_K hinv_curr hinv_prev hq_pos (by omega) shift_b a
  -- Clockwise successor map on `[0, q_curr)` (sign-dependent).
  have hnext : ∀ y < q_curr,
      (∃ y' < q_curr, (y' * h₁ + shift_b) % K = (y * h₁ + shift_b + r_prev) % K ∧
        (∃ y'' < q_curr, (y'' * h₁ + shift_b) % K = (y' * h₁ + shift_b + (r_prev + r_curr)) % K)) ∨
      (∃ y' < q_curr, (y' * h₁ + shift_b) % K = (y * h₁ + shift_b + (r_prev + r_curr)) % K) := by
    intro y hy
    rcases hsgn with rfl | rfl
    · have hqpp_cong : ((q_pp : ℤ) * (h₁ : ℤ)) ≡ ((r_prev + r_curr : ℕ) : ℤ) [ZMOD (K : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨(p_prev : ℤ) - (p_curr : ℤ), ?_⟩
        have hq : (q_curr : ℤ) = (q_prev : ℤ) + (q_pp : ℤ) := by exact_mod_cast hq_sum
        push_cast; linear_combination -hinv_curr + hinv_prev + hq * (h₁ : ℤ)
      by_cases hy_big : q_prev ≤ y
      · left
        set y' := y - q_prev
        have hy'_step : (y' * h₁ + shift_b) % K = (y * h₁ + shift_b + r_prev) % K := by
          have hc : ((y' * h₁ + shift_b : ℕ) : ℤ) ≡ ((y * h₁ + shift_b + r_prev : ℕ) : ℤ) [ZMOD (K : ℤ)] := by
            rw [Int.modEq_iff_dvd]
            refine ⟨(p_prev : ℤ), ?_⟩
            have hy'z : (y' : ℤ) = (y : ℤ) - (q_prev : ℤ) := Nat.cast_sub hy_big
            push_cast; rw [hy'z]; linear_combination hinv_prev
          exact_mod_cast (Int.ModEq.eq hc)
        refine ⟨y', by omega, hy'_step, y' + q_pp, by omega, ?_⟩
        have hc2 : (((y' + q_pp) * h₁ + shift_b : ℕ) : ℤ) ≡
            ((y' * h₁ + shift_b + (r_prev + r_curr) : ℕ) : ℤ) [ZMOD (K : ℤ)] := by
          have h1 := hqpp_cong.add_left ((y' : ℤ) * (h₁ : ℤ) + (shift_b : ℤ))
          convert h1 using 1 <;> (push_cast; ring)
        exact_mod_cast (Int.ModEq.eq hc2)
      · right
        refine ⟨y + q_pp, by omega, ?_⟩
        have hc : (((y + q_pp) * h₁ + shift_b : ℕ) : ℤ) ≡
            ((y * h₁ + shift_b + (r_prev + r_curr) : ℕ) : ℤ) [ZMOD (K : ℤ)] := by
          have h1 := hqpp_cong.add_left ((y : ℤ) * (h₁ : ℤ) + (shift_b : ℤ))
          convert h1 using 1 <;> (push_cast; ring)
        exact_mod_cast (Int.ModEq.eq hc)
    · have hqpp_cong : (-(q_pp : ℤ) * (h₁ : ℤ)) ≡ ((r_prev + r_curr : ℕ) : ℤ) [ZMOD (K : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨(p_curr : ℤ) - (p_prev : ℤ), ?_⟩
        have hq : (q_curr : ℤ) = (q_prev : ℤ) + (q_pp : ℤ) := by exact_mod_cast hq_sum
        push_cast; linear_combination hinv_curr - hinv_prev - hq * (h₁ : ℤ)
      by_cases hy_sm : y < q_pp
      · left
        set y' := y + q_prev
        have hy'_step : (y' * h₁ + shift_b) % K = (y * h₁ + shift_b + r_prev) % K := by
          have hc : ((y' * h₁ + shift_b : ℕ) : ℤ) ≡ ((y * h₁ + shift_b + r_prev : ℕ) : ℤ) [ZMOD (K : ℤ)] := by
            rw [Int.modEq_iff_dvd]
            refine ⟨-(p_prev : ℤ), ?_⟩
            have hy'z : (y' : ℤ) = (y : ℤ) + (q_prev : ℤ) := by exact_mod_cast rfl
            push_cast; rw [hy'z]; linear_combination -hinv_prev
          exact_mod_cast (Int.ModEq.eq hc)
        refine ⟨y', by omega, hy'_step, y' - q_pp, by omega, ?_⟩
        have hc2 : (((y' - q_pp) * h₁ + shift_b : ℕ) : ℤ) ≡
            ((y' * h₁ + shift_b + (r_prev + r_curr) : ℕ) : ℤ) [ZMOD (K : ℤ)] := by
          have h1 := hqpp_cong.add_left ((y' : ℤ) * (h₁ : ℤ) + (shift_b : ℤ))
          have hsubz : ((y' - q_pp : ℕ) : ℤ) = (y' : ℤ) - (q_pp : ℤ) := Nat.cast_sub (by omega)
          convert h1 using 1
          · push_cast; rw [hsubz]; ring
          · push_cast; ring
        exact_mod_cast (Int.ModEq.eq hc2)
      · right
        refine ⟨y - q_pp, by omega, ?_⟩
        have hc : (((y - q_pp) * h₁ + shift_b : ℕ) : ℤ) ≡
            ((y * h₁ + shift_b + (r_prev + r_curr) : ℕ) : ℤ) [ZMOD (K : ℤ)] := by
          have h1 := hqpp_cong.add_left ((y : ℤ) * (h₁ : ℤ) + (shift_b : ℤ))
          have hsubz : ((y - q_pp : ℕ) : ℤ) = (y : ℤ) - (q_pp : ℤ) := Nat.cast_sub (by omega)
          convert h1 using 1
          · push_cast; rw [hsubz]; ring
          · push_cast; ring
        exact_mod_cast (Int.ModEq.eq hc)
  have hhit_eq : ∀ (i₁ y y' step : ℕ), (a + i₁) % K = (y * h₁ + shift_b) % K →
      (y' * h₁ + shift_b) % K = (y * h₁ + shift_b + step) % K →
      (a + (i₁ + step)) % K = (y' * h₁ + shift_b) % K := by
    intro i₁ y y' step he1 hstep_eq
    calc (a + (i₁ + step)) % K = ((a + i₁) % K + step) % K := by
          rw [← Nat.add_assoc, Nat.mod_add_mod]
      _ = ((y * h₁ + shift_b) % K + step) % K := by rw [he1]
      _ = (y * h₁ + shift_b + step) % K := by rw [Nat.mod_add_mod]
      _ = (y' * h₁ + shift_b) % K := hstep_eq.symm
  -- No hit strictly inside a big gap `(i₁, i₁ + r_prev + r_curr)`.
  have hno_inside_big : ∀ (i₁ i₂ y₁ y₂ y' : ℕ), i₁ < i₂ → i₂ < i₁ + (r_prev + r_curr) →
      y₁ < q_curr → y₂ < q_curr → y' < q_curr →
      (a + i₁) % K = (y₁ * h₁ + shift_b) % K →
      (a + i₂) % K = (y₂ * h₁ + shift_b) % K →
      (y' * h₁ + shift_b) % K = (y₁ * h₁ + shift_b + (r_prev + r_curr)) % K → False := by
    intro i₁ i₂ y₁ y₂ y' h12 h2b hy1 hy2 hy' he1 he2 hstep2
    have hsp1 : r_prev ≤ i₂ - i₁ := hdist i₁ (i₂ - i₁) y₁ y₂ (by omega) hy1 hy2 he1
      (by rwa [show i₁ + (i₂ - i₁) = i₂ by omega])
    have he3 : (a + (i₂ + (i₁ + (r_prev + r_curr) - i₂))) % K = (y' * h₁ + shift_b) % K := by
      rw [show i₂ + (i₁ + (r_prev + r_curr) - i₂) = i₁ + (r_prev + r_curr) by omega]
      exact hhit_eq i₁ y₁ y' (r_prev + r_curr) he1 hstep2
    have hsp2 : r_prev ≤ i₁ + (r_prev + r_curr) - i₂ :=
      hdist i₂ (i₁ + (r_prev + r_curr) - i₂) y₂ y' (by omega) hy2 hy' he2 he3
    omega
  have hstep_P : ∀ i₁ i₂ : ℕ, i₁ < i₂ → i₂ < L → P i₁ → P i₂ →
      (∀ t, i₁ < t → t < i₂ → ¬ P t) → i₂ - i₁ = r_prev ∨ r_prev + r_curr ≤ i₂ - i₁ := by
    intro i₁ i₂ h12 _ ⟨y₁, hy1, he1⟩ ⟨y₂, hy2, he2⟩ hbtw
    have hge := hdist i₁ (i₂ - i₁) y₁ y₂ (by omega) hy1 hy2 he1
      (by rwa [show i₁ + (i₂ - i₁) = i₂ by omega])
    rcases hnext y₁ hy1 with ⟨y', hy', hstep1, _⟩ | ⟨y', hy', hstep2⟩
    · by_cases hlt : i₁ + r_prev < i₂
      · exfalso; exact hbtw (i₁ + r_prev) (by omega) hlt ⟨y', hy', hhit_eq i₁ y₁ y' r_prev he1 hstep1⟩
      · left; omega
    · by_cases hlt : i₂ < i₁ + (r_prev + r_curr)
      · exact False.elim (hno_inside_big i₁ i₂ y₁ y₂ y' h12 hlt hy1 hy2 hy' he1 he2 hstep2)
      · right; omega
  have halt_P : ∀ i₁ i₂ i₃ : ℕ, i₁ < i₂ → i₂ < i₃ → i₃ < L → P i₁ → P i₂ → P i₃ →
      (∀ t, i₁ < t → t < i₂ → ¬ P t) → (∀ t, i₂ < t → t < i₃ → ¬ P t) →
      r_prev + r_curr ≤ i₂ - i₁ ∨ r_prev + r_curr ≤ i₃ - i₂ := by
    intro i₁ i₂ i₃ h12 h23 _ ⟨y₁, hy1, he1⟩ ⟨y₂, hy2, he2⟩ ⟨y₃, hy3, he3⟩ hbtw12 _
    rcases hnext y₁ hy1 with ⟨y', hy', hstep1, y'', hy'', hstep2⟩ | ⟨y', hy', hstep2⟩
    · have hge12 := hdist i₁ (i₂ - i₁) y₁ y₂ (by omega) hy1 hy2 he1
        (by rwa [show i₁ + (i₂ - i₁) = i₂ by omega])
      have hi2_eq : i₂ = i₁ + r_prev := by
        by_contra hne
        exact hbtw12 (i₁ + r_prev) (by omega) (by omega) ⟨y', hy', hhit_eq i₁ y₁ y' r_prev he1 hstep1⟩
      have hy2_eq : y₂ = y' := huniq y₂ hy2 y' hy'
        (he2.symm.trans (by rw [hi2_eq]; exact hhit_eq i₁ y₁ y' r_prev he1 hstep1))
      subst hy2_eq
      right
      by_contra hlt; push Not at hlt
      exact hno_inside_big i₂ i₃ y₂ y₃ y'' h23 (by omega) hy2 hy3 hy'' he2 he3 hstep2
    · left
      by_contra hlt; push Not at hlt
      exact hno_inside_big i₁ i₂ y₁ y₂ y' h12 (by omega) hy1 hy2 hy' he1 he2 hstep2
  obtain ⟨i₀, g, hlen, hclean, hgap⟩ := arc_gap_of_alternation_w271 L r_prev (r_prev + r_curr) P hstep_P halt_P
  exact ⟨i₀, g, hlen, fun t ht y hy heq => hclean t ht ⟨y, hy, by simpa [Nat.add_assoc] using heq⟩, hgap⟩

/-- Euclidean recursion finding the exact convergent `(q, h)` in Wave 270C Theorem 1(1). -/
private lemma cf_clean_arc_euclidean_w271 (K h₁ L : ℕ) (hK : 11 ≤ K) (hL_lo : 12 ≤ L) (hL_hi : 5 * L < 6 * K)
    (hh1_lo : 1 ≤ h₁) (hh1_hi : h₁ ≤ K / 2) (hcop : Nat.Coprime K h₁)
    (q_prev q_curr p_prev p_curr r_prev r_curr : ℕ) (sgn : ℤ)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hinv_K : q_curr * r_prev + q_prev * r_curr = K)
    (hinv_curr : (q_curr : ℤ) * (h₁ : ℤ) - (p_curr : ℤ) * (K : ℤ) = sgn * (r_curr : ℤ))
    (hinv_prev : (q_prev : ℤ) * (h₁ : ℤ) - (p_prev : ℤ) * (K : ℤ) = -sgn * (r_prev : ℤ))
    (hq_pos : 1 ≤ q_curr) (hq_mono : q_prev ≤ q_curr) (hr_lt : r_curr < r_prev)
    (hr_prev_ge : L ≤ 2 * r_prev) :
    ∃ q h : ℕ, 1 ≤ h ∧ 2 * h < K ∧ 1 ≤ q ∧ 2 * q < K ∧ q * L ≤ 6 * K ∧
      distInt ((q : ℝ) * (h₁ : ℝ) / (K : ℝ)) = (h : ℝ) / (K : ℝ) ∧
      ((q : ZMod K) * (h₁ : ZMod K) = (h : ZMod K) ∨ (q : ZMod K) * (h₁ : ZMod K) = -(h : ZMod K)) ∧
      (∀ shift_b a : ℕ, ∃ i₀ g : ℕ, i₀ + g ≤ L ∧
        (∀ t < g, ∀ y < q, (a + i₀ + t) % K ≠ (y * h₁ + shift_b) % K) ∧
        (L : ℝ) / 6 - 1 ≤ (g : ℝ) - (h : ℝ)) := by
  have hdist_of : ∀ (q p r : ℕ) (sg : ℤ), (sg = 1 ∨ sg = -1) → 2 * r < K →
      (q : ℤ) * (h₁ : ℤ) - (p : ℤ) * (K : ℤ) = sg * (r : ℤ) →
      distInt ((q : ℝ) * (h₁ : ℝ) / (K : ℝ)) = (r : ℝ) / (K : ℝ) ∧
      ((q : ZMod K) * (h₁ : ZMod K) = (r : ZMod K) ∨ (q : ZMod K) * (h₁ : ZMod K) = -(r : ZMod K)) := by
    intro q p r sg hsg h2r hinv
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hsub : (q : ℝ) * (h₁ : ℝ) / (K : ℝ) - (p : ℝ) = (sg : ℝ) * (r : ℝ) / (K : ℝ) := by
      have hz : (q : ℝ) * (h₁ : ℝ) - (p : ℝ) * (K : ℝ) = (sg : ℝ) * (r : ℝ) := by exact_mod_cast hinv
      field_simp [hK_pos.ne']; linarith
    have habs_lt : |(q : ℝ) * (h₁ : ℝ) / (K : ℝ) - (p : ℝ)| < 1 / 2 := by
      rw [hsub, abs_div, abs_mul, abs_of_pos hK_pos]
      have hsg1 : |(sg : ℝ)| = 1 := by rcases hsg with rfl | rfl <;> norm_num
      rw [hsg1, one_mul, abs_of_nonneg (Nat.cast_nonneg _), div_lt_div_iff₀ hK_pos (by norm_num)]
      have : 2 * (r : ℝ) < (K : ℝ) := by exact_mod_cast h2r
      linarith
    have hround : round ((q : ℝ) * (h₁ : ℝ) / (K : ℝ)) = (p : ℤ) := by
      rw [round_eq]
      have ⟨h1, h2⟩ := abs_lt.mp habs_lt
      exact Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    refine ⟨?_, ?_⟩
    · unfold distInt; rw [hround, Int.cast_natCast, hsub, abs_div, abs_mul, abs_of_pos hK_pos]
      have hsg1 : |(sg : ℝ)| = 1 := by rcases hsg with rfl | rfl <;> norm_num
      rw [hsg1, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    · have hzmod : ((((q : ℤ) * (h₁ : ℤ) - (p : ℤ) * (K : ℤ) : ℤ)) : ZMod K) =
          (((sg * (r : ℤ) : ℤ)) : ZMod K) := congrArg (fun x : ℤ => (x : ZMod K)) hinv
      push_cast at hzmod
      simp only [ZMod.natCast_self, mul_zero, sub_zero] at hzmod
      rcases hsg with rfl | rfl
      · left; simpa using hzmod
      · right; simpa using hzmod
  have hlag_arc : ∀ (q_p q_c p_p p_c r_p r_c : ℕ) (sg : ℤ), (sg = 1 ∨ sg = -1) →
      1 ≤ q_c → q_p ≤ q_c → q_c * r_p + q_p * r_c = K →
      (q_c : ℤ) * (h₁ : ℤ) - (p_c : ℤ) * (K : ℤ) = sg * (r_c : ℤ) →
      (q_p : ℤ) * (h₁ : ℤ) - (p_p : ℤ) * (K : ℤ) = -sg * (r_p : ℤ) →
      ∀ shift_b a : ℕ, ∃ i₀ g : ℕ, i₀ + g ≤ L ∧
        (∀ t < g, ∀ y < q_c, (a + i₀ + t) % K ≠ (y * h₁ + shift_b) % K) ∧
        min ((L : ℝ) / 2) (r_p : ℝ) - 1 ≤ (g : ℝ) := by
    intro q_p q_c p_p p_c r_p r_c sg hsg hqc1 hqm hK_eq hic hip shift_b a
    let P : ℕ → Prop := fun i => ∃ y < q_c, (a + i) % K = (y * h₁ + shift_b) % K
    have hsp : ∀ i₁ i₂ : ℕ, i₁ < i₂ → i₂ < L → P i₁ → P i₂ → r_p ≤ i₂ - i₁ := by
      intro i₁ i₂ h12 _ ⟨y₁, hy1, he1⟩ ⟨y₂, hy2, he2⟩
      exact hit_dist_ge_of_lagrange_w271 K h₁ q_p q_c p_p p_c r_p r_c sg hsg (by omega)
        hK_eq hic hip hqc1 hqm shift_b a i₁ (i₂ - i₁) y₁ y₂ (by omega) hy1 hy2 he1
        (by rwa [show i₁ + (i₂ - i₁) = i₂ by omega])
    obtain ⟨i₀, g, hlen, hclean, hgap⟩ := arc_gap_of_spacing_w271 L r_p P hsp
    exact ⟨i₀, g, hlen, fun t ht y hy heq => hclean t ht ⟨y, hy, by simpa [Nat.add_assoc] using heq⟩, hgap⟩
  have hr_curr_pos : 0 < r_curr := by
    by_contra h0
    have hr0 : r_curr = 0 := by omega
    rw [hr0, mul_zero, add_zero] at hinv_K
    have hdvd_K : r_prev ∣ K := ⟨q_curr, by linarith⟩
    have hdvd_h1 : r_prev ∣ h₁ := by
      have hKz : (K : ℤ) = (q_curr : ℤ) * (r_prev : ℤ) := by exact_mod_cast hinv_K.symm
      rw [hr0] at hinv_curr
      have h1 : (q_curr : ℤ) * (h₁ : ℤ) = (q_curr : ℤ) * ((p_curr : ℤ) * (r_prev : ℤ)) := by
        linear_combination hinv_curr + (p_curr : ℤ) * hKz
      have h2 : (h₁ : ℤ) = (p_curr : ℤ) * (r_prev : ℤ) :=
        mul_left_cancel₀ (by exact_mod_cast (by omega : q_curr ≠ 0)) h1
      exact ⟨p_curr, by exact_mod_cast (by linarith : (h₁ : ℤ) = (r_prev : ℤ) * (p_curr : ℤ))⟩
    have hdvd_gcd : r_prev ∣ Nat.gcd K h₁ := Nat.dvd_gcd hdvd_K hdvd_h1
    rw [hcop.gcd_eq_one] at hdvd_gcd
    have := Nat.eq_one_of_dvd_one hdvd_gcd; omega
  set c₁ : ℕ := r_prev / r_curr
  have hc1_ge1 : 1 ≤ c₁ := Nat.div_pos (le_of_lt hr_lt) hr_curr_pos
  set r_next : ℕ := r_prev % r_curr
  have hr_next_lt : r_next < r_curr := Nat.mod_lt r_prev hr_curr_pos
  set q_next : ℕ := c₁ * q_curr + q_prev
  set p_next : ℕ := c₁ * p_curr + p_prev
  have hdiv1 : c₁ * r_curr + r_next = r_prev := by
    dsimp only [c₁, r_next]; rw [mul_comm]; exact Nat.div_add_mod r_prev r_curr
  have hinv_K_next : q_next * r_curr + q_curr * r_next = K := by
    dsimp only [q_next]
    calc (c₁ * q_curr + q_prev) * r_curr + q_curr * r_next
        = q_curr * (c₁ * r_curr + r_next) + q_prev * r_curr := by ring
      _ = q_curr * r_prev + q_prev * r_curr := by rw [hdiv1]
      _ = K := hinv_K
  have hinv_next : (q_next : ℤ) * (h₁ : ℤ) - (p_next : ℤ) * (K : ℤ) = (-sgn) * (r_next : ℤ) := by
    have hdiv1_z : (c₁ : ℤ) * (r_curr : ℤ) + (r_next : ℤ) = (r_prev : ℤ) := by exact_mod_cast hdiv1
    dsimp only [q_next, p_next]; push_cast
    linear_combination (c₁ : ℤ) * hinv_curr + hinv_prev + sgn * hdiv1_z
  have hq_next_pos : 1 ≤ q_next := by dsimp [q_next]; nlinarith
  have hq_next_mono : q_curr ≤ q_next := by dsimp [q_next]; nlinarith
  have hnegsgn : -sgn = 1 ∨ -sgn = -1 := by rcases hsgn with rfl | rfl <;> [exact Or.inr rfl; exact Or.inl (by norm_num)]
  by_cases hrec : L ≤ 2 * r_curr
  · exact cf_clean_arc_euclidean_w271 K h₁ L hK hL_lo hL_hi hh1_lo hh1_hi hcop
      q_curr q_next p_curr p_next r_curr r_next (-sgn) hnegsgn
      hinv_K_next hinv_next (by simpa using hinv_curr) hq_next_pos hq_next_mono hr_next_lt hrec
  · have hr_curr_lt_half : 2 * r_curr < L := by omega
    by_cases hbr1 : 3 * r_curr ≤ L
    · -- Branch 1: `j = k`.
      have h2rc : 2 * r_curr < K := by omega
      have hqL : q_curr * L ≤ 2 * K := by
        calc q_curr * L ≤ q_curr * (2 * r_prev) := Nat.mul_le_mul_left _ hr_prev_ge
          _ = 2 * (q_curr * r_prev) := by ring
          _ ≤ 2 * K := by omega
      have h2q : 2 * q_curr < K := by
        have h6 : 6 * q_curr ≤ K := by nlinarith only [hqL, hL_lo]
        omega
      obtain ⟨hd1, hd2⟩ := hdist_of q_curr p_curr r_curr sgn hsgn h2rc hinv_curr
      refine ⟨q_curr, r_curr, hr_curr_pos, h2rc, hq_pos, h2q, by omega, hd1, hd2, ?_⟩
      intro shift_b a
      obtain ⟨i₀, g, hlen, hclean, hgap⟩ := hlag_arc q_prev q_curr p_prev p_curr r_prev r_curr sgn hsgn
        hq_pos hq_mono hinv_K hinv_curr hinv_prev shift_b a
      refine ⟨i₀, g, hlen, hclean, ?_⟩
      have hmin_eq : min ((L : ℝ) / 2) (r_prev : ℝ) = (L : ℝ) / 2 := by
        apply min_eq_left
        have h1 : (L : ℝ) ≤ 2 * (r_prev : ℝ) := by exact_mod_cast hr_prev_ge
        linarith only [h1]
      rw [hmin_eq] at hgap
      have h3rc : 3 * (r_curr : ℝ) ≤ (L : ℝ) := by exact_mod_cast hbr1
      linarith only [hgap, h3rc]
    · have hr_curr_gt3 : L < 3 * r_curr := by omega
      have hr_next_pos : 0 < r_next := by
        by_contra h0
        have hr0 : r_next = 0 := by omega
        rw [hr0, mul_zero, add_zero] at hinv_K_next
        have hdvd_K : r_curr ∣ K := ⟨q_next, by linarith⟩
        have hdvd_h1 : r_curr ∣ h₁ := by
          have hKz : (K : ℤ) = (q_next : ℤ) * (r_curr : ℤ) := by exact_mod_cast hinv_K_next.symm
          rw [hr0] at hinv_next
          have h1 : (q_next : ℤ) * (h₁ : ℤ) = (q_next : ℤ) * ((p_next : ℤ) * (r_curr : ℤ)) := by
            linear_combination hinv_next + (p_next : ℤ) * hKz
          have h2 : (h₁ : ℤ) = (p_next : ℤ) * (r_curr : ℤ) :=
            mul_left_cancel₀ (by exact_mod_cast (by omega : q_next ≠ 0)) h1
          exact ⟨p_next, by exact_mod_cast (by linarith : (h₁ : ℤ) = (r_curr : ℤ) * (p_next : ℤ))⟩
        have hdvd_gcd : r_curr ∣ Nat.gcd K h₁ := Nat.dvd_gcd hdvd_K hdvd_h1
        rw [hcop.gcd_eq_one] at hdvd_gcd
        have := Nat.eq_one_of_dvd_one hdvd_gcd; omega
      by_cases hbr2 : 6 * r_next + L ≤ 6 * r_curr
      · -- Branch 2: `j = k + 1`.
        have h2rn : 2 * r_next < K := by omega
        have hqL : q_next * L ≤ 3 * K := by
          have h1 : q_next * L ≤ q_next * (3 * r_curr) := Nat.mul_le_mul_left _ (by omega)
          have h2 : q_next * r_curr ≤ K := by omega
          nlinarith
        have h2q : 2 * q_next < K := by
          have h4 : 4 * q_next ≤ K := by nlinarith only [hqL, hL_lo]
          omega
        obtain ⟨hd1, hd2⟩ := hdist_of q_next p_next r_next (-sgn) hnegsgn h2rn hinv_next
        refine ⟨q_next, r_next, hr_next_pos, h2rn, hq_next_pos, h2q, by omega, hd1, hd2, ?_⟩
        intro shift_b a
        obtain ⟨i₀, g, hlen, hclean, hgap⟩ := hlag_arc q_curr q_next p_curr p_next r_curr r_next (-sgn) hnegsgn
          hq_next_pos hq_next_mono hinv_K_next hinv_next (by simpa using hinv_curr) shift_b a
        refine ⟨i₀, g, hlen, hclean, ?_⟩
        have hmin_eq : min ((L : ℝ) / 2) (r_curr : ℝ) = (r_curr : ℝ) := by
          apply min_eq_right
          have h1 : 2 * (r_curr : ℝ) < (L : ℝ) := by exact_mod_cast hr_curr_lt_half
          linarith only [h1]
        rw [hmin_eq] at hgap
        have h6 : 6 * (r_next : ℝ) + (L : ℝ) ≤ 6 * (r_curr : ℝ) := by exact_mod_cast hbr2
        linarith only [hgap, h6]
      · -- Branch 3: `a_{k+2} = 1`!
        have hr_next_gt : 6 * r_curr < 6 * r_next + L := by omega
        have hr_next_gt6 : L < 6 * r_next := by omega
        set r_next2 : ℕ := r_curr - r_next
        set q_next2 : ℕ := q_next + q_curr
        set p_next2 : ℕ := p_next + p_curr
        have hr_n2_pos : 0 < r_next2 := by omega
        have hr_n2_lt : r_next2 < r_next := by omega
        have h2rn2 : 2 * r_next2 < K := by omega
        have hinv_K_n2 : q_next2 * r_next + q_next * r_next2 = K := by
          dsimp only [q_next2, r_next2]
          have h1 : (q_next + q_curr) * r_next + q_next * (r_curr - r_next) =
              q_next * r_curr + q_curr * r_next := by
            zify [le_of_lt hr_next_lt]; ring
          omega
        have hinv_n2 : (q_next2 : ℤ) * (h₁ : ℤ) - (p_next2 : ℤ) * (K : ℤ) = sgn * (r_next2 : ℤ) := by
          dsimp only [q_next2, p_next2, r_next2]
          rw [Nat.cast_sub (le_of_lt hr_next_lt)]; push_cast
          linear_combination hinv_next + hinv_curr
        have hqL : q_next2 * L ≤ 6 * K := by
          have h1 : q_next2 * L ≤ q_next2 * (6 * r_next) := Nat.mul_le_mul_left _ (by omega)
          have h2 : q_next2 * r_next ≤ K := by omega
          nlinarith
        have h2q : 2 * q_next2 < K := by
          have hrn_ge3 : 3 ≤ r_next := by omega
          have : 3 * q_next2 ≤ K := by nlinarith
          omega
        obtain ⟨hd1, hd2⟩ := hdist_of q_next2 p_next2 r_next2 sgn hsgn h2rn2 hinv_n2
        refine ⟨q_next2, r_next2, hr_n2_pos, h2rn2, by omega, h2q, hqL, hd1, hd2, ?_⟩
        intro shift_b a
        obtain ⟨i₀, g, hlen, hclean, hgap⟩ := cf_a1_alternation_arc_w271 K h₁ q_curr q_next q_next2
          p_next p_next2 r_next r_next2 sgn hsgn hcop (by omega) (by omega) rfl hq_next_mono hr_n2_lt hr_n2_pos
          hinv_K_n2 hinv_n2 (by simpa using hinv_next) L shift_b a
        refine ⟨i₀, g, hlen, hclean, ?_⟩
        have hbig_eq : ((r_next + r_next2 : ℕ) : ℝ) = (r_curr : ℝ) := by
          have : r_next + r_next2 = r_curr := by omega
          exact_mod_cast this
        have hrc_r : 2 * (r_curr : ℝ) < (L : ℝ) := by exact_mod_cast hr_curr_lt_half
        have hrn_r : 6 * (r_curr : ℝ) < 6 * (r_next : ℝ) + (L : ℝ) := by exact_mod_cast hr_next_gt
        have hrn6_r : (L : ℝ) < 6 * (r_next : ℝ) := by exact_mod_cast hr_next_gt6
        have hrn2_r : (r_next2 : ℝ) = (r_curr : ℝ) - (r_next : ℝ) := by
          dsimp only [r_next2]; exact Nat.cast_sub (le_of_lt hr_next_lt)
        rw [hbig_eq] at hgap
        have h1 : (L : ℝ) / 6 ≤ (r_curr : ℝ) - (r_next2 : ℝ) := by linarith only [hrn6_r, hrn2_r]
        have h2 : (L : ℝ) / 6 ≤ ((L : ℝ) - (r_next : ℝ)) / 2 - (r_next2 : ℝ) := by
          linarith only [hrc_r, hrn_r, hrn2_r]
        have hmin_le : (L : ℝ) / 6 - 1 ≤ min (r_curr : ℝ) (((L : ℝ) - (r_next : ℝ)) / 2) - 1 - (r_next2 : ℝ) := by
          have hms : min (r_curr : ℝ) (((L : ℝ) - (r_next : ℝ)) / 2) - (r_next2 : ℝ) =
              min ((r_curr : ℝ) - (r_next2 : ℝ)) (((L : ℝ) - (r_next : ℝ)) / 2 - (r_next2 : ℝ)) := by
            rw [min_sub_sub_right]
          have hlm := le_min h1 h2
          linarith only [hms, hlm]
        linarith only [hgap, hmin_le]
termination_by r_curr

/-- **Pillar 2, Theorem 4 (`theorem_three_distance_cf_clean_arc_gap_L_over_6`).**
Exact 5-line Three-Distance CF Convergent Gap Lemma: for ANY `K ≥ 12`, `1 ≤ h₁ ≤ K / 2` with
`Nat.Coprime K h₁`, and ANY contiguous arc length `12 ≤ L ≤ K`, there exist convergent step
`q` and remainder `h` (`1 ≤ h < K / 2`, `1 ≤ q < K / 2`, `q * L ≤ 6 * K`,
`distInt (q * h₁ / K) = h / K`) such that for EVERY cyclic translate `shift_b` and EVERY
contiguous arc `E = {a + i (mod K) | i < L}`, the complement `E \ {(y * h₁ + shift_b) % K | y < q}`
contains a contiguous clean sub-arc of length `g` with `g - h ≥ L / 6 - 1`! -/
theorem theorem_three_distance_cf_clean_arc_gap_L_over_6
    (K h₁ L : ℕ) (hK : 12 ≤ K) (hL_lo : 12 ≤ L) (hL_hi : L ≤ K)
    (hh1_lo : 1 ≤ h₁) (hh1_hi : h₁ ≤ K / 2) (hcop : Nat.Coprime K h₁) :
    ∃ q h : ℕ, 1 ≤ h ∧ 2 * h < K ∧ 1 ≤ q ∧ 2 * q < K ∧ q * L ≤ 6 * K ∧
      distInt ((q : ℝ) * (h₁ : ℝ) / (K : ℝ)) = (h : ℝ) / (K : ℝ) ∧
      ((q : ZMod K) * (h₁ : ZMod K) = (h : ZMod K) ∨ (q : ZMod K) * (h₁ : ZMod K) = -(h : ZMod K)) ∧
      (∀ shift_b a : ℕ, ∃ i₀ g : ℕ, i₀ + g ≤ L ∧
        (∀ t < g, ∀ y < q, (a + i₀ + t) % K ≠ (y * h₁ + shift_b) % K) ∧
        (L : ℝ) / 6 - 1 ≤ (g : ℝ) - (h : ℝ)) := by
  exact cf_clean_arc_euclidean_w271 K h₁ L (by omega) hL_lo (by omega) hh1_lo hh1_hi hcop
    0 1 1 0 K h₁ 1 (Or.inl rfl) (by simp) (by simp) (by simp) le_rfl (by omega) (by omega) (by omega)

/-! ### Part 2B: Universal Single-Clean-Arc `L / 6` Exponential Cycle Wall (Coprime & Non-Coprime) -/

/-- Exact prefix sum deviation `A_i(w) - i * S / K`. -/
noncomputable def prefDev {K : ℕ} (w : Fin K → ℕ) (S i : ℕ) : ℝ :=
  (prefSum w i : ℝ) - (i : ℝ) * (S : ℝ) / (K : ℝ)

private lemma prefSum_zero_w271 {K : ℕ} (w : Fin K → ℕ) : prefSum w 0 = 0 := by
  unfold prefSum; simp

private lemma prefSum_succ_w271 {K : ℕ} (w : Fin K → ℕ) (i : ℕ) (hi : i < K) :
    prefSum w (i + 1) = prefSum w i + w ⟨i, hi⟩ := by
  unfold prefSum
  have hsplit : Finset.univ.filter (fun j : Fin K => j.val < i + 1) =
      insert ⟨i, hi⟩ (Finset.univ.filter (fun j : Fin K => j.val < i)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hsplit, Finset.sum_insert (by simp), add_comm]

private lemma prefSum_mono_w271 {K : ℕ} (w : Fin K → ℕ) {i j : ℕ} (hij : i ≤ j) :
    prefSum w i ≤ prefSum w j := by
  unfold prefSum
  exact Finset.sum_le_sum_of_subset (fun k hk =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hk).2 hij⟩)

private lemma prefSum_strict_step_w271 {K : ℕ} (w : Fin K → ℕ) (hw : ∀ j : Fin K, 1 ≤ w j)
    {g j : ℕ} (hgj : g < j) (hjK : j < K) :
    prefSum w g + 1 ≤ prefSum w j := by
  have h1 : prefSum w g + 1 ≤ prefSum w (g + 1) := by
    rw [prefSum_succ_w271 w g (by omega)]; exact Nat.add_le_add_left (hw ⟨g, by omega⟩) _
  exact le_trans h1 (prefSum_mono_w271 w (by omega))

private lemma prefSum_sturmWord_w271 (K S : ℕ) (_hK : 0 < K) (i : ℕ) (hi : i ≤ K) :
    prefSum (sturmWord K S) i = sturmPrefix K S i := by
  induction i with
  | zero => simp [prefSum_zero_w271, sturmPrefix]
  | succ n ih =>
    rw [prefSum_succ_w271 _ n (by omega), ih (by omega)]
    unfold sturmWord sturmPrefix; dsimp only
    have hle : n * S / K ≤ (n + 1) * S / K :=
      Nat.div_le_div_right (Nat.mul_le_mul_right S (by omega))
    omega

private lemma prefSum_rotWord_w271 {K : ℕ} (hK : 0 < K) (w : Fin K → ℕ) (s i : ℕ) (hi : i ≤ K) :
    prefSum (rotWord s w) i + prefSum w (s % K) =
      if s % K + i ≤ K then prefSum w (s % K + i)
      else prefSum w K + prefSum w (s % K + i - K) := by
  induction i with
  | zero =>
    rw [prefSum_zero_w271, zero_add, ite_eq_left (by have := Nat.mod_lt s hK; omega), add_zero]
  | succ n ih =>
    have ihn := ih (by omega)
    rw [prefSum_succ_w271 _ n (by omega)]
    have hrot : rotWord s w ⟨n, by omega⟩ = w ⟨(n + s) % K, Nat.mod_lt _ hK⟩ := rfl
    rw [hrot]
    have hmod_eq : (n + s) % K = (s % K + n) % K := by
      rw [Nat.add_comm]; simp [Nat.add_mod]
    by_cases h1 : s % K + (n + 1) ≤ K
    · have h0 : s % K + n ≤ K := by omega
      have hlt : s % K + n < K := by omega
      rw [ite_eq_left h0] at ihn
      rw [ite_eq_left h1]
      have hw_eq : w ⟨(n + s) % K, Nat.mod_lt _ hK⟩ = w ⟨s % K + n, hlt⟩ := by
        congr 1; exact Fin.ext (by dsimp only; rw [hmod_eq, Nat.mod_eq_of_lt hlt])
      rw [hw_eq, show s % K + (n + 1) = (s % K + n) + 1 by omega, prefSum_succ_w271 w (s % K + n) hlt]
      omega
    · rw [ite_eq_right h1]
      by_cases h0 : s % K + n ≤ K
      · have heqK : s % K + n = K := by omega
        rw [ite_eq_left h0, heqK] at ihn
        have hw_eq : w ⟨(n + s) % K, Nat.mod_lt _ hK⟩ = w ⟨0, hK⟩ := by
          congr 1; exact Fin.ext (by dsimp only; rw [hmod_eq, heqK, Nat.mod_self])
        rw [hw_eq, show s % K + (n + 1) - K = 1 by omega,
          show (1 : ℕ) = 0 + 1 by rfl, prefSum_succ_w271 w 0 hK, prefSum_zero_w271]
        omega
      · rw [ite_eq_right h0] at ihn
        have hlt2 : s % K + n - K < K := by have := Nat.mod_lt s hK; omega
        have hw_eq : w ⟨(n + s) % K, Nat.mod_lt _ hK⟩ = w ⟨s % K + n - K, hlt2⟩ := by
          have hrew : (s % K + n) % K = s % K + n - K := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : K ≤ s % K + n)]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
          congr 1; exact Fin.ext (by dsimp only; rw [hmod_eq, hrew])
        rw [hw_eq, show s % K + (n + 1) - K = (s % K + n - K) + 1 by omega,
          prefSum_succ_w271 w (s % K + n - K) hlt2]
        omega

private lemma prefSum_rotWord_full_w271 {K : ℕ} (hK : 0 < K) (w : Fin K → ℕ) (s : ℕ) :
    prefSum (rotWord s w) K = prefSum w K := by
  have h := prefSum_rotWord_w271 hK w s K le_rfl
  by_cases h0 : s % K = 0
  · have hle : s % K + K ≤ K := by omega
    rw [ite_eq_left hle, h0, prefSum_zero_w271, add_zero, zero_add] at h; exact h
  · have hgt : ¬ (s % K + K ≤ K) := by omega
    rw [ite_eq_right hgt, Nat.add_sub_cancel] at h; omega

private lemma prefSum_rotWord_sturm_w271 (K S s i : ℕ) (hK : 0 < K) (hi : i ≤ K) :
    prefSum (rotWord s (sturmWord K S)) i = ((s % K + i) * S) / K - ((s % K) * S) / K := by
  have h := prefSum_rotWord_w271 hK (sturmWord K S) s i hi
  rw [prefSum_sturmWord_w271 K S hK (s % K) (le_of_lt (Nat.mod_lt s hK))] at h
  by_cases hle : s % K + i ≤ K
  · rw [ite_eq_left hle, prefSum_sturmWord_w271 K S hK (s % K + i) hle] at h
    unfold sturmPrefix at h; omega
  · rw [ite_eq_right hle, prefSum_sturmWord_w271 K S hK K le_rfl,
      prefSum_sturmWord_w271 K S hK (s % K + i - K) (by have := Nat.mod_lt s hK; omega)] at h
    unfold sturmPrefix at h
    have hKdiv : K * S / K = S := Nat.mul_div_cancel_left S hK
    have hadd : ((s % K + i) * S) / K = S + ((s % K + i - K) * S) / K := by
      have hrew : (s % K + i) * S = K * S + (s % K + i - K) * S := by
        rw [← add_mul, Nat.add_sub_cancel' (by omega)]
      rw [hrew, Nat.mul_add_div hK]
    rw [hKdiv] at h; omega

private lemma Q_carry_shift_telescope_w271 {K : ℕ} (hK : 0 < K) (u : Fin K → ℕ) (h : ℕ) (hh : h ≤ K) :
    ((2 : ℤ) ^ prefSum u h) * (Q_carry 3 K (rotWord h u) : ℤ) -
      (3 : ℤ) ^ h * (Q_carry 3 K u : ℤ) =
    ((2 : ℤ) ^ prefSum u K - (3 : ℤ) ^ K) * (Q_carry 3 h (prefixWord h hh u) : ℤ) := by
  by_cases hlt : h < K
  · have hmod : h % K = h := Nat.mod_eq_of_lt hlt
    have hpref_eq : ∀ j : Fin h, prefSum (prefixWord h hh u) j.val = prefSum u j.val := by
      intro j
      unfold prefSum prefixWord
      refine Finset.sum_bij (fun i _ => ⟨i.val, lt_of_lt_of_le i.isLt hh⟩) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro i hi
        have hlt_i := (Finset.mem_filter.mp hi).2
        exact ⟨⟨i.val, lt_trans hlt_i j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_i⟩, by ext; rfl⟩
      · intro i _; rfl
    have hsum_u : (Q_carry 3 K u : ℤ) =
        (∑ j : Fin h, (3 : ℤ) ^ (K - 1 - j.val) * (2 : ℤ) ^ prefSum u j.val) +
        (∑ t : Fin (K - h), (3 : ℤ) ^ (K - 1 - (h + t.val)) * (2 : ℤ) ^ prefSum u (h + t.val)) := by
      unfold Q_carry; push_cast
      have hK_eq : K = h + (K - h) := (Nat.add_sub_cancel' hh).symm
      have h1 := Fin.sum_univ_add (a := h) (b := K - h)
        (fun x : Fin (h + (K - h)) =>
          (3 : ℤ) ^ (K - 1 - (Fin.cast hK_eq.symm x).val) * (2 : ℤ) ^ prefSum u (Fin.cast hK_eq.symm x).val)
      have h2 := Fintype.sum_equiv (finCongr hK_eq.symm)
        (fun x : Fin (h + (K - h)) =>
          (3 : ℤ) ^ (K - 1 - (Fin.cast hK_eq.symm x).val) * (2 : ℤ) ^ prefSum u (Fin.cast hK_eq.symm x).val)
        (fun j : Fin K => (3 : ℤ) ^ (K - 1 - j.val) * (2 : ℤ) ^ prefSum u j.val) (fun _ => rfl)
      rw [← h2, h1]; rfl
    have hsum_rot : (Q_carry 3 K (rotWord h u) : ℤ) =
        (∑ t : Fin (K - h), (3 : ℤ) ^ (K - 1 - t.val) * (2 : ℤ) ^ prefSum (rotWord h u) t.val) +
        (∑ j : Fin h, (3 : ℤ) ^ (K - 1 - (K - h + j.val)) * (2 : ℤ) ^ prefSum (rotWord h u) (K - h + j.val)) := by
      unfold Q_carry; push_cast
      have hK_eq : K = (K - h) + h := (Nat.sub_add_cancel hh).symm
      have h1 := Fin.sum_univ_add (a := K - h) (b := h)
        (fun x : Fin ((K - h) + h) =>
          (3 : ℤ) ^ (K - 1 - (Fin.cast hK_eq.symm x).val) *
            (2 : ℤ) ^ prefSum (rotWord h u) (Fin.cast hK_eq.symm x).val)
      have h2 := Fintype.sum_equiv (finCongr hK_eq.symm)
        (fun x : Fin ((K - h) + h) =>
          (3 : ℤ) ^ (K - 1 - (Fin.cast hK_eq.symm x).val) *
            (2 : ℤ) ^ prefSum (rotWord h u) (Fin.cast hK_eq.symm x).val)
        (fun j : Fin K => (3 : ℤ) ^ (K - 1 - j.val) * (2 : ℤ) ^ prefSum (rotWord h u) j.val) (fun _ => rfl)
      rw [← h2, h1]; rfl
    have hcancel_mid : (2 : ℤ) ^ prefSum u h *
        (∑ t : Fin (K - h), (3 : ℤ) ^ (K - 1 - t.val) * (2 : ℤ) ^ prefSum (rotWord h u) t.val) =
        (3 : ℤ) ^ h *
        (∑ t : Fin (K - h), (3 : ℤ) ^ (K - 1 - (h + t.val)) * (2 : ℤ) ^ prefSum u (h + t.val)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hp := prefSum_rotWord_w271 hK u h t.val (by omega)
      rw [hmod, ite_eq_left (by omega : h + t.val ≤ K)] at hp
      have hpow2 : (2 : ℤ) ^ prefSum u h * (2 : ℤ) ^ prefSum (rotWord h u) t.val =
          (2 : ℤ) ^ prefSum u (h + t.val) := by rw [← pow_add, add_comm, hp]
      have hpow3 : (3 : ℤ) ^ h * (3 : ℤ) ^ (K - 1 - (h + t.val)) = (3 : ℤ) ^ (K - 1 - t.val) := by
        rw [← pow_add, show h + (K - 1 - (h + t.val)) = K - 1 - t.val by omega]
      calc (2 : ℤ) ^ prefSum u h * ((3 : ℤ) ^ (K - 1 - t.val) * (2 : ℤ) ^ prefSum (rotWord h u) t.val)
          = (3 : ℤ) ^ (K - 1 - t.val) * ((2 : ℤ) ^ prefSum u h * (2 : ℤ) ^ prefSum (rotWord h u) t.val) := by ring
        _ = (3 : ℤ) ^ (K - 1 - t.val) * (2 : ℤ) ^ prefSum u (h + t.val) := by rw [hpow2]
        _ = ((3 : ℤ) ^ h * (3 : ℤ) ^ (K - 1 - (h + t.val))) * (2 : ℤ) ^ prefSum u (h + t.val) := by rw [hpow3]
        _ = _ := by ring
    have hwrap_hi : (2 : ℤ) ^ prefSum u h *
        (∑ j : Fin h, (3 : ℤ) ^ (K - 1 - (K - h + j.val)) * (2 : ℤ) ^ prefSum (rotWord h u) (K - h + j.val)) =
        (2 : ℤ) ^ prefSum u K * (Q_carry 3 h (prefixWord h hh u) : ℤ) := by
      unfold Q_carry; push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hp := prefSum_rotWord_w271 hK u h (K - h + j.val) (by omega)
      rw [hmod] at hp
      by_cases hj0 : j.val = 0
      · have hle : h + (K - h + j.val) ≤ K := by omega
        rw [ite_eq_left hle, show h + (K - h + j.val) = K by omega] at hp
        rw [hpref_eq j, hj0, prefSum_zero_w271, pow_zero, mul_one,
          show K - 1 - (K - h + 0) = h - 1 - 0 by omega]
        rw [hj0] at hp
        calc (2 : ℤ) ^ prefSum u h * ((3 : ℤ) ^ (h - 1 - 0) * (2 : ℤ) ^ prefSum (rotWord h u) (K - h + 0))
            = (3 : ℤ) ^ (h - 1 - 0) * ((2 : ℤ) ^ prefSum (rotWord h u) (K - h + 0) * (2 : ℤ) ^ prefSum u h) := by ring
          _ = (3 : ℤ) ^ (h - 1 - 0) * (2 : ℤ) ^ prefSum u K := by rw [← pow_add, hp]
          _ = _ := by ring
      · have hgt : ¬ (h + (K - h + j.val) ≤ K) := by omega
        rw [ite_eq_right hgt, show h + (K - h + j.val) - K = j.val by omega] at hp
        rw [hpref_eq j, show K - 1 - (K - h + j.val) = h - 1 - j.val by omega]
        calc (2 : ℤ) ^ prefSum u h * ((3 : ℤ) ^ (h - 1 - j.val) * (2 : ℤ) ^ prefSum (rotWord h u) (K - h + j.val))
            = (3 : ℤ) ^ (h - 1 - j.val) * ((2 : ℤ) ^ prefSum (rotWord h u) (K - h + j.val) * (2 : ℤ) ^ prefSum u h) := by ring
          _ = (3 : ℤ) ^ (h - 1 - j.val) * ((2 : ℤ) ^ prefSum u K * (2 : ℤ) ^ prefSum u j.val) := by
              rw [← pow_add, hp, pow_add]
          _ = _ := by ring
    have hwrap_lo : (3 : ℤ) ^ h *
        (∑ j : Fin h, (3 : ℤ) ^ (K - 1 - j.val) * (2 : ℤ) ^ prefSum u j.val) =
        (3 : ℤ) ^ K * (Q_carry 3 h (prefixWord h hh u) : ℤ) := by
      unfold Q_carry; push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hpref_eq j]
      have hpow3 : (3 : ℤ) ^ h * (3 : ℤ) ^ (K - 1 - j.val) = (3 : ℤ) ^ K * (3 : ℤ) ^ (h - 1 - j.val) := by
        rw [← pow_add, ← pow_add, show h + (K - 1 - j.val) = K + (h - 1 - j.val) by omega]
      calc (3 : ℤ) ^ h * ((3 : ℤ) ^ (K - 1 - j.val) * (2 : ℤ) ^ prefSum u j.val)
          = ((3 : ℤ) ^ h * (3 : ℤ) ^ (K - 1 - j.val)) * (2 : ℤ) ^ prefSum u j.val := by ring
        _ = ((3 : ℤ) ^ K * (3 : ℤ) ^ (h - 1 - j.val)) * (2 : ℤ) ^ prefSum u j.val := by rw [hpow3]
        _ = _ := by ring
    rw [hsum_rot, hsum_u, mul_add, mul_add, hcancel_mid, hwrap_hi, hwrap_lo]; ring
  · have heq : h = K := by omega
    subst heq
    have hrotK : rotWord h u = u := by
      ext j; unfold rotWord; congr 1; ext; simp [Nat.mod_eq_of_lt j.isLt]
    have hprefK : prefixWord h hh u = u := by ext j; rfl
    rw [hrotK, hprefK]; ring

private lemma dvd_Q_carry_rotWord_w271 {K : ℕ} (hK : 0 < K) (w : Fin K → ℕ)
    (hpos : 3 ^ K < 2 ^ prefSum w K)
    (hdvd : (2 ^ prefSum w K - 3 ^ K) ∣ Q_carry 3 K w) (s : ℕ) :
    (2 ^ prefSum w K - 3 ^ K) ∣ Q_carry 3 K (rotWord s w) := by
  set S := prefSum w K
  set D : ℕ := 2 ^ S - 3 ^ K
  have hD_odd : Odd D := by
    have hS1 : 1 ≤ S := by
      by_contra h0; have hS0 : S = 0 := by omega
      have h3 : 1 ≤ 3 ^ K := Nat.one_le_pow K 3 (by norm_num)
      change 3 ^ K < 2 ^ S at hpos; rw [hS0] at hpos; omega
    have h2S : Even (2 ^ S) := Even.pow_of_ne_zero ⟨1, rfl⟩ (by omega)
    have h3K : Odd (3 ^ K) := Odd.pow ⟨1, by norm_num⟩
    rcases h2S with ⟨a, ha⟩; rcases h3K with ⟨b, hb⟩
    refine ⟨a - b - 1, ?_⟩; dsimp only [D]; omega
  have hcop : Nat.Coprime D (2 ^ prefSum w (s % K)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hD_odd)
  have htel := Q_carry_shift_telescope_w271 hK w (s % K) (le_of_lt (Nat.mod_lt s hK))
  have hrot_mod : rotWord (s % K) w = rotWord s w := by
    ext j; unfold rotWord; congr 1; exact Fin.ext (by dsimp only; simp [Nat.add_mod])
  rw [hrot_mod] at htel
  have hDz : (D : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ K := by
    dsimp only [D, S]; rw [Nat.cast_sub (le_of_lt hpos)]; push_cast; rfl
  have hD_dvd_z : (D : ℤ) ∣ ((2 : ℤ) ^ prefSum w (s % K) * (Q_carry 3 K (rotWord s w) : ℤ)) := by
    have hdvd_z : (D : ℤ) ∣ (Q_carry 3 K w : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
    have h1 : (D : ℤ) ∣ ((2 : ℤ) ^ prefSum w (s % K) * (Q_carry 3 K (rotWord s w) : ℤ) -
        (3 : ℤ) ^ (s % K) * (Q_carry 3 K w : ℤ)) := by
      rw [htel, ← hDz]; exact dvd_mul_right _ _
    have h2 : (D : ℤ) ∣ ((3 : ℤ) ^ (s % K) * (Q_carry 3 K w : ℤ)) := dvd_mul_of_dvd_right hdvd_z _
    have := dvd_add h1 h2; rwa [sub_add_cancel] at this
  have hD_dvd_nat : D ∣ (2 ^ prefSum w (s % K) * Q_carry 3 K (rotWord s w)) :=
    Int.natCast_dvd_natCast.mp (by exact_mod_cast hD_dvd_z)
  exact hcop.dvd_of_dvd_mul_left hD_dvd_nat

private lemma Q_carry_rotWord_upper_w271 {K : ℕ} (hK : 0 < K) (w : Fin K → ℕ)
    (hpos : 3 ^ K < 2 ^ prefSum w K) (s : ℕ) (M_plus : ℝ)
    (hdev : ∀ j : Fin K, prefDev w (prefSum w K) j.val - prefDev w (prefSum w K) (s % K) ≤ M_plus) :
    (Q_carry 3 K (rotWord s w) : ℝ) < ((K : ℝ) / 3) * (2 : ℝ) ^ M_plus * (2 : ℝ) ^ prefSum w K := by
  set S := prefSum w K
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have h3_lt_2SK : (3 : ℝ) < (2 : ℝ) ^ ((S : ℝ) / (K : ℝ)) := by
    have h1 : (3 : ℝ) ^ K < (2 : ℝ) ^ S := by exact_mod_cast hpos
    have h2 : ((3 : ℝ) ^ K) ^ (1 / (K : ℝ)) < ((2 : ℝ) ^ S) ^ (1 / (K : ℝ)) :=
      Real.rpow_lt_rpow (by positivity) h1 (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_one_div_cancel hK_pos.ne', Real.rpow_one] at h2
    simpa [div_eq_mul_inv] using h2
  have hterm_lt : ∀ j : Fin K,
      (3 : ℝ) ^ (K - 1 - j.val) * (2 : ℝ) ^ prefSum (rotWord s w) j.val <
        (1 / 3 : ℝ) * (2 : ℝ) ^ M_plus * (2 : ℝ) ^ S := by
    intro j
    have hpref_ub : (prefSum (rotWord s w) j.val : ℝ) ≤ (j.val : ℝ) * (S : ℝ) / (K : ℝ) + M_plus := by
      have hp := prefSum_rotWord_w271 hK w s j.val (le_of_lt j.isLt)
      by_cases hle : s % K + j.val ≤ K
      · rw [ite_eq_left hle] at hp
        by_cases heqK : s % K + j.val = K
        · rw [heqK] at hp
          have h0 := hdev ⟨0, hK⟩
          unfold prefDev at h0; rw [prefSum_zero_w271] at h0; simp at h0
          have hpR : (prefSum (rotWord s w) j.val : ℝ) + (prefSum w (s % K) : ℝ) = (S : ℝ) := by
            exact_mod_cast hp
          have hK_eq : ((s % K : ℕ) : ℝ) + (j.val : ℝ) = (K : ℝ) := by exact_mod_cast heqK
          have hdiv : ((s % K : ℕ) : ℝ) * (S : ℝ) / (K : ℝ) + (j.val : ℝ) * (S : ℝ) / (K : ℝ) = (S : ℝ) := by
            rw [← add_div, ← add_mul, hK_eq, mul_div_cancel_left₀ _ hK_pos.ne']
          linarith
        · have hltK : s % K + j.val < K := by omega
          have hd := hdev ⟨s % K + j.val, hltK⟩
          unfold prefDev at hd
          have hpR : (prefSum (rotWord s w) j.val : ℝ) + (prefSum w (s % K) : ℝ) =
              (prefSum w (s % K + j.val) : ℝ) := by exact_mod_cast hp
          have hadd_r : ((s % K + j.val : ℕ) : ℝ) = ((s % K : ℕ) : ℝ) + (j.val : ℝ) := by push_cast; rfl
          rw [hadd_r] at hd; ring_nf at hd ⊢; linarith
      · rw [ite_eq_right hle] at hp
        have hlt2 : s % K + j.val - K < K := by have := Nat.mod_lt s hK; omega
        have hd := hdev ⟨s % K + j.val - K, hlt2⟩
        unfold prefDev at hd
        have hpR : (prefSum (rotWord s w) j.val : ℝ) + (prefSum w (s % K) : ℝ) =
            (S : ℝ) + (prefSum w (s % K + j.val - K) : ℝ) := by exact_mod_cast hp
        have hsub_r : ((s % K + j.val - K : ℕ) : ℝ) = ((s % K : ℕ) : ℝ) + (j.val : ℝ) - (K : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add]
        rw [hsub_r] at hd
        have hdiv : (((s % K : ℕ) : ℝ) + (j.val : ℝ) - (K : ℝ)) * (S : ℝ) / (K : ℝ) =
            ((s % K : ℕ) : ℝ) * (S : ℝ) / (K : ℝ) + (j.val : ℝ) * (S : ℝ) / (K : ℝ) - (S : ℝ) := by
          field_simp [hK_pos.ne']
        rw [hdiv] at hd; linarith
    have h2le : (2 : ℝ) ^ prefSum (rotWord s w) j.val ≤
        (2 : ℝ) ^ M_plus * (2 : ℝ) ^ ((j.val : ℝ) * (S : ℝ) / (K : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hpref_ub])
    have h3lt : (3 : ℝ) ^ (K - 1 - j.val) < (1 / 3 : ℝ) * (2 : ℝ) ^ (((K - j.val : ℕ) : ℝ) * (S : ℝ) / (K : ℝ)) := by
      have h3pow : (3 : ℝ) ^ (K - j.val) < (2 : ℝ) ^ (((K - j.val : ℕ) : ℝ) * (S : ℝ) / (K : ℝ)) := by
        have hpos_exp : 0 < K - j.val := by omega
        have h1 : (3 : ℝ) ^ (K - j.val) < ((2 : ℝ) ^ ((S : ℝ) / (K : ℝ))) ^ (K - j.val) :=
          pow_lt_pow_left₀ h3_lt_2SK (by norm_num) hpos_exp.ne'
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((S : ℝ) / (K : ℝ))), ← Real.rpow_mul (by norm_num)] at h1
        have hexp : (S : ℝ) / (K : ℝ) * ((K - j.val : ℕ) : ℝ) = ((K - j.val : ℕ) : ℝ) * (S : ℝ) / (K : ℝ) := by ring
        rwa [hexp] at h1
      have hsplit : (3 : ℝ) ^ (K - j.val) = 3 * (3 : ℝ) ^ (K - 1 - j.val) := by
        rw [← pow_succ', show (K - 1 - j.val) + 1 = K - j.val by omega]
      rw [hsplit] at h3pow; linarith
    have hprod_2S : (2 : ℝ) ^ (((K - j.val : ℕ) : ℝ) * (S : ℝ) / (K : ℝ)) *
        (2 : ℝ) ^ ((j.val : ℝ) * (S : ℝ) / (K : ℝ)) = (2 : ℝ) ^ S := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast]
      congr 1; rw [Nat.cast_sub (le_of_lt j.isLt)]; field_simp [hK_pos.ne']; ring
    calc (3 : ℝ) ^ (K - 1 - j.val) * (2 : ℝ) ^ prefSum (rotWord s w) j.val
        ≤ (3 : ℝ) ^ (K - 1 - j.val) * ((2 : ℝ) ^ M_plus * (2 : ℝ) ^ ((j.val : ℝ) * (S : ℝ) / (K : ℝ))) :=
          mul_le_mul_of_nonneg_left h2le (by positivity)
      _ < ((1 / 3 : ℝ) * (2 : ℝ) ^ (((K - j.val : ℕ) : ℝ) * (S : ℝ) / (K : ℝ))) *
          ((2 : ℝ) ^ M_plus * (2 : ℝ) ^ ((j.val : ℝ) * (S : ℝ) / (K : ℝ))) :=
          mul_lt_mul_of_pos_right h3lt (by positivity)
      _ = (1 / 3 : ℝ) * (2 : ℝ) ^ M_plus *
          ((2 : ℝ) ^ (((K - j.val : ℕ) : ℝ) * (S : ℝ) / (K : ℝ)) *
            (2 : ℝ) ^ ((j.val : ℝ) * (S : ℝ) / (K : ℝ))) := by ring
      _ = (1 / 3 : ℝ) * (2 : ℝ) ^ M_plus * (2 : ℝ) ^ S := by rw [hprod_2S]
  unfold Q_carry; push_cast
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  calc ∑ j : Fin K, (3 : ℝ) ^ (K - 1 - j.val) * (2 : ℝ) ^ prefSum (rotWord s w) j.val
      < ∑ _j : Fin K, (1 / 3 : ℝ) * (2 : ℝ) ^ M_plus * (2 : ℝ) ^ S :=
        Finset.sum_lt_sum_of_nonempty hne fun j _ => hterm_lt j
    _ = ((K : ℝ) / 3) * (2 : ℝ) ^ M_plus * (2 : ℝ) ^ S := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma Q_carry_rot_ne_of_primitive_w271 {K : ℕ} (hK : 0 < K) (u : Fin K → ℕ)
    (hu_pos : ∀ j : Fin K, 1 ≤ u j) (h3lt2 : 3 ^ K < 2 ^ prefSum u K)
    (hprim : ∀ h : ℕ, 1 ≤ h → h < K → rotWord h u ≠ u)
    (h : ℕ) (hh1 : 1 ≤ h) (hhK : h < K) :
    Q_carry 3 K (rotWord h u) ≠ Q_carry 3 K u := by
  intro heq
  set S := prefSum u K
  set D := 2 ^ S - 3 ^ K
  have hQ_odd : ∀ t : ℕ, Odd (Q_carry 3 K (rotWord t u)) := by
    intro t; unfold Q_carry
    have hsplit : ∑ j : Fin K, 3 ^ (K - 1 - j.val) * 2 ^ prefSum (rotWord t u) j.val =
        3 ^ (K - 1) + ∑ j ∈ (Finset.univ : Finset (Fin K)).erase ⟨0, hK⟩,
          3 ^ (K - 1 - j.val) * 2 ^ prefSum (rotWord t u) j.val := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hK⟩ : Fin K))]
      simp [prefSum_zero_w271]
    rw [hsplit]
    have hodd3 : Odd (3 ^ (K - 1)) := Odd.pow ⟨1, by norm_num⟩
    have heven_sum : Even (∑ j ∈ (Finset.univ : Finset (Fin K)).erase ⟨0, hK⟩,
        3 ^ (K - 1 - j.val) * 2 ^ prefSum (rotWord t u) j.val) := by
      have hdvd2 : 2 ∣ ∑ j ∈ (Finset.univ : Finset (Fin K)).erase ⟨0, hK⟩,
          3 ^ (K - 1 - j.val) * 2 ^ prefSum (rotWord t u) j.val := by
        refine Finset.dvd_sum fun j hj => ?_
        have hj0 : 0 < j.val := by
          have hne : j ≠ ⟨0, hK⟩ := (Finset.mem_erase.mp hj).1
          by_contra h0; exact hne (Fin.ext (by dsimp only; omega))
        have hpref1 : 1 ≤ prefSum (rotWord t u) j.val := by
          have h1 := prefSum_strict_step_w271 (rotWord t u) (fun i => hu_pos _) hj0 j.isLt
          rw [prefSum_zero_w271] at h1; omega
        exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
      rcases hdvd2 with ⟨m, hm⟩; exact ⟨m, by omega⟩
    rcases hodd3 with ⟨a, ha⟩; rcases heven_sum with ⟨b, hb⟩
    exact ⟨a + b, by omega⟩
  have hstep1 : ∀ t : ℕ, 3 * Q_carry 3 K (rotWord t u) + D =
      2 ^ u ⟨t % K, Nat.mod_lt t hK⟩ * Q_carry 3 K (rotWord (t + 1) u) := by
    intro t
    have htel := Q_carry_shift_telescope_w271 hK (rotWord t u) 1 (by omega)
    have hpref1 : prefSum (rotWord t u) 1 = u ⟨t % K, Nat.mod_lt t hK⟩ := by
      rw [show (1 : ℕ) = 0 + 1 by rfl, prefSum_succ_w271 _ 0 hK, prefSum_zero_w271, zero_add]
      unfold rotWord; simp
    have hQ1 : Q_carry 3 1 (prefixWord 1 (by omega) (rotWord t u)) = 1 := by
      unfold Q_carry; rw [Fin.sum_univ_one]; simp [prefSum_zero_w271]
    have hrot_add : rotWord 1 (rotWord t u) = rotWord (t + 1) u := by
      ext j; unfold rotWord; congr 1
      exact Fin.ext (by dsimp only; rw [Nat.mod_add_mod, show j.val + 1 + t = j.val + (t + 1) by omega])
    have hfull := prefSum_rotWord_full_w271 hK u t
    rw [hpref1, hQ1, hrot_add, hfull] at htel
    have hDz : (D : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ K := by
      dsimp only [D, S]; rw [Nat.cast_sub (le_of_lt h3lt2)]; push_cast; rfl
    rw [← hDz] at htel
    have hz : (3 : ℤ) * (Q_carry 3 K (rotWord t u) : ℤ) + (D : ℤ) =
        (2 : ℤ) ^ u ⟨t % K, Nat.mod_lt t hK⟩ * (Q_carry 3 K (rotWord (t + 1) u) : ℤ) := by
      linear_combination -htel
    exact_mod_cast hz
  have hv2_of_eq : ∀ (a b x y : ℕ), Odd x → Odd y → 2 ^ a * x = 2 ^ b * y → a = b := by
    intro a b x y hx hy heq_mul
    have hv1 : (2 ^ a * x).factorization 2 = a := by
      rw [Nat.factorization_mul (by positivity) (by rcases hx with ⟨m, hm⟩; omega), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by rcases hx with ⟨m, hm⟩; omega), add_zero]
    have hv2 : (2 ^ b * y).factorization 2 = b := by
      rw [Nat.factorization_mul (by positivity) (by rcases hy with ⟨m, hm⟩; omega), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by rcases hy with ⟨m, hm⟩; omega), add_zero]
    have := congrArg (fun n => n.factorization 2) heq_mul
    rwa [hv1, hv2] at this
  have hper : ∀ t : ℕ, Q_carry 3 K (rotWord (h + t) u) = Q_carry 3 K (rotWord t u) ∧
      u ⟨(h + t) % K, Nat.mod_lt _ hK⟩ = u ⟨t % K, Nat.mod_lt _ hK⟩ := by
    intro t
    induction t with
    | zero =>
      have hrot0 : rotWord 0 u = u := by
        ext j; unfold rotWord; congr 1; ext; simp [Nat.mod_eq_of_lt j.isLt]
      have hq : Q_carry 3 K (rotWord (h + 0) u) = Q_carry 3 K (rotWord 0 u) := by
        rw [Nat.add_zero, hrot0, heq]
      refine ⟨hq, ?_⟩
      have hs1 := hstep1 h; have hs0 := hstep1 0
      rw [hrot0] at hs0
      have hprod_eq : 2 ^ u ⟨h % K, Nat.mod_lt h hK⟩ * Q_carry 3 K (rotWord (h + 1) u) =
          2 ^ u ⟨0 % K, Nat.mod_lt 0 hK⟩ * Q_carry 3 K (rotWord 1 u) := by linarith
      simpa using hv2_of_eq _ _ _ _ (hQ_odd (h + 1)) (hQ_odd 1) hprod_eq
    | succ t iht =>
      have hs1 := hstep1 (h + t); have hs2 := hstep1 t
      rw [iht.1, iht.2] at hs1
      have hq_succ : Q_carry 3 K (rotWord (h + (t + 1)) u) = Q_carry 3 K (rotWord (t + 1) u) := by
        have hmul : 2 ^ u ⟨t % K, Nat.mod_lt t hK⟩ * Q_carry 3 K (rotWord (h + t + 1) u) =
            2 ^ u ⟨t % K, Nat.mod_lt t hK⟩ * Q_carry 3 K (rotWord (t + 1) u) := by linarith
        simpa [Nat.add_assoc] using Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ u ⟨t % K, Nat.mod_lt t hK⟩) hmul
      refine ⟨hq_succ, ?_⟩
      have hs3 := hstep1 (h + (t + 1)); have hs4 := hstep1 (t + 1)
      rw [hq_succ] at hs3
      have hprod_eq : 2 ^ u ⟨(h + (t + 1)) % K, Nat.mod_lt _ hK⟩ * Q_carry 3 K (rotWord (h + (t + 1) + 1) u) =
          2 ^ u ⟨(t + 1) % K, Nat.mod_lt _ hK⟩ * Q_carry 3 K (rotWord (t + 1 + 1) u) := by linarith
      exact hv2_of_eq _ _ _ _ (hQ_odd (h + (t + 1) + 1)) (hQ_odd (t + 1 + 1)) hprod_eq
  apply hprim h hh1 hhK
  ext j; unfold rotWord
  have := (hper j.val).2
  simpa [Nat.add_comm, Nat.mod_eq_of_lt j.isLt] using this

private lemma prim_rotWord_w271 {K : ℕ} (hK : 0 < K) (w : Fin K → ℕ) (s : ℕ)
    (hprim : ∀ h : ℕ, 1 ≤ h → h < K → rotWord h w ≠ w) :
    ∀ h : ℕ, 1 ≤ h → h < K → rotWord h (rotWord s w) ≠ rotWord s w := by
  intro h hh1 hhK heq_rot
  apply hprim h hh1 hhK
  ext j
  have hval := congrFun heq_rot ⟨(j.val + K - s % K) % K, Nat.mod_lt _ hK⟩
  unfold rotWord at hval ⊢
  have hs_lt : s % K < K := Nat.mod_lt s hK
  have hidx1 : (((j.val + K - s % K) % K + h) % K + s) % K = (j.val + h) % K := by
    have h1 : (((j.val + K - s % K) % K + h) % K + s) % K =
        (j.val + K - s % K + h + s % K) % K := by simp only [Nat.add_mod, Nat.mod_mod]
    rw [h1, show j.val + K - s % K + h + s % K = (j.val + h) + K by omega, Nat.add_mod_right]
  have hidx2 : ((j.val + K - s % K) % K + s) % K = j.val := by
    have h1 : ((j.val + K - s % K) % K + s) % K = (j.val + K - s % K + s % K) % K := by
      simp only [Nat.add_mod, Nat.mod_mod]
    rw [h1, show j.val + K - s % K + s % K = j.val + K by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt j.isLt]
  have hw1 : w ⟨(((j.val + K - s % K) % K + h) % K + s) % K, Nat.mod_lt _ hK⟩ =
      w ⟨(j.val + h) % K, Nat.mod_lt _ hK⟩ := by congr 1; exact Fin.ext hidx1
  have hw2 : w ⟨((j.val + K - s % K) % K + s) % K, Nat.mod_lt _ hK⟩ = w j := by
    congr 1; exact Fin.ext hidx2
  rw [hw1, hw2] at hval; exact hval

private lemma two_pow_dvd_Delta_w271 {K : ℕ} (w w₀ : Fin K → ℕ) (s g : ℕ) (hg : g ≤ K)
    (hagree : ∀ (t : ℕ) (ht : t < g), rotWord s w ⟨t, by omega⟩ = rotWord s w₀ ⟨t, by omega⟩) :
    ((2 : ℤ) ^ prefSum (rotWord s w₀) g) ∣
      ((Q_carry 3 K (rotWord s w) : ℤ) - (Q_carry 3 K (rotWord s w₀) : ℤ)) := by
  have hpref_eq : ∀ i ≤ g, prefSum (rotWord s w) i = prefSum (rotWord s w₀) i := by
    intro i hi
    induction i with
    | zero => simp [prefSum_zero_w271]
    | succ n ih =>
      rw [prefSum_succ_w271 _ n (by omega), prefSum_succ_w271 _ n (by omega),
        ih (by omega), hagree n (by omega)]
  unfold Q_carry; push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ => ?_
  by_cases hj : j.val ≤ g
  · rw [hpref_eq j.val hj, sub_self]; exact dvd_zero _
  · have h1 : prefSum (rotWord s w₀) g ≤ prefSum (rotWord s w) j.val := by
      rw [← hpref_eq g le_rfl]; exact prefSum_mono_w271 _ (by omega)
    have h2 : prefSum (rotWord s w₀) g ≤ prefSum (rotWord s w₀) j.val :=
      prefSum_mono_w271 _ (by omega)
    exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow 2 h1) _)
      (dvd_mul_of_dvd_right (pow_dvd_pow 2 h2) _)

private lemma Q_carry_sturm_upper_w271 (K S s : ℕ) (hK : 0 < K) (h3lt2 : 3 ^ K < 2 ^ S) :
    (Q_carry 3 K (rotWord s (sturmWord K S)) : ℝ) < ((2 * (K : ℝ)) / 3) * (2 : ℝ) ^ S := by
  have hK_posR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hfull0 : prefSum (sturmWord K S) K = S := by
    rw [prefSum_sturmWord_w271 K S hK K le_rfl]; unfold sturmPrefix
    exact Nat.mul_div_cancel_left S hK
  have hdev0 : ∀ j : Fin K, prefDev (sturmWord K S) (prefSum (sturmWord K S) K) j.val -
      prefDev (sturmWord K S) (prefSum (sturmWord K S) K) (s % K) ≤ 1 := by
    intro j; unfold prefDev
    rw [hfull0, prefSum_sturmWord_w271 K S hK j.val (le_of_lt j.isLt),
      prefSum_sturmWord_w271 K S hK (s % K) (le_of_lt (Nat.mod_lt s hK))]
    unfold sturmPrefix
    have h1 : ((j.val * S / K : ℕ) : ℝ) ≤ (j.val : ℝ) * (S : ℝ) / (K : ℝ) := by
      rw [le_div_iff₀ hK_posR]; exact_mod_cast Nat.div_mul_le_self (j.val * S) K
    have h2 : (((s % K : ℕ) : ℝ) * (S : ℝ)) / (K : ℝ) - 1 < (((s % K) * S / K : ℕ) : ℝ) := by
      have hnat : (s % K) * S < ((s % K) * S / K + 1) * K := by
        have := Nat.div_add_mod ((s % K) * S) K
        have := Nat.mod_lt ((s % K) * S) hK; nlinarith
      have hr : (((s % K : ℕ) : ℝ) * (S : ℝ)) < ((((s % K) * S / K : ℕ) : ℝ) + 1) * (K : ℝ) := by
        exact_mod_cast hnat
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hK_posR]; linarith
    linarith
  have hq := Q_carry_rotWord_upper_w271 hK (sturmWord K S) (by rwa [hfull0]) s 1 hdev0
  rw [hfull0, Real.rpow_one] at hq; linarith

private lemma two_pow_sturm_pref_gt_w271 (K S s g : ℕ) (hK : 0 < K) (hg : g ≤ K) :
    (1 / 2 : ℝ) * (2 : ℝ) ^ ((g : ℝ) * (S : ℝ) / (K : ℝ)) <
      (2 : ℝ) ^ prefSum (rotWord s (sturmWord K S)) g := by
  have hK_posR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [prefSum_rotWord_sturm_w271 K S s g hK hg]
  have hnat_gt : (g : ℝ) * (S : ℝ) / (K : ℝ) - 1 <
      (((s % K + g) * S / K - (s % K) * S / K : ℕ) : ℝ) := by
    have hle1 : ((s % K) * S / K) ≤ ((s % K + g) * S / K) :=
      Nat.div_le_div_right (Nat.mul_le_mul_right S (by omega))
    rw [Nat.cast_sub hle1]
    have hhi : (((s % K) * S / K : ℕ) : ℝ) ≤ ((s % K : ℕ) : ℝ) * (S : ℝ) / (K : ℝ) := by
      rw [le_div_iff₀ hK_posR]; exact_mod_cast Nat.div_mul_le_self ((s % K) * S) K
    have hlo : (((s % K + g) : ℕ) : ℝ) * (S : ℝ) / (K : ℝ) - 1 < (((s % K + g) * S / K : ℕ) : ℝ) := by
      have hnat : (s % K + g) * S < ((s % K + g) * S / K + 1) * K := by
        have := Nat.div_add_mod ((s % K + g) * S) K
        have := Nat.mod_lt ((s % K + g) * S) hK; nlinarith
      have hr : (((s % K + g : ℕ) : ℝ) * (S : ℝ)) < ((((s % K + g) * S / K : ℕ) : ℝ) + 1) * (K : ℝ) := by
        exact_mod_cast hnat
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hK_posR]; linarith
    push_cast at hlo; rw [add_mul, add_div] at hlo; linarith only [hhi, hlo]
  calc (1 / 2 : ℝ) * (2 : ℝ) ^ ((g : ℝ) * (S : ℝ) / (K : ℝ))
      = (2 : ℝ) ^ ((g : ℝ) * (S : ℝ) / (K : ℝ) - 1) := by
          rw [Real.rpow_sub (by norm_num), Real.rpow_one]; ring
    _ < (2 : ℝ) ^ (((s % K + g) * S / K - (s % K) * S / K : ℕ) : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hnat_gt
    _ = (2 : ℝ) ^ ((s % K + g) * S / K - (s % K) * S / K) := Real.rpow_natCast _ _

/-- Non-coprime large-arc Zero-Baker branch (`g₀ ≥ 2` and `6 * K₀ ≤ 5 * L`). -/
private lemma noncoprime_large_arc_wall_w271
    (K a L : ℕ) (w : Fin K → ℕ) (M_plus : ℝ)
    (hK : 12 ≤ K) (hL_lo : 12 ≤ L) (hL_hi : L ≤ K)
    (hw_pos : ∀ j : Fin K, 1 ≤ w j)
    (h3lt2 : 3 ^ K < 2 ^ prefSum w K)
    (hdvd : (2 ^ prefSum w K - 3 ^ K) ∣ Q_carry 3 K w)
    (hprim : ∀ h : ℕ, 1 ≤ h → h < K → rotWord h w ≠ w)
    (hmatch : ∀ i < L, w ⟨(a + i) % K, Nat.mod_lt _ (by omega)⟩ =
      sturmWord K (prefSum w K) ⟨(a + i) % K, Nat.mod_lt _ (by omega)⟩)
    (hM_nn : 0 ≤ M_plus)
    (hdev : ∀ (j : Fin K) (i : ℕ), i < L →
      prefDev w (prefSum w K) j.val - prefDev w (prefSum w K) ((a + i) % K) ≤ M_plus)
    (hg0_2 : 2 ≤ Nat.gcd K (prefSum w K))
    (h6K0 : 6 * (K / Nat.gcd K (prefSum w K)) ≤ 5 * L) :
    ((2 ^ prefSum w K - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ prefSum w K <
      12 * (K : ℝ) * (2 : ℝ) ^ M_plus * (3 : ℝ) ^ (-(L : ℝ) / 6) := by
  set S := prefSum w K
  set D : ℕ := 2 ^ S - 3 ^ K
  set w₀ := sturmWord K S
  set g₀ := Nat.gcd K S
  set K₀ := K / g₀
  set S₀ := S / g₀
  have hK_pos : 0 < K := by omega
  have hK_posR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hg0_pos : 0 < g₀ := by omega
  have hK_eq : K = g₀ * K₀ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left K S)).symm
  have hS_eq : S = g₀ * S₀ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right K S)).symm
  have hK0_pos : 0 < K₀ := by nlinarith
  have h3lt2_0 : 3 ^ K₀ < 2 ^ S₀ := by
    by_contra hle
    have h1 : (2 ^ S₀) ^ g₀ ≤ (3 ^ K₀) ^ g₀ := Nat.pow_le_pow_left (by omega) g₀
    rw [← pow_mul, ← pow_mul, mul_comm S₀, mul_comm K₀, ← hS_eq, ← hK_eq] at h1
    omega
  have h3_lt_2SK : (3 : ℝ) < (2 : ℝ) ^ ((S : ℝ) / (K : ℝ)) := by
    have h1 : (3 : ℝ) ^ K < (2 : ℝ) ^ S := by exact_mod_cast h3lt2
    have h2 : ((3 : ℝ) ^ K) ^ (1 / (K : ℝ)) < ((2 : ℝ) ^ S) ^ (1 / (K : ℝ)) :=
      Real.rpow_lt_rpow (by positivity) h1 (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_one_div_cancel hK_posR.ne', Real.rpow_one] at h2
    simpa [div_eq_mul_inv] using h2
  set s := a
  have hagree_L : ∀ (t : ℕ) (ht : t < L), rotWord s w ⟨t, by omega⟩ = rotWord s w₀ ⟨t, by omega⟩ := by
    intro t ht; unfold rotWord
    have h1 := hmatch t ht
    have hidx : (t + s) % K = (a + t) % K := by congr 1; omega
    have hw1 : w ⟨(t + s) % K, Nat.mod_lt _ hK_pos⟩ = w ⟨(a + t) % K, Nat.mod_lt _ hK_pos⟩ := by
      congr 1; exact Fin.ext hidx
    have hw2 : w₀ ⟨(t + s) % K, Nat.mod_lt _ hK_pos⟩ = w₀ ⟨(a + t) % K, Nat.mod_lt _ hK_pos⟩ := by
      congr 1; exact Fin.ext hidx
    rw [hw1, hw2]; exact h1
  have hw0_per : rotWord K₀ w₀ = w₀ := by
    ext j; unfold rotWord w₀ sturmWord sturmPrefix
    have hfrac : ∀ n : ℕ, (n * S) / K = (n * S₀) / K₀ := by
      intro n; rw [hK_eq, hS_eq, show n * (g₀ * S₀) = g₀ * (n * S₀) by ring]
      exact Nat.mul_div_mul_left _ _ hg0_pos
    rw [hfrac, hfrac, hfrac, hfrac]
    have hmodK0 : (j.val + K₀) % K % K₀ = j.val % K₀ := by
      have hdvdK0 : K₀ ∣ K := ⟨g₀, by rw [hK_eq, mul_comm]⟩
      rw [Nat.mod_mod_of_dvd _ hdvdK0, Nat.add_mod_right]
    have hstep_div : ∀ n : ℕ, ((n + 1) * S₀) / K₀ - (n * S₀) / K₀ =
        ((n % K₀ + 1) * S₀) / K₀ - ((n % K₀) * S₀) / K₀ := by
      intro n
      have hq := Nat.div_add_mod n K₀
      set q := n / K₀; set r := n % K₀
      have h1 : n * S₀ = K₀ * (q * S₀) + r * S₀ := by nlinarith
      have h2 : (n + 1) * S₀ = K₀ * (q * S₀) + (r + 1) * S₀ := by nlinarith
      rw [h1, h2, Nat.mul_add_div hK0_pos, Nat.mul_add_div hK0_pos]; omega
    rw [hstep_div ((j.val + K₀) % K), hmodK0, ← hstep_div j.val]
  have hw0_s_per : rotWord K₀ (rotWord s w₀) = rotWord s w₀ := by
    ext j
    have h1 : rotWord K₀ (rotWord s w₀) j = rotWord s (rotWord K₀ w₀) j := by
      unfold rotWord; congr 1
      exact Fin.ext (by dsimp only; rw [Nat.mod_add_mod, Nat.mod_add_mod, show j.val + K₀ + s = j.val + s + K₀ by omega])
    rw [h1, hw0_per]
  have hAh_eq : prefSum (rotWord s w₀) K₀ = S₀ := by
    rw [prefSum_rotWord_sturm_w271 K S s K₀ hK_pos (by nlinarith only [hK_eq, hg0_2])]
    have h1 : ((s % K + K₀) * S) / K = S₀ + ((s % K) * S) / K := by
      have hrew : (s % K + K₀) * S = K * S₀ + (s % K) * S := by rw [hK_eq, hS_eq]; ring
      rw [hrew, Nat.mul_add_div hK_pos]
    rw [h1, Nat.add_sub_cancel]
  have htel0 := Q_carry_shift_telescope_w271 hK_pos (rotWord s w₀) K₀ (by nlinarith)
  have hfull0 : prefSum (rotWord s w₀) K = S := by
    rw [prefSum_rotWord_full_w271 hK_pos, prefSum_sturmWord_w271 K S hK_pos K le_rfl]
    unfold sturmPrefix; exact Nat.mul_div_cancel_left S hK_pos
  rw [hw0_s_per, hAh_eq, hfull0] at htel0
  set D₀ : ℕ := 2 ^ S₀ - 3 ^ K₀
  have hD0_pos : 0 < D₀ := Nat.sub_pos_of_lt h3lt2_0
  have hD0_dvd_D : (D₀ : ℤ) ∣ (D : ℤ) := by
    have hD_z : (D : ℤ) = ((2 : ℤ) ^ S₀) ^ g₀ - ((3 : ℤ) ^ K₀) ^ g₀ := by
      dsimp only [D]; rw [Nat.cast_sub (le_of_lt h3lt2)]; push_cast
      rw [← pow_mul, ← pow_mul, mul_comm S₀, mul_comm K₀, ← hS_eq, ← hK_eq]
    have hD0_z : (D₀ : ℤ) = (2 : ℤ) ^ S₀ - (3 : ℤ) ^ K₀ := by
      dsimp only [D₀]; rw [Nat.cast_sub (le_of_lt h3lt2_0)]; push_cast; rfl
    rw [hD_z, hD0_z]; exact sub_dvd_pow_sub_pow _ _ g₀
  obtain ⟨Φ, hΦ_eq⟩ := hD0_dvd_D
  have hD_dvd_s := dvd_Q_carry_rotWord_w271 hK_pos w h3lt2 hdvd s
  obtain ⟨x_s, hx_s⟩ := hD_dvd_s
  set N_K0 : ℤ := (Q_carry 3 K₀ (prefixWord K₀ (by nlinarith) (rotWord s w₀)) : ℤ) - (D₀ : ℤ) * (x_s : ℤ)
  set Δ_s : ℤ := (Q_carry 3 K (rotWord s w) : ℤ) - (Q_carry 3 K (rotWord s w₀) : ℤ)
  have hD0_z : (D₀ : ℤ) = (2 : ℤ) ^ S₀ - (3 : ℤ) ^ K₀ := by
    dsimp only [D₀]; rw [Nat.cast_sub (le_of_lt h3lt2_0)]; push_cast; rfl
  have hD_z : (D : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ K := by
    dsimp only [D]; rw [Nat.cast_sub (le_of_lt h3lt2)]; push_cast; rfl
  have hxs_z : (Q_carry 3 K (rotWord s w) : ℤ) = (D : ℤ) * (x_s : ℤ) := by exact_mod_cast hx_s
  have hbez : Φ * N_K0 = -Δ_s := by
    have h1 : (D₀ : ℤ) * (Φ * N_K0) = (D₀ : ℤ) * (-Δ_s) := by
      dsimp only [N_K0, Δ_s]
      linear_combination
        -(Q_carry 3 K₀ (prefixWord K₀ (by nlinarith) (rotWord s w₀)) : ℤ) * hΦ_eq +
        (Q_carry 3 K₀ (prefixWord K₀ (by nlinarith) (rotWord s w₀)) : ℤ) * hD_z -
        htel0 -
        (Q_carry 3 K (rotWord s w₀) : ℤ) * hD0_z +
        (D₀ : ℤ) * hxs_z +
        (D₀ : ℤ) * (x_s : ℤ) * hΦ_eq
    exact mul_left_cancel₀ (by exact_mod_cast hD0_pos.ne' : (D₀ : ℤ) ≠ 0) h1
  have hK0_lt_L : K₀ < L := by omega
  have hNK0_ne0 : N_K0 ≠ 0 := by
    have htel_w := Q_carry_shift_telescope_w271 hK_pos (rotWord s w) K₀ (by nlinarith)
    have hpref_w : prefSum (rotWord s w) K₀ = S₀ := by
      rw [← hAh_eq]; unfold prefSum
      exact Finset.sum_congr rfl fun j hj => hagree_L j.val (lt_trans (Finset.mem_filter.mp hj).2 hK0_lt_L)
    have hpw_eq : prefixWord K₀ (by nlinarith) (rotWord s w) =
        prefixWord K₀ (by nlinarith) (rotWord s w₀) := by
      ext j; unfold prefixWord; exact hagree_L j.val (lt_trans j.isLt hK0_lt_L)
    have hfull_w : prefSum (rotWord s w) K = S := prefSum_rotWord_full_w271 hK_pos w s
    rw [hpref_w, hpw_eq, hfull_w] at htel_w
    have hmul_D : (D : ℤ) * N_K0 = (2 : ℤ) ^ S₀ *
        ((Q_carry 3 K (rotWord K₀ (rotWord s w)) : ℤ) - (Q_carry 3 K (rotWord s w) : ℤ)) := by
      dsimp only [N_K0]; linear_combination -htel_w + hD_z * (Q_carry 3 K₀ (prefixWord K₀ _ (rotWord s w₀)) : ℤ)
        + hD0_z * (-(D : ℤ) * (x_s : ℤ)) + ((2 : ℤ) ^ S₀ - (3 : ℤ) ^ K₀) * hxs_z
    intro h0; rw [h0, mul_zero] at hmul_D
    have hqeq : Q_carry 3 K (rotWord K₀ (rotWord s w)) = Q_carry 3 K (rotWord s w) := by
      have hsub0 : (Q_carry 3 K (rotWord K₀ (rotWord s w)) : ℤ) - (Q_carry 3 K (rotWord s w) : ℤ) = 0 :=
        mul_left_cancel₀ (by positivity : (2 : ℤ) ^ S₀ ≠ 0) hmul_D.symm
      exact_mod_cast sub_eq_zero.mp hsub0
    exact Q_carry_rot_ne_of_primitive_w271 hK_pos (rotWord s w) (fun j => hw_pos _)
      (by rw [hfull_w]; exact h3lt2) (prim_rotWord_w271 hK_pos w s hprim) K₀ hK0_pos (by nlinarith) hqeq
  have hΦ_odd : ¬ ((2 : ℤ) ∣ Φ) := by
    intro h2
    have h2D : (2 : ℤ) ∣ (D : ℤ) := by rw [hΦ_eq]; exact dvd_mul_of_dvd_right h2 _
    have h2nat : 2 ∣ D := Int.natCast_dvd_natCast.mp (by exact_mod_cast h2D)
    have hS1 : 1 ≤ S := by
      by_contra h0; have hS0 : S = 0 := by omega
      have h3 : 1 ≤ 3 ^ K := Nat.one_le_pow K 3 (by norm_num)
      change 3 ^ K < 2 ^ S at h3lt2; rw [hS0] at h3lt2; omega
    have h3K : 2 ∣ 3 ^ K := by
      have := Nat.dvd_sub (dvd_pow_self 2 (by omega : S ≠ 0)) h2nat
      have hsubD : 2 ^ S - D = 3 ^ K := Nat.sub_sub_self (le_of_lt h3lt2)
      rwa [hsubD] at this
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h3K; omega
  have h2pow_dvd_N : (2 : ℤ) ^ prefSum (rotWord s w₀) L ∣ N_K0 := by
    have h1 : (2 : ℤ) ^ prefSum (rotWord s w₀) L ∣ Φ * N_K0 := by
      rw [hbez, dvd_neg]; exact two_pow_dvd_Delta_w271 w w₀ s L hL_hi hagree_L
    exact (IsCoprime.pow_left ((Int.prime_two.coprime_iff_not_dvd).mpr hΦ_odd)).dvd_of_dvd_mul_left h1
  have hN_abs_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ ((L : ℝ) * (S : ℝ) / (K : ℝ)) < |(N_K0 : ℝ)| := by
    have h1 : (2 : ℝ) ^ prefSum (rotWord s w₀) L ≤ |(N_K0 : ℝ)| := by
      have h2 := int_le_abs_of_dvd_w271 hNK0_ne0 (by exact_mod_cast h2pow_dvd_N)
      exact_mod_cast h2
    exact lt_of_lt_of_le (two_pow_sturm_pref_gt_w271 K S s L hK_pos hL_hi) h1
  have hΦ_gt : (2 : ℝ) ^ (S - S₀) < (Φ : ℝ) := by
    have h1 : (2 : ℝ) ^ (S - S₀) * (D₀ : ℝ) < (D : ℝ) := by
      dsimp only [D, D₀]
      rw [Nat.cast_sub (le_of_lt h3lt2), Nat.cast_sub (le_of_lt h3lt2_0)]; push_cast
      have hpow2 : (2 : ℝ) ^ (S - S₀) * (2 : ℝ) ^ S₀ = (2 : ℝ) ^ S := by
        rw [← pow_add, Nat.sub_add_cancel (by nlinarith)]
      have hpow3 : (3 : ℝ) ^ K < (2 : ℝ) ^ (S - S₀) * (3 : ℝ) ^ K₀ := by
        have hsub : S - S₀ = (g₀ - 1) * S₀ := by rw [hS_eq, Nat.sub_mul, one_mul]
        have hsubK : K - K₀ = (g₀ - 1) * K₀ := by rw [hK_eq, Nat.sub_mul, one_mul]
        have h3split : (3 : ℝ) ^ K = (3 : ℝ) ^ (K - K₀) * (3 : ℝ) ^ K₀ := by
          rw [← pow_add, Nat.sub_add_cancel (by nlinarith only [hK_eq, hg0_2])]
        rw [h3split, hsub, hsubK, mul_comm (g₀ - 1), mul_comm (g₀ - 1), pow_mul, pow_mul]
        exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (by exact_mod_cast h3lt2_0) (by positivity) (by omega))
          (by positivity)
      linarith only [hpow2, hpow3]
    have hΦR : (D : ℝ) = (D₀ : ℝ) * (Φ : ℝ) := by exact_mod_cast hΦ_eq
    rw [hΦR] at h1
    exact lt_of_mul_lt_mul_right (by linarith only [h1] : (2 : ℝ) ^ (S - S₀) * (D₀ : ℝ) < (Φ : ℝ) * (D₀ : ℝ))
      (by positivity : (0 : ℝ) ≤ (D₀ : ℝ))
  have hDelta_ub : |(Δ_s : ℝ)| < ((2 * (K : ℝ)) / 3) * (2 : ℝ) ^ M_plus * (2 : ℝ) ^ S := by
    have h1 := Q_carry_rotWord_upper_w271 hK_pos w h3lt2 s M_plus
      (fun j => by simpa [s] using hdev j 0 (by omega))
    have h2 := Q_carry_sturm_upper_w271 K S s hK_pos h3lt2
    have h2M_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ M_plus := Real.one_le_rpow (by norm_num) hM_nn
    have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
    have hQw_nn : (0 : ℝ) ≤ (Q_carry 3 K (rotWord s w) : ℝ) := by positivity
    have hQ0_nn : (0 : ℝ) ≤ (Q_carry 3 K (rotWord s w₀) : ℝ) := by positivity
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := by positivity
    have h1_lt : (Q_carry 3 K (rotWord s w) : ℝ) < ((2 * (K : ℝ)) / 3) * (2 : ℝ) ^ M_plus * (2 : ℝ) ^ S := by
      have hpos_m : (0 : ℝ) < (K : ℝ) / 3 * (2 : ℝ) ^ M_plus * (2 : ℝ) ^ S := by positivity
      linarith only [h1, hpos_m]
    have h2_lt : (Q_carry 3 K (rotWord s w₀) : ℝ) < ((2 * (K : ℝ)) / 3) * (2 : ℝ) ^ M_plus * (2 : ℝ) ^ S := by
      have hscale : ((2 * (K : ℝ)) / 3) * (2 : ℝ) ^ S ≤ ((2 * (K : ℝ)) / 3) * (2 : ℝ) ^ M_plus * (2 : ℝ) ^ S := by
        have hpos_s : (0 : ℝ) ≤ ((2 * (K : ℝ)) / 3) * (2 : ℝ) ^ S := by positivity
        nlinarith only [h2M_ge1, hpos_s]
      linarith only [h2, hscale]
    dsimp only [Δ_s]; push_cast; rw [abs_lt]; constructor <;> linarith only [h1_lt, h2_lt, hQw_nn, hQ0_nn]
  have hcomb : (2 : ℝ) ^ (((L - K₀ : ℕ) : ℝ) * (S : ℝ) / (K : ℝ)) <
      (4 * (K : ℝ) / 3) * (2 : ℝ) ^ M_plus := by
    have hprod_eq : |(Φ : ℝ)| * |(N_K0 : ℝ)| = |(Δ_s : ℝ)| := by
      rw [← abs_mul]; have : (Φ : ℝ) * (N_K0 : ℝ) = -(Δ_s : ℝ) := by exact_mod_cast hbez
      rw [this, abs_neg]
    have hlo_prod : (2 : ℝ) ^ (S - S₀) * ((1 / 2 : ℝ) * (2 : ℝ) ^ ((L : ℝ) * (S : ℝ) / (K : ℝ))) <
        ((2 * (K : ℝ)) / 3) * (2 : ℝ) ^ M_plus * (2 : ℝ) ^ S := by
      calc _ < |(Φ : ℝ)| * |(N_K0 : ℝ)| :=
            mul_lt_mul'' (lt_of_lt_of_le hΦ_gt (le_abs_self _)) hN_abs_ge (by positivity) (by positivity)
        _ = |(Δ_s : ℝ)| := hprod_eq
        _ < ((2 * (K : ℝ)) / 3) * (2 : ℝ) ^ M_plus * (2 : ℝ) ^ S := hDelta_ub
    have h2S_eq : (2 : ℝ) ^ (S - S₀) * (2 : ℝ) ^ ((L : ℝ) * (S : ℝ) / (K : ℝ)) =
        (2 : ℝ) ^ (((L - K₀ : ℕ) : ℝ) * (S : ℝ) / (K : ℝ)) * (2 : ℝ) ^ S := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1; rw [Nat.cast_sub (by nlinarith only [hS_eq, hg0_2] : S₀ ≤ S), Nat.cast_sub (le_of_lt hK0_lt_L)]
      have hS0_eq : (S₀ : ℝ) = (K₀ : ℝ) * (S : ℝ) / (K : ℝ) := by
        have h1 : (K : ℝ) * (S₀ : ℝ) = (K₀ : ℝ) * (S : ℝ) := by
          have : K * S₀ = K₀ * S := by rw [hK_eq, hS_eq]; ring
          exact_mod_cast this
        rw [eq_div_iff hK_posR.ne']; linarith only [h1]
      rw [hS0_eq]; field_simp [hK_posR.ne']; ring
    have hmul : (2 : ℝ) ^ (((L - K₀ : ℕ) : ℝ) * (S : ℝ) / (K : ℝ)) * (2 : ℝ) ^ S <
        ((4 * (K : ℝ) / 3) * (2 : ℝ) ^ M_plus) * (2 : ℝ) ^ S := by
      have h2s : (1 / 2 : ℝ) * ((2 : ℝ) ^ (((L - K₀ : ℕ) : ℝ) * (S : ℝ) / (K : ℝ)) * (2 : ℝ) ^ S) <
          ((2 * (K : ℝ)) / 3) * (2 : ℝ) ^ M_plus * (2 : ℝ) ^ S := by
        rw [← h2S_eq]; linarith only [hlo_prod]
      linarith only [h2s]
    exact lt_of_mul_lt_mul_right hmul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ S)
  have h3_L6 : (3 : ℝ) ^ ((L : ℝ) / 6) < (4 * (K : ℝ) / 3) * (2 : ℝ) ^ M_plus := by
    have hexp : (L : ℝ) / 6 ≤ ((L - K₀ : ℕ) : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hK0_lt_L)]
      have : 6 * (K₀ : ℝ) ≤ 5 * (L : ℝ) := by exact_mod_cast h6K0
      linarith
    calc (3 : ℝ) ^ ((L : ℝ) / 6) ≤ (3 : ℝ) ^ ((L - K₀ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ < ((2 : ℝ) ^ ((S : ℝ) / (K : ℝ))) ^ ((L - K₀ : ℕ) : ℝ) :=
          Real.rpow_lt_rpow (by norm_num) h3_lt_2SK (by exact_mod_cast (show 0 < L - K₀ by omega))
      _ = (2 : ℝ) ^ (((L - K₀ : ℕ) : ℝ) * (S : ℝ) / (K : ℝ)) := by
          rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ < (4 * (K : ℝ) / 3) * (2 : ℝ) ^ M_plus := hcomb
  have hD_lt1 : (D : ℝ) / (2 : ℝ) ^ S < 1 := by
    rw [div_lt_one (by positivity)]; dsimp only [D]
    rw [Nat.cast_sub (le_of_lt h3lt2)]; push_cast; linarith [show (0 : ℝ) < (3 : ℝ) ^ K by positivity]
  have h1_lt : 1 < 12 * (K : ℝ) * (2 : ℝ) ^ M_plus * (3 : ℝ) ^ (-(L : ℝ) / 6) := by
    rw [show -(L : ℝ) / 6 = -((L : ℝ) / 6) by ring, Real.rpow_neg (by norm_num),
      ← div_eq_mul_inv, one_lt_div (by positivity)]
    have hK2_pos : (0 : ℝ) < (K : ℝ) * (2 : ℝ) ^ M_plus := by positivity
    linarith only [h3_L6, hK2_pos]
  exact lt_trans hD_lt1 h1_lt

/-- CF-shift branch (`5 * L < 6 * K₀`, covering ALL coprime `(K, S)` and all non-coprime arcs with `L < (6/5) K₀`). -/
private lemma cf_shift_clean_arc_wall_w271
    (K a L : ℕ) (w : Fin K → ℕ) (M_plus : ℝ)
    (hK : 12 ≤ K) (hL_lo : 12 ≤ L) (hL_hi : L ≤ K)
    (hw_pos : ∀ j : Fin K, 1 ≤ w j)
    (h3lt2 : 3 ^ K < 2 ^ prefSum w K)
    (hdvd : (2 ^ prefSum w K - 3 ^ K) ∣ Q_carry 3 K w)
    (hprim : ∀ h : ℕ, 1 ≤ h → h < K → rotWord h w ≠ w)
    (hmatch : ∀ i < L, w ⟨(a + i) % K, Nat.mod_lt _ (by omega)⟩ =
      sturmWord K (prefSum w K) ⟨(a + i) % K, Nat.mod_lt _ (by omega)⟩)
    (hM_nn : 0 ≤ M_plus)
    (hdev : ∀ (j : Fin K) (i : ℕ), i < L →
      prefDev w (prefSum w K) j.val - prefDev w (prefSum w K) ((a + i) % K) ≤ M_plus)
    (h5L : 5 * L < 6 * (K / Nat.gcd K (prefSum w K))) :
    ((2 ^ prefSum w K - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ prefSum w K <
      12 * (K : ℝ) * (2 : ℝ) ^ M_plus * (3 : ℝ) ^ (-(L : ℝ) / 6) := by
  set S := prefSum w K
  set D : ℕ := 2 ^ S - 3 ^ K
  set w₀ := sturmWord K S
  set g₀ := Nat.gcd K S
  set K₀ := K / g₀
  set S₀ := S / g₀
  have hK_pos : 0 < K := by omega
  have hK_posR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hD_pos : 0 < D := Nat.sub_pos_of_lt h3lt2
  have hg0_pos : 0 < g₀ := Nat.gcd_pos_of_pos_left S hK_pos
  have hK_eq : K = g₀ * K₀ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left K S)).symm
  have hS_eq : S = g₀ * S₀ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right K S)).symm
  have hK0_ge : 11 ≤ K₀ := by omega
  have hK0_pos : 0 < K₀ := by omega
  have hS_gt_K : K < S := by
    by_contra hle
    have h1 : 2 ^ S ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ K < 3 ^ K := Nat.pow_lt_pow_left (by norm_num) (by omega)
    omega
  have hS0_gt_K0 : K₀ < S₀ := by nlinarith
  have hcop0 : Nat.Coprime K₀ S₀ := Nat.coprime_div_gcd_div_gcd hg0_pos
  have h3_lt_2SK : (3 : ℝ) < (2 : ℝ) ^ ((S : ℝ) / (K : ℝ)) := by
    have h1 : (3 : ℝ) ^ K < (2 : ℝ) ^ S := by exact_mod_cast h3lt2
    have h2 : ((3 : ℝ) ^ K) ^ (1 / (K : ℝ)) < ((2 : ℝ) ^ S) ^ (1 / (K : ℝ)) :=
      Real.rpow_lt_rpow (by positivity) h1 (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_one_div_cancel hK_posR.ne', Real.rpow_one] at h2
    simpa [div_eq_mul_inv] using h2
  have : NeZero K₀ := ⟨hK0_pos.ne'⟩
  have hunit : IsUnit (S₀ : ZMod K₀) := (ZMod.isUnit_iff_coprime S₀ K₀).mpr hcop0.symm
  set invS := ((S₀ : ZMod K₀)⁻¹).val
  have hinvS_lt : invS < K₀ := ZMod.val_lt _
  have hinvS_mul : (invS : ZMod K₀) * (S₀ : ZMod K₀) = 1 := by
    dsimp only [invS]; rw [ZMod.natCast_zmod_val, ZMod.inv_mul_of_unit _ hunit]
  have hinvS_pos : 1 ≤ invS := by
    by_contra h0; have hi0 : invS = 0 := by omega
    rw [hi0, Nat.cast_zero, zero_mul] at hinvS_mul
    have : Fact (1 < K₀) := ⟨by omega⟩
    have h10 := congrArg ZMod.val hinvS_mul.symm
    rw [ZMod.val_zero, ZMod.val_one] at h10; omega
  set h₁ : ℕ := if invS ≤ K₀ / 2 then invS else K₀ - invS
  have hh1_lo : 1 ≤ h₁ := by dsimp [h₁]; split_ifs <;> omega
  have hh1_hi : h₁ ≤ K₀ / 2 := by dsimp [h₁]; split_ifs <;> omega
  have hh1_mul : (h₁ : ZMod K₀) * (S₀ : ZMod K₀) = 1 ∨ (h₁ : ZMod K₀) * (S₀ : ZMod K₀) = -1 := by
    dsimp only [h₁]; split_ifs with hle
    · left; exact hinvS_mul
    · right; rw [Nat.cast_sub (le_of_lt hinvS_lt), ZMod.natCast_self, zero_sub, neg_mul, hinvS_mul]
  have hcop_h1 : Nat.Coprime K₀ h₁ := by
    have hu : IsUnit (h₁ : ZMod K₀) := by
      rcases hh1_mul with h1 | h1
      · exact isUnit_iff_exists_inv.mpr ⟨(S₀ : ZMod K₀), h1⟩
      · exact isUnit_iff_exists_inv.mpr ⟨-(S₀ : ZMod K₀), by rw [mul_neg, h1, neg_neg]⟩
    exact ((ZMod.isUnit_iff_coprime h₁ K₀).mp hu).symm
  obtain ⟨q, h, hh1, h2h, hq1, h2q, _, _, hqh_zmod, harc⟩ :=
    cf_clean_arc_euclidean_w271 K₀ h₁ L hK0_ge hL_lo h5L hh1_lo hh1_hi hcop_h1
      0 1 1 0 K₀ h₁ 1 (Or.inl rfl) (by simp) (by simp) (by simp) le_rfl (by omega) (by omega) (by omega)
  have hh_lt_K : h < K := by nlinarith
  have hrem_cases : (h * S₀) % K₀ = q ∨ (h * S₀) % K₀ = K₀ - q := by
    have hm : (h : ZMod K₀) * (S₀ : ZMod K₀) = (q : ZMod K₀) ∨
        (h : ZMod K₀) * (S₀ : ZMod K₀) = -(q : ZMod K₀) := by
      rcases hqh_zmod with hq_eq | hq_eq <;> rcases hh1_mul with hs_eq | hs_eq
      · left; rw [← hq_eq, mul_assoc, hs_eq, mul_one]
      · right; rw [← hq_eq, mul_assoc, hs_eq, mul_neg_one]
      · right; rw [show (h : ZMod K₀) = -((q : ZMod K₀) * (h₁ : ZMod K₀)) by rw [hq_eq, neg_neg],
          neg_mul, mul_assoc, hs_eq, mul_one]
      · left; rw [show (h : ZMod K₀) = -((q : ZMod K₀) * (h₁ : ZMod K₀)) by rw [hq_eq, neg_neg],
          neg_mul, mul_assoc, hs_eq, mul_neg_one, neg_neg]
    rcases hm with h1 | h1
    · left; have hv := congrArg ZMod.val h1
      rw [← Nat.cast_mul, ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega : q < K₀)] at hv; exact hv
    · right
      have h1' : ((h * S₀ : ℕ) : ZMod K₀) = ((K₀ - q : ℕ) : ZMod K₀) := by
        push_cast; rw [h1, Nat.cast_sub (by omega : q ≤ K₀), ZMod.natCast_self, zero_sub]
      have hv := congrArg ZMod.val h1'
      rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega : K₀ - q < K₀)] at hv; exact hv
  have hvh_eq : ∀ x : ℕ, prefSum (rotWord x w₀) h =
      (h * S₀) / K₀ + (if K₀ ≤ (x * S₀) % K₀ + (h * S₀) % K₀ then 1 else 0) := by
    intro x
    rw [prefSum_rotWord_sturm_w271 K S x h hK_pos (le_of_lt hh_lt_K)]
    have hdiv_red : ∀ n : ℕ, (n * S) / K = (n * S₀) / K₀ := by
      intro n; rw [hK_eq, hS_eq, show n * (g₀ * S₀) = g₀ * (n * S₀) by ring]
      exact Nat.mul_div_mul_left _ _ hg0_pos
    rw [hdiv_red, hdiv_red]
    have hx_mod : (x % K * S₀) % K₀ = (x * S₀) % K₀ := by
      have hdvdK0 : K₀ ∣ K := ⟨g₀, by rw [hK_eq, mul_comm]⟩
      rw [Nat.mul_mod, Nat.mod_mod_of_dvd x hdvdK0, ← Nat.mul_mod]
    have h1 := Nat.div_add_mod (x % K * S₀) K₀
    have h2 := Nat.div_add_mod (h * S₀) K₀
    have hr1 := Nat.mod_lt (x % K * S₀) hK0_pos
    have hr2 := Nat.mod_lt (h * S₀) hK0_pos
    have hsum : (x % K + h) * S₀ =
        K₀ * ((x % K * S₀) / K₀ + (h * S₀) / K₀) + ((x % K * S₀) % K₀ + (h * S₀) % K₀) := by
      calc (x % K + h) * S₀ = x % K * S₀ + h * S₀ := add_mul _ _ _
        _ = (K₀ * (x % K * S₀ / K₀) + x % K * S₀ % K₀) + (K₀ * (h * S₀ / K₀) + h * S₀ % K₀) := by
            rw [h1, h2]
        _ = _ := by ring
    rw [hsum, Nat.mul_add_div hK0_pos, hx_mod, Nat.add_assoc, Nat.add_sub_cancel_left]
    have hx_lt : (x * S₀) % K₀ < K₀ := Nat.mod_lt _ hK0_pos
    by_cases hc : K₀ ≤ (x * S₀) % K₀ + (h * S₀) % K₀
    · rw [ite_eq_left hc]
      have hdiv1 : ((x * S₀) % K₀ + (h * S₀) % K₀) / K₀ = 1 :=
        Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [hdiv1]
    · rw [ite_eq_right hc]
      have hdiv0 : ((x * S₀) % K₀ + (h * S₀) % K₀) / K₀ = 0 :=
        Nat.div_eq_of_lt (by omega)
      rw [hdiv0]
  have hshift_exists : ∃ (a_maj shift_b : ℕ),
      (a_maj = (h * S₀) / K₀ ∨ a_maj = (h * S₀) / K₀ + 1) ∧
      (∀ x : ℕ, prefSum (rotWord x w₀) h ≠ a_maj → ∃ y < q, x % K₀ = (y * h₁ + shift_b) % K₀) ∧
      (a_maj = (h * S₀) / K₀ → ∀ x : ℕ, prefSum (rotWord x w₀) h = a_maj ∨ prefSum (rotWord x w₀) h = a_maj + 1) ∧
      (a_maj = (h * S₀) / K₀ + 1 → ∀ x : ℕ, prefSum (rotWord x w₀) h = a_maj ∨ prefSum (rotWord x w₀) h + 1 = a_maj) := by
    rcases hrem_cases with hrem_q | hrem_Kq
    · have hsb : ∃ shift_b : ℕ, ∀ x : ℕ, K₀ - q ≤ (x * S₀) % K₀ →
          ∃ y < q, x % K₀ = (y * h₁ + shift_b) % K₀ := by
        rcases hh1_mul with hpos_h1 | hneg_h1
        · refine ⟨(K₀ - q) * h₁, fun x hx => ?_⟩
          set r := (x * S₀) % K₀; have hr_lt : r < K₀ := Nat.mod_lt _ hK0_pos
          refine ⟨r - (K₀ - q), by omega, ?_⟩
          have hz : (x : ZMod K₀) = (((r - (K₀ - q)) * h₁ + (K₀ - q) * h₁ : ℕ) : ZMod K₀) := by
            have hsum : (r - (K₀ - q)) * h₁ + (K₀ - q) * h₁ = r * h₁ := by
              rw [← add_mul, Nat.sub_add_cancel hx]
            rw [hsum, Nat.cast_mul]; dsimp only [r]; rw [ZMod.natCast_mod, Nat.cast_mul, mul_assoc,
              mul_comm (S₀ : ZMod K₀), hpos_h1, mul_one]
          have hv := congrArg ZMod.val hz; rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
        · refine ⟨h₁, fun x hx => ?_⟩
          set r := (x * S₀) % K₀; have hr_lt : r < K₀ := Nat.mod_lt _ hK0_pos
          refine ⟨K₀ - 1 - r, by omega, ?_⟩
          have hz : (x : ZMod K₀) = (((K₀ - 1 - r) * h₁ + h₁ : ℕ) : ZMod K₀) := by
            have hsum : (K₀ - 1 - r) * h₁ + h₁ = (K₀ - r) * h₁ := by
              rw [show (K₀ - 1 - r) * h₁ + h₁ = ((K₀ - 1 - r) + 1) * h₁ by ring,
                show (K₀ - 1 - r) + 1 = K₀ - r by omega]
            rw [hsum, Nat.cast_mul, Nat.cast_sub (le_of_lt hr_lt), ZMod.natCast_self, zero_sub, neg_mul]
            dsimp only [r]; rw [ZMod.natCast_mod, Nat.cast_mul, mul_assoc, mul_comm (S₀ : ZMod K₀), hneg_h1]
            ring
          have hv := congrArg ZMod.val hz; rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
      obtain ⟨shift_b, hsb⟩ := hsb
      refine ⟨(h * S₀) / K₀, shift_b, Or.inl rfl, ?_, fun _ x => by rw [hvh_eq x]; split_ifs <;> [right; left] <;> rfl,
        fun h => by omega⟩
      intro x hne; rw [hvh_eq x, hrem_q] at hne
      have hge : K₀ ≤ (x * S₀) % K₀ + q := by
        by_contra hlt; rw [ite_eq_right hlt, add_zero] at hne; exact hne rfl
      exact hsb x (by omega)
    · have hsb : ∃ shift_b : ℕ, ∀ x : ℕ, (x * S₀) % K₀ < q →
          ∃ y < q, x % K₀ = (y * h₁ + shift_b) % K₀ := by
        rcases hh1_mul with hpos_h1 | hneg_h1
        · refine ⟨0, fun x hx => ?_⟩
          set r := (x * S₀) % K₀; refine ⟨r, hx, ?_⟩
          have hz : (x : ZMod K₀) = ((r * h₁ + 0 : ℕ) : ZMod K₀) := by
            simp only [add_zero, Nat.cast_mul]; dsimp only [r]
            rw [ZMod.natCast_mod, Nat.cast_mul, mul_assoc, mul_comm (S₀ : ZMod K₀), hpos_h1, mul_one]
          have hv := congrArg ZMod.val hz; rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
        · refine ⟨(K₀ - (q - 1)) * h₁, fun x hx => ?_⟩
          set r := (x * S₀) % K₀; refine ⟨q - 1 - r, by omega, ?_⟩
          have hz : (x : ZMod K₀) = (((q - 1 - r) * h₁ + (K₀ - (q - 1)) * h₁ : ℕ) : ZMod K₀) := by
            have hsum : (q - 1 - r) * h₁ + (K₀ - (q - 1)) * h₁ = (K₀ - r) * h₁ := by
              rw [← add_mul, show q - 1 - r + (K₀ - (q - 1)) = K₀ - r by omega]
            rw [hsum, Nat.cast_mul, Nat.cast_sub (by omega : r ≤ K₀), ZMod.natCast_self, zero_sub, neg_mul]
            dsimp only [r]; rw [ZMod.natCast_mod, Nat.cast_mul, mul_assoc, mul_comm (S₀ : ZMod K₀), hneg_h1]
            ring
          have hv := congrArg ZMod.val hz; rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
      obtain ⟨shift_b, hsb⟩ := hsb
      refine ⟨(h * S₀) / K₀ + 1, shift_b, Or.inr rfl, ?_, fun h => by omega,
        fun _ x => by rw [hvh_eq x]; split_ifs <;> [left; right] <;> omega⟩
      intro x hne; rw [hvh_eq x, hrem_Kq] at hne
      have hlt : ¬ (K₀ ≤ (x * S₀) % K₀ + (K₀ - q)) := by
        intro hge; rw [ite_eq_left hge] at hne; exact hne rfl
      exact hsb x (by omega)
  obtain ⟨a_maj, shift_b, hamaj_cases, hmin_char, hplus_step, hminus_step⟩ := hshift_exists
  obtain ⟨i₀, g, hlen_g, hclean_g, hgap_g⟩ := harc shift_b a
  set s := a + i₀
  have hg_gt_h : h < g := by
    have h12 : (12 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_lo
    have : (h : ℝ) < (g : ℝ) := by linarith
    exact_mod_cast this
  have hg_le_K : g ≤ K := by omega
  have hs_clean : ∀ t < g, prefSum (rotWord (s + t) w₀) h = a_maj := by
    intro t ht; by_contra hne
    obtain ⟨y, hy, heq⟩ := hmin_char (s + t) hne
    exact hclean_g t ht y hy (by simpa [s, Nat.add_assoc] using heq)
  have hAh_s : prefSum (rotWord s w₀) h = a_maj := by simpa using hs_clean 0 (by omega)
  have hagree_g : ∀ (t : ℕ) (ht : t < g), rotWord s w ⟨t, by omega⟩ = rotWord s w₀ ⟨t, by omega⟩ := by
    intro t ht; unfold rotWord
    have h1 := hmatch (i₀ + t) (by omega)
    have hidx : (t + s) % K = (a + (i₀ + t)) % K := by congr 1; dsimp [s]; omega
    have hw1 : w ⟨(t + s) % K, Nat.mod_lt _ hK_pos⟩ = w ⟨(a + (i₀ + t)) % K, Nat.mod_lt _ hK_pos⟩ := by
      congr 1; exact Fin.ext hidx
    have hw2 : w₀ ⟨(t + s) % K, Nat.mod_lt _ hK_pos⟩ = w₀ ⟨(a + (i₀ + t)) % K, Nat.mod_lt _ hK_pos⟩ := by
      congr 1; exact Fin.ext hidx
    rw [hw1, hw2]; exact h1
  set w₀_s := rotWord s w₀
  set D_h : ℤ := (2 : ℤ) ^ a_maj - (3 : ℤ) ^ h
  set B_h : ℤ := (2 : ℤ) ^ a_maj * ((Q_carry 3 K (rotWord h w₀_s) : ℤ) - (Q_carry 3 K w₀_s : ℤ))
  set Δ_s : ℤ := (Q_carry 3 K (rotWord s w) : ℤ) - (Q_carry 3 K w₀_s : ℤ)
  have hD_dvd_s := dvd_Q_carry_rotWord_w271 hK_pos w h3lt2 hdvd s
  obtain ⟨x_s, hx_s⟩ := hD_dvd_s
  set N_h : ℤ := (Q_carry 3 h (prefixWord h (le_of_lt hh_lt_K) w₀_s) : ℤ) - D_h * (x_s : ℤ)
  have hD_z : (D : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ K := by
    dsimp only [D]; rw [Nat.cast_sub (le_of_lt h3lt2)]; push_cast; rfl
  have hxs_z : (Q_carry 3 K (rotWord s w) : ℤ) = (D : ℤ) * (x_s : ℤ) := by exact_mod_cast hx_s
  have hbez : (D : ℤ) * N_h = B_h - D_h * Δ_s := by
    have htel0 := Q_carry_shift_telescope_w271 hK_pos w₀_s h (le_of_lt hh_lt_K)
    have hfull0 : prefSum w₀_s K = S := by
      rw [prefSum_rotWord_full_w271 hK_pos, prefSum_sturmWord_w271 K S hK_pos K le_rfl]
      unfold sturmPrefix; exact Nat.mul_div_cancel_left S hK_pos
    rw [hAh_s, hfull0] at htel0
    dsimp only [N_h, B_h, D_h, Δ_s]
    linear_combination -htel0 + hD_z * (Q_carry 3 h (prefixWord h _ w₀_s) : ℤ) +
      ((2 : ℤ) ^ a_maj - (3 : ℤ) ^ h) * hxs_z
  have hNh_ne0 : N_h ≠ 0 := by
    have htel_w := Q_carry_shift_telescope_w271 hK_pos (rotWord s w) h (le_of_lt hh_lt_K)
    have hpref_w : prefSum (rotWord s w) h = a_maj := by
      rw [← hAh_s]; unfold prefSum
      exact Finset.sum_congr rfl fun j hj => hagree_g j.val (lt_trans (Finset.mem_filter.mp hj).2 hg_gt_h)
    have hpw_eq : prefixWord h (le_of_lt hh_lt_K) (rotWord s w) =
        prefixWord h (le_of_lt hh_lt_K) w₀_s := by
      ext j; unfold prefixWord; exact hagree_g j.val (lt_trans j.isLt hg_gt_h)
    have hfull_w : prefSum (rotWord s w) K = S := prefSum_rotWord_full_w271 hK_pos w s
    rw [hpref_w, hpw_eq, hfull_w] at htel_w
    have hmul_D : (D : ℤ) * N_h = (2 : ℤ) ^ a_maj *
        ((Q_carry 3 K (rotWord h (rotWord s w)) : ℤ) - (Q_carry 3 K (rotWord s w) : ℤ)) := by
      dsimp only [N_h, D_h]
      linear_combination -htel_w + hD_z * (Q_carry 3 h (prefixWord h _ w₀_s) : ℤ) +
        ((2 : ℤ) ^ a_maj - (3 : ℤ) ^ h) * hxs_z
    intro h0; rw [h0, mul_zero] at hmul_D
    have hqeq : Q_carry 3 K (rotWord h (rotWord s w)) = Q_carry 3 K (rotWord s w) := by
      have hsub0 : (Q_carry 3 K (rotWord h (rotWord s w)) : ℤ) - (Q_carry 3 K (rotWord s w) : ℤ) = 0 :=
        mul_left_cancel₀ (by positivity : (2 : ℤ) ^ a_maj ≠ 0) hmul_D.symm
      exact_mod_cast sub_eq_zero.mp hsub0
    exact Q_carry_rot_ne_of_primitive_w271 hK_pos (rotWord s w) (fun j => hw_pos _)
      (by rw [hfull_w]; exact h3lt2) (prim_rotWord_w271 hK_pos w s hprim) h hh1 hh_lt_K hqeq
  have hshift_pref_diff : ∀ j : Fin K,
      (prefSum (rotWord h w₀_s) j.val : ℤ) - (prefSum w₀_s j.val : ℤ) =
        (prefSum (rotWord (s + j.val) w₀) h : ℤ) - (a_maj : ℤ) := by
    intro j
    have hrot_sh : rotWord h w₀_s = rotWord (s + h) w₀ := by
      ext t; unfold w₀_s rotWord; congr 1
      exact Fin.ext (by dsimp only; rw [Nat.mod_add_mod, show t.val + h + s = t.val + (s + h) by omega])
    rw [hrot_sh, ← hAh_s, prefSum_rotWord_sturm_w271 K S (s + h) j.val hK_pos (le_of_lt j.isLt),
      prefSum_rotWord_sturm_w271 K S s j.val hK_pos (le_of_lt j.isLt),
      prefSum_rotWord_sturm_w271 K S (s + j.val) h hK_pos (le_of_lt hh_lt_K),
      prefSum_rotWord_sturm_w271 K S s h hK_pos (le_of_lt hh_lt_K)]
    have hdrop : ∀ x d : ℕ, (((x % K + d) * S / K - x % K * S / K : ℕ) : ℤ) =
        (((x + d) * S / K : ℕ) : ℤ) - ((x * S / K : ℕ) : ℤ) := by
      intro x d
      have hq : K * (x / K) + x % K = x := Nat.div_add_mod x K
      set qx := x / K; set rx := x % K
      have ha : (x + d) * S = K * (qx * S) + (rx + d) * S := by rw [← hq]; ring
      have hb : x * S = K * (qx * S) + rx * S := by rw [← hq]; ring
      rw [ha, hb, Nat.mul_add_div hK_pos, Nat.mul_add_div hK_pos]
      have hle : rx * S / K ≤ (rx + d) * S / K :=
        Nat.div_le_div_right (Nat.mul_le_mul_right S (by omega))
      rw [Nat.cast_sub hle]; push_cast; ring
    rw [hdrop (s + h) j.val, hdrop s j.val, hdrop (s + j.val) h, hdrop s h,
      show s + h + j.val = s + j.val + h by omega]; ring
  have ha_maj_ge1 : 1 ≤ a_maj := by
    have h1 : 1 ≤ (h * S₀) / K₀ := Nat.div_pos (by nlinarith only [hh1, hS0_gt_K0]) hK0_pos
    rcases hamaj_cases with h | h <;> omega
  have h2pow_dvd_Bh : (2 : ℤ) ^ prefSum w₀_s g ∣ B_h := by
    dsimp only [B_h]; unfold Q_carry; push_cast
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.dvd_sum fun j _ => ?_
    by_cases hj : j.val < g
    · have hclean_j := hs_clean j.val hj
      have hdiff := hshift_pref_diff j
      rw [hclean_j, sub_self] at hdiff
      have hpeq : prefSum (rotWord h w₀_s) j.val = prefSum w₀_s j.val := by omega
      rw [hpeq, sub_self, mul_zero]; exact dvd_zero _
    · have hge_g : prefSum w₀_s g ≤ prefSum w₀_s j.val := prefSum_mono_w271 w₀_s (by omega)
      have hge_rot : prefSum w₀_s g ≤ a_maj + prefSum (rotWord h w₀_s) j.val := by
        have hdiff := hshift_pref_diff j
        rcases hamaj_cases with ham | ham
        · rcases hplus_step ham (s + j.val) with h1 | h1 <;> omega
        · rcases hminus_step ham (s + j.val) with h1 | h1 <;> omega
      have h1 : (2 : ℤ) ^ prefSum w₀_s g ∣
          (2 : ℤ) ^ a_maj * ((3 : ℤ) ^ (K - 1 - j.val) * (2 : ℤ) ^ prefSum (rotWord h w₀_s) j.val) := by
        have hrew : (2 : ℤ) ^ a_maj * ((3 : ℤ) ^ (K - 1 - j.val) * (2 : ℤ) ^ prefSum (rotWord h w₀_s) j.val) =
            (3 : ℤ) ^ (K - 1 - j.val) * (2 : ℤ) ^ (a_maj + prefSum (rotWord h w₀_s) j.val) := by
          rw [pow_add]; ring
        rw [hrew]; exact dvd_mul_of_dvd_right (pow_dvd_pow 2 hge_rot) _
      have h2 : (2 : ℤ) ^ prefSum w₀_s g ∣
          (2 : ℤ) ^ a_maj * ((3 : ℤ) ^ (K - 1 - j.val) * (2 : ℤ) ^ prefSum w₀_s j.val) := by
        have hrew : (2 : ℤ) ^ a_maj * ((3 : ℤ) ^ (K - 1 - j.val) * (2 : ℤ) ^ prefSum w₀_s j.val) =
            ((2 : ℤ) ^ a_maj * (3 : ℤ) ^ (K - 1 - j.val)) * (2 : ℤ) ^ prefSum w₀_s j.val := by ring
        rw [hrew]; exact dvd_mul_of_dvd_right (pow_dvd_pow 2 hge_g) _
      rw [mul_sub]; exact dvd_sub h1 h2
  have h2pow_dvd_Nh : (2 : ℤ) ^ prefSum w₀_s g ∣ N_h := by
    have h1 : (2 : ℤ) ^ prefSum w₀_s g ∣ (D : ℤ) * N_h := by
      rw [hbez]
      exact dvd_sub h2pow_dvd_Bh (dvd_mul_of_dvd_right (two_pow_dvd_Delta_w271 w w₀ s g hg_le_K hagree_g) _)
    have hD_odd : ¬ ((2 : ℤ) ∣ (D : ℤ)) := by
      intro h2
      have h2nat : 2 ∣ D := Int.natCast_dvd_natCast.mp (by exact_mod_cast h2)
      have h3K : 2 ∣ 3 ^ K := by
        have := Nat.dvd_sub (dvd_pow_self 2 (by omega : S ≠ 0)) h2nat
        have hsubD : 2 ^ S - D = 3 ^ K := Nat.sub_sub_self (le_of_lt h3lt2)
        rwa [hsubD] at this
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h3K; omega
    exact (IsCoprime.pow_left ((Int.prime_two.coprime_iff_not_dvd).mpr hD_odd)).dvd_of_dvd_mul_left h1
  have hNh_abs_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ ((g : ℝ) * (S : ℝ) / (K : ℝ)) < |(N_h : ℝ)| := by
    have h1 : (2 : ℝ) ^ prefSum w₀_s g ≤ |(N_h : ℝ)| := by
      exact_mod_cast int_le_abs_of_dvd_w271 hNh_ne0 (by exact_mod_cast h2pow_dvd_Nh)
    exact lt_of_lt_of_le (two_pow_sturm_pref_gt_w271 K S s g hK_pos hg_le_K) h1
  have hdiv_SK : (h : ℝ) * (S₀ : ℝ) / (K₀ : ℝ) = (h : ℝ) * (S : ℝ) / (K : ℝ) := by
    have hK0_posR : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hK0_pos
    have hg0_posR : (0 : ℝ) < (g₀ : ℝ) := Nat.cast_pos.mpr hg0_pos
    have hKR : (K : ℝ) = (g₀ : ℝ) * (K₀ : ℝ) := by exact_mod_cast hK_eq
    have hSR : (S : ℝ) = (g₀ : ℝ) * (S₀ : ℝ) := by exact_mod_cast hS_eq
    rw [hKR, hSR]; field_simp [hK0_posR.ne', hg0_posR.ne']
  have h2amaj_ub : (a_maj = (h * S₀) / K₀ → (2 : ℝ) ^ a_maj ≤ (2 : ℝ) ^ ((h : ℝ) * (S : ℝ) / (K : ℝ))) ∧
      (a_maj = (h * S₀) / K₀ + 1 → (2 : ℝ) ^ a_maj < 2 * (2 : ℝ) ^ ((h : ℝ) * (S : ℝ) / (K : ℝ))) := by
    have hK0_posR : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hK0_pos
    have hfl : ((h * S₀ / K₀ : ℕ) : ℝ) ≤ (h : ℝ) * (S : ℝ) / (K : ℝ) := by
      rw [← hdiv_SK, le_div_iff₀ hK0_posR]; exact_mod_cast Nat.div_mul_le_self (h * S₀) K₀
    constructor
    · intro ham; rw [ham, ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl
    · intro ham
      have hlt : ((h * S₀ / K₀ : ℕ) : ℝ) < (h : ℝ) * (S : ℝ) / (K : ℝ) := by
        have hndvd : ¬ (K₀ ∣ h * S₀) := fun hd => by
          have := Nat.le_of_dvd hh1 (hcop0.dvd_of_dvd_mul_right hd); omega
        have hmod_pos : 0 < (h * S₀) % K₀ := Nat.pos_of_ne_zero (fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0))
        have hlt_nat : (h * S₀ / K₀) * K₀ < h * S₀ := by have := Nat.div_add_mod (h * S₀) K₀; nlinarith
        rw [← hdiv_SK, lt_div_iff₀ hK0_posR]
        exact_mod_cast hlt_nat
      rw [ham, pow_succ', ← Real.rpow_natCast]
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt) (by norm_num)
  have hDh_ub : |(D_h : ℝ)| < 2 * (2 : ℝ) ^ ((h : ℝ) * (S : ℝ) / (K : ℝ)) := by
    have h3h_lt : (3 : ℝ) ^ h < (2 : ℝ) ^ ((h : ℝ) * (S : ℝ) / (K : ℝ)) := by
      have h1 : (3 : ℝ) ^ h < ((2 : ℝ) ^ ((S : ℝ) / (K : ℝ))) ^ h :=
        pow_lt_pow_left₀ h3_lt_2SK (by norm_num) (by omega)
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((S : ℝ) / (K : ℝ))), ← Real.rpow_mul (by norm_num)] at h1
      have hexp : (S : ℝ) / (K : ℝ) * (h : ℝ) = (h : ℝ) * (S : ℝ) / (K : ℝ) := by ring
      rwa [hexp] at h1
    have h2a_lt : (2 : ℝ) ^ a_maj < 2 * (2 : ℝ) ^ ((h : ℝ) * (S : ℝ) / (K : ℝ)) := by
      rcases hamaj_cases with ham | ham
      · linarith [h2amaj_ub.1 ham, show (0 : ℝ) < (2 : ℝ) ^ ((h : ℝ) * (S : ℝ) / (K : ℝ)) by positivity]
      · exact h2amaj_ub.2 ham
    dsimp only [D_h]; push_cast; rw [abs_lt]
    constructor <;> linarith [show (0 : ℝ) < (2 : ℝ) ^ a_maj by positivity, show (0 : ℝ) < (3 : ℝ) ^ h by positivity]
  have hBh_ub : |(B_h : ℝ)| < ((2 * (K : ℝ)) / 3) * (2 : ℝ) ^ ((h : ℝ) * (S : ℝ) / (K : ℝ)) * (2 : ℝ) ^ S := by
    rcases hamaj_cases with ham | ham
    · have hdiff_nn : 0 ≤ (Q_carry 3 K (rotWord h w₀_s) : ℝ) - (Q_carry 3 K w₀_s : ℝ) := by
        unfold Q_carry; push_cast; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_nonneg fun j _ => ?_
        have hd := hshift_pref_diff j
        have hle : prefSum w₀_s j.val ≤ prefSum (rotWord h w₀_s) j.val := by
          rcases hplus_step ham (s + j.val) with h1 | h1 <;> omega
        have h2le : (2 : ℝ) ^ prefSum w₀_s j.val ≤ (2 : ℝ) ^ prefSum (rotWord h w₀_s) j.val :=
          pow_le_pow_right₀ (by norm_num) hle
        nlinarith [show (0 : ℝ) ≤ (3 : ℝ) ^ (K - 1 - j.val) by positivity]
      have hrot_s : rotWord h w₀_s = rotWord (s + h) w₀ := by
        ext t; unfold w₀_s rotWord; congr 1
        exact Fin.ext (by dsimp only; rw [Nat.mod_add_mod, show t.val + h + s = t.val + (s + h) by omega])
      have hdiff_lt : |(Q_carry 3 K (rotWord h w₀_s) : ℝ) - (Q_carry 3 K w₀_s : ℝ)| <
          ((2 * (K : ℝ)) / 3) * (2 : ℝ) ^ S := by
        rw [abs_of_nonneg hdiff_nn, hrot_s]
        linarith [Q_carry_sturm_upper_w271 K S (s + h) hK_pos h3lt2,
          show (0 : ℝ) ≤ (Q_carry 3 K w₀_s : ℝ) by positivity]
      dsimp only [B_h]; push_cast
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ a_maj)]
      calc (2 : ℝ) ^ a_maj * |(Q_carry 3 K (rotWord h w₀_s) : ℝ) - (Q_carry 3 K w₀_s : ℝ)|
          < (2 : ℝ) ^ a_maj * (((2 * (K : ℝ)) / 3) * (2 : ℝ) ^ S) :=
            mul_lt_mul_of_pos_left hdiff_lt (by positivity)
        _ ≤ (2 : ℝ) ^ ((h : ℝ) * (S : ℝ) / (K : ℝ)) * (((2 * (K : ℝ)) / 3) * (2 : ℝ) ^ S) :=
            mul_le_mul_of_nonneg_right (h2amaj_ub.1 ham) (by positivity)
        _ = ((2 * (K : ℝ)) / 3) * (2 : ℝ) ^ ((h : ℝ) * (S : ℝ) / (K : ℝ)) * (2 : ℝ) ^ S := by ring
    · have hdiff_le : |(Q_carry 3 K (rotWord h w₀_s) : ℝ) - (Q_carry 3 K w₀_s : ℝ)| ≤
          (1 / 2 : ℝ) * (Q_carry 3 K w₀_s : ℝ) := by
        unfold Q_carry; push_cast; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        calc _ ≤ ∑ j : Fin K, |(3 : ℝ) ^ (K - 1 - j.val) * (2 : ℝ) ^ prefSum (rotWord h w₀_s) j.val -
              (3 : ℝ) ^ (K - 1 - j.val) * (2 : ℝ) ^ prefSum w₀_s j.val| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin K, (1 / 2 : ℝ) * ((3 : ℝ) ^ (K - 1 - j.val) * (2 : ℝ) ^ prefSum w₀_s j.val) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hd := hshift_pref_diff j
              rcases hminus_step ham (s + j.val) with h1 | h1
              · have heq : prefSum (rotWord h w₀_s) j.val = prefSum w₀_s j.val := by omega
                rw [heq, sub_self, abs_zero]; positivity
              · have hdec : prefSum w₀_s j.val = prefSum (rotWord h w₀_s) j.val + 1 := by omega
                rw [hdec, pow_succ]
                have hrew : (3 : ℝ) ^ (K - 1 - j.val) * (2 : ℝ) ^ prefSum (rotWord h w₀_s) j.val -
                    (3 : ℝ) ^ (K - 1 - j.val) * ((2 : ℝ) ^ prefSum (rotWord h w₀_s) j.val * 2) =
                    -((3 : ℝ) ^ (K - 1 - j.val) * (2 : ℝ) ^ prefSum (rotWord h w₀_s) j.val) := by ring
                rw [hrew, abs_neg, abs_of_nonneg (by positivity)]; ring_nf; exact le_rfl
      have hdiff_lt : |(Q_carry 3 K (rotWord h w₀_s) : ℝ) - (Q_carry 3 K w₀_s : ℝ)| <
          ((K : ℝ) / 3) * (2 : ℝ) ^ S := by linarith [Q_carry_sturm_upper_w271 K S s hK_pos h3lt2]
      dsimp only [B_h]; push_cast
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ a_maj)]
      calc (2 : ℝ) ^ a_maj * |(Q_carry 3 K (rotWord h w₀_s) : ℝ) - (Q_carry 3 K w₀_s : ℝ)|
          < (2 * (2 : ℝ) ^ ((h : ℝ) * (S : ℝ) / (K : ℝ))) * (((K : ℝ) / 3) * (2 : ℝ) ^ S) :=
            mul_lt_mul'' (h2amaj_ub.2 ham) hdiff_lt (by positivity) (abs_nonneg _)
        _ = ((2 * (K : ℝ)) / 3) * (2 : ℝ) ^ ((h : ℝ) * (S : ℝ) / (K : ℝ)) * (2 : ℝ) ^ S := by ring
  have hDelta_ub : |(Δ_s : ℝ)| < ((2 * (K : ℝ)) / 3) * (2 : ℝ) ^ M_plus * (2 : ℝ) ^ S := by
    have h1 := Q_carry_rotWord_upper_w271 hK_pos w h3lt2 s M_plus
      (fun j => by simpa [s] using hdev j i₀ (by omega))
    have h2 := Q_carry_sturm_upper_w271 K S s hK_pos h3lt2
    have h2M_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ M_plus := Real.one_le_rpow (by norm_num) hM_nn
    have hQw_nn : (0 : ℝ) ≤ (Q_carry 3 K (rotWord s w) : ℝ) := by positivity
    have hQ0_nn : (0 : ℝ) ≤ (Q_carry 3 K (rotWord s w₀) : ℝ) := by positivity
    have h1_lt : (Q_carry 3 K (rotWord s w) : ℝ) < ((2 * (K : ℝ)) / 3) * (2 : ℝ) ^ M_plus * (2 : ℝ) ^ S := by
      have hpos_m : (0 : ℝ) < (K : ℝ) / 3 * (2 : ℝ) ^ M_plus * (2 : ℝ) ^ S := by positivity
      linarith only [h1, hpos_m]
    have h2_lt : (Q_carry 3 K (rotWord s w₀) : ℝ) < ((2 * (K : ℝ)) / 3) * (2 : ℝ) ^ M_plus * (2 : ℝ) ^ S := by
      have hpos_s : (0 : ℝ) ≤ ((2 * (K : ℝ)) / 3) * (2 : ℝ) ^ S := by positivity
      have hscale : ((2 * (K : ℝ)) / 3) * (2 : ℝ) ^ S ≤ ((2 * (K : ℝ)) / 3) * (2 : ℝ) ^ M_plus * (2 : ℝ) ^ S := by
        nlinarith only [h2M_ge1, hpos_s]
      linarith only [h2, hscale]
    dsimp only [Δ_s, w₀_s]; push_cast; rw [abs_lt]
    constructor <;> linarith only [h1_lt, h2_lt, hQw_nn, hQ0_nn]
  have hnum_ub : (D : ℝ) * |(N_h : ℝ)| <
      2 * (K : ℝ) * (2 : ℝ) ^ M_plus * (2 : ℝ) ^ ((h : ℝ) * (S : ℝ) / (K : ℝ)) * (2 : ℝ) ^ S := by
    have heq_abs : (D : ℝ) * |(N_h : ℝ)| = |(B_h : ℝ) - (D_h : ℝ) * (Δ_s : ℝ)| := by
      have h1 : (D : ℝ) * (N_h : ℝ) = (B_h : ℝ) - (D_h : ℝ) * (Δ_s : ℝ) := by exact_mod_cast hbez
      rw [← abs_of_pos (show (0 : ℝ) < (D : ℝ) by exact_mod_cast hD_pos), ← abs_mul, h1]
    rw [heq_abs]
    have htri : |(B_h : ℝ) - (D_h : ℝ) * (Δ_s : ℝ)| ≤ |(B_h : ℝ)| + |(D_h : ℝ)| * |(Δ_s : ℝ)| := by
      have := abs_sub (B_h : ℝ) ((D_h : ℝ) * (Δ_s : ℝ)); rwa [abs_mul] at this
    have hprod2 := mul_lt_mul'' hDh_ub hDelta_ub (abs_nonneg _) (abs_nonneg _)
    have h2M_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ M_plus := Real.one_le_rpow (by norm_num) hM_nn
    have hBh_scaled : |(B_h : ℝ)| <
        ((2 * (K : ℝ)) / 3) * (2 : ℝ) ^ M_plus * (2 : ℝ) ^ ((h : ℝ) * (S : ℝ) / (K : ℝ)) * (2 : ℝ) ^ S := by
      have hpos_b : (0 : ℝ) ≤ ((2 * (K : ℝ)) / 3) * (2 : ℝ) ^ ((h : ℝ) * (S : ℝ) / (K : ℝ)) * (2 : ℝ) ^ S := by
        positivity
      have hscale : ((2 * (K : ℝ)) / 3) * (2 : ℝ) ^ ((h : ℝ) * (S : ℝ) / (K : ℝ)) * (2 : ℝ) ^ S ≤
          ((2 * (K : ℝ)) / 3) * (2 : ℝ) ^ M_plus * (2 : ℝ) ^ ((h : ℝ) * (S : ℝ) / (K : ℝ)) * (2 : ℝ) ^ S := by
        nlinarith only [h2M_ge1, hpos_b]
      linarith only [hBh_ub, hscale]
    linarith only [htri, hprod2, hBh_scaled]
  have hN_pos : 0 < |(N_h : ℝ)| := abs_pos.mpr (by exact_mod_cast hNh_ne0)
  have hD_div_lt : (D : ℝ) / (2 : ℝ) ^ S <
      4 * (K : ℝ) * (2 : ℝ) ^ M_plus * (2 : ℝ) ^ (-(((g : ℝ) - (h : ℝ)) * (S : ℝ) / (K : ℝ))) := by
    have h1 : (D : ℝ) / (2 : ℝ) ^ S = ((D : ℝ) * |(N_h : ℝ)|) / ((2 : ℝ) ^ S * |(N_h : ℝ)|) := by
      field_simp [hN_pos.ne', (by positivity : (2 : ℝ) ^ S ≠ 0)]
    rw [h1]
    have hden_gt : (2 : ℝ) ^ S * ((1 / 2 : ℝ) * (2 : ℝ) ^ ((g : ℝ) * (S : ℝ) / (K : ℝ))) <
        (2 : ℝ) ^ S * |(N_h : ℝ)| := mul_lt_mul_of_pos_left hNh_abs_ge (by positivity)
    calc ((D : ℝ) * |(N_h : ℝ)|) / ((2 : ℝ) ^ S * |(N_h : ℝ)|)
        < (2 * (K : ℝ) * (2 : ℝ) ^ M_plus * (2 : ℝ) ^ ((h : ℝ) * (S : ℝ) / (K : ℝ)) * (2 : ℝ) ^ S) /
          ((2 : ℝ) ^ S * |(N_h : ℝ)|) :=
          div_lt_div_of_pos_right hnum_ub (by positivity)
      _ < (2 * (K : ℝ) * (2 : ℝ) ^ M_plus * (2 : ℝ) ^ ((h : ℝ) * (S : ℝ) / (K : ℝ)) * (2 : ℝ) ^ S) /
          ((2 : ℝ) ^ S * ((1 / 2 : ℝ) * (2 : ℝ) ^ ((g : ℝ) * (S : ℝ) / (K : ℝ)))) :=
          div_lt_div_of_pos_left (by positivity) (by positivity) hden_gt
      _ = 4 * (K : ℝ) * (2 : ℝ) ^ M_plus *
          ((2 : ℝ) ^ ((h : ℝ) * (S : ℝ) / (K : ℝ)) / (2 : ℝ) ^ ((g : ℝ) * (S : ℝ) / (K : ℝ))) := by
          have h2S_ne : (2 : ℝ) ^ S ≠ 0 := by positivity
          have h2g_ne : (2 : ℝ) ^ ((g : ℝ) * (S : ℝ) / (K : ℝ)) ≠ 0 := by positivity
          field_simp [h2S_ne, h2g_ne]; ring
      _ = 4 * (K : ℝ) * (2 : ℝ) ^ M_plus * (2 : ℝ) ^ (-(((g : ℝ) - (h : ℝ)) * (S : ℝ) / (K : ℝ))) := by
          rw [← Real.rpow_sub (by norm_num)]; congr 2; ring
  have hpow_3 : (2 : ℝ) ^ (-(((g : ℝ) - (h : ℝ)) * (S : ℝ) / (K : ℝ))) ≤
      3 * (3 : ℝ) ^ (-(L : ℝ) / 6) := by
    have hgh_pos : 0 < (g : ℝ) - (h : ℝ) := by
      have : (h : ℝ) < (g : ℝ) := by exact_mod_cast hg_gt_h
      linarith
    have h1 : (2 : ℝ) ^ (-(((g : ℝ) - (h : ℝ)) * (S : ℝ) / (K : ℝ))) <
        (3 : ℝ) ^ (-((g : ℝ) - (h : ℝ))) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num)]
      refine inv_strictAnti₀ (by positivity) ?_
      calc (3 : ℝ) ^ ((g : ℝ) - (h : ℝ))
          < ((2 : ℝ) ^ ((S : ℝ) / (K : ℝ))) ^ ((g : ℝ) - (h : ℝ)) :=
            Real.rpow_lt_rpow (by norm_num) h3_lt_2SK hgh_pos
        _ = (2 : ℝ) ^ (((g : ℝ) - (h : ℝ)) * (S : ℝ) / (K : ℝ)) := by
            rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
    have h2 : (3 : ℝ) ^ (-((g : ℝ) - (h : ℝ))) ≤ (3 : ℝ) ^ (1 - (L : ℝ) / 6) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h3 : (3 : ℝ) ^ (1 - (L : ℝ) / 6) = 3 * (3 : ℝ) ^ (-(L : ℝ) / 6) := by
      rw [show (1 : ℝ) - (L : ℝ) / 6 = 1 + (-(L : ℝ) / 6) by ring,
        Real.rpow_add (by norm_num), Real.rpow_one]
    linarith
  calc (D : ℝ) / (2 : ℝ) ^ S
      < 4 * (K : ℝ) * (2 : ℝ) ^ M_plus * (2 : ℝ) ^ (-(((g : ℝ) - (h : ℝ)) * (S : ℝ) / (K : ℝ))) := hD_div_lt
    _ ≤ 4 * (K : ℝ) * (2 : ℝ) ^ M_plus * (3 * (3 : ℝ) ^ (-(L : ℝ) / 6)) :=
        mul_le_mul_of_nonneg_left hpow_3 (by positivity)
    _ = 12 * (K : ℝ) * (2 : ℝ) ^ M_plus * (3 : ℝ) ^ (-(L : ℝ) / 6) := by ring

/-- **Pillar 2, Theorem 5 (`theorem_universal_single_clean_arc_cycle_wall`).**
Universal Single-Clean-Arc `L / 6` Exponential Cycle Wall (Coprime AND Non-Coprime!):
For ANY primitive positive `3x + 1` cycle word `w : Fin K → ℕ` (`K ≥ 12`, `∀ j, 1 ≤ w j`,
`S = prefSum w K`, `3^K < 2^S`, `(2^S - 3^K) ∣ Q_carry 3 K w`, `∀ h ∈ [1, K), rotWord h w ≠ w`)
matching `sturmWord K S` letter-for-letter on ANY single contiguous cyclic arc
`E = {(a + i) % K | i < L}` of length `12 ≤ L ≤ K`, with one-sided upper prefix deviation `M_+ ≥ 0`:
`1 - Real.exp (-((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3)) < 12 * (K : ℝ) * (2 : ℝ) ^ M_+ * (3 : ℝ) ^ (-(L : ℝ) / 6)`! -/
theorem theorem_universal_single_clean_arc_cycle_wall
    (K a L : ℕ) (w : Fin K → ℕ) (M_plus : ℝ)
    (hK : 12 ≤ K) (hL_lo : 12 ≤ L) (hL_hi : L ≤ K)
    (hw_pos : ∀ j : Fin K, 1 ≤ w j)
    (h3lt2 : 3 ^ K < 2 ^ prefSum w K)
    (hdvd : (2 ^ prefSum w K - 3 ^ K) ∣ Q_carry 3 K w)
    (hprim : ∀ h : ℕ, 1 ≤ h → h < K → rotWord h w ≠ w)
    (hmatch : ∀ i < L, w ⟨(a + i) % K, Nat.mod_lt _ (by omega)⟩ =
      sturmWord K (prefSum w K) ⟨(a + i) % K, Nat.mod_lt _ (by omega)⟩)
    (hM_nn : 0 ≤ M_plus)
    (hdev : ∀ (j : Fin K) (i : ℕ), i < L →
      prefDev w (prefSum w K) j.val - prefDev w (prefSum w K) ((a + i) % K) ≤ M_plus) :
    1 - Real.exp (-((prefSum w K : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3)) <
      12 * (K : ℝ) * (2 : ℝ) ^ M_plus * (3 : ℝ) ^ (-(L : ℝ) / 6) := by
  set S := prefSum w K
  have hlhs_eq : 1 - Real.exp (-((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3)) =
      ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S := by
    have harg : -((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) = Real.log ((3 : ℝ) ^ K / (2 : ℝ) ^ S) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]; ring
    rw [harg, Real.exp_log (by positivity), Nat.cast_sub (le_of_lt h3lt2)]
    push_cast; field_simp [(by positivity : (2 : ℝ) ^ S ≠ 0)]
  rw [hlhs_eq]
  by_cases hbig : 2 ≤ Nat.gcd K S ∧ 6 * (K / Nat.gcd K S) ≤ 5 * L
  · exact noncoprime_large_arc_wall_w271 K a L w M_plus hK hL_lo hL_hi hw_pos h3lt2 hdvd hprim
      hmatch hM_nn hdev hbig.1 hbig.2
  · have h5L : 5 * L < 6 * (K / Nat.gcd K S) := by
      by_cases hg1 : Nat.gcd K S = 1
      · rw [hg1, Nat.div_one]; omega
      · have hgpos : 0 < Nat.gcd K S := Nat.gcd_pos_of_pos_left S (by omega)
        have hg2 : 2 ≤ Nat.gcd K S := by omega
        by_contra hle; exact hbig ⟨hg2, by omega⟩
    exact cf_shift_clean_arc_wall_w271 K a L w M_plus hK hL_lo hL_hi hw_pos h3lt2 hdvd hprim
      hmatch hM_nn hdev h5L

/-! ### Part 2C: Immediate Near-Minimum Sturmian Arc Prohibition Corollary -/

/-- **Pillar 2, Corollary 6 (`corollary_near_minimum_sturmian_arc_prohibition`).**
Combining `theorem_universal_single_clean_arc_cycle_wall` with `two_log_power_bound_fortysix_fifths`:
NO primitive positive `3x + 1` cycle word `w : Fin K → ℕ` (`K ≥ 12`) can match `sturmWord K S` on
ANY single contiguous arc `E` of length `L > 4 * M_+ + 62 * (Real.log K / Real.log 3) + 2500`!
(In particular, near `x_min` with `M_+ = 0`: `L ≤ 62 * log_3 K + 2500`!) -/
theorem corollary_near_minimum_sturmian_arc_prohibition
    (K a L : ℕ) (w : Fin K → ℕ) (M_plus : ℝ)
    (hK : 12 ≤ K) (hL_lo : 12 ≤ L) (hL_hi : L ≤ K)
    (hw_pos : ∀ j : Fin K, 1 ≤ w j)
    (h3lt2 : 3 ^ K < 2 ^ prefSum w K)
    (hdvd : (2 ^ prefSum w K - 3 ^ K) ∣ Q_carry 3 K w)
    (hprim : ∀ h : ℕ, 1 ≤ h → h < K → rotWord h w ≠ w)
    (hmatch : ∀ i < L, w ⟨(a + i) % K, Nat.mod_lt _ (by omega)⟩ =
      sturmWord K (prefSum w K) ⟨(a + i) % K, Nat.mod_lt _ (by omega)⟩)
    (hM_nn : 0 ≤ M_plus)
    (hdev : ∀ (j : Fin K) (i : ℕ), i < L →
      prefDev w (prefSum w K) j.val - prefDev w (prefSum w K) ((a + i) % K) ≤ M_plus) :
    (L : ℝ) ≤ 4 * M_plus + 62 * (Real.log (K : ℝ) / Real.log 3) + 2500 := by
  set S := prefSum w K
  set Λ : ℝ := (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hΛ_pos : 0 < Λ := by
    have h1 := Real.log_lt_log (by positivity) (by exact_mod_cast h3lt2 : (3 : ℝ) ^ K < (2 : ℝ) ^ S)
    rw [Real.log_pow, Real.log_pow] at h1; dsimp [Λ]; linarith
  have hwall := theorem_universal_single_clean_arc_cycle_wall K a L w M_plus hK hL_lo hL_hi
    hw_pos h3lt2 hdvd hprim hmatch hM_nn hdev
  have h2log := Collatz.Theory.RhinWuTwoLogAndHermitePade.two_log_power_bound_fortysix_fifths S K (by omega)
  rw [abs_of_pos hΛ_pos] at h2log
  have h1mexp_ge : 1 / (2 * (10 : ℝ) ^ 176 * (K : ℝ) ^ ((46 : ℝ) / 5)) ≤ 1 - Real.exp (-Λ) := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
    have hKpow1 : (1 : ℝ) ≤ (K : ℝ) ^ ((46 : ℝ) / 5) := Real.one_le_rpow hK1 (by norm_num)
    by_cases hΛ1 : 1 ≤ Λ
    · have hexp_le : Real.exp (-Λ) ≤ 1 / 2 := by
        calc Real.exp (-Λ) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
          _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
          _ = 1 / 2 := by norm_num
      have hsmall : 1 / (2 * (10 : ℝ) ^ 176 * (K : ℝ) ^ ((46 : ℝ) / 5)) ≤ 1 / 2 := by
        refine one_div_le_one_div_of_le (by norm_num) ?_
        have h10 : (1 : ℝ) ≤ (10 : ℝ) ^ 176 := by norm_num
        nlinarith
      linarith
    · push Not at hΛ1
      have hexp_ge : 1 + Λ ≤ Real.exp Λ := by linarith [Real.add_one_le_exp Λ]
      have hinv : Real.exp (-Λ) ≤ 1 / (1 + Λ) := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by linarith) hexp_ge
      have hfrac : 1 - 1 / (1 + Λ) ≥ Λ / 2 := by
        rw [ge_iff_le, show 1 - 1 / (1 + Λ) = Λ / (1 + Λ) by field_simp [(by linarith : 1 + Λ ≠ 0)]; ring]
        exact div_le_div_of_nonneg_left hΛ_pos.le (by linarith) (by linarith)
      have hhalf : 1 / (2 * (10 : ℝ) ^ 176 * (K : ℝ) ^ ((46 : ℝ) / 5)) ≤ Λ / 2 := by
        have : 1 / (2 * (10 : ℝ) ^ 176 * (K : ℝ) ^ ((46 : ℝ) / 5)) =
            (1 / ((10 : ℝ) ^ 176 * (K : ℝ) ^ ((46 : ℝ) / 5))) / 2 := by ring
        rw [this]; linarith
      linarith
  have h3pow_lt : (3 : ℝ) ^ ((L : ℝ) / 6) <
      24 * (10 : ℝ) ^ 176 * (K : ℝ) ^ ((51 : ℝ) / 5) * (2 : ℝ) ^ M_plus := by
    have hlt := lt_of_le_of_lt h1mexp_ge hwall
    rw [show -(L : ℝ) / 6 = -((L : ℝ) / 6) by ring, Real.rpow_neg (by norm_num), ← div_eq_mul_inv] at hlt
    have hmul := (div_lt_div_iff₀ (by positivity) (by positivity)).mp hlt
    have hK_comb : (K : ℝ) * (K : ℝ) ^ ((46 : ℝ) / 5) = (K : ℝ) ^ ((51 : ℝ) / 5) := by
      have h1 : (K : ℝ) ^ (1 : ℝ) * (K : ℝ) ^ ((46 : ℝ) / 5) = (K : ℝ) ^ ((51 : ℝ) / 5) := by
        rw [← Real.rpow_add hK_pos]; congr 1; norm_num
      rwa [Real.rpow_one] at h1
    have hrew : 12 * (K : ℝ) * (2 : ℝ) ^ M_plus * (2 * (10 : ℝ) ^ 176 * (K : ℝ) ^ ((46 : ℝ) / 5)) =
        24 * (10 : ℝ) ^ 176 * ((K : ℝ) * (K : ℝ) ^ ((46 : ℝ) / 5)) * (2 : ℝ) ^ M_plus := by ring
    rw [one_mul, hrew, hK_comb] at hmul; exact hmul
  have hlog_lt := Real.log_lt_log (by positivity) h3pow_lt
  rw [Real.log_rpow (by norm_num),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_rpow hK_pos, Real.log_rpow (by norm_num)] at hlog_lt
  have hlog3_gt_32log2 : (3 / 2 : ℝ) * Real.log 2 < Real.log 3 := by
    have h1 : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ) := by norm_num
    have h2 := Real.log_lt_log (by positivity) h1
    rw [Real.log_pow, Real.log_pow] at h2; push_cast at h2; linarith
  have hlog3_gt1039 : (1039 / 1000 : ℝ) < Real.log 3 := by linarith [Real.log_two_gt_d9]
  have hlog3_pos : 0 < Real.log 3 := by linarith
  have hlog10_lt : Real.log 10 < 24 / 10 := by
    have h1 : (10 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (10 : ℕ) := by norm_num
    have h2 := Real.log_lt_log (by positivity) h1
    rw [Real.log_pow, Real.log_pow] at h2; push_cast at h2; linarith [Real.log_two_lt_d9]
  have hlog24_lt : Real.log 24 < 4 := by
    have h1 : (24 : ℝ) < (2 : ℝ) ^ (5 : ℕ) := by norm_num
    have h2 := Real.log_lt_log (by norm_num) h1
    rw [Real.log_pow] at h2; push_cast at h2; linarith [Real.log_two_lt_d9]
  have hlogK_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
  have h1 : (L : ℝ) / 6 * Real.log 3 <
      (4 * M_plus + 62 * (Real.log (K : ℝ) / Real.log 3) + 2500) / 6 * Real.log 3 := by
    have hrew : (4 * M_plus + 62 * (Real.log (K : ℝ) / Real.log 3) + 2500) / 6 * Real.log 3 =
        (2 / 3 : ℝ) * M_plus * Real.log 3 + (31 / 3 : ℝ) * Real.log (K : ℝ) + (1250 / 3 : ℝ) * Real.log 3 := by
      field_simp [hlog3_pos.ne']; ring
    rw [hrew]
    have hM_term : M_plus * Real.log 2 ≤ (2 / 3 : ℝ) * M_plus * Real.log 3 := by nlinarith
    have hK_term : (51 / 5 : ℝ) * Real.log (K : ℝ) ≤ (31 / 3 : ℝ) * Real.log (K : ℝ) := by nlinarith
    have hC_term : Real.log 24 + ((176 : ℕ) : ℝ) * Real.log 10 < (1250 / 3 : ℝ) * Real.log 3 := by
      push_cast; linarith
    linarith
  nlinarith

end Pillar2CleanArcCycleWall

section Pillar3HeisenbergSpineSOL

open scoped BigOperators
open Classical
open Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN
open Collatz.Wave270

/-! ============================================================================================
## PILLAR 3 — DISCRETE-HEISENBERG SPINE CONTRACTION, `(H-Var_α)` REDUCTION,
## AND DETERMINISTIC `φ_*` ANTI-PEAK REFUTATION FOR TRUE-`G_∞` `SOL`
============================================================================================ -/

/-- Normalized spine density `g_k(φ) = f_k(φ) / 2^k ∈ [0, 1]`. -/
noncomputable def solNormG (k : ℕ) (φ : ℝ) : ℝ :=
  solDensity k φ / (2 : ℝ) ^ k

/-- Spectral mean `μ_k(φ) = ∑_s s |v_s^{(k)}(φ)|² / f_k(φ)`. -/
noncomputable def solMean (k : ℕ) (φ : ℝ) : ℝ :=
  if solDensity k φ = 0 then 0
  else (∑ s : Fin (k + 1), (s.val : ℝ) * Complex.normSq (solVec k φ s)) / solDensity k φ

/-- Spectral variance `V_k(φ) = ∑_s (s - μ_k(φ))² |v_s^{(k)}(φ)|² / f_k(φ)`. -/
noncomputable def solVar (k : ℕ) (φ : ℝ) : ℝ :=
  if solDensity k φ = 0 then 0
  else (∑ s : Fin (k + 1), ((s.val : ℝ) - solMean k φ) ^ 2 * Complex.normSq (solVec k φ s)) /
    solDensity k φ

/-- Fractional-moment 1-step contraction factor `ψ_α(r) = ((1 + r)^(1 + α) + (1 - r)^(1 + α)) / 2^(1 + α)`. -/
noncomputable def solPsiFrac (α r : ℝ) : ℝ :=
  ((1 + r) ^ (1 + α) + (1 - r) ^ (1 + α)) / (2 : ℝ) ^ (1 + α)

/-- Exact finite `2^N`-grid size-biased spine expectation `E_{j ∈ Fin (2^N)}[f_k(j/2^N) * F(j/2^N)]`. -/
noncomputable def solSpineExpect (N k : ℕ) (F : ℝ → ℝ) : ℝ :=
  (1 / (2 ^ N : ℝ)) *
    ∑ j : Fin (2 ^ N), solDensity k ((j.val : ℝ) / (2 ^ N : ℝ)) * F ((j.val : ℝ) / (2 ^ N : ℝ))

/-- Exact `3^s`-phase cosine sum `Y_{S_max}(φ) = ∑_{s < S_max} cos(2π 3^s φ)`. -/
noncomputable def solY (S_max : ℕ) (φ : ℝ) : ℝ :=
  ∑ s ∈ Finset.range S_max, Real.cos (2 * Real.pi * (3 : ℝ) ^ s * φ)

private lemma solDensity_nonneg_w271 (k : ℕ) (φ : ℝ) : 0 ≤ solDensity k φ :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private lemma solVar_nonneg_w271 (k : ℕ) (φ : ℝ) : 0 ≤ solVar k φ := by
  unfold solVar
  split_ifs
  · exact le_rfl
  · exact div_nonneg (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)) (solDensity_nonneg_w271 k φ)

private lemma solNormG_nonneg_w271 (k : ℕ) (φ : ℝ) : 0 ≤ solNormG k φ :=
  div_nonneg (solDensity_nonneg_w271 k φ) (by positivity)

private lemma eTorusW270_zero_w271 : eTorusW270 0 = 1 := by
  unfold eTorusW270; simp

private lemma eTorusW270_add_w271 (x y : ℝ) : eTorusW270 (x + y) = eTorusW270 x * eTorusW270 y := by
  unfold eTorusW270; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma norm_eTorusW270_w271 (x : ℝ) : ‖eTorusW270 x‖ = 1 := by
  unfold eTorusW270
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma choose_vandermonde_w271 (a b n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), Nat.choose a s * Nat.choose b (n - s) = Nat.choose (a + b) n := by
  induction a generalizing n with
  | zero =>
    rw [zero_add, Finset.sum_range_succ']
    have hzero : ∑ s ∈ Finset.range n, Nat.choose 0 (s + 1) * Nat.choose b (n - (s + 1)) = 0 :=
      Finset.sum_eq_zero fun s _ => by simp
    rw [hzero, zero_add, Nat.choose_zero_right, Nat.sub_zero, one_mul]
  | succ a ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [show a + 1 + b = (a + b) + 1 by omega, Nat.choose_succ_succ, ← ih n, ← ih (n + 1)]
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero]
      have hterm : ∀ s ∈ Finset.range (n + 1),
          Nat.choose (a + 1) (s + 1) * Nat.choose b (n + 1 - (s + 1)) =
          Nat.choose a s * Nat.choose b (n - s) + Nat.choose a (s + 1) * Nat.choose b (n - s) := by
        intro s _
        rw [Nat.choose_succ_succ, Nat.add_sub_add_right, add_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hshift : (∑ s ∈ Finset.range (n + 1), Nat.choose a (s + 1) * Nat.choose b (n - s)) +
          Nat.choose b (n + 1) =
          ∑ s ∈ Finset.range (n + 1 + 1), Nat.choose a s * Nat.choose b (n + 1 - s) := by
        symm
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, Nat.add_sub_add_right]
      omega

private lemma mul_choose_succ_w271 (n k : ℕ) :
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ (n + 1) (k + 1), mul_add, ih (k + 1)]
      have h2 := ih k
      have hstep : (k + 2) * Nat.choose (n + 1) (k + 1) =
          (k + 1) * Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 1) := by ring
      rw [hstep, h2, Nat.choose_succ_succ n k]
      ring

private lemma solVec_zero_w271 (k : ℕ) (s : Fin (k + 1)) :
    solVec k 0 s = (((Nat.choose k s.val : ℝ) / (Real.sqrt 2) ^ k : ℝ) : ℂ) := by
  induction k with
  | zero =>
    simp [solVec]
  | succ k ih =>
    simp only [solVec, solStepU, mul_zero]
    have hsqrt2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hpow : (Real.sqrt 2 : ℝ) ^ (k + 1) = Real.sqrt 2 * (Real.sqrt 2) ^ k := pow_succ' _ _
    by_cases h0 : s.val = 0
    · have hlt : s.val < k + 1 := by omega
      simp only [hlt, ↓reduceDIte, show ¬ (0 < s.val) by omega, add_zero]
      rw [ih ⟨s.val, hlt⟩, ← Complex.ofReal_mul]
      congr 1
      simp only [h0, Nat.choose_zero_right, Nat.cast_one, hpow]
      field_simp [hsqrt2]
    · have h0_pos : 0 < s.val := Nat.pos_of_ne_zero h0
      by_cases hlast : s.val = k + 1
      · have hnlt : ¬ (s.val < k + 1) := by omega
        simp only [hnlt, ↓reduceDIte, h0_pos, zero_add, eTorusW270_zero_w271, one_mul]
        rw [ih ⟨s.val - 1, by omega⟩, ← Complex.ofReal_mul]
        congr 1
        have hch1 : Nat.choose k (s.val - 1) = 1 := by rw [hlast]; simp
        have hch2 : Nat.choose (k + 1) s.val = 1 := by rw [hlast]; simp
        rw [hch1, hch2, Nat.cast_one, hpow]
        field_simp [hsqrt2]
      · have hlt : s.val < k + 1 := by omega
        simp only [hlt, h0_pos, ↓reduceDIte, eTorusW270_zero_w271, one_mul]
        rw [ih ⟨s.val, hlt⟩, ih ⟨s.val - 1, by omega⟩, ← Complex.ofReal_add, ← Complex.ofReal_mul]
        congr 1
        have hch : Nat.choose (k + 1) s.val = Nat.choose k (s.val - 1) + Nat.choose k s.val := by
          obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero h0
          rw [ht, Nat.succ_sub_one, Nat.choose_succ_succ]
        have hchR : (Nat.choose (k + 1) s.val : ℝ) =
            (Nat.choose k (s.val - 1) : ℝ) + (Nat.choose k s.val : ℝ) := by exact_mod_cast hch
        rw [hchR, hpow]
        field_simp [hsqrt2]; ring

private lemma normSq_solVec_zero_w271 (k : ℕ) (s : Fin (k + 1)) :
    Complex.normSq (solVec k 0 s) = (Nat.choose k s.val : ℝ) ^ 2 / (2 : ℝ) ^ k := by
  rw [solVec_zero_w271, Complex.normSq_ofReal, ← sq, div_pow, ← pow_mul, mul_comm k 2, pow_mul,
    Real.sq_sqrt (by norm_num)]

private lemma sum_choose_sq_w271 (k : ℕ) :
    ∑ s : Fin (k + 1), (Nat.choose k s.val : ℝ) ^ 2 = (Nat.choose (2 * k) k : ℝ) := by
  have hnat : ∑ s ∈ Finset.range (k + 1), (Nat.choose k s) ^ 2 = Nat.choose (2 * k) k := by
    have h1 := choose_vandermonde_w271 k k k
    have h2 : ∑ s ∈ Finset.range (k + 1), Nat.choose k s * Nat.choose k (k - s) =
        ∑ s ∈ Finset.range (k + 1), (Nat.choose k s) ^ 2 := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)), sq]
    rw [h2, ← two_mul] at h1
    exact h1
  rw [Fin.sum_univ_eq_sum_range (fun s => (Nat.choose k s : ℝ) ^ 2)]
  exact_mod_cast hnat

private lemma solDensity_zero_w271 (k : ℕ) :
    solDensity k 0 = (Nat.choose (2 * k) k : ℝ) / (2 : ℝ) ^ k := by
  unfold solDensity
  simp_rw [normSq_solVec_zero_w271, ← Finset.sum_div, sum_choose_sq_w271]

private lemma solVar_zero_exact_w271 (k : ℕ) (hk : 1 ≤ k) :
    solVar k 0 = (k : ℝ) ^ 2 / (4 * (2 * (k : ℝ) - 1)) := by
  have hch_pos : (0 : ℝ) < (Nat.choose (2 * k) k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hf0 : solDensity k 0 ≠ 0 := by
    rw [solDensity_zero_w271]; positivity
  -- Step 1: `∑ s * C(k, s)^2 = (k / 2) * C(2k, k)` by `s ↦ k - s` symmetry.
  have hmean_sum : ∑ s : Fin (k + 1), (s.val : ℝ) * (Nat.choose k s.val : ℝ) ^ 2 =
      ((k : ℝ) / 2) * (Nat.choose (2 * k) k : ℝ) := by
    have hrev : ∑ s : Fin (k + 1), (s.val : ℝ) * (Nat.choose k s.val : ℝ) ^ 2 =
        ∑ s : Fin (k + 1), ((k : ℝ) - (s.val : ℝ)) * (Nat.choose k s.val : ℝ) ^ 2 := by
      refine Fintype.sum_equiv Fin.revPerm _ _ fun s => ?_
      simp only [Fin.revPerm_apply, Fin.val_rev]
      have hsub : k + 1 - (s.val + 1) = k - s.val := by omega
      rw [hsub, Nat.choose_symm (by omega : s.val ≤ k), Nat.cast_sub (by omega : s.val ≤ k)]
      ring
    have hadd : 2 * ∑ s : Fin (k + 1), (s.val : ℝ) * (Nat.choose k s.val : ℝ) ^ 2 =
        (k : ℝ) * ∑ s : Fin (k + 1), (Nat.choose k s.val : ℝ) ^ 2 := by
      calc 2 * ∑ s : Fin (k + 1), (s.val : ℝ) * (Nat.choose k s.val : ℝ) ^ 2
          = (∑ s : Fin (k + 1), (s.val : ℝ) * (Nat.choose k s.val : ℝ) ^ 2) +
            (∑ s : Fin (k + 1), ((k : ℝ) - (s.val : ℝ)) * (Nat.choose k s.val : ℝ) ^ 2) := by
              rw [two_mul]; exact congrArg (_ + ·) hrev
        _ = ∑ s : Fin (k + 1), (k : ℝ) * (Nat.choose k s.val : ℝ) ^ 2 := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun s _ => by ring
        _ = (k : ℝ) * ∑ s : Fin (k + 1), (Nat.choose k s.val : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
    rw [sum_choose_sq_w271] at hadd
    linarith
  have hmean : solMean k 0 = (k : ℝ) / 2 := by
    unfold solMean; rw [ite_eq_right hf0, solDensity_zero_w271]
    simp_rw [normSq_solVec_zero_w271, ← mul_div_assoc, ← Finset.sum_div, hmean_sum]
    have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [h2ne, hch_pos.ne']
  -- Step 2: `∑ s^2 * C(k, s)^2 = k^2 * C(2(k-1), k-1)`.
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hsq_sum : ∑ s : Fin (m + 2), ((s.val : ℝ) ^ 2 * (Nat.choose (m + 1) s.val : ℝ) ^ 2) =
      ((m + 1 : ℝ) ^ 2) * (Nat.choose (2 * m) m : ℝ) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_add,
      Fin.val_succ]
    have hterm : ∀ j : Fin (m + 1),
        ((j.val + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose (m + 1) (j.val + 1) : ℝ) ^ 2 =
        ((m + 1 : ℝ) ^ 2) * (Nat.choose m j.val : ℝ) ^ 2 := by
      intro j
      have hid := mul_choose_succ_w271 m j.val
      have hidR : ((j.val + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (j.val + 1) : ℝ) =
          (m + 1 : ℝ) * (Nat.choose m j.val : ℝ) := by exact_mod_cast hid
      calc ((j.val + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose (m + 1) (j.val + 1) : ℝ) ^ 2
          = (((j.val + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (j.val + 1) : ℝ)) ^ 2 := by ring
        _ = ((m + 1 : ℝ) * (Nat.choose m j.val : ℝ)) ^ 2 := by rw [hidR]
        _ = ((m + 1 : ℝ) ^ 2) * (Nat.choose m j.val : ℝ) ^ 2 := by ring
    simp_rw [hterm, ← Finset.mul_sum, sum_choose_sq_w271]
  -- Step 3: `(m + 1) * C(2m + 2, m + 1) = 2 * (2m + 1) * C(2m, m)`.
  have hcentral : ((m + 1 : ℝ)) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) =
      2 * (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) := by
    have hnat : (m + 1) * Nat.choose (2 * m + 2) (m + 1) = 2 * (2 * m + 1) * Nat.choose (2 * m) m := by
      have h1 := mul_choose_succ_w271 (2 * m + 1) m
      have h2 := mul_choose_succ_w271 (2 * m) m
      have h3 : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
        have hs := Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)
        have hsub : 2 * m + 1 - (m + 1) = m := by omega
        rw [hsub] at hs; exact hs.symm
      rw [← h3] at h1
      have h6 : (m + 1) * ((m + 1) * Nat.choose (2 * m + 2) (m + 1)) =
          (m + 1) * (2 * (2 * m + 1) * Nat.choose (2 * m) m) := by
        calc (m + 1) * ((m + 1) * Nat.choose (2 * m + 2) (m + 1))
            = (2 * m + 2) * ((m + 1) * Nat.choose (2 * m + 1) (m + 1)) := by rw [h1]; ring
          _ = (2 * m + 2) * ((2 * m + 1) * Nat.choose (2 * m) m) := by rw [h2]
          _ = (m + 1) * (2 * (2 * m + 1) * Nat.choose (2 * m) m) := by ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) h6
    have hnat' : (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) = 2 * (2 * m + 1) * Nat.choose (2 * m) m := by
      simpa [mul_add] using hnat
    exact_mod_cast hnat'
  -- Step 4: Expand `solVar (m + 1) 0`.
  unfold solVar
  rw [ite_eq_right hf0, hmean, solDensity_zero_w271]
  simp_rw [normSq_solVec_zero_w271, ← mul_div_assoc, ← Finset.sum_div]
  have h2ne : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
  have hden_ne : (4 * (2 * ((m + 1 : ℕ) : ℝ) - 1)) ≠ 0 := by push_cast; linarith
  have hexp : ∑ s : Fin (m + 2),
      ((s.val : ℝ) - ((m + 1 : ℕ) : ℝ) / 2) ^ 2 * (Nat.choose (m + 1) s.val : ℝ) ^ 2 =
      ((m + 1 : ℝ) ^ 2) * (Nat.choose (2 * m) m : ℝ) -
        ((m + 1 : ℝ) ^ 2 / 4) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) := by
    have hsplit : ∀ s : Fin (m + 2),
        ((s.val : ℝ) - ((m + 1 : ℕ) : ℝ) / 2) ^ 2 * (Nat.choose (m + 1) s.val : ℝ) ^ 2 =
        (s.val : ℝ) ^ 2 * (Nat.choose (m + 1) s.val : ℝ) ^ 2 -
        ((m + 1 : ℕ) : ℝ) * ((s.val : ℝ) * (Nat.choose (m + 1) s.val : ℝ) ^ 2) +
        (((m + 1 : ℕ) : ℝ) / 2) ^ 2 * (Nat.choose (m + 1) s.val : ℝ) ^ 2 := fun s => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsq_sum, hmean_sum, sum_choose_sq_w271]
    push_cast; ring
  rw [hexp, div_div_div_cancel_right₀ h2ne, div_eq_div_iff hch_pos.ne' hden_ne]
  push_cast
  linear_combination ((m : ℝ) + 1) ^ 2 * (-2 * hcentral)

/-- **Pillar 3, Theorem 7 (`theorem_sol_discrete_heisenberg_spine_lower_bound`).**
1. Exact Discrete-Heisenberg uncertainty lower bound: for EVERY `k : ℕ` and `φ : ℝ`,
   `1 - |solDriftR k (2 * φ)| ≥ 1 / (8 * solVar k (2 * φ) + 2)`.
2. Exact rational variance identity at the coherent peak `φ = 0`: for EVERY `k ≥ 1`,
   `solVar k 0 = (k : ℝ)^2 / (4 * (2 * (k : ℝ) - 1))`. -/
theorem theorem_sol_discrete_heisenberg_spine_lower_bound :
    (∀ (k : ℕ) (φ : ℝ),
      1 - |solDriftR k (2 * φ)| ≥ 1 / (8 * solVar k (2 * φ) + 2)) ∧
    (∀ k : ℕ, 1 ≤ k → solVar k 0 = (k : ℝ) ^ 2 / (4 * (2 * (k : ℝ) - 1))) := by
  refine ⟨?_, solVar_zero_exact_w271⟩
  intro k φ
  set ψ : ℝ := 2 * φ
  by_cases hf0 : solDensity k ψ = 0
  · have hr0 : solDriftR k ψ = 0 := by unfold solDriftR; simp [hf0]
    have hv0 : solVar k ψ = 0 := by unfold solVar; simp [hf0]
    rw [hr0, hv0]; norm_num
  · have hf_pos : 0 < solDensity k ψ :=
      lt_of_le_of_ne (solDensity_nonneg_w271 k ψ) (Ne.symm hf0)
    have hV_nn : 0 ≤ solVar k ψ := solVar_nonneg_w271 k ψ
    let a : Fin (k + 1) → ℝ := fun s => ‖solVec k ψ s‖ / Real.sqrt (solDensity k ψ)
    let aExt : Fin (k + 3) → ℝ := fun j =>
      if h1 : 0 < j.val then
        if h2 : j.val - 1 < k + 1 then a ⟨j.val - 1, h2⟩ else 0
      else 0
    have ha_sq : ∀ s : Fin (k + 1), a s ^ 2 = Complex.normSq (solVec k ψ s) / solDensity k ψ := by
      intro s
      dsimp only [a]
      rw [div_pow, Real.sq_sqrt hf_pos.le, Complex.normSq_eq_norm_sq]
    have ha_sum1 : ∑ s : Fin (k + 1), a s ^ 2 = 1 := by
      simp_rw [ha_sq, ← Finset.sum_div]
      exact div_self hf_pos.ne'
    have ha_mean : ∑ s : Fin (k + 1), (s.val : ℝ) * a s ^ 2 = solMean k ψ := by
      unfold solMean; rw [ite_eq_right hf0]
      simp_rw [ha_sq, ← mul_div_assoc, ← Finset.sum_div]
    have ha_var : ∑ s : Fin (k + 1), ((s.val : ℝ) - solMean k ψ) ^ 2 * a s ^ 2 = solVar k ψ := by
      unfold solVar; rw [ite_eq_right hf0]
      simp_rw [ha_sq, ← mul_div_assoc, ← Finset.sum_div]
    have hr_le : |solDriftR k ψ| ≤ ∑ s : Fin k, a ⟨s.val + 1, by omega⟩ * a ⟨s.val, by omega⟩ := by
      unfold solDriftR; rw [ite_eq_right hf0, abs_div, abs_of_pos hf_pos]
      have hnum : |∑ s : Fin k,
          (star (solVec k ψ ⟨s.val + 1, by omega⟩) *
            (eTorusW270 (-((3 : ℝ) ^ s.val) * (ψ / 2)) * solVec k ψ ⟨s.val, by omega⟩)).re| ≤
          ∑ s : Fin k, ‖solVec k ψ ⟨s.val + 1, by omega⟩‖ * ‖solVec k ψ ⟨s.val, by omega⟩‖ := by
        calc _ ≤ ∑ s : Fin k,
              |(star (solVec k ψ ⟨s.val + 1, by omega⟩) *
                (eTorusW270 (-((3 : ℝ) ^ s.val) * (ψ / 2)) * solVec k ψ ⟨s.val, by omega⟩)).re| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s : Fin k,
              ‖star (solVec k ψ ⟨s.val + 1, by omega⟩) *
                (eTorusW270 (-((3 : ℝ) ^ s.val) * (ψ / 2)) * solVec k ψ ⟨s.val, by omega⟩)‖ :=
              Finset.sum_le_sum fun s _ => Complex.abs_re_le_norm _
          _ = ∑ s : Fin k, ‖solVec k ψ ⟨s.val + 1, by omega⟩‖ * ‖solVec k ψ ⟨s.val, by omega⟩‖ := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [norm_mul, norm_mul, norm_star, norm_eTorusW270_w271, one_mul]
      calc _ ≤ (∑ s : Fin k, ‖solVec k ψ ⟨s.val + 1, by omega⟩‖ * ‖solVec k ψ ⟨s.val, by omega⟩‖) /
            solDensity k ψ := div_le_div_of_nonneg_right hnum hf_pos.le
        _ = ∑ s : Fin k, a ⟨s.val + 1, by omega⟩ * a ⟨s.val, by omega⟩ := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun s _ => ?_
            dsimp only [a]
            rw [div_mul_div_comm, Real.mul_self_sqrt hf_pos.le]
    set E_diff : ℝ := ∑ j : Fin (k + 2), (aExt ⟨j.val + 1, by omega⟩ - aExt ⟨j.val, by omega⟩) ^ 2
    have hE_eq : E_diff = 2 - 2 * ∑ s : Fin k, a ⟨s.val + 1, by omega⟩ * a ⟨s.val, by omega⟩ := by
      have haExt0 : aExt ⟨0, by omega⟩ = 0 := by dsimp [aExt]
      have haExtL : aExt ⟨k + 2, by omega⟩ = 0 := by dsimp [aExt]; simp
      have haExt_mid : ∀ s : Fin (k + 1), aExt ⟨s.val + 1, by omega⟩ = a s := by
        intro s; dsimp [aExt]; simp [s.isLt]
      have hsq1 : ∑ j : Fin (k + 2), aExt ⟨j.val + 1, by omega⟩ ^ 2 = 1 := by
        rw [Fin.sum_univ_castSucc]
        have hlast : aExt ⟨(Fin.last (k + 1)).val + 1, by omega⟩ = 0 := haExtL
        rw [hlast, zero_pow (by norm_num), add_zero]
        simpa [haExt_mid] using ha_sum1
      have hsq0 : ∑ j : Fin (k + 2), aExt ⟨j.val, by omega⟩ ^ 2 = 1 := by
        rw [Fin.sum_univ_succ]
        have hzero : aExt ⟨(0 : Fin (k + 2)).val, by omega⟩ = 0 := haExt0
        rw [hzero, zero_pow (by norm_num), zero_add]
        simpa [haExt_mid] using ha_sum1
      have hcross : ∑ j : Fin (k + 2), aExt ⟨j.val + 1, by omega⟩ * aExt ⟨j.val, by omega⟩ =
          ∑ s : Fin k, a ⟨s.val + 1, by omega⟩ * a ⟨s.val, by omega⟩ := by
        rw [Fin.sum_univ_succ]
        have h0 : aExt ⟨(0 : Fin (k + 2)).val, by omega⟩ = 0 := haExt0
        rw [h0, mul_zero, zero_add, Fin.sum_univ_castSucc]
        have hl : aExt ⟨(Fin.last k).succ.val + 1, by omega⟩ = 0 := haExtL
        rw [hl, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun s _ => ?_
        have h1 : aExt ⟨s.castSucc.succ.val + 1, by omega⟩ = a ⟨s.val + 1, by omega⟩ :=
          haExt_mid ⟨s.val + 1, by omega⟩
        have h2 : aExt ⟨s.castSucc.succ.val, by omega⟩ = a ⟨s.val, by omega⟩ :=
          haExt_mid ⟨s.val, by omega⟩
        rw [h1, h2]
      dsimp only [E_diff]
      have hexp : ∀ j : Fin (k + 2), (aExt ⟨j.val + 1, by omega⟩ - aExt ⟨j.val, by omega⟩) ^ 2 =
          aExt ⟨j.val + 1, by omega⟩ ^ 2 + aExt ⟨j.val, by omega⟩ ^ 2 -
          2 * (aExt ⟨j.val + 1, by omega⟩ * aExt ⟨j.val, by omega⟩) := fun _ => by ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsq1, hsq0, hcross]
      ring
    set μ : ℝ := solMean k ψ
    have hsbp : ∑ j : Fin (k + 2), ((j.val : ℝ) - 1 / 2 - μ) *
        (aExt ⟨j.val + 1, by omega⟩ ^ 2 - aExt ⟨j.val, by omega⟩ ^ 2) = -1 := by
      have haExt0 : aExt ⟨0, by omega⟩ = 0 := by dsimp [aExt]
      have haExtL : aExt ⟨k + 2, by omega⟩ = 0 := by dsimp [aExt]; simp
      have haExt_mid : ∀ s : Fin (k + 1), aExt ⟨s.val + 1, by omega⟩ = a s := by
        intro s; dsimp [aExt]; simp [s.isLt]
      have hsplit : ∑ j : Fin (k + 2), ((j.val : ℝ) - 1 / 2 - μ) *
          (aExt ⟨j.val + 1, by omega⟩ ^ 2 - aExt ⟨j.val, by omega⟩ ^ 2) =
          (∑ j : Fin (k + 2), ((j.val : ℝ) - 1 / 2 - μ) * aExt ⟨j.val + 1, by omega⟩ ^ 2) -
          (∑ j : Fin (k + 2), ((j.val : ℝ) - 1 / 2 - μ) * aExt ⟨j.val, by omega⟩ ^ 2) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hsplit]
      have h1 : ∑ j : Fin (k + 2), ((j.val : ℝ) - 1 / 2 - μ) * aExt ⟨j.val + 1, by omega⟩ ^ 2 =
          ∑ s : Fin (k + 1), ((s.val : ℝ) - 1 / 2 - μ) * a s ^ 2 := by
        rw [Fin.sum_univ_castSucc]
        have hl : aExt ⟨(Fin.last (k + 1)).val + 1, by omega⟩ = 0 := haExtL
        rw [hl, zero_pow (by norm_num), mul_zero, add_zero]
        refine Finset.sum_congr rfl fun s _ => by simp [haExt_mid s]
      have h2 : ∑ j : Fin (k + 2), ((j.val : ℝ) - 1 / 2 - μ) * aExt ⟨j.val, by omega⟩ ^ 2 =
          ∑ s : Fin (k + 1), ((s.val : ℝ) + 1 / 2 - μ) * a s ^ 2 := by
        rw [Fin.sum_univ_succ]
        have h0 : aExt ⟨(0 : Fin (k + 2)).val, by omega⟩ = 0 := haExt0
        rw [h0, zero_pow (by norm_num), mul_zero, zero_add]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hm : aExt ⟨s.succ.val, by omega⟩ = a s := haExt_mid s
        rw [hm]; simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
      rw [h1, h2, ← Finset.sum_sub_distrib]
      have hsub : ∀ s : Fin (k + 1),
          ((s.val : ℝ) - 1 / 2 - μ) * a s ^ 2 - ((s.val : ℝ) + 1 / 2 - μ) * a s ^ 2 = -(a s ^ 2) :=
        fun _ => by ring
      simp_rw [hsub, Finset.sum_neg_distrib, ha_sum1]
    set W_sum : ℝ := ∑ j : Fin (k + 2),
      (((j.val : ℝ) - 1 / 2 - μ) * (aExt ⟨j.val + 1, by omega⟩ + aExt ⟨j.val, by omega⟩)) ^ 2
    have hW_le : W_sum ≤ 4 * solVar k ψ + 1 := by
      have haExt0 : aExt ⟨0, by omega⟩ = 0 := by dsimp [aExt]
      have haExtL : aExt ⟨k + 2, by omega⟩ = 0 := by dsimp [aExt]; simp
      have haExt_mid : ∀ s : Fin (k + 1), aExt ⟨s.val + 1, by omega⟩ = a s := by
        intro s; dsimp [aExt]; simp [s.isLt]
      have hpw : ∀ j : Fin (k + 2),
          (((j.val : ℝ) - 1 / 2 - μ) * (aExt ⟨j.val + 1, by omega⟩ + aExt ⟨j.val, by omega⟩)) ^ 2 ≤
          2 * ((j.val : ℝ) - 1 / 2 - μ) ^ 2 * aExt ⟨j.val + 1, by omega⟩ ^ 2 +
          2 * ((j.val : ℝ) - 1 / 2 - μ) ^ 2 * aExt ⟨j.val, by omega⟩ ^ 2 := by
        intro j
        have hsq : (aExt ⟨j.val + 1, by omega⟩ + aExt ⟨j.val, by omega⟩) ^ 2 ≤
            2 * aExt ⟨j.val + 1, by omega⟩ ^ 2 + 2 * aExt ⟨j.val, by omega⟩ ^ 2 := by
          nlinarith [sq_nonneg (aExt ⟨j.val + 1, by omega⟩ - aExt ⟨j.val, by omega⟩)]
        nlinarith [sq_nonneg ((j.val : ℝ) - 1 / 2 - μ)]
      have h1 : ∑ j : Fin (k + 2), 2 * ((j.val : ℝ) - 1 / 2 - μ) ^ 2 * aExt ⟨j.val + 1, by omega⟩ ^ 2 =
          ∑ s : Fin (k + 1), 2 * ((s.val : ℝ) - 1 / 2 - μ) ^ 2 * a s ^ 2 := by
        rw [Fin.sum_univ_castSucc]
        have hl : aExt ⟨(Fin.last (k + 1)).val + 1, by omega⟩ = 0 := haExtL
        rw [hl, zero_pow (by norm_num), mul_zero, add_zero]
        refine Finset.sum_congr rfl fun s _ => by simp [haExt_mid s]
      have h2 : ∑ j : Fin (k + 2), 2 * ((j.val : ℝ) - 1 / 2 - μ) ^ 2 * aExt ⟨j.val, by omega⟩ ^ 2 =
          ∑ s : Fin (k + 1), 2 * ((s.val : ℝ) + 1 / 2 - μ) ^ 2 * a s ^ 2 := by
        rw [Fin.sum_univ_succ]
        have h0 : aExt ⟨(0 : Fin (k + 2)).val, by omega⟩ = 0 := haExt0
        rw [h0, zero_pow (by norm_num), mul_zero, zero_add]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hm : aExt ⟨s.succ.val, by omega⟩ = a s := haExt_mid s
        rw [hm]; simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
      calc W_sum ≤ ∑ j : Fin (k + 2),
            (2 * ((j.val : ℝ) - 1 / 2 - μ) ^ 2 * aExt ⟨j.val + 1, by omega⟩ ^ 2 +
             2 * ((j.val : ℝ) - 1 / 2 - μ) ^ 2 * aExt ⟨j.val, by omega⟩ ^ 2) :=
            Finset.sum_le_sum fun j _ => hpw j
        _ = (∑ s : Fin (k + 1), 2 * ((s.val : ℝ) - 1 / 2 - μ) ^ 2 * a s ^ 2) +
            (∑ s : Fin (k + 1), 2 * ((s.val : ℝ) + 1 / 2 - μ) ^ 2 * a s ^ 2) := by
            rw [Finset.sum_add_distrib, h1, h2]
        _ = ∑ s : Fin (k + 1), (4 * (((s.val : ℝ) - μ) ^ 2 * a s ^ 2) + a s ^ 2) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun s _ => by ring
        _ = 4 * solVar k ψ + 1 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ha_var, ha_sum1]
    have hcs : 1 ≤ E_diff * W_sum := by
      have hprod_eq : ∑ j : Fin (k + 2),
          (aExt ⟨j.val + 1, by omega⟩ - aExt ⟨j.val, by omega⟩) *
          (((j.val : ℝ) - 1 / 2 - μ) * (aExt ⟨j.val + 1, by omega⟩ + aExt ⟨j.val, by omega⟩)) = -1 := by
        rw [← hsbp]
        refine Finset.sum_congr rfl fun _ _ => by ring
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (k + 2)))
        (fun j => aExt ⟨j.val + 1, by omega⟩ - aExt ⟨j.val, by omega⟩)
        (fun j => ((j.val : ℝ) - 1 / 2 - μ) * (aExt ⟨j.val + 1, by omega⟩ + aExt ⟨j.val, by omega⟩))
      rw [hprod_eq] at hsq
      simpa only [neg_one_sq] using hsq
    have hE_nn : 0 ≤ E_diff := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hE_ge : 1 ≤ E_diff * (4 * solVar k ψ + 1) :=
      le_trans hcs (mul_le_mul_of_nonneg_left hW_le hE_nn)
    have h1mr : 1 - |solDriftR k ψ| ≥ E_diff / 2 := by linarith
    have hden_pos : 0 < 8 * solVar k ψ + 2 := by linarith
    rw [ge_iff_le, div_le_iff₀ hden_pos]
    nlinarith

/-! ### Path Expansion, Fixed-Weight Injectivity, Parseval Variance, & Deterministic Tail Bound -/

/-- Exact `(2, 3)` integer frequency of a binary path `w : Fin k → Bool` in `solVec k φ`. -/
def solWordFreq : (k : ℕ) → (Fin k → Bool) → ℕ
  | 0, _ => 0
  | k + 1, w =>
    let w_prev : Fin k → Bool := fun i => w i.castSucc
    if w (Fin.last k) = false then 2 * solWordFreq k w_prev
    else 2 * solWordFreq k w_prev + 3 ^ (countTrue w_prev)

private lemma solWordFreq_lt_three_pow (k : ℕ) (w : Fin k → Bool) :
    solWordFreq k w < 3 ^ k := by
  induction k with
  | zero => simp [solWordFreq]
  | succ k ih =>
    dsimp only [solWordFreq]
    set w_prev : Fin k → Bool := fun i => w i.castSucc
    have hprev := ih w_prev
    have hcnt : countTrue w_prev ≤ k := by
      unfold countTrue
      calc (Finset.univ.filter (fun i : Fin k => w_prev i = true)).card
          ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
        _ = k := by simp
    have h3 : 3 ^ countTrue w_prev ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hcnt
    split_ifs
    · rw [pow_succ]; omega
    · rw [pow_succ]; omega

private lemma countTrue_succ_w271 {k : ℕ} (w : Fin (k + 1) → Bool) :
    countTrue w = countTrue (fun i : Fin k => w i.castSucc) + (if w (Fin.last k) = true then 1 else 0) := by
  unfold countTrue
  have h1 : (Finset.univ.filter (fun i : Fin (k + 1) => w i = true)).card =
      ∑ i : Fin (k + 1), if w i = true then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
  have h2 : (Finset.univ.filter (fun i : Fin k => w i.castSucc = true)).card =
      ∑ i : Fin k, if w i.castSucc = true then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
  rw [h1, h2, Fin.sum_univ_castSucc]

private lemma solWordFreq_inj_fixed_weight (k : ℕ) {w₁ w₂ : Fin k → Bool}
    (hc : countTrue w₁ = countTrue w₂) (hf : solWordFreq k w₁ = solWordFreq k w₂) :
    w₁ = w₂ := by
  induction k with
  | zero => ext i; exact Fin.elim0 i
  | succ k ih =>
    let p₁ : Fin k → Bool := fun i => w₁ i.castSucc
    let p₂ : Fin k → Bool := fun i => w₂ i.castSucc
    have hc1 : countTrue w₁ = countTrue p₁ + (if w₁ (Fin.last k) = true then 1 else 0) :=
      countTrue_succ_w271 w₁
    have hc2 : countTrue w₂ = countTrue p₂ + (if w₂ (Fin.last k) = true then 1 else 0) :=
      countTrue_succ_w271 w₂
    dsimp only [solWordFreq] at hf
    have hodd3 : ∀ n, (3 ^ n) % 2 = 1 := fun n =>
      Nat.odd_iff.mp (Odd.pow ⟨1, by norm_num⟩)
    have hlast : w₁ (Fin.last k) = w₂ (Fin.last k) := by
      cases hb1 : w₁ (Fin.last k) <;> cases hb2 : w₂ (Fin.last k)
      · rfl
      · simp only [hb1, hb2, ↓reduceIte, Bool.true_eq_false] at hf
        have hmod := congrArg (· % 2) hf
        simp only [Nat.mul_mod_right, Nat.mul_add_mod, hodd3] at hmod; omega
      · simp only [hb1, hb2, ↓reduceIte, Bool.true_eq_false] at hf
        have hmod := congrArg (· % 2) hf
        simp only [Nat.mul_mod_right, Nat.mul_add_mod, hodd3] at hmod; omega
      · rfl
    have hcp : countTrue p₁ = countTrue p₂ := by
      rw [hlast] at hc1; omega
    have hfp : solWordFreq k p₁ = solWordFreq k p₂ := by
      cases hb : w₁ (Fin.last k)
      · have hb2 : w₂ (Fin.last k) = false := hlast ▸ hb
        simp only [hb, hb2, ↓reduceIte] at hf
        change 2 * solWordFreq k p₁ = 2 * solWordFreq k p₂ at hf; omega
      · have hb2 : w₂ (Fin.last k) = true := hlast ▸ hb
        simp only [hb, hb2, Bool.true_eq_false, ↓reduceIte] at hf
        change 2 * solWordFreq k p₁ + 3 ^ countTrue p₁ = 2 * solWordFreq k p₂ + 3 ^ countTrue p₂ at hf
        rw [hcp] at hf; omega
    have hp_eq : p₁ = p₂ := ih hcp hfp
    ext i
    refine Fin.lastCases hlast (fun j => congrFun hp_eq j) i

private lemma solVec_eq_path_sum_w271 (k : ℕ) (φ : ℝ) (s : Fin (k + 1)) :
    solVec k φ s =
      ((((1 / Real.sqrt 2 : ℝ) ^ k : ℝ) : ℂ)) *
        ∑ w ∈ Finset.univ.filter (fun w : Fin k → Bool => countTrue w = s.val),
          eTorusW270 (-((solWordFreq k w : ℝ) * φ)) := by
  induction k generalizing φ with
  | zero =>
    have hfilt : (Finset.univ.filter (fun w : Fin 0 → Bool => countTrue w = s.val)) = Finset.univ := by
      ext w
      have hs : s.val = 0 := by omega
      simp [countTrue]
    rw [hfilt]
    have hcard : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext w; simp [funext_iff]
    rw [hcard, Finset.sum_singleton]
    simp [solVec, solWordFreq, eTorusW270_zero_w271]
  | succ k ih =>
    simp only [solVec, solStepU]
    set S_all := Finset.univ.filter (fun w : Fin (k + 1) → Bool => countTrue w = s.val)
    set S_f := S_all.filter (fun w => w (Fin.last k) = false)
    set S_t := S_all.filter (fun w => w (Fin.last k) = true)
    have hdisj : Disjoint S_f S_t := by
      rw [Finset.disjoint_left]; intro w h1 h2
      have hf := (Finset.mem_filter.mp h1).2
      have ht := (Finset.mem_filter.mp h2).2
      rw [hf] at ht; cases ht
    have hunion : S_all = S_f ∪ S_t := by
      ext w; simp only [S_f, S_t, Finset.mem_union, Finset.mem_filter]
      cases w (Fin.last k) <;> simp
    have hsum_f : ∑ w ∈ S_f, eTorusW270 (-((solWordFreq (k + 1) w : ℝ) * φ)) =
        if h : s.val < k + 1 then
          ∑ p ∈ Finset.univ.filter (fun p : Fin k → Bool => countTrue p = s.val),
            eTorusW270 (-((solWordFreq k p : ℝ) * (2 * φ)))
        else 0 := by
      by_cases h : s.val < k + 1
      · rw [dite_eq_left h]
        refine Finset.sum_bij (fun w _ => fun i : Fin k => w i.castSucc) ?_ ?_ ?_ ?_
        · intro w hw
          have ⟨h1, h2⟩ := Finset.mem_filter.mp hw
          have hc := (Finset.mem_filter.mp h1).2
          have hcs := countTrue_succ_w271 w
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          simp [h2] at hcs; omega
        · intro w₁ hw₁ w₂ hw₂ heq
          have hf1 := (Finset.mem_filter.mp hw₁).2
          have hf2 := (Finset.mem_filter.mp hw₂).2
          ext i; refine Fin.lastCases (hf1.trans hf2.symm) (fun j => congrFun heq j) i
        · intro p hp
          have hc := (Finset.mem_filter.mp hp).2
          let w_ext : Fin (k + 1) → Bool := Fin.lastCases false p
          refine ⟨w_ext, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [w_ext]⟩
            have hcs := countTrue_succ_w271 w_ext
            have hcast : (fun i : Fin k => w_ext i.castSucc) = p := by ext i; simp [w_ext]
            have hlast_val : w_ext (Fin.last k) = false := by simp [w_ext]
            rw [hcast, hlast_val] at hcs; simp at hcs; omega
          · ext i; simp [w_ext]
        · intro w hw
          have hf := (Finset.mem_filter.mp hw).2
          dsimp only [solWordFreq]; rw [ite_eq_left hf]; push_cast; congr 1; ring
      · rw [dite_eq_right h]
        have hem : S_f = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
          have ⟨h1, h2⟩ := Finset.mem_filter.mp hw
          have hc := (Finset.mem_filter.mp h1).2
          have hcs := countTrue_succ_w271 w
          simp [h2] at hcs
          have hle : countTrue (fun i : Fin k => w i.castSucc) ≤ k := by
            unfold countTrue
            calc _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
              _ = k := by simp
          omega
        rw [hem, Finset.sum_empty]
    have hsum_t : ∑ w ∈ S_t, eTorusW270 (-((solWordFreq (k + 1) w : ℝ) * φ)) =
        if h : 0 < s.val then
          eTorusW270 (-((3 : ℝ) ^ (s.val - 1)) * φ) *
          ∑ p ∈ Finset.univ.filter (fun p : Fin k → Bool => countTrue p = s.val - 1),
            eTorusW270 (-((solWordFreq k p : ℝ) * (2 * φ)))
        else 0 := by
      by_cases h : 0 < s.val
      · rw [dite_eq_left h, Finset.mul_sum]
        refine Finset.sum_bij (fun w _ => fun i : Fin k => w i.castSucc) ?_ ?_ ?_ ?_
        · intro w hw
          have ⟨h1, h2⟩ := Finset.mem_filter.mp hw
          have hc := (Finset.mem_filter.mp h1).2
          have hcs := countTrue_succ_w271 w
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          simp [h2] at hcs; omega
        · intro w₁ hw₁ w₂ hw₂ heq
          have ht1 := (Finset.mem_filter.mp hw₁).2
          have ht2 := (Finset.mem_filter.mp hw₂).2
          ext i; refine Fin.lastCases (ht1.trans ht2.symm) (fun j => congrFun heq j) i
        · intro p hp
          have hc := (Finset.mem_filter.mp hp).2
          let w_ext : Fin (k + 1) → Bool := Fin.lastCases true p
          refine ⟨w_ext, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [w_ext]⟩
            have hcs := countTrue_succ_w271 w_ext
            have hcast : (fun i : Fin k => w_ext i.castSucc) = p := by ext i; simp [w_ext]
            have hlast_val : w_ext (Fin.last k) = true := by simp [w_ext]
            rw [hcast, hlast_val] at hcs; simp at hcs; omega
          · ext i; simp [w_ext]
        · intro w hw
          have ⟨h1, ht⟩ := Finset.mem_filter.mp hw
          have hc := (Finset.mem_filter.mp h1).2
          have hcs := countTrue_succ_w271 w
          simp [ht] at hcs
          have hcp : countTrue (fun i : Fin k => w i.castSucc) = s.val - 1 := by omega
          dsimp only [solWordFreq]
          rw [ite_eq_right (by rw [ht]; decide), hcp]
          push_cast
          rw [← eTorusW270_add_w271]; congr 1; ring
      · rw [dite_eq_right h]
        have hem : S_t = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
          have ⟨h1, h2⟩ := Finset.mem_filter.mp hw
          have hc := (Finset.mem_filter.mp h1).2
          have hcs := countTrue_succ_w271 w
          simp [h2] at hcs; omega
        rw [hem, Finset.sum_empty]
    rw [hunion, Finset.sum_union hdisj, hsum_f, hsum_t]
    have hpowC : ((((1 / Real.sqrt 2 : ℝ) ^ (k + 1) : ℝ) : ℂ)) =
        (((1 / Real.sqrt 2 : ℝ) : ℂ)) * ((((1 / Real.sqrt 2 : ℝ) ^ k : ℝ) : ℂ)) := by
      rw [pow_succ']; push_cast; rfl
    rw [hpowC, mul_assoc]
    congr 1
    rw [mul_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases h : s.val < k + 1
      · simp only [h, ↓reduceDIte]; exact ih (2 * φ) ⟨s.val, h⟩
      · simp [h]
    · by_cases h : 0 < s.val
      · simp only [h, ↓reduceDIte]; rw [ih (2 * φ) ⟨s.val - 1, by omega⟩]; ring
      · simp [h]

private lemma card_countTrue_eq_choose_w271 (k s : ℕ) :
    (Finset.univ.filter (fun w : Fin k → Bool => countTrue w = s)).card = Nat.choose k s := by
  have hbij : (Finset.univ.filter (fun w : Fin k → Bool => countTrue w = s)).card =
      ((Finset.univ : Finset (Fin k)).powersetCard s).card := by
    refine Finset.card_bij (fun w _ => Finset.univ.filter (fun i : Fin k => w i = true)) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hw).2⟩
    · intro w₁ _ w₂ _ heq
      ext i
      have hiff : w₁ i = true ↔ w₂ i = true := by
        have h1 : i ∈ Finset.univ.filter (fun j : Fin k => w₁ j = true) ↔
            i ∈ Finset.univ.filter (fun j : Fin k => w₂ j = true) := by rw [heq]
        simpa using h1
      cases hw1 : w₁ i <;> cases hw2 : w₂ i <;> simp_all
    · intro A hA
      rw [Finset.mem_powersetCard] at hA
      refine ⟨fun i => decide (i ∈ A), ?_, ?_⟩
      · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        unfold countTrue
        have : Finset.univ.filter (fun i : Fin k => decide (i ∈ A) = true) = A := by
          ext i; simp
        rw [this]; exact hA.2
      · ext i; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma normSq_solVec_le_choose_sq_w271 (k : ℕ) (φ : ℝ) (s : Fin (k + 1)) :
    Complex.normSq (solVec k φ s) ≤ (Nat.choose k s.val : ℝ) ^ 2 / (2 : ℝ) ^ k := by
  rw [solVec_eq_path_sum_w271, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hsum : ‖∑ w ∈ Finset.univ.filter (fun w : Fin k → Bool => countTrue w = s.val),
      eTorusW270 (-((solWordFreq k w : ℝ) * φ))‖ ≤ (Nat.choose k s.val : ℝ) := by
    calc _ ≤ ∑ w ∈ Finset.univ.filter (fun w : Fin k → Bool => countTrue w = s.val),
            ‖eTorusW270 (-((solWordFreq k w : ℝ) * φ))‖ := norm_sum_le _ _
      _ = ((Finset.univ.filter (fun w : Fin k → Bool => countTrue w = s.val)).card : ℝ) := by
            simp [norm_eTorusW270_w271]
      _ = (Nat.choose k s.val : ℝ) := by rw [card_countTrue_eq_choose_w271]
  have hmul : (1 / Real.sqrt 2) ^ k * ‖∑ w ∈ Finset.univ.filter (fun w : Fin k → Bool => countTrue w = s.val),
      eTorusW270 (-((solWordFreq k w : ℝ) * φ))‖ ≤ (1 / Real.sqrt 2) ^ k * (Nat.choose k s.val : ℝ) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  have hsq := pow_le_pow_left₀ (by positivity) hmul 2
  calc _ ≤ ((1 / Real.sqrt 2) ^ k * (Nat.choose k s.val : ℝ)) ^ 2 := hsq
    _ = (Nat.choose k s.val : ℝ) ^ 2 / (2 : ℝ) ^ k := by
        rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, div_pow, one_pow,
          Real.sq_sqrt (by norm_num), one_div, inv_pow]; ring

private lemma grid_char_sum_eq_zero_w271 (N : ℕ) (d : ℤ) (hndvd : ¬ ((2 : ℤ) ^ N ∣ d)) :
    ∑ j : Fin (2 ^ N), eTorusW270 ((d : ℝ) * ((j.val : ℝ) / (2 ^ N : ℝ))) = 0 := by
  set ζ : ℂ := eTorusW270 ((d : ℝ) / (2 ^ N : ℝ))
  have hpow : ∀ j : Fin (2 ^ N), eTorusW270 ((d : ℝ) * ((j.val : ℝ) / (2 ^ N : ℝ))) = ζ ^ j.val := by
    intro j; dsimp only [ζ, eTorusW270]
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hpow, Fin.sum_univ_eq_sum_range (fun j => ζ ^ j)]
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    dsimp only [ζ, eTorusW270] at h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨m, hm⟩
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hmul : (((d : ℝ) / (2 ^ N : ℝ) : ℝ) : ℂ) = (m : ℂ) := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hpi_ne) Complex.I_ne_zero)
      linear_combination hm
    have hreal : (d : ℝ) / (2 ^ N : ℝ) = (m : ℝ) := by
      have hre := congrArg Complex.re hmul
      rw [Complex.ofReal_re, Complex.intCast_re] at hre; exact hre
    have hd_r : (d : ℝ) = (2 ^ N : ℝ) * (m : ℝ) := by
      rw [div_eq_iff (by positivity)] at hreal; linarith
    have hd_z : d = (2 : ℤ) ^ N * m := by exact_mod_cast hd_r
    exact hndvd ⟨m, hd_z⟩
  have hζ_pow : ζ ^ (2 ^ N) = 1 := by
    dsimp only [ζ, eTorusW270]
    rw [← Complex.exp_nat_mul]
    have h2ne : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
    have harg : (2 ^ N : ℕ) * (2 * (Real.pi : ℂ) * Complex.I * (((d : ℝ) / (2 ^ N : ℝ) : ℝ) : ℂ)) =
        (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; field_simp [h2ne]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hgeom := geom_sum_mul ζ (2 ^ N)
  rw [hζ_pow, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)

private lemma solVec_grid_parseval_w271 (N k : ℕ) (hNk : 2 * k ≤ N) (s : Fin (k + 1)) :
    (1 / (2 ^ N : ℝ)) * ∑ j : Fin (2 ^ N), Complex.normSq (solVec k ((j.val : ℝ) / (2 ^ N : ℝ)) s) =
      (Nat.choose k s.val : ℝ) / (2 : ℝ) ^ k := by
  by_cases hk0 : k = 0
  · subst hk0
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    simp [solVec, h2N]
  · have h3lt : 3 ^ k < 2 ^ N := by
      calc 3 ^ k < 4 ^ k := Nat.pow_lt_pow_left (by norm_num) hk0
        _ = 2 ^ (2 * k) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hNk
    set W_s := Finset.univ.filter (fun w : Fin k → Bool => countTrue w = s.val)
    have hC : (((1 / (2 ^ N : ℝ)) * ∑ j : Fin (2 ^ N),
          Complex.normSq (solVec k ((j.val : ℝ) / (2 ^ N : ℝ)) s) : ℝ) : ℂ) =
        (((Nat.choose k s.val : ℝ) / (2 : ℝ) ^ k : ℝ) : ℂ) := by
      have hterm : ∀ j : Fin (2 ^ N),
          ((Complex.normSq (solVec k ((j.val : ℝ) / (2 ^ N : ℝ)) s) : ℝ) : ℂ) =
          (1 / (2 : ℂ) ^ k) * ∑ w₁ ∈ W_s, ∑ w₂ ∈ W_s,
            eTorusW270 ((((solWordFreq k w₂ : ℤ) - (solWordFreq k w₁ : ℤ) : ℤ) : ℝ) *
              ((j.val : ℝ) / (2 ^ N : ℝ))) := by
        intro j
        rw [← Complex.mul_conj, solVec_eq_path_sum_w271]
        have hconj_real : (starRingEnd ℂ) ((((1 / Real.sqrt 2 : ℝ) ^ k : ℝ) : ℂ)) =
            ((((1 / Real.sqrt 2 : ℝ) ^ k : ℝ) : ℂ)) := Complex.conj_ofReal _
        rw [map_mul, hconj_real, map_sum]
        have hpref : ((((1 / Real.sqrt 2 : ℝ) ^ k : ℝ) : ℂ)) *
            ((((1 / Real.sqrt 2 : ℝ) ^ k : ℝ) : ℂ)) = 1 / (2 : ℂ) ^ k := by
          have hreal : (1 / Real.sqrt 2 : ℝ) ^ k * (1 / Real.sqrt 2 : ℝ) ^ k = 1 / (2 : ℝ) ^ k := by
            rw [← sq, ← pow_mul, mul_comm k 2, pow_mul, div_pow, one_pow,
              Real.sq_sqrt (by norm_num), one_div, inv_pow, one_div]
          rw [← Complex.ofReal_mul, hreal]; push_cast; rfl
        have hsum_mul :
            (∑ w₁ ∈ W_s, eTorusW270 (-((solWordFreq k w₁ : ℝ) * ((j.val : ℝ) / (2 ^ N : ℝ))))) *
            (∑ w₂ ∈ W_s, (starRingEnd ℂ) (eTorusW270 (-((solWordFreq k w₂ : ℝ) * ((j.val : ℝ) / (2 ^ N : ℝ)))))) =
            ∑ w₁ ∈ W_s, ∑ w₂ ∈ W_s,
              eTorusW270 ((((solWordFreq k w₂ : ℤ) - (solWordFreq k w₁ : ℤ) : ℤ) : ℝ) *
                ((j.val : ℝ) / (2 ^ N : ℝ))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w₂ _ => ?_
          have hconj_e : ∀ x : ℝ, (starRingEnd ℂ) (eTorusW270 x) = eTorusW270 (-x) := by
            intro x; unfold eTorusW270
            rw [← Complex.exp_conj]
            simp [Complex.conj_ofReal, map_ofNat]
          rw [hconj_e, ← eTorusW270_add_w271]; congr 1; push_cast; ring
        calc _ = ((((1 / Real.sqrt 2 : ℝ) ^ k : ℝ) : ℂ) * (((1 / Real.sqrt 2 : ℝ) ^ k : ℝ) : ℂ)) *
              ((∑ w₁ ∈ W_s, eTorusW270 (-((solWordFreq k w₁ : ℝ) * ((j.val : ℝ) / (2 ^ N : ℝ))))) *
               (∑ w₂ ∈ W_s, (starRingEnd ℂ) (eTorusW270 (-((solWordFreq k w₂ : ℝ) * ((j.val : ℝ) / (2 ^ N : ℝ))))))) := by
              ring
          _ = _ := by rw [hpref, hsum_mul]
      push_cast
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ w₁ ∈ W_s,
          ∑ j : Fin (2 ^ N), ∑ w₂ ∈ W_s,
            eTorusW270 ((((solWordFreq k w₂ : ℤ) - (solWordFreq k w₁ : ℤ) : ℤ) : ℝ) *
              ((j.val : ℝ) / (2 ^ N : ℝ))) = (2 ^ N : ℂ) := by
        intro w₁ hw₁
        rw [Finset.sum_comm]
        have hpair : ∀ w₂ ∈ W_s,
            ∑ j : Fin (2 ^ N),
              eTorusW270 ((((solWordFreq k w₂ : ℤ) - (solWordFreq k w₁ : ℤ) : ℤ) : ℝ) *
                ((j.val : ℝ) / (2 ^ N : ℝ))) =
            if w₂ = w₁ then (2 ^ N : ℂ) else 0 := by
          intro w₂ hw₂
          by_cases heq : w₂ = w₁
          · subst heq; simp [eTorusW270_zero_w271]
          · rw [ite_eq_right heq]
            have hne_f : solWordFreq k w₂ ≠ solWordFreq k w₁ := fun h =>
              heq (solWordFreq_inj_fixed_weight k
                ((Finset.mem_filter.mp hw₂).2.trans (Finset.mem_filter.mp hw₁).2.symm) h)
            have hf1 := solWordFreq_lt_three_pow k w₁
            have hf2 := solWordFreq_lt_three_pow k w₂
            have hndvd : ¬ ((2 : ℤ) ^ N ∣ ((solWordFreq k w₂ : ℤ) - (solWordFreq k w₁ : ℤ))) := by
              intro ⟨m, hm⟩
              have h3ltZ : (3 : ℤ) ^ k < (2 : ℤ) ^ N := by exact_mod_cast h3lt
              have hf1Z : (solWordFreq k w₁ : ℤ) < (3 : ℤ) ^ k := by exact_mod_cast hf1
              have hf2Z : (solWordFreq k w₂ : ℤ) < (3 : ℤ) ^ k := by exact_mod_cast hf2
              have habs : |(solWordFreq k w₂ : ℤ) - (solWordFreq k w₁ : ℤ)| < (2 : ℤ) ^ N := by
                rw [abs_lt]; constructor <;> omega
              have hne0 : (solWordFreq k w₂ : ℤ) - (solWordFreq k w₁ : ℤ) ≠ 0 := by omega
              have hm0 : m ≠ 0 := by intro hm0; rw [hm0, mul_zero] at hm; exact hne0 hm
              have h1m : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
              have hge : (2 : ℤ) ^ N ≤ |(solWordFreq k w₂ : ℤ) - (solWordFreq k w₁ : ℤ)| := by
                rw [hm, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ N)]
                exact le_mul_of_one_le_right (by positivity) h1m
              omega
            exact grid_char_sum_eq_zero_w271 N _ hndvd
        rw [Finset.sum_congr rfl hpair, Finset.sum_ite_eq' W_s w₁, ite_eq_left hw₁]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, card_countTrue_eq_choose_w271]
      have h2N_ne : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
      field_simp [h2N_ne]
    exact Complex.ofReal_injective hC

private lemma sum_binom_var_w271 (k : ℕ) :
    ∑ s : Fin (k + 1), ((s.val : ℝ) - (k : ℝ) / 2) ^ 2 * ((Nat.choose k s.val : ℝ) / (2 : ℝ) ^ k) =
      (k : ℝ) / 4 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsum_all : ∑ s : Fin (k + 1), (Nat.choose k s.val : ℝ) / (2 : ℝ) ^ k = 1 := by
      rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun s => (Nat.choose k s : ℝ))]
      have hnat : ∑ s ∈ Finset.range (k + 1), Nat.choose k s = 2 ^ k := Nat.sum_range_choose k
      have hr : ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) = (2 : ℝ) ^ k := by exact_mod_cast hnat
      rw [hr, div_self (by positivity)]
    have hsplit : ∑ s : Fin (k + 2),
        ((s.val : ℝ) - ((k + 1 : ℕ) : ℝ) / 2) ^ 2 * ((Nat.choose (k + 1) s.val : ℝ) / (2 : ℝ) ^ (k + 1)) =
        (1 / 2 : ℝ) * ∑ s : Fin (k + 1),
          (((s.val : ℝ) - ((k + 1 : ℕ) : ℝ) / 2) ^ 2 +
           ((s.val : ℝ) + 1 - ((k + 1 : ℕ) : ℝ) / 2) ^ 2) *
          ((Nat.choose k s.val : ℝ) / (2 : ℝ) ^ k) := by
      have hA : ∑ s : Fin (k + 2),
          ((s.val : ℝ) - ((k + 1 : ℕ) : ℝ) / 2) ^ 2 *
          ((if s.val < k + 1 then (Nat.choose k s.val : ℝ) else 0) / (2 : ℝ) ^ (k + 1)) =
          (1 / 2 : ℝ) * ∑ s : Fin (k + 1),
            ((s.val : ℝ) - ((k + 1 : ℕ) : ℝ) / 2) ^ 2 * ((Nat.choose k s.val : ℝ) / (2 : ℝ) ^ k) := by
        rw [Fin.sum_univ_castSucc, Finset.mul_sum]
        simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte, zero_div, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [Fin.val_castSucc, s.isLt, ↓reduceIte, pow_succ]; ring
      have hB : ∑ s : Fin (k + 2),
          ((s.val : ℝ) - ((k + 1 : ℕ) : ℝ) / 2) ^ 2 *
          ((if 0 < s.val then (Nat.choose k (s.val - 1) : ℝ) else 0) / (2 : ℝ) ^ (k + 1)) =
          (1 / 2 : ℝ) * ∑ s : Fin (k + 1),
            ((s.val : ℝ) + 1 - ((k + 1 : ℕ) : ℝ) / 2) ^ 2 * ((Nat.choose k s.val : ℝ) / (2 : ℝ) ^ k) := by
        rw [Fin.sum_univ_succ, Finset.mul_sum]
        simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_div, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [Fin.val_succ, Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add,
          Nat.cast_one, pow_succ]; ring
      have hcomb : ∀ s : Fin (k + 2),
          (Nat.choose (k + 1) s.val : ℝ) =
          (if s.val < k + 1 then (Nat.choose k s.val : ℝ) else 0) +
          (if 0 < s.val then (Nat.choose k (s.val - 1) : ℝ) else 0) := by
        intro s
        by_cases h0 : s.val = 0
        · simp [h0]
        · by_cases hl : s.val = k + 1
          · simp [hl]
          · have h1 : s.val < k + 1 := by omega
            have h2 : 0 < s.val := by omega
            simp only [h1, h2, ↓reduceIte]
            obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero h0
            rw [ht, Nat.succ_sub_one, Nat.choose_succ_succ, Nat.cast_add, add_comm]
      have hlhs : ∑ s : Fin (k + 2),
          ((s.val : ℝ) - ((k + 1 : ℕ) : ℝ) / 2) ^ 2 * ((Nat.choose (k + 1) s.val : ℝ) / (2 : ℝ) ^ (k + 1)) =
          (∑ s : Fin (k + 2), ((s.val : ℝ) - ((k + 1 : ℕ) : ℝ) / 2) ^ 2 *
            ((if s.val < k + 1 then (Nat.choose k s.val : ℝ) else 0) / (2 : ℝ) ^ (k + 1))) +
          (∑ s : Fin (k + 2), ((s.val : ℝ) - ((k + 1 : ℕ) : ℝ) / 2) ^ 2 *
            ((if 0 < s.val then (Nat.choose k (s.val - 1) : ℝ) else 0) / (2 : ℝ) ^ (k + 1))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => by rw [hcomb s]; ring
      rw [hlhs, hA, hB, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun s _ => by ring
    rw [hsplit]
    have halg : ∀ s : Fin (k + 1),
        (((s.val : ℝ) - ((k + 1 : ℕ) : ℝ) / 2) ^ 2 +
         ((s.val : ℝ) + 1 - ((k + 1 : ℕ) : ℝ) / 2) ^ 2) *
        ((Nat.choose k s.val : ℝ) / (2 : ℝ) ^ k) =
        2 * (((s.val : ℝ) - (k : ℝ) / 2) ^ 2 * ((Nat.choose k s.val : ℝ) / (2 : ℝ) ^ k)) +
        (1 / 2 : ℝ) * ((Nat.choose k s.val : ℝ) / (2 : ℝ) ^ k) := fun s => by push_cast; ring
    simp_rw [halg, Finset.sum_add_distrib, ← Finset.mul_sum, ih, hsum_all]
    push_cast; ring

private lemma cosh_le_exp_half_sq_w271 (x : ℝ) :
    (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  -- Reduce to `x ≥ 0` by evenness, then differentiate `F(t) = exp(-t^2/2) * cosh t`.
  suffices hnn : ∀ t : ℝ, 0 ≤ t → (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) by
    rcases le_or_gt 0 x with hx | hx
    · exact hnn x hx
    · have h := hnn (-x) (by linarith)
      simpa [neg_neg, neg_sq, add_comm] using h
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0; norm_num
  have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  -- Step 1: `g(s) = sinh s - s * cosh s ≤ 0` for all `s ≥ 0`.
  have hg_nonpos : ∀ s : ℝ, 0 ≤ s → Real.sinh s - s * Real.cosh s ≤ 0 := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0; simp
    have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    let g : ℝ → ℝ := fun u => Real.sinh u - u * Real.cosh u
    have hdg : ∀ u : ℝ, HasDerivAt g (-(u * Real.sinh u)) u := by
      intro u
      have h1 := Real.hasDerivAt_sinh u
      have h2 := (hasDerivAt_id' u).fun_mul (Real.hasDerivAt_cosh u)
      convert h1.fun_sub h2 using 1; ring
    have hcont : ContinuousOn g (Set.Icc 0 s) := fun u _ => (hdg u).continuousAt.continuousWithinAt
    obtain ⟨c, ⟨hc1, _⟩, hmv⟩ := exists_hasDerivAt_eq_slope g _ hs_pos hcont (fun u _ => hdg u)
    have hsinh_nn : 0 ≤ Real.sinh c := Real.sinh_nonneg_iff.mpr hc1.le
    have hneg : -(c * Real.sinh c) ≤ 0 := by nlinarith
    have hsub : (g s - g 0) / (s - 0) ≤ 0 := hmv ▸ hneg
    have hgs0 : g 0 = 0 := by dsimp [g]; simp
    rw [hgs0, sub_zero, sub_zero, div_nonpos_iff] at hsub
    rcases hsub with ⟨_, h2⟩ | ⟨h1, _⟩
    · linarith
    · exact h1
  -- Step 2: `F(s) = exp(-s^2/2) * cosh s ≤ F(0) = 1` on `[0, t]`.
  let F : ℝ → ℝ := fun u => Real.exp (-(u ^ 2 / 2)) * Real.cosh u
  have hdF : ∀ u : ℝ, HasDerivAt F (Real.exp (-(u ^ 2 / 2)) * (Real.sinh u - u * Real.cosh u)) u := by
    intro u
    have hpoly : HasDerivAt (fun v : ℝ => -(v ^ 2 / 2)) (-u) u := by
      have hsq : HasDerivAt (fun v : ℝ => v ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      convert (hsq.div_const 2).neg using 1; ring
    have hexp := hpoly.exp
    convert hexp.mul (Real.hasDerivAt_cosh u) using 1; ring
  have hcontF : ContinuousOn F (Set.Icc 0 t) := fun u _ => (hdF u).continuousAt.continuousWithinAt
  obtain ⟨c, ⟨hc1, _⟩, hmvF⟩ := exists_hasDerivAt_eq_slope F _ ht_pos hcontF (fun u _ => hdF u)
  have hF_nonpos : Real.exp (-(c ^ 2 / 2)) * (Real.sinh c - c * Real.cosh c) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hg_nonpos c hc1.le)
  have hslope : (F t - F 0) / (t - 0) ≤ 0 := hmvF ▸ hF_nonpos
  have hF0 : F 0 = 1 := by dsimp [F]; simp
  rw [hF0, sub_zero, div_nonpos_iff] at hslope
  have hFt : F t ≤ 1 := by
    rcases hslope with ⟨_, h2⟩ | ⟨h1, _⟩
    · linarith
    · linarith
  have hcosh_eq : Real.cosh t = (Real.exp t + Real.exp (-t)) / 2 := Real.cosh_eq t
  rw [← hcosh_eq]
  dsimp only [F] at hFt
  rw [Real.exp_neg] at hFt
  have hpos := Real.exp_pos (t ^ 2 / 2)
  have hmul := mul_le_mul_of_nonneg_left hFt hpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_one] at hmul
  exact hmul

private lemma binom_onesided_tail_le_w271 (k : ℕ) (hk : 1 ≤ k) (T : ℝ) (hT : 0 ≤ T) :
    ∑ s ∈ Finset.univ.filter (fun s : Fin (k + 1) => T < (s.val : ℝ) - (k : ℝ) / 2),
      (Nat.choose k s.val : ℝ) / (2 : ℝ) ^ k ≤ Real.exp (-2 * T ^ 2 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set lam : ℝ := 4 * T / (k : ℝ)
  have hlam_nn : 0 ≤ lam := by positivity
  have hmgf : ∑ s : Fin (k + 1),
      Real.exp (lam * ((s.val : ℝ) - (k : ℝ) / 2)) * ((Nat.choose k s.val : ℝ) / (2 : ℝ) ^ k) =
      ((Real.exp (lam / 2) + Real.exp (-(lam / 2))) / 2) ^ k := by
    have hbin := add_pow (Real.exp (lam / 2) / 2) (Real.exp (-(lam / 2)) / 2) k
    have hbase : Real.exp (lam / 2) / 2 + Real.exp (-(lam / 2)) / 2 =
        (Real.exp (lam / 2) + Real.exp (-(lam / 2))) / 2 := by ring
    rw [hbase] at hbin
    rw [hbin, Fin.sum_univ_eq_sum_range (fun s =>
      Real.exp (lam * ((s : ℝ) - (k : ℝ) / 2)) * ((Nat.choose k s : ℝ) / (2 : ℝ) ^ k))]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [div_pow, div_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have hexp_mul : Real.exp ((s : ℝ) * (lam / 2)) * Real.exp (((k - s : ℕ) : ℝ) * (-(lam / 2))) =
        Real.exp (lam * ((s : ℝ) - (k : ℝ) / 2)) := by
      rw [← Real.exp_add, Nat.cast_sub hsk]; congr 1; ring
    have h2pow : (2 : ℝ) ^ s * (2 : ℝ) ^ (k - s) = (2 : ℝ) ^ k := by
      rw [← pow_add, Nat.add_sub_of_le hsk]
    calc Real.exp (lam * ((s : ℝ) - (k : ℝ) / 2)) * ((Nat.choose k s : ℝ) / (2 : ℝ) ^ k)
        = (Real.exp ((s : ℝ) * (lam / 2)) * Real.exp (((k - s : ℕ) : ℝ) * (-(lam / 2)))) *
          ((Nat.choose k s : ℝ) / ((2 : ℝ) ^ s * (2 : ℝ) ^ (k - s))) := by rw [hexp_mul, h2pow]
      _ = Real.exp ((s : ℝ) * (lam / 2)) / (2 : ℝ) ^ s *
          (Real.exp (((k - s : ℕ) : ℝ) * (-(lam / 2))) / (2 : ℝ) ^ (k - s)) *
          (Nat.choose k s : ℝ) := by ring
  have hmgf_le : ((Real.exp (lam / 2) + Real.exp (-(lam / 2))) / 2) ^ k ≤
      Real.exp ((k : ℝ) * lam ^ 2 / 8) := by
    calc _ ≤ (Real.exp ((lam / 2) ^ 2 / 2)) ^ k :=
          pow_le_pow_left₀ (by positivity) (cosh_le_exp_half_sq_w271 (lam / 2)) k
      _ = Real.exp ((k : ℝ) * ((lam / 2) ^ 2 / 2)) := (Real.exp_nat_mul _ k).symm
      _ = Real.exp ((k : ℝ) * lam ^ 2 / 8) := by congr 1; ring
  have hmarkov : Real.exp (lam * T) *
      ∑ s ∈ Finset.univ.filter (fun s : Fin (k + 1) => T < (s.val : ℝ) - (k : ℝ) / 2),
        (Nat.choose k s.val : ℝ) / (2 : ℝ) ^ k ≤ Real.exp ((k : ℝ) * lam ^ 2 / 8) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin (k + 1) => T < (s.val : ℝ) - (k : ℝ) / 2),
            Real.exp (lam * ((s.val : ℝ) - (k : ℝ) / 2)) * ((Nat.choose k s.val : ℝ) / (2 : ℝ) ^ k) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hgt := (Finset.mem_filter.mp hs).2
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
      _ ≤ ∑ s : Fin (k + 1),
            Real.exp (lam * ((s.val : ℝ) - (k : ℝ) / 2)) * ((Nat.choose k s.val : ℝ) / (2 : ℝ) ^ k) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
      _ = ((Real.exp (lam / 2) + Real.exp (-(lam / 2))) / 2) ^ k := hmgf
      _ ≤ Real.exp ((k : ℝ) * lam ^ 2 / 8) := hmgf_le
  have hexp_opt : Real.exp ((k : ℝ) * lam ^ 2 / 8) / Real.exp (lam * T) =
      Real.exp (-2 * T ^ 2 / (k : ℝ)) := by
    rw [← Real.exp_sub]; congr 1; dsimp only [lam]; field_simp [hk_pos.ne']; ring
  rw [← hexp_opt, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hmarkov

/-- **Pillar 3, Theorem 8 (`theorem_sol_spine_parseval_variance_and_tail_bound`).**
1. Exact finite-`2^N`-grid spine Parseval variance ceiling: for EVERY `k : ℕ` and `N ≥ 2 * k`,
   `solSpineExpect N k (fun _ => 1) = 1` AND `solSpineExpect N k (solVar k) ≤ (k : ℝ) / 4`.
2. Deterministic tail-variance bound: for EVERY `k ≥ 1` and `φ : ℝ` with `0 < solNormG k φ`,
   `solVar k φ ≤ (k : ℝ) / 4 * Real.log ((k : ℝ) / solNormG k φ) + (k : ℝ) / 2`. -/
theorem theorem_sol_spine_parseval_variance_and_tail_bound :
    (∀ (N k : ℕ), 2 * k ≤ N →
      solSpineExpect N k (fun _ => 1) = 1 ∧
      solSpineExpect N k (solVar k) ≤ (k : ℝ) / 4) ∧
    (∀ (k : ℕ) (φ : ℝ), 1 ≤ k → 0 < solNormG k φ →
      solVar k φ ≤ (k : ℝ) / 4 * Real.log ((k : ℝ) / solNormG k φ) + (k : ℝ) / 2) := by
  constructor
  · intro N k hNk
    have hsum_choose : ∑ s : Fin (k + 1), (Nat.choose k s.val : ℝ) / (2 : ℝ) ^ k = 1 := by
      rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun s => (Nat.choose k s : ℝ))]
      have hnat : ∑ s ∈ Finset.range (k + 1), Nat.choose k s = 2 ^ k := Nat.sum_range_choose k
      have hr : ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) = (2 : ℝ) ^ k := by exact_mod_cast hnat
      rw [hr, div_self (by positivity)]
    constructor
    · unfold solSpineExpect solDensity
      simp_rw [mul_one]
      rw [Finset.sum_comm, Finset.mul_sum]
      simp_rw [solVec_grid_parseval_w271 N k hNk]
      exact hsum_choose
    · have hpw : ∀ φ : ℝ, solDensity k φ * solVar k φ ≤
          ∑ s : Fin (k + 1), ((s.val : ℝ) - (k : ℝ) / 2) ^ 2 * Complex.normSq (solVec k φ s) := by
        intro φ
        by_cases hf0 : solDensity k φ = 0
        · rw [hf0, zero_mul]
          exact Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
        · have hvar_eq : solDensity k φ * solVar k φ =
              ∑ s : Fin (k + 1), ((s.val : ℝ) - solMean k φ) ^ 2 * Complex.normSq (solVec k φ s) := by
            unfold solVar; rw [ite_eq_right hf0, mul_div_cancel₀ _ hf0]
          rw [hvar_eq]
          set μ := solMean k φ
          have hmean_id : ∑ s : Fin (k + 1), ((s.val : ℝ) - μ) * Complex.normSq (solVec k φ s) = 0 := by
            have h1 : ∑ s : Fin (k + 1), (s.val : ℝ) * Complex.normSq (solVec k φ s) = μ * solDensity k φ := by
              dsimp only [μ]; unfold solMean; rw [ite_eq_right hf0, div_mul_cancel₀ _ hf0]
            have h2 : ∑ s : Fin (k + 1), ((s.val : ℝ) - μ) * Complex.normSq (solVec k φ s) =
                (∑ s : Fin (k + 1), (s.val : ℝ) * Complex.normSq (solVec k φ s)) -
                μ * solDensity k φ := by
              unfold solDensity
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun _ _ => by ring
            rw [h2, h1, sub_self]
          have hshift : ∑ s : Fin (k + 1), ((s.val : ℝ) - (k : ℝ) / 2) ^ 2 * Complex.normSq (solVec k φ s) =
              (∑ s : Fin (k + 1), ((s.val : ℝ) - μ) ^ 2 * Complex.normSq (solVec k φ s)) +
              (μ - (k : ℝ) / 2) ^ 2 * solDensity k φ := by
            unfold solDensity
            have hexp : ∀ s : Fin (k + 1),
                ((s.val : ℝ) - (k : ℝ) / 2) ^ 2 * Complex.normSq (solVec k φ s) =
                ((s.val : ℝ) - μ) ^ 2 * Complex.normSq (solVec k φ s) +
                2 * (μ - (k : ℝ) / 2) * (((s.val : ℝ) - μ) * Complex.normSq (solVec k φ s)) +
                (μ - (k : ℝ) / 2) ^ 2 * Complex.normSq (solVec k φ s) := fun _ => by ring
            simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hmean_id, mul_zero, add_zero]
          have hnn : 0 ≤ (μ - (k : ℝ) / 2) ^ 2 * solDensity k φ :=
            mul_nonneg (sq_nonneg _) (solDensity_nonneg_w271 k φ)
          linarith
      unfold solSpineExpect
      calc _ ≤ (1 / (2 ^ N : ℝ)) * ∑ j : Fin (2 ^ N), ∑ s : Fin (k + 1),
              ((s.val : ℝ) - (k : ℝ) / 2) ^ 2 * Complex.normSq (solVec k ((j.val : ℝ) / (2 ^ N : ℝ)) s) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hpw _) (by positivity)
        _ = ∑ s : Fin (k + 1), ((s.val : ℝ) - (k : ℝ) / 2) ^ 2 *
              ((1 / (2 ^ N : ℝ)) * ∑ j : Fin (2 ^ N), Complex.normSq (solVec k ((j.val : ℝ) / (2 ^ N : ℝ)) s)) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]; ring
        _ = ∑ s : Fin (k + 1), ((s.val : ℝ) - (k : ℝ) / 2) ^ 2 * ((Nat.choose k s.val : ℝ) / (2 : ℝ) ^ k) := by
            simp_rw [solVec_grid_parseval_w271 N k hNk]
        _ = (k : ℝ) / 4 := sum_binom_var_w271 k
  · intro k φ hk hg_pos
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hf_pos : 0 < solDensity k φ := by
      unfold solNormG at hg_pos; exact (div_pos_iff_of_pos_right (by positivity)).mp hg_pos
    have hg_le1 : solNormG k φ ≤ 1 := by
      unfold solNormG solDensity
      have h1 : ∑ s : Fin (k + 1), Complex.normSq (solVec k φ s) ≤
          ∑ s : Fin (k + 1), (Nat.choose k s.val : ℝ) ^ 2 / (2 : ℝ) ^ k :=
        Finset.sum_le_sum fun s _ => normSq_solVec_le_choose_sq_w271 k φ s
      rw [← Finset.sum_div, sum_choose_sq_w271] at h1
      have hch_le : (Nat.choose (2 * k) k : ℝ) ≤ (4 : ℝ) ^ k := by
        have hnat : Nat.choose (2 * k) k ≤ 2 ^ (2 * k) := Nat.choose_le_two_pow (2 * k) k
        have hr : (Nat.choose (2 * k) k : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by exact_mod_cast hnat
        calc (Nat.choose (2 * k) k : ℝ) ≤ (2 : ℝ) ^ (2 * k) := hr
          _ = ((2 : ℝ) ^ 2) ^ k := pow_mul 2 2 k
          _ = (4 : ℝ) ^ k := by norm_num
      rw [div_le_one (by positivity)]
      calc ∑ s : Fin (k + 1), Complex.normSq (solVec k φ s)
          ≤ (4 : ℝ) ^ k / (2 : ℝ) ^ k := le_trans h1 (div_le_div_of_nonneg_right hch_le (by positivity))
        _ = (2 : ℝ) ^ k := by
            rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_div_cancel_right₀ _ (by positivity)]
    have hk_ge_g : 1 ≤ (k : ℝ) / solNormG k φ := by
      rw [one_le_div hg_pos]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    set T_sq : ℝ := (k : ℝ) / 4 * Real.log ((k : ℝ) / solNormG k φ)
    have hTsq_nn : 0 ≤ T_sq := mul_nonneg (by positivity) (Real.log_nonneg hk_ge_g)
    set T : ℝ := Real.sqrt T_sq
    have hT_nn : 0 ≤ T := Real.sqrt_nonneg _
    have hT_sq_eq : T ^ 2 = T_sq := Real.sq_sqrt hTsq_nn
    have hvar_le_center : solVar k φ ≤
        (∑ s : Fin (k + 1), ((s.val : ℝ) - (k : ℝ) / 2) ^ 2 * Complex.normSq (solVec k φ s)) /
        solDensity k φ := by
      rw [le_div_iff₀ hf_pos, mul_comm]
      have hvar_eq : solDensity k φ * solVar k φ =
          ∑ s : Fin (k + 1), ((s.val : ℝ) - solMean k φ) ^ 2 * Complex.normSq (solVec k φ s) := by
        unfold solVar; rw [ite_eq_right hf_pos.ne', mul_div_cancel₀ _ hf_pos.ne']
      rw [hvar_eq]
      set μ := solMean k φ
      have hmean_id : ∑ s : Fin (k + 1), ((s.val : ℝ) - μ) * Complex.normSq (solVec k φ s) = 0 := by
        have h1 : ∑ s : Fin (k + 1), (s.val : ℝ) * Complex.normSq (solVec k φ s) = μ * solDensity k φ := by
          dsimp only [μ]; unfold solMean; rw [ite_eq_right hf_pos.ne', div_mul_cancel₀ _ hf_pos.ne']
        have h2 : ∑ s : Fin (k + 1), ((s.val : ℝ) - μ) * Complex.normSq (solVec k φ s) =
            (∑ s : Fin (k + 1), (s.val : ℝ) * Complex.normSq (solVec k φ s)) - μ * solDensity k φ := by
          unfold solDensity; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun _ _ => by ring
        rw [h2, h1, sub_self]
      have hshift : ∑ s : Fin (k + 1), ((s.val : ℝ) - (k : ℝ) / 2) ^ 2 * Complex.normSq (solVec k φ s) =
          (∑ s : Fin (k + 1), ((s.val : ℝ) - μ) ^ 2 * Complex.normSq (solVec k φ s)) +
          (μ - (k : ℝ) / 2) ^ 2 * solDensity k φ := by
        unfold solDensity
        have hexp : ∀ s : Fin (k + 1),
            ((s.val : ℝ) - (k : ℝ) / 2) ^ 2 * Complex.normSq (solVec k φ s) =
            ((s.val : ℝ) - μ) ^ 2 * Complex.normSq (solVec k φ s) +
            2 * (μ - (k : ℝ) / 2) * (((s.val : ℝ) - μ) * Complex.normSq (solVec k φ s)) +
            (μ - (k : ℝ) / 2) ^ 2 * Complex.normSq (solVec k φ s) := fun _ => by ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hmean_id, mul_zero, add_zero]
      linarith [mul_nonneg (sq_nonneg (μ - (k : ℝ) / 2)) hf_pos.le]
    set S_in := Finset.univ.filter (fun s : Fin (k + 1) => |(s.val : ℝ) - (k : ℝ) / 2| ≤ T)
    set S_out := Finset.univ.filter (fun s : Fin (k + 1) => T < |(s.val : ℝ) - (k : ℝ) / 2|)
    have hsplit_sum : ∑ s : Fin (k + 1), ((s.val : ℝ) - (k : ℝ) / 2) ^ 2 * Complex.normSq (solVec k φ s) =
        (∑ s ∈ S_in, ((s.val : ℝ) - (k : ℝ) / 2) ^ 2 * Complex.normSq (solVec k φ s)) +
        (∑ s ∈ S_out, ((s.val : ℝ) - (k : ℝ) / 2) ^ 2 * Complex.normSq (solVec k φ s)) := by
      have hdisj : Disjoint S_in S_out := by
        rw [Finset.disjoint_left]; intro s h1 h2
        have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; linarith
      have hunion : S_in ∪ S_out = Finset.univ := by
        ext s; simp only [S_in, S_out, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (le_or_gt _ _)
      rw [← Finset.sum_union hdisj, hunion]
    have hin_le : ∑ s ∈ S_in, ((s.val : ℝ) - (k : ℝ) / 2) ^ 2 * Complex.normSq (solVec k φ s) ≤
        T_sq * solDensity k φ := by
      calc _ ≤ ∑ s ∈ S_in, T_sq * Complex.normSq (solVec k φ s) := by
            refine Finset.sum_le_sum fun s hs => ?_
            have hab := (Finset.mem_filter.mp hs).2
            have hsq : ((s.val : ℝ) - (k : ℝ) / 2) ^ 2 ≤ T_sq := by
              rw [← sq_abs, ← hT_sq_eq]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
            exact mul_le_mul_of_nonneg_right hsq (Complex.normSq_nonneg _)
        _ ≤ ∑ s : Fin (k + 1), T_sq * Complex.normSq (solVec k φ s) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => mul_nonneg hTsq_nn (Complex.normSq_nonneg _)
        _ = T_sq * solDensity k φ := by rw [← Finset.mul_sum]; rfl
    set p_bin : Fin (k + 1) → ℝ := fun s => (Nat.choose k s.val : ℝ) / (2 : ℝ) ^ k
    have htail_one := binom_onesided_tail_le_w271 k hk T hT_nn
    have hrev_val : ∀ s : Fin (k + 1), (Fin.rev s).val = k - s.val := fun s => by
      simp only [Fin.val_rev]; omega
    have htail_two : ∑ s ∈ S_out, p_bin s ≤ 2 * Real.exp (-2 * T ^ 2 / (k : ℝ)) := by
      set S_pos := Finset.univ.filter (fun s : Fin (k + 1) => T < (s.val : ℝ) - (k : ℝ) / 2)
      set S_neg := Finset.univ.filter (fun s : Fin (k + 1) => T < (k : ℝ) / 2 - (s.val : ℝ))
      have hdisj_pn : Disjoint S_pos S_neg := by
        rw [Finset.disjoint_left]; intro s h1 h2
        have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; linarith
      have hsub : S_out ⊆ S_pos ∪ S_neg := by
        intro s hs
        have hgt := (Finset.mem_filter.mp hs).2
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases le_or_gt 0 ((s.val : ℝ) - (k : ℝ) / 2) with hnn | hlt
        · left; rw [abs_of_nonneg hnn] at hgt; exact ⟨Finset.mem_univ _, hgt⟩
        · right; rw [abs_of_neg hlt] at hgt; exact ⟨Finset.mem_univ _, by linarith⟩
      have hneg_eq : ∑ s ∈ S_neg, p_bin s = ∑ s ∈ S_pos, p_bin s := by
        refine Finset.sum_bij (fun s _ => Fin.rev s) ?_ ?_ ?_ ?_
        · intro s hs
          have hgt := (Finset.mem_filter.mp hs).2
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          rw [hrev_val s, Nat.cast_sub (by omega : s.val ≤ k)]; linarith
        · intro s₁ _ s₂ _ h; exact Fin.rev_injective h
        · intro s hs
          have hgt := (Finset.mem_filter.mp hs).2
          refine ⟨Fin.rev s, ?_, Fin.rev_rev s⟩
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          rw [hrev_val s, Nat.cast_sub (by omega : s.val ≤ k)]; linarith
        · intro s _
          dsimp only [p_bin]; rw [hrev_val s, Nat.choose_symm (by omega : s.val ≤ k)]
      calc ∑ s ∈ S_out, p_bin s ≤ ∑ s ∈ S_pos ∪ S_neg, p_bin s :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [p_bin]; positivity)
        _ = (∑ s ∈ S_pos, p_bin s) + (∑ s ∈ S_neg, p_bin s) := Finset.sum_union hdisj_pn
        _ = 2 * ∑ s ∈ S_pos, p_bin s := by rw [hneg_eq]; ring
        _ ≤ 2 * Real.exp (-2 * T ^ 2 / (k : ℝ)) := mul_le_mul_of_nonneg_left htail_one (by norm_num)
    have hpt_out : ∀ s ∈ S_out, p_bin s ≤ Real.exp (-2 * T ^ 2 / (k : ℝ)) := by
      intro s hs
      have hgt := (Finset.mem_filter.mp hs).2
      rcases le_or_gt 0 ((s.val : ℝ) - (k : ℝ) / 2) with hnn | hlt
      · rw [abs_of_nonneg hnn] at hgt
        calc p_bin s ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin (k + 1) => T < (t.val : ℝ) - (k : ℝ) / 2),
                p_bin t :=
              Finset.single_le_sum (fun _ _ => by dsimp [p_bin]; positivity)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
          _ ≤ Real.exp (-2 * T ^ 2 / (k : ℝ)) := htail_one
      · rw [abs_of_neg hlt] at hgt
        have hrev_eq : p_bin s = p_bin (Fin.rev s) := by
          dsimp only [p_bin]; rw [hrev_val s, Nat.choose_symm (by omega : s.val ≤ k)]
        have hrev_gt : T < ((Fin.rev s).val : ℝ) - (k : ℝ) / 2 := by
          rw [hrev_val s, Nat.cast_sub (by omega : s.val ≤ k)]; linarith
        rw [hrev_eq]
        calc p_bin (Fin.rev s) ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin (k + 1) => T < (t.val : ℝ) - (k : ℝ) / 2),
                p_bin t :=
              Finset.single_le_sum (fun _ _ => by dsimp [p_bin]; positivity)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrev_gt⟩)
          _ ≤ Real.exp (-2 * T ^ 2 / (k : ℝ)) := htail_one
    have hsq_out : ∑ s ∈ S_out, p_bin s ^ 2 ≤ 2 * Real.exp (-4 * T ^ 2 / (k : ℝ)) := by
      calc ∑ s ∈ S_out, p_bin s ^ 2
          ≤ ∑ s ∈ S_out, Real.exp (-2 * T ^ 2 / (k : ℝ)) * p_bin s := by
            refine Finset.sum_le_sum fun s hs => ?_
            rw [sq]; exact mul_le_mul_of_nonneg_right (hpt_out s hs) (by dsimp [p_bin]; positivity)
        _ = Real.exp (-2 * T ^ 2 / (k : ℝ)) * ∑ s ∈ S_out, p_bin s := (Finset.mul_sum _ _ _).symm
        _ ≤ Real.exp (-2 * T ^ 2 / (k : ℝ)) * (2 * Real.exp (-2 * T ^ 2 / (k : ℝ))) :=
            mul_le_mul_of_nonneg_left htail_two (Real.exp_pos _).le
        _ = 2 * Real.exp (-4 * T ^ 2 / (k : ℝ)) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    have hexp_eval : Real.exp (-4 * T ^ 2 / (k : ℝ)) = solNormG k φ / (k : ℝ) := by
      have harg : -4 * T ^ 2 / (k : ℝ) = -Real.log ((k : ℝ) / solNormG k φ) := by
        rw [hT_sq_eq]; dsimp only [T_sq]; field_simp [hk_pos.ne']
      rw [harg, Real.exp_neg, Real.exp_log (div_pos hk_pos hg_pos), inv_div]
    have hout_le : ∑ s ∈ S_out, ((s.val : ℝ) - (k : ℝ) / 2) ^ 2 * Complex.normSq (solVec k φ s) ≤
        ((k : ℝ) / 2) * solDensity k φ := by
      calc _ ≤ ∑ s ∈ S_out, ((k : ℝ) ^ 2 / 4) * ((2 : ℝ) ^ k * p_bin s ^ 2) := by
            refine Finset.sum_le_sum fun s _ => ?_
            have hdist : ((s.val : ℝ) - (k : ℝ) / 2) ^ 2 ≤ (k : ℝ) ^ 2 / 4 := by
              have hs0 : (0 : ℝ) ≤ (s.val : ℝ) := Nat.cast_nonneg _
              have hsk : (s.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show s.val ≤ k by omega)
              nlinarith
            have hnsq : Complex.normSq (solVec k φ s) ≤ (2 : ℝ) ^ k * p_bin s ^ 2 := by
              have h1 := normSq_solVec_le_choose_sq_w271 k φ s
              dsimp only [p_bin]
              rw [div_pow, ← pow_mul, mul_comm k 2, pow_mul]
              have h2eq : (2 : ℝ) ^ k * ((Nat.choose k s.val : ℝ) ^ 2 / ((2 : ℝ) ^ 2) ^ k) =
                  (Nat.choose k s.val : ℝ) ^ 2 / (2 : ℝ) ^ k := by
                rw [show (2 : ℝ) ^ 2 = 2 * 2 by norm_num, mul_pow]
                have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
                field_simp [h2ne]
              rwa [h2eq]
            exact mul_le_mul hdist hnsq (Complex.normSq_nonneg _) (by positivity)
        _ = ((k : ℝ) ^ 2 / 4 * (2 : ℝ) ^ k) * ∑ s ∈ S_out, p_bin s ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ((k : ℝ) ^ 2 / 4 * (2 : ℝ) ^ k) * (2 * Real.exp (-4 * T ^ 2 / (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hsq_out (by positivity)
        _ = ((k : ℝ) / 2) * solDensity k φ := by
            rw [hexp_eval]; unfold solNormG
            have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
            field_simp [hk_pos.ne', h2ne]; ring
    calc solVar k φ
        ≤ (T_sq * solDensity k φ + ((k : ℝ) / 2) * solDensity k φ) / solDensity k φ := by
          refine le_trans hvar_le_center (div_le_div_of_nonneg_right ?_ hf_pos.le)
          rw [hsplit_sum]; exact add_le_add hin_le hout_le
      _ = T_sq + (k : ℝ) / 2 := by field_simp [hf_pos.ne']

/-! ### Concave Cutoff Lemma & Master `(H-Var_α)` Fractional-Moment Reduction -/

private lemma concave_cutoff_lemma_w271 {α δ : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 1 / 2)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    1 - solPsiFrac α (1 - δ) ≥ (3 / 8 : ℝ) * min δ (2 * (8 : ℝ) ^ (-(1 / α))) := by
  set u : ℝ := δ / 2
  set u₀ : ℝ := (8 : ℝ) ^ (-(1 / α))
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu_half : u ≤ 1 / 2 := by dsimp [u]; linarith
  have hu0_pos : 0 < u₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hu0_le : u₀ ≤ 1 / 64 := by
    dsimp only [u₀]
    have hexp : -(1 / α) ≤ -2 := by
      have : (2 : ℝ) ≤ 1 / α := by rw [le_div_iff₀ hα0]; linarith
      linarith
    calc (8 : ℝ) ^ (-(1 / α)) ≤ (8 : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 1 / 64 := by rw [Real.rpow_neg (by norm_num), show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have hpsi_eq : 1 - solPsiFrac α (1 - δ) = 1 - (1 - u) ^ (1 + α) - u ^ (1 + α) := by
    unfold solPsiFrac
    have h1 : (1 + (1 - δ)) / 2 = 1 - u := by dsimp [u]; ring
    have h2 : (1 - (1 - δ)) / 2 = u := by dsimp [u]; ring
    have hdiv1 : (1 + (1 - δ)) ^ (1 + α) / (2 : ℝ) ^ (1 + α) = (1 - u) ^ (1 + α) := by
      rw [← Real.div_rpow (by linarith) (by norm_num), h1]
    have hdiv2 : (1 - (1 - δ)) ^ (1 + α) / (2 : ℝ) ^ (1 + α) = u ^ (1 + α) := by
      rw [← Real.div_rpow (by linarith) (by norm_num), h2]
    rw [add_div, hdiv1, hdiv2]; ring
  have hmin_eq : (3 / 8 : ℝ) * min δ (2 * u₀) = (3 / 4 : ℝ) * min u u₀ := by
    have h2m : 2 * min u u₀ = min δ (2 * u₀) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; dsimp only [u]; ring
    rw [← h2m]; ring
  rw [ge_iff_le, hpsi_eq, hmin_eq]
  have hf_on_small : ∀ t : ℝ, 0 ≤ t → t ≤ u₀ →
      (3 / 4 : ℝ) * t ≤ 1 - (1 - t) ^ (1 + α) - t ^ (1 + α) := by
    intro t ht0 htu0
    have ht1 : t ≤ 1 := by linarith
    have h1mt : (1 - t) ^ (1 + α) ≤ 1 - t := by
      calc (1 - t) ^ (1 + α) = (1 - t) ^ (1 : ℝ) * (1 - t) ^ α := by
            rw [Real.rpow_add' (by linarith) (by linarith)]
        _ = (1 - t) * (1 - t) ^ α := by rw [Real.rpow_one]
        _ ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left
            (Real.rpow_le_one (by linarith) (by linarith) hα0.le) (by linarith)
        _ = 1 - t := mul_one _
    have ht_pow : t ^ (1 + α) ≤ t / 8 := by
      have hu0_pow : u₀ ^ α = 1 / 8 := by
        dsimp only [u₀]
        rw [← Real.rpow_mul (by norm_num)]
        have : -(1 / α) * α = -1 := by field_simp [hα0.ne']
        rw [this, Real.rpow_neg_one]; norm_num
      have htα : t ^ α ≤ 1 / 8 := by
        rw [← hu0_pow]; exact Real.rpow_le_rpow ht0 htu0 hα0.le
      calc t ^ (1 + α) = t ^ (1 : ℝ) * t ^ α := by rw [Real.rpow_add' ht0 (by linarith)]
        _ = t * t ^ α := by rw [Real.rpow_one]
        _ ≤ t * (1 / 8) := mul_le_mul_of_nonneg_left htα ht0
        _ = t / 8 := by ring
    linarith
  by_cases hle : u ≤ u₀
  · rw [min_eq_left hle]; exact hf_on_small u hu0 hle
  · push Not at hle
    rw [min_eq_right hle.le]
    let f : ℝ → ℝ := fun t => 1 - (1 - t) ^ (1 + α) - t ^ (1 + α)
    have hderiv : ∀ t ∈ Set.Icc u₀ u,
        HasDerivAt f ((1 + α) * ((1 - t) ^ α - t ^ α)) t := by
      intro t ⟨ht1, ht2⟩
      have ht_pos : 0 < t := lt_of_lt_of_le hu0_pos ht1
      have h1mt_pos : 0 < 1 - t := by linarith
      have hd1 : HasDerivAt (fun x : ℝ => (1 - x) ^ (1 + α))
          ((1 + α) * (1 - t) ^ ((1 + α) - 1) * (-1)) t := by
        have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
        have hr := Real.hasDerivAt_rpow_const (p := 1 + α) (x := 1 - t) (Or.inl h1mt_pos.ne')
        simpa [Function.comp_def] using hr.comp t hlin
      have hd2 : HasDerivAt (fun x : ℝ => x ^ (1 + α)) ((1 + α) * t ^ ((1 + α) - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
      have hd := ((hasDerivAt_const t (1 : ℝ)).sub hd1).sub hd2
      convert hd using 1
      have hexp : (1 + α) - 1 = α := by ring
      rw [hexp]; ring
    have hmono : f u₀ ≤ f u := by
      have hcont : ContinuousOn f (Set.Icc u₀ u) := fun t ht =>
        (hderiv t ht).continuousAt.continuousWithinAt
      have hd_in : ∀ t ∈ Set.Ioo u₀ u,
          HasDerivAt f ((1 + α) * ((1 - t) ^ α - t ^ α)) t := fun t ht =>
        hderiv t (Set.Ioo_subset_Icc_self ht)
      obtain ⟨c, ⟨hc1, hc2⟩, hmv⟩ := exists_hasDerivAt_eq_slope f _ hle hcont hd_in
      have hc_le : c ≤ 1 - c := by linarith
      have hpos_d : 0 ≤ (1 + α) * ((1 - c) ^ α - c ^ α) := by
        refine mul_nonneg (by linarith) ?_
        have := Real.rpow_le_rpow (by linarith) hc_le hα0.le; linarith
      have hsub_pos : 0 < u - u₀ := by linarith
      have hdiv_nn : 0 ≤ (f u - f u₀) / (u - u₀) := hmv ▸ hpos_d
      rw [div_nonneg_iff] at hdiv_nn
      rcases hdiv_nn with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
    exact le_trans (hf_on_small u₀ hu0_pos.le le_rfl) hmono

private lemma solSpineExpect_step_rpow_w271 (N k : ℕ) (α : ℝ) (hα : 0 < α) :
    solSpineExpect (N + 1) (k + 1) (fun φ => (solNormG (k + 1) φ) ^ α) =
      solSpineExpect N k (fun ψ => (solNormG k ψ) ^ α * solPsiFrac α (solDriftR k ψ)) := by
  unfold solSpineExpect
  have hpow : 2 ^ (N + 1) = 2 ^ N + 2 ^ N := by rw [pow_succ]; ring
  have hpair : ∑ j : Fin (2 ^ (N + 1)),
      solDensity (k + 1) ((j.val : ℝ) / (2 ^ (N + 1) : ℝ)) *
        (solNormG (k + 1) ((j.val : ℝ) / (2 ^ (N + 1) : ℝ))) ^ α =
      ∑ m : Fin (2 ^ N),
        (solDensity (k + 1) (((m.val : ℝ) / (2 ^ N : ℝ)) / 2) *
          (solNormG (k + 1) (((m.val : ℝ) / (2 ^ N : ℝ)) / 2)) ^ α +
         solDensity (k + 1) ((((m.val : ℝ) / (2 ^ N : ℝ)) + 1) / 2) *
          (solNormG (k + 1) ((((m.val : ℝ) / (2 ^ N : ℝ)) + 1) / 2)) ^ α) := by
    rw [Finset.sum_add_distrib]
    have h1 := Fin.sum_univ_add (a := 2 ^ N) (b := 2 ^ N)
      (fun x : Fin (2 ^ N + 2 ^ N) =>
        solDensity (k + 1) (((Fin.cast hpow.symm x).val : ℝ) / (2 ^ (N + 1) : ℝ)) *
          (solNormG (k + 1) (((Fin.cast hpow.symm x).val : ℝ) / (2 ^ (N + 1) : ℝ))) ^ α)
    have h2 : ∑ x : Fin (2 ^ N + 2 ^ N),
        solDensity (k + 1) (((Fin.cast hpow.symm x).val : ℝ) / (2 ^ (N + 1) : ℝ)) *
          (solNormG (k + 1) (((Fin.cast hpow.symm x).val : ℝ) / (2 ^ (N + 1) : ℝ))) ^ α =
        ∑ j : Fin (2 ^ (N + 1)),
          solDensity (k + 1) ((j.val : ℝ) / (2 ^ (N + 1) : ℝ)) *
            (solNormG (k + 1) ((j.val : ℝ) / (2 ^ (N + 1) : ℝ))) ^ α :=
      Fintype.sum_equiv (finCongr hpow.symm) _ _ (fun _ => rfl)
    rw [← h2, h1]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun m _ => ?_
      have harg : (((Fin.cast hpow.symm (Fin.castAdd (2 ^ N) m)).val : ℝ) / (2 ^ (N + 1) : ℝ)) =
          ((m.val : ℝ) / (2 ^ N : ℝ)) / 2 := by
        simp only [Fin.val_cast, Fin.val_castAdd, pow_succ]; ring
      rw [harg]
    · refine Finset.sum_congr rfl fun m _ => ?_
      have harg : (((Fin.cast hpow.symm (Fin.natAdd (2 ^ N) m)).val : ℝ) / (2 ^ (N + 1) : ℝ)) =
          (((m.val : ℝ) / (2 ^ N : ℝ)) + 1) / 2 := by
        simp only [Fin.val_cast, Fin.val_natAdd, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
        have hne : (2 : ℝ) ^ N ≠ 0 := by positivity
        field_simp [hne]; ring
      rw [harg]
  rw [hpair]
  have h2pow : (1 / (2 ^ (N + 1) : ℝ)) = (1 / (2 ^ N : ℝ)) * (1 / 2) := by rw [pow_succ]; ring
  rw [h2pow, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  set ψ : ℝ := (m.val : ℝ) / (2 ^ N : ℝ)
  obtain ⟨hp, hm, hr1, hr2, _⟩ := (theorem_sol_binary_martingale_and_fourier_proj k).1 ψ
  have hg_nn : 0 ≤ solNormG k ψ := solNormG_nonneg_w271 k ψ
  have hg_p : solNormG (k + 1) (ψ / 2) = solNormG k ψ * ((1 + solDriftR k ψ) / 2) := by
    unfold solNormG; rw [hp, pow_succ]; ring
  have hg_m : solNormG (k + 1) ((ψ + 1) / 2) = solNormG k ψ * ((1 - solDriftR k ψ) / 2) := by
    unfold solNormG; rw [hm, pow_succ]; ring
  rw [hp, hm, hg_p, hg_m,
    Real.mul_rpow hg_nn (by linarith : 0 ≤ (1 + solDriftR k ψ) / 2),
    Real.mul_rpow hg_nn (by linarith : 0 ≤ (1 - solDriftR k ψ) / 2),
    Real.div_rpow (by linarith) (by norm_num),
    Real.div_rpow (by linarith) (by norm_num)]
  have h1p : (1 + solDriftR k ψ) * (1 + solDriftR k ψ) ^ α = (1 + solDriftR k ψ) ^ (1 + α) := by
    rw [Real.rpow_add' (by linarith) (by linarith), Real.rpow_one]
  have h1m : (1 - solDriftR k ψ) * (1 - solDriftR k ψ) ^ α = (1 - solDriftR k ψ) ^ (1 + α) := by
    rw [Real.rpow_add' (by linarith) (by linarith), Real.rpow_one]
  have h2a : (2 : ℝ) * (2 : ℝ) ^ α = (2 : ℝ) ^ (1 + α) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
  dsimp only [solPsiFrac]
  rw [← h1p, ← h1m, ← h2a]
  have h2ane : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  field_simp [h2ane]

/-- **Pillar 3, Theorem 9 (`theorem_sol_concave_cutoff_hvar_reduction`).**
1. Unconditional Concave Cutoff Lemma: for `0 < α ≤ 1/2` and `0 ≤ δ ≤ 1`,
   `1 - solPsiFrac α (1 - δ) ≥ (3 / 8) * min δ (2 * 8^(-(1/α)))`.
2. Master Fractional-Moment Reduction (`(H-Var_α) → (H-B1*)`): for ANY `B ≥ 1 / 160`,
   `α = 1 / (320 * B)`, `N₀ ≥ 2`, `L ≥ 1`, and `W ≥ 1` with `W ≤ L ^ 2`: if the scale-invariant
   variance ratio `(H-Var_α)` holds for all `1 ≤ k < L`, then with explicit `C`:
   - `solSpineExpect (N₀ + L) L (fun φ => (solNormG L φ)^α) ≤ C * (L : ℝ)^(-(3 / (64 * B)))`, AND
   - `solSpineExpect (N₀ + L) L (fun φ => if (W : ℝ)^(-5 : ℤ) < solNormG L φ then 1 else 0) ≤ C * (L : ℝ)^(-(1 / (64 * B)))`! -/
theorem theorem_sol_concave_cutoff_hvar_reduction :
    (∀ (α δ : ℝ), 0 < α → α ≤ 1 / 2 → 0 ≤ δ → δ ≤ 1 →
      1 - solPsiFrac α (1 - δ) ≥ (3 / 8 : ℝ) * min δ (2 * (8 : ℝ) ^ (-(1 / α)))) ∧
    (∀ (B : ℝ) (N₀ L W : ℕ), 1 / 160 ≤ B → 2 ≤ N₀ → 1 ≤ L → 1 ≤ W → W ≤ L ^ 2 →
      let α : ℝ := 1 / (320 * B)
      let t₀ : ℝ := 2 * (8 : ℝ) ^ (-(1 / α))
      let C : ℝ := (1 + (2 + t₀⁻¹) / (8 * B)) ^ (3 / (64 * B))
      (∀ k : ℕ, 1 ≤ k → k < L →
        solSpineExpect (N₀ + k) k (fun ψ => (solNormG k ψ) ^ α * solVar k ψ) ≤
          B * (k : ℝ) * solSpineExpect (N₀ + k) k (fun ψ => (solNormG k ψ) ^ α)) →
      solSpineExpect (N₀ + L) L (fun φ => (solNormG L φ) ^ α) ≤
        C * (L : ℝ) ^ (-(3 / (64 * B))) ∧
      solSpineExpect (N₀ + L) L (fun φ => if ((W : ℝ) ^ (-5 : ℤ)) < solNormG L φ then 1 else 0) ≤
        C * (L : ℝ) ^ (-(1 / (64 * B)))) := by
  refine ⟨fun α δ h1 h2 h3 h4 => concave_cutoff_lemma_w271 h1 h2 h3 h4, ?_⟩
  intro B N₀ L W hB hN0 hL hW hWL α t₀ C hHVar
  have hB_pos : 0 < B := by linarith
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_le : α ≤ 1 / 2 := by
    dsimp [α]; rw [div_le_iff₀ (by positivity)]; linarith
  have ht0_pos : 0 < t₀ := by dsimp [t₀]; positivity
  set M : ℕ → ℝ := fun k => solSpineExpect (N₀ + k) k (fun φ => (solNormG k φ) ^ α)
  have hM_nn : ∀ k, 0 ≤ M k := fun k =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (solDensity_nonneg_w271 k _) (Real.rpow_nonneg (solNormG_nonneg_w271 k _) _))
  set D₀ : ℝ := (2 + t₀⁻¹) / (8 * B)
  have hD0_pos : 0 < D₀ := by dsimp [D₀]; positivity
  set c : ℝ := 3 / (64 * B)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hstep : ∀ k : ℕ, 1 ≤ k → k < L → M (k + 1) ≤ M k * Real.exp (-c / ((k : ℝ) + D₀)) := by
    intro k hk1 hkL
    have hEq := solSpineExpect_step_rpow_w271 (N₀ + k) k α hα_pos
    have hM_eq : M (k + 1) = solSpineExpect (N₀ + k) k
        (fun ψ => (solNormG k ψ) ^ α * solPsiFrac α (solDriftR k ψ)) := by
      dsimp only [M]; rwa [show N₀ + (k + 1) = (N₀ + k) + 1 by omega]
    rw [hM_eq]
    have hpsi_ub : ∀ ψ : ℝ,
        solPsiFrac α (solDriftR k ψ) ≤ 1 - (3 / 8 : ℝ) / (8 * solVar k ψ + 2 + t₀⁻¹) := by
      intro ψ
      obtain ⟨_, _, hr1, hr2, _⟩ := (theorem_sol_binary_martingale_and_fourier_proj k).1 ψ
      have heven : solPsiFrac α (solDriftR k ψ) = solPsiFrac α |solDriftR k ψ| := by
        unfold solPsiFrac
        rcases le_or_gt 0 (solDriftR k ψ) with hnn | hlt
        · rw [abs_of_nonneg hnn]
        · rw [abs_of_neg hlt]; ring
      have hδ0 : 0 ≤ 1 - |solDriftR k ψ| := by rw [sub_nonneg, abs_le]; exact ⟨hr1, hr2⟩
      have hδ1 : 1 - |solDriftR k ψ| ≤ 1 := by linarith [abs_nonneg (solDriftR k ψ)]
      have hcut := concave_cutoff_lemma_w271 hα_pos hα_le hδ0 hδ1
      have hheis : 1 / (8 * solVar k ψ + 2) ≤ 1 - |solDriftR k ψ| := by
        have h := theorem_sol_discrete_heisenberg_spine_lower_bound.1 k (ψ / 2)
        simpa [show 2 * (ψ / 2) = ψ by ring] using h
      have hmin_ge : 1 / (8 * solVar k ψ + 2 + t₀⁻¹) ≤ min (1 - |solDriftR k ψ|) t₀ := by
        have hV_nn := solVar_nonneg_w271 k ψ
        refine le_min ?_ ?_
        · exact le_trans (one_div_le_one_div_of_le (by linarith) (by linarith [inv_pos.mpr ht0_pos])) hheis
        · rw [div_le_iff₀ (by linarith [inv_pos.mpr ht0_pos])]
          have h1 : t₀ * t₀⁻¹ = 1 := mul_inv_cancel₀ ht0_pos.ne'
          nlinarith [ht0_pos, hV_nn]
      rw [heven, show |solDriftR k ψ| = 1 - (1 - |solDriftR k ψ|) by ring]
      have h38 : (3 / 8 : ℝ) / (8 * solVar k ψ + 2 + t₀⁻¹) ≤ (3 / 8 : ℝ) * min (1 - |solDriftR k ψ|) t₀ := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hmin_ge (by norm_num)
      change (3 / 8 : ℝ) * min (1 - |solDriftR k ψ|) t₀ ≤ 1 - solPsiFrac α (1 - (1 - |solDriftR k ψ|)) at hcut
      linarith
    let wt : Fin (2 ^ (N₀ + k)) → ℝ := fun j =>
      (1 / (2 ^ (N₀ + k) : ℝ)) *
        (solDensity k ((j.val : ℝ) / (2 ^ (N₀ + k) : ℝ)) *
          (solNormG k ((j.val : ℝ) / (2 ^ (N₀ + k) : ℝ))) ^ α)
    let Wf : Fin (2 ^ (N₀ + k)) → ℝ := fun j =>
      8 * solVar k ((j.val : ℝ) / (2 ^ (N₀ + k) : ℝ)) + 2 + t₀⁻¹
    have hwt_nn : ∀ j, 0 ≤ wt j := fun j =>
      mul_nonneg (by positivity) (mul_nonneg (solDensity_nonneg_w271 k _)
        (Real.rpow_nonneg (solNormG_nonneg_w271 k _) _))
    have hWf_pos : ∀ j, 0 < Wf j := fun j => by
      dsimp only [Wf]; linarith [solVar_nonneg_w271 k ((j.val : ℝ) / (2 ^ (N₀ + k) : ℝ)), inv_pos.mpr ht0_pos]
    have hwt_sum : ∑ j, wt j = M k := by
      dsimp only [wt, M, solSpineExpect]; rw [← Finset.mul_sum]
    have hW_sum : ∑ j, wt j * Wf j ≤ (8 * B * (k : ℝ) + 2 + t₀⁻¹) * M k := by
      have hexp : ∑ j, wt j * Wf j =
          8 * solSpineExpect (N₀ + k) k (fun ψ => (solNormG k ψ) ^ α * solVar k ψ) +
          (2 + t₀⁻¹) * M k := by
        dsimp only [wt, Wf, M, solSpineExpect]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hexp]
      have hh := hHVar k hk1 hkL
      change solSpineExpect (N₀ + k) k (fun ψ => (solNormG k ψ) ^ α * solVar k ψ) ≤ B * (k : ℝ) * M k at hh
      linarith
    have hcs : (M k) ^ 2 ≤ (∑ j, wt j / Wf j) * (∑ j, wt j * Wf j) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (2 ^ (N₀ + k))))
        (fun j => Real.sqrt (wt j / Wf j)) (fun j => Real.sqrt (wt j * Wf j))
      have hlhs : ∑ j : Fin (2 ^ (N₀ + k)),
          Real.sqrt (wt j / Wf j) * Real.sqrt (wt j * Wf j) = M k := by
        rw [← hwt_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Real.sqrt_mul (div_nonneg (hwt_nn j) (hWf_pos j).le)]
        have hid : wt j / Wf j * (wt j * Wf j) = wt j ^ 2 := by
          field_simp [(hWf_pos j).ne']
        rw [hid, Real.sqrt_sq (hwt_nn j)]
      have hr1 : ∑ j : Fin (2 ^ (N₀ + k)), Real.sqrt (wt j / Wf j) ^ 2 = ∑ j, wt j / Wf j :=
        Finset.sum_congr rfl fun j _ => Real.sq_sqrt (div_nonneg (hwt_nn j) (hWf_pos j).le)
      have hr2 : ∑ j : Fin (2 ^ (N₀ + k)), Real.sqrt (wt j * Wf j) ^ 2 = ∑ j, wt j * Wf j :=
        Finset.sum_congr rfl fun j _ => Real.sq_sqrt (mul_nonneg (hwt_nn j) (hWf_pos j).le)
      rw [hlhs, hr1, hr2] at hsq; exact hsq
    have hinv_ge : M k / (8 * B * (k : ℝ) + 2 + t₀⁻¹) ≤ ∑ j, wt j / Wf j := by
      by_cases hM0 : M k = 0
      · rw [hM0, zero_div]; exact Finset.sum_nonneg fun j _ => div_nonneg (hwt_nn j) (hWf_pos j).le
      · have hMp : 0 < M k := lt_of_le_of_ne (hM_nn k) (Ne.symm hM0)
        have hden_pos : 0 < 8 * B * (k : ℝ) + 2 + t₀⁻¹ := by positivity
        rw [div_le_iff₀ hden_pos]
        have h1 : (M k) ^ 2 ≤ (∑ j, wt j / Wf j) * ((8 * B * (k : ℝ) + 2 + t₀⁻¹) * M k) :=
          le_trans hcs (mul_le_mul_of_nonneg_left hW_sum
            (Finset.sum_nonneg fun j _ => div_nonneg (hwt_nn j) (hWf_pos j).le))
        nlinarith
    have hstep_lin : solSpineExpect (N₀ + k) k (fun ψ => (solNormG k ψ) ^ α * solPsiFrac α (solDriftR k ψ)) ≤
        M k * (1 - (3 / 8 : ℝ) / (8 * B * (k : ℝ) + 2 + t₀⁻¹)) := by
      have h1 : solSpineExpect (N₀ + k) k (fun ψ => (solNormG k ψ) ^ α * solPsiFrac α (solDriftR k ψ)) ≤
          ∑ j, wt j * (1 - (3 / 8 : ℝ) / Wf j) := by
        unfold solSpineExpect
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have := hpsi_ub ((j.val : ℝ) / (2 ^ (N₀ + k) : ℝ))
        have hnn : 0 ≤ wt j := hwt_nn j
        calc (1 / (2 ^ (N₀ + k) : ℝ)) * (solDensity k _ * ((solNormG k _) ^ α * solPsiFrac α _))
            = wt j * solPsiFrac α _ := by dsimp [wt]; ring
          _ ≤ wt j * (1 - (3 / 8 : ℝ) / Wf j) := mul_le_mul_of_nonneg_left this hnn
      have h2 : ∑ j, wt j * (1 - (3 / 8 : ℝ) / Wf j) = M k - (3 / 8 : ℝ) * ∑ j, wt j / Wf j := by
        have hrew : ∀ j, wt j * (1 - (3 / 8 : ℝ) / Wf j) = wt j - (3 / 8 : ℝ) * (wt j / Wf j) :=
          fun _ => by ring
        simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, hwt_sum]
      rw [h2] at h1
      have h3 : M k * (1 - (3 / 8 : ℝ) / (8 * B * (k : ℝ) + 2 + t₀⁻¹)) =
          M k - (3 / 8 : ℝ) * (M k / (8 * B * (k : ℝ) + 2 + t₀⁻¹)) := by ring
      rw [h3]; linarith
    have hfrac : (3 / 8 : ℝ) / (8 * B * (k : ℝ) + 2 + t₀⁻¹) = c / ((k : ℝ) + D₀) := by
      dsimp only [c, D₀]
      have hne1 : 8 * B * (k : ℝ) + 2 + t₀⁻¹ ≠ 0 := by positivity
      have hne2 : (k : ℝ) + (2 + t₀⁻¹) / (8 * B) ≠ 0 := by positivity
      field_simp [hB_pos.ne', hne1, hne2]; ring
    have hexp_ge : 1 - c / ((k : ℝ) + D₀) ≤ Real.exp (-c / ((k : ℝ) + D₀)) := by
      have h := Real.add_one_le_exp (-c / ((k : ℝ) + D₀))
      have hrew : -c / ((k : ℝ) + D₀) + 1 = 1 - c / ((k : ℝ) + D₀) := by ring
      linarith
    calc _ ≤ M k * (1 - c / ((k : ℝ) + D₀)) := by rwa [hfrac] at hstep_lin
      _ ≤ M k * Real.exp (-c / ((k : ℝ) + D₀)) := mul_le_mul_of_nonneg_left hexp_ge (hM_nn k)
  have htel : ∀ n : ℕ, 1 ≤ n → n ≤ L → M n ≤ M 1 * (((1 + D₀) / ((n : ℝ) + D₀)) ^ c) := by
    intro n hn1 hnL
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp [div_self (by positivity : (1 : ℝ) + D₀ ≠ 0)]
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have ihm := ih hm1 (by omega)
        have hst := hstep m hm1 (by omega)
        have hlog_step : Real.exp (-c / ((m : ℝ) + D₀)) ≤
            (((m : ℝ) + D₀) / (((m + 1 : ℕ) : ℝ) + D₀)) ^ c := by
          have hmD_pos : 0 < (m : ℝ) + D₀ := by positivity
          have hm1D_pos : 0 < ((m + 1 : ℕ) : ℝ) + D₀ := by positivity
          rw [Real.rpow_def_of_pos (div_pos hmD_pos hm1D_pos)]
          apply Real.exp_le_exp.mpr
          have h1 : Real.log (((m + 1 : ℕ) : ℝ) + D₀) - Real.log ((m : ℝ) + D₀) ≤ 1 / ((m : ℝ) + D₀) := by
            rw [← Real.log_div hm1D_pos.ne' hmD_pos.ne']
            have hle := Real.log_le_sub_one_of_pos (div_pos hm1D_pos hmD_pos)
            have hsub : (((m + 1 : ℕ) : ℝ) + D₀) / ((m : ℝ) + D₀) - 1 = 1 / ((m : ℝ) + D₀) := by
              push_cast; field_simp [hmD_pos.ne']; ring
            linarith
          rw [Real.log_div hmD_pos.ne' hm1D_pos.ne']
          have hmul := mul_le_mul_of_nonneg_right (show -(1 / ((m : ℝ) + D₀)) ≤
              Real.log ((m : ℝ) + D₀) - Real.log (((m + 1 : ℕ) : ℝ) + D₀) by linarith) hc_pos.le
          have heq : -(1 / ((m : ℝ) + D₀)) * c = -c / ((m : ℝ) + D₀) := by ring
          linarith
        have hmul_pow : (((1 + D₀) / ((m : ℝ) + D₀)) ^ c) *
            (((m : ℝ) + D₀) / (((m + 1 : ℕ) : ℝ) + D₀)) ^ c =
            ((1 + D₀) / (((m + 1 : ℕ) : ℝ) + D₀)) ^ c := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          congr 1; field_simp [(by positivity : (m : ℝ) + D₀ ≠ 0)]
        calc M (m + 1) ≤ M m * Real.exp (-c / ((m : ℝ) + D₀)) := hst
          _ ≤ (M 1 * (((1 + D₀) / ((m : ℝ) + D₀)) ^ c)) *
              (((m : ℝ) + D₀) / (((m + 1 : ℕ) : ℝ) + D₀)) ^ c :=
              mul_le_mul ihm hlog_step (Real.exp_pos _).le (mul_nonneg (hM_nn 1) (by positivity))
          _ = M 1 * (((1 + D₀) / (((m + 1 : ℕ) : ℝ) + D₀)) ^ c) := by rw [mul_assoc, hmul_pow]
  have hM1_le1 : M 1 ≤ 1 := by
    have hparseval1 := (theorem_sol_spine_parseval_variance_and_tail_bound.1 (N₀ + 1) 1 (by omega)).1
    have hg1_le1 : ∀ φ : ℝ, (solNormG 1 φ) ^ α ≤ 1 := by
      intro φ
      refine Real.rpow_le_one (solNormG_nonneg_w271 1 φ) ?_ hα_pos.le
      unfold solNormG solDensity
      have h1 : ∑ s : Fin 2, Complex.normSq (solVec 1 φ s) ≤
          ∑ s : Fin 2, (Nat.choose 1 s.val : ℝ) ^ 2 / (2 : ℝ) ^ 1 :=
        Finset.sum_le_sum fun s _ => normSq_solVec_le_choose_sq_w271 1 φ s
      rw [← Finset.sum_div, sum_choose_sq_w271] at h1
      have h2 : ((Nat.choose (2 * 1) 1 : ℝ) / (2 : ℝ) ^ 1) = 1 := by norm_num
      rw [h2] at h1
      rw [div_le_one (by positivity)]; linarith
    calc M 1 ≤ solSpineExpect (N₀ + 1) 1 (fun _ => 1) := by
          unfold M solSpineExpect
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
          rw [mul_one]
          exact mul_le_of_le_one_right (solDensity_nonneg_w271 1 _) (hg1_le1 _)
      _ = 1 := hparseval1
  have hML_bound : M L ≤ C * (L : ℝ) ^ (-c) := by
    have h1 := htel L hL le_rfl
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hdiv_le : ((1 + D₀) / ((L : ℝ) + D₀)) ^ c ≤ C * (L : ℝ) ^ (-c) := by
      have hle_base : (1 + D₀) / ((L : ℝ) + D₀) ≤ (1 + D₀) / (L : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hL_pos (by linarith)
      calc ((1 + D₀) / ((L : ℝ) + D₀)) ^ c
          ≤ ((1 + D₀) / (L : ℝ)) ^ c := Real.rpow_le_rpow (by positivity) hle_base hc_pos.le
        _ = (1 + D₀) ^ c / (L : ℝ) ^ c := Real.div_rpow (by positivity) hL_pos.le c
        _ = C * (L : ℝ) ^ (-c) := by
            rw [Real.rpow_neg hL_pos.le, div_eq_mul_inv]
    calc M L ≤ 1 * (((1 + D₀) / ((L : ℝ) + D₀)) ^ c) :=
          le_trans h1 (mul_le_mul_of_nonneg_right hM1_le1 (by positivity))
      _ = ((1 + D₀) / ((L : ℝ) + D₀)) ^ c := one_mul _
      _ ≤ C * (L : ℝ) ^ (-c) := hdiv_le
  refine ⟨hML_bound, ?_⟩
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hmarkov : solSpineExpect (N₀ + L) L (fun φ => if ((W : ℝ) ^ (-5 : ℤ)) < solNormG L φ then 1 else 0) ≤
      (W : ℝ) ^ (5 * α) * M L := by
    unfold M solSpineExpect
    rw [← mul_assoc, mul_comm ((W : ℝ) ^ (5 * α)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    set φ := (j.val : ℝ) / (2 ^ (N₀ + L) : ℝ)
    dsimp only
    split_ifs with hgt
    · rw [mul_one]
      have h1 : (1 : ℝ) ≤ (W : ℝ) ^ (5 * α) * (solNormG L φ) ^ α := by
        have hpow_gt : ((W : ℝ) ^ (-5 : ℤ)) ^ α ≤ (solNormG L φ) ^ α :=
          Real.rpow_le_rpow (by positivity) hgt.le hα_pos.le
        have hcancel : (W : ℝ) ^ (5 * α) * ((W : ℝ) ^ (-5 : ℤ)) ^ α = 1 := by
          rw [← Real.rpow_intCast, ← Real.rpow_mul hW_pos.le, ← Real.rpow_add hW_pos]
          have : 5 * α + (-5 : ℤ) * α = 0 := by push_cast; ring
          rw [this, Real.rpow_zero]
        calc (1 : ℝ) = (W : ℝ) ^ (5 * α) * ((W : ℝ) ^ (-5 : ℤ)) ^ α := hcancel.symm
          _ ≤ (W : ℝ) ^ (5 * α) * (solNormG L φ) ^ α :=
              mul_le_mul_of_nonneg_left hpow_gt (by positivity)
      calc solDensity L φ = solDensity L φ * 1 := (mul_one _).symm
        _ ≤ solDensity L φ * ((W : ℝ) ^ (5 * α) * (solNormG L φ) ^ α) :=
            mul_le_mul_of_nonneg_left h1 (solDensity_nonneg_w271 L φ)
        _ = (W : ℝ) ^ (5 * α) * (solDensity L φ * (solNormG L φ) ^ α) := by ring
    · rw [mul_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (solDensity_nonneg_w271 L φ)
        (Real.rpow_nonneg (solNormG_nonneg_w271 L φ) _))
  have hW_pow_le : (W : ℝ) ^ (5 * α) ≤ (L : ℝ) ^ (10 * α) := by
    have hWL_r : (W : ℝ) ≤ (L : ℝ) ^ (2 : ℕ) := by exact_mod_cast hWL
    calc (W : ℝ) ^ (5 * α) ≤ ((L : ℝ) ^ (2 : ℕ)) ^ (5 * α) :=
          Real.rpow_le_rpow hW_pos.le hWL_r (by positivity)
      _ = (L : ℝ) ^ (10 * α) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; congr 1; push_cast; ring
  have hexp_comb : (L : ℝ) ^ (10 * α) * (L : ℝ) ^ (-c) = (L : ℝ) ^ (-(1 / (64 * B))) := by
    rw [← Real.rpow_add hL_pos]; congr 1; dsimp only [α, c]; field_simp [hB_pos.ne']; ring
  calc _ ≤ (W : ℝ) ^ (5 * α) * (C * (L : ℝ) ^ (-c)) :=
        le_trans hmarkov (mul_le_mul_of_nonneg_left hML_bound (by positivity))
    _ ≤ (L : ℝ) ^ (10 * α) * (C * (L : ℝ) ^ (-c)) :=
        mul_le_mul_of_nonneg_right hW_pow_le (by positivity)
    _ = C * ((L : ℝ) ^ (10 * α) * (L : ℝ) ^ (-c)) := by ring
    _ = C * (L : ℝ) ^ (-(1 / (64 * B))) := by rw [hexp_comb]

/-! ### Explicit Deterministic `φ_* = 1 / (2 * 3^M)` Anti-Peak Refutation -/

/-- **Pillar 3, Theorem 10 (`theorem_sol_phi_star_deterministic_antipeak_refutation`).**
For EVERY `L ≥ 1`, `M ≥ L + 2`, and `S_max ≥ M`, the explicit deterministic frequency
`φ_* = 1 / (2 * 3^M)` lies strictly inside the `φ = 0` coherent peak yet drives ALL modes `s ≥ M`
to `-1`:
1. `0 < φ_*` and `|φ_*| < (2 : ℝ)^(-(L : ℤ))` (`φ_* < 2^{-L}`),
2. `solNormG L φ_* ≥ (1 / 4) * solNormG L 0` (coherent peak mass preserved),
3. `∀ s ≥ M, Real.cos (2 * Real.pi * (3 : ℝ)^s * φ_*) = -1`,
4. `solY S_max φ_* ≤ (M : ℝ) - ((S_max - M : ℕ) : ℝ)` (arbitrarily large negative as `S_max → ∞`,
   refuting pointwise lower bounds on `Y` from `f_L`). -/
theorem theorem_sol_phi_star_deterministic_antipeak_refutation
    (L M S_max : ℕ) (_hL : 1 ≤ L) (hML : L + 2 ≤ M) (hSM : M ≤ S_max) :
    let φStar : ℝ := 1 / (2 * (3 : ℝ) ^ M)
    0 < φStar ∧
    |φStar| < (2 : ℝ) ^ (-(L : ℤ)) ∧
    (1 / 4 : ℝ) * solNormG L 0 ≤ solNormG L φStar ∧
    (∀ s : ℕ, M ≤ s → Real.cos (2 * Real.pi * (3 : ℝ) ^ s * φStar) = -1) ∧
    solY S_max φStar ≤ (M : ℝ) - ((S_max - M : ℕ) : ℝ) := by
  intro φStar
  have hφ_pos : 0 < φStar := by dsimp [φStar]; positivity
  have hφ_lt : |φStar| < (2 : ℝ) ^ (-(L : ℤ)) := by
    rw [abs_of_pos hφ_pos, zpow_neg, zpow_natCast, ← one_div]
    dsimp only [φStar]
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    have h2lt3 : (2 : ℝ) ^ L ≤ (3 : ℝ) ^ M := by
      calc (2 : ℝ) ^ L ≤ (3 : ℝ) ^ L := pow_le_pow_left₀ (by norm_num) (by norm_num) L
        _ ≤ (3 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [show (0 : ℝ) < (3 : ℝ) ^ M by positivity]
  have hpeak : (1 / 4 : ℝ) * solNormG L 0 ≤ solNormG L φStar := by
    unfold solNormG solDensity
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [normSq_solVec_zero_w271, solVec_eq_path_sum_w271]
    set W_s := Finset.univ.filter (fun w : Fin L → Bool => countTrue w = s.val)
    have hre_ge : ((1 / Real.sqrt 2 : ℝ) ^ L) * ((Nat.choose L s.val : ℝ) / 2) ≤
        ((((1 / Real.sqrt 2 : ℝ) ^ L : ℝ) : ℂ) *
          ∑ w ∈ W_s, eTorusW270 (-((solWordFreq L w : ℝ) * φStar))).re := by
      rw [Complex.re_ofReal_mul, Complex.re_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hterm : ∀ w ∈ W_s, (1 / 2 : ℝ) ≤ (eTorusW270 (-((solWordFreq L w : ℝ) * φStar))).re := by
        intro w _
        have hre_cos : (eTorusW270 (-((solWordFreq L w : ℝ) * φStar))).re =
            Real.cos (2 * Real.pi * (solWordFreq L w : ℝ) * φStar) := by
          unfold eTorusW270
          have harg : 2 * (Real.pi : ℂ) * Complex.I * ((-((solWordFreq L w : ℝ) * φStar) : ℝ) : ℂ) =
              ((-(2 * Real.pi * (solWordFreq L w : ℝ) * φStar) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [harg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
        rw [hre_cos]
        have hθ_nn : 0 ≤ 2 * Real.pi * (solWordFreq L w : ℝ) * φStar := by positivity
        have hθ_le : 2 * Real.pi * (solWordFreq L w : ℝ) * φStar ≤ Real.pi / 3 := by
          have hf_lt : (solWordFreq L w : ℝ) < (3 : ℝ) ^ L := by
            exact_mod_cast solWordFreq_lt_three_pow L w
          have h3M : (9 : ℝ) * (3 : ℝ) ^ L ≤ (3 : ℝ) ^ M := by
            calc (9 : ℝ) * (3 : ℝ) ^ L = (3 : ℝ) ^ (L + 2) := by rw [pow_add]; ring
              _ ≤ (3 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hML
          dsimp only [φStar]
          have h1 : 2 * Real.pi * (solWordFreq L w : ℝ) * (1 / (2 * (3 : ℝ) ^ M)) =
              Real.pi * ((solWordFreq L w : ℝ) / (3 : ℝ) ^ M) := by ring
          rw [h1]
          have h2 : (solWordFreq L w : ℝ) / (3 : ℝ) ^ M ≤ 1 / 3 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          nlinarith [Real.pi_pos]
        rw [← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨hθ_nn, le_trans hθ_le (by linarith [Real.pi_pos])⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ_le
      calc (Nat.choose L s.val : ℝ) / 2
          = ∑ _w ∈ W_s, (1 / 2 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, card_countTrue_eq_choose_w271]; ring
        _ ≤ ∑ w ∈ W_s, (eTorusW270 (-((solWordFreq L w : ℝ) * φStar))).re :=
              Finset.sum_le_sum hterm
    have hnsq_ge : ∀ z : ℂ, (z.re) ^ 2 ≤ Complex.normSq z := fun z => by
      rw [Complex.normSq_apply]; nlinarith
    have hsq := pow_le_pow_left₀ (by positivity) hre_ge 2
    have hpow_sq : ((1 / Real.sqrt 2 : ℝ) ^ L) ^ 2 = 1 / (2 : ℝ) ^ L := by
      rw [← pow_mul, mul_comm L 2, pow_mul, div_pow, one_pow,
        Real.sq_sqrt (by norm_num), one_div, inv_pow, one_div]
    calc (1 / 4 : ℝ) * ((Nat.choose L s.val : ℝ) ^ 2 / (2 : ℝ) ^ L)
        = (((1 / Real.sqrt 2 : ℝ) ^ L) * ((Nat.choose L s.val : ℝ) / 2)) ^ 2 := by
            rw [mul_pow, hpow_sq]; ring
      _ ≤ _ := le_trans hsq (hnsq_ge _)
  have hcos_neg1 : ∀ s : ℕ, M ≤ s → Real.cos (2 * Real.pi * (3 : ℝ) ^ s * φStar) = -1 := by
    intro s hs
    have hodd : Odd (3 ^ (s - M)) := Odd.pow ⟨1, by norm_num⟩
    rcases hodd with ⟨q, hq⟩
    have hpow_div : (3 : ℝ) ^ s * φStar = ((3 ^ (s - M) : ℕ) : ℝ) / 2 := by
      dsimp only [φStar]
      have hsplit : (3 : ℝ) ^ s = (3 : ℝ) ^ (s - M) * (3 : ℝ) ^ M := by
        rw [← pow_add, Nat.sub_add_cancel hs]
      rw [hsplit, Nat.cast_pow, Nat.cast_ofNat]
      have hne : (3 : ℝ) ^ M ≠ 0 := by positivity
      field_simp [hne]
    have harg : 2 * Real.pi * (3 : ℝ) ^ s * φStar = Real.pi + (q : ℝ) * (2 * Real.pi) := by
      rw [mul_assoc, hpow_div, hq]; push_cast; ring
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
  have hY_le : solY S_max φStar ≤ (M : ℝ) - ((S_max - M : ℕ) : ℝ) := by
    unfold solY
    have hsplit : Finset.range S_max = Finset.range M ∪ Finset.Ico M S_max := by
      ext s; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range M) (Finset.Ico M S_max) := by
      rw [Finset.disjoint_left]; intro s h1 h2
      have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
    rw [hsplit, Finset.sum_union hdisj]
    have h1 : ∑ s ∈ Finset.range M, Real.cos (2 * Real.pi * (3 : ℝ) ^ s * φStar) ≤ (M : ℝ) := by
      calc _ ≤ ∑ _s ∈ Finset.range M, (1 : ℝ) := Finset.sum_le_sum fun _ _ => Real.cos_le_one _
        _ = (M : ℝ) := by simp
    have h2 : ∑ s ∈ Finset.Ico M S_max, Real.cos (2 * Real.pi * (3 : ℝ) ^ s * φStar) =
        -((S_max - M : ℕ) : ℝ) := by
      rw [Finset.sum_congr rfl fun s hs => hcos_neg1 s (Finset.mem_Ico.mp hs).1]
      simp [Nat.card_Ico]
    linarith
  exact ⟨hφ_pos, hφ_lt, hpeak, hcos_neg1, hY_le⟩

end Pillar3HeisenbergSpineSOL

end Collatz.Wave271

#print axioms Collatz.Wave271.theorem_bit_by_bit_cs_odd_haar_martingale
#print axioms Collatz.Wave271.theorem_doob_h_transform_ballot_sandwich
#print axioms Collatz.Wave271.theorem_nine_fold_amgm_and_polylog_exceptional_horizons
#print axioms Collatz.Wave271.theorem_three_distance_cf_clean_arc_gap_L_over_6
#print axioms Collatz.Wave271.theorem_universal_single_clean_arc_cycle_wall
#print axioms Collatz.Wave271.corollary_near_minimum_sturmian_arc_prohibition
#print axioms Collatz.Wave271.theorem_sol_discrete_heisenberg_spine_lower_bound
#print axioms Collatz.Wave271.theorem_sol_spine_parseval_variance_and_tail_bound
#print axioms Collatz.Wave271.theorem_sol_concave_cutoff_hvar_reduction
#print axioms Collatz.Wave271.theorem_sol_phi_star_deterministic_antipeak_refutation
