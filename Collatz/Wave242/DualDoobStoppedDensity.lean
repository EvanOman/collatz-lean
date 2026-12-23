import Collatz.Wave241.LogDensityBridge

/-!
# Module 4: Discrete Uniform Integrability, Discrete Dual Doob Weak-(1,1) Maximal
# Inequality, Renewal Occupation Second Moment, and Uniform Tail Bound on `H_{L, N}`

All proofs are 100% discrete on finite cyclic rings `ZMod (3^N)` and `Fin N → ℕ`
(zero continuous measure theory, fully kernel-verified, zero custom axioms).

Depends only on `Collatz.Wave241.LogDensityBridge` and passes `(h_tao : TaoProp114)`
explicitly as a hypothesis.
-/

namespace Syracuse3Adic

open scoped BigOperators
open Classical
open Collatz.Theory

/-! ## Section 1: Discrete Uniform Integrability of `h_m` from `TaoProp114` -/

/-- Pointwise trivial upper bound `h_m m z ≤ 3^m` from nonnegativity and normalization. -/
theorem h_m_le_three_pow (m : ℕ) (z : ZMod (3 ^ m)) : h_m m z ≤ (3 : ℝ) ^ m := by
  calc h_m m z
      ≤ ∑ w : ZMod (3 ^ m), h_m m w :=
        Finset.single_le_sum (fun w _ => h_m_nonneg m w) (Finset.mem_univ z)
    _ = (3 : ℝ) ^ m := h_m_sum_eq m

/-- Discrete uniform integrability of the sequence `(h_n)_{n ≥ 1}` directly from `TaoProp114`:
for every `ε > 0`, there exists `δ > 0` such that for all `n ≥ 1` and every `E : Finset (ZMod (3^n))`
with `|E| / 3^n ≤ δ`, we have `3^{-n} ∑_{y ∈ E} h_n(y) ≤ ε`. -/
theorem discrete_uniform_integrability (h_tao : TaoProp114) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ n : ℕ, 1 ≤ n → ∀ E : Finset (ZMod (3 ^ n)),
        (E.card : ℝ) / (3 : ℝ) ^ n ≤ δ →
        ((3 : ℝ) ^ n)⁻¹ * ∑ y ∈ E, h_m n y ≤ ε := by
  obtain ⟨C, hC_nonneg, hosc⟩ := h_tao
  intro ε hε
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (2 * C / ε)
  set m : ℕ := max 1 m₀
  have hm_ge1 : 1 ≤ m := le_max_left 1 m₀
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hCm : C / (m : ℝ) ^ 3 ≤ ε / 2 := by
    have hm_gt : 2 * C / ε < (m : ℝ) := lt_of_lt_of_le hm₀ (by exact_mod_cast le_max_right 1 m₀)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
    have hm_le_cube : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
      have h1 : (m : ℝ) * 1 ≤ (m : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_left hm1 hm_pos.le
      have h2 : (m : ℝ) * (m : ℝ) * 1 ≤ (m : ℝ) * (m : ℝ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hm1 (by positivity)
      linarith [show (m : ℝ) ^ 3 = (m : ℝ) * (m : ℝ) * (m : ℝ) by ring]
    have hC_lt : 2 * C < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm_gt
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  set δ : ℝ := ε / (2 * (3 : ℝ) ^ m)
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, ?_⟩
  intro n _hn E hE
  have hE_card : (E.card : ℝ) * ((3 : ℝ) ^ n)⁻¹ ≤ δ := by
    rwa [div_eq_mul_inv] at hE
  by_cases hmn : m ≤ n
  · have hpt : ∀ y ∈ E, h_m n y ≤ (3 : ℝ) ^ m + |h_m n y - h_m m (ZMod.cast y)| := by
      intro y _
      have h1 : h_m m (ZMod.cast y) ≤ (3 : ℝ) ^ m := h_m_le_three_pow m (ZMod.cast y)
      have h2 : h_m n y - h_m m (ZMod.cast y) ≤ |h_m n y - h_m m (ZMod.cast y)| := le_abs_self _
      linarith
    have hsum1 : ∑ y ∈ E, h_m n y ≤
        (E.card : ℝ) * (3 : ℝ) ^ m + ∑ y ∈ E, |h_m n y - h_m m (ZMod.cast y)| := by
      calc ∑ y ∈ E, h_m n y
          ≤ ∑ y ∈ E, ((3 : ℝ) ^ m + |h_m n y - h_m m (ZMod.cast y)|) := Finset.sum_le_sum hpt
        _ = ∑ _y ∈ E, (3 : ℝ) ^ m + ∑ y ∈ E, |h_m n y - h_m m (ZMod.cast y)| := Finset.sum_add_distrib
        _ = (E.card : ℝ) * (3 : ℝ) ^ m + ∑ y ∈ E, |h_m n y - h_m m (ZMod.cast y)| := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hsum2 : ∑ y ∈ E, |h_m n y - h_m m (ZMod.cast y)| ≤
        ∑ y : ZMod (3 ^ n), |h_m n y - h_m m (ZMod.cast y)| :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => abs_nonneg _)
    have hterm1 : ((3 : ℝ) ^ n)⁻¹ * ((E.card : ℝ) * (3 : ℝ) ^ m) ≤ ε / 2 := by
      have hmul : ((3 : ℝ) ^ n)⁻¹ * ((E.card : ℝ) * (3 : ℝ) ^ m) =
          ((E.card : ℝ) * ((3 : ℝ) ^ n)⁻¹) * (3 : ℝ) ^ m := by ring
      rw [hmul]
      calc ((E.card : ℝ) * ((3 : ℝ) ^ n)⁻¹) * (3 : ℝ) ^ m
          ≤ δ * (3 : ℝ) ^ m := mul_le_mul_of_nonneg_right hE_card (by positivity)
        _ = ε / 2 := by dsimp only [δ]; field_simp
    have hterm2 : ((3 : ℝ) ^ n)⁻¹ * ∑ y : ZMod (3 ^ n), |h_m n y - h_m m (ZMod.cast y)| ≤ ε / 2 :=
      (hosc m n hm_ge1 hmn).trans hCm
    calc ((3 : ℝ) ^ n)⁻¹ * ∑ y ∈ E, h_m n y
        ≤ ((3 : ℝ) ^ n)⁻¹ * ((E.card : ℝ) * (3 : ℝ) ^ m +
            ∑ y : ZMod (3 ^ n), |h_m n y - h_m m (ZMod.cast y)|) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith
      _ = ((3 : ℝ) ^ n)⁻¹ * ((E.card : ℝ) * (3 : ℝ) ^ m) +
            ((3 : ℝ) ^ n)⁻¹ * ∑ y : ZMod (3 ^ n), |h_m n y - h_m m (ZMod.cast y)| := by ring
      _ ≤ ε / 2 + ε / 2 := add_le_add hterm1 hterm2
      _ = ε := by ring
  · have hle : n ≤ m := by omega
    have h3le : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hle
    have hsum1 : ∑ y ∈ E, h_m n y ≤ (E.card : ℝ) * (3 : ℝ) ^ m := by
      calc ∑ y ∈ E, h_m n y
          ≤ ∑ _y ∈ E, (3 : ℝ) ^ m := Finset.sum_le_sum (fun y _ => (h_m_le_three_pow n y).trans h3le)
        _ = (E.card : ℝ) * (3 : ℝ) ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
    calc ((3 : ℝ) ^ n)⁻¹ * ∑ y ∈ E, h_m n y
        ≤ ((3 : ℝ) ^ n)⁻¹ * ((E.card : ℝ) * (3 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left hsum1 (by positivity)
      _ = ((E.card : ℝ) * ((3 : ℝ) ^ n)⁻¹) * (3 : ℝ) ^ m := by ring
      _ ≤ δ * (3 : ℝ) ^ m := mul_le_mul_of_nonneg_right hE_card (by positivity)
      _ = ε / 2 := by dsimp only [δ]; field_simp
      _ ≤ ε := by linarith

/-! ## Section 2: Discrete Martingale Conditional Expectation & Doob Weak-(1,1) on `ZMod (3^N)` -/

/-- Fiber of `proj3 : ZMod (3^N) → ZMod (3^n)` over `z : ZMod (3^n)`. -/
def fiber3 {n N : ℕ} (hn : n ≤ N) (z : ZMod (3 ^ n)) : Finset (ZMod (3 ^ N)) :=
  Finset.univ.filter (fun y : ZMod (3 ^ N) => proj3 hn y = z)

theorem proj3_comp {k n N : ℕ} (hkn : k ≤ n) (hnN : n ≤ N) (y : ZMod (3 ^ N)) :
    proj3 hkn (proj3 hnN y) = proj3 (hkn.trans hnN) y := by
  have hy : (y.val : ZMod (3 ^ N)) = y := ZMod.natCast_zmod_val y
  rw [← hy, map_natCast, map_natCast, map_natCast]

theorem proj3_self (N : ℕ) (y : ZMod (3 ^ N)) : proj3 (le_refl N) y = y := by
  rw [proj3_eq_cast, ZMod.cast_id]

theorem proj3_eq_iff_mod {n N : ℕ} (hn : n ≤ N) (y : ZMod (3 ^ N)) (z : ZMod (3 ^ n)) :
    proj3 hn y = z ↔ y.val % 3 ^ n = z.val := by
  have hcast : proj3 hn y = (y.val : ZMod (3 ^ n)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val y]
    rw [map_natCast]
  rw [hcast]
  constructor
  · intro h
    have hval := congrArg ZMod.val h
    rwa [ZMod.val_natCast] at hval
  · intro h
    apply ZMod.val_injective (3 ^ n)
    rw [ZMod.val_natCast]
    exact h

/-- Every fiber of `proj3 : ZMod (3^N) → ZMod (3^n)` has exact cardinality `3 ^ (N - n)`. -/
theorem card_fiber3 {n N : ℕ} (hn : n ≤ N) (z : ZMod (3 ^ n)) :
    (fiber3 hn z).card = 3 ^ (N - n) := by
  let f : ℕ → ZMod (3 ^ N) := fun q => ((z.val + q * 3 ^ n : ℕ) : ZMod (3 ^ N))
  have hpow : 3 ^ n * 3 ^ (N - n) = 3 ^ N := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  have hz_lt : z.val < 3 ^ n := ZMod.val_lt z
  have hbij : Finset.image f (Finset.range (3 ^ (N - n))) = fiber3 hn z := by
    ext y
    simp only [Finset.mem_image, Finset.mem_range, fiber3, Finset.mem_filter, Finset.mem_univ,
      true_and, proj3_eq_iff_mod]
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hlt : z.val + q * 3 ^ n < 3 ^ N := by
        have : (q + 1) * 3 ^ n ≤ 3 ^ (N - n) * 3 ^ n := Nat.mul_le_mul_right _ (by omega)
        nlinarith [hpow]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hz_lt]
    · intro hmod
      refine ⟨y.val / 3 ^ n, ?_, ?_⟩
      · have hylt : y.val < 3 ^ (N - n) * 3 ^ n := by rw [mul_comm, hpow]; exact ZMod.val_lt y
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      · have hrec : z.val + (y.val / 3 ^ n) * 3 ^ n = y.val := by
          have := Nat.mod_add_div y.val (3 ^ n)
          rw [hmod] at this
          linarith
        dsimp only [f]
        rw [hrec, ZMod.natCast_zmod_val]
  rw [← hbij, Finset.card_image_of_injOn, Finset.card_range]
  intro q₁ hq₁ q₂ hq₂ heq
  simp only [Finset.coe_range, Set.mem_Iio] at hq₁ hq₂
  have hlt1 : z.val + q₁ * 3 ^ n < 3 ^ N := by
    have : (q₁ + 1) * 3 ^ n ≤ 3 ^ (N - n) * 3 ^ n := Nat.mul_le_mul_right _ (by omega)
    nlinarith [hpow]
  have hlt2 : z.val + q₂ * 3 ^ n < 3 ^ N := by
    have : (q₂ + 1) * 3 ^ n ≤ 3 ^ (N - n) * 3 ^ n := Nat.mul_le_mul_right _ (by omega)
    nlinarith [hpow]
  have hval := congrArg ZMod.val heq
  dsimp only [f] at hval
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
  have hmul : q₁ * 3 ^ n = q₂ * 3 ^ n := by omega
  exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul

/-- Discrete conditional expectation `E[f | F_n](z)` on `ZMod (3^N)` for `n ≤ N`. -/
noncomputable def condExp3 {n N : ℕ} (hn : n ≤ N) (f : ZMod (3 ^ N) → ℝ) (z : ZMod (3 ^ n)) : ℝ :=
  ((3 : ℝ) ^ (N - n))⁻¹ * ∑ y ∈ fiber3 hn z, f y

theorem condExp3_nonneg {n N : ℕ} (hn : n ≤ N) {f : ZMod (3 ^ N) → ℝ}
    (hf : ∀ y, 0 ≤ f y) (z : ZMod (3 ^ n)) : 0 ≤ condExp3 hn f z :=
  mul_nonneg (by positivity) (Finset.sum_nonneg (fun y _ => hf y))

theorem condExp3_le_one {n N : ℕ} (hn : n ≤ N) {f : ZMod (3 ^ N) → ℝ}
    (hf : ∀ y, f y ≤ 1) (z : ZMod (3 ^ n)) : condExp3 hn f z ≤ 1 := by
  unfold condExp3
  calc ((3 : ℝ) ^ (N - n))⁻¹ * ∑ y ∈ fiber3 hn z, f y
      ≤ ((3 : ℝ) ^ (N - n))⁻¹ * ∑ _y ∈ fiber3 hn z, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun y _ => hf y)) (by positivity)
    _ = ((3 : ℝ) ^ (N - n))⁻¹ * ((fiber3 hn z).card : ℝ) := by simp
    _ = ((3 : ℝ) ^ (N - n))⁻¹ * (3 : ℝ) ^ (N - n) := by rw [card_fiber3 hn z]; push_cast; rfl
    _ = 1 := inv_mul_cancel₀ (by positivity)

/-- Sum over `ZMod (3^N)` decomposed by fibers of `proj3 hn`. -/
theorem sum_univ_eq_sum_fiber3 {n N : ℕ} (hn : n ≤ N) (g : ZMod (3 ^ N) → ℝ) :
    ∑ y : ZMod (3 ^ N), g y = ∑ z : ZMod (3 ^ n), ∑ y ∈ fiber3 hn z, g y := by
  have hpart : (Finset.univ : Finset (ZMod (3 ^ N))) =
      Finset.univ.biUnion (fun z : ZMod (3 ^ n) => fiber3 hn z) := by
    ext y
    simp only [Finset.mem_univ, Finset.mem_biUnion, fiber3, Finset.mem_filter, true_and, true_iff]
    exact ⟨proj3 hn y, rfl⟩
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion]
  intro z₁ _ z₂ _ hne
  show Disjoint (fiber3 hn z₁) (fiber3 hn z₂)
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  simp only [fiber3, Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
  exact hne (hy1.symm.trans hy2)

/-- Predicate: the discrete martingale maximal function `max_{1 ≤ n ≤ N} E[f | F_n](y)` exceeds `lam`. -/
def ExceedsMax (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (lam : ℝ) (y : ZMod (3 ^ N)) : Prop :=
  ∃ n : ℕ, ∃ hn : n ≤ N, 1 ≤ n ∧ lam < condExp3 hn f (proj3 hn y)

/-- **Discrete Doob Weak-(1,1) Maximal Inequality** on the finite `3`-adic tree `ZMod (3^N)`:
for any nonnegative `f : ZMod (3^N) → ℝ` and `lam > 0`,
`lam * |{f* > lam}| ≤ ∑ y, f y`. -/
theorem discrete_doob_weak_one_one {N : ℕ} (f : ZMod (3 ^ N) → ℝ) (hf : ∀ y, 0 ≤ f y)
    {lam : ℝ} (_hlam : 0 < lam) :
    lam * ((Finset.univ.filter (ExceedsMax N f lam)).card : ℝ) ≤ ∑ y : ZMod (3 ^ N), f y := by
  let B : Finset (ZMod (3 ^ N)) := Finset.univ.filter (ExceedsMax N f lam)
  let firstLvl (y : ZMod (3 ^ N)) (n : ℕ) : Prop :=
    ∃ hn : n ≤ N, 1 ≤ n ∧ lam < condExp3 hn f (proj3 hn y) ∧
      ∀ k : ℕ, ∀ hk : k < n, 1 ≤ k → condExp3 (hk.le.trans hn) f (proj3 (hk.le.trans hn) y) ≤ lam
  let Bn (n : ℕ) : Finset (ZMod (3 ^ N)) := Finset.univ.filter (fun y => firstLvl y n)
  have hpart : B = (Finset.Icc 1 N).biUnion Bn := by
    ext y
    simp only [B, Bn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Icc]
    constructor
    · intro hEx
      let n := Nat.find hEx
      have hn_spec : ∃ hn : n ≤ N, 1 ≤ n ∧ lam < condExp3 hn f (proj3 hn y) := Nat.find_spec hEx
      obtain ⟨hnN, hn1, hgt⟩ := hn_spec
      refine ⟨n, ⟨hn1, hnN⟩, hnN, hn1, hgt, ?_⟩
      intro k hkn hk1
      by_contra hlt
      push Not at hlt
      exact Nat.find_min hEx hkn ⟨hkn.le.trans hnN, hk1, hlt⟩
    · rintro ⟨n, _, hnN, hn1, hgt, _⟩
      exact ⟨n, hnN, hn1, hgt⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 N) : Set ℕ) Bn := by
    intro m _ n _ hne
    show Disjoint (Bn m) (Bn n)
    rw [Finset.disjoint_left]
    intro y hm hn
    simp only [Bn, Finset.mem_filter, Finset.mem_univ, true_and] at hm hn
    obtain ⟨hmN, hm1, hm_gt, hm_min⟩ := hm
    obtain ⟨hnN, hn1, hn_gt, hn_min⟩ := hn
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hn_min m hlt hm1; linarith
    · have := hm_min n hgt hn1; linarith
  have hlevel : ∀ n ∈ Finset.Icc 1 N, lam * ((Bn n).card : ℝ) ≤ ∑ y ∈ Bn n, f y := by
    intro n hn_mem
    rw [Finset.mem_Icc] at hn_mem
    have hnN : n ≤ N := hn_mem.2
    have hn1 : 1 ≤ n := hn_mem.1
    let Zn : Finset (ZMod (3 ^ n)) := Finset.univ.filter (fun z : ZMod (3 ^ n) =>
      lam < condExp3 hnN f z ∧
      ∀ k : ℕ, ∀ hk : k < n, 1 ≤ k →
        condExp3 (hk.le.trans hnN) f (proj3 hk.le z) ≤ lam)
    have hBn_eq : Bn n = Zn.biUnion (fun z => fiber3 hnN z) := by
      ext y
      simp only [Bn, Zn, fiber3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · rintro ⟨_, _, hgt, hmin⟩
        refine ⟨proj3 hnN y, ⟨hgt, ?_⟩, rfl⟩
        intro k hk hk1
        rw [proj3_comp hk.le hnN y]
        exact hmin k hk hk1
      · rintro ⟨z, ⟨hgt, hmin⟩, rfl⟩
        refine ⟨hnN, hn1, hgt, ?_⟩
        intro k hk hk1
        rw [← proj3_comp hk.le hnN y]
        exact hmin k hk hk1
    have hdisj_fib : Set.PairwiseDisjoint (↑Zn : Set (ZMod (3 ^ n))) (fun z => fiber3 hnN z) := by
      intro z₁ _ z₂ _ hne
      show Disjoint (fiber3 hnN z₁) (fiber3 hnN z₂)
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [fiber3, Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
      exact hne (hy1.symm.trans hy2)
    rw [hBn_eq, Finset.card_biUnion hdisj_fib, Finset.sum_biUnion hdisj_fib, Nat.cast_sum,
      Finset.mul_sum]
    refine Finset.sum_le_sum (fun z hz => ?_)
    have hz_gt : lam < condExp3 hnN f z := (Finset.mem_filter.mp hz).2.1
    rw [card_fiber3 hnN z]
    unfold condExp3 at hz_gt
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ (N - n) := by positivity
    have hmul := mul_lt_mul_of_pos_right hz_gt h3pos
    have hcancel : ((3 : ℝ) ^ (N - n))⁻¹ * (∑ y ∈ fiber3 hnN z, f y) * (3 : ℝ) ^ (N - n) =
        ∑ y ∈ fiber3 hnN z, f y := by
      rw [mul_right_comm, inv_mul_cancel₀ h3pos.ne', one_mul]
    rw [hcancel] at hmul
    push_cast
    exact hmul.le
  calc lam * (B.card : ℝ)
      = lam * (((Finset.Icc 1 N).biUnion Bn).card : ℝ) := by rw [hpart]
    _ = lam * ∑ n ∈ Finset.Icc 1 N, ((Bn n).card : ℝ) := by
        rw [Finset.card_biUnion hdisj, Nat.cast_sum]
    _ = ∑ n ∈ Finset.Icc 1 N, lam * ((Bn n).card : ℝ) := Finset.mul_sum _ _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ∑ y ∈ Bn n, f y := Finset.sum_le_sum hlevel
    _ = ∑ y ∈ B, f y := by rw [hpart, Finset.sum_biUnion hdisj]
    _ ≤ ∑ y : ZMod (3 ^ N), f y := Finset.sum_le_univ_sum_of_nonneg hf

/-! ## Section 3: Words, Prefix Splitting, First Passage, and `E[N_L^2] ≤ 3061` -/

/-- Prefix of length `j ≤ n` of a word `u : Fin n → ℕ`. -/
def prefixWord {n : ℕ} (j : ℕ) (hj : j ≤ n) (u : Fin n → ℕ) : Fin j → ℕ :=
  fun i => u ⟨i.val, lt_of_lt_of_le i.isLt hj⟩

/-- Suffix starting at `j ≤ n` of a word `u : Fin n → ℕ`. -/
def suffixWord {n : ℕ} (j : ℕ) (hj : j ≤ n) (u : Fin n → ℕ) : Fin (n - j) → ℕ :=
  fun i => u ⟨j + i.val, by omega⟩

/-- Clean split equivalence `(Fin n → ℕ) × (Fin (N - n) → ℕ) ≃ (Fin N → ℕ)` for `n ≤ N`. -/
def wordSplitEquiv {n N : ℕ} (hn : n ≤ N) :
    (Fin n → ℕ) × (Fin (N - n) → ℕ) ≃ (Fin N → ℕ) where
  toFun p i := if h : i.val < n then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - n, by omega⟩
  invFun w := (prefixWord n hn w, suffixWord n hn w)
  left_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp only [prefixWord]; exact dite_eq_left i.isLt
    · simp only [suffixWord]
      have hnot : ¬ (n + i.val < n) := by omega
      rw [dite_eq_right hnot]
      exact congrArg p.2 (Fin.ext (Nat.add_sub_cancel_left n i.val))
  right_inv w := by
    ext i
    dsimp only
    by_cases h : i.val < n
    · rw [dite_eq_left h]; rfl
    · rw [dite_eq_right h]; simp only [suffixWord]; congr 1; ext; dsimp only; omega

theorem prefixWord_wordSplit {n N : ℕ} (hn : n ≤ N) (u : Fin n → ℕ) (v : Fin (N - n) → ℕ) :
    prefixWord n hn (wordSplitEquiv hn (u, v)) = u := by
  ext i; simp only [prefixWord, wordSplitEquiv, Equiv.coe_fn_mk]; exact dite_eq_left i.isLt

theorem suffixWord_wordSplit {n N : ℕ} (hn : n ≤ N) (u : Fin n → ℕ) (v : Fin (N - n) → ℕ) :
    suffixWord n hn (wordSplitEquiv hn (u, v)) = v := by
  ext i
  simp only [suffixWord, wordSplitEquiv, Equiv.coe_fn_mk]
  rw [dite_eq_right (by omega : ¬ (n + i.val < n))]
  congr 1; ext; dsimp only; omega

theorem wordSum_prefix_add_suffix {n N : ℕ} (hn : n ≤ N) (w : Fin N → ℕ) :
    wordSum (prefixWord n hn w) + wordSum (suffixWord n hn w) = wordSum w := by
  unfold wordSum prefixWord suffixWord
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin N => i.val < n))
      (Finset.univ.filter (fun i : Fin N => ¬ (i.val < n))) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h2 h1
  have hunion : Finset.univ.filter (fun i : Fin N => i.val < n) ∪
      Finset.univ.filter (fun i : Fin N => ¬ (i.val < n)) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Classical.em _
  rw [← hunion, Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_nbij (fun i : Fin n => (⟨i.val, lt_of_lt_of_le i.isLt hn⟩ : Fin N)) ?_ ?_ ?_ ?_
    · intro i _; simp [i.isLt]
    · intro i₁ _ i₂ _ h; ext; simpa using congrArg Fin.val h
    · intro i hi
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, by ext; rfl⟩
    · intro _ _; rfl
  · refine Finset.sum_nbij (fun i : Fin (N - n) => (⟨n + i.val, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
    · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro i₁ _ i₂ _ h; ext; have := congrArg Fin.val h; dsimp only at this; omega
    · intro i hi
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.val - n, by omega⟩, Finset.mem_univ _, by ext; dsimp only; omega⟩
    · intro _ _; rfl

theorem wordWeight_wordSplit {n N : ℕ} (hn : n ≤ N) (u : Fin n → ℕ) (v : Fin (N - n) → ℕ) :
    wordWeight (wordSplitEquiv hn (u, v)) = wordWeight u * wordWeight v := by
  have hsum := wordSum_prefix_add_suffix hn (wordSplitEquiv hn (u, v))
  rw [prefixWord_wordSplit, suffixWord_wordSplit] at hsum
  simp only [wordWeight, ← hsum, pow_add]

/-- Reusable marginalization lemma: lifting a bounded prefix function `g` from `Fin n → ℕ`
to `Fin N → ℕ` preserves its `wordWeight`-weighted `tsum`. -/
theorem tsum_lift_prefix {n N : ℕ} (hn : n ≤ N) (g : (Fin n → ℕ) → ℝ)
    (hg : Summable (fun u => wordWeight u * |g u|)) :
    (∑' w : Fin N → ℕ, wordWeight w * g (prefixWord n hn w)) =
      ∑' u : Fin n → ℕ, wordWeight u * g u := by
  rw [← (wordSplitEquiv hn).tsum_eq]
  have hfun : (fun p : (Fin n → ℕ) × (Fin (N - n) → ℕ) =>
      wordWeight (wordSplitEquiv hn p) * g (prefixWord n hn (wordSplitEquiv hn p))) =
      fun p => (wordWeight p.1 * g p.1) * wordWeight p.2 := by
    ext ⟨u, v⟩
    rw [prefixWord_wordSplit, wordWeight_wordSplit]; ring
  rw [hfun]
  have hs1 : Summable (fun u : Fin n → ℕ => wordWeight u * g u) :=
    Summable.of_norm_bounded hg (fun u => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wordWeight_nonneg u)])
  have hprod : Summable (fun p : (Fin n → ℕ) × (Fin (N - n) → ℕ) =>
      (wordWeight p.1 * g p.1) * wordWeight p.2) :=
    Summable.of_norm_bounded
      (Summable.mul_of_nonneg hg (summable_wordWeight (N - n))
        (fun u => mul_nonneg (wordWeight_nonneg u) (abs_nonneg _)) wordWeight_nonneg)
      (fun ⟨u, v⟩ => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (wordWeight_nonneg u),
          abs_of_nonneg (wordWeight_nonneg v)])
  rw [← hs1.tsum_mul_tsum (summable_wordWeight (N - n)) hprod, tsum_wordWeight, mul_one]

/-- Reusable indicator marginalization lemma: lifting a prefix predicate `P` from `Fin n → ℕ`
to `Fin N → ℕ` preserves its `wordWeight`-weighted `tsum`. -/
theorem tsum_lift_prefix_ite {n N : ℕ} (hn : n ≤ N) (P : (Fin n → ℕ) → Prop)
    [DecidablePred P] :
    (∑' w : Fin N → ℕ, if P (prefixWord n hn w) then wordWeight w else 0) =
      ∑' u : Fin n → ℕ, if P u then wordWeight u else 0 := by
  have h1 : (fun w : Fin N → ℕ => if P (prefixWord n hn w) then wordWeight w else 0) =
      fun w => wordWeight w * (if P (prefixWord n hn w) then (1 : ℝ) else 0) := by
    ext w; split_ifs <;> ring
  have h2 : (fun u : Fin n → ℕ => if P u then wordWeight u else 0) =
      fun u => wordWeight u * (if P u then (1 : ℝ) else 0) := by
    ext u; split_ifs <;> ring
  rw [h1, h2]
  exact tsum_lift_prefix hn (fun u => if P u then (1 : ℝ) else 0)
    (Summable.of_nonneg_of_le
      (fun u => mul_nonneg (wordWeight_nonneg u) (abs_nonneg _))
      (fun u => by
        have hle : |(if P u then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        simpa using mul_le_mul_of_nonneg_left hle (wordWeight_nonneg u))
      (summable_wordWeight n))

/-- Reversal of a word `u : Fin n → ℕ`. -/
def revWord {n : ℕ} (u : Fin n → ℕ) : Fin n → ℕ :=
  fun i => u i.rev

/-- Reversal equivalence `(Fin n → ℕ) ≃ (Fin n → ℕ)`. -/
def revWordEquiv (n : ℕ) : (Fin n → ℕ) ≃ (Fin n → ℕ) where
  toFun := revWord
  invFun := revWord
  left_inv u := by ext i; simp [revWord]
  right_inv u := by ext i; simp [revWord]

theorem revWord_revWord {n : ℕ} (u : Fin n → ℕ) : revWord (revWord u) = u :=
  (revWordEquiv n).left_inv u

theorem wordSum_revWord {n : ℕ} (u : Fin n → ℕ) : wordSum (revWord u) = wordSum u := by
  unfold wordSum revWord
  exact Fintype.sum_equiv (Fin.revPerm (n := n)) _ _ (fun _ => rfl)

theorem wordWeight_revWord {n : ℕ} (u : Fin n → ℕ) : wordWeight (revWord u) = wordWeight u := by
  simp [wordWeight, wordSum_revWord]

theorem prefixWord_self {n : ℕ} (u : Fin n → ℕ) : prefixWord n (le_refl n) u = u := by
  ext i; rfl

theorem prefixWord_prefixWord {n k j : ℕ} (hjk : j ≤ k) (hkn : k ≤ n) (u : Fin n → ℕ) :
    prefixWord j hjk (prefixWord k hkn u) = prefixWord j (hjk.trans hkn) u := by
  ext i; rfl

theorem wordSum_revWord_cons_init {k : ℕ} (a : ℕ) (u : Fin k → ℕ) :
    wordSum (prefixWord k (Nat.le_succ k) (revWord (Fin.cons a u))) = wordSum u := by
  have hEq : prefixWord k (Nat.le_succ k) (revWord (Fin.cons a u)) = revWord u := by
    ext i
    simp only [prefixWord, revWord]
    have hrev : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)).rev = i.rev.succ := by
      ext
      simp only [Fin.val_rev, Fin.val_succ]
      omega
    rw [hrev, Fin.cons_succ]
  rw [hEq, wordSum_revWord]

theorem proj3_wordY_prefix {n N : ℕ} (hn : n ≤ N) (w : Fin N → ℕ) :
    proj3 hn (wordY N w) = wordY n (prefixWord n hn w) := by
  induction N, hn using Nat.le_induction with
  | base =>
    rw [proj3_self, prefixWord_self]
  | succ N hn ih =>
    have hstep : proj3 (Nat.le_succ N) (wordY (N + 1) w) = wordY N (Fin.init w) := by
      conv_lhs => rw [← Fin.snoc_init_self w]
      rw [proj3_eq_cast, cast_wordY_snoc]
    have hcomp := proj3_comp hn (Nat.le_succ N) (wordY (N + 1) w)
    rw [← hcomp, hstep, ih (Fin.init w)]
    rfl

/-- Forward first-passage event `A_n(L)` on `Fin n → ℕ`:
`n ≥ 1`, `3^j * 2^{-S_j} > L⁻¹` for all `0 ≤ j < n`, and `3^n * 2^{-S_n} ≤ L⁻¹`. -/
def FirstPassage (L : ℝ) (n : ℕ) (a : Fin n → ℕ) : Prop :=
  1 ≤ n ∧
  (∀ j : ℕ, ∀ hj : j < n, L⁻¹ < (3 : ℝ) ^ j * (2 : ℝ)⁻¹ ^ wordSum (prefixWord j hj.le a)) ∧
  (3 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ wordSum a ≤ L⁻¹

/-- Time-reversed first-passage event `E_n(L)` on `Fin n → ℕ`. -/
def RevFirstPassage (L : ℝ) (n : ℕ) (u : Fin n → ℕ) : Prop :=
  FirstPassage L n (revWord u)

/-- Forward first-passage events are pairwise disjoint across lengths `m < n`. -/
theorem firstPassage_disjoint {L : ℝ} {m n N : ℕ} (hmn : m < n) (hnN : n ≤ N)
    (w : Fin N → ℕ) :
    ¬ (FirstPassage L m (prefixWord m (hmn.le.trans hnN) w) ∧
       FirstPassage L n (prefixWord n hnN w)) := by
  rintro ⟨hm, hn⟩
  have hgt := hn.2.1 m hmn
  rw [prefixWord_prefixWord hmn.le hnN w] at hgt
  linarith [hm.2.2]

/-- Total probability of forward first passage up to horizon `N` is at most `1`. -/
theorem sum_prob_firstPassage_le_one (L : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N,
      (∑' a : Fin n → ℕ, if FirstPassage L n a then wordWeight a else 0) ≤ 1 := by
  have hlift : ∀ n ∈ Finset.Icc 1 N,
      (∑' a : Fin n → ℕ, if FirstPassage L n a then wordWeight a else 0) =
        ∑' w : Fin N → ℕ,
          if hn : n ≤ N then
            if FirstPassage L n (prefixWord n hn w) then wordWeight w else 0
          else 0 := by
    intro n hn_mem
    have hn : n ≤ N := (Finset.mem_Icc.mp hn_mem).2
    simp_rw [dite_eq_left hn]
    exact (tsum_lift_prefix_ite hn (FirstPassage L n)).symm
  rw [Finset.sum_congr rfl hlift]
  have hsum_n : ∀ n ∈ Finset.Icc 1 N, Summable (fun w : Fin N → ℕ =>
      if hn : n ≤ N then if FirstPassage L n (prefixWord n hn w) then wordWeight w else 0 else 0) := by
    intro n _
    by_cases hn : n ≤ N
    · simp_rw [dite_eq_left hn]; exact summable_wordWeight_ite N _
    · simp_rw [dite_eq_right hn]; exact summable_zero
  rw [← Summable.tsum_finsetSum hsum_n]
  have hpt : ∀ w : Fin N → ℕ,
      (∑ n ∈ Finset.Icc 1 N,
        if hn : n ≤ N then if FirstPassage L n (prefixWord n hn w) then wordWeight w else 0 else 0) ≤
        wordWeight w := by
    intro w
    by_cases hex : ∃ n ∈ Finset.Icc 1 N, ∃ hn : n ≤ N, FirstPassage L n (prefixWord n hn w)
    · obtain ⟨n₀, hn₀_mem, hn₀, hfp₀⟩ := hex
      have hsingle : ∀ n ∈ Finset.Icc 1 N, n ≠ n₀ →
          (if hn : n ≤ N then if FirstPassage L n (prefixWord n hn w) then wordWeight w else 0 else 0) = 0 := by
        intro n hn_mem hne
        have hn : n ≤ N := (Finset.mem_Icc.mp hn_mem).2
        rw [dite_eq_left hn, ite_eq_right]
        intro hfp
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact firstPassage_disjoint hlt hn₀ w ⟨hfp, hfp₀⟩
        · exact firstPassage_disjoint hgt hn w ⟨hfp₀, hfp⟩
      rw [Finset.sum_eq_single n₀ hsingle (fun h => absurd hn₀_mem h), dite_eq_left hn₀, ite_eq_left hfp₀]
    · push Not at hex
      have hzero : ∀ n ∈ Finset.Icc 1 N,
          (if hn : n ≤ N then if FirstPassage L n (prefixWord n hn w) then wordWeight w else 0 else 0) = 0 := by
        intro n hn_mem
        have hn : n ≤ N := (Finset.mem_Icc.mp hn_mem).2
        rw [dite_eq_left hn, ite_eq_right (hex n hn_mem hn)]
      rw [Finset.sum_eq_zero hzero]
      exact wordWeight_nonneg w
  calc (∑' w : Fin N → ℕ, ∑ n ∈ Finset.Icc 1 N,
          if hn : n ≤ N then if FirstPassage L n (prefixWord n hn w) then wordWeight w else 0 else 0)
      ≤ ∑' w : Fin N → ℕ, wordWeight w :=
        Summable.tsum_le_tsum hpt (summable_sum hsum_n) (summable_wordWeight N)
    _ = 1 := tsum_wordWeight N

/-! ### Quarter-Moment Markov Contraction (`s = 1/4`) & Elementary Second Moment Bound -/

/-- Fourth root of `2`: `q4^4 = 2`. -/
noncomputable def q4 : ℝ := Real.sqrt (Real.sqrt 2)

/-- Fourth root of `3`: `p4^4 = 3`. -/
noncomputable def p4 : ℝ := Real.sqrt (Real.sqrt 3)

/-- Exact contraction ratio `r4 = 3^{1/4} / (2 * 2^{1/4} - 1) ≤ 24/25`. -/
noncomputable def r4 : ℝ := p4 / (2 * q4 - 1)

theorem q4_pos : 0 < q4 := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
theorem p4_pos : 0 < p4 := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by norm_num))

theorem q4_sq : q4 ^ 2 = Real.sqrt 2 := Real.sq_sqrt (Real.sqrt_nonneg 2)
theorem q4_pow_four : q4 ^ 4 = 2 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, q4_sq, Real.sq_sqrt (by norm_num)]

theorem p4_sq : p4 ^ 2 = Real.sqrt 3 := Real.sq_sqrt (Real.sqrt_nonneg 3)
theorem p4_pow_four : p4 ^ 4 = 3 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, p4_sq, Real.sq_sqrt (by norm_num)]

theorem q4_gt : (1.189 : ℝ) < q4 := by
  have h1 : (1.189 : ℝ) ^ 2 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [q4, Real.lt_sqrt (by norm_num)]; exact h1

theorem p4_lt : p4 < (1.317 : ℝ) := by
  have h1 : Real.sqrt 3 < (1.317 : ℝ) ^ 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [p4, Real.sqrt_lt' (by norm_num)]; exact h1

theorem two_q4_sub_one_pos : 0 < 2 * q4 - 1 := by linarith [q4_gt]

theorem r4_nonneg : 0 ≤ r4 := div_nonneg p4_pos.le two_q4_sub_one_pos.le

theorem r4_le_bound : r4 ≤ 24 / 25 := by
  unfold r4
  rw [div_le_iff₀ two_q4_sub_one_pos]
  linarith [q4_gt, p4_lt]

/-- Quarter-moment Markov bound on the random walk drift:
for any `d, a : ℕ`, `P(2^{S(v)} < 3^d * 2^{a+1}) ≤ q4^{a+1} * r4^d`. -/
theorem prob_walk_below_pow_two (d a : ℕ) :
    (∑' v : Fin d → ℕ, if (2 : ℝ) ^ wordSum v < (3 : ℝ) ^ d * (2 : ℝ) ^ (a + 1)
      then wordWeight v else 0) ≤ q4 ^ (a + 1) * r4 ^ d := by
  have hq_gt1 : (1 : ℝ) < q4 := by linarith [q4_gt]
  have hqinv_pos : (0 : ℝ) < q4⁻¹ := inv_pos.mpr q4_pos
  have hqinv_lt2 : q4⁻¹ < 2 := by
    have : q4⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq_gt1
    linarith
  have hqp_pos : 0 < p4 ^ d * q4 ^ (a + 1) := mul_pos (pow_pos p4_pos d) (pow_pos q4_pos (a + 1))
  have hmarkov : ∀ v : Fin d → ℕ,
      (if (2 : ℝ) ^ wordSum v < (3 : ℝ) ^ d * (2 : ℝ) ^ (a + 1) then wordWeight v else 0) ≤
        p4 ^ d * q4 ^ (a + 1) * (wordWeight v * q4⁻¹ ^ wordSum v) := by
    intro v
    have hqpow_pos : 0 < q4 ^ wordSum v := pow_pos q4_pos (wordSum v)
    split_ifs with hlt
    · have h4 : (q4 ^ wordSum v) ^ 4 < (p4 ^ d * q4 ^ (a + 1)) ^ 4 := by
        rw [← pow_mul, mul_comm (wordSum v) 4, pow_mul, q4_pow_four,
          mul_pow, ← pow_mul, mul_comm d 4, pow_mul, p4_pow_four,
          ← pow_mul, mul_comm (a + 1) 4, pow_mul, q4_pow_four]
        exact hlt
      have hbase_le : q4 ^ wordSum v ≤ p4 ^ d * q4 ^ (a + 1) := by
        by_contra hgt
        push Not at hgt
        have := pow_lt_pow_left₀ hgt hqp_pos.le (by decide : 4 ≠ 0)
        linarith
      have hinv : (p4 ^ d * q4 ^ (a + 1))⁻¹ ≤ q4⁻¹ ^ wordSum v := by
        rw [inv_pow]
        exact inv_anti₀ hqpow_pos hbase_le
      have hmul : 1 ≤ p4 ^ d * q4 ^ (a + 1) * q4⁻¹ ^ wordSum v := by
        calc (1 : ℝ) = (p4 ^ d * q4 ^ (a + 1)) * (p4 ^ d * q4 ^ (a + 1))⁻¹ :=
              (mul_inv_cancel₀ hqp_pos.ne').symm
          _ ≤ (p4 ^ d * q4 ^ (a + 1)) * q4⁻¹ ^ wordSum v :=
              mul_le_mul_of_nonneg_left hinv hqp_pos.le
      calc wordWeight v = 1 * wordWeight v := (one_mul _).symm
        _ ≤ (p4 ^ d * q4 ^ (a + 1) * q4⁻¹ ^ wordSum v) * wordWeight v :=
            mul_le_mul_of_nonneg_right hmul (wordWeight_nonneg v)
        _ = p4 ^ d * q4 ^ (a + 1) * (wordWeight v * q4⁻¹ ^ wordSum v) := by ring
    · exact mul_nonneg hqp_pos.le (mul_nonneg (wordWeight_nonneg v) (pow_nonneg hqinv_pos.le _))
  have hsum := summable_wordWeight_mul_pow (d := d) hqinv_pos.le hqinv_lt2
  have hmgf := wordWeight_mgf (d := d) hqinv_pos.le hqinv_lt2
  have hmgf_simp : q4⁻¹ / (2 - q4⁻¹) = (2 * q4 - 1)⁻¹ := by
    have hqne : q4 ≠ 0 := q4_pos.ne'
    have hdne : 2 * q4 - 1 ≠ 0 := two_q4_sub_one_pos.ne'
    have hdne2 : 2 - q4⁻¹ ≠ 0 := by
      have : (2 - q4⁻¹) * q4 = 2 * q4 - 1 := by field_simp
      intro hz; rw [hz, zero_mul] at this; exact hdne this.symm
    field_simp
  rw [hmgf_simp] at hmgf
  calc (∑' v : Fin d → ℕ, if (2 : ℝ) ^ wordSum v < (3 : ℝ) ^ d * (2 : ℝ) ^ (a + 1)
          then wordWeight v else 0)
      ≤ ∑' v : Fin d → ℕ, p4 ^ d * q4 ^ (a + 1) * (wordWeight v * q4⁻¹ ^ wordSum v) :=
        Summable.tsum_le_tsum hmarkov (summable_wordWeight_ite d _) (hsum.mul_left _)
    _ = p4 ^ d * q4 ^ (a + 1) * ∑' v : Fin d → ℕ, wordWeight v * q4⁻¹ ^ wordSum v :=
        tsum_mul_left
    _ = p4 ^ d * q4 ^ (a + 1) * ((2 * q4 - 1)⁻¹) ^ d := by rw [hmgf]
    _ = q4 ^ (a + 1) * (p4 * (2 * q4 - 1)⁻¹) ^ d := by rw [mul_pow]; ring
    _ = q4 ^ (a + 1) * r4 ^ d := by rfl

/-- Geometric tail sum `∑_{d=1}^M r4^d ≤ 24` for all `M : ℕ`. -/
theorem sum_r4_pow_le (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, r4 ^ d ≤ 24 := by
  have hle : ∑ d ∈ Finset.Icc 1 M, r4 ^ d ≤ ∑ d ∈ Finset.Icc 1 M, (24 / 25 : ℝ) ^ d :=
    Finset.sum_le_sum (fun d _ => pow_le_pow_left₀ r4_nonneg r4_le_bound d)
  have hgeom : ∀ k : ℕ, ∑ d ∈ Finset.Icc 1 k, (24 / 25 : ℝ) ^ d = 24 * (1 - (24 / 25 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero =>
      have hempty : Finset.Icc 1 0 = ∅ := by decide
      rw [hempty, Finset.sum_empty]; ring
    | succ k ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnot, ih, pow_succ]; ring
  have hpow : (0 : ℝ) ≤ (24 / 25 : ℝ) ^ M := by positivity
  linarith [hgeom M]

/-- Target renewal window event for `u : Fin k → ℕ` conditioned on `w_0 = a`. -/
def HitWin (L : ℝ) (a k : ℕ) (u : Fin k → ℕ) : Prop :=
  L⁻¹ < (3 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ wordSum u ∧
  (3 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ wordSum u ≤ L⁻¹ * (2 : ℝ) ^ (a + 1) / 3

theorem revFirstPassage_cons_imp_hitWin {L : ℝ} {k : ℕ} (a : ℕ) (u : Fin k → ℕ)
    (h : RevFirstPassage L (k + 1) (Fin.cons a u)) : HitWin L a k u := by
  unfold RevFirstPassage FirstPassage at h
  obtain ⟨_, hlt, hle⟩ := h
  constructor
  · have hprev := hlt k (Nat.lt_succ_self k)
    rwa [wordSum_revWord_cons_init] at hprev
  · rw [wordSum_revWord, wordSum_cons] at hle
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (a + 1) := by positivity
    have hcancel : (2 : ℝ)⁻¹ ^ (a + 1) * (2 : ℝ) ^ (a + 1) = 1 := by
      rw [← mul_pow]; norm_num
    have hmul := mul_le_mul_of_nonneg_right hle h2pos.le
    have hlhs : (3 : ℝ) ^ (k + 1) * (2 : ℝ)⁻¹ ^ (a + 1 + wordSum u) * (2 : ℝ) ^ (a + 1) =
        3 * ((3 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ wordSum u) := by
      rw [pow_succ (3 : ℝ) k, pow_add (2 : ℝ)⁻¹ (a + 1) (wordSum u)]
      calc (3 : ℝ) ^ k * 3 * ((2 : ℝ)⁻¹ ^ (a + 1) * (2 : ℝ)⁻¹ ^ wordSum u) * (2 : ℝ) ^ (a + 1)
          = 3 * ((2 : ℝ)⁻¹ ^ (a + 1) * (2 : ℝ) ^ (a + 1)) * ((3 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ wordSum u) := by ring
        _ = 3 * 1 * ((3 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ wordSum u) := by rw [hcancel]
        _ = 3 * ((3 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ wordSum u) := by ring
    linarith

/-- If a prefix `u` of length `k` and a word `w` of length `m ≥ k` both lie in `HitWin L a`,
with tail `t` of length `m - k` obeying `wordSum u + wordSum t = wordSum w`,
then `2^{wordSum t} < 3^{m - k} * 2^{a + 1}`. -/
theorem hitWin_tail_bound {L : ℝ} (hL : 1 < L) {a k m : ℕ} (hkm : k ≤ m)
    {u : Fin k → ℕ} {w : Fin m → ℕ} {t : Fin (m - k) → ℕ}
    (hsum : wordSum u + wordSum t = wordSum w)
    (hu : HitWin L a k u) (hw : HitWin L a m w) :
    (2 : ℝ) ^ wordSum t < (3 : ℝ) ^ (m - k) * (2 : ℝ) ^ (a + 1) := by
  have hLinv_pos : 0 < L⁻¹ := inv_pos.mpr (by linarith)
  have h1 := hw.1
  have hprod : (3 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ wordSum w =
      ((3 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ wordSum u) * ((3 : ℝ) ^ (m - k) * (2 : ℝ)⁻¹ ^ wordSum t) := by
    have h3pow : (3 : ℝ) ^ m = (3 : ℝ) ^ k * (3 : ℝ) ^ (m - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkm]
    rw [h3pow, ← hsum, pow_add]; ring
  rw [hprod] at h1
  have h2 : ((3 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ wordSum u) * ((3 : ℝ) ^ (m - k) * (2 : ℝ)⁻¹ ^ wordSum t) ≤
      (L⁻¹ * (2 : ℝ) ^ (a + 1) / 3) * ((3 : ℝ) ^ (m - k) * (2 : ℝ)⁻¹ ^ wordSum t) :=
    mul_le_mul_of_nonneg_right hu.2 (by positivity)
  have h3 : L⁻¹ < L⁻¹ * ((2 : ℝ) ^ (a + 1) / 3 * ((3 : ℝ) ^ (m - k) * (2 : ℝ)⁻¹ ^ wordSum t)) := by
    linarith
  have h4 : 1 < (2 : ℝ) ^ (a + 1) / 3 * ((3 : ℝ) ^ (m - k) * (2 : ℝ)⁻¹ ^ wordSum t) :=
    lt_of_mul_lt_mul_left (by simpa [mul_one] using h3) hLinv_pos.le
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ wordSum t := by positivity
  have hcancel : (2 : ℝ)⁻¹ ^ wordSum t * (2 : ℝ) ^ wordSum t = 1 := by
    rw [← mul_pow]; norm_num
  have h5 := mul_lt_mul_of_pos_right h4 h2pos
  have hrhs : (2 : ℝ) ^ (a + 1) / 3 * ((3 : ℝ) ^ (m - k) * (2 : ℝ)⁻¹ ^ wordSum t) * (2 : ℝ) ^ wordSum t =
      (3 : ℝ) ^ (m - k) * (2 : ℝ) ^ (a + 1) / 3 := by
    calc _ = ((3 : ℝ) ^ (m - k) * (2 : ℝ) ^ (a + 1) / 3) * ((2 : ℝ)⁻¹ ^ wordSum t * (2 : ℝ) ^ wordSum t) := by ring
      _ = ((3 : ℝ) ^ (m - k) * (2 : ℝ) ^ (a + 1) / 3) * 1 := by rw [hcancel]
      _ = (3 : ℝ) ^ (m - k) * (2 : ℝ) ^ (a + 1) / 3 := by ring
  rw [one_mul, hrhs] at h5
  have h3a_pos : (0 : ℝ) < (3 : ℝ) ^ (m - k) * (2 : ℝ) ^ (a + 1) := by positivity
  linarith

/-- Independence factoring of a prefix predicate `P` (length `k`) and a tail predicate `Q`
on `suffixWord k hkm (prefixWord m hmM v)` inside `Fin M → ℕ` (`k ≤ m ≤ M`). -/
theorem tsum_prefix_and_tail_le {M k m : ℕ} (hkm : k ≤ m) (hmM : m ≤ M)
    (P : (Fin k → ℕ) → Prop) (Q : (Fin (m - k) → ℕ) → Prop)
    (R : (Fin M → ℕ) → Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (himp : ∀ v : Fin M → ℕ, R v →
      P (prefixWord k (hkm.trans hmM) v) ∧
      Q (suffixWord k hkm (prefixWord m hmM v))) :
    (∑' v : Fin M → ℕ, if R v then wordWeight v else 0) ≤
      (∑' u : Fin k → ℕ, if P u then wordWeight u else 0) *
      (∑' t : Fin (m - k) → ℕ, if Q t then wordWeight t else 0) := by
  have hle1 : (∑' v : Fin M → ℕ, if R v then wordWeight v else 0) ≤
      ∑' v : Fin M → ℕ,
        if P (prefixWord k hkm (prefixWord m hmM v)) ∧ Q (suffixWord k hkm (prefixWord m hmM v))
        then wordWeight v else 0 := by
    refine Summable.tsum_le_tsum (fun v => ?_) (summable_wordWeight_ite M _) (summable_wordWeight_ite M _)
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 (himp v h1)
    · exact wordWeight_nonneg v
    · exact le_rfl
  refine hle1.trans_eq ?_
  have hlift := tsum_lift_prefix_ite hmM
    (fun w : Fin m → ℕ => P (prefixWord k hkm w) ∧ Q (suffixWord k hkm w))
  rw [hlift]
  rw [← (wordSplitEquiv hkm).tsum_eq]
  have hfun : (fun p : (Fin k → ℕ) × (Fin (m - k) → ℕ) =>
      if P (prefixWord k hkm (wordSplitEquiv hkm p)) ∧ Q (suffixWord k hkm (wordSplitEquiv hkm p))
      then wordWeight (wordSplitEquiv hkm p) else 0) =
      fun p => (if P p.1 then wordWeight p.1 else 0) * (if Q p.2 then wordWeight p.2 else 0) := by
    ext ⟨u, t⟩
    rw [prefixWord_wordSplit, suffixWord_wordSplit, wordWeight_wordSplit]
    by_cases h1 : P u <;> by_cases h2 : Q t <;> simp [h1, h2]
  rw [hfun]
  have hs1 := summable_wordWeight_ite k P
  have hs2 := summable_wordWeight_ite (m - k) Q
  have hs12 : Summable (fun p : (Fin k → ℕ) × (Fin (m - k) → ℕ) =>
      (if P p.1 then wordWeight p.1 else 0) * (if Q p.2 then wordWeight p.2 else 0)) :=
    Summable.mul_of_nonneg hs1 hs2
      (fun u => show 0 ≤ if P u then wordWeight u else 0 by split_ifs; exact wordWeight_nonneg u; exact le_rfl)
      (fun t => show 0 ≤ if Q t then wordWeight t else 0 by split_ifs; exact wordWeight_nonneg t; exact le_rfl)
  rw [← hs1.tsum_mul_tsum hs2 hs12]

/-- Conditional renewal first-moment bound: for `L > 1`, `a, M : ℕ`,
`∑_{m=0}^M P(HitWin L a m (prefixWord m _ v)) ≤ 1 + 24 * q4^{a + 1}`. -/
theorem sum_prob_hitWin_le {L : ℝ} (hL : 1 < L) (a M : ℕ) :
    ∑ m ∈ Finset.range (M + 1),
      (∑' v : Fin M → ℕ, if hm : m ≤ M then
        if HitWin L a m (prefixWord m hm v) then wordWeight v else 0 else 0) ≤
      1 + 24 * q4 ^ (a + 1) := by
  let FirstHit (k : ℕ) (u : Fin k → ℕ) : Prop :=
    HitWin L a k u ∧ ∀ j : ℕ, ∀ hj : j < k, ¬ HitWin L a j (prefixWord j hj.le u)
  have hdecomp : ∀ m ∈ Finset.range (M + 1),
      (∑' v : Fin M → ℕ, if hm : m ≤ M then
        if HitWin L a m (prefixWord m hm v) then wordWeight v else 0 else 0) ≤
      ∑ k ∈ Finset.range (m + 1),
        (∑' u : Fin k → ℕ, if FirstHit k u then wordWeight u else 0) *
        (if k = m then (1 : ℝ) else q4 ^ (a + 1) * r4 ^ (m - k)) := by
    intro m hm_mem
    have hm : m ≤ M := by simp only [Finset.mem_range] at hm_mem; omega
    simp_rw [dite_eq_left hm]
    let term (v : Fin M → ℕ) (k : ℕ) : ℝ :=
      if hk : k ≤ m then
        if FirstHit k (prefixWord k (hk.trans hm) v) ∧ HitWin L a m (prefixWord m hm v)
        then wordWeight v else 0
      else 0
    have hterm_nonneg : ∀ v k, 0 ≤ term v k := fun v k => by
      dsimp only [term]; split_ifs; exact wordWeight_nonneg v; exact le_rfl; exact le_rfl
    have hpt : ∀ v : Fin M → ℕ,
        (if HitWin L a m (prefixWord m hm v) then wordWeight v else 0) ≤
        ∑ k ∈ Finset.range (m + 1), term v k := by
      intro v
      by_cases hhit : HitWin L a m (prefixWord m hm v)
      · rw [ite_eq_left hhit]
        have hex : ∃ k : ℕ, ∃ hk : k ≤ m, HitWin L a k (prefixWord k (hk.trans hm) v) :=
          ⟨m, le_rfl, hhit⟩
        let k₀ := Nat.find hex
        have hk₀_spec : ∃ hk : k₀ ≤ m, HitWin L a k₀ (prefixWord k₀ (hk.trans hm) v) :=
          Nat.find_spec hex
        obtain ⟨hk₀, hk₀_hit⟩ := hk₀_spec
        have hk₀_first : FirstHit k₀ (prefixWord k₀ (hk₀.trans hm) v) := by
          refine ⟨hk₀_hit, ?_⟩
          intro j hj hcontra
          rw [prefixWord_prefixWord hj.le (hk₀.trans hm) v] at hcontra
          exact Nat.find_min hex hj ⟨hj.le.trans hk₀, hcontra⟩
        calc wordWeight v
            = term v k₀ := by
              dsimp only [term]; rw [dite_eq_left hk₀, ite_eq_left ⟨hk₀_first, hhit⟩]
          _ ≤ ∑ k ∈ Finset.range (m + 1), term v k :=
              Finset.single_le_sum (fun k _ => hterm_nonneg v k)
                (Finset.mem_range.mpr (by omega))
      · rw [ite_eq_right hhit]
        exact Finset.sum_nonneg (fun k _ => hterm_nonneg v k)
    have hsum_k : ∀ k ∈ Finset.range (m + 1), Summable (fun v : Fin M → ℕ => term v k) := by
      intro k _
      dsimp only [term]
      by_cases hk : k ≤ m
      · simp_rw [dite_eq_left hk]; exact summable_wordWeight_ite M _
      · simp_rw [dite_eq_right hk]; exact summable_zero
    calc (∑' v : Fin M → ℕ, if HitWin L a m (prefixWord m hm v) then wordWeight v else 0)
        ≤ ∑' v : Fin M → ℕ, ∑ k ∈ Finset.range (m + 1), term v k :=
          Summable.tsum_le_tsum hpt (summable_wordWeight_ite M _) (summable_sum hsum_k)
      _ = ∑ k ∈ Finset.range (m + 1), ∑' v : Fin M → ℕ, term v k :=
          Summable.tsum_finsetSum hsum_k
      _ ≤ ∑ k ∈ Finset.range (m + 1),
            (∑' u : Fin k → ℕ, if FirstHit k u then wordWeight u else 0) *
            (if k = m then (1 : ℝ) else q4 ^ (a + 1) * r4 ^ (m - k)) := by
          refine Finset.sum_le_sum (fun k hk_mem => ?_)
          have hk : k ≤ m := by simp only [Finset.mem_range] at hk_mem; omega
          dsimp only [term]
          simp_rw [dite_eq_left hk]
          by_cases hkm : k = m
          · subst hkm
            rw [ite_eq_left rfl, mul_one]
            calc (∑' v : Fin M → ℕ,
                    if FirstHit k (prefixWord k hm v) ∧ HitWin L a k (prefixWord k hm v)
                    then wordWeight v else 0)
                ≤ ∑' v : Fin M → ℕ, if FirstHit k (prefixWord k hm v) then wordWeight v else 0 := by
                  refine Summable.tsum_le_tsum (fun v => ?_)
                    (summable_wordWeight_ite M _) (summable_wordWeight_ite M _)
                  split_ifs <;> first | exact le_rfl | exact wordWeight_nonneg v | tauto
              _ = ∑' u : Fin k → ℕ, if FirstHit k u then wordWeight u else 0 :=
                  tsum_lift_prefix_ite hm (FirstHit k)
          · rw [ite_eq_right hkm]
            have h := tsum_prefix_and_tail_le (M := M) (k := k) (m := m) hk hm
              (FirstHit k)
              (fun t => (2 : ℝ) ^ wordSum t < (3 : ℝ) ^ (m - k) * (2 : ℝ) ^ (a + 1))
              (fun v => FirstHit k (prefixWord k (hk.trans hm) v) ∧ HitWin L a m (prefixWord m hm v))
              (fun v ⟨hfk, hhm⟩ => by
                refine ⟨hfk, ?_⟩
                have hsum_eq := wordSum_prefix_add_suffix hk (prefixWord m hm v)
                rw [prefixWord_prefixWord hk hm v] at hsum_eq
                exact hitWin_tail_bound hL hk hsum_eq hfk.1 hhm)
            exact h.trans (mul_le_mul_of_nonneg_left (prob_walk_below_pow_two (m - k) a)
              (tsum_nonneg (fun u => by split_ifs; exact wordWeight_nonneg u; exact le_rfl)))
  have hfirst_sum_le : ∑ k ∈ Finset.range (M + 1),
      (∑' u : Fin k → ℕ, if FirstHit k u then wordWeight u else 0) ≤ 1 := by
    have hlift : ∀ k ∈ Finset.range (M + 1),
        (∑' u : Fin k → ℕ, if FirstHit k u then wordWeight u else 0) =
          ∑' v : Fin M → ℕ,
            if hk : k ≤ M then
              if FirstHit k (prefixWord k hk v) then wordWeight v else 0
            else 0 := by
      intro k hk_mem
      have hk : k ≤ M := by simp only [Finset.mem_range] at hk_mem; omega
      simp_rw [dite_eq_left hk]
      exact (tsum_lift_prefix_ite hk (FirstHit k)).symm
    rw [Finset.sum_congr rfl hlift]
    have hsum_k : ∀ k ∈ Finset.range (M + 1), Summable (fun v : Fin M → ℕ =>
        if hk : k ≤ M then if FirstHit k (prefixWord k hk v) then wordWeight v else 0 else 0) := by
      intro k _
      by_cases hk : k ≤ M
      · simp_rw [dite_eq_left hk]; exact summable_wordWeight_ite M _
      · simp_rw [dite_eq_right hk]; exact summable_zero
    rw [← Summable.tsum_finsetSum hsum_k]
    calc (∑' v : Fin M → ℕ, ∑ k ∈ Finset.range (M + 1),
            if hk : k ≤ M then if FirstHit k (prefixWord k hk v) then wordWeight v else 0 else 0)
        ≤ ∑' v : Fin M → ℕ, wordWeight v := by
          refine Summable.tsum_le_tsum (fun v => ?_) (summable_sum hsum_k) (summable_wordWeight M)
          by_cases hex : ∃ k ∈ Finset.range (M + 1), ∃ hk : k ≤ M, FirstHit k (prefixWord k hk v)
          · obtain ⟨k₀, hk₀_mem, hk₀, hfh₀⟩ := hex
            rw [Finset.sum_eq_single k₀ _ (fun h => absurd hk₀_mem h), dite_eq_left hk₀, ite_eq_left hfh₀]
            intro k hk_mem hne
            have hk : k ≤ M := by simp only [Finset.mem_range] at hk_mem; omega
            rw [dite_eq_left hk, ite_eq_right]
            intro hfh
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := hfh₀.2 k hlt
              rw [prefixWord_prefixWord hlt.le hk₀ v] at this
              exact this hfh.1
            · have := hfh.2 k₀ hgt
              rw [prefixWord_prefixWord hgt.le hk v] at this
              exact this hfh₀.1
          · push Not at hex
            rw [Finset.sum_eq_zero (fun k hk_mem => by
              have hk : k ≤ M := by simp only [Finset.mem_range] at hk_mem; omega
              rw [dite_eq_left hk, ite_eq_right (hex k hk_mem hk)])]
            exact wordWeight_nonneg v
      _ = 1 := tsum_wordWeight M
  set p : ℕ → ℝ := fun k => ∑' u : Fin k → ℕ, if FirstHit k u then wordWeight u else 0
  have hp_nonneg : ∀ k, 0 ≤ p k := fun k =>
    tsum_nonneg (fun u => by split_ifs; exact wordWeight_nonneg u; exact le_rfl)
  have hq4_nonneg : 0 ≤ q4 ^ (a + 1) := pow_nonneg q4_pos.le (a + 1)
  calc ∑ m ∈ Finset.range (M + 1),
          (∑' v : Fin M → ℕ, if hm : m ≤ M then
            if HitWin L a m (prefixWord m hm v) then wordWeight v else 0 else 0)
      ≤ ∑ m ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (m + 1),
          p k * (if k = m then (1 : ℝ) else q4 ^ (a + 1) * r4 ^ (m - k)) :=
        Finset.sum_le_sum hdecomp
    _ = ∑ m ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
          if k ≤ m then p k * (if k = m then (1 : ℝ) else q4 ^ (a + 1) * r4 ^ (m - k)) else 0 := by
        refine Finset.sum_congr rfl (fun m hm => ?_)
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext k; simp only [Finset.mem_range, Finset.mem_filter] at hm ⊢; omega
    _ = ∑ k ∈ Finset.range (M + 1), ∑ m ∈ Finset.range (M + 1),
          if k ≤ m then p k * (if k = m then (1 : ℝ) else q4 ^ (a + 1) * r4 ^ (m - k)) else 0 :=
        Finset.sum_comm
    _ ≤ ∑ k ∈ Finset.range (M + 1), p k * (1 + 24 * q4 ^ (a + 1)) := by
        refine Finset.sum_le_sum (fun k hk_mem => ?_)
        have hkM : k ≤ M := by simp only [Finset.mem_range] at hk_mem; omega
        have hrew : (∑ m ∈ Finset.range (M + 1),
            if k ≤ m then p k * (if k = m then (1 : ℝ) else q4 ^ (a + 1) * r4 ^ (m - k)) else 0) =
            p k * (1 + q4 ^ (a + 1) * ∑ d ∈ Finset.Icc 1 (M - k), r4 ^ d) := by
          have hpull : ∀ m : ℕ,
              (if k ≤ m then p k * (if k = m then (1 : ℝ) else q4 ^ (a + 1) * r4 ^ (m - k)) else 0) =
                p k * (if k ≤ m then (if k = m then (1 : ℝ) else q4 ^ (a + 1) * r4 ^ (m - k)) else 0) := by
            intro m; split_ifs <;> ring
          simp_rw [hpull, ← Finset.mul_sum]
          congr 1
          have hsplit : Finset.range (M + 1) = insert k ((Finset.range (M + 1)).erase k) :=
            (Finset.insert_erase hk_mem).symm
          rw [hsplit, Finset.sum_insert (Finset.notMem_erase k _), ite_eq_left le_rfl, ite_eq_left rfl]
          congr 1
          rw [Finset.mul_sum]
          have hfilt : (∑ m ∈ (Finset.range (M + 1)).erase k,
              if k ≤ m then (if k = m then (1 : ℝ) else q4 ^ (a + 1) * r4 ^ (m - k)) else 0) =
              ∑ m ∈ Finset.Icc (k + 1) M, q4 ^ (a + 1) * r4 ^ (m - k) := by
            rw [← Finset.sum_filter]
            have hset : ((Finset.range (M + 1)).erase k).filter (fun m => k ≤ m) = Finset.Icc (k + 1) M := by
              ext m; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
            rw [hset]
            refine Finset.sum_congr rfl (fun m hm => ?_)
            simp only [Finset.mem_Icc] at hm
            rw [ite_eq_right (by omega)]
          rw [hfilt]
          refine Finset.sum_nbij (fun m => m - k) ?_ ?_ ?_ ?_
          · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
          · intro m₁ hm₁ m₂ hm₂ heq
            simp only [Finset.coe_Icc, Set.mem_Icc] at hm₁ hm₂; dsimp only at heq; omega
          · intro d hd
            simp only [Finset.coe_Icc, Set.mem_Icc] at hd
            exact ⟨k + d, by simp only [Finset.coe_Icc, Set.mem_Icc]; omega, by dsimp only; omega⟩
          · intro _ _; rfl
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ (hp_nonneg k)
        nlinarith [sum_r4_pow_le (M - k)]
    _ = (∑ k ∈ Finset.range (M + 1), p k) * (1 + 24 * q4 ^ (a + 1)) := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * (1 + 24 * q4 ^ (a + 1)) :=
        mul_le_mul_of_nonneg_right hfirst_sum_le (by linarith)
    _ = 1 + 24 * q4 ^ (a + 1) := one_mul _

/-- Renewal occupation count `N_{L, N}(w) = ∑_{n=1}^N 1_{RevFirstPassage L n (w_{0..n-1})}`. -/
noncomputable def occCount (L : ℝ) (N : ℕ) (w : Fin N → ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N,
    if hn : n ≤ N then
      if RevFirstPassage L n (prefixWord n hn w) then (1 : ℝ) else 0
    else 0

theorem occCount_nonneg (L : ℝ) (N : ℕ) (w : Fin N → ℕ) : 0 ≤ occCount L N w :=
  Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)

theorem occCount_le_N (L : ℝ) (N : ℕ) (w : Fin N → ℕ) : occCount L N w ≤ (N : ℝ) := by
  calc occCount L N w
      ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) :=
        Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
    _ = ((Finset.Icc 1 N).card : ℝ) := by simp
    _ = (N : ℝ) := by rw [Nat.card_Icc]; simp

theorem summable_wordWeight_mul_occCount (L : ℝ) (N : ℕ) :
    Summable (fun w : Fin N → ℕ => wordWeight w * occCount L N w) :=
  Summable.of_nonneg_of_le
    (fun w => mul_nonneg (wordWeight_nonneg w) (occCount_nonneg L N w))
    (fun w => mul_le_mul_of_nonneg_left (occCount_le_N L N w) (wordWeight_nonneg w))
    ((summable_wordWeight N).mul_right (N : ℝ))

theorem summable_wordWeight_mul_occCount_sq (L : ℝ) (N : ℕ) :
    Summable (fun w : Fin N → ℕ => wordWeight w * (occCount L N w) ^ 2) :=
  Summable.of_nonneg_of_le
    (fun w => mul_nonneg (wordWeight_nonneg w) (sq_nonneg _))
    (fun w => mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [occCount_nonneg L N w]) (occCount_le_N L N w))
      (wordWeight_nonneg w))
    ((summable_wordWeight N).mul_right ((N : ℝ) ^ 2))

/-- First moment of the time-reversed occupation count: `E[N_{L, N}] ≤ 1`. -/
theorem tsum_occCount_le_one (L : ℝ) (N : ℕ) :
    ∑' w : Fin N → ℕ, wordWeight w * occCount L N w ≤ 1 := by
  have hfun : ∀ w : Fin N → ℕ,
      wordWeight w * occCount L N w =
        ∑ n ∈ Finset.Icc 1 N,
          if hn : n ≤ N then
            if RevFirstPassage L n (prefixWord n hn w) then wordWeight w else 0
          else 0 := by
    intro w
    unfold occCount
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    split_ifs <;> ring
  simp_rw [hfun]
  rw [Summable.tsum_finsetSum (fun n _ => by
    by_cases hn : n ≤ N
    · simp_rw [dite_eq_left hn]; exact summable_wordWeight_ite N _
    · simp_rw [dite_eq_right hn]; exact summable_zero)]
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      (∑' w : Fin N → ℕ, if hn : n ≤ N then
        if RevFirstPassage L n (prefixWord n hn w) then wordWeight w else 0 else 0) =
      ∑' a : Fin n → ℕ, if FirstPassage L n a then wordWeight a else 0 := by
    intro n hn_mem
    have hn : n ≤ N := (Finset.mem_Icc.mp hn_mem).2
    simp_rw [dite_eq_left hn]
    rw [tsum_lift_prefix_ite hn (RevFirstPassage L n), ← (revWordEquiv n).tsum_eq]
    congr 1; ext a
    simp only [revWordEquiv, Equiv.coe_fn_mk, RevFirstPassage, revWord_revWord, wordWeight_revWord]
  rw [Finset.sum_congr rfl hterm]
  exact sum_prob_firstPassage_le_one L N

/-- Conditional second-moment bound given `w 0 = a`:
`E[occCount(cons a v)^2] ≤ 1 + 1224 * (√2)^{a+1}`. -/
private theorem tsum_occCount_cond_le {L : ℝ} (hL : 1 < L) (M a : ℕ) :
    (∑' v : Fin M → ℕ, wordWeight v * (occCount L (M + 1) (Fin.cons a v)) ^ 2) ≤
      1 + 1224 * (Real.sqrt 2) ^ (a + 1) := by
  let ind (k : ℕ) (v : Fin M → ℕ) : ℝ :=
    if hk : k ≤ M then if HitWin L a k (prefixWord k hk v) then (1 : ℝ) else 0 else 0
  let H (v : Fin M → ℕ) : ℝ := ∑ k ∈ Finset.range (M + 1), ind k v
  have hocc_le_H : ∀ v : Fin M → ℕ, occCount L (M + 1) (Fin.cons a v) ≤ H v := by
    intro v
    unfold occCount
    have hbij : H v = ∑ n ∈ Finset.Icc 1 (M + 1), ind (n - 1) v := by
      dsimp only [H]
      refine Finset.sum_nbij (fun k => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ _ k₂ _ heq; dsimp only at heq; omega
      · intro n hn
        simp only [Finset.coe_Icc, Set.mem_Icc] at hn
        exact ⟨n - 1, by simp only [Finset.coe_range, Set.mem_Iio]; omega, by dsimp only; omega⟩
      · intro k _; simp
    rw [hbij]
    refine Finset.sum_le_sum (fun n hn_mem => ?_)
    simp only [Finset.mem_Icc] at hn_mem
    have hn : n ≤ M + 1 := hn_mem.2
    have hn1 : n - 1 ≤ M := by omega
    dsimp only [ind]
    rw [dite_eq_left hn, dite_eq_left hn1]
    split_ifs with hrfp hhit
    · exact le_rfl
    · exfalso
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hpre_eq : prefixWord (k + 1) hn (Fin.cons a v) =
          Fin.cons a (prefixWord k hn1 v) := by
        ext i; refine Fin.cases rfl (fun _ => rfl) i
      rw [hpre_eq] at hrfp
      exact hhit (revFirstPassage_cons_imp_hitWin a (prefixWord k hn1 v) hrfp)
    · norm_num
    · exact le_rfl
  have hH_le : ∀ v : Fin M → ℕ, H v ≤ (M + 1 : ℝ) := by
    intro v
    calc H v ≤ ∑ _k ∈ Finset.range (M + 1), (1 : ℝ) :=
          Finset.sum_le_sum (fun _ _ => by dsimp only [ind]; split_ifs <;> norm_num)
      _ = (M + 1 : ℝ) := by simp
  have hH_nonneg : ∀ v : Fin M → ℕ, 0 ≤ H v := fun v =>
    Finset.sum_nonneg (fun _ _ => by dsimp only [ind]; split_ifs <;> norm_num)
  have hsum_Hsq : Summable (fun v : Fin M → ℕ => wordWeight v * (H v) ^ 2) :=
    Summable.of_nonneg_of_le
      (fun v => mul_nonneg (wordWeight_nonneg v) (sq_nonneg _))
      (fun v => mul_le_mul_of_nonneg_left
        (sq_le_sq' (by linarith [hH_nonneg v]) (hH_le v)) (wordWeight_nonneg v))
      ((summable_wordWeight M).mul_right ((M + 1 : ℝ) ^ 2))
  have hsum_occ : Summable (fun v : Fin M → ℕ => wordWeight v * (occCount L (M + 1) (Fin.cons a v)) ^ 2) :=
    Summable.of_nonneg_of_le
      (fun v => mul_nonneg (wordWeight_nonneg v) (sq_nonneg _))
      (fun v => mul_le_mul_of_nonneg_left
        (sq_le_sq' (by linarith [occCount_nonneg L (M + 1) (Fin.cons a v), hH_nonneg v]) (hocc_le_H v))
        (wordWeight_nonneg v))
      hsum_Hsq
  have hstep1 : (∑' v : Fin M → ℕ, wordWeight v * (occCount L (M + 1) (Fin.cons a v)) ^ 2) ≤
      ∑' v : Fin M → ℕ, wordWeight v * (H v) ^ 2 :=
    Summable.tsum_le_tsum (fun v => mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [occCount_nonneg L (M + 1) (Fin.cons a v), hH_nonneg v]) (hocc_le_H v))
      (wordWeight_nonneg v)) hsum_occ hsum_Hsq
  have hind_sq : ∀ k v, ind k v * ind k v = ind k v := by
    intro k v; dsimp only [ind]; split_ifs <;> ring
  have hHsq_eq : ∀ v : Fin M → ℕ,
      wordWeight v * (H v) ^ 2 =
        (∑ k ∈ Finset.range (M + 1), wordWeight v * ind k v) +
        2 * ∑ k ∈ Finset.range (M + 1), ∑ m ∈ Finset.Icc (k + 1) M,
          wordWeight v * (ind k v * ind m v) := by
    intro v
    have hexp : (H v) ^ 2 = (∑ k ∈ Finset.range (M + 1), ind k v) +
        2 * ∑ k ∈ Finset.range (M + 1), ∑ m ∈ Finset.Icc (k + 1) M, (ind k v * ind m v) := by
      rw [sq]
      change (∑ k ∈ Finset.range (M + 1), ind k v) * (∑ m ∈ Finset.range (M + 1), ind m v) = _
      rw [Finset.sum_mul_sum]
      have hsplit : ∀ k ∈ Finset.range (M + 1),
          ∑ m ∈ Finset.range (M + 1), ind k v * ind m v =
            ind k v + (∑ m ∈ Finset.range k, ind k v * ind m v) +
            (∑ m ∈ Finset.Icc (k + 1) M, ind k v * ind m v) := by
        intro k hk
        have hkM : k ≤ M := by simp only [Finset.mem_range] at hk; omega
        have hset : Finset.range (M + 1) =
            insert k (Finset.range k ∪ Finset.Icc (k + 1) M) := by
          ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]; omega
        have hnot : k ∉ Finset.range k ∪ Finset.Icc (k + 1) M := by
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
        have hd : Disjoint (Finset.range k) (Finset.Icc (k + 1) M) := by
          rw [Finset.disjoint_left]; intro m h1 h2
          simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
        rw [hset, Finset.sum_insert hnot, Finset.sum_union hd, hind_sq k v]; ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hsym : (∑ k ∈ Finset.range (M + 1), ∑ m ∈ Finset.range k, ind k v * ind m v) =
          ∑ k ∈ Finset.range (M + 1), ∑ m ∈ Finset.Icc (k + 1) M, ind k v * ind m v := by
        have h1 : (∑ k ∈ Finset.range (M + 1), ∑ m ∈ Finset.range k, ind k v * ind m v) =
            ∑ k ∈ Finset.range (M + 1), ∑ m ∈ Finset.range (M + 1),
              if m < k then ind k v * ind m v else 0 := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          rw [← Finset.sum_filter]
          congr 1; ext m; simp only [Finset.mem_range, Finset.mem_filter] at hk ⊢; omega
        have h2 : (∑ k ∈ Finset.range (M + 1), ∑ m ∈ Finset.Icc (k + 1) M, ind k v * ind m v) =
            ∑ k ∈ Finset.range (M + 1), ∑ m ∈ Finset.range (M + 1),
              if k < m then ind k v * ind m v else 0 := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          rw [← Finset.sum_filter]
          congr 1; ext m; simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega
        rw [h1, h2, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun m _ => ?_))
        split_ifs <;> ring
      rw [hsym]; ring
    rw [hexp, mul_add, Finset.mul_sum, mul_left_comm, Finset.mul_sum]
    congr 1; congr 1
    refine Finset.sum_congr rfl (fun k _ => Finset.mul_sum _ _ _)
  have hsum_single : ∀ k, Summable (fun v : Fin M → ℕ => wordWeight v * ind k v) := fun k =>
    Summable.of_nonneg_of_le
      (fun v => mul_nonneg (wordWeight_nonneg v) (by dsimp only [ind]; split_ifs <;> norm_num))
      (fun v => by
        have hle : ind k v ≤ 1 := by dsimp only [ind]; split_ifs <;> norm_num
        simpa using mul_le_mul_of_nonneg_left hle (wordWeight_nonneg v))
      (summable_wordWeight M)
  have hsum_pair : ∀ k m, Summable (fun v : Fin M → ℕ => wordWeight v * (ind k v * ind m v)) := fun k m =>
    Summable.of_nonneg_of_le
      (fun v => mul_nonneg (wordWeight_nonneg v)
        (mul_nonneg (by dsimp only [ind]; split_ifs <;> norm_num)
          (by dsimp only [ind]; split_ifs <;> norm_num)))
      (fun v => by
        have h1 : ind k v ≤ 1 := by dsimp only [ind]; split_ifs <;> norm_num
        have h2 : ind m v ≤ 1 := by dsimp only [ind]; split_ifs <;> norm_num
        have h12 : ind k v * ind m v ≤ 1 := by
          have hn1 : 0 ≤ ind k v := by dsimp only [ind]; split_ifs <;> norm_num
          nlinarith
        simpa using mul_le_mul_of_nonneg_left h12 (wordWeight_nonneg v))
      (summable_wordWeight M)
  have hpair_le : ∀ k ∈ Finset.range (M + 1), ∀ m ∈ Finset.Icc (k + 1) M,
      (∑' v : Fin M → ℕ, wordWeight v * (ind k v * ind m v)) ≤
        (∑' v : Fin M → ℕ, wordWeight v * ind k v) * (q4 ^ (a + 1) * r4 ^ (m - k)) := by
    intro k hk_mem m hm_mem
    have hkM : k ≤ M := by simp only [Finset.mem_range] at hk_mem; omega
    have hkm : k < m := (Finset.mem_Icc.mp hm_mem).1
    have hmM : m ≤ M := (Finset.mem_Icc.mp hm_mem).2
    have hlhs_eq : (∑' v : Fin M → ℕ, wordWeight v * (ind k v * ind m v)) =
        ∑' v : Fin M → ℕ,
          if HitWin L a k (prefixWord k hkM v) ∧ HitWin L a m (prefixWord m hmM v)
          then wordWeight v else 0 := by
      congr 1; ext v; dsimp only [ind]; rw [dite_eq_left hkM, dite_eq_left hmM]
      by_cases h1 : HitWin L a k (prefixWord k hkM v) <;>
        by_cases h2 : HitWin L a m (prefixWord m hmM v) <;> simp [h1, h2]
    have hrhs_eq : (∑' v : Fin M → ℕ, wordWeight v * ind k v) =
        ∑' u : Fin k → ℕ, if HitWin L a k u then wordWeight u else 0 := by
      have h1 : (∑' v : Fin M → ℕ, wordWeight v * ind k v) =
          ∑' v : Fin M → ℕ, if HitWin L a k (prefixWord k hkM v) then wordWeight v else 0 := by
        congr 1; ext v; dsimp only [ind]; rw [dite_eq_left hkM]; split_ifs <;> ring
      rw [h1, tsum_lift_prefix_ite hkM (HitWin L a k)]
    rw [hlhs_eq, hrhs_eq]
    have h := tsum_prefix_and_tail_le (M := M) (k := k) (m := m) hkm.le hmM
      (HitWin L a k)
      (fun t => (2 : ℝ) ^ wordSum t < (3 : ℝ) ^ (m - k) * (2 : ℝ) ^ (a + 1))
      (fun v => HitWin L a k (prefixWord k hkM v) ∧ HitWin L a m (prefixWord m hmM v))
      (fun v ⟨hhk, hhm⟩ => by
        refine ⟨hhk, ?_⟩
        have hsum_eq := wordSum_prefix_add_suffix hkm.le (prefixWord m hmM v)
        rw [prefixWord_prefixWord hkm.le hmM v] at hsum_eq
        exact hitWin_tail_bound hL hkm.le hsum_eq hhk hhm)
    exact h.trans (mul_le_mul_of_nonneg_left (prob_walk_below_pow_two (m - k) a)
      (tsum_nonneg (fun u => by split_ifs; exact wordWeight_nonneg u; exact le_rfl)))
  have hS1_eq : (∑ k ∈ Finset.range (M + 1), ∑' v : Fin M → ℕ, wordWeight v * ind k v) =
      ∑ k ∈ Finset.range (M + 1),
        (∑' v : Fin M → ℕ, if hk : k ≤ M then
          if HitWin L a k (prefixWord k hk v) then wordWeight v else 0 else 0) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    congr 1; ext v; dsimp only [ind]; split_ifs <;> ring
  have hS1_le : (∑ k ∈ Finset.range (M + 1), ∑' v : Fin M → ℕ, wordWeight v * ind k v) ≤
      1 + 24 * q4 ^ (a + 1) := by
    rw [hS1_eq]; exact sum_prob_hitWin_le hL a M
  have hq4_nonneg : 0 ≤ q4 ^ (a + 1) := pow_nonneg q4_pos.le (a + 1)
  have hHsq_bound : (∑' v : Fin M → ℕ, wordWeight v * (H v) ^ 2) ≤
      (1 + 24 * q4 ^ (a + 1)) * (1 + 48 * q4 ^ (a + 1)) := by
    simp_rw [hHsq_eq]
    have hsA : Summable (fun v : Fin M → ℕ => ∑ k ∈ Finset.range (M + 1), wordWeight v * ind k v) :=
      summable_sum (fun k _ => hsum_single k)
    have hsB : Summable (fun v : Fin M → ℕ =>
        2 * ∑ k ∈ Finset.range (M + 1), ∑ m ∈ Finset.Icc (k + 1) M,
          wordWeight v * (ind k v * ind m v)) :=
      (summable_sum (fun k _ => summable_sum (fun m _ => hsum_pair k m))).mul_left 2
    rw [Summable.tsum_add hsA hsB, tsum_mul_left,
      Summable.tsum_finsetSum (fun k _ => hsum_single k),
      Summable.tsum_finsetSum (fun k _ => summable_sum (fun m _ => hsum_pair k m))]
    have hoff : (∑ k ∈ Finset.range (M + 1),
          ∑' v : Fin M → ℕ, ∑ m ∈ Finset.Icc (k + 1) M, wordWeight v * (ind k v * ind m v)) ≤
        (∑ k ∈ Finset.range (M + 1), ∑' v : Fin M → ℕ, wordWeight v * ind k v) *
          (24 * q4 ^ (a + 1)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hkM : k ≤ M := by simp only [Finset.mem_range] at hk; omega
      rw [Summable.tsum_finsetSum (fun m _ => hsum_pair k m)]
      calc (∑ m ∈ Finset.Icc (k + 1) M, ∑' v : Fin M → ℕ, wordWeight v * (ind k v * ind m v))
          ≤ ∑ m ∈ Finset.Icc (k + 1) M,
              (∑' v : Fin M → ℕ, wordWeight v * ind k v) * (q4 ^ (a + 1) * r4 ^ (m - k)) :=
            Finset.sum_le_sum (fun m hm => hpair_le k hk m hm)
        _ = (∑' v : Fin M → ℕ, wordWeight v * ind k v) *
              (q4 ^ (a + 1) * ∑ m ∈ Finset.Icc (k + 1) M, r4 ^ (m - k)) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ = (∑' v : Fin M → ℕ, wordWeight v * ind k v) *
              (q4 ^ (a + 1) * ∑ d ∈ Finset.Icc 1 (M - k), r4 ^ d) := by
            congr 2
            refine Finset.sum_nbij (fun m => m - k) ?_ ?_ ?_ ?_
            · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
            · intro m₁ hm₁ m₂ hm₂ heq
              simp only [Finset.coe_Icc, Set.mem_Icc] at hm₁ hm₂; dsimp only at heq; omega
            · intro d hd
              simp only [Finset.coe_Icc, Set.mem_Icc] at hd
              exact ⟨k + d, by simp only [Finset.coe_Icc, Set.mem_Icc]; omega, by dsimp only; omega⟩
            · intro _ _; rfl
        _ ≤ (∑' v : Fin M → ℕ, wordWeight v * ind k v) * (24 * q4 ^ (a + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (tsum_nonneg (fun v =>
              mul_nonneg (wordWeight_nonneg v) (by dsimp only [ind]; split_ifs <;> norm_num)))
            nlinarith [sum_r4_pow_le (M - k)]
    have hS1_nonneg : 0 ≤ ∑ k ∈ Finset.range (M + 1), ∑' v : Fin M → ℕ, wordWeight v * ind k v :=
      Finset.sum_nonneg (fun k _ => tsum_nonneg (fun v =>
        mul_nonneg (wordWeight_nonneg v) (by dsimp only [ind]; split_ifs <;> norm_num)))
    nlinarith
  have hq_le_sq : q4 ^ (a + 1) ≤ (Real.sqrt 2) ^ (a + 1) := by
    have h1 : q4 ≤ Real.sqrt 2 := by
      have hq1 : 1 ≤ q4 := by linarith [q4_gt]
      nlinarith [q4_sq]
    exact pow_le_pow_left₀ q4_pos.le h1 (a + 1)
  have hq_sq_eq : (q4 ^ (a + 1)) ^ 2 = (Real.sqrt 2) ^ (a + 1) := by
    rw [← pow_mul, mul_comm (a + 1) 2, pow_mul, q4_sq]
  have hpoly : (1 + 24 * q4 ^ (a + 1)) * (1 + 48 * q4 ^ (a + 1)) ≤
      1 + 1224 * (Real.sqrt 2) ^ (a + 1) := by
    have hexp : (1 + 24 * q4 ^ (a + 1)) * (1 + 48 * q4 ^ (a + 1)) =
        1 + 72 * q4 ^ (a + 1) + 1152 * (q4 ^ (a + 1)) ^ 2 := by ring
    rw [hexp, hq_sq_eq]
    linarith
  exact hstep1.trans (hHsq_bound.trans hpoly)

/-- Marginalizing `Fin (M + 1) → ℕ` over the first coordinate `w 0 = a` and tail `Fin.tail w = v`
for any bounded nonnegative function `F`. -/
private theorem tsum_cons_split {M : ℕ} (F : (Fin (M + 1) → ℕ) → ℝ)
    (hF0 : ∀ w, 0 ≤ F w) (C : ℝ) (hFC : ∀ w, F w ≤ C) :
    (∑' w : Fin (M + 1) → ℕ, wordWeight w * F w) =
      ∑' a : ℕ, geomWeight a * ∑' v : Fin M → ℕ, wordWeight v * F (Fin.cons a v) := by
  let e : ℕ × (Fin M → ℕ) ≃ (Fin (M + 1) → ℕ) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun w => (w 0, Fin.tail w)
      left_inv := fun ⟨a, v⟩ => Prod.ext (by simp) (by ext i; simp)
      right_inv := fun w => Fin.cons_self_tail w }
  rw [← e.tsum_eq]
  let g : ℕ → (Fin M → ℕ) → ℝ := fun a v => geomWeight a * (wordWeight v * F (Fin.cons a v))
  have hrew : (fun p : ℕ × (Fin M → ℕ) => wordWeight (e p) * F (e p)) =
      fun p => g p.1 p.2 := by
    ext ⟨a, v⟩
    change wordWeight (Fin.cons a v) * F (Fin.cons a v) = _
    dsimp only [g]
    rw [wordWeight_cons]; ring
  rw [hrew]
  have hprod : Summable (fun p : ℕ × (Fin M → ℕ) => g p.1 p.2) :=
    Summable.of_nonneg_of_le
      (fun p => mul_nonneg (geomWeight_nonneg p.1) (mul_nonneg (wordWeight_nonneg p.2) (hF0 _)))
      (fun p => by
        dsimp only [g]
        have h1 := mul_le_mul_of_nonneg_left (hFC (Fin.cons p.1 p.2)) (wordWeight_nonneg p.2)
        have h2 := mul_le_mul_of_nonneg_left h1 (geomWeight_nonneg p.1)
        linarith)
      ((Summable.mul_of_nonneg summable_geomWeight (summable_wordWeight M)
        geomWeight_nonneg wordWeight_nonneg).mul_right C)
  have hrow : ∀ a : ℕ, Summable (g a) := fun a =>
    (Summable.of_nonneg_of_le
      (fun v => mul_nonneg (wordWeight_nonneg v) (hF0 _))
      (fun v => mul_le_mul_of_nonneg_left (hFC _) (wordWeight_nonneg v))
      ((summable_wordWeight M).mul_right C)).mul_left _
  have hts : (∑' p : ℕ × (Fin M → ℕ), g p.1 p.2) = ∑' a : ℕ, ∑' v : Fin M → ℕ, g a v :=
    hprod.tsum_prod' hrow
  rw [hts]
  refine tsum_congr (fun a => ?_)
  exact tsum_mul_left

/-- **Uniform Renewal Occupation Second-Moment Bound (`E[N_{L, N}^2] ≤ 3061`):**
completely uniform in `L > 1` and horizon `N ≥ 1`, proved purely discretely via quarter-moment
Markov contraction (`s = 1/4`) without Strong Markov or infinite-sequence measure theory. -/
theorem tsum_occCount_sq_le {L : ℝ} (hL : 1 < L) (N : ℕ) (hN : 1 ≤ N) :
    ∑' w : Fin N → ℕ, wordWeight w * (occCount L N w) ^ 2 ≤ 3061 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [tsum_cons_split (fun w => (occCount L (M + 1) w) ^ 2)
    (fun w => sq_nonneg _) (((M + 1 : ℕ) : ℝ) ^ 2)
    (fun w => sq_le_sq' (by linarith [occCount_nonneg L (M + 1) w]) (occCount_le_N L (M + 1) w))]
  have hcond : ∀ a : ℕ,
      (∑' v : Fin M → ℕ, wordWeight v * (occCount L (M + 1) (Fin.cons a v)) ^ 2) ≤
        1 + 1224 * (Real.sqrt 2) ^ (a + 1) := tsum_occCount_cond_le hL M
  have hs2_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs_geom_sq := summable_geomWeight_mul_pow (t := Real.sqrt 2) (Real.sqrt_nonneg 2) hs2_lt2
  have htsum_sq := tsum_geomWeight_mul_pow (t := Real.sqrt 2) (Real.sqrt_nonneg 2) hs2_lt2
  have hmajor : Summable (fun a : ℕ => geomWeight a * (1 + 1224 * (Real.sqrt 2) ^ (a + 1))) := by
    have hrew : (fun a : ℕ => geomWeight a * (1 + 1224 * (Real.sqrt 2) ^ (a + 1))) =
        fun a => geomWeight a + 1224 * (geomWeight a * (Real.sqrt 2) ^ (a + 1)) := by
      ext a; ring
    rw [hrew]
    exact summable_geomWeight.add (hs_geom_sq.mul_left 1224)
  have hlhs_summable : Summable (fun a : ℕ =>
      geomWeight a * ∑' v : Fin M → ℕ, wordWeight v * (occCount L (M + 1) (Fin.cons a v)) ^ 2) :=
    Summable.of_nonneg_of_le
      (fun a => mul_nonneg (geomWeight_nonneg a)
        (tsum_nonneg (fun v => mul_nonneg (wordWeight_nonneg v) (sq_nonneg _))))
      (fun a => mul_le_mul_of_nonneg_left (hcond a) (geomWeight_nonneg a))
      hmajor
  calc (∑' a : ℕ, geomWeight a *
          ∑' v : Fin M → ℕ, wordWeight v * (occCount L (M + 1) (Fin.cons a v)) ^ 2)
      ≤ ∑' a : ℕ, geomWeight a * (1 + 1224 * (Real.sqrt 2) ^ (a + 1)) :=
        Summable.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (hcond a) (geomWeight_nonneg a))
          hlhs_summable hmajor
    _ = ∑' a : ℕ, (geomWeight a + 1224 * (geomWeight a * (Real.sqrt 2) ^ (a + 1))) := by
        congr 1; ext a; ring
    _ = (∑' a : ℕ, geomWeight a) + 1224 * ∑' a : ℕ, geomWeight a * (Real.sqrt 2) ^ (a + 1) := by
        rw [Summable.tsum_add summable_geomWeight (hs_geom_sq.mul_left 1224), tsum_mul_left]
    _ = 1 + 1224 * (Real.sqrt 2 / (2 - Real.sqrt 2)) := by rw [tsum_geomWeight, htsum_sq]
    _ ≤ 3061 := by
        have hs2_le : Real.sqrt 2 < 1.42 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        have hden : 0 < 2 - Real.sqrt 2 := by linarith
        have hfrac : Real.sqrt 2 / (2 - Real.sqrt 2) < 2.5 := by
          rw [div_lt_iff₀ hden]; linarith
        linarith

/-! ## Section 4: Stopped 3-Adic Density `H_stopped`, Discrete Self-Adjointness, & Uniform Tail Bound -/

/-- Stopped `3`-adic density `H_{L, N}(y)` on `ZMod (3^N)`:
`H_{L, N}(y) = ∑_{n=1}^N 3^n ∑'_{u ∈ E_n(L), wordY n u = y mod 3^n} wordWeight u`. -/
noncomputable def H_stopped (L : ℝ) (N : ℕ) (y : ZMod (3 ^ N)) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N,
    if hn : n ≤ N then
      (3 : ℝ) ^ n * ∑' u : Fin n → ℕ,
        if RevFirstPassage L n u ∧ wordY n u = proj3 hn y then wordWeight u else 0
    else 0

theorem H_stopped_nonneg (L : ℝ) (N : ℕ) (y : ZMod (3 ^ N)) : 0 ≤ H_stopped L N y := by
  unfold H_stopped
  refine Finset.sum_nonneg (fun n _ => ?_)
  split_ifs
  · exact mul_nonneg (by positivity)
      (tsum_nonneg (fun u => by split_ifs; exact wordWeight_nonneg u; exact le_rfl))
  · exact le_rfl

/-- Forward-tuple representation of `H_stopped` by time-reversal invariance. -/
theorem H_stopped_eq_forward (L : ℝ) (N : ℕ) (y : ZMod (3 ^ N)) :
    H_stopped L N y =
      ∑ n ∈ Finset.Icc 1 N,
        if hn : n ≤ N then
          (3 : ℝ) ^ n * ∑' a : Fin n → ℕ,
            if FirstPassage L n a ∧ wordY n (revWord a) = proj3 hn y then wordWeight a else 0
        else 0 := by
  unfold H_stopped
  refine Finset.sum_congr rfl (fun n _ => ?_)
  split_ifs with hn
  · congr 1
    rw [← (revWordEquiv n).tsum_eq]
    congr 1; ext a
    simp only [revWordEquiv, Equiv.coe_fn_mk, RevFirstPassage, revWord_revWord, wordWeight_revWord]
  · rfl

/-- **Discrete Self-Adjointness Identity** on `ZMod (3^N)`:
`3^{-N} ∑_y H_{L, N}(y) f(y) = ∑_{n=1}^N E_w[1_{E_n(L)}(w_{0..n-1}) * E[f | F_n](Y_n(w))]`. -/
theorem H_stopped_self_adjoint (L : ℝ) (N : ℕ) (f : ZMod (3 ^ N) → ℝ) :
    ((3 : ℝ) ^ N)⁻¹ * ∑ y : ZMod (3 ^ N), H_stopped L N y * f y =
      ∑ n ∈ Finset.Icc 1 N,
        if hn : n ≤ N then
          ∑' w : Fin N → ℕ,
            if RevFirstPassage L n (prefixWord n hn w) then
              wordWeight w * condExp3 hn f (proj3 hn (wordY N w))
            else 0
        else 0 := by
  unfold H_stopped
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n hn_mem => ?_)
  have hn : n ≤ N := (Finset.mem_Icc.mp hn_mem).2
  simp_rw [dite_eq_left hn]
  rw [sum_univ_eq_sum_fiber3 hn]
  have hfib : ∀ z : ZMod (3 ^ n),
      (∑ y ∈ fiber3 hn z,
        ((3 : ℝ) ^ n * ∑' u : Fin n → ℕ,
          if RevFirstPassage L n u ∧ wordY n u = proj3 hn y then wordWeight u else 0) * f y) =
      ((3 : ℝ) ^ n * ∑' u : Fin n → ℕ,
        if RevFirstPassage L n u ∧ wordY n u = z then wordWeight u else 0) *
        ∑ y ∈ fiber3 hn z, f y := by
    intro z
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y hy => ?_)
    have hyz : proj3 hn y = z := (Finset.mem_filter.mp hy).2
    rw [hyz]
  simp_rw [hfib]
  rw [Finset.mul_sum]
  have hterm : ∀ z : ZMod (3 ^ n),
      ((3 : ℝ) ^ N)⁻¹ * (((3 : ℝ) ^ n * ∑' u : Fin n → ℕ,
        if RevFirstPassage L n u ∧ wordY n u = z then wordWeight u else 0) *
        ∑ y ∈ fiber3 hn z, f y) =
      ∑' u : Fin n → ℕ,
        if RevFirstPassage L n u ∧ wordY n u = z then wordWeight u * condExp3 hn f z else 0 := by
    intro z
    have hpow : ((3 : ℝ) ^ N)⁻¹ * (3 : ℝ) ^ n = ((3 : ℝ) ^ (N - n))⁻¹ := by
      have hN : (3 : ℝ) ^ N = (3 : ℝ) ^ n * (3 : ℝ) ^ (N - n) := by
        rw [← pow_add, Nat.add_sub_of_le hn]
      rw [hN, mul_inv]
      have h3n : (3 : ℝ) ^ n ≠ 0 := by positivity
      field_simp
    have hrearr : ((3 : ℝ) ^ N)⁻¹ * (((3 : ℝ) ^ n * ∑' u : Fin n → ℕ,
          if RevFirstPassage L n u ∧ wordY n u = z then wordWeight u else 0) *
          ∑ y ∈ fiber3 hn z, f y) =
        (∑' u : Fin n → ℕ,
          if RevFirstPassage L n u ∧ wordY n u = z then wordWeight u else 0) *
          condExp3 hn f z := by
      unfold condExp3
      calc _ = (((3 : ℝ) ^ N)⁻¹ * (3 : ℝ) ^ n) * (∑ y ∈ fiber3 hn z, f y) *
                (∑' u : Fin n → ℕ,
                  if RevFirstPassage L n u ∧ wordY n u = z then wordWeight u else 0) := by ring
        _ = ((3 : ℝ) ^ (N - n))⁻¹ * (∑ y ∈ fiber3 hn z, f y) *
              (∑' u : Fin n → ℕ,
                if RevFirstPassage L n u ∧ wordY n u = z then wordWeight u else 0) := by rw [hpow]
        _ = _ := by ring
    rw [hrearr, ← tsum_mul_right]
    congr 1; ext u; split_ifs <;> ring
  simp_rw [hterm]
  rw [← Summable.tsum_finsetSum (fun z _ => by
    have h : (fun u : Fin n → ℕ =>
        if RevFirstPassage L n u ∧ wordY n u = z then wordWeight u * condExp3 hn f z else 0) =
        fun u => (if RevFirstPassage L n u ∧ wordY n u = z then wordWeight u else 0) * condExp3 hn f z := by
      ext u; split_ifs <;> ring
    rw [h]
    exact (summable_wordWeight_ite n _).mul_right _)]
  have hcollapse : ∀ u : Fin n → ℕ,
      (∑ z : ZMod (3 ^ n),
        if RevFirstPassage L n u ∧ wordY n u = z then wordWeight u * condExp3 hn f z else 0) =
      wordWeight u * (if RevFirstPassage L n u then condExp3 hn f (wordY n u) else 0) := by
    intro u
    by_cases hrfp : RevFirstPassage L n u
    · rw [ite_eq_left hrfp, Finset.sum_eq_single (wordY n u)]
      · rw [ite_eq_left ⟨hrfp, rfl⟩]
      · intro z _ hne; exact ite_eq_right (fun h => hne h.2.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hrfp, mul_zero]
      exact Finset.sum_eq_zero (fun z _ => ite_eq_right (fun h => hrfp h.1))
  simp_rw [hcollapse]
  -- Lift from `Fin n → ℕ` to `Fin N → ℕ` via `tsum_lift_prefix`
  let g : (Fin n → ℕ) → ℝ := fun u =>
    if RevFirstPassage L n u then condExp3 hn f (wordY n u) else 0
  have hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ZMod (3 ^ n), |condExp3 hn f z| ≤ C :=
    ⟨∑ z : ZMod (3 ^ n), |condExp3 hn f z|, Finset.sum_nonneg (fun _ _ => abs_nonneg _),
      fun z => Finset.single_le_sum (f := fun z : ZMod (3 ^ n) => |condExp3 hn f z|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ z)⟩
  obtain ⟨C, hC0, hC⟩ := hbound
  have hg_sum : Summable (fun u : Fin n → ℕ => wordWeight u * |g u|) :=
    Summable.of_nonneg_of_le
      (fun u => mul_nonneg (wordWeight_nonneg u) (abs_nonneg _))
      (fun u => mul_le_mul_of_nonneg_left (by
        dsimp only [g]; split_ifs
        · exact hC _
        · rw [abs_zero]; exact hC0) (wordWeight_nonneg u))
      ((summable_wordWeight n).mul_right C)
  rw [← tsum_lift_prefix hn g hg_sum]
  congr 1; ext w
  dsimp only [g]
  rw [proj3_wordY_prefix hn w]
  split_ifs <;> ring

/-- Normalization bound `3^{-N} ∑_y H_{L, N}(y) ≤ 1`. -/
theorem H_stopped_avg_le_one (L : ℝ) (N : ℕ) :
    ((3 : ℝ) ^ N)⁻¹ * ∑ y : ZMod (3 ^ N), H_stopped L N y ≤ 1 := by
  have h := H_stopped_self_adjoint L N (fun _ => 1)
  have h1 : ∀ y : ZMod (3 ^ N), H_stopped L N y * 1 = H_stopped L N y := fun _ => mul_one _
  simp_rw [h1] at h
  rw [h]
  have hce1 : ∀ (n : ℕ) (hn : n ≤ N) (z : ZMod (3 ^ n)), condExp3 hn (fun _ => (1 : ℝ)) z = 1 := by
    intro n hn z
    unfold condExp3
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_fiber3 hn z]
    push_cast
    exact inv_mul_cancel₀ (by positivity)
  have hrew : (∑ n ∈ Finset.Icc 1 N,
      if hn : n ≤ N then
        ∑' w : Fin N → ℕ,
          if RevFirstPassage L n (prefixWord n hn w) then
            wordWeight w * condExp3 hn (fun _ => (1 : ℝ)) (proj3 hn (wordY N w))
          else 0
      else 0) = ∑' w : Fin N → ℕ, wordWeight w * occCount L N w := by
    have hpt : ∀ w : Fin N → ℕ,
        wordWeight w * occCount L N w =
          ∑ n ∈ Finset.Icc 1 N,
            if hn : n ≤ N then
              if RevFirstPassage L n (prefixWord n hn w) then wordWeight w else 0
            else 0 := by
      intro w; unfold occCount; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n _ => by split_ifs <;> ring)
    simp_rw [hpt]
    rw [Summable.tsum_finsetSum (fun n _ => by
      by_cases hn : n ≤ N
      · simp_rw [dite_eq_left hn]; exact summable_wordWeight_ite N _
      · simp_rw [dite_eq_right hn]; exact summable_zero)]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    split_ifs with hn
    · congr 1; ext w; rw [hce1 n hn]; split_ifs <;> ring
    · rw [tsum_zero]
  rw [hrew]
  exact tsum_occCount_le_one L N

/-- Relation between `P(wordY N w ∈ B)` and `3^{-N} ∑_{y ∈ B} h_m N y`. -/
theorem prob_wordY_mem_eq (N : ℕ) (B : Finset (ZMod (3 ^ N))) :
    (∑' w : Fin N → ℕ, if wordY N w ∈ B then wordWeight w else 0) =
      ((3 : ℝ) ^ N)⁻¹ * ∑ y ∈ B, h_m N y := by
  unfold h_m
  rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  rw [← Summable.tsum_finsetSum (fun y _ => summable_wordWeight_ite N _)]
  congr 1; ext w
  by_cases hmem : wordY N w ∈ B
  · rw [ite_eq_left hmem, Finset.sum_eq_single (wordY N w)]
    · simp
    · intro b _ hne; simp [hne.symm]
    · intro hnot; exact absurd hmem hnot
  · rw [ite_eq_right hmem]
    symm
    refine Finset.sum_eq_zero (fun y hy => ?_)
    have hne : wordY N w ≠ y := fun heq => hmem (heq ▸ hy)
    simp [hne]

/-- **Main Theorem of Module 4 (Discrete Dual Doob Uniform Tail Bound):**
Assuming `TaoProp114`, the stopped `3`-adic densities `H_{L, N}` are uniformly integrable
uniformly over all `L > 1` and all horizons `N ≥ 1`:
for every `ε > 0`, there exists `M ≥ 1` such that for all `L > 1` and `N ≥ 1`,
`3^{-N} ∑_{y : H_{L, N}(y) > M} H_{L, N}(y) ≤ ε`. -/
theorem dual_doob_uniform_tail (h_tao : TaoProp114) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 1 ≤ M ∧
      ∀ L : ℝ, 1 < L → ∀ N : ℕ, 1 ≤ N →
        ((3 : ℝ) ^ N)⁻¹ * ∑ y : ZMod (3 ^ N),
          (if M < H_stopped L N y then H_stopped L N y else 0) ≤ ε := by
  intro ε hε
  set t : ℝ := ε / (2 * 3061)
  have ht_pos : 0 < t := by positivity
  obtain ⟨δ, hδ_pos, hdui⟩ := discrete_uniform_integrability h_tao (t * ε / 2) (by positivity)
  set r : ℝ := min δ (ε / 2)
  have hr_pos : 0 < r := lt_min hδ_pos (half_pos hε)
  set M : ℝ := max 1 (r⁻¹ ^ 2)
  have hM_ge1 : 1 ≤ M := le_max_left 1 _
  have hM_pos : 0 < M := by linarith
  have hsqM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  have hsqM_inv_le_r : (Real.sqrt M)⁻¹ ≤ r := by
    have h1 : r⁻¹ ≤ Real.sqrt M := by
      rw [Real.le_sqrt (by positivity) hM_pos.le]
      exact le_max_right 1 _
    calc (Real.sqrt M)⁻¹ ≤ (r⁻¹)⁻¹ := inv_anti₀ (by positivity) h1
      _ = r := inv_inv r
  have hsqM_inv_le_δ : (Real.sqrt M)⁻¹ ≤ δ := hsqM_inv_le_r.trans (min_le_left _ _)
  have hsqM_inv_le_eps : (Real.sqrt M)⁻¹ ≤ ε / 2 := hsqM_inv_le_r.trans (min_le_right _ _)
  refine ⟨M, hM_ge1, ?_⟩
  intro L hL N hN
  let f : ZMod (3 ^ N) → ℝ := fun y => if M < H_stopped L N y then 1 else 0
  have hf_nonneg : ∀ y, 0 ≤ f y := fun y => by dsimp only [f]; split_ifs <;> norm_num
  have hf_le1 : ∀ y, f y ≤ 1 := fun y => by dsimp only [f]; split_ifs <;> norm_num
  have hf_avg_le : ((3 : ℝ) ^ N)⁻¹ * ∑ y : ZMod (3 ^ N), f y ≤ M⁻¹ := by
    have hpt : ∀ y : ZMod (3 ^ N), M * f y ≤ H_stopped L N y := by
      intro y; dsimp only [f]; split_ifs with h
      · linarith
      · rw [mul_zero]; exact H_stopped_nonneg L N y
    have hsum : M * ∑ y : ZMod (3 ^ N), f y ≤ ∑ y : ZMod (3 ^ N), H_stopped L N y := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun y _ => hpt y)
    have hmul : M * (((3 : ℝ) ^ N)⁻¹ * ∑ y : ZMod (3 ^ N), f y) ≤ 1 := by
      calc M * (((3 : ℝ) ^ N)⁻¹ * ∑ y : ZMod (3 ^ N), f y)
          = ((3 : ℝ) ^ N)⁻¹ * (M * ∑ y : ZMod (3 ^ N), f y) := by ring
        _ ≤ ((3 : ℝ) ^ N)⁻¹ * ∑ y : ZMod (3 ^ N), H_stopped L N y :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ 1 := H_stopped_avg_le_one L N
    calc ((3 : ℝ) ^ N)⁻¹ * ∑ y : ZMod (3 ^ N), f y
        = M⁻¹ * (M * (((3 : ℝ) ^ N)⁻¹ * ∑ y : ZMod (3 ^ N), f y)) := by field_simp
      _ ≤ M⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = M⁻¹ := mul_one _
  set η : ℝ := (Real.sqrt M)⁻¹
  have hη_pos : 0 < η := inv_pos.mpr hsqM_pos
  let B : Finset (ZMod (3 ^ N)) := Finset.univ.filter (ExceedsMax N f η)
  have hB_card_le : (B.card : ℝ) / (3 : ℝ) ^ N ≤ δ := by
    have hdoob : η * (B.card : ℝ) ≤ ∑ y : ZMod (3 ^ N), f y :=
      discrete_doob_weak_one_one f hf_nonneg hη_pos
    have h1 : η * ((B.card : ℝ) / (3 : ℝ) ^ N) ≤ M⁻¹ := by
      calc η * ((B.card : ℝ) / (3 : ℝ) ^ N)
          = ((3 : ℝ) ^ N)⁻¹ * (η * (B.card : ℝ)) := by ring
        _ ≤ ((3 : ℝ) ^ N)⁻¹ * ∑ y : ZMod (3 ^ N), f y :=
            mul_le_mul_of_nonneg_left hdoob (by positivity)
        _ ≤ M⁻¹ := hf_avg_le
    have h2 : (B.card : ℝ) / (3 : ℝ) ^ N ≤ η⁻¹ * M⁻¹ := by
      calc (B.card : ℝ) / (3 : ℝ) ^ N
          = η⁻¹ * (η * ((B.card : ℝ) / (3 : ℝ) ^ N)) := by field_simp
        _ ≤ η⁻¹ * M⁻¹ := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : η⁻¹ * M⁻¹ = (Real.sqrt M)⁻¹ := by
      dsimp only [η]
      rw [inv_inv]
      have hsq_ne : Real.sqrt M ≠ 0 := hsqM_pos.ne'
      have hM_ne : M ≠ 0 := hM_pos.ne'
      field_simp
      exact Real.sq_sqrt hM_pos.le
    rw [h3] at h2
    exact h2.trans hsqM_inv_le_δ
  have hprobB : (∑' w : Fin N → ℕ, if wordY N w ∈ B then wordWeight w else 0) ≤ t * ε / 2 := by
    rw [prob_wordY_mem_eq N B]
    exact hdui N hN B hB_card_le
  have hlhs_eq : ((3 : ℝ) ^ N)⁻¹ * ∑ y : ZMod (3 ^ N),
        (if M < H_stopped L N y then H_stopped L N y else 0) =
      ((3 : ℝ) ^ N)⁻¹ * ∑ y : ZMod (3 ^ N), H_stopped L N y * f y := by
    congr 1; refine Finset.sum_congr rfl (fun y _ => by dsimp only [f]; split_ifs <;> ring)
  rw [hlhs_eq, H_stopped_self_adjoint L N f]
  have hsum_n : ∀ n ∈ Finset.Icc 1 N,
      Summable (fun w : Fin N → ℕ =>
        if hn : n ≤ N then
          if RevFirstPassage L n (prefixWord n hn w) then
            wordWeight w * condExp3 hn f (proj3 hn (wordY N w))
          else 0
        else 0) := by
    intro n _
    by_cases hn : n ≤ N
    · simp_rw [dite_eq_left hn]
      exact Summable.of_nonneg_of_le
        (fun w => by
          split_ifs
          · exact mul_nonneg (wordWeight_nonneg w) (condExp3_nonneg hn hf_nonneg _)
          · exact le_rfl)
        (fun w => by
          split_ifs
          · simpa using mul_le_mul_of_nonneg_left (condExp3_le_one hn hf_le1 _) (wordWeight_nonneg w)
          · exact wordWeight_nonneg w)
        (summable_wordWeight N)
    · simp_rw [dite_eq_right hn]; exact summable_zero
  have hswap : (∑ n ∈ Finset.Icc 1 N,
      if hn : n ≤ N then
        ∑' w : Fin N → ℕ,
          if RevFirstPassage L n (prefixWord n hn w) then
            wordWeight w * condExp3 hn f (proj3 hn (wordY N w))
          else 0
      else 0) =
    ∑' w : Fin N → ℕ, ∑ n ∈ Finset.Icc 1 N,
      if hn : n ≤ N then
        if RevFirstPassage L n (prefixWord n hn w) then
          wordWeight w * condExp3 hn f (proj3 hn (wordY N w))
        else 0
      else 0 := by
    rw [Summable.tsum_finsetSum hsum_n]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    split_ifs with hn
    · rfl
    · rw [tsum_zero]
  rw [hswap]
  have hpt_w : ∀ w : Fin N → ℕ,
      (∑ n ∈ Finset.Icc 1 N,
        if hn : n ≤ N then
          if RevFirstPassage L n (prefixWord n hn w) then
            wordWeight w * condExp3 hn f (proj3 hn (wordY N w))
          else 0
        else 0) ≤
      η * (wordWeight w * occCount L N w) +
      (t / 2) * (wordWeight w * (occCount L N w) ^ 2) +
      (1 / (2 * t)) * (if wordY N w ∈ B then wordWeight w else 0) := by
    intro w
    by_cases hB : wordY N w ∈ B
    · have h1 : (∑ n ∈ Finset.Icc 1 N,
          if hn : n ≤ N then
            if RevFirstPassage L n (prefixWord n hn w) then
              wordWeight w * condExp3 hn f (proj3 hn (wordY N w))
            else 0
          else 0) ≤ wordWeight w * occCount L N w := by
        unfold occCount
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun n _ => ?_)
        split_ifs with hn hrfp
        · simpa [mul_one] using mul_le_mul_of_nonneg_left (condExp3_le_one hn hf_le1 _) (wordWeight_nonneg w)
        · rw [mul_zero]
        · rw [mul_zero]
      have hamgm : occCount L N w ≤ (t / 2) * (occCount L N w) ^ 2 + (1 / (2 * t)) := by
        have hsq : 0 ≤ (t * occCount L N w - 1) ^ 2 := sq_nonneg _
        have hmul : 2 * t * occCount L N w ≤ t ^ 2 * (occCount L N w) ^ 2 + 1 := by linarith
        have hdiv : (2 * t * occCount L N w) / (2 * t) ≤
            (t ^ 2 * (occCount L N w) ^ 2 + 1) / (2 * t) :=
          div_le_div_of_nonneg_right hmul (by positivity)
        have hl : (2 * t * occCount L N w) / (2 * t) = occCount L N w := by field_simp
        have hr : (t ^ 2 * (occCount L N w) ^ 2 + 1) / (2 * t) =
            (t / 2) * (occCount L N w) ^ 2 + 1 / (2 * t) := by field_simp
        linarith
      rw [ite_eq_left hB]
      have hη_term : 0 ≤ η * (wordWeight w * occCount L N w) :=
        mul_nonneg hη_pos.le (mul_nonneg (wordWeight_nonneg w) (occCount_nonneg L N w))
      have h2 : wordWeight w * occCount L N w ≤
          (t / 2) * (wordWeight w * (occCount L N w) ^ 2) + (1 / (2 * t)) * wordWeight w := by
        have := mul_le_mul_of_nonneg_left hamgm (wordWeight_nonneg w)
        linarith
      linarith
    · have hce_le : ∀ n : ℕ, ∀ hn : n ≤ N, 1 ≤ n →
          condExp3 hn f (proj3 hn (wordY N w)) ≤ η := by
        intro n hn hn1
        by_contra hgt
        push Not at hgt
        exact hB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨n, hn, hn1, hgt⟩⟩)
      have h1 : (∑ n ∈ Finset.Icc 1 N,
          if hn : n ≤ N then
            if RevFirstPassage L n (prefixWord n hn w) then
              wordWeight w * condExp3 hn f (proj3 hn (wordY N w))
            else 0
          else 0) ≤ η * (wordWeight w * occCount L N w) := by
        unfold occCount
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum (fun n hn_mem => ?_)
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_mem).1
        split_ifs with hn hrfp
        · rw [mul_one]
          have hle := mul_le_mul_of_nonneg_left (hce_le n hn hn1) (wordWeight_nonneg w)
          linarith
        · rw [mul_zero, mul_zero]
        · rw [mul_zero, mul_zero]
      rw [ite_eq_right hB, mul_zero, add_zero]
      have h2 : 0 ≤ (t / 2) * (wordWeight w * (occCount L N w) ^ 2) :=
        mul_nonneg (by positivity) (mul_nonneg (wordWeight_nonneg w) (sq_nonneg _))
      linarith
  have hs_rhs1 := (summable_wordWeight_mul_occCount L N).mul_left η
  have hs_rhs2 := (summable_wordWeight_mul_occCount_sq L N).mul_left (t / 2)
  have hs_rhs3 := (summable_wordWeight_ite N (fun w => wordY N w ∈ B)).mul_left (1 / (2 * t))
  calc (∑' w : Fin N → ℕ, ∑ n ∈ Finset.Icc 1 N,
          if hn : n ≤ N then
            if RevFirstPassage L n (prefixWord n hn w) then
              wordWeight w * condExp3 hn f (proj3 hn (wordY N w))
            else 0
          else 0)
      ≤ ∑' w : Fin N → ℕ,
          (η * (wordWeight w * occCount L N w) +
           (t / 2) * (wordWeight w * (occCount L N w) ^ 2) +
           (1 / (2 * t)) * (if wordY N w ∈ B then wordWeight w else 0)) :=
        Summable.tsum_le_tsum hpt_w (summable_sum hsum_n) ((hs_rhs1.add hs_rhs2).add hs_rhs3)
    _ = η * (∑' w : Fin N → ℕ, wordWeight w * occCount L N w) +
        (t / 2) * (∑' w : Fin N → ℕ, wordWeight w * (occCount L N w) ^ 2) +
        (1 / (2 * t)) * (∑' w : Fin N → ℕ, if wordY N w ∈ B then wordWeight w else 0) := by
        rw [Summable.tsum_add (hs_rhs1.add hs_rhs2) hs_rhs3, Summable.tsum_add hs_rhs1 hs_rhs2,
          tsum_mul_left, tsum_mul_left, tsum_mul_left]
    _ ≤ η * 1 + (t / 2) * 3061 + (1 / (2 * t)) * (t * ε / 2) := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul_of_nonneg_left (tsum_occCount_le_one L N) hη_pos.le
        · exact mul_le_mul_of_nonneg_left (tsum_occCount_sq_le hL N hN) (by positivity)
        · exact mul_le_mul_of_nonneg_left hprobB (by positivity)
    _ ≤ ε / 2 + ε / 4 + ε / 4 := by
        have hterm2 : (t / 2) * 3061 = ε / 4 := by dsimp only [t]; ring
        have hterm3 : (1 / (2 * t)) * (t * ε / 2) = ε / 4 := by field_simp; ring
        linarith [hsqM_inv_le_eps]
    _ = ε := by ring

end Syracuse3Adic

#print axioms Syracuse3Adic.discrete_uniform_integrability
#print axioms Syracuse3Adic.discrete_doob_weak_one_one
#print axioms Syracuse3Adic.sum_prob_firstPassage_le_one
#print axioms Syracuse3Adic.prob_walk_below_pow_two
#print axioms Syracuse3Adic.tsum_occCount_le_one
#print axioms Syracuse3Adic.tsum_occCount_sq_le
#print axioms Syracuse3Adic.H_stopped_eq_forward
#print axioms Syracuse3Adic.H_stopped_self_adjoint
#print axioms Syracuse3Adic.H_stopped_avg_le_one
#print axioms Syracuse3Adic.dual_doob_uniform_tail
