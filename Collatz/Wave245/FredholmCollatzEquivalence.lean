import Collatz.Statement
import Collatz.Theory.SyracuseAndCircuits
import Collatz.Wave241.SyracuseDensity3Adic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Wave 245 Module 2: Unconditional Fredholm Operator `L₊₁ = T₊₁ + K₊₁`,
# Exact Pointwise Amplification, and `ℓ¹(𝕆_{≥ 3}, 1/a)` Spectral Equivalence to `Collatz.Conjecture`

Target path: `Collatz/Wave245/FredholmCollatzEquivalence.lean`.

This completely self-contained, **100% unconditional (ZERO Tao hypotheses, ZERO custom axioms)**
module anchors directly to frozen `Collatz.Conjecture` (`Collatz/Statement.lean`),
`Collatz.Theory.SyracuseAndCircuits`, and `Collatz.Wave241.SyracuseDensity3Adic`, and proves:
1. **Exact Fredholm Operator Decomposition (`L_op_eq_T_add_K`):**
   On odd positive integers, the full backward-tree harmonic operator `L_op` splits identically
   as `L_op = T_op + K_op`, where `T_op` is the pure `3`-adic Syracuse operator and `K_op` is the
   strictly positive compact Archimedean perturbation with kernel `3 / (2^b (2^b a - 1))`.
2. **Exact Bridge to Tao's `3`-Adic Density (`h_n_eq_Syracuse3Adic_h_m`), Finite-Depth Duhamel
   (`theorem_duhamel_identity`), Exact Trajectory-Product (`theorem_trajectory_product_identity`),
   Exact `rbo` Excess (`theorem_rbo_difference_identity`), and Strict Pointwise Amplification
   (`theorem_strict_pointwise_amplification`):**
   For EVERY `n ≥ 1` and EVERY odd `a ≥ 1` with `¬ 3 ∣ a`:
   `ψ_n(a) = h_n(a) + ∑_{j < n} (L_op^j K_op h_{n-1-j})(a) > h_n(a)` strictly,
   with exact reversed trajectory-product formula
   `h_n(a) = a ∑_{x ∈ L_n(a)} (1/x) ∏_{j < n} (1 + 1/(3 U^j(x)))⁻¹`.
3. **Exact `ℓ¹(𝕆_{≥ 3}, 1/a)` Sub-Markov Theory & Unconditional Equivalence to Frozen
   `Collatz.Conjecture` (`ell1Norm_L_op`, `ell1Norm_L_op_iter`, `ell1Norm_K_op`,
   `ell1Norm_L_op_iter_K_op_one`, `theorem_collatz_iff_fredholm_L1_decay`):**
   `‖L_op^n (K_op 1)‖_{ℓ¹(𝕆_{≥ 3}, 1/a)} = ∑_{x odd, U^{n+1}(x) ≥ 3} 1 / (x (3x + 1))`,
   and unconditionally:
   `Collatz.Conjecture ↔ Filter.Tendsto (fun n => ell1Norm (L_op^[n] (K_op 1))) atTop (nhds 0)`.

Fully kernel-verified with standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
Zero unproved gaps, zero custom axioms, zero unchecked native evaluators.
-/

namespace Collatz.Wave245.FredholmCollatzEquivalence

open scoped BigOperators
open Classical
open Collatz.Theory

/-! ## Section 1: Elementary `tsum` Fiber Reindexing & Syracuse Preimage Bijection -/

/-- Universal fiber reindexing for summable functions `ℕ → ℝ`:
grouping a summable series `F` by any map `π : ℕ → ℕ` preserves summability and total sum. -/
private theorem tsum_fiber_sum {F : ℕ → ℝ} (hF0 : ∀ x, 0 ≤ F x) (hF : Summable F) (π : ℕ → ℕ) :
    (∀ a : ℕ, Summable (fun x : ℕ => if π x = a then F x else 0)) ∧
    Summable (fun a : ℕ => ∑' x : ℕ, if π x = a then F x else 0) ∧
    (∑' a : ℕ, ∑' x : ℕ, if π x = a then F x else 0) = ∑' x : ℕ, F x := by
  let G : ℕ × ℕ → ℝ := fun p => if π p.2 = p.1 then F p.2 else 0
  let ι : ℕ → ℕ × ℕ := fun x => (π x, x)
  have hι_inj : Function.Injective ι := fun _ _ h => congrArg Prod.snd h
  have hG_supp : ∀ p : ℕ × ℕ, p ∉ Set.range ι → G p = 0 := by
    intro ⟨a, x⟩ hp
    dsimp only [G]
    split_ifs with heq
    · exfalso; exact hp ⟨x, by simp [ι, heq]⟩
    · rfl
  have hG_comp : G ∘ ι = F := by
    ext x; simp [G, ι]
  have hG_hasSum : HasSum G (∑' x : ℕ, F x) := by
    rw [← Function.Injective.hasSum_iff hι_inj hG_supp, hG_comp]
    exact hF.hasSum
  have hG_summ : Summable G := hG_hasSum.summable
  have hfib : ∀ a : ℕ, Summable (fun x : ℕ => G (a, x)) :=
    hG_summ.prod_factor
  have houter : Summable (fun a : ℕ => ∑' x : ℕ, G (a, x)) := by
    refine summable_of_sum_le
      (fun a => tsum_nonneg (fun x => by dsimp only [G]; split_ifs; exact hF0 x; exact le_rfl))
      (c := ∑' x : ℕ, F x) (fun s => ?_)
    rw [← Summable.tsum_finsetSum (fun a _ => hfib a)]
    have hsum_s : Summable (fun x : ℕ => ∑ a ∈ s, G (a, x)) :=
      summable_sum (fun a _ => hfib a)
    refine Summable.tsum_le_tsum (fun x => ?_) hsum_s hF
    by_cases hmem : π x ∈ s
    · rw [Finset.sum_eq_single (π x)]
      · simp [G]
      · intro a _ hne; simp [G, hne.symm]
      · intro hnot; exact (hnot hmem).elim
    · rw [Finset.sum_eq_zero (fun a ha => by
        have hne : π x ≠ a := fun h => hmem (h ▸ ha)
        simp [G, hne])]
      exact hF0 x
  have heq : (∑' a : ℕ, ∑' x : ℕ, G (a, x)) = ∑' x : ℕ, F x := by
    rw [← hG_summ.tsum_prod' hfib, hG_hasSum.tsum_eq]
  exact ⟨hfib, houter, heq⟩

/-- Elementary `p = 2` summability via telescoping `1 / ((n + 1)(n + 2))`. -/
private theorem summable_inv_mul_3x_add_1 :
    Summable (fun x : ℕ => if x % 2 = 1 ∧ 3 ≤ x then (1 : ℝ) / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0) := by
  have htele : Summable (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))) := by
    refine summable_of_sum_range_le (c := 1) (fun n => by positivity) (fun N => ?_)
    have hterm : ∀ n : ℕ, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) =
        1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) := by
      intro n
      have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    simp_rw [hterm]
    have hsum : ∑ i ∈ Finset.range N, (1 / ((i + 1 : ℕ) : ℝ) - 1 / ((i + 2 : ℕ) : ℝ)) =
        1 - 1 / ((N + 1 : ℕ) : ℝ) := by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    rw [hsum]
    have hpos : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hshift : Summable (fun x : ℕ => if 1 ≤ x then (1 : ℝ) / ((x : ℝ) * ((x : ℝ) + 1)) else 0) := by
    have hcomp : Summable (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1))) := by
      convert htele using 1
      ext n; push_cast; ring
    rw [← summable_nat_add_iff 1]
    convert hcomp using 1
    ext n
    simp
  refine Summable.of_nonneg_of_le (fun x => by split_ifs <;> positivity) (fun x => ?_) hshift
  split_ifs with h1 h2
  · have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
    have hden : (x : ℝ) * ((x : ℝ) + 1) ≤ (x : ℝ) * (3 * (x : ℝ) + 1) := by nlinarith
    exact one_div_le_one_div_of_le (by positivity) hden
  · omega
  · positivity
  · exact le_rfl

/-- Uniqueness of `2^e * u = m` with `u` odd. -/
private theorem pow_two_mul_odd_eq {e₁ e₂ u₁ u₂ : ℕ}
    (hu₁ : u₁ % 2 = 1) (hu₂ : u₂ % 2 = 1) (h : 2 ^ e₁ * u₁ = 2 ^ e₂ * u₂) :
    e₁ = e₂ ∧ u₁ = u₂ := by
  have hle : ∀ a b x y : ℕ, x % 2 = 1 → y % 2 = 1 → 2 ^ a * x = 2 ^ b * y → a ≤ b → a = b := by
    intro a b x y hx _ heq hab
    by_contra hne
    have hpow : 2 ^ a * (2 ^ (b - a) * y) = 2 ^ a * x := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hab, heq]
    have hcancel : 2 ^ (b - a) * y = x := Nat.eq_of_mul_eq_mul_left (by positivity) hpow
    have h2 : 2 ∣ 2 ^ (b - a) := dvd_pow_self 2 (by omega)
    have h2x : 2 ∣ x := hcancel ▸ dvd_mul_of_dvd_left h2 y
    omega
  have he : e₁ = e₂ := by
    rcases le_total e₁ e₂ with h1 | h2
    · exact hle e₁ e₂ u₁ u₂ hu₁ hu₂ h h1
    · exact (hle e₂ e₁ u₂ u₁ hu₂ hu₁ h.symm h2).symm
  subst he
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) h⟩

/-- Admissible backward Syracuse step exponent `b ≥ 1` for odd `a`: `2^b * a ≡ 1 (mod 3)`. -/
def validExp (a b : ℕ) : Prop :=
  a % 2 = 1 ∧ 1 ≤ b ∧ (2 ^ b * a) % 3 = 1

/-- Exact backward Syracuse preimage `(2^b * a - 1) / 3`. -/
def predOf (a b : ℕ) : ℕ :=
  (2 ^ b * a - 1) / 3

theorem validExp_two_pow_mul_ge_four {a b : ℕ} (h : validExp a b) : 4 ≤ 2 ^ b * a := by
  rcases h with ⟨ha, hb, hmod⟩
  by_cases ha1 : a = 1
  · subst ha1
    by_cases hb1 : b = 1
    · subst hb1; norm_num at hmod
    · have hb2 : 2 ≤ b := by omega
      have h4 : 2 ^ 2 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb2
      norm_num at h4; omega
  · have ha3 : 3 ≤ a := by omega
    have h2 : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb
    norm_num at h2
    nlinarith

theorem predOf_spec {a b : ℕ} (h : validExp a b) :
    3 * predOf a b + 1 = 2 ^ b * a ∧ predOf a b % 2 = 1 ∧ 1 ≤ predOf a b := by
  have h4 := validExp_two_pow_mul_ge_four h
  rcases h with ⟨ha, hb, hmod⟩
  have heq : 3 * predOf a b + 1 = 2 ^ b * a := by
    unfold predOf; omega
  have h2even : 2 ^ b * a % 2 = 0 := by
    have : 2 ∣ 2 ^ b := dvd_pow_self 2 (by omega)
    rcases this with ⟨c, hc⟩
    rw [hc, mul_assoc]; omega
  refine ⟨heq, by omega, by omega⟩

theorem predOf_ge_three {a b : ℕ} (h : validExp a b) (ha3 : 3 ≤ a) : 3 ≤ predOf a b := by
  have hsp := predOf_spec h
  rcases h with ⟨ha, hb, hmod⟩
  have ha_ne3 : a ≠ 3 := by
    intro h3; subst h3
    have : (2 ^ b * 3) % 3 = 0 := by omega
    omega
  have ha5 : 5 ≤ a := by omega
  have h2 : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb
  norm_num at h2
  nlinarith

theorem syrStep_predOf {a b : ℕ} (h : validExp a b) :
    syrStep (predOf a b) = a ∧ syrExp (predOf a b) = b := by
  have hsp := predOf_spec h
  have hfac := syrStep_factor (predOf a b)
  rw [hsp.1] at hfac
  have ⟨he, hu⟩ := pow_two_mul_odd_eq (syrStep_odd (predOf a b)) h.1 hfac
  exact ⟨hu, he⟩

theorem predOf_syrStep {x : ℕ} (hx : x % 2 = 1) :
    validExp (syrStep x) (syrExp x) ∧ predOf (syrStep x) (syrExp x) = x := by
  have hfac := syrStep_factor x
  have hodd := syrStep_odd x
  have hexp := syrExp_pos hx
  have hmod : (2 ^ syrExp x * syrStep x) % 3 = 1 := by rw [hfac]; omega
  refine ⟨⟨hodd, hexp, hmod⟩, ?_⟩
  unfold predOf
  rw [hfac]
  omega

theorem syrStep_one : syrStep 1 = 1 := by
  have hfac := syrStep_factor 1
  have hodd := syrStep_odd 1
  have : 2 ^ syrExp 1 * syrStep 1 = 2 ^ 2 * 1 := by omega
  exact (pow_two_mul_odd_eq hodd (by decide) this).2

theorem syrIter_one (n : ℕ) : syrIter n 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [syrIter, syrStep_one, ih]

theorem syrIter_add (m n x : ℕ) : syrIter (m + n) x = syrIter n (syrIter m x) := by
  induction m generalizing x with
  | zero => simp [syrIter]
  | succ m ih =>
    rw [Nat.succ_add, syrIter, syrIter, ih]

theorem syrIter_succ_right (n x : ℕ) : syrIter (n + 1) x = syrStep (syrIter n x) := by
  rw [syrIter_add]; rfl

theorem syrIter_ge_three_imp_start_ge_three {n x : ℕ} (hx : x % 2 = 1) (h3 : 3 ≤ syrIter n x) :
    3 ≤ x := by
  by_contra hlt
  have hx1 : x = 1 := by omega
  subst hx1
  rw [syrIter_one] at h3
  omega

theorem syrIter_ge_three_mono {m n x : ℕ} (hx : x % 2 = 1) (hmn : m ≤ n) (h3 : 3 ≤ syrIter n x) :
    3 ≤ syrIter m x := by
  by_contra hlt
  have hodd : syrIter m x % 2 = 1 := syrIter_odd m x hx
  have hm1 : syrIter m x = 1 := by omega
  rw [← Nat.add_sub_of_le hmn, syrIter_add, hm1, syrIter_one] at h3
  omega

/-- Exact bijection between valid backward exponents `b` for odd `a` and odd `syrStep`-preimages `x`. -/
def validExpEquivPreimage (a : ℕ) :
    {b : ℕ // validExp a b} ≃ {x : ℕ // x % 2 = 1 ∧ syrStep x = a} where
  toFun p := ⟨predOf a p.1, (predOf_spec p.2).2.1, (syrStep_predOf p.2).1⟩
  invFun q := ⟨syrExp q.1, by
    have h := (predOf_syrStep q.2.1).1
    rw [q.2.2] at h
    exact h⟩
  left_inv p := Subtype.ext (syrStep_predOf p.2).2
  right_inv q := Subtype.ext (by
    dsimp only
    have h := (predOf_syrStep q.2.1).2
    rw [q.2.2] at h
    exact h)

/-- Reindex any `validExp a b` sum into a preimage sum over odd `x` with `syrStep x = a`. -/
private theorem tsum_validExp_eq_preimages (a : ℕ) (F : ℕ → ℝ)
    (hsum : Summable (fun b : ℕ => if validExp a b then F (predOf a b) else 0)) :
    Summable (fun x : ℕ => if x % 2 = 1 ∧ syrStep x = a then F x else 0) ∧
    (∑' b : ℕ, if validExp a b then F (predOf a b) else 0) =
      ∑' x : ℕ, if x % 2 = 1 ∧ syrStep x = a then F x else 0 := by
  let gB : ℕ → ℝ := fun b => if validExp a b then F (predOf a b) else 0
  let gX : ℕ → ℝ := fun x => if x % 2 = 1 ∧ syrStep x = a then F x else 0
  have hB_supp : ∀ b : ℕ, b ∉ Set.range (Subtype.val : {b : ℕ // validExp a b} → ℕ) → gB b = 0 := by
    intro b hb
    dsimp only [gB]
    split_ifs with h
    · exfalso; exact hb ⟨⟨b, h⟩, rfl⟩
    · rfl
  have hX_supp : ∀ x : ℕ,
      x ∉ Set.range (Subtype.val : {x : ℕ // x % 2 = 1 ∧ syrStep x = a} → ℕ) → gX x = 0 := by
    intro x hx
    dsimp only [gX]
    split_ifs with h
    · exfalso; exact hx ⟨⟨x, h⟩, rfl⟩
    · rfl
  have h1 : HasSum (gB ∘ Subtype.val) (∑' b : ℕ, gB b) :=
    (Subtype.val_injective.hasSum_iff hB_supp).mpr hsum.hasSum
  let e := validExpEquivPreimage a
  have hcomp : (gB ∘ Subtype.val) = (gX ∘ Subtype.val) ∘ e := by
    ext ⟨b, hb⟩
    change gB b = gX (predOf a b)
    simp only [gB, gX, hb, (predOf_spec hb).2.1, (syrStep_predOf hb).1, and_self, ↓reduceIte]
  rw [hcomp, e.hasSum_iff] at h1
  have h2 : HasSum gX (∑' b : ℕ, gB b) :=
    (Subtype.val_injective.hasSum_iff hX_supp).mp h1
  exact ⟨h2.summable, h2.tsum_eq.symm⟩

/-- Converse reindexing: from a summable preimage sum over odd `x` with `syrStep x = a`
back to the `validExp a b` sum. -/
private theorem tsum_preimages_eq_validExp (a : ℕ) (F : ℕ → ℝ)
    (hsum : Summable (fun x : ℕ => if x % 2 = 1 ∧ syrStep x = a then F x else 0)) :
    Summable (fun b : ℕ => if validExp a b then F (predOf a b) else 0) ∧
    (∑' x : ℕ, if x % 2 = 1 ∧ syrStep x = a then F x else 0) =
      ∑' b : ℕ, if validExp a b then F (predOf a b) else 0 := by
  let gB : ℕ → ℝ := fun b => if validExp a b then F (predOf a b) else 0
  let gX : ℕ → ℝ := fun x => if x % 2 = 1 ∧ syrStep x = a then F x else 0
  have hB_supp : ∀ b : ℕ, b ∉ Set.range (Subtype.val : {b : ℕ // validExp a b} → ℕ) → gB b = 0 := by
    intro b hb
    dsimp only [gB]
    split_ifs with h
    · exfalso; exact hb ⟨⟨b, h⟩, rfl⟩
    · rfl
  have hX_supp : ∀ x : ℕ,
      x ∉ Set.range (Subtype.val : {x : ℕ // x % 2 = 1 ∧ syrStep x = a} → ℕ) → gX x = 0 := by
    intro x hx
    dsimp only [gX]
    split_ifs with h
    · exfalso; exact hx ⟨⟨x, h⟩, rfl⟩
    · rfl
  have h1 : HasSum (gX ∘ Subtype.val) (∑' x : ℕ, gX x) :=
    (Subtype.val_injective.hasSum_iff hX_supp).mpr hsum.hasSum
  let e := validExpEquivPreimage a
  have hcomp : (gX ∘ Subtype.val) ∘ e = (gB ∘ Subtype.val) := by
    ext ⟨b, hb⟩
    change gX (predOf a b) = gB b
    simp only [gB, gX, hb, (predOf_spec hb).2.1, (syrStep_predOf hb).1, and_self, ↓reduceIte]
  rw [← e.hasSum_iff, hcomp] at h1
  have h2 : HasSum gB (∑' x : ℕ, gX x) :=
    (Subtype.val_injective.hasSum_iff hB_supp).mp h1
  exact ⟨h2.summable, h2.tsum_eq.symm⟩

/-! ## Section 2: Exact Fredholm Operator Decomposition `L_op = T_op + K_op` -/

/-- Full backward-tree harmonic operator `(L₊₁ f)(a) = ∑_{2^b a ≡ 1 (3)} (a / predOf a b) f(predOf a b)`. -/
noncomputable def L_op (f : ℕ → ℝ) (a : ℕ) : ℝ :=
  ∑' b : ℕ, if validExp a b then ((a : ℝ) / (predOf a b : ℝ)) * f (predOf a b) else 0

/-- Pure `3`-adic Syracuse operator `(T₊₁ f)(a) = ∑_{2^b a ≡ 1 (3)} (3 / 2^b) f(predOf a b)`. -/
noncomputable def T_op (f : ℕ → ℝ) (a : ℕ) : ℝ :=
  ∑' b : ℕ, if validExp a b then (3 / (2 : ℝ) ^ b) * f (predOf a b) else 0

/-- Compact Archimedean perturbation `(K₊₁ f)(a) = ∑_{2^b a ≡ 1 (3)} (3 / (2^b (2^b a - 1))) f(predOf a b)`. -/
noncomputable def K_op (f : ℕ → ℝ) (a : ℕ) : ℝ :=
  ∑' b : ℕ, if validExp a b then
    (3 / ((2 : ℝ) ^ b * ((2 : ℝ) ^ b * (a : ℝ) - 1))) * f (predOf a b) else 0

/-- Bounded nonnegative functions `ℕ → ℝ`. -/
def BoundedNonneg (f : ℕ → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x, f x ≤ M

theorem boundedNonneg_const_one : BoundedNonneg (fun _ => 1) :=
  ⟨fun _ => by norm_num, 1, by norm_num, fun _ => le_rfl⟩

theorem boundedNonneg_add {f g : ℕ → ℝ} (hf : BoundedNonneg f) (hg : BoundedNonneg g) :
    BoundedNonneg (fun x => f x + g x) := by
  rcases hf with ⟨hf0, M₁, hM₁0, hfM⟩
  rcases hg with ⟨hg0, M₂, hM₂0, hgM⟩
  exact ⟨fun x => add_nonneg (hf0 x) (hg0 x), M₁ + M₂, add_nonneg hM₁0 hM₂0,
    fun x => add_le_add (hfM x) (hgM x)⟩

/-- Exact kernel algebraic identity for every valid backward step:
`a / predOf a b = 3 / 2^b + 3 / (2^b (2^b a - 1))`. -/
theorem kernel_split_identity {a b : ℕ} (h : validExp a b) :
    (a : ℝ) / (predOf a b : ℝ) =
      3 / (2 : ℝ) ^ b + 3 / ((2 : ℝ) ^ b * ((2 : ℝ) ^ b * (a : ℝ) - 1)) := by
  have hsp := predOf_spec h
  have h4 := validExp_two_pow_mul_ge_four h
  have h3x : (3 : ℝ) * (predOf a b : ℝ) = (2 : ℝ) ^ b * (a : ℝ) - 1 := by
    have hc : ((3 * predOf a b + 1 : ℕ) : ℝ) = ((2 ^ b * a : ℕ) : ℝ) := by exact_mod_cast hsp.1
    push_cast at hc
    linarith
  have hxpos : (0 : ℝ) < (predOf a b : ℝ) := by exact_mod_cast hsp.2.2
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hdenpos : (0 : ℝ) < (2 : ℝ) ^ b * (a : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (2 : ℝ) ^ b * (a : ℝ) := by exact_mod_cast h4
    linarith
  have hpred_eq : (predOf a b : ℝ) = ((2 : ℝ) ^ b * (a : ℝ) - 1) / 3 := by linarith
  have hdenne : (2 : ℝ) ^ b * (a : ℝ) - 1 ≠ 0 := ne_of_gt hdenpos
  have h2ne : (2 : ℝ) ^ b ≠ 0 := ne_of_gt h2pos
  have hprod_ne : (2 : ℝ) ^ b * ((2 : ℝ) ^ b * (a : ℝ) - 1) ≠ 0 := mul_ne_zero h2ne hdenne
  apply mul_right_cancel₀ hprod_ne
  have h1 : (a : ℝ) / (((2 : ℝ) ^ b * (a : ℝ) - 1) / 3) * ((2 : ℝ) ^ b * ((2 : ℝ) ^ b * (a : ℝ) - 1)) =
      3 * (2 : ℝ) ^ b * (a : ℝ) := by
    rw [div_div_eq_mul_div, div_mul_eq_mul_div]
    rw [show (a : ℝ) * 3 * ((2 : ℝ) ^ b * ((2 : ℝ) ^ b * (a : ℝ) - 1)) =
      (3 * (2 : ℝ) ^ b * (a : ℝ)) * ((2 : ℝ) ^ b * (a : ℝ) - 1) by ring]
    exact mul_div_cancel_right₀ _ hdenne
  have h2 : 3 * ((2 : ℝ) ^ b * ((2 : ℝ) ^ b * (a : ℝ) - 1)) / (2 : ℝ) ^ b =
      3 * ((2 : ℝ) ^ b * (a : ℝ) - 1) := by
    rw [show 3 * ((2 : ℝ) ^ b * ((2 : ℝ) ^ b * (a : ℝ) - 1)) =
      (3 * ((2 : ℝ) ^ b * (a : ℝ) - 1)) * (2 : ℝ) ^ b by ring]
    exact mul_div_cancel_right₀ _ h2ne
  rw [hpred_eq, add_mul, div_mul_cancel₀ _ hprod_ne, h1, div_mul_eq_mul_div, h2]
  ring

theorem kernel_K_eq_preimage_weight {a b : ℕ} (h : validExp a b) :
    3 / ((2 : ℝ) ^ b * ((2 : ℝ) ^ b * (a : ℝ) - 1)) =
      (a : ℝ) / ((predOf a b : ℝ) * (3 * (predOf a b : ℝ) + 1)) := by
  have hsp := predOf_spec h
  have h2ba : (2 : ℝ) ^ b * (a : ℝ) = 3 * (predOf a b : ℝ) + 1 := by
    have hc : ((2 ^ b * a : ℕ) : ℝ) = ((3 * predOf a b + 1 : ℕ) : ℝ) := by exact_mod_cast hsp.1.symm
    push_cast at hc; exact hc
  have h2ba_sub : (2 : ℝ) ^ b * (a : ℝ) - 1 = 3 * (predOf a b : ℝ) := by linarith
  have hxpos : (0 : ℝ) < (predOf a b : ℝ) := by exact_mod_cast hsp.2.2
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  rw [h2ba_sub]
  field_simp
  nlinarith [h2ba]

private theorem kernel_L_le_4_div_pow2 {a b : ℕ} (h : validExp a b) :
    (a : ℝ) / (predOf a b : ℝ) ≤ 4 / (2 : ℝ) ^ b := by
  have hsp := predOf_spec h
  have h4 := validExp_two_pow_mul_ge_four h
  have h3x : (3 : ℝ) * (predOf a b : ℝ) = (2 : ℝ) ^ b * (a : ℝ) - 1 := by
    have hc : ((3 * predOf a b + 1 : ℕ) : ℝ) = ((2 ^ b * a : ℕ) : ℝ) := by exact_mod_cast hsp.1
    push_cast at hc; linarith
  have hxpos : (0 : ℝ) < (predOf a b : ℝ) := by exact_mod_cast hsp.2.2
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have h4r : (4 : ℝ) ≤ (2 : ℝ) ^ b * (a : ℝ) := by exact_mod_cast h4
  rw [div_le_div_iff₀ hxpos h2pos]
  nlinarith

private theorem kernel_K_le_1_div_pow2 {a b : ℕ} (h : validExp a b) :
    3 / ((2 : ℝ) ^ b * ((2 : ℝ) ^ b * (a : ℝ) - 1)) ≤ 1 / (2 : ℝ) ^ b := by
  have h4 := validExp_two_pow_mul_ge_four h
  have h4r : (4 : ℝ) ≤ (2 : ℝ) ^ b * (a : ℝ) := by exact_mod_cast h4
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hden : (0 : ℝ) < (2 : ℝ) ^ b * ((2 : ℝ) ^ b * (a : ℝ) - 1) := by nlinarith
  rw [div_le_div_iff₀ hden h2pos]
  nlinarith

private theorem summable_inv_pow2 : Summable (fun b : ℕ => (1 : ℝ) / (2 : ℝ) ^ b) := by
  have h : (fun b : ℕ => (1 : ℝ) / (2 : ℝ) ^ b) = fun b => ((1 / 2 : ℝ) ^ b) := by
    ext b; rw [one_div_pow]
  rw [h]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem tsum_inv_pow2 : (∑' b : ℕ, (1 : ℝ) / (2 : ℝ) ^ b) = 2 := by
  have h : (fun b : ℕ => (1 : ℝ) / (2 : ℝ) ^ b) = fun b => ((1 / 2 : ℝ) ^ b) := by
    ext b; rw [one_div_pow]
  rw [h, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem summable_L_op_terms {f : ℕ → ℝ} (hf : BoundedNonneg f) (a : ℕ) :
    Summable (fun b : ℕ => if validExp a b then ((a : ℝ) / (predOf a b : ℝ)) * f (predOf a b) else 0) := by
  rcases hf with ⟨hf0, M, hM0, hfM⟩
  refine Summable.of_nonneg_of_le (fun b => ?_) (fun b => ?_)
    (summable_inv_pow2.mul_left (4 * M))
  · split_ifs with h
    · exact mul_nonneg (by positivity) (hf0 _)
    · exact le_rfl
  · split_ifs with h
    · calc ((a : ℝ) / (predOf a b : ℝ)) * f (predOf a b)
          ≤ (4 / (2 : ℝ) ^ b) * M := mul_le_mul (kernel_L_le_4_div_pow2 h) (hfM _) (hf0 _) (by positivity)
        _ = (4 * M) * (1 / (2 : ℝ) ^ b) := by ring
    · positivity

theorem summable_T_op_terms {f : ℕ → ℝ} (hf : BoundedNonneg f) (a : ℕ) :
    Summable (fun b : ℕ => if validExp a b then (3 / (2 : ℝ) ^ b) * f (predOf a b) else 0) := by
  rcases hf with ⟨hf0, M, hM0, hfM⟩
  refine Summable.of_nonneg_of_le (fun b => ?_) (fun b => ?_)
    (summable_inv_pow2.mul_left (3 * M))
  · split_ifs with h
    · exact mul_nonneg (by positivity) (hf0 _)
    · exact le_rfl
  · split_ifs with h
    · calc (3 / (2 : ℝ) ^ b) * f (predOf a b)
          ≤ (3 / (2 : ℝ) ^ b) * M := mul_le_mul_of_nonneg_left (hfM _) (by positivity)
        _ = (3 * M) * (1 / (2 : ℝ) ^ b) := by ring
    · positivity

theorem summable_K_op_terms {f : ℕ → ℝ} (hf : BoundedNonneg f) (a : ℕ) :
    Summable (fun b : ℕ => if validExp a b then
      (3 / ((2 : ℝ) ^ b * ((2 : ℝ) ^ b * (a : ℝ) - 1))) * f (predOf a b) else 0) := by
  rcases hf with ⟨hf0, M, hM0, hfM⟩
  refine Summable.of_nonneg_of_le (fun b => ?_) (fun b => ?_)
    (summable_inv_pow2.mul_left M)
  · split_ifs with h
    · have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ b * (a : ℝ) := by exact_mod_cast validExp_two_pow_mul_ge_four h
      have hden : (0 : ℝ) < (2 : ℝ) ^ b * ((2 : ℝ) ^ b * (a : ℝ) - 1) := by
        have : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
        nlinarith
      exact mul_nonneg (div_nonneg (by norm_num) (le_of_lt hden)) (hf0 _)
    · exact le_rfl
  · split_ifs with h
    · calc (3 / ((2 : ℝ) ^ b * ((2 : ℝ) ^ b * (a : ℝ) - 1))) * f (predOf a b)
          ≤ (1 / (2 : ℝ) ^ b) * M := mul_le_mul (kernel_K_le_1_div_pow2 h) (hfM _) (hf0 _) (by positivity)
        _ = M * (1 / (2 : ℝ) ^ b) := by ring
    · positivity

theorem boundedNonneg_L_op {f : ℕ → ℝ} (hf : BoundedNonneg f) : BoundedNonneg (L_op f) := by
  rcases hf with ⟨hf0, M, hM0, hfM⟩
  refine ⟨fun a => tsum_nonneg (fun b => by split_ifs; exact mul_nonneg (by positivity) (hf0 _); exact le_rfl),
    8 * M, by linarith, fun a => ?_⟩
  unfold L_op
  calc (∑' b : ℕ, if validExp a b then ((a : ℝ) / (predOf a b : ℝ)) * f (predOf a b) else 0)
      ≤ ∑' b : ℕ, (4 * M) * (1 / (2 : ℝ) ^ b) := by
        refine Summable.tsum_le_tsum (fun b => ?_)
          (summable_L_op_terms ⟨hf0, M, hM0, hfM⟩ a) (summable_inv_pow2.mul_left (4 * M))
        split_ifs with h
        · calc ((a : ℝ) / (predOf a b : ℝ)) * f (predOf a b)
              ≤ (4 / (2 : ℝ) ^ b) * M := mul_le_mul (kernel_L_le_4_div_pow2 h) (hfM _) (hf0 _) (by positivity)
            _ = (4 * M) * (1 / (2 : ℝ) ^ b) := by ring
        · positivity
    _ = (4 * M) * ∑' b : ℕ, 1 / (2 : ℝ) ^ b := tsum_mul_left
    _ = 8 * M := by rw [tsum_inv_pow2]; ring

theorem boundedNonneg_T_op {f : ℕ → ℝ} (hf : BoundedNonneg f) : BoundedNonneg (T_op f) := by
  rcases hf with ⟨hf0, M, hM0, hfM⟩
  refine ⟨fun a => tsum_nonneg (fun b => by split_ifs; exact mul_nonneg (by positivity) (hf0 _); exact le_rfl),
    6 * M, by linarith, fun a => ?_⟩
  unfold T_op
  calc (∑' b : ℕ, if validExp a b then (3 / (2 : ℝ) ^ b) * f (predOf a b) else 0)
      ≤ ∑' b : ℕ, (3 * M) * (1 / (2 : ℝ) ^ b) := by
        refine Summable.tsum_le_tsum (fun b => ?_)
          (summable_T_op_terms ⟨hf0, M, hM0, hfM⟩ a) (summable_inv_pow2.mul_left (3 * M))
        split_ifs with h
        · calc (3 / (2 : ℝ) ^ b) * f (predOf a b)
              ≤ (3 / (2 : ℝ) ^ b) * M := mul_le_mul_of_nonneg_left (hfM _) (by positivity)
            _ = (3 * M) * (1 / (2 : ℝ) ^ b) := by ring
        · positivity
    _ = (3 * M) * ∑' b : ℕ, 1 / (2 : ℝ) ^ b := tsum_mul_left
    _ = 6 * M := by rw [tsum_inv_pow2]; ring

theorem boundedNonneg_K_op {f : ℕ → ℝ} (hf : BoundedNonneg f) : BoundedNonneg (K_op f) := by
  rcases hf with ⟨hf0, M, hM0, hfM⟩
  refine ⟨fun a => tsum_nonneg (fun b => ?_), 2 * M, by linarith, fun a => ?_⟩
  · split_ifs with h
    · have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ b * (a : ℝ) := by exact_mod_cast validExp_two_pow_mul_ge_four h
      have hden : (0 : ℝ) < (2 : ℝ) ^ b * ((2 : ℝ) ^ b * (a : ℝ) - 1) := by
        have : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
        nlinarith
      exact mul_nonneg (div_nonneg (by norm_num) (le_of_lt hden)) (hf0 _)
    · exact le_rfl
  · unfold K_op
    calc (∑' b : ℕ, if validExp a b then
            (3 / ((2 : ℝ) ^ b * ((2 : ℝ) ^ b * (a : ℝ) - 1))) * f (predOf a b) else 0)
        ≤ ∑' b : ℕ, M * (1 / (2 : ℝ) ^ b) := by
          refine Summable.tsum_le_tsum (fun b => ?_)
            (summable_K_op_terms ⟨hf0, M, hM0, hfM⟩ a) (summable_inv_pow2.mul_left M)
          split_ifs with h
          · calc (3 / ((2 : ℝ) ^ b * ((2 : ℝ) ^ b * (a : ℝ) - 1))) * f (predOf a b)
                ≤ (1 / (2 : ℝ) ^ b) * M := mul_le_mul (kernel_K_le_1_div_pow2 h) (hfM _) (hf0 _) (by positivity)
              _ = M * (1 / (2 : ℝ) ^ b) := by ring
          · positivity
      _ = M * ∑' b : ℕ, 1 / (2 : ℝ) ^ b := tsum_mul_left
      _ = 2 * M := by rw [tsum_inv_pow2]; ring

theorem boundedNonneg_L_op_iter (n : ℕ) {f : ℕ → ℝ} (hf : BoundedNonneg f) :
    BoundedNonneg (L_op^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact boundedNonneg_L_op ih

theorem boundedNonneg_T_op_iter (n : ℕ) {f : ℕ → ℝ} (hf : BoundedNonneg f) :
    BoundedNonneg (T_op^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact boundedNonneg_T_op ih

/-- **Exact Fredholm Decomposition (`L₊₁ = T₊₁ + K₊₁`):**
For every bounded nonnegative function `f` and every `a : ℕ`, `L_op f a = T_op f a + K_op f a`. -/
theorem L_op_eq_T_add_K {f : ℕ → ℝ} (hf : BoundedNonneg f) (a : ℕ) :
    L_op f a = T_op f a + K_op f a := by
  unfold L_op T_op K_op
  rw [← Summable.tsum_add (summable_T_op_terms hf a) (summable_K_op_terms hf a)]
  congr 1
  ext b
  split_ifs with h
  · rw [kernel_split_identity h]; ring
  · simp

theorem L_op_add {f g : ℕ → ℝ} (hf : BoundedNonneg f) (hg : BoundedNonneg g) (a : ℕ) :
    L_op (fun x => f x + g x) a = L_op f a + L_op g a := by
  unfold L_op
  rw [← Summable.tsum_add (summable_L_op_terms hf a) (summable_L_op_terms hg a)]
  congr 1; ext b; split_ifs <;> ring

theorem L_op_iter_add (n : ℕ) {f g : ℕ → ℝ} (hf : BoundedNonneg f) (hg : BoundedNonneg g) (a : ℕ) :
    (L_op^[n] (fun x => f x + g x)) a = (L_op^[n] f) a + (L_op^[n] g) a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : L_op^[n] (fun x => f x + g x) = fun x => (L_op^[n] f) x + (L_op^[n] g) x := by
      ext x; exact ih x
    rw [hfun]
    exact L_op_add (boundedNonneg_L_op_iter n hf) (boundedNonneg_L_op_iter n hg) a

theorem L_op_eq_tsum_preimages {f : ℕ → ℝ} (hf : BoundedNonneg f) (a : ℕ) :
    Summable (fun x : ℕ => if x % 2 = 1 ∧ syrStep x = a then ((a : ℝ) / (x : ℝ)) * f x else 0) ∧
    L_op f a = ∑' x : ℕ, if x % 2 = 1 ∧ syrStep x = a then ((a : ℝ) / (x : ℝ)) * f x else 0 :=
  tsum_validExp_eq_preimages a (fun x => ((a : ℝ) / (x : ℝ)) * f x) (summable_L_op_terms hf a)

theorem T_op_eq_tsum_preimages {f : ℕ → ℝ} (hf : BoundedNonneg f) (a : ℕ) :
    Summable (fun x : ℕ => if x % 2 = 1 ∧ syrStep x = a then (3 / (2 : ℝ) ^ syrExp x) * f x else 0) ∧
    T_op f a = ∑' x : ℕ, if x % 2 = 1 ∧ syrStep x = a then (3 / (2 : ℝ) ^ syrExp x) * f x else 0 := by
  have hcongr : (fun b : ℕ => if validExp a b then (3 / (2 : ℝ) ^ b) * f (predOf a b) else 0) =
      (fun b : ℕ => if validExp a b then (3 / (2 : ℝ) ^ syrExp (predOf a b)) * f (predOf a b) else 0) := by
    ext b; split_ifs with h
    · rw [(syrStep_predOf h).2]
    · rfl
  have hsum := summable_T_op_terms hf a
  unfold T_op
  rw [hcongr] at hsum ⊢
  exact tsum_validExp_eq_preimages a (fun x => (3 / (2 : ℝ) ^ syrExp x) * f x) hsum

theorem K_op_eq_tsum_preimages {f : ℕ → ℝ} (hf : BoundedNonneg f) (a : ℕ) :
    Summable (fun x : ℕ => if x % 2 = 1 ∧ syrStep x = a then
      ((a : ℝ) / ((x : ℝ) * (3 * (x : ℝ) + 1))) * f x else 0) ∧
    K_op f a = ∑' x : ℕ, if x % 2 = 1 ∧ syrStep x = a then
      ((a : ℝ) / ((x : ℝ) * (3 * (x : ℝ) + 1))) * f x else 0 := by
  have hcongr :
      (fun b : ℕ => if validExp a b then
        (3 / ((2 : ℝ) ^ b * ((2 : ℝ) ^ b * (a : ℝ) - 1))) * f (predOf a b) else 0) =
      (fun b : ℕ => if validExp a b then
        ((a : ℝ) / ((predOf a b : ℝ) * (3 * (predOf a b : ℝ) + 1))) * f (predOf a b) else 0) := by
    ext b; split_ifs with h
    · rw [kernel_K_eq_preimage_weight h]
    · rfl
  have hsum := summable_K_op_terms hf a
  unfold K_op
  rw [hcongr] at hsum ⊢
  exact tsum_validExp_eq_preimages a (fun x => ((a : ℝ) / ((x : ℝ) * (3 * (x : ℝ) + 1))) * f x) hsum

/-! ## Section 3: Exact Bridge to `Syracuse3Adic.h_m`, Duhamel, Trajectory Product & Pointwise Amplification -/

/-- Exact depth-`n` full harmonic preimage sum `ψ_n(a) = (L₊₁^n 1)(a)`. -/
noncomputable def psi_n (n a : ℕ) : ℝ :=
  (L_op^[n] (fun _ => 1)) a

/-- Exact depth-`n` pure `3`-adic operator iterate `h_n(a) = (T₊₁^n 1)(a)`. -/
noncomputable def h_n (n a : ℕ) : ℝ :=
  (T_op^[n] (fun _ => 1)) a

/-- Exact `1`-step `wordY` equivalence connecting `T_op` directly to `Syracuse3Adic.h_m`. -/
private theorem wordY_cons_eq_natCast_iff (m k a : ℕ) (v : Fin m → ℕ) :
    Syracuse3Adic.wordY (m + 1) (Fin.cons k v) = (a : ZMod (3 ^ (m + 1))) ↔
      (2 ^ (k + 1) * a) % 3 = 1 ∧
      Syracuse3Adic.wordY m v = (predOf a (k + 1) : ZMod (3 ^ m)) := by
  constructor
  · intro h
    rw [Syracuse3Adic.wordY_eq_iff, Syracuse3Adic.wordC_cons, Syracuse3Adic.wordSum_cons] at h
    have hdvd3 : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (Nat.succ_ne_zero m)
    let f3 : ZMod (3 ^ (m + 1)) →+* ZMod 3 := ZMod.castHom hdvd3 (ZMod 3)
    have hmod3 := congrArg f3 h
    simp only [map_mul, map_pow, map_natCast, map_ofNat] at hmod3
    push_cast at hmod3
    have h3z : (3 : ZMod 3) = 0 := by decide
    rw [h3z, zero_mul, add_zero, pow_add, mul_assoc] at hmod3
    have hinv := Syracuse3Adic.pow_two_mul_pow_syrInvTwo_zmod 1 (Syracuse3Adic.wordSum v)
    have h2mod3 : (1 : ZMod 3) = ((2 ^ (k + 1) * a : ℕ) : ZMod 3) := by
      have hmul := congrArg (fun z => (syrInvTwo 1 : ZMod 3) ^ Syracuse3Adic.wordSum v * z) hmod3
      have hcancel : (syrInvTwo 1 : ZMod 3) ^ Syracuse3Adic.wordSum v *
          (2 : ZMod 3) ^ Syracuse3Adic.wordSum v = 1 := by
        rw [mul_comm]; simpa using hinv
      rw [hcancel] at hmul
      have hrew : (syrInvTwo 1 : ZMod 3) ^ Syracuse3Adic.wordSum v *
          ((2 : ZMod 3) ^ (k + 1) * ((2 : ZMod 3) ^ Syracuse3Adic.wordSum v * (a : ZMod 3))) =
          ((syrInvTwo 1 : ZMod 3) ^ Syracuse3Adic.wordSum v *
            (2 : ZMod 3) ^ Syracuse3Adic.wordSum v) * ((2 : ZMod 3) ^ (k + 1) * (a : ZMod 3)) := by ring
      rw [hrew, hcancel, one_mul] at hmul
      push_cast
      exact hmul
    have hmod3_nat : (2 ^ (k + 1) * a) % 3 = 1 := by
      have hv := congrArg ZMod.val h2mod3.symm
      rw [ZMod.val_natCast] at hv
      have hval1 : (1 : ZMod 3).val = 1 := rfl
      rw [hval1] at hv
      exact hv
    refine ⟨hmod3_nat, ?_⟩
    rw [Syracuse3Adic.wordY_eq_iff]
    have h3p : 1 + 3 * predOf a (k + 1) = 2 ^ (k + 1) * a := by
      unfold predOf; omega
    have hnat_mod : (2 ^ Syracuse3Adic.wordSum v + 3 * Syracuse3Adic.wordC v) ≡
        (2 ^ (k + 1 + Syracuse3Adic.wordSum v) * a) [MOD 3 ^ (m + 1)] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast at h ⊢
      exact h
    have hrhs_eq : 2 ^ (k + 1 + Syracuse3Adic.wordSum v) * a =
        2 ^ Syracuse3Adic.wordSum v + 3 * (2 ^ Syracuse3Adic.wordSum v * predOf a (k + 1)) := by
      calc 2 ^ (k + 1 + Syracuse3Adic.wordSum v) * a
          = 2 ^ Syracuse3Adic.wordSum v * (2 ^ (k + 1) * a) := by rw [pow_add]; ring
        _ = 2 ^ Syracuse3Adic.wordSum v * (1 + 3 * predOf a (k + 1)) := by rw [← h3p]
        _ = 2 ^ Syracuse3Adic.wordSum v + 3 * (2 ^ Syracuse3Adic.wordSum v * predOf a (k + 1)) := by ring
    rw [hrhs_eq] at hnat_mod
    have hcancel_add : 3 * Syracuse3Adic.wordC v ≡
        3 * (2 ^ Syracuse3Adic.wordSum v * predOf a (k + 1)) [MOD 3 ^ (m + 1)] :=
      Nat.ModEq.add_left_cancel' (2 ^ Syracuse3Adic.wordSum v) hnat_mod
    have hdiv3 : Syracuse3Adic.wordC v ≡
        2 ^ Syracuse3Adic.wordSum v * predOf a (k + 1) [MOD 3 ^ m] := by
      rw [Nat.ModEq] at hcancel_add ⊢
      have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
      rw [hpow, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hcancel_add
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hcancel_add
    rw [← ZMod.natCast_eq_natCast_iff] at hdiv3
    simpa using hdiv3
  · rintro ⟨hmod3_nat, hv⟩
    rw [Syracuse3Adic.wordY_eq_iff] at hv ⊢
    rw [Syracuse3Adic.wordC_cons, Syracuse3Adic.wordSum_cons]
    have h3p : 1 + 3 * predOf a (k + 1) = 2 ^ (k + 1) * a := by
      unfold predOf; omega
    have hmod_nat : Syracuse3Adic.wordC v ≡
        2 ^ Syracuse3Adic.wordSum v * predOf a (k + 1) [MOD 3 ^ m] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa using hv
    have hmod_mul3 : 3 * Syracuse3Adic.wordC v ≡
        3 * (2 ^ Syracuse3Adic.wordSum v * predOf a (k + 1)) [MOD 3 ^ (m + 1)] := by
      simpa only [← pow_succ'] using Nat.ModEq.mul_left' 3 hmod_nat
    have hmod_add : 2 ^ Syracuse3Adic.wordSum v + 3 * Syracuse3Adic.wordC v ≡
        2 ^ Syracuse3Adic.wordSum v + 3 * (2 ^ Syracuse3Adic.wordSum v * predOf a (k + 1))
          [MOD 3 ^ (m + 1)] :=
      Nat.ModEq.add_left _ hmod_mul3
    have hrhs_eq : 2 ^ Syracuse3Adic.wordSum v + 3 * (2 ^ Syracuse3Adic.wordSum v * predOf a (k + 1)) =
        2 ^ (k + 1 + Syracuse3Adic.wordSum v) * a := by
      calc 2 ^ Syracuse3Adic.wordSum v + 3 * (2 ^ Syracuse3Adic.wordSum v * predOf a (k + 1))
          = 2 ^ Syracuse3Adic.wordSum v * (1 + 3 * predOf a (k + 1)) := by ring
        _ = 2 ^ Syracuse3Adic.wordSum v * (2 ^ (k + 1) * a) := by rw [h3p]
        _ = 2 ^ (k + 1 + Syracuse3Adic.wordSum v) * a := by rw [pow_add]; ring
    rw [hrhs_eq, ← ZMod.natCast_eq_natCast_iff] at hmod_add
    simpa using hmod_add

/-- **Exact Bridge to Tao's `3`-Adic Syracuse Density (`Collatz.Wave241.SyracuseDensity3Adic.h_m`):**
For EVERY `n : ℕ` and EVERY odd `a : ℕ`, `(T₊₁^n 1)(a) = Syracuse3Adic.h_m n (a : ZMod (3^n))`. -/
theorem h_n_eq_Syracuse3Adic_h_m (n a : ℕ) (ha : a % 2 = 1) :
    h_n n a = Syracuse3Adic.h_m n (a : ZMod (3 ^ n)) := by
  induction n generalizing a with
  | zero =>
    unfold h_n Syracuse3Adic.h_m
    simp only [Function.iterate_zero_apply, pow_zero, one_mul]
    have huniq : ∀ u : Fin 0 → ℕ, Syracuse3Adic.wordY 0 u = (a : ZMod (3 ^ 0)) := fun u =>
      Subsingleton.elim (α := ZMod 1) _ _
    simp only [huniq, ↓reduceIte]
    exact (Syracuse3Adic.tsum_wordWeight 0).symm
  | succ n ih =>
    unfold h_n
    rw [Function.iterate_succ_apply']
    change T_op (h_n n) a = Syracuse3Adic.h_m (n + 1) (a : ZMod (3 ^ (n + 1)))
    unfold T_op
    have hshift : (∑' b : ℕ, if validExp a b then (3 / (2 : ℝ) ^ b) * h_n n (predOf a b) else 0) =
        ∑' k : ℕ, if validExp a (k + 1) then
          (3 / (2 : ℝ) ^ (k + 1)) * h_n n (predOf a (k + 1)) else 0 := by
      have h0 : ¬ validExp a 0 := fun h => by have := h.2.1; omega
      have hs : Summable (fun b : ℕ => if validExp a b then (3 / (2 : ℝ) ^ b) * h_n n (predOf a b) else 0) :=
        summable_T_op_terms (boundedNonneg_T_op_iter n boundedNonneg_const_one) a
      rw [Summable.tsum_eq_zero_add hs]
      simp [h0]
    rw [hshift]
    unfold Syracuse3Adic.h_m
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)
    rw [← e.tsum_eq]
    let gP : ℕ × (Fin n → ℕ) → ℝ := fun p =>
      if Syracuse3Adic.wordY (n + 1) (Fin.cons p.1 p.2) = (a : ZMod (3 ^ (n + 1))) then
        Syracuse3Adic.wordWeight (Fin.cons p.1 p.2) else 0
    have hsum_all : Summable gP := by
      have h1 : Summable ((fun w : Fin (n + 1) → ℕ =>
          if Syracuse3Adic.wordY (n + 1) w = (a : ZMod (3 ^ (n + 1))) then
            Syracuse3Adic.wordWeight w else 0) ∘ e) :=
        (e.summable_iff).mpr (Syracuse3Adic.summable_wordWeight_ite (n + 1) _)
      exact h1
    change _ = (3 : ℝ) ^ (n + 1) * ∑' p : ℕ × (Fin n → ℕ), gP p
    rw [hsum_all.tsum_prod' hsum_all.prod_factor, ← tsum_mul_left]
    congr 1
    ext k
    have hvalid_iff : validExp a (k + 1) ↔ (2 ^ (k + 1) * a) % 3 = 1 := by
      unfold validExp; exact ⟨fun h => h.2.2, fun h => ⟨ha, by omega, h⟩⟩
    by_cases hmod : (2 ^ (k + 1) * a) % 3 = 1
    · have hv : validExp a (k + 1) := hvalid_iff.mpr hmod
      rw [ite_eq_left hv, ih (predOf a (k + 1)) (predOf_spec hv).2.1]
      unfold Syracuse3Adic.h_m
      have hinner : (fun v : Fin n → ℕ => gP (k, v)) =
          fun v => ((2 : ℝ)⁻¹ ^ (k + 1)) *
            (if Syracuse3Adic.wordY n v = (predOf a (k + 1) : ZMod (3 ^ n)) then
              Syracuse3Adic.wordWeight v else 0) := by
        ext v
        dsimp only [gP]
        simp only [wordY_cons_eq_natCast_iff, Syracuse3Adic.wordWeight_cons, Syracuse3Adic.geomWeight,
          hmod, true_and]
        by_cases hvy : Syracuse3Adic.wordY n v = (predOf a (k + 1) : ZMod (3 ^ n)) <;>
          simp [hvy]
      rw [hinner, tsum_mul_left, pow_succ', inv_pow, div_eq_mul_inv]
      ring
    · have hnv : ¬ validExp a (k + 1) := fun h => hmod h.2.2
      rw [ite_eq_right hnv]
      have hzero : (fun v : Fin n → ℕ => gP (k, v)) = fun _ => 0 := by
        ext v
        dsimp only [gP]
        simp only [wordY_cons_eq_natCast_iff, hmod, false_and, ↓reduceIte]
      rw [hzero, tsum_zero, mul_zero]

/-- Exact depth-`n` backward-tree representation of `L_op^[n] f`:
`(L₊₁^n f)(a) = ∑_{x odd, U^n(x) = a} (a / x) f(x)`. -/
theorem L_op_iter_eq_tsum_preimages (n : ℕ) {f : ℕ → ℝ} (hf : BoundedNonneg f)
    {a : ℕ} (ha : a % 2 = 1) :
    Summable (fun x : ℕ => if x % 2 = 1 ∧ syrIter n x = a then ((a : ℝ) / (x : ℝ)) * f x else 0) ∧
    (L_op^[n] f) a =
      ∑' x : ℕ, if x % 2 = 1 ∧ syrIter n x = a then ((a : ℝ) / (x : ℝ)) * f x else 0 := by
  induction n generalizing a with
  | zero =>
    have hfun : (fun x : ℕ => if x % 2 = 1 ∧ syrIter 0 x = a then ((a : ℝ) / (x : ℝ)) * f x else 0) =
        fun x => if x = a then f a else 0 := by
      ext x
      simp only [syrIter]
      by_cases hxa : x = a
      · subst x
        have hapos : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
        simp [ha, div_self hapos]
      · simp [hxa]
    rw [hfun, Function.iterate_zero_apply]
    refine ⟨summable_of_ne_finset_zero (s := {a}) (fun x hx => by simp at hx; simp [hx]), ?_⟩
    rw [tsum_ite_eq]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h1 := L_op_eq_tsum_preimages (boundedNonneg_L_op_iter n hf) a
    -- First show `F(x) = if x%2=1 ∧ syrIter (n+1) x = a then (a/x) f x else 0` is summable
    -- by summing over the intermediate fiber `y = syrIter n x`.
    let F : ℕ → ℝ := fun x =>
      if x % 2 = 1 ∧ syrIter (n + 1) x = a then ((a : ℝ) / (x : ℝ)) * f x else 0
    have hterm_eq : ∀ y : ℕ,
        (if y % 2 = 1 ∧ syrStep y = a then ((a : ℝ) / (y : ℝ)) * (L_op^[n] f) y else 0) =
        ∑' x : ℕ, if syrIter n x = y then F x else 0 := by
      intro y
      by_cases hy : y % 2 = 1 ∧ syrStep y = a
      · rw [ite_eq_left hy, (ih hy.1).2, ← tsum_mul_left]
        congr 1; ext x
        dsimp only [F]
        by_cases hx : x % 2 = 1 ∧ syrIter n x = y
        · have hxn1 : syrIter (n + 1) x = a := by
            rw [syrIter_succ_right, hx.2, hy.2]
          have hypos : (y : ℝ) ≠ 0 := by exact_mod_cast (show y ≠ 0 by omega)
          rw [ite_eq_left hx, ite_eq_left hx.2, ite_eq_left ⟨hx.1, hxn1⟩]
          field_simp
        · by_cases hxy : syrIter n x = y
          · have hx0 : ¬ (x % 2 = 1) := fun h => hx ⟨h, hxy⟩
            simp [hxy, hx0]
          · simp [hxy]
      · rw [ite_eq_right hy]
        have hzero : (fun x : ℕ => if syrIter n x = y then F x else 0) = fun _ => 0 := by
          ext x
          dsimp only [F]
          split_ifs with h1 h2
          · exfalso
            have hy1 : y % 2 = 1 := h1 ▸ syrIter_odd n x h2.1
            have hy2 : syrStep y = a := by rw [← h1, ← syrIter_succ_right]; exact h2.2
            exact hy ⟨hy1, hy2⟩
          · rfl
          · rfl
        rw [hzero, tsum_zero]
    -- Show `Summable F` directly by `summable_of_sum_finset_le` using bound `(L_op (L_op^[n] f)) a`!
    have hF_nonneg : ∀ x : ℕ, 0 ≤ F x := fun x => by
      dsimp only [F]; split_ifs; exact mul_nonneg (by positivity) (hf.1 x); exact le_rfl
    have hF_summ : Summable F := by
      refine summable_of_sum_le hF_nonneg (c := L_op (L_op^[n] f) a) (fun s => ?_)
      let Y : Finset ℕ := s.image (syrIter n)
      calc ∑ x ∈ s, F x
          = ∑ y ∈ Y, ∑ x ∈ s.filter (fun x => syrIter n x = y), F x :=
            (Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem _ hx) F).symm
        _ ≤ ∑ y ∈ Y, ∑' x : ℕ, if syrIter n x = y then F x else 0 := by
            refine Finset.sum_le_sum (fun y _ => ?_)
            have hfib_sum : Summable (fun x : ℕ => if syrIter n x = y then F x else 0) := by
              by_cases hy : y % 2 = 1 ∧ syrStep y = a
              · have hys := ((ih hy.1).1).mul_left ((a : ℝ) / (y : ℝ))
                convert hys using 1
                ext x; dsimp only [F]
                by_cases hx : x % 2 = 1 ∧ syrIter n x = y
                · have hxn1 : syrIter (n + 1) x = a := by rw [syrIter_succ_right, hx.2, hy.2]
                  have hypos : (y : ℝ) ≠ 0 := by exact_mod_cast (show y ≠ 0 by omega)
                  rw [ite_eq_left hx.2, ite_eq_left ⟨hx.1, hxn1⟩, ite_eq_left hx]
                  field_simp
                · by_cases hxy : syrIter n x = y
                  · have hx0 : ¬ (x % 2 = 1) := fun h => hx ⟨h, hxy⟩
                    simp [hxy, hx0]
                  · simp [hxy]
              · have hzero : (fun x : ℕ => if syrIter n x = y then F x else 0) = fun _ => 0 := by
                  ext x; dsimp only [F]
                  split_ifs with h1 h2
                  · exfalso
                    exact hy ⟨h1 ▸ syrIter_odd n x h2.1, by rw [← h1, ← syrIter_succ_right]; exact h2.2⟩
                  · rfl
                  · rfl
                rw [hzero]; exact summable_zero
            calc ∑ x ∈ s.filter (fun x => syrIter n x = y), F x
                = ∑ x ∈ s.filter (fun x => syrIter n x = y), (if syrIter n x = y then F x else 0) :=
                  Finset.sum_congr rfl (fun x hx => by rw [ite_eq_left (Finset.mem_filter.mp hx).2])
              _ ≤ ∑' x : ℕ, if syrIter n x = y then F x else 0 :=
                  hfib_sum.sum_le_tsum _ (fun x _ => by split_ifs; exact hF_nonneg x; exact le_rfl)
        _ = ∑ y ∈ Y, (if y % 2 = 1 ∧ syrStep y = a then ((a : ℝ) / (y : ℝ)) * (L_op^[n] f) y else 0) :=
            Finset.sum_congr rfl (fun y _ => (hterm_eq y).symm)
        _ ≤ L_op (L_op^[n] f) a := by
            rw [h1.2]
            exact h1.1.sum_le_tsum Y (fun y _ => by
              split_ifs; exact mul_nonneg (by positivity) ((boundedNonneg_L_op_iter n hf).1 y); exact le_rfl)
    refine ⟨hF_summ, ?_⟩
    rw [h1.2]
    simp_rw [hterm_eq]
    exact (tsum_fiber_sum hF_nonneg hF_summ (syrIter n)).2.2

/-- Exact backward-tree harmonic sum formula for `ψ_n(a)`:
`ψ_n(a) = a * ∑_{x odd, U^n(x) = a} (1 / x)`. -/
theorem psi_n_eq_tsum (n a : ℕ) (ha : a % 2 = 1) :
    psi_n n a = (a : ℝ) * ∑' x : ℕ, if x % 2 = 1 ∧ syrIter n x = a then (1 : ℝ) / (x : ℝ) else 0 := by
  unfold psi_n
  rw [(L_op_iter_eq_tsum_preimages n boundedNonneg_const_one ha).2, ← tsum_mul_left]
  congr 1; ext x; split_ifs <;> ring

/-- Exact Finite-Depth Duhamel Identity (`Theorem 2A`):
`(L₊₁^n f)(a) = (T₊₁^n f)(a) + ∑_{j < n} (L₊₁^j K₊₁ T₊₁^{n-1-j} f)(a)`. -/
theorem theorem_duhamel_identity (n : ℕ) {f : ℕ → ℝ} (hf : BoundedNonneg f) (a : ℕ) :
    (L_op^[n] f) a =
      (T_op^[n] f) a +
      ∑ j ∈ Finset.range n, (L_op^[j] (K_op (T_op^[n - 1 - j] f))) a := by
  induction n generalizing f a with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hsplit : L_op f = fun x => T_op f x + K_op f x := by
      ext x; exact L_op_eq_T_add_K hf x
    rw [hsplit, L_op_iter_add n (boundedNonneg_T_op hf) (boundedNonneg_K_op hf) a,
      ih (boundedNonneg_T_op hf) a]
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, Function.iterate_zero_apply]
    have hcongr : ∑ j ∈ Finset.range n, (L_op^[j] (K_op (T_op^[n - 1 - j] (T_op f)))) a =
        ∑ j ∈ Finset.range n, (L_op^[j] (K_op (T_op^[n - j] f))) a := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjn : j < n := Finset.mem_range.mp hj
      have hsub : n - j = (n - 1 - j) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply]
    rw [hcongr]
    ring

/-- Specialized Duhamel identity for `ψ_n` and `h_n`:
`ψ_n(a) = h_n(a) + ∑_{j < n} (L₊₁^j K₊₁ h_{n-1-j})(a)`. -/
theorem psi_n_duhamel (n a : ℕ) :
    psi_n n a = h_n n a + ∑ j ∈ Finset.range n, (L_op^[j] (K_op (h_n (n - 1 - j)))) a := by
  have hfn : ∀ k, h_n k = T_op^[k] (fun _ => 1) := fun _ => rfl
  simp_rw [hfn]
  exact theorem_duhamel_identity n boundedNonneg_const_one a

/-- Exact telescoping trajectory product identity along any `n`-step Syracuse orbit:
`(a / x) * ∏_{j < n} (1 + 1 / (3 * U^j(x)))⁻¹ = 3^n / 2^{S_n(x)}`. -/
theorem trajectory_product_telescope (n x : ℕ) (hx : x % 2 = 1) :
    ((syrIter n x : ℝ) / (x : ℝ)) *
      ∏ j ∈ Finset.range n, (1 + 1 / (3 * (syrIter j x : ℝ)))⁻¹ =
      (3 : ℝ) ^ n / (2 : ℝ) ^ (syrPath n x).sum := by
  induction n with
  | zero =>
    simp only [syrIter, syrPath, List.sum_nil, Finset.range_zero, Finset.prod_empty,
      pow_zero, mul_one, div_one]
    have hxpos : (x : ℝ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
    exact div_self hxpos
  | succ n ih =>
    rw [Finset.prod_range_succ, syrIter_succ_right]
    have hpath : (syrPath (n + 1) x).sum = (syrPath n x).sum + syrExp (syrIter n x) := by
      have h1 : ∀ k y : ℕ, syrPath (k + 1) y = syrPath k y ++ [syrExp (syrIter k y)] := by
        intro k
        induction k with
        | zero => intro y; simp [syrPath, syrIter]
        | succ k ihk =>
          intro y
          rw [syrPath, ihk (syrStep y)]
          rfl
      rw [h1 n x, List.sum_append]; simp
    set y := syrIter n x
    have hyodd : y % 2 = 1 := syrIter_odd n x hx
    have hypos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 1 ≤ y by omega)
    have hfac : (2 : ℝ) ^ syrExp y * (syrStep y : ℝ) = 3 * (y : ℝ) + 1 := by
      have hc := syrStep_factor y
      have hcast : ((2 ^ syrExp y * syrStep y : ℕ) : ℝ) = ((3 * y + 1 : ℕ) : ℝ) := by exact_mod_cast hc
      push_cast at hcast; exact hcast
    have hstep_fac : ((syrStep y : ℝ) / (y : ℝ)) * (1 + 1 / (3 * (y : ℝ)))⁻¹ =
        3 / (2 : ℝ) ^ syrExp y := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ syrExp y := by positivity
      have h3y1 : (0 : ℝ) < 3 * (y : ℝ) + 1 := by linarith
      have h1 : 1 + 1 / (3 * (y : ℝ)) = (3 * (y : ℝ) + 1) / (3 * (y : ℝ)) := by
        field_simp
      rw [h1, inv_div]
      field_simp
      nlinarith [hfac]
    have hrew : ((syrStep y : ℝ) / (x : ℝ)) *
        ((∏ j ∈ Finset.range n, (1 + 1 / (3 * (syrIter j x : ℝ)))⁻¹) *
          (1 + 1 / (3 * (y : ℝ)))⁻¹) =
        (((syrStep y : ℝ) / (y : ℝ)) * (1 + 1 / (3 * (y : ℝ)))⁻¹) *
        (((y : ℝ) / (x : ℝ)) * ∏ j ∈ Finset.range n, (1 + 1 / (3 * (syrIter j x : ℝ)))⁻¹) := by
      field_simp
    rw [hrew, hstep_fac, ih, hpath, pow_succ', pow_add]
    ring

/-- **Exact Reversed Trajectory-Product Identity (`Theorem 2A`, eq. 2.3):**
For every `n : ℕ` and every odd `a : ℕ`:
`h_n(a) = a * ∑_{x odd, U^n(x) = a} (1 / x) * ∏_{j < n} (1 + 1 / (3 U^j(x)))⁻¹`. -/
theorem theorem_trajectory_product_identity (n a : ℕ) (ha : a % 2 = 1) :
    h_n n a = (a : ℝ) * ∑' x : ℕ,
      if x % 2 = 1 ∧ syrIter n x = a then
        ((1 : ℝ) / (x : ℝ)) * ∏ j ∈ Finset.range n, (1 + 1 / (3 * (syrIter j x : ℝ)))⁻¹
      else 0 := by
  have hmain : ∀ m b : ℕ, b % 2 = 1 →
      Summable (fun x : ℕ => if x % 2 = 1 ∧ syrIter m x = b then
        ((b : ℝ) / (x : ℝ)) * ∏ j ∈ Finset.range m, (1 + 1 / (3 * (syrIter j x : ℝ)))⁻¹ else 0) ∧
      h_n m b = ∑' x : ℕ, if x % 2 = 1 ∧ syrIter m x = b then
        ((b : ℝ) / (x : ℝ)) * ∏ j ∈ Finset.range m, (1 + 1 / (3 * (syrIter j x : ℝ)))⁻¹ else 0 := by
    intro m
    induction m with
    | zero =>
      intro b hb
      have hfun : (fun x : ℕ => if x % 2 = 1 ∧ syrIter 0 x = b then
          ((b : ℝ) / (x : ℝ)) * ∏ j ∈ Finset.range 0, (1 + 1 / (3 * (syrIter j x : ℝ)))⁻¹ else 0) =
          fun x => if x = b then 1 else 0 := by
        ext x
        simp only [syrIter, Finset.range_zero, Finset.prod_empty, mul_one]
        by_cases hxb : x = b
        · subst x
          have hbpos : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
          simp [hb, div_self hbpos]
        · simp [hxb]
      rw [hfun]
      refine ⟨summable_of_ne_finset_zero (s := {b}) (fun x hx => by simp at hx; simp [hx]), ?_⟩
      unfold h_n; simp [tsum_ite_eq]
    | succ m ih =>
      intro b hb
      have hT := T_op_eq_tsum_preimages (boundedNonneg_T_op_iter m boundedNonneg_const_one) b
      let F : ℕ → ℝ := fun x =>
        if x % 2 = 1 ∧ syrIter (m + 1) x = b then
          ((b : ℝ) / (x : ℝ)) * ∏ j ∈ Finset.range (m + 1), (1 + 1 / (3 * (syrIter j x : ℝ)))⁻¹
        else 0
      have hF_nonneg : ∀ x : ℕ, 0 ≤ F x := fun x => by
        dsimp only [F]
        split_ifs
        · exact mul_nonneg (by positivity) (Finset.prod_nonneg (fun j _ => by positivity))
        · exact le_rfl
      have hF_le : ∀ x : ℕ, F x ≤
          (if x % 2 = 1 ∧ syrIter (m + 1) x = b then ((b : ℝ) / (x : ℝ)) * 1 else 0) := by
        intro x
        dsimp only [F]
        split_ifs with hx
        · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hprod_le : ∀ (s : Finset ℕ) (g : ℕ → ℝ), (∀ j ∈ s, 0 ≤ g j ∧ g j ≤ 1) →
              ∏ j ∈ s, g j ≤ 1 := by
            intro s g hg
            induction s using Finset.induction_on with
            | empty => simp
            | insert j s hj ihs =>
              rw [Finset.prod_insert hj]
              have hgj := hg j (Finset.mem_insert_self j s)
              have hs1 := ihs (fun k hk => hg k (Finset.mem_insert_of_mem hk))
              have hs0 : 0 ≤ ∏ k ∈ s, g k := Finset.prod_nonneg (fun k hk => (hg k (Finset.mem_insert_of_mem hk)).1)
              nlinarith
          refine hprod_le (Finset.range (m + 1)) (fun j => (1 + 1 / (3 * (syrIter j x : ℝ)))⁻¹) (fun j _ => ?_)
          have hge1 : (1 : ℝ) ≤ 1 + 1 / (3 * (syrIter j x : ℝ)) := by
            have : (0 : ℝ) ≤ 1 / (3 * (syrIter j x : ℝ)) := by positivity
            linarith
          exact ⟨by positivity, inv_le_one_of_one_le₀ hge1⟩
        · exact le_rfl
      have hF_summ : Summable F :=
        Summable.of_nonneg_of_le hF_nonneg hF_le
          (L_op_iter_eq_tsum_preimages (m + 1) boundedNonneg_const_one hb).1
      have hfib_eq : ∀ y : ℕ,
          (if y % 2 = 1 ∧ syrStep y = b then (3 / (2 : ℝ) ^ syrExp y) * h_n m y else 0) =
          ∑' x : ℕ, if syrIter m x = y then F x else 0 := by
        intro y
        by_cases hy : y % 2 = 1 ∧ syrStep y = b
        · rw [ite_eq_left hy, (ih y hy.1).2, ← tsum_mul_left]
          congr 1; ext x
          dsimp only [F]
          by_cases hx : x % 2 = 1 ∧ syrIter m x = y
          · have hxn1 : syrIter (m + 1) x = b := by rw [syrIter_succ_right, hx.2, hy.2]
            rw [ite_eq_left hx, ite_eq_left hx.2, ite_eq_left ⟨hx.1, hxn1⟩, Finset.prod_range_succ, hx.2]
            have hypos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 1 ≤ y by omega)
            have hfac : (2 : ℝ) ^ syrExp y * (b : ℝ) = 3 * (y : ℝ) + 1 := by
              have hc := syrStep_factor y
              rw [hy.2] at hc
              have hcast : ((2 ^ syrExp y * b : ℕ) : ℝ) = ((3 * y + 1 : ℕ) : ℝ) := by exact_mod_cast hc
              push_cast at hcast; exact hcast
            have hstep : 3 / (2 : ℝ) ^ syrExp y * ((y : ℝ) / (x : ℝ)) =
                ((b : ℝ) / (x : ℝ)) * (1 + 1 / (3 * (y : ℝ)))⁻¹ := by
              have h1 : 1 + 1 / (3 * (y : ℝ)) = (3 * (y : ℝ) + 1) / (3 * (y : ℝ)) := by field_simp
              rw [h1, inv_div]
              have h2pos : (0 : ℝ) < (2 : ℝ) ^ syrExp y := by positivity
              have h3y1 : (0 : ℝ) < 3 * (y : ℝ) + 1 := by linarith
              have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
              field_simp
              nlinarith [hfac]
            calc 3 / (2 : ℝ) ^ syrExp y *
                  (((y : ℝ) / (x : ℝ)) * ∏ j ∈ Finset.range m, (1 + 1 / (3 * (syrIter j x : ℝ)))⁻¹)
                = (3 / (2 : ℝ) ^ syrExp y * ((y : ℝ) / (x : ℝ))) *
                    ∏ j ∈ Finset.range m, (1 + 1 / (3 * (syrIter j x : ℝ)))⁻¹ := by ring
              _ = (((b : ℝ) / (x : ℝ)) * (1 + 1 / (3 * (y : ℝ)))⁻¹) *
                    ∏ j ∈ Finset.range m, (1 + 1 / (3 * (syrIter j x : ℝ)))⁻¹ := by rw [hstep]
              _ = ((b : ℝ) / (x : ℝ)) *
                    ((∏ j ∈ Finset.range m, (1 + 1 / (3 * (syrIter j x : ℝ)))⁻¹) *
                      (1 + 1 / (3 * (y : ℝ)))⁻¹) := by ring
          · by_cases hxy : syrIter m x = y
            · have hx0 : ¬ (x % 2 = 1) := fun h => hx ⟨h, hxy⟩
              simp [hxy, hx0]
            · simp [hxy]
        · rw [ite_eq_right hy]
          have hzero : (fun x : ℕ => if syrIter m x = y then F x else 0) = fun _ => 0 := by
            ext x; dsimp only [F]
            split_ifs with h1 h2
            · exfalso
              exact hy ⟨h1 ▸ syrIter_odd m x h2.1, by rw [← h1, ← syrIter_succ_right]; exact h2.2⟩
            · rfl
            · rfl
          rw [hzero, tsum_zero]
      refine ⟨hF_summ, ?_⟩
      unfold h_n
      rw [Function.iterate_succ_apply']
      rw [hT.2]
      have hfn : ∀ y, T_op^[m] (fun _ => 1) y = h_n m y := fun _ => rfl
      simp_rw [hfn, hfib_eq]
      exact (tsum_fiber_sum hF_nonneg hF_summ (syrIter m)).2.2
  rw [(hmain n a ha).2, ← tsum_mul_left]
  congr 1; ext x; split_ifs <;> ring

/-- **Exact `rbo` Excess Identity (`Theorem 2A`, eq. 2.2):**
For every `n : ℕ` and every odd `a : ℕ`:
`ψ_n(a) = h_n(a) + ∑_{x odd, U^n(x) = a} syrOffset(syrPath n x) / (2^{S_n(x)} * x)`. -/
theorem theorem_rbo_difference_identity (n a : ℕ) (ha : a % 2 = 1) :
    psi_n n a = h_n n a +
      ∑' x : ℕ, if x % 2 = 1 ∧ syrIter n x = a then
        (syrOffset (syrPath n x) : ℝ) / ((2 : ℝ) ^ (syrPath n x).sum * (x : ℝ)) else 0 := by
  have hL := L_op_iter_eq_tsum_preimages n boundedNonneg_const_one ha
  let F_L : ℕ → ℝ := fun x =>
    if x % 2 = 1 ∧ syrIter n x = a then ((a : ℝ) / (x : ℝ)) * 1 else 0
  let F_T : ℕ → ℝ := fun x =>
    if x % 2 = 1 ∧ syrIter n x = a then
      ((a : ℝ) / (x : ℝ)) * ∏ j ∈ Finset.range n, (1 + 1 / (3 * (syrIter j x : ℝ)))⁻¹ else 0
  let F_R : ℕ → ℝ := fun x =>
    if x % 2 = 1 ∧ syrIter n x = a then
      (syrOffset (syrPath n x) : ℝ) / ((2 : ℝ) ^ (syrPath n x).sum * (x : ℝ)) else 0
  have hpoint : ∀ x : ℕ, F_L x = F_T x + F_R x := by
    intro x
    dsimp only [F_L, F_T, F_R]
    split_ifs with hx
    · have htel := trajectory_product_telescope n x hx.1
      rw [hx.2] at htel
      rw [htel, mul_one]
      have haff := syrAffine n x
      rw [hx.2] at haff
      have hcast : ((2 ^ (syrPath n x).sum * a : ℕ) : ℝ) =
          ((3 ^ n * x + syrOffset (syrPath n x) : ℕ) : ℝ) := by exact_mod_cast haff
      push_cast at hcast
      have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (syrPath n x).sum := by positivity
      field_simp
      linarith
    · simp
  have hT_nonneg : ∀ x : ℕ, 0 ≤ F_T x := fun x => by
    dsimp only [F_T]; split_ifs
    · exact mul_nonneg (by positivity) (Finset.prod_nonneg (fun j _ => by positivity))
    · exact le_rfl
  have hR_nonneg : ∀ x : ℕ, 0 ≤ F_R x := fun x => by
    dsimp only [F_R]; split_ifs <;> positivity
  have hT_summ : Summable F_T :=
    Summable.of_nonneg_of_le hT_nonneg (fun x => by linarith [hpoint x, hR_nonneg x]) hL.1
  have hR_summ : Summable F_R :=
    Summable.of_nonneg_of_le hR_nonneg (fun x => by linarith [hpoint x, hT_nonneg x]) hL.1
  have hpsi : psi_n n a = ∑' x : ℕ, F_L x := hL.2
  have hh : h_n n a = ∑' x : ℕ, F_T x := by
    rw [theorem_trajectory_product_identity n a ha, ← tsum_mul_left]
    congr 1; ext x; dsimp only [F_T]; split_ifs <;> ring
  rw [hpsi, hh, ← Summable.tsum_add hT_summ hR_summ]
  congr 1; ext x; exact hpoint x

/-- Every odd `a` not divisible by `3` has an admissible backward preimage `predOf a b`
that is ALSO odd and not divisible by `3` (with `b ∈ {1, 2, 3, 4}`). -/
private theorem exists_validExp_not_dvd_three {a : ℕ} (ha : a % 2 = 1) (h3 : ¬ 3 ∣ a) :
    ∃ b : ℕ, validExp a b ∧ ¬ 3 ∣ predOf a b := by
  have hmod12 : a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hmod12 with h1 | h2
  · -- `a ≡ 1 (mod 3)`: `b = 2` (`4a - 1`) and `b = 4` (`16a - 1`) both valid;
    -- `predOf a 4 = 4 * predOf a 2 + 1` so at least one is not divisible by `3`.
    have hv2 : validExp a 2 := ⟨ha, by decide, by omega⟩
    have hv4 : validExp a 4 := ⟨ha, by decide, by omega⟩
    have hrel : predOf a 4 = 4 * predOf a 2 + 1 := by
      have hsp2 := (predOf_spec hv2).1
      have hsp4 := (predOf_spec hv4).1
      omega
    by_cases hd : 3 ∣ predOf a 2
    · exact ⟨4, hv4, by omega⟩
    · exact ⟨2, hv2, hd⟩
  · -- `a ≡ 2 (mod 3)`: `b = 1` (`2a - 1`) and `b = 3` (`8a - 1`) both valid;
    -- `predOf a 3 = 4 * predOf a 1 + 1` so at least one is not divisible by `3`.
    have hv1 : validExp a 1 := ⟨ha, by decide, by omega⟩
    have hv3 : validExp a 3 := ⟨ha, by decide, by omega⟩
    have hrel : predOf a 3 = 4 * predOf a 1 + 1 := by
      have hsp1 := (predOf_spec hv1).1
      have hsp3 := (predOf_spec hv3).1
      omega
    by_cases hd : 3 ∣ predOf a 1
    · exact ⟨3, hv3, by omega⟩
    · exact ⟨1, hv1, hd⟩

/-- Unconditional strict positivity `0 < h_n n a` for every `n : ℕ` and every odd `a` with `¬ 3 ∣ a`. -/
theorem h_n_pos (n a : ℕ) (ha : a % 2 = 1) (h3 : ¬ 3 ∣ a) : 0 < h_n n a := by
  induction n generalizing a with
  | zero => unfold h_n; simp
  | succ n ih =>
    unfold h_n
    rw [Function.iterate_succ_apply']
    change 0 < T_op (h_n n) a
    obtain ⟨b, hv, h3p⟩ := exists_validExp_not_dvd_three ha h3
    have hp_pos : 0 < h_n n (predOf a b) := ih (predOf a b) (predOf_spec hv).2.1 h3p
    have hsum := summable_T_op_terms (boundedNonneg_T_op_iter n boundedNonneg_const_one) a
    have hterm_pos : 0 < (if validExp a b then (3 / (2 : ℝ) ^ b) * h_n n (predOf a b) else 0) := by
      rw [ite_eq_left hv]
      exact mul_pos (by positivity) hp_pos
    have hle := hsum.le_tsum b (fun k _ => by
      split_ifs; exact mul_nonneg (by positivity) ((boundedNonneg_T_op_iter n boundedNonneg_const_one).1 _); exact le_rfl)
    exact lt_of_lt_of_le hterm_pos hle

/-- **Strict Pointwise Amplification (`Theorem 2A`, 100% Unconditional — ZERO Tao!):**
For EVERY `n ≥ 1` and EVERY odd `a ≥ 1` with `¬ 3 ∣ a`, `h_n n a < psi_n n a` strictly! -/
theorem theorem_strict_pointwise_amplification (n a : ℕ) (hn : 1 ≤ n)
    (ha : a % 2 = 1) (h3 : ¬ 3 ∣ a) :
    h_n n a < psi_n n a := by
  rw [psi_n_duhamel n a]
  have hsum_ge : K_op (h_n (n - 1)) a ≤
      ∑ j ∈ Finset.range n, (L_op^[j] (K_op (h_n (n - 1 - j)))) a := by
    have h0mem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hnonneg : ∀ j ∈ Finset.range n, 0 ≤ (L_op^[j] (K_op (h_n (n - 1 - j)))) a := fun j _ =>
      (boundedNonneg_L_op_iter j (boundedNonneg_K_op
        (boundedNonneg_T_op_iter (n - 1 - j) boundedNonneg_const_one))).1 a
    have hle := Finset.single_le_sum hnonneg h0mem
    simpa only [Nat.sub_zero, Function.iterate_zero_apply] using hle
  obtain ⟨b, hv, h3p⟩ := exists_validExp_not_dvd_three ha h3
  have hp_pos : 0 < h_n (n - 1) (predOf a b) := h_n_pos (n - 1) (predOf a b) (predOf_spec hv).2.1 h3p
  have hK_sum := summable_K_op_terms (boundedNonneg_T_op_iter (n - 1) boundedNonneg_const_one) a
  have hK_term_pos :
      0 < (if validExp a b then
        (3 / ((2 : ℝ) ^ b * ((2 : ℝ) ^ b * (a : ℝ) - 1))) * h_n (n - 1) (predOf a b) else 0) := by
    rw [ite_eq_left hv]
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ b * (a : ℝ) := by exact_mod_cast validExp_two_pow_mul_ge_four hv
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    have hden : (0 : ℝ) < (2 : ℝ) ^ b * ((2 : ℝ) ^ b * (a : ℝ) - 1) := by nlinarith
    exact mul_pos (div_pos (by norm_num) hden) hp_pos
  have hK_pos : 0 < K_op (h_n (n - 1)) a := by
    refine lt_of_lt_of_le hK_term_pos (hK_sum.le_tsum b (fun k _ => ?_))
    split_ifs with hkv
    · have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ k * (a : ℝ) := by exact_mod_cast validExp_two_pow_mul_ge_four hkv
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hden : (0 : ℝ) < (2 : ℝ) ^ k * ((2 : ℝ) ^ k * (a : ℝ) - 1) := by nlinarith
      exact mul_nonneg (div_nonneg (by norm_num) (le_of_lt hden))
        ((boundedNonneg_T_op_iter (n - 1) boundedNonneg_const_one).1 _)
    · exact le_rfl
  linarith

/-! ## Section 4: Exact `ℓ¹(𝕆_{≥ 3}, 1/a)` Sub-Markov Spectral Theory & Unconditional Collatz Equivalence -/

/-- Weighted `ℓ¹(𝕆_{≥ 3}, 1/a)` norm excluding the trivial fixed point `{1}`. -/
noncomputable def ell1Norm (f : ℕ → ℝ) : ℝ :=
  ∑' a : ℕ, if a % 2 = 1 ∧ 3 ≤ a then |f a| / (a : ℝ) else 0

/-- Membership in `ℓ¹(𝕆_{≥ 3}, 1/a)`. -/
def ell1Summable (f : ℕ → ℝ) : Prop :=
  Summable (fun a : ℕ => if a % 2 = 1 ∧ 3 ≤ a then |f a| / (a : ℝ) else 0)

/-- Exact escape flux from `𝕆_{≥ 3}` into the trivial fixed point `{1}` in one Syracuse step. -/
noncomputable def escapeFlux (f : ℕ → ℝ) : ℝ :=
  ∑' x : ℕ, if x % 2 = 1 ∧ 3 ≤ x ∧ syrStep x = 1 then f x / (x : ℝ) else 0

/-- **Exact 1-Step Sub-Markov Conservation on `ℓ¹(𝕆_{≥ 3}, 1/a)` (`Theorem 2B(1)`):**
For every nonnegative `f ∈ ℓ¹(𝕆_{≥ 3}, 1/a)`:
1. `L_op f ∈ ℓ¹(𝕆_{≥ 3}, 1/a)` (preserving nonnegativity on `𝕆_{≥ 3}`),
2. `‖L₊₁ f‖_{ℓ¹(1/a)} = ∑_{x ≥ 3 odd, U(x) ≥ 3} f(x) / x ≤ ‖f‖_{ℓ¹(1/a)}`,
3. Exact flux conservation: `‖f‖_{ℓ¹(1/a)} = ‖L₊₁ f‖_{ℓ¹(1/a)} + escapeFlux f`. -/
theorem ell1Norm_L_op {f : ℕ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfs : ell1Summable f) :
    (∀ a, 0 ≤ L_op f a) ∧
    ell1Summable (L_op f) ∧
    ell1Norm (L_op f) =
      ∑' x : ℕ, (if x % 2 = 1 ∧ 3 ≤ x ∧ 3 ≤ syrStep x then f x / (x : ℝ) else 0) ∧
    ell1Norm (L_op f) ≤ ell1Norm f ∧
    ell1Norm f = ell1Norm (L_op f) + escapeFlux f := by
  have hL0 : ∀ a, 0 ≤ L_op f a := fun a =>
    tsum_nonneg (fun b => by split_ifs; exact mul_nonneg (by positivity) (hf0 _); exact le_rfl)
  let F : ℕ → ℝ := fun x => if x % 2 = 1 ∧ 3 ≤ x ∧ 3 ≤ syrStep x then f x / (x : ℝ) else 0
  let Fall : ℕ → ℝ := fun x => if x % 2 = 1 ∧ 3 ≤ x then f x / (x : ℝ) else 0
  have hFall_summ : Summable Fall := by
    unfold ell1Summable at hfs
    convert hfs using 1
    ext x; dsimp only [Fall]; split_ifs; rw [abs_of_nonneg (hf0 x)]; rfl
  have hF_nonneg : ∀ x : ℕ, 0 ≤ F x := fun x => by
    dsimp only [F]; split_ifs; exact div_nonneg (hf0 x) (by positivity); exact le_rfl
  have hF_summ : Summable F :=
    Summable.of_nonneg_of_le hF_nonneg
      (fun x => by
        dsimp only [F, Fall]
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; exact h2 ⟨h1.1, h1.2.1⟩
        · exact div_nonneg (hf0 x) (by positivity)
        · exact le_rfl)
      hFall_summ
  have hfib := tsum_fiber_sum hF_nonneg hF_summ syrStep
  have ha_eq : ∀ a : ℕ,
      (if a % 2 = 1 ∧ 3 ≤ a then |L_op f a| / (a : ℝ) else 0) =
      ∑' x : ℕ, if syrStep x = a then F x else 0 := by
    intro a
    by_cases ha : a % 2 = 1 ∧ 3 ≤ a
    · rw [ite_eq_left ha, abs_of_nonneg (hL0 a)]
      have hfib_a := hfib.1 a
      have hrew_x : (fun x : ℕ => if syrStep x = a then F x else 0) =
          fun x => if x % 2 = 1 ∧ syrStep x = a then f x / (x : ℝ) else 0 := by
        ext x; dsimp only [F]
        by_cases hx : x % 2 = 1 ∧ syrStep x = a
        · have hx3 : 3 ≤ x := syrIter_ge_three_imp_start_ge_three (n := 1) hx.1
            (by simpa [syrIter, hx.2] using ha.2)
          simp [hx, hx3, ha.2]
        · split_ifs with h1 h2
          · exfalso; exact hx ⟨h2.1, h1⟩
          · rfl
          · rfl
      rw [hrew_x] at hfib_a ⊢
      have hmul_a : Summable (fun x : ℕ => if x % 2 = 1 ∧ syrStep x = a then ((a : ℝ) / (x : ℝ)) * f x else 0) := by
        convert hfib_a.mul_left (a : ℝ) using 1
        ext x; split_ifs <;> ring
      have hpre := tsum_preimages_eq_validExp a (fun x => ((a : ℝ) / (x : ℝ)) * f x) hmul_a
      have hL_eq : L_op f a = (a : ℝ) * ∑' x : ℕ, if x % 2 = 1 ∧ syrStep x = a then f x / (x : ℝ) else 0 := by
        unfold L_op
        rw [← hpre.2, ← tsum_mul_left]
        congr 1; ext x; split_ifs <;> ring
      rw [hL_eq]
      have hapos : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
      field_simp
    · rw [ite_eq_right ha]
      have hzero : (fun x : ℕ => if syrStep x = a then F x else 0) = fun _ => 0 := by
        ext x; dsimp only [F]
        split_ifs with h1 h2
        · exfalso; exact ha ⟨h1 ▸ syrStep_odd x, h1 ▸ h2.2.2⟩
        · rfl
        · rfl
      rw [hzero, tsum_zero]
  have hLsumm : ell1Summable (L_op f) := by
    unfold ell1Summable
    simp_rw [ha_eq]
    exact hfib.2.1
  have hLnorm : ell1Norm (L_op f) = ∑' x : ℕ, F x := by
    unfold ell1Norm
    simp_rw [ha_eq]
    exact hfib.2.2
  have hEsc_summ : Summable (fun x : ℕ => if x % 2 = 1 ∧ 3 ≤ x ∧ syrStep x = 1 then f x / (x : ℝ) else 0) :=
    Summable.of_nonneg_of_le
      (fun x => by split_ifs; exact div_nonneg (hf0 x) (by positivity); exact le_rfl)
      (fun x => by
        dsimp only [Fall]
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; exact h2 ⟨h1.1, h1.2.1⟩
        · exact div_nonneg (hf0 x) (by positivity)
        · exact le_rfl)
      hFall_summ
  have hflux : ell1Norm f = ell1Norm (L_op f) + escapeFlux f := by
    rw [hLnorm]
    unfold ell1Norm escapeFlux
    rw [← Summable.tsum_add hF_summ hEsc_summ]
    congr 1; ext x
    dsimp only [F]
    by_cases hx : x % 2 = 1 ∧ 3 ≤ x
    · rw [ite_eq_left hx, abs_of_nonneg (hf0 x)]
      have hodd : syrStep x % 2 = 1 := syrStep_odd x
      by_cases hs1 : syrStep x = 1
      · simp [hx, hs1]
      · have hs3 : 3 ≤ syrStep x := by omega
        simp [hx, hs1, hs3]
    · rw [ite_eq_right hx]
      by_cases hodd : x % 2 = 1
      · have hlt : ¬ (3 ≤ x) := fun h => hx ⟨hodd, h⟩
        simp [hodd, hlt]
      · simp [hodd]
  have hle : ell1Norm (L_op f) ≤ ell1Norm f := by
    have hesc0 : 0 ≤ escapeFlux f :=
      tsum_nonneg (fun x => by split_ifs; exact div_nonneg (hf0 x) (by positivity); exact le_rfl)
    linarith
  exact ⟨hL0, hLsumm, hLnorm, hle, hflux⟩

/-- **Exact `n`-Step Sub-Markov Norm & Neumann Flux Telescoping (`Theorem 2B(1)–(2)`):**
For every `n : ℕ` and every nonnegative `f ∈ ℓ¹(𝕆_{≥ 3}, 1/a)`:
1. `‖L₊₁^n f‖_{ℓ¹(1/a)} = ∑_{y ≥ 3 odd, U^n(y) ≥ 3} f(y) / y`,
2. `‖f‖_{ℓ¹(1/a)} = ‖L₊₁^n f‖_{ℓ¹(1/a)} + ∑_{j < n} escapeFlux (L₊₁^j f)`. -/
theorem ell1Norm_L_op_iter (n : ℕ) {f : ℕ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfs : ell1Summable f) :
    (∀ a, 0 ≤ (L_op^[n] f) a) ∧
    ell1Summable (L_op^[n] f) ∧
    ell1Norm (L_op^[n] f) =
      ∑' y : ℕ, (if y % 2 = 1 ∧ 3 ≤ y ∧ 3 ≤ syrIter n y then f y / (y : ℝ) else 0) ∧
    ell1Norm f = ell1Norm (L_op^[n] f) + ∑ j ∈ Finset.range n, escapeFlux (L_op^[j] f) := by
  induction n generalizing f with
  | zero =>
    refine ⟨hf0, hfs, ?_, by simp⟩
    unfold ell1Norm
    congr 1; ext y
    simp only [syrIter]
    by_cases hy : y % 2 = 1 ∧ 3 ≤ y
    · simp [hy, abs_of_nonneg (hf0 y)]
    · simp [hy]
  | succ n ih =>
    have hstep0 := ell1Norm_L_op hf0 hfs
    have hih := ih hstep0.1 hstep0.2.1
    rw [Function.iterate_succ_apply]
    refine ⟨hih.1, hih.2.1, ?_, ?_⟩
    · rw [hih.2.2.1]
      let F : ℕ → ℝ := fun x =>
        if x % 2 = 1 ∧ 3 ≤ x ∧ 3 ≤ syrIter (n + 1) x then f x / (x : ℝ) else 0
      have hFall_summ : Summable (fun x : ℕ => if x % 2 = 1 ∧ 3 ≤ x then f x / (x : ℝ) else 0) := by
        unfold ell1Summable at hfs
        convert hfs using 1
        ext x; split_ifs; rw [abs_of_nonneg (hf0 x)]; rfl
      have hF_nonneg : ∀ x : ℕ, 0 ≤ F x := fun x => by
        dsimp only [F]; split_ifs; exact div_nonneg (hf0 x) (by positivity); exact le_rfl
      have hF_summ : Summable F :=
        Summable.of_nonneg_of_le hF_nonneg
          (fun x => by
            dsimp only [F]
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso; exact h2 ⟨h1.1, h1.2.1⟩
            · exact div_nonneg (hf0 x) (by positivity)
            · exact le_rfl)
          hFall_summ
      have hfib := tsum_fiber_sum hF_nonneg hF_summ syrStep
      have hy_eq : ∀ y : ℕ,
          (if y % 2 = 1 ∧ 3 ≤ y ∧ 3 ≤ syrIter n y then L_op f y / (y : ℝ) else 0) =
          ∑' x : ℕ, if syrStep x = y then F x else 0 := by
        intro y
        by_cases hy : y % 2 = 1 ∧ 3 ≤ y ∧ 3 ≤ syrIter n y
        · rw [ite_eq_left hy]
          have hrew_x : (fun x : ℕ => if syrStep x = y then F x else 0) =
              fun x => if x % 2 = 1 ∧ syrStep x = y then f x / (x : ℝ) else 0 := by
            ext x; dsimp only [F]
            by_cases hx : x % 2 = 1 ∧ syrStep x = y
            · have hx3 : 3 ≤ x := syrIter_ge_three_imp_start_ge_three (n := 1) hx.1
                (by simpa [syrIter, hx.2] using hy.2.1)
              have hxn1 : 3 ≤ syrIter (n + 1) x := by
                rw [syrIter, hx.2]; exact hy.2.2
              simp [hx, hx3, hxn1]
            · split_ifs with h1 h2
              · exfalso; exact hx ⟨h2.1, h1⟩
              · rfl
              · rfl
          rw [hrew_x]
          have hfib_y : Summable (fun x : ℕ => if x % 2 = 1 ∧ syrStep x = y then f x / (x : ℝ) else 0) := by
            have := hfib.1 y
            rwa [hrew_x] at this
          have hmul_y : Summable (fun x : ℕ => if x % 2 = 1 ∧ syrStep x = y then
              ((y : ℝ) / (x : ℝ)) * f x else 0) := by
            convert hfib_y.mul_left (y : ℝ) using 1
            ext x; split_ifs <;> ring
          have hpre := tsum_preimages_eq_validExp y (fun x => ((y : ℝ) / (x : ℝ)) * f x) hmul_y
          have hL_eq : L_op f y =
              (y : ℝ) * ∑' x : ℕ, if x % 2 = 1 ∧ syrStep x = y then f x / (x : ℝ) else 0 := by
            unfold L_op
            rw [← hpre.2, ← tsum_mul_left]
            congr 1; ext x; split_ifs <;> ring
          rw [hL_eq]
          have hypos : (y : ℝ) ≠ 0 := by exact_mod_cast (show y ≠ 0 by omega)
          field_simp
        · rw [ite_eq_right hy]
          have hzero : (fun x : ℕ => if syrStep x = y then F x else 0) = fun _ => 0 := by
            ext x; dsimp only [F]
            split_ifs with h1 h2
            · exfalso
              have hyodd : y % 2 = 1 := h1 ▸ syrStep_odd x
              have hyn : 3 ≤ syrIter n y := by rw [← h1]; exact h2.2.2
              have hy3 : 3 ≤ y := syrIter_ge_three_imp_start_ge_three hyodd hyn
              exact hy ⟨hyodd, hy3, hyn⟩
            · rfl
            · rfl
          rw [hzero, tsum_zero]
      simp_rw [hy_eq]
      exact hfib.2.2
    · rw [Finset.sum_range_succ']
      simp only [Function.iterate_zero_apply, Function.iterate_succ_apply]
      linarith [hstep0.2.2.2.2, hih.2.2.2]

/-- **Exact Compact Kernel Norm Identity (`Theorem 2B(1)`, eq. 2.6):**
For every bounded nonnegative `g`, `K_op g ∈ ℓ¹(𝕆_{≥ 3}, 1/a)` and
`‖K₊₁ g‖_{ℓ¹(1/a)} = ∑_{x ≥ 3 odd, U(x) ≥ 3} g(x) / (x (3x + 1))`. -/
theorem ell1Norm_K_op {g : ℕ → ℝ} (hg : BoundedNonneg g) :
    ell1Summable (K_op g) ∧
    ell1Norm (K_op g) =
      ∑' x : ℕ, (if x % 2 = 1 ∧ 3 ≤ x ∧ 3 ≤ syrStep x then
        g x / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0) := by
  rcases hg with ⟨hg0, M, hM0, hgM⟩
  have hK0 : ∀ a, 0 ≤ K_op g a := (boundedNonneg_K_op ⟨hg0, M, hM0, hgM⟩).1
  let F : ℕ → ℝ := fun x =>
    if x % 2 = 1 ∧ 3 ≤ x ∧ 3 ≤ syrStep x then g x / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0
  have hF_nonneg : ∀ x : ℕ, 0 ≤ F x := fun x => by
    dsimp only [F]; split_ifs; exact div_nonneg (hg0 x) (by positivity); exact le_rfl
  have hF_summ : Summable F := by
    refine Summable.of_nonneg_of_le hF_nonneg (fun x => ?_)
      (summable_inv_mul_3x_add_1.mul_left M)
    dsimp only [F]
    split_ifs with h1 h2
    · rw [div_eq_mul_inv, mul_one_div, div_eq_mul_inv]
      have hinv0 : (0 : ℝ) ≤ ((x : ℝ) * (3 * (x : ℝ) + 1))⁻¹ := by positivity
      exact mul_le_mul_of_nonneg_right (hgM x) hinv0
    · exfalso; exact h2 ⟨h1.1, h1.2.1⟩
    · positivity
    · simp
  have hfib := tsum_fiber_sum hF_nonneg hF_summ syrStep
  have ha_eq : ∀ a : ℕ,
      (if a % 2 = 1 ∧ 3 ≤ a then |K_op g a| / (a : ℝ) else 0) =
      ∑' x : ℕ, if syrStep x = a then F x else 0 := by
    intro a
    by_cases ha : a % 2 = 1 ∧ 3 ≤ a
    · rw [ite_eq_left ha, abs_of_nonneg (hK0 a)]
      have hKpre := K_op_eq_tsum_preimages ⟨hg0, M, hM0, hgM⟩ a
      rw [hKpre.2, ← tsum_div_const]
      congr 1; ext x
      dsimp only [F]
      by_cases hx : x % 2 = 1 ∧ syrStep x = a
      · have hx3 : 3 ≤ x := syrIter_ge_three_imp_start_ge_three (n := 1) hx.1
          (by simpa [syrIter, hx.2] using ha.2)
        have hs3 : 3 ≤ syrStep x := hx.2 ▸ ha.2
        have hapos : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
        rw [ite_eq_left hx, ite_eq_left hx.2, ite_eq_left ⟨hx.1, hx3, hs3⟩]
        field_simp
      · rw [ite_eq_right hx, zero_div]
        by_cases hstep : syrStep x = a
        · have hx0 : ¬ (x % 2 = 1) := fun h => hx ⟨h, hstep⟩
          simp [hstep, hx0]
        · simp [hstep]
    · rw [ite_eq_right ha]
      have hzero : (fun x : ℕ => if syrStep x = a then F x else 0) = fun _ => 0 := by
        ext x; dsimp only [F]
        split_ifs with h1 h2
        · exfalso; exact ha ⟨h1 ▸ syrStep_odd x, h1 ▸ h2.2.2⟩
        · rfl
        · rfl
      rw [hzero, tsum_zero]
  refine ⟨?_, ?_⟩
  · unfold ell1Summable
    simp_rw [ha_eq]
    exact hfib.2.1
  · unfold ell1Norm
    simp_rw [ha_eq]
    exact hfib.2.2

/-- **Exact Closed-Form `ℓ¹(𝕆_{≥ 3}, 1/a)` Norm of `L₊₁^n (K₊₁ 1)`:**
For EVERY `n : ℕ`,
`‖L₊₁^n (K₊₁ 1)‖_{ℓ¹(𝕆_{≥ 3}, 1/a)} = ∑_{x odd, U^{n+1}(x) ≥ 3} 1 / (x (3x + 1))`. -/
theorem ell1Norm_L_op_iter_K_op_one (n : ℕ) :
    ell1Norm (L_op^[n] (K_op (fun _ => 1))) =
      ∑' x : ℕ, if x % 2 = 1 ∧ 3 ≤ syrIter (n + 1) x then
        (1 : ℝ) / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0 := by
  have hKbn := boundedNonneg_K_op boundedNonneg_const_one
  have hKsumm := (ell1Norm_K_op boundedNonneg_const_one).1
  have hiter := ell1Norm_L_op_iter n hKbn.1 hKsumm
  rw [hiter.2.2.1]
  let F : ℕ → ℝ := fun x =>
    if x % 2 = 1 ∧ 3 ≤ syrIter (n + 1) x then (1 : ℝ) / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0
  have hF_nonneg : ∀ x : ℕ, 0 ≤ F x := fun x => by dsimp only [F]; split_ifs <;> positivity
  have hF_summ : Summable F :=
    Summable.of_nonneg_of_le hF_nonneg
      (fun x => by
        dsimp only [F]
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; exact h2 ⟨h1.1, syrIter_ge_three_imp_start_ge_three h1.1 h1.2⟩
        · positivity
        · exact le_rfl)
      summable_inv_mul_3x_add_1
  have hfib := tsum_fiber_sum hF_nonneg hF_summ syrStep
  have hy_eq : ∀ y : ℕ,
      (if y % 2 = 1 ∧ 3 ≤ y ∧ 3 ≤ syrIter n y then K_op (fun _ => 1) y / (y : ℝ) else 0) =
      ∑' x : ℕ, if syrStep x = y then F x else 0 := by
    intro y
    by_cases hy : y % 2 = 1 ∧ 3 ≤ y ∧ 3 ≤ syrIter n y
    · rw [ite_eq_left hy, (K_op_eq_tsum_preimages boundedNonneg_const_one y).2, ← tsum_div_const]
      congr 1; ext x
      dsimp only [F]
      by_cases hx : x % 2 = 1 ∧ syrStep x = y
      · have hxn1 : 3 ≤ syrIter (n + 1) x := by rw [syrIter, hx.2]; exact hy.2.2
        have hypos : (y : ℝ) ≠ 0 := by exact_mod_cast (show y ≠ 0 by omega)
        rw [ite_eq_left hx, ite_eq_left hx.2, ite_eq_left ⟨hx.1, hxn1⟩]
        field_simp
      · rw [ite_eq_right hx, zero_div]
        by_cases hstep : syrStep x = y
        · have hx0 : ¬ (x % 2 = 1) := fun h => hx ⟨h, hstep⟩
          simp [hstep, hx0]
        · simp [hstep]
    · rw [ite_eq_right hy]
      have hzero : (fun x : ℕ => if syrStep x = y then F x else 0) = fun _ => 0 := by
        ext x; dsimp only [F]
        split_ifs with h1 h2
        · exfalso
          have hyodd : y % 2 = 1 := h1 ▸ syrStep_odd x
          have hyn : 3 ≤ syrIter n y := by rw [← h1]; exact h2.2
          have hy3 : 3 ≤ y := syrIter_ge_three_imp_start_ge_three hyodd hyn
          exact hy ⟨hyodd, hy3, hyn⟩
        · rfl
        · rfl
      rw [hzero, tsum_zero]
  simp_rw [hy_eq]
  exact hfib.2.2

/-- Helper: standard `Collatz.iter` halves `2^a * u` to `u` in `a` steps. -/
private theorem collatz_iter_halves (a u : ℕ) : Collatz.iter a (2 ^ a * u) = u := by
  induction a with
  | zero => simp [Collatz.iter]
  | succ a ih =>
    rw [Nat.pow_succ, Nat.mul_right_comm, Collatz.iter]
    simpa [Collatz.step] using ih

/-- Helper: `Collatz.iter` additivity. -/
private theorem collatz_iter_add (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => simpa [Nat.succ_add, Collatz.iter] using ih (Collatz.step n)

/-- Helper: stripping all factors of `2` from a positive integer `n`. -/
private theorem exists_pow2_mul_odd (n : ℕ) (hn : 0 < n) :
    ∃ a u : ℕ, u % 2 = 1 ∧ n = 2 ^ a * u := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n % 2 = 0
    · obtain ⟨a, u, hu, hdiv⟩ := ih (n / 2) (Nat.div_lt_self hn (by decide)) (by omega)
      refine ⟨a + 1, u, hu, ?_⟩
      rw [pow_succ', mul_assoc, ← hdiv]
      omega
    · exact ⟨0, n, by omega, by simp⟩

/-- Exact equivalence between frozen `Collatz.Conjecture` (`Collatz.iter`) and odd Syracuse convergence. -/
theorem collatz_conjecture_iff_syrIter :
    Collatz.Conjecture ↔ ∀ x : ℕ, x % 2 = 1 → ∃ k : ℕ, syrIter k x = 1 := by
  constructor
  · intro hC x hx
    obtain ⟨m, hm⟩ := hC x (by omega)
    induction m using Nat.strong_induction_on generalizing x with
    | ind m ih =>
      by_cases hx1 : x = 1
      · exact ⟨0, hx1⟩
      · have hstep_iter : syrStep x = Collatz.iter (syrExp x + 1) x := syrStep_eq_iter hx
        -- Show `syrExp x + 1 ≤ m` because intermediate iterates `1 ≤ j ≤ syrExp x` are all even ≥ 2.
        have hm_ge : syrExp x + 1 ≤ m := by
          by_contra hlt
          push Not at hlt
          by_cases hm0 : m = 0
          · subst hm0; simp [Collatz.iter] at hm; exact hx1 hm
          · have hm1 : 1 ≤ m := by omega
            have h1 : Collatz.iter 1 x = 2 ^ syrExp x * syrStep x := by
              rw [Collatz.iter, Collatz.iter, Collatz.step, ite_eq_right (by omega), ← syrStep_factor]
            have hrem : syrExp x = (m - 1) + (syrExp x - (m - 1)) := by omega
            have hpos_rem : 1 ≤ syrExp x - (m - 1) := by omega
            have hval : Collatz.iter m x = 2 ^ (syrExp x - (m - 1)) * syrStep x := by
              have hsplit : m = 1 + (m - 1) := by omega
              conv_lhs => rw [hsplit]
              rw [collatz_iter_add, h1]
              conv_lhs => rw [hrem, pow_add, mul_assoc]
              exact collatz_iter_halves (m - 1) (2 ^ (syrExp x - (m - 1)) * syrStep x)
            have h2ge : 2 ≤ 2 ^ (syrExp x - (m - 1)) := by
              have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hpos_rem
              simpa using this
            have hsyr1 : 1 ≤ syrStep x := by have := syrStep_odd x; omega
            rw [hm] at hval
            nlinarith
        have hrem_iter : Collatz.iter (m - (syrExp x + 1)) (syrStep x) = 1 := by
          rw [hstep_iter, ← collatz_iter_add, Nat.add_sub_of_le hm_ge, hm]
        have hlt_m : m - (syrExp x + 1) < m := by
          have := syrExp_pos hx; omega
        obtain ⟨k, hk⟩ := ih (m - (syrExp x + 1)) hlt_m (syrStep x) (syrStep_odd x) hrem_iter
        exact ⟨k + 1, by simpa [syrIter] using hk⟩
  · intro hS n hn
    obtain ⟨a, u, hu, hnu⟩ := exists_pow2_mul_odd n hn
    obtain ⟨k, hk⟩ := hS u hu
    refine ⟨a + (k + (syrPath k u).sum), ?_⟩
    rw [collatz_iter_add, hnu, collatz_iter_halves, ← syrIter_eq_iter k u hu, hk]

/-- **Main Unconditional Spectral Equivalence (`Theorem 2B`, eq. 2.8 — ZERO Tao, ZERO custom axioms!):**
Frozen `Collatz.Conjecture` holds IF AND ONLY IF the `ℓ¹(𝕆_{≥ 3}, 1/a)` norm of the Fredholm
iterates `L₊₁^n (K₊₁ 1)` decays to `0` as `n → ∞`! -/
theorem theorem_collatz_iff_fredholm_L1_decay :
    Collatz.Conjecture ↔
      Filter.Tendsto (fun n : ℕ => ell1Norm (L_op^[n] (K_op (fun _ => 1))))
        Filter.atTop (nhds 0) := by
  let u : ℕ → ℝ := fun x =>
    if x % 2 = 1 ∧ 3 ≤ x then (1 : ℝ) / ((x : ℝ) * (3 * (x : ℝ) + 1)) else 0
  have hu_nonneg : ∀ x : ℕ, 0 ≤ u x := fun x => by dsimp only [u]; split_ifs <;> positivity
  have hu_summ : Summable u := summable_inv_mul_3x_add_1
  have hnorm_eq : ∀ n : ℕ,
      ell1Norm (L_op^[n] (K_op (fun _ => 1))) =
        ∑' x : ℕ, if 3 ≤ syrIter (n + 1) x then u x else 0 := by
    intro n
    rw [ell1Norm_L_op_iter_K_op_one n]
    congr 1; ext x; dsimp only [u]
    by_cases hx : x % 2 = 1 ∧ 3 ≤ syrIter (n + 1) x
    · have hx3 : 3 ≤ x := syrIter_ge_three_imp_start_ge_three hx.1 hx.2
      simp [hx, hx3]
    · rw [ite_eq_right hx]
      by_cases h3 : 3 ≤ syrIter (n + 1) x
      · have hx0 : ¬ (x % 2 = 1) := fun h => hx ⟨h, h3⟩
        simp [h3, hx0]
      · simp [h3]
  rw [collatz_conjecture_iff_syrIter]
  constructor
  · intro hS
    rw [Metric.tendsto_atTop]
    intro ε hε
    -- Use `HasSum.tendsto_sum_nat` to pick `M` such that the tail of `u` beyond `Finset.range M` is `< ε`.
    have hlim : Filter.Tendsto (fun M : ℕ => ∑ x ∈ Finset.range M, u x) Filter.atTop (nhds (∑' x : ℕ, u x)) :=
      hu_summ.hasSum.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨M, hM⟩ := hlim ε hε
    have htail_lt : (∑' x : ℕ, u x) - ∑ x ∈ Finset.range M, u x < ε := by
      have hdist := hM M (le_refl M)
      rw [Real.dist_eq, abs_lt] at hdist
      linarith
    -- For every odd `x < M`, pick its Syracuse stopping time `k_x` with `syrIter k_x x = 1`.
    let stopTime : ℕ → ℕ := fun x =>
      if hx : x % 2 = 1 then Classical.choose (hS x hx) else 0
    let N₀ : ℕ := (Finset.range M).sup stopTime
    refine ⟨N₀, fun n hn => ?_⟩
    rw [hnorm_eq n, Real.dist_eq, sub_zero]
    have hnonneg_n : 0 ≤ ∑' x : ℕ, if 3 ≤ syrIter (n + 1) x then u x else 0 :=
      tsum_nonneg (fun x => by split_ifs; exact hu_nonneg x; exact le_rfl)
    rw [abs_of_nonneg hnonneg_n]
    have hle_tail : (∑' x : ℕ, if 3 ≤ syrIter (n + 1) x then u x else 0) ≤
        ∑' x : ℕ, if x ∈ Finset.range M then 0 else u x := by
      have hs1 : Summable (fun x : ℕ => if 3 ≤ syrIter (n + 1) x then u x else 0) :=
        Summable.of_nonneg_of_le
          (fun x => by split_ifs; exact hu_nonneg x; exact le_rfl)
          (fun x => by split_ifs; exact le_rfl; exact hu_nonneg x)
          hu_summ
      have hs2 : Summable (fun x : ℕ => if x ∈ Finset.range M then 0 else u x) :=
        Summable.of_nonneg_of_le
          (fun x => by split_ifs; exact le_rfl; exact hu_nonneg x)
          (fun x => by split_ifs; exact hu_nonneg x; exact le_rfl)
          hu_summ
      refine Summable.tsum_le_tsum (fun x => ?_) hs1 hs2
      by_cases hxM : x ∈ Finset.range M
      · rw [ite_eq_left hxM]
        by_cases hxodd : x % 2 = 1
        · have hk_le : stopTime x ≤ N₀ := Finset.le_sup hxM
          have hstop : syrIter (stopTime x) x = 1 := by
            dsimp only [stopTime]; rw [dite_eq_left hxodd]; exact Classical.choose_spec (hS x hxodd)
          have hreach1 : syrIter (n + 1) x = 1 := by
            have hle : stopTime x ≤ n + 1 := by omega
            rw [← Nat.add_sub_of_le hle, syrIter_add, hstop, syrIter_one]
          have hns3 : ¬ (3 ≤ syrIter (n + 1) x) := by rw [hreach1]; decide
          rw [ite_eq_right hns3]
        · have hu0 : u x = 0 := by dsimp only [u]; simp [hxodd]
          split_ifs <;> linarith
      · rw [ite_eq_right hxM]
        split_ifs
        · exact le_rfl
        · exact hu_nonneg x
    have htail_eq : (∑' x : ℕ, if x ∈ Finset.range M then 0 else u x) =
        (∑' x : ℕ, u x) - ∑ x ∈ Finset.range M, u x := by
      have hs_in : Summable (fun x : ℕ => if x ∈ Finset.range M then u x else 0) :=
        summable_of_ne_finset_zero (s := Finset.range M) (fun x hx => by simp [hx])
      have hs_out : Summable (fun x : ℕ => if x ∈ Finset.range M then 0 else u x) :=
        Summable.of_nonneg_of_le
          (fun x => by split_ifs; exact le_rfl; exact hu_nonneg x)
          (fun x => by split_ifs; exact hu_nonneg x; exact le_rfl)
          hu_summ
      have hadd : (∑' x : ℕ, u x) =
          (∑' x : ℕ, if x ∈ Finset.range M then u x else 0) +
          (∑' x : ℕ, if x ∈ Finset.range M then 0 else u x) := by
        rw [← Summable.tsum_add hs_in hs_out]
        congr 1; ext x; split_ifs <;> ring
      have hfin : (∑' x : ℕ, if x ∈ Finset.range M then u x else 0) = ∑ x ∈ Finset.range M, u x := by
        rw [tsum_eq_sum (s := Finset.range M) (fun x hx => by simp [hx])]
        exact Finset.sum_congr rfl (fun x hx => by simp [hx])
      linarith
    linarith
  · intro htend
    by_contra hnot
    push Not at hnot
    obtain ⟨x₀, hx₀odd, hnever⟩ := hnot
    have hge3 : ∀ k : ℕ, 3 ≤ syrIter k x₀ := by
      intro k
      have hodd := syrIter_odd k x₀ hx₀odd
      have hne1 := hnever k
      omega
    have hx₀3 : 3 ≤ x₀ := hge3 0
    have hu₀_pos : 0 < u x₀ := by
      dsimp only [u]
      rw [ite_eq_left ⟨hx₀odd, hx₀3⟩]
      have : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast (show 1 ≤ x₀ by omega)
      positivity
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend (u x₀) hu₀_pos
    have hdist := hN N (le_refl N)
    rw [hnorm_eq N, Real.dist_eq, sub_zero] at hdist
    have hsN : Summable (fun x : ℕ => if 3 ≤ syrIter (N + 1) x then u x else 0) :=
      Summable.of_nonneg_of_le
        (fun x => by split_ifs; exact hu_nonneg x; exact le_rfl)
        (fun x => by split_ifs; exact le_rfl; exact hu_nonneg x)
        hu_summ
    have hge_u0 : u x₀ ≤ ∑' x : ℕ, if 3 ≤ syrIter (N + 1) x then u x else 0 := by
      have hle := hsN.le_tsum x₀ (fun x _ => by split_ifs; exact hu_nonneg x; exact le_rfl)
      rwa [ite_eq_left (hge3 (N + 1))] at hle
    have hnonneg : 0 ≤ ∑' x : ℕ, if 3 ≤ syrIter (N + 1) x then u x else 0 :=
      le_trans (le_of_lt hu₀_pos) hge_u0
    rw [abs_of_nonneg hnonneg] at hdist
    linarith

end Collatz.Wave245.FredholmCollatzEquivalence

