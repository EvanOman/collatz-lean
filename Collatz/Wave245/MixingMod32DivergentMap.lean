import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Wave 245 Module 1: First-Ever Kernel-Verified Mixing `50/50` `m₂`-Preserving
# `5x + 1`-Iso-Lyapunov Universally Divergent Map `T_mix_32` and Sharp `P_min(5) = 32` Ceiling

Target path: `Collatz/Wave245/MixingMod32DivergentMap.lean`.

This completely self-contained, zero-hypothesis, zero-custom-axiom module formalizes:
1. The explicit mod-`32` piecewise-affine map `T_mix_32 : ℕ → ℕ` with exact `50/50`
   multiplier multiset `{1/2, 5/2}` (average Lyapunov exponent `+ (1/2) ln(5/4)`), exact
   integer division, and invariance of `ℕ_{≥ 1}` (`T_mix_32_well_defined`, `T_mix_32_pos`).
2. Exact `100%` `2`-adic Haar measure preservation (`T_mix_32_two_to_one_mod_pow2` for all
   `k ≥ 4`, and `T_mix_32_preserves_m2` for every cylinder level `k ≥ 1`).
3. Strong connectivity and topological mixing on `Fin 32` with exact sharp primitivity
   exponent `30 = 32 - 2` (`T_mix_32_topologically_mixing`, `T_mix_32_not_mixing_29`, and
   `T_mix_32_cylinder_mixing`).
4. Universal exponential divergence of EVERY positive integer via an exact `16`-pair
   integer Karp potential (`T_mix_32_pow15_growth`,
   `T_mix_32_universal_exponential_divergence`, and `T_mix_32_tendsto_atTop`).
5. The exact universal mod-`2^M` mixing `50/50` Banach ceiling
   `α_Banach ≤ (2^{M-2} - 1) / (2^{M-1} - 1)` via balanced digraph cycle decomposition and
   Pair-Surgery cycle-splitting (`theorem_mod2M_mixing_50_50_banach_ceiling`), establishing
   that NO mixing `50/50` mod-`4`, mod-`8`, or mod-`16` map can have positive Banach minimum
   Lyapunov exponent for `q = 5`, so `P_min(5) = 32` is sharp
   (`corollary_mod4_8_16_no_positive_banach_lyapunov_q5`, `T_mix_32_every_cycle_positive_lyapunov`).

Fully kernel-verified with standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
Zero unproved gaps, zero custom axioms, zero unchecked native evaluators.
-/

namespace Collatz.Wave245.MixingMod32DivergentMap

open scoped BigOperators
open Classical

/-! ## Section 1: Explicit Definition of `T_mix_32` and Exact Well-Definedness -/

/-- Exact `50/50` multiplier table on `Fin 32`: `5` on even classes, `1` on odd classes. -/
def a32 (r : Fin 32) : ℕ :=
  if r.val % 2 = 0 then 5 else 1

/-- Exact `2`-to-`1` pair transition map `τ : Fin 32 → Fin 16` swapping only `29` and `30`. -/
def tau32 (r : Fin 32) : Fin 16 :=
  if r.val = 29 then ⟨15, by decide⟩
  else if r.val = 30 then ⟨14, by decide⟩
  else ⟨(r.val + 1) % 16, Nat.mod_lt _ (by decide)⟩

/-- Exact offset table `b_r = (2 * τ(r) - a_r * r) mod 32 ∈ [0, 31]`.
Since `a_r * r ≤ 5 * 31 = 155 < 160 = 5 * 32`, `160 + 2 * τ(r) - a_r * r` never underflows. -/
def b32 (r : Fin 32) : ℕ :=
  (160 + 2 * (tau32 r).val - a32 r * r.val) % 32

/-- Explicit mixing `50/50` `m₂`-preserving `5x + 1`-iso-Lyapunov map `T_{mix, 32}^{(5)}`. -/
def T_mix_32 (x : ℕ) : ℕ :=
  let r : Fin 32 := ⟨x % 32, Nat.mod_lt x (by decide)⟩
  (a32 r * x + b32 r) / 2

/-- Certified `32`-entry offset table `b_0, …, b_{31}`. -/
theorem T_mix_32_b32_table :
    (List.finRange 32).map b32 =
      [2, 3, 28, 5, 22, 7, 16, 9, 10, 11, 4, 13, 30, 15, 24, 17,
       18, 19, 12, 21, 6, 23, 0, 25, 26, 27, 20, 29, 14, 1, 6, 1] := by
  decide

private theorem a32_mul_r_add_b32_mod32 (r : Fin 32) :
    (a32 r * r.val + b32 r) % 32 = 2 * (tau32 r).val := by
  revert r
  decide

private theorem b32_pos_of_odd (r : Fin 32) (h : a32 r = 1) : 1 ≤ b32 r := by
  revert r h
  decide

theorem a32_odd (r : Fin 32) : a32 r % 2 = 1 := by
  unfold a32
  split_ifs <;> decide

theorem a32_contract_card :
    (Finset.univ.filter (fun r : Fin 32 => a32 r = 1)).card = 16 := by
  decide

theorem a32_expand_card :
    (Finset.univ.filter (fun r : Fin 32 => a32 r = 5)).card = 16 := by
  decide

theorem T_mix_32_exact_div (x : ℕ) :
    2 * T_mix_32 x =
      a32 ⟨x % 32, Nat.mod_lt x (by decide)⟩ * x + b32 ⟨x % 32, Nat.mod_lt x (by decide)⟩ := by
  set r : Fin 32 := ⟨x % 32, Nat.mod_lt x (by decide)⟩
  have hmod : (a32 r * x + b32 r) % 32 = 2 * (tau32 r).val := by
    have hx : x = 32 * (x / 32) + r.val := (Nat.div_add_mod x 32).symm
    have heq : a32 r * x + b32 r = 32 * (a32 r * (x / 32)) + (a32 r * r.val + b32 r) := by
      conv_lhs => rw [hx]
      ring
    rw [heq, Nat.mul_add_mod, a32_mul_r_add_b32_mod32]
  have heven : (a32 r * x + b32 r) % 2 = 0 := by
    have h1 : (a32 r * x + b32 r) % 2 = ((a32 r * x + b32 r) % 32) % 2 := by omega
    rw [h1, hmod]
    omega
  unfold T_mix_32
  change 2 * ((a32 r * x + b32 r) / 2) = a32 r * x + b32 r
  omega

theorem T_mix_32_mod16 (x : ℕ) :
    T_mix_32 x % 16 = (tau32 ⟨x % 32, Nat.mod_lt x (by decide)⟩).val := by
  set r : Fin 32 := ⟨x % 32, Nat.mod_lt x (by decide)⟩
  have hdiv : 2 * T_mix_32 x = a32 r * x + b32 r := T_mix_32_exact_div x
  have hmod : (a32 r * x + b32 r) % 32 = 2 * (tau32 r).val := by
    have hx : x = 32 * (x / 32) + r.val := (Nat.div_add_mod x 32).symm
    have heq : a32 r * x + b32 r = 32 * (a32 r * (x / 32)) + (a32 r * r.val + b32 r) := by
      conv_lhs => rw [hx]
      ring
    rw [heq, Nat.mul_add_mod, a32_mul_r_add_b32_mod32]
  have htau : (tau32 r).val < 16 := (tau32 r).isLt
  omega

/-- Complete well-definedness of `T_mix_32`: exact `50/50` split (`16` slope-`1/2` classes and
`16` slope-`5/2` classes), exact division by `2` with zero remainder, and exact mod-`16` law. -/
theorem T_mix_32_well_defined :
    (Finset.univ.filter (fun r : Fin 32 => a32 r = 1)).card = 16 ∧
    (Finset.univ.filter (fun r : Fin 32 => a32 r = 5)).card = 16 ∧
    (∀ r : Fin 32, a32 r = 1 ∨ a32 r = 5) ∧
    (∀ x : ℕ, 2 * T_mix_32 x =
      a32 ⟨x % 32, Nat.mod_lt x (by decide)⟩ * x + b32 ⟨x % 32, Nat.mod_lt x (by decide)⟩) ∧
    (∀ x : ℕ, T_mix_32 x % 16 = (tau32 ⟨x % 32, Nat.mod_lt x (by decide)⟩).val) := by
  refine ⟨a32_contract_card, a32_expand_card, ?_, T_mix_32_exact_div, T_mix_32_mod16⟩
  intro r
  unfold a32
  split_ifs
  · right; rfl
  · left; rfl

/-- `T_mix_32` maps `ℕ_{≥ 1}` strictly into `ℕ_{≥ 1}`. -/
theorem T_mix_32_pos (x : ℕ) (hx : 1 ≤ x) : 1 ≤ T_mix_32 x := by
  set r : Fin 32 := ⟨x % 32, Nat.mod_lt x (by decide)⟩
  have hdiv : 2 * T_mix_32 x = a32 r * x + b32 r := T_mix_32_exact_div x
  by_cases ha : a32 r = 1
  · have hb : 1 ≤ b32 r := b32_pos_of_odd r ha
    rw [ha, one_mul] at hdiv
    omega
  · have ha5 : a32 r = 5 := by
      unfold a32 at ha ⊢
      split_ifs at ha ⊢ <;> omega
    rw [ha5] at hdiv
    omega

theorem T_mix_32_shift_32 (x m : ℕ) :
    T_mix_32 (x + 32 * m) = T_mix_32 x + 16 * a32 ⟨x % 32, Nat.mod_lt x (by decide)⟩ * m := by
  set r : Fin 32 := ⟨x % 32, Nat.mod_lt x (by decide)⟩
  have hmod : (x + 32 * m) % 32 = x % 32 := by omega
  have h1 := T_mix_32_exact_div (x + 32 * m)
  have h2 : 2 * T_mix_32 x = a32 r * x + b32 r := T_mix_32_exact_div x
  have hr : (⟨(x + 32 * m) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = r := Fin.ext hmod
  rw [hr] at h1
  have hexp : a32 r * (x + 32 * m) + b32 r = (a32 r * x + b32 r) + 2 * (16 * a32 r * m) := by ring
  omega

/-! ## Section 2: Exact `100%` `2`-Adic Haar Measure Preservation (`m₂`) -/

theorem tau32_two_to_one (y : Fin 16) :
    (Finset.univ.filter (fun r : Fin 32 => tau32 r = y)).card = 2 := by
  revert y
  decide

private theorem add_odd_mul_bijective (t a s : ℕ) (ha : a % 2 = 1) :
    Function.Bijective (fun m : Fin (2 ^ s) =>
      (⟨(t + a * m.val) % 2 ^ s, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ s))) := by
  rw [Finite.injective_iff_bijective.symm]
  intro m₁ m₂ h
  have hval : (t + a * m₁.val) % 2 ^ s = (t + a * m₂.val) % 2 ^ s := congrArg Fin.val h
  have hcop : Nat.Coprime a (2 ^ s) := by
    have h2 : Nat.Coprime a 2 := by
      rw [Nat.coprime_comm]
      exact Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by omega)
    exact h2.pow_right s
  have hmod : a * m₁.val ≡ a * m₂.val [MOD 2 ^ s] :=
    Nat.ModEq.add_left_cancel' t hval
  have hm : m₁.val ≡ m₂.val [MOD 2 ^ s] :=
    Nat.ModEq.cancel_left_of_coprime hcop.symm hmod
  exact Fin.ext (by
    rw [Nat.ModEq, Nat.mod_eq_of_lt m₁.isLt, Nat.mod_eq_of_lt m₂.isLt] at hm
    exact hm)

/-- Exact `2`-to-`1` cylinder map on `Fin (2^(k+1)) → Fin (2^k)` for every `k ≥ 4`:
`T_mix_32` descends cleanly to `ℤ / 2^(k+1)ℤ → ℤ / 2^k ℤ` with every fiber of size `2`. -/
theorem T_mix_32_two_to_one_mod_pow2 (k : ℕ) (hk : 4 ≤ k) :
    (∀ x : ℕ, T_mix_32 (x + 2 ^ (k + 1)) % 2 ^ k = T_mix_32 x % 2 ^ k) ∧
    (∀ y : Fin (2 ^ k),
      (Finset.univ.filter (fun x : Fin (2 ^ (k + 1)) => T_mix_32 x.val % 2 ^ k = y.val)).card = 2) := by
  set s := k - 4
  have hks : k = 4 + s := by omega
  have hpowk : 2 ^ k = 16 * 2 ^ s := by
    rw [hks, pow_add]; norm_num
  have hpowk1 : 2 ^ (k + 1) = 32 * 2 ^ s := by
    rw [pow_succ, hpowk]; ring
  constructor
  · intro x
    rw [hpowk1, T_mix_32_shift_32]
    have hmul : 16 * a32 ⟨x % 32, Nat.mod_lt x (by decide)⟩ * 2 ^ s =
        2 ^ k * a32 ⟨x % 32, Nat.mod_lt x (by decide)⟩ := by
      rw [hpowk]; ring
    rw [hmul, Nat.add_mul_mod_self_left]
  · intro y
    let e : Fin 32 × Fin (2 ^ s) ≃ Fin (2 ^ (k + 1)) :=
      { toFun := fun p => ⟨p.1.val + 32 * p.2.val, by
          have h1 := p.1.isLt
          have h2 := p.2.isLt
          calc p.1.val + 32 * p.2.val < 32 + 32 * p.2.val := by omega
            _ = 32 * (p.2.val + 1) := by ring
            _ ≤ 32 * 2 ^ s := Nat.mul_le_mul_left 32 h2
            _ = 2 ^ (k + 1) := hpowk1.symm⟩
        invFun := fun x =>
          (⟨x.val % 32, Nat.mod_lt _ (by decide)⟩,
           ⟨x.val / 32, Nat.div_lt_of_lt_mul (hpowk1 ▸ x.isLt)⟩)
        left_inv := fun ⟨r, m⟩ => by
          ext
          · dsimp only; have hr := r.isLt; omega
          · dsimp only; have hr := r.isLt; omega
        right_inv := fun x => by
          ext
          dsimp only
          have := Nat.mod_add_div x.val 32
          omega }
    have hcard_eq :
        (Finset.univ.filter (fun x : Fin (2 ^ (k + 1)) => T_mix_32 x.val % 2 ^ k = y.val)).card =
        (Finset.univ.filter (fun p : Fin 32 × Fin (2 ^ s) =>
          T_mix_32 (e p).val % 2 ^ k = y.val)).card := by
      refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        simpa [e.apply_symm_apply] using hx
      · intro x₁ _ x₂ _ h
        exact e.symm.injective h
      · intro p hp
        refine ⟨e p, ?_, e.symm_apply_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
    rw [hcard_eq]
    set y16 : Fin 16 := ⟨y.val % 16, Nat.mod_lt _ (by decide)⟩
    set yq : Fin (2 ^ s) := ⟨y.val / 16, Nat.div_lt_of_lt_mul (hpowk ▸ y.isLt)⟩
    have hy_decomp : y.val = y16.val + 16 * yq.val := by
      dsimp only [y16, yq]
      have := Nat.mod_add_div y.val 16
      omega
    have hpred_iff : ∀ p : Fin 32 × Fin (2 ^ s),
        T_mix_32 (e p).val % 2 ^ k = y.val ↔
          tau32 p.1 = y16 ∧
          ((T_mix_32 p.1.val / 16 + a32 p.1 * p.2.val) % 2 ^ s = yq.val) := by
      intro ⟨r, m⟩
      have heval : (e (r, m)).val = r.val + 32 * m.val := rfl
      have hrmod : r.val % 32 = r.val := Nat.mod_eq_of_lt r.isLt
      have hshift : T_mix_32 (r.val + 32 * m.val) = T_mix_32 r.val + 16 * a32 r * m.val := by
        have hs := T_mix_32_shift_32 r.val m.val
        have hfin : (⟨r.val % 32, Nat.mod_lt r.val (by decide)⟩ : Fin 32) = r := Fin.ext hrmod
        rw [hfin] at hs
        exact hs
      have hTr_mod16 : T_mix_32 r.val % 16 = (tau32 r).val := by
        have hm := T_mix_32_mod16 r.val
        have hfin : (⟨r.val % 32, Nat.mod_lt r.val (by decide)⟩ : Fin 32) = r := Fin.ext hrmod
        rw [hfin] at hm
        exact hm
      have hTr_decomp : T_mix_32 r.val = (tau32 r).val + 16 * (T_mix_32 r.val / 16) := by
        have := Nat.mod_add_div (T_mix_32 r.val) 16
        omega
      have hfull : T_mix_32 (e (r, m)).val =
          (tau32 r).val + 16 * (T_mix_32 r.val / 16 + a32 r * m.val) := by
        linarith [congrArg T_mix_32 heval, hshift, hTr_decomp]
      have hmod16_div : ∀ a b : ℕ, a < 16 →
          (a + 16 * b) % (16 * 2 ^ s) = a + 16 * (b % 2 ^ s) := by
        intro a b ha
        have h1 : (a + 16 * b) = a + 16 * (b % 2 ^ s) + (16 * 2 ^ s) * (b / 2 ^ s) := by
          have hb := Nat.mod_add_div b (2 ^ s)
          nlinarith
        have hlt : a + 16 * (b % 2 ^ s) < 16 * 2 ^ s := by
          have hb := Nat.mod_lt b (by positivity : 0 < 2 ^ s)
          omega
        conv_lhs => rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      have hmod_lhs : T_mix_32 (e (r, m)).val % 2 ^ k =
          (tau32 r).val + 16 * ((T_mix_32 r.val / 16 + a32 r * m.val) % 2 ^ s) := by
        rw [hfull]
        calc ((tau32 r).val + 16 * (T_mix_32 r.val / 16 + a32 r * m.val)) % 2 ^ k
            = ((tau32 r).val + 16 * (T_mix_32 r.val / 16 + a32 r * m.val)) % (16 * 2 ^ s) := by
                rw [hpowk]
          _ = (tau32 r).val + 16 * ((T_mix_32 r.val / 16 + a32 r * m.val) % 2 ^ s) :=
                hmod16_div _ _ (tau32 r).isLt
      rw [hmod_lhs, hy_decomp]
      constructor
      · intro heq
        have h1 : (tau32 r).val = y16.val := by
          have hlt1 := (tau32 r).isLt
          have hlt2 := y16.isLt
          omega
        have h2 : (T_mix_32 r.val / 16 + a32 r * m.val) % 2 ^ s = yq.val := by omega
        exact ⟨Fin.ext h1, h2⟩
      · rintro ⟨h1, h2⟩
        dsimp only at h1 h2
        rw [h1, h2]
    have hbij_fib :
        (Finset.univ.filter (fun p : Fin 32 × Fin (2 ^ s) =>
          T_mix_32 (e p).val % 2 ^ k = y.val)).card =
        (Finset.univ.filter (fun r : Fin 32 => tau32 r = y16)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ((hpred_iff p).mp hp).1
      · intro p₁ hp₁ p₂ hp₂ hfst
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        have h1 := ((hpred_iff p₁).mp hp₁).2
        have h2 := ((hpred_iff p₂).mp hp₂).2
        rcases p₁ with ⟨r₁, m₁⟩
        rcases p₂ with ⟨r₂, m₂⟩
        dsimp only at hfst h1 h2
        subst hfst
        have hinj := (add_odd_mul_bijective (T_mix_32 r₁.val / 16) (a32 r₁) s (a32_odd r₁)).1
        have hm : m₁ = m₂ := hinj (Fin.ext (by dsimp only; omega))
        rw [hm]
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        have hsurj := (add_odd_mul_bijective (T_mix_32 r.val / 16) (a32 r) s (a32_odd r)).2
        obtain ⟨m, hm⟩ := hsurj yq
        refine ⟨(r, m), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hpred_iff (r, m)).mpr ⟨hr, congrArg Fin.val hm⟩
    rw [hbij_fib, tau32_two_to_one y16]

/-- Exact `100%` `2`-adic Haar measure preservation on ALL cylinders `y + 2^k ℤ₂` (`k ≥ 1`):
at every refinement level `N ≥ max (k + 1) 5`, `T_mix_32` is periodic mod `2^N → mod 2^k` and
the preimage of `y mod 2^k` inside `Fin (2^N)` has exact cardinality `2^(N - k)`
(i.e. exact Haar measure `2^(N - k) / 2^N = 2^(-k)`). -/
theorem T_mix_32_preserves_m2 (k N : ℕ) (_hk : 1 ≤ k) (hNk : k + 1 ≤ N) (hN5 : 5 ≤ N) :
    (∀ x : ℕ, T_mix_32 (x + 2 ^ N) % 2 ^ k = T_mix_32 x % 2 ^ k) ∧
    (∀ y : Fin (2 ^ k),
      (Finset.univ.filter (fun x : Fin (2 ^ N) => T_mix_32 x.val % 2 ^ k = y.val)).card =
        2 ^ (N - k)) := by
  set K := N - 1
  have hK4 : 4 ≤ K := by omega
  have hKN : K + 1 = N := by omega
  have hkK : k ≤ K := by omega
  have hdivkK : 2 ^ k ∣ 2 ^ K := Nat.pow_dvd_pow 2 hkK
  have htwo := T_mix_32_two_to_one_mod_pow2 K hK4
  rw [hKN] at htwo
  constructor
  · intro x
    have h1 := htwo.1 x
    have hmod : ∀ a b : ℕ, a % 2 ^ K = b % 2 ^ K → a % 2 ^ k = b % 2 ^ k := by
      intro a b hab
      rw [← Nat.mod_mod_of_dvd a hdivkK, hab, Nat.mod_mod_of_dvd b hdivkK]
    exact hmod _ _ h1
  · intro y
    let S : Finset (Fin (2 ^ K)) :=
      Finset.univ.filter (fun z : Fin (2 ^ K) => z.val % 2 ^ k = y.val)
    have hpart :
        (Finset.univ.filter (fun x : Fin (2 ^ N) => T_mix_32 x.val % 2 ^ k = y.val)) =
        S.biUnion (fun z =>
          Finset.univ.filter (fun x : Fin (2 ^ N) => T_mix_32 x.val % 2 ^ K = z.val)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S]
      constructor
      · intro hx
        refine ⟨⟨T_mix_32 x.val % 2 ^ K, Nat.mod_lt _ (by positivity)⟩, ?_, rfl⟩
        rw [Nat.mod_mod_of_dvd _ hdivkK]
        exact hx
      · rintro ⟨z, hz, hxz⟩
        rw [← Nat.mod_mod_of_dvd _ hdivkK, hxz]
        exact hz
    have hdisj : Set.PairwiseDisjoint (S : Set (Fin (2 ^ K)))
        (fun z => Finset.univ.filter (fun x : Fin (2 ^ N) => T_mix_32 x.val % 2 ^ K = z.val)) := by
      intro z₁ _ z₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_filter]
      intro x _ h1 h2
      exact hne (Fin.ext (by omega))
    rw [hpart, Finset.card_biUnion hdisj]
    have hsum : ∑ z ∈ S,
        (Finset.univ.filter (fun x : Fin (2 ^ N) => T_mix_32 x.val % 2 ^ K = z.val)).card =
        ∑ _z ∈ S, 2 :=
      Finset.sum_congr rfl (fun z _ => htwo.2 z)
    rw [hsum, Finset.sum_const, smul_eq_mul]
    have hScard : S.card = 2 ^ (K - k) := by
      have hpowK : 2 ^ K = 2 ^ k * 2 ^ (K - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkK]
      have hbij : S.card = (Finset.univ : Finset (Fin (2 ^ (K - k)))).card := by
        refine Finset.card_bij (fun z _ =>
            ⟨z.val / 2 ^ k, Nat.div_lt_of_lt_mul (hpowK ▸ z.isLt)⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro z₁ hz₁ z₂ hz₂ hdiv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hz₁ hz₂
          have hd : z₁.val / 2 ^ k = z₂.val / 2 ^ k := congrArg Fin.val hdiv
          have h1 := Nat.mod_add_div z₁.val (2 ^ k)
          have h2 := Nat.mod_add_div z₂.val (2 ^ k)
          exact Fin.ext (by linarith [h1, h2, hz₁, hz₂, congrArg (2 ^ k * ·) hd])
        · intro q _
          refine ⟨⟨y.val + 2 ^ k * q.val, by
              have hy := y.isLt
              have hq := q.isLt
              calc y.val + 2 ^ k * q.val < 2 ^ k + 2 ^ k * q.val := by omega
                _ = 2 ^ k * (q.val + 1) := by ring
                _ ≤ 2 ^ k * 2 ^ (K - k) := Nat.mul_le_mul_left _ hq
                _ = 2 ^ K := hpowK.symm⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.isLt]
          · ext
            dsimp only
            rw [Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ k),
              Nat.div_eq_of_lt y.isLt, zero_add]
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    rw [hScard]
    have hNk' : N - k = (K - k) + 1 := by omega
    rw [hNk', pow_succ]

/-! ## Section 3: Strong Connectivity & Exact Topological Mixing (`Mixing Exponent = 30`) -/

/-- Exact transition digraph on `Fin 32`: `u → v` iff `v mod 16 = τ(u)`. -/
def Edge32 (u v : Fin 32) : Prop :=
  v.val % 16 = (tau32 u).val

/-- `Edge32` coincides exactly with the two mod-`32` images of the mod-`64` lifts `u` and `u + 32`. -/
theorem Edge32_iff_lifts (u v : Fin 32) :
    Edge32 u v ↔ v.val = T_mix_32 u.val % 32 ∨ v.val = T_mix_32 (u.val + 32) % 32 := by
  have hshift : T_mix_32 (u.val + 32) = T_mix_32 u.val + 16 * a32 u := by
    have hs := T_mix_32_shift_32 u.val 1
    have hfin : (⟨u.val % 32, Nat.mod_lt u.val (by decide)⟩ : Fin 32) = u :=
      Fin.ext (Nat.mod_eq_of_lt u.isLt)
    rw [hfin] at hs
    simpa using hs
  have hmod16 : T_mix_32 u.val % 16 = (tau32 u).val := by
    have hm := T_mix_32_mod16 u.val
    have hfin : (⟨u.val % 32, Nat.mod_lt u.val (by decide)⟩ : Fin 32) = u :=
      Fin.ext (Nat.mod_eq_of_lt u.isLt)
    rw [hfin] at hm
    exact hm
  have hodd : a32 u % 2 = 1 := a32_odd u
  have h32_pair : (T_mix_32 u.val + 16 * a32 u) % 32 = (T_mix_32 u.val % 32 + 16) % 32 := by
    have ha : 16 * a32 u % 32 = 16 := by omega
    omega
  rw [hshift, h32_pair]
  unfold Edge32
  have hv := v.isLt
  have htau := (tau32 u).isLt
  omega

/-- Exact `n`-step reachability in a directed graph `(V, Adj)`. -/
def ReachableIn {V : Type*} (Adj : V → V → Prop) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | n + 1, u, v => ∃ w, Adj u w ∧ ReachableIn Adj n w v

theorem ReachableIn.trans {V : Type*} {Adj : V → V → Prop} {m n : ℕ} {u v w : V}
    (h1 : ReachableIn Adj m u v) (h2 : ReachableIn Adj n v w) :
    ReachableIn Adj (m + n) u w := by
  induction m generalizing u with
  | zero =>
    rw [zero_add]
    exact h1 ▸ h2
  | succ m ih =>
    rcases h1 with ⟨z, huz, hzv⟩
    rw [Nat.succ_add]
    exact ⟨z, huz, ih hzv⟩

/-- Pair-level transition relation on `Fin 16`: `p → q` iff some lift of `p` maps to `q`. -/
private def PairEdge16 (p q : Fin 16) : Prop :=
  (q.val = (p.val + 1) % 16) ∨ (p.val = 13 ∧ q.val = 15) ∨ (p.val = 14 ∧ q.val = 14)

private theorem pairEdge16_lift (p q : Fin 16) (h : PairEdge16 p q) :
    ∃ u : Fin 32, u.val % 16 = p.val ∧ tau32 u = q := by
  rcases h with hcyc | ⟨hp, hq⟩ | ⟨hp, hq⟩
  · refine ⟨⟨p.val, by omega⟩, by simp [Nat.mod_eq_of_lt p.isLt], ?_⟩
    unfold tau32
    have hlt : p.val < 16 := p.isLt
    have h29 : p.val ≠ 29 := by omega
    have h30 : p.val ≠ 30 := by omega
    simp only [h29, h30, ↓reduceIte]
    exact Fin.ext hcyc.symm
  · refine ⟨⟨29, by decide⟩, by dsimp only; omega, ?_⟩
    exact Fin.ext (by simp [tau32, hq])
  · refine ⟨⟨30, by decide⟩, by dsimp only; omega, ?_⟩
    exact Fin.ext (by simp [tau32, hq])

private theorem pairEdge16_of_edge32 (u v : Fin 32) (h : Edge32 u v) :
    PairEdge16 ⟨u.val % 16, Nat.mod_lt _ (by decide)⟩ ⟨v.val % 16, Nat.mod_lt _ (by decide)⟩ := by
  unfold Edge32 at h
  unfold PairEdge16
  dsimp only
  rw [h]
  unfold tau32
  split_ifs with h29 h30
  · right; left; dsimp only; omega
  · right; right; dsimp only; omega
  · left
    dsimp only
    omega

private theorem reachable_edge32_of_pair (n : ℕ) (p : Fin 16) (v : Fin 32)
    (h : ReachableIn PairEdge16 n p ⟨v.val % 16, Nat.mod_lt _ (by decide)⟩) :
    ∀ u : Fin 32, tau32 u = p → ReachableIn Edge32 (n + 1) u v := by
  induction n generalizing p with
  | zero =>
    intro u hu
    have hv : p = ⟨v.val % 16, Nat.mod_lt _ (by decide)⟩ := h
    refine ⟨v, ?_, rfl⟩
    unfold Edge32
    rw [hu, hv]
  | succ n ih =>
    intro u hu
    rcases h with ⟨q, hpq, hqv⟩
    obtain ⟨w, hwp, hwq⟩ := pairEdge16_lift p q hpq
    refine ⟨w, ?_, ih q hqv w hwq⟩
    unfold Edge32
    rw [hwp, hu]

private theorem pairEdge16_cycle_reach (p : Fin 16) (d : ℕ) :
    ReachableIn PairEdge16 d p ⟨(p.val + d) % 16, Nat.mod_lt _ (by decide)⟩ := by
  induction d with
  | zero =>
    exact Fin.ext (by simp [Nat.mod_eq_of_lt p.isLt])
  | succ d ih =>
    have hstep : PairEdge16 ⟨(p.val + d) % 16, Nat.mod_lt _ (by decide)⟩
        ⟨(p.val + (d + 1)) % 16, Nat.mod_lt _ (by decide)⟩ := by
      left; dsimp only; omega
    have h1 : ReachableIn PairEdge16 1 ⟨(p.val + d) % 16, Nat.mod_lt _ (by decide)⟩
        ⟨(p.val + (d + 1)) % 16, Nat.mod_lt _ (by decide)⟩ := ⟨_, hstep, rfl⟩
    exact ih.trans h1

private theorem pairEdge16_loop14 (t : ℕ) :
    ReachableIn PairEdge16 t ⟨14, by decide⟩ ⟨14, by decide⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact ⟨⟨14, by decide⟩, Or.inr (Or.inr ⟨rfl, rfl⟩), ih⟩

/-- **Strong connectivity and exact topological mixing of `T_mix_32`:**
for every `n ≥ 30` and every `u, v ∈ Fin 32`, `v` is reachable from `u` in exactly `n` steps! -/
theorem T_mix_32_topologically_mixing (n : ℕ) (hn : 30 ≤ n) (u v : Fin 32) :
    ReachableIn Edge32 n u v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
  rw [Nat.add_comm 1 m]
  refine reachable_edge32_of_pair m (tau32 u) v ?_ u rfl
  set p := tau32 u
  set q : Fin 16 := ⟨v.val % 16, Nat.mod_lt _ (by decide)⟩
  set d1 : ℕ := (14 + 16 - p.val) % 16
  set d2 : ℕ := (q.val + 16 - 14) % 16
  have hd1_lt : d1 < 16 := Nat.mod_lt _ (by decide)
  have hd2_lt : d2 < 16 := Nat.mod_lt _ (by decide)
  have hp14 : (⟨(p.val + d1) % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = ⟨14, by decide⟩ := by
    ext; dsimp only [d1]; have := p.isLt; omega
  have h14q : (⟨(14 + d2) % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = q := by
    ext; dsimp only [d2]; have := q.isLt; omega
  by_cases hsum : d1 + d2 ≤ m
  · have hm_eq : d1 + (m - d1 - d2) + d2 = m := by omega
    rw [← hm_eq]
    have h1 := pairEdge16_cycle_reach p d1
    rw [hp14] at h1
    have h2 := pairEdge16_loop14 (m - d1 - d2)
    have h3 := pairEdge16_cycle_reach ⟨14, by decide⟩ d2
    rw [h14q] at h3
    exact (h1.trans h2).trans h3
  · -- The unique tight boundary case: `m = 29`, `d1 = 15` (`p = 15`), `d2 = 15` (`q = 13`)
    have hm29 : m = 29 := by omega
    have hd1_15 : d1 = 15 := by omega
    have hd2_15 : d2 = 15 := by omega
    have hp15 : p = ⟨15, by decide⟩ := by
      ext; dsimp only [d1] at hd1_15; dsimp only; have := p.isLt; omega
    have hq13 : q = ⟨13, by decide⟩ := by
      ext; dsimp only [d2] at hd2_15; dsimp only; have := q.isLt; omega
    rw [hm29, hp15, hq13]
    have hA : ReachableIn PairEdge16 14 ⟨15, by decide⟩ ⟨13, by decide⟩ := by
      simpa using pairEdge16_cycle_reach ⟨15, by decide⟩ 14
    have hSkip : ReachableIn PairEdge16 1 ⟨13, by decide⟩ ⟨15, by decide⟩ :=
      ⟨⟨15, by decide⟩, Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩
    exact (hA.trans hSkip).trans hA

/-- Exact `30`-step topological mixing corollary on `Fin 32`. -/
theorem T_mix_32_mixing_30 (u v : Fin 32) : ReachableIn Edge32 30 u v :=
  T_mix_32_topologically_mixing 30 (le_refl 30) u v

/-- Exact sharpness of the primitivity exponent `30 = 32 - 2`: `13` is NOT reachable from `14`
in `29` steps (exact check on the `16`-state pair graph). -/
theorem T_mix_32_not_mixing_29 :
    ¬ ReachableIn Edge32 29 ⟨14, by decide⟩ ⟨13, by decide⟩ := by
  let stepBool : (Fin 16 → Bool) → (Fin 16 → Bool) :=
    fun s q =>
      ((List.finRange 16).any fun p =>
        s p && (decide (q.val = (p.val + 1) % 16) ||
                (decide (p.val = 13) && decide (q.val = 15)) ||
                (decide (p.val = 14) && decide (q.val = 14))))
  have hsound : ∀ (k : ℕ) (p q : Fin 16) (s : Fin 16 → Bool),
      s p = true → ReachableIn PairEdge16 k p q → (stepBool^[k] s) q = true := by
    intro k
    induction k with
    | zero =>
      intro p q s hs hr
      exact hr ▸ hs
    | succ k ih =>
      intro p q s hs ⟨w, hpw, hwq⟩
      rw [Function.iterate_succ_apply]
      apply ih w q (stepBool s) _ hwq
      dsimp only [stepBool]
      rw [List.any_eq_true]
      refine ⟨p, List.mem_finRange p, ?_⟩
      rw [hs, Bool.true_and]
      rcases hpw with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1]
      · simp [h1, h2]
      · simp [h1, h2]
  have h28 : (stepBool^[28] (fun p : Fin 16 => decide (p.val = 15))) ⟨13, by decide⟩ = false := by
    decide
  intro h29
  rcases h29 with ⟨w, hw1, hw2⟩
  have hwp : w.val % 16 = 15 := by
    unfold Edge32 at hw1
    simpa [tau32] using hw1
  have hpair : ∀ (k : ℕ) (x y : Fin 32), ReachableIn Edge32 k x y →
      ReachableIn PairEdge16 k ⟨x.val % 16, Nat.mod_lt _ (by decide)⟩
        ⟨y.val % 16, Nat.mod_lt _ (by decide)⟩ := by
    intro k
    induction k with
    | zero =>
      intro x y hxy; subst hxy; rfl
    | succ k ih =>
      intro x y ⟨z, hxz, hzy⟩
      exact ⟨⟨z.val % 16, Nat.mod_lt _ (by decide)⟩, pairEdge16_of_edge32 x z hxz, ih z y hzy⟩
  have hp28 := hpair 28 w ⟨13, by decide⟩ hw2
  have htrue := hsound 28 ⟨w.val % 16, Nat.mod_lt _ (by decide)⟩ ⟨13, by decide⟩
    (fun p : Fin 16 => decide (p.val = 15)) (by simp [hwp]) hp28
  rw [h28] at htrue
  exact Bool.false_ne_true htrue

/-- Every length-`n` path in `Edge32` (`n ≥ 30`) is realized by a genuine positive integer orbit
of `T_mix_32`. -/
theorem T_mix_32_cylinder_mixing (n : ℕ) (hn : 30 ≤ n) (u v : Fin 32) :
    ∃ x : ℕ, 1 ≤ x ∧ x % 32 = u.val ∧ (T_mix_32^[n] x) % 32 = v.val := by
  have hreal : ∀ (k : ℕ) (a b : Fin 32), ReachableIn Edge32 k a b →
      ∃ x : ℕ, x % 32 = a.val ∧ (T_mix_32^[k] x) % 32 = b.val := by
    intro k
    induction k with
    | zero =>
      intro a b hab
      subst hab
      exact ⟨a.val, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt a.isLt⟩
    | succ k ih =>
      intro a b ⟨w, haw, hwb⟩
      obtain ⟨y, hyw, hyb⟩ := ih w b hwb
      have hTmod16 : T_mix_32 a.val % 16 = y % 16 := by
        have hm := T_mix_32_mod16 a.val
        have hfin : (⟨a.val % 32, Nat.mod_lt a.val (by decide)⟩ : Fin 32) = a :=
          Fin.ext (Nat.mod_eq_of_lt a.isLt)
        rw [hfin] at hm
        unfold Edge32 at haw
        omega
      have hsurj := (add_odd_mul_bijective (T_mix_32 a.val / 16) (a32 a) (k + 1) (a32_odd a)).2
      obtain ⟨m, hm⟩ := hsurj ⟨(y / 16) % 2 ^ (k + 1), Nat.mod_lt _ (by positivity)⟩
      set x := a.val + 32 * m.val
      have hx_mod32 : x % 32 = a.val := by
        dsimp only [x]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
      have hTx_eq : T_mix_32 x = T_mix_32 a.val + 16 * a32 a * m.val := by
        have hs := T_mix_32_shift_32 a.val m.val
        have hfin : (⟨a.val % 32, Nat.mod_lt a.val (by decide)⟩ : Fin 32) = a :=
          Fin.ext (Nat.mod_eq_of_lt a.isLt)
        rw [hfin] at hs
        exact hs
      have hTx_mod : T_mix_32 x % 2 ^ (k + 5) = y % 2 ^ (k + 5) := by
        have hpow_split : 2 ^ (k + 5) = 16 * 2 ^ (k + 1) := by
          calc 2 ^ (k + 5) = 2 ^ (4 + (k + 1)) := by ring_nf
            _ = 2 ^ 4 * 2 ^ (k + 1) := pow_add 2 4 (k + 1)
            _ = 16 * 2 ^ (k + 1) := by norm_num
        have hTa : T_mix_32 a.val = T_mix_32 a.val % 16 + 16 * (T_mix_32 a.val / 16) :=
          (Nat.mod_add_div _ 16).symm
        have hy_d : y = y % 16 + 16 * (y / 16) := (Nat.mod_add_div _ 16).symm
        have hmval : (T_mix_32 a.val / 16 + a32 a * m.val) % 2 ^ (k + 1) =
            (y / 16) % 2 ^ (k + 1) := congrArg Fin.val hm
        have h1 : T_mix_32 x = y % 16 + 16 * (T_mix_32 a.val / 16 + a32 a * m.val) := by
          linarith [hTx_eq, hTa, hTmod16]
        rw [h1, hpow_split]
        conv_rhs => rw [hy_d]
        have hmod_pair : ∀ r q₁ q₂ : ℕ, r < 16 → q₁ % 2 ^ (k + 1) = q₂ % 2 ^ (k + 1) →
            (r + 16 * q₁) % (16 * 2 ^ (k + 1)) = (r + 16 * q₂) % (16 * 2 ^ (k + 1)) := by
          intro r q₁ q₂ hr hq
          have hd1 : r + 16 * q₁ =
              (r + 16 * (q₁ % 2 ^ (k + 1))) + (16 * 2 ^ (k + 1)) * (q₁ / 2 ^ (k + 1)) := by
            have := Nat.mod_add_div q₁ (2 ^ (k + 1)); nlinarith
          have hd2 : r + 16 * q₂ =
              (r + 16 * (q₂ % 2 ^ (k + 1))) + (16 * 2 ^ (k + 1)) * (q₂ / 2 ^ (k + 1)) := by
            have := Nat.mod_add_div q₂ (2 ^ (k + 1)); nlinarith
          rw [hd1, hd2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, hq]
        exact hmod_pair (y % 16) _ _ (Nat.mod_lt y (by decide)) hmval
      have hprop : ∀ j z₁ z₂ : ℕ, z₁ % 2 ^ (j + 5) = z₂ % 2 ^ (j + 5) →
          (T_mix_32^[j] z₁) % 32 = (T_mix_32^[j] z₂) % 32 := by
        intro j
        induction j with
        | zero =>
          intro z₁ z₂ hz
          simpa using hz
        | succ j ihj =>
          intro z₁ z₂ hz
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
          apply ihj
          have hstep := (T_mix_32_two_to_one_mod_pow2 (j + 5) (by omega)).1
          have hperiod : ∀ t z : ℕ, T_mix_32 (z + 2 ^ (j + 5 + 1) * t) % 2 ^ (j + 5) =
              T_mix_32 z % 2 ^ (j + 5) := by
            intro t
            induction t with
            | zero => intro z; simp
            | succ t iht =>
              intro z
              rw [Nat.mul_succ, ← Nat.add_assoc, hstep, iht]
          have hz1 : z₁ = z₁ % 2 ^ (j + 5 + 1) + 2 ^ (j + 5 + 1) * (z₁ / 2 ^ (j + 5 + 1)) :=
            (Nat.mod_add_div _ _).symm
          have hz2 : z₂ = z₂ % 2 ^ (j + 5 + 1) + 2 ^ (j + 5 + 1) * (z₂ / 2 ^ (j + 5 + 1)) :=
            (Nat.mod_add_div _ _).symm
          conv_lhs => rw [hz1]
          conv_rhs => rw [hz2]
          rw [hperiod, hperiod, show j + 5 + 1 = j + 1 + 5 by omega, hz]
      refine ⟨x, hx_mod32, ?_⟩
      rw [Function.iterate_succ_apply, hprop k (T_mix_32 x) y hTx_mod, hyb]
  obtain ⟨x, hxu, hxv⟩ := hreal n u v (T_mix_32_topologically_mixing n hn u v)
  have hshift_iter : ∀ j m z : ℕ,
      (T_mix_32^[j] (z + 2 ^ (j + 5) * m)) % 32 = (T_mix_32^[j] z) % 32 := by
    intro j
    induction j with
    | zero =>
      intro m z
      have h32 : 2 ^ (0 + 5) = 32 := by norm_num
      rw [h32]
      simp [Nat.add_mul_mod_self_left]
    | succ j ihj =>
      intro m z
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have hpow : 2 ^ (j + 1 + 5) = 32 * 2 ^ (j + 1) := by
        calc 2 ^ (j + 1 + 5) = 2 ^ (5 + (j + 1)) := by ring_nf
          _ = 2 ^ 5 * 2 ^ (j + 1) := pow_add 2 5 (j + 1)
          _ = 32 * 2 ^ (j + 1) := by norm_num
      rw [hpow, Nat.mul_assoc, T_mix_32_shift_32]
      have h1 : 16 * 2 ^ (j + 1) = 2 ^ (j + 5) := by
        calc 16 * 2 ^ (j + 1) = 2 ^ 4 * 2 ^ (j + 1) := by norm_num
          _ = 2 ^ (4 + (j + 1)) := (pow_add 2 4 (j + 1)).symm
          _ = 2 ^ (j + 5) := by ring_nf
      have hrew : 16 * a32 ⟨z % 32, Nat.mod_lt z (by decide)⟩ * (2 ^ (j + 1) * m) =
          2 ^ (j + 5) * (a32 ⟨z % 32, Nat.mod_lt z (by decide)⟩ * m) := by
        calc 16 * a32 ⟨z % 32, Nat.mod_lt z (by decide)⟩ * (2 ^ (j + 1) * m)
            = (16 * 2 ^ (j + 1)) * (a32 ⟨z % 32, Nat.mod_lt z (by decide)⟩ * m) := by ring
          _ = 2 ^ (j + 5) * (a32 ⟨z % 32, Nat.mod_lt z (by decide)⟩ * m) := by rw [h1]
      rw [hrew]
      exact ihj _ _
  refine ⟨x + 2 ^ (n + 5) * 1, ?_, ?_, ?_⟩
  · have : 1 ≤ 2 ^ (n + 5) := Nat.one_le_pow _ _ (by decide)
    omega
  · have h32 : 32 ∣ 2 ^ (n + 5) := by
      rw [show n + 5 = 5 + n by omega, pow_add]
      exact dvd_mul_right 32 (2 ^ n)
    rcases h32 with ⟨c, hc⟩
    rw [mul_one, hc, Nat.add_mul_mod_self_left, hxu]
  · rw [hshift_iter n 1 x, hxv]

/-! ## Section 4: Exact Karp Potential and Universal Exponential Divergence of `T_mix_32` -/

/-- Exact `16`-pair scaled Karp potential `pot16 : Fin 16 → ℕ` (values in `[0, 14]`,
representing `(pot16 p / 15) * ln 5`). -/
def pot16 (p : Fin 16) : ℕ :=
  if p.val < 14 then
    if p.val % 2 = 0 then p.val / 2 else p.val / 2 + 8
  else 7

theorem pot16_le_14 (p : Fin 16) : pot16 p ≤ 14 := by
  revert p; decide

/-- Exact single-step integer Karp potential inequality on all `32` residue classes:
- for expanding (`a32 r = 5`) classes: `pot16 (tau32 r) ≤ pot16 (r mod 16) + 8`,
- for contracting (`a32 r = 1`) classes: `pot16 (tau32 r) + 7 ≤ pot16 (r mod 16)`. -/
theorem pot16_step_bound (r : Fin 32) :
    (a32 r = 5 → pot16 (tau32 r) ≤ pot16 ⟨r.val % 16, Nat.mod_lt _ (by decide)⟩ + 8) ∧
    (a32 r = 1 → pot16 (tau32 r) + 7 ≤ pot16 ⟨r.val % 16, Nat.mod_lt _ (by decide)⟩) := by
  revert r; decide

/-- Exact positive integer multiplicative Lyapunov weight `W32(x) = 5^(14 - pot16(x mod 16)) ∈ [1, 5^14]`. -/
def W32 (x : ℕ) : ℕ :=
  5 ^ (14 - pot16 ⟨x % 16, Nat.mod_lt x (by decide)⟩)

theorem W32_bounds (x : ℕ) : 1 ≤ W32 x ∧ W32 x ≤ 5 ^ 14 := by
  unfold W32
  exact ⟨Nat.one_le_pow _ _ (by decide), Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)⟩

/-- Exact single-step multiplicative Lyapunov growth in pure `ℕ`:
`78125 * W32(x) * x^15 ≤ 32768 * W32(T_mix_32 x) * (T_mix_32 x)^15`. -/
theorem T_mix_32_step_pow15 (x : ℕ) :
    5 ^ 7 * W32 x * x ^ 15 ≤ 2 ^ 15 * W32 (T_mix_32 x) * (T_mix_32 x) ^ 15 := by
  set r : Fin 32 := ⟨x % 32, Nat.mod_lt x (by decide)⟩
  have hdiv : a32 r * x ≤ 2 * T_mix_32 x := by
    have h : 2 * T_mix_32 x = a32 r * x + b32 r := T_mix_32_exact_div x
    omega
  have hpow15 : (a32 r) ^ 15 * x ^ 15 ≤ 2 ^ 15 * (T_mix_32 x) ^ 15 := by
    calc (a32 r) ^ 15 * x ^ 15
        = (a32 r * x) ^ 15 := (mul_pow _ _ _).symm
      _ ≤ (2 * T_mix_32 x) ^ 15 := Nat.pow_le_pow_left hdiv 15
      _ = 2 ^ 15 * (T_mix_32 x) ^ 15 := mul_pow _ _ _
  have hmod16_x : (⟨x % 16, Nat.mod_lt x (by decide)⟩ : Fin 16) =
      ⟨r.val % 16, Nat.mod_lt _ (by decide)⟩ := Fin.ext (by dsimp only [r]; omega)
  have hmod16_Tx : (⟨T_mix_32 x % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = tau32 r :=
    Fin.ext (T_mix_32_mod16 x)
  have hpot_le_x : pot16 ⟨r.val % 16, Nat.mod_lt _ (by decide)⟩ ≤ 14 := pot16_le_14 _
  have hpot_le_Tx : pot16 (tau32 r) ≤ 14 := pot16_le_14 _
  have hW_key : 5 ^ 7 * W32 x ≤ W32 (T_mix_32 x) * (a32 r) ^ 15 := by
    unfold W32
    rw [hmod16_x, hmod16_Tx]
    have hstep := pot16_step_bound r
    by_cases ha : a32 r = 5
    · rw [ha, ← pow_add, ← pow_add]
      have hle := hstep.1 ha
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · have ha1 : a32 r = 1 := by
        unfold a32 at ha ⊢
        split_ifs at ha ⊢ <;> omega
      rw [ha1, one_pow, mul_one, ← pow_add]
      have hle := hstep.2 ha1
      exact Nat.pow_le_pow_right (by decide) (by omega)
  calc 5 ^ 7 * W32 x * x ^ 15
      ≤ (W32 (T_mix_32 x) * (a32 r) ^ 15) * x ^ 15 := Nat.mul_le_mul_right _ hW_key
    _ = W32 (T_mix_32 x) * ((a32 r) ^ 15 * x ^ 15) := by ring
    _ ≤ W32 (T_mix_32 x) * (2 ^ 15 * (T_mix_32 x) ^ 15) := Nat.mul_le_mul_left _ hpow15
    _ = 2 ^ 15 * W32 (T_mix_32 x) * (T_mix_32 x) ^ 15 := by ring

/-- Exact `n`-step `15`th-power integer growth law for `T_mix_32`:
`78125^n * x₀^15 ≤ 5^14 * 32768^n * (T_mix_32^[n] x₀)^15` for ALL `x₀, n : ℕ`. -/
theorem T_mix_32_pow15_growth (x₀ n : ℕ) :
    78125 ^ n * x₀ ^ 15 ≤ 5 ^ 14 * 32768 ^ n * (T_mix_32^[n] x₀) ^ 15 := by
  have hind : ∀ k : ℕ,
      (5 ^ 7) ^ k * W32 x₀ * x₀ ^ 15 ≤
        (2 ^ 15) ^ k * W32 (T_mix_32^[k] x₀) * (T_mix_32^[k] x₀) ^ 15 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ, pow_succ]
      have hstep := T_mix_32_step_pow15 (T_mix_32^[k] x₀)
      calc (5 ^ 7) ^ k * 5 ^ 7 * W32 x₀ * x₀ ^ 15
          = 5 ^ 7 * ((5 ^ 7) ^ k * W32 x₀ * x₀ ^ 15) := by ring
        _ ≤ 5 ^ 7 * ((2 ^ 15) ^ k * W32 (T_mix_32^[k] x₀) * (T_mix_32^[k] x₀) ^ 15) :=
            Nat.mul_le_mul_left _ ih
        _ = (2 ^ 15) ^ k * (5 ^ 7 * W32 (T_mix_32^[k] x₀) * (T_mix_32^[k] x₀) ^ 15) := by ring
        _ ≤ (2 ^ 15) ^ k * (2 ^ 15 * W32 (T_mix_32 (T_mix_32^[k] x₀)) *
              (T_mix_32 (T_mix_32^[k] x₀)) ^ 15) := Nat.mul_le_mul_left _ hstep
        _ = (2 ^ 15) ^ k * 2 ^ 15 * W32 (T_mix_32 (T_mix_32^[k] x₀)) *
              (T_mix_32 (T_mix_32^[k] x₀)) ^ 15 := by ring
  have h1 := hind n
  have hW0 := (W32_bounds x₀).1
  have hWn := (W32_bounds (T_mix_32^[n] x₀)).2
  have h78125 : 5 ^ 7 = 78125 := by norm_num
  have h32768 : 2 ^ 15 = 32768 := by norm_num
  rw [h78125, h32768] at h1
  calc 78125 ^ n * x₀ ^ 15
      = 78125 ^ n * 1 * x₀ ^ 15 := by ring
    _ ≤ 78125 ^ n * W32 x₀ * x₀ ^ 15 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hW0)
    _ ≤ 32768 ^ n * W32 (T_mix_32^[n] x₀) * (T_mix_32^[n] x₀) ^ 15 := h1
    _ ≤ 32768 ^ n * 5 ^ 14 * (T_mix_32^[n] x₀) ^ 15 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hWn)
    _ = 5 ^ 14 * 32768 ^ n * (T_mix_32^[n] x₀) ^ 15 := by ring

/-- Exact sharp real exponential lower bound (`c₀ = 5^{-14/15}`, `λ = (78125 / 32768)^{1/15} > 1`)
AND explicit rational exponential lower bound (`c₀ = 1/5`, `λ₀ = 21/20 > 1`) for EVERY `x₀ ≥ 1`
and EVERY `n ≥ 0`. -/
theorem T_mix_32_universal_exponential_divergence :
    let c₀ : ℝ := (5 : ℝ) ^ (-(14 : ℝ) / 15)
    let lam : ℝ := ((78125 : ℝ) / 32768) ^ ((1 : ℝ) / 15)
    0 < c₀ ∧ 1 < lam ∧
    (∀ x₀ : ℕ, 1 ≤ x₀ → ∀ n : ℕ, c₀ * lam ^ n * (x₀ : ℝ) ≤ (T_mix_32^[n] x₀ : ℝ)) ∧
    (∀ x₀ : ℕ, 1 ≤ x₀ → ∀ n : ℕ,
      (1 / 5 : ℝ) * (21 / 20 : ℝ) ^ n * (x₀ : ℝ) ≤ (T_mix_32^[n] x₀ : ℝ)) := by
  intro c₀ lam
  have hc0_pos : 0 < c₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hlam_gt1 : 1 < lam := by
    dsimp only [lam]
    exact Real.one_lt_rpow (by norm_num) (by norm_num)
  have hpow15_real : ∀ x₀ n : ℕ,
      ((78125 : ℝ) / 32768) ^ n * (x₀ : ℝ) ^ 15 ≤
        (5 : ℝ) ^ 14 * (T_mix_32^[n] x₀ : ℝ) ^ 15 := by
    intro x₀ n
    have hnat := T_mix_32_pow15_growth x₀ n
    have hcast : ((78125 ^ n * x₀ ^ 15 : ℕ) : ℝ) ≤
        ((5 ^ 14 * 32768 ^ n * (T_mix_32^[n] x₀) ^ 15 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast at hcast
    have hpos : (0 : ℝ) < (32768 : ℝ) ^ n := by positivity
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ hpos]
    linarith
  have hexact : ∀ x₀ : ℕ, 1 ≤ x₀ → ∀ n : ℕ, c₀ * lam ^ n * (x₀ : ℝ) ≤ (T_mix_32^[n] x₀ : ℝ) := by
    intro x₀ _ n
    have h15 : (c₀ * lam ^ n * (x₀ : ℝ)) ^ 15 ≤ (T_mix_32^[n] x₀ : ℝ) ^ 15 := by
      have hc15 : c₀ ^ 15 = ((5 : ℝ) ^ 14)⁻¹ := by
        dsimp only [c₀]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
        norm_num
      have hlam15 : (lam ^ n) ^ 15 = ((78125 : ℝ) / 32768) ^ n := by
        rw [← pow_mul, mul_comm n 15, pow_mul]
        congr 1
        dsimp only [lam]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 78125 / 32768)]
        norm_num
      rw [mul_pow, mul_pow, hc15, hlam15]
      have h5pos : (0 : ℝ) < (5 : ℝ) ^ 14 := by positivity
      rw [inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ h5pos]
      linarith [hpow15_real x₀ n]
    by_contra hlt
    push Not at hlt
    have hpow_lt : (T_mix_32^[n] x₀ : ℝ) ^ 15 < (c₀ * lam ^ n * (x₀ : ℝ)) ^ 15 :=
      pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by decide)
    linarith
  have hrat : ∀ x₀ : ℕ, 1 ≤ x₀ → ∀ n : ℕ,
      (1 / 5 : ℝ) * (21 / 20 : ℝ) ^ n * (x₀ : ℝ) ≤ (T_mix_32^[n] x₀ : ℝ) := by
    intro x₀ _ n
    have h15 : ((1 / 5 : ℝ) * (21 / 20 : ℝ) ^ n * (x₀ : ℝ)) ^ 15 ≤
        (T_mix_32^[n] x₀ : ℝ) ^ 15 := by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm n 15, pow_mul]
      have hbase : ((21 / 20 : ℝ) ^ 15) ≤ (78125 : ℝ) / 32768 := by norm_num
      have hpow_le : ((21 / 20 : ℝ) ^ 15) ^ n ≤ ((78125 : ℝ) / 32768) ^ n :=
        pow_le_pow_left₀ (by positivity) hbase n
      have h5 : ((1 / 5 : ℝ) ^ 15) ≤ ((5 : ℝ) ^ 14)⁻¹ := by norm_num
      have h1 : ((1 / 5 : ℝ) ^ 15) * (((21 / 20 : ℝ) ^ 15) ^ n) * (x₀ : ℝ) ^ 15 ≤
          ((5 : ℝ) ^ 14)⁻¹ * (((78125 : ℝ) / 32768) ^ n) * (x₀ : ℝ) ^ 15 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul h5 hpow_le (by positivity) (by positivity)
      have h2 : ((5 : ℝ) ^ 14)⁻¹ * (((78125 : ℝ) / 32768) ^ n) * (x₀ : ℝ) ^ 15 ≤
          (T_mix_32^[n] x₀ : ℝ) ^ 15 := by
        have h5pos : (0 : ℝ) < (5 : ℝ) ^ 14 := by positivity
        rw [inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ h5pos]
        linarith [hpow15_real x₀ n]
      exact h1.trans h2
    by_contra hlt
    push Not at hlt
    have hpow_lt : (T_mix_32^[n] x₀ : ℝ) ^ 15 <
        ((1 / 5 : ℝ) * (21 / 20 : ℝ) ^ n * (x₀ : ℝ)) ^ 15 :=
      pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by decide)
    linarith
  exact ⟨hc0_pos, hlam_gt1, hexact, hrat⟩

/-- **Universal divergence of `T_mix_32`:** EVERY positive integer `x₀ ≥ 1` diverges to `+∞`! -/
theorem T_mix_32_tendsto_atTop (x₀ : ℕ) (hx₀ : 1 ≤ x₀) :
    Filter.Tendsto (fun n => T_mix_32^[n] x₀) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  refine ⟨5 ^ 14 * B ^ 15 + 1, fun n hn => ?_⟩
  have h1 := T_mix_32_pow15_growth x₀ n
  have hx15 : 1 ≤ x₀ ^ 15 := Nat.one_le_pow 15 x₀ hx₀
  have h2pow : (2 * 32768) ^ n ≤ 78125 ^ n := Nat.pow_le_pow_left (by decide) n
  rw [mul_pow] at h2pow
  have h32768_pos : 0 < 32768 ^ n := by positivity
  have h2n : 2 ^ n * 32768 ^ n ≤ 5 ^ 14 * 32768 ^ n * (T_mix_32^[n] x₀) ^ 15 := by
    calc 2 ^ n * 32768 ^ n
        ≤ 78125 ^ n := h2pow
      _ = 78125 ^ n * 1 := (mul_one _).symm
      _ ≤ 78125 ^ n * x₀ ^ 15 := Nat.mul_le_mul_left _ hx15
      _ ≤ 5 ^ 14 * 32768 ^ n * (T_mix_32^[n] x₀) ^ 15 := h1
  have hcancel : 2 ^ n ≤ 5 ^ 14 * (T_mix_32^[n] x₀) ^ 15 := by
    have hrew : 5 ^ 14 * 32768 ^ n * (T_mix_32^[n] x₀) ^ 15 =
        (5 ^ 14 * (T_mix_32^[n] x₀) ^ 15) * 32768 ^ n := by ring
    rw [hrew] at h2n
    exact Nat.le_of_mul_le_mul_right h2n h32768_pos
  have hlt2 : n < 2 ^ n := Nat.lt_two_pow_self
  have hB15 : B ^ 15 ≤ (T_mix_32^[n] x₀) ^ 15 := by
    have hmul : 5 ^ 14 * B ^ 15 < 5 ^ 14 * (T_mix_32^[n] x₀) ^ 15 := by omega
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left hmul)
  by_contra hlt
  push Not at hlt
  have : (T_mix_32^[n] x₀) ^ 15 < B ^ 15 := Nat.pow_lt_pow_left hlt (by decide)
  omega

/-! ## Section 5: Universal Mod-`2^M` Mixing `50/50` Banach Ceiling & Sharpness `P_min(5) = 32` -/

/-- Helper: cyclic successor on `Fin L` (`i ↦ (i + 1) % L`). -/
def finNext {L : ℕ} (i : Fin L) : Fin L :=
  ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- Helper: cyclic predecessor on `Fin L` (`i ↦ (i + L - 1) % L`). -/
def finPrev {L : ℕ} (i : Fin L) : Fin L :=
  ⟨(i.val + L - 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

private theorem finNext_finPrev {L : ℕ} (i : Fin L) : finNext (finPrev i) = i := by
  ext
  simp only [finNext, finPrev]
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0, zero_add]
    have h1 : L - 1 < L := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.sub_add_cancel (by omega), Nat.mod_self]
  · have hsub : i.val + L - 1 = (i.val - 1) + L := by omega
    have hlt1 : i.val - 1 < L := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1,
      Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]

private theorem finPrev_finNext {L : ℕ} (i : Fin L) : finPrev (finNext i) = i := by
  ext
  simp only [finNext, finPrev]
  have hi := i.isLt
  by_cases hlast : i.val + 1 < L
  · rw [Nat.mod_eq_of_lt hlast]
    have hsub : i.val + 1 + L - 1 = i.val + L := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have heq : i.val + 1 = L := by omega
    rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem finNext_bijective (L : ℕ) : Function.Bijective (@finNext L) :=
  ⟨fun _ _ h => by have := congrArg finPrev h; simpa [finPrev_finNext] using this,
   fun j => ⟨finPrev j, finNext_finPrev j⟩⟩

/-- Transition digraph of a mod-`2^M` (`H = 2^(M-1)`) `m₂`-preserving map given by
a `2`-to-`1` pair target map `τ : Fin (2 * H) → Fin H`. -/
def PairAdj {H : ℕ} (tau : Fin (2 * H) → Fin H) (u v : Fin (2 * H)) : Prop :=
  v.val % H = (tau u).val

/-- A directed cycle of length `L ≥ 1` in `(V, Adj)`. -/
def IsDirCycle {V : Type*} (Adj : V → V → Prop) (L : ℕ) (γ : Fin L → V) : Prop :=
  1 ≤ L ∧ ∀ i : Fin L, Adj (γ i) (γ (finNext i))

/-- Number of expanding vertices visited along a cycle `γ : Fin L → V`. -/
def expCount {V : Type*} (isExp : V → Bool) {L : ℕ} (γ : Fin L → V) : ℕ :=
  (Finset.univ.filter (fun i : Fin L => isExp (γ i) = true)).card

/-- Out-degree of `v` in a finite directed edge set `F ⊆ V × V`. -/
private def outDeg {V : Type*} [DecidableEq V] (F : Finset (V × V)) (v : V) : ℕ :=
  (F.filter (fun e => e.1 = v)).card

/-- In-degree of `v` in a finite directed edge set `F ⊆ V × V`. -/
private def inDeg {V : Type*} [DecidableEq V] (F : Finset (V × V)) (v : V) : ℕ :=
  (F.filter (fun e => e.2 = v)).card

/-- A directed edge set `F` is Euler-balanced if `outDeg F v = inDeg F v` for every vertex `v`. -/
private def IsBalanced {V : Type*} [DecidableEq V] (F : Finset (V × V)) : Prop :=
  ∀ v : V, outDeg F v = inDeg F v

/-- Every nonempty finite balanced digraph contains a vertex-simple directed cycle whose edges
all lie in `F`. -/
private theorem exists_simple_cycle_of_balanced {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset (V × V)) (hbal : IsBalanced F) (hne : F.Nonempty) :
    ∃ (L : ℕ) (γ : Fin L → V),
      1 ≤ L ∧ Function.Injective γ ∧ ∀ i : Fin L, (γ i, γ (finNext i)) ∈ F := by
  have hnext : ∀ e ∈ F, ∃ w : V, (e.2, w) ∈ F := by
    intro e he
    have hin : 1 ≤ inDeg F e.2 :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
    have hout : 1 ≤ outDeg F e.2 := by rw [hbal]; exact hin
    obtain ⟨e', he'⟩ := Finset.card_pos.mp hout
    rw [Finset.mem_filter] at he'
    exact ⟨e'.2, he'.2 ▸ he'.1⟩
  obtain ⟨e₀, he₀⟩ := hne
  let nextEdge : {e // e ∈ F} → {e // e ∈ F} := fun ⟨e, he⟩ =>
    let w := Classical.choose (hnext e he)
    ⟨(e.2, w), Classical.choose_spec (hnext e he)⟩
  let seqE : ℕ → {e // e ∈ F} := fun n => nextEdge^[n] ⟨e₀, he₀⟩
  let seqV : ℕ → V := fun n => (seqE n).1.1
  have hstep : ∀ n : ℕ, (seqV n, seqV (n + 1)) ∈ F := by
    intro n
    have h1 : seqE (n + 1) = nextEdge (seqE n) := Function.iterate_succ_apply' nextEdge n _
    have h2 : (nextEdge (seqE n)).1.1 = (seqE n).1.2 := rfl
    change ((seqE n).1.1, (seqE (n + 1)).1.1) ∈ F
    rw [h1, h2]
    exact (seqE n).2
  have hrep : ∃ a b : ℕ, a < b ∧ seqV a = seqV b := by
    by_contra hno
    push Not at hno
    have hinj : Function.Injective (fun i : Fin (Fintype.card V + 1) => seqV i.val) := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hno i.val j.val hlt hij
      · exact hno j.val i.val hgt hij.symm
    have hle := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin] at hle
    omega
  have hexL : ∃ L : ℕ, 1 ≤ L ∧ ∃ a : ℕ, seqV a = seqV (a + L) := by
    rcases hrep with ⟨a, b, hab, heq⟩
    exact ⟨b - a, by omega, a, by rwa [Nat.add_sub_of_le (le_of_lt hab)]⟩
  let L := Nat.find hexL
  have hL_spec : 1 ≤ L ∧ ∃ a : ℕ, seqV a = seqV (a + L) := Nat.find_spec hexL
  obtain ⟨a, ha⟩ := hL_spec.2
  have hL_min : ∀ L' : ℕ, 1 ≤ L' → L' < L → ∀ x : ℕ, seqV x ≠ seqV (x + L') := by
    intro L' h1 hlt x hxeq
    exact Nat.find_min hexL hlt ⟨h1, x, hxeq⟩
  refine ⟨L, fun i => seqV (a + i.val), hL_spec.1, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hgap : 1 ≤ j.val - i.val ∧ j.val - i.val < L := by
        have := j.isLt; omega
      have h1 : seqV (a + i.val) = seqV (a + i.val + (j.val - i.val)) := by
        rw [show a + i.val + (j.val - i.val) = a + j.val by omega]; exact hij
      exact hL_min _ hgap.1 hgap.2 (a + i.val) h1
    · have hgap : 1 ≤ i.val - j.val ∧ i.val - j.val < L := by
        have := i.isLt; omega
      have h1 : seqV (a + j.val) = seqV (a + j.val + (i.val - j.val)) := by
        rw [show a + j.val + (i.val - j.val) = a + i.val by omega]; exact hij.symm
      exact hL_min _ hgap.1 hgap.2 (a + j.val) h1
  · intro i
    dsimp only [finNext]
    by_cases hlast : i.val + 1 < L
    · rw [Nat.mod_eq_of_lt hlast, show a + (i.val + 1) = (a + i.val) + 1 by omega]
      exact hstep (a + i.val)
    · have heq : i.val + 1 = L := by have := i.isLt; omega
      rw [heq, Nat.mod_self, add_zero, ha]
      have hsum : a + L = (a + i.val) + 1 := by omega
      rw [hsum]
      exact hstep (a + i.val)

/-- Edge set of a vertex-simple cycle `γ : Fin L → V`. -/
private def cycleEdges {V : Type*} [DecidableEq V] {L : ℕ} (γ : Fin L → V) :
    Finset (V × V) :=
  Finset.univ.image (fun i : Fin L => (γ i, γ (finNext i)))

private theorem cycleEdges_props {V : Type*} [DecidableEq V] {L : ℕ}
    (γ : Fin L → V) (hinj : Function.Injective γ) (isExp : V → Bool) :
    (cycleEdges γ).card = L ∧
    IsBalanced (cycleEdges γ) ∧
    (cycleEdges γ).sum (fun e => if isExp e.1 = true then 1 else 0) = expCount isExp γ := by
  let f : Fin L → V × V := fun i => (γ i, γ (finNext i))
  have hf_inj : Function.Injective f := fun i j h => hinj (congrArg Prod.fst h)
  have hcard : (cycleEdges γ).card = L := by
    unfold cycleEdges
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hbal : IsBalanced (cycleEdges γ) := by
    intro v
    unfold outDeg inDeg cycleEdges
    have hout : (Finset.univ.image f |>.filter (fun e => e.1 = v)).card =
        (Finset.univ.filter (fun i : Fin L => γ i = v)).card := by
      refine Finset.card_bij (fun i _ => f i) ?_ ?_ ?_ |>.symm
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ i), hi⟩
      · intro i₁ _ i₂ _ h
        exact hf_inj h
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at he
        rcases he with ⟨⟨i, rfl⟩, hv⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    have hin : (Finset.univ.image f |>.filter (fun e => e.2 = v)).card =
        (Finset.univ.filter (fun i : Fin L => γ (finNext i) = v)).card := by
      refine Finset.card_bij (fun i _ => f i) ?_ ?_ ?_ |>.symm
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ i), hi⟩
      · intro i₁ _ i₂ _ h
        exact hf_inj h
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at he
        rcases he with ⟨⟨i, rfl⟩, hv⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    rw [hout, hin]
    refine Finset.card_bij (fun i _ => finPrev i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rwa [finNext_finPrev]
    · intro i₁ _ i₂ _ heq
      have := congrArg finNext heq
      simpa [finNext_finPrev] using this
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨finNext j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, finPrev_finNext j⟩
  have hsum : (cycleEdges γ).sum (fun e => if isExp e.1 = true then 1 else 0) =
      expCount isExp γ := by
    unfold cycleEdges expCount
    rw [Finset.sum_image (fun i _ j _ h => hf_inj h)]
    dsimp only [f]
    rw [Finset.card_filter]
  exact ⟨hcard, hbal, hsum⟩

private theorem isBalanced_sdiff {V : Type*} [DecidableEq V] {F C : Finset (V × V)}
    (hsub : C ⊆ F) (hF : IsBalanced F) (hC : IsBalanced C) : IsBalanced (F \ C) := by
  intro v
  unfold outDeg inDeg
  have hout : ((F \ C).filter (fun e => e.1 = v)).card + (C.filter (fun e => e.1 = v)).card =
      (F.filter (fun e => e.1 = v)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro (⟨⟨h1, _⟩, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2⟩
        · exact ⟨hsub h1, h2⟩
      · rintro ⟨h1, h2⟩
        by_cases hc : e ∈ C
        · right; exact ⟨hc, h2⟩
        · left; exact ⟨⟨h1, hc⟩, h2⟩
    · exact Finset.disjoint_left.mpr (fun e h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1)
  have hin : ((F \ C).filter (fun e => e.2 = v)).card + (C.filter (fun e => e.2 = v)).card =
      (F.filter (fun e => e.2 = v)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro (⟨⟨h1, _⟩, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2⟩
        · exact ⟨hsub h1, h2⟩
      · rintro ⟨h1, h2⟩
        by_cases hc : e ∈ C
        · right; exact ⟨hc, h2⟩
        · left; exact ⟨⟨h1, hc⟩, h2⟩
    · exact Finset.disjoint_left.mpr (fun e h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1)
  have h1 := hF v
  have h2 := hC v
  unfold outDeg inDeg at h1 h2
  omega

/-- Balanced digraph Eulerian cycle-decomposition inequality: if every vertex-simple cycle in a
balanced edge set `F` has `2 * expCount ≥ L`, then `2 * ∑_{e ∈ F} w(e.1) ≥ |F|`. -/
private theorem balanced_digraph_exp_ge_half {V : Type*} [Fintype V] [DecidableEq V]
    (isExp : V → Bool) (F : Finset (V × V)) (hbal : IsBalanced F)
    (hcyc : ∀ (L : ℕ) (γ : Fin L → V), 1 ≤ L → Function.Injective γ →
      (∀ i : Fin L, (γ i, γ (finNext i)) ∈ F) → L ≤ 2 * expCount isExp γ) :
    F.card ≤ 2 * F.sum (fun e => if isExp e.1 = true then 1 else 0) := by
  induction hn : F.card using Nat.strong_induction_on generalizing F with
  | ind n ih =>
    by_cases hemp : F = ∅
    · subst hemp; rw [← hn]; simp
    · obtain ⟨L, γ, hL, hinj, hmem⟩ :=
        exists_simple_cycle_of_balanced F hbal (Finset.nonempty_iff_ne_empty.mpr hemp)
      let C := cycleEdges γ
      have hsub : C ⊆ F := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
        exact hmem i
      obtain ⟨hCcard, hCbal, hCsum⟩ := cycleEdges_props γ hinj isExp
      have hF'bal : IsBalanced (F \ C) := isBalanced_sdiff hsub hbal hCbal
      have hcard_split : (F \ C).card + C.card = F.card :=
        Finset.card_sdiff_add_card_eq_card hsub
      have hCcard' : C.card = L := hCcard
      have hCsum' : C.sum (fun e => if isExp e.1 = true then 1 else 0) = expCount isExp γ := hCsum
      have hlt : (F \ C).card < n := by omega
      have hIH := ih (F \ C).card hlt (F \ C) hF'bal (fun L' γ' hL' hinj' hmem' =>
        hcyc L' γ' hL' hinj' (fun i => (Finset.mem_sdiff.mp (hmem' i)).1)) rfl
      have hsum_split :
          (F \ C).sum (fun e => if isExp e.1 = true then 1 else 0) +
          C.sum (fun e => if isExp e.1 = true then 1 else 0) =
          F.sum (fun e => if isExp e.1 = true then 1 else 0) := by
        rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hsub]
      have hCbound : L ≤ 2 * expCount isExp γ := hcyc L γ hL hinj hmem
      omega

/-- Any odd-length directed cycle contains a vertex-simple odd-length directed cycle. -/
private theorem exists_simple_odd_cycle {V : Type*} {Adj : V → V → Prop}
    (hodd : ∃ (L : ℕ) (γ : Fin L → V), IsDirCycle Adj L γ ∧ L % 2 = 1) :
    ∃ (L : ℕ) (γ : Fin L → V), IsDirCycle Adj L γ ∧ L % 2 = 1 ∧ Function.Injective γ := by
  have hex : ∃ L : ℕ, ∃ γ : Fin L → V, IsDirCycle Adj L γ ∧ L % 2 = 1 := hodd
  let L := Nat.find hex
  obtain ⟨γ, hcyc, hLodd⟩ := Nat.find_spec hex
  refine ⟨L, γ, hcyc, hLodd, ?_⟩
  intro i j hij
  by_contra hne
  have h1 : ∀ a b : Fin L, a.val < b.val → γ a = γ b → False := by
    intro a b hab heq
    set L₁ := b.val - a.val
    set L₂ := L - L₁
    have hL₁ : 1 ≤ L₁ := by omega
    have hL₂ : 1 ≤ L₂ := by have := b.isLt; omega
    let γ₁ : Fin L₁ → V := fun t => γ ⟨a.val + t.val, by have := t.isLt; have := b.isLt; omega⟩
    have hcyc₁ : IsDirCycle Adj L₁ γ₁ := by
      refine ⟨hL₁, fun t => ?_⟩
      dsimp only [γ₁, finNext]
      by_cases hlast : t.val + 1 < L₁
      · have hmod : (t.val + 1) % L₁ = t.val + 1 := Nat.mod_eq_of_lt hlast
        simp only [hmod]
        have hstep := hcyc.2 ⟨a.val + t.val, by have := b.isLt; omega⟩
        have hnext : finNext (⟨a.val + t.val, by have := b.isLt; omega⟩ : Fin L) =
            ⟨a.val + (t.val + 1), by have := b.isLt; omega⟩ := by
          ext; dsimp only [finNext]; rw [show a.val + t.val + 1 = a.val + (t.val + 1) by omega]
          exact Nat.mod_eq_of_lt (by have := b.isLt; omega)
        exact hnext ▸ hstep
      · have hteq : t.val + 1 = L₁ := by have := t.isLt; omega
        have hmod : (t.val + 1) % L₁ = 0 := by rw [hteq, Nat.mod_self]
        simp only [hmod, add_zero]
        have hstep : Adj (γ ⟨a.val + t.val, by have := b.isLt; omega⟩)
            (γ (finNext (⟨a.val + t.val, by have := b.isLt; omega⟩ : Fin L))) := hcyc.2 _
        have hnext : finNext (⟨a.val + t.val, by have := b.isLt; omega⟩ : Fin L) = b := by
          ext; dsimp only [finNext]
          rw [show a.val + t.val + 1 = b.val by omega, Nat.mod_eq_of_lt b.isLt]
        rw [hnext] at hstep
        have ha_eq : (⟨a.val, by omega⟩ : Fin L) = a := Fin.ext rfl
        rw [ha_eq, heq]
        exact hstep
    let γ₂ : Fin L₂ → V := fun t =>
      if h : t.val < a.val then γ ⟨t.val, by have := a.isLt; omega⟩
      else γ ⟨t.val + L₁, by have := t.isLt; omega⟩
    have hcyc₂ : IsDirCycle Adj L₂ γ₂ := by
      refine ⟨hL₂, fun t => ?_⟩
      dsimp only [γ₂, finNext]
      by_cases hta : t.val + 1 < a.val
      · have hlt1 : t.val < a.val := by omega
        have hmod : (t.val + 1) % L₂ = t.val + 1 :=
          Nat.mod_eq_of_lt (by have := a.isLt; have := b.isLt; omega)
        simp only [hlt1, hmod, hta, ↓reduceDIte]
        have hstep := hcyc.2 ⟨t.val, by have := a.isLt; omega⟩
        have hnext : finNext (⟨t.val, by have := a.isLt; omega⟩ : Fin L) =
            ⟨t.val + 1, by have := a.isLt; omega⟩ := by
          ext; dsimp only [finNext]; exact Nat.mod_eq_of_lt (by have := a.isLt; omega)
        exact hnext ▸ hstep
      · by_cases hteq : t.val + 1 = a.val
        · have hlt1 : t.val < a.val := by omega
          have hmod : (t.val + 1) % L₂ = a.val := by
            rw [hteq]; exact Nat.mod_eq_of_lt (by have := a.isLt; have := b.isLt; omega)
          simp only [hlt1, hmod, lt_irrefl, ↓reduceDIte]
          have hstep : Adj (γ ⟨t.val, by have := a.isLt; omega⟩)
              (γ (finNext (⟨t.val, by have := a.isLt; omega⟩ : Fin L))) := hcyc.2 _
          have hnext : finNext (⟨t.val, by have := a.isLt; omega⟩ : Fin L) = a := by
            ext; dsimp only [finNext]; rw [hteq, Nat.mod_eq_of_lt a.isLt]
          rw [hnext] at hstep
          have hbe : (⟨a.val + L₁, by have := b.isLt; omega⟩ : Fin L) = b :=
            Fin.ext (by dsimp only [L₁]; omega)
          rw [hbe, ← heq]
          exact hstep
        · have hge : ¬ (t.val < a.val) := by omega
          by_cases hlast : t.val + 1 < L₂
          · have hmod : (t.val + 1) % L₂ = t.val + 1 := Nat.mod_eq_of_lt hlast
            have hge2 : ¬ (t.val + 1 < a.val) := by omega
            simp only [hge, hmod, hge2, ↓reduceDIte]
            have hstep := hcyc.2 ⟨t.val + L₁, by omega⟩
            have hnext : finNext (⟨t.val + L₁, by omega⟩ : Fin L) =
                ⟨t.val + 1 + L₁, by omega⟩ := by
              ext; dsimp only [finNext]
              rw [show t.val + L₁ + 1 = t.val + 1 + L₁ by omega]
              exact Nat.mod_eq_of_lt (by omega)
            exact hnext ▸ hstep
          · have htlast : t.val + 1 = L₂ := by have := t.isLt; omega
            have hmod : (t.val + 1) % L₂ = 0 := by rw [htlast, Nat.mod_self]
            have hstep := hcyc.2 ⟨t.val + L₁, by omega⟩
            have hnext : finNext (⟨t.val + L₁, by omega⟩ : Fin L) = ⟨0, by omega⟩ := by
              ext; dsimp only [finNext]
              rw [show t.val + L₁ + 1 = L by omega, Nat.mod_self]
            have hstep' : Adj (γ ⟨t.val + L₁, by omega⟩) (γ ⟨0, by omega⟩) := hnext ▸ hstep
            by_cases ha0 : 0 < a.val
            · simp only [hge, hmod, ha0, ↓reduceDIte]
              exact hstep'
            · have ha_val : a.val = 0 := by omega
              simp only [hge, hmod, ha0, ↓reduceDIte, zero_add]
              have hbe : (⟨L₁, by have := b.isLt; omega⟩ : Fin L) = b :=
                Fin.ext (by dsimp only [L₁]; omega)
              have hga : γ a = γ ⟨0, by omega⟩ := congrArg γ (Fin.ext ha_val)
              rw [hbe, ← heq, hga]
              exact hstep'
    by_cases ho1 : L₁ % 2 = 1
    · exact Nat.find_min hex (show L₁ < L by have := b.isLt; omega) ⟨γ₁, hcyc₁, ho1⟩
    · have ho2 : L₂ % 2 = 1 := by omega
      exact Nat.find_min hex (show L₂ < L by omega) ⟨γ₂, hcyc₂, ho2⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact h1 i j hlt hij
  · exact h1 j i hgt hij.symm

/-- Topological mixing (`∃ k ≥ 1, ∀ u v, ReachableIn Adj k u v`) implies existence of an odd cycle. -/
theorem odd_cycle_of_mixing {V : Type*} [Nonempty V] {Adj : V → V → Prop}
    (hmix : ∃ k : ℕ, 1 ≤ k ∧ ∀ u v : V, ReachableIn Adj k u v) :
    ∃ (L : ℕ) (γ : Fin L → V), IsDirCycle Adj L γ ∧ L % 2 = 1 := by
  obtain ⟨k, hk, hreach⟩ := hmix
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hwalk_to_cyc : ∀ (L : ℕ), 1 ≤ L → ReachableIn Adj L v₀ v₀ →
      ∃ γ : Fin L → V, IsDirCycle Adj L γ := by
    intro L hL hr
    have hpath : ∀ (m : ℕ) (u : V), ReachableIn Adj m u v₀ →
        ∃ f : Fin (m + 1) → V, f ⟨0, Nat.zero_lt_succ m⟩ = u ∧
          f ⟨m, Nat.lt_succ_self m⟩ = v₀ ∧
          ∀ i : Fin m, Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩) := by
      intro m
      induction m with
      | zero =>
        intro u hu
        subst hu
        exact ⟨fun _ => u, rfl, rfl, fun i => Fin.elim0 i⟩
      | succ m ih =>
        intro u ⟨w, huw, hwr⟩
        obtain ⟨f, hf0, hfm, hfstep⟩ := ih w hwr
        refine ⟨fun i => if h : i.val = 0 then u else f ⟨i.val - 1, by have := i.isLt; omega⟩,
          by simp, by simp [hfm], fun i => ?_⟩
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceDIte, show (0 + 1 = 0) ↔ False by decide, Nat.add_sub_cancel]
          exact hf0 ▸ huw
        · have hi1 : i.val + 1 ≠ 0 := by omega
          simp only [hi0, hi1, ↓reduceDIte]
          have hs := hfstep ⟨i.val - 1, by have := i.isLt; omega⟩
          have hidx : (⟨i.val - 1 + 1, by have := i.isLt; omega⟩ : Fin (m + 1)) =
              ⟨i.val + 1 - 1, by have := i.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
          rwa [hidx] at hs
    obtain ⟨f, hf0, hfL, hfstep⟩ := hpath L v₀ hr
    refine ⟨fun i => f ⟨i.val, by omega⟩, hL, fun i => ?_⟩
    dsimp only [finNext]
    by_cases hlast : i.val + 1 < L
    · have hidx : (⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩ : Fin (L + 1)) =
          ⟨i.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt hlast)
      rw [hidx]
      exact hfstep i
    · have heq : i.val + 1 = L := by have := i.isLt; omega
      have hidx : (⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩ : Fin (L + 1)) =
          ⟨0, by omega⟩ := Fin.ext (by dsimp only; rw [heq, Nat.mod_self])
      rw [hidx]
      have hs := hfstep i
      have hfl : f ⟨i.val + 1, by omega⟩ = f ⟨0, by omega⟩ := by
        have h1 : (⟨i.val + 1, by omega⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext heq
        rw [h1, hfL, hf0]
      rwa [hfl] at hs
  by_cases hko : k % 2 = 1
  · obtain ⟨γ, hcyc⟩ := hwalk_to_cyc k hk (hreach v₀ v₀)
    exact ⟨k, γ, hcyc, hko⟩
  · have h1 : ∃ w, Adj v₀ w := by
      cases k with
      | zero => omega
      | succ k' =>
        rcases hreach v₀ v₀ with ⟨w, hw, _⟩
        exact ⟨w, hw⟩
    obtain ⟨w, hw⟩ := h1
    have hr1 : ReachableIn Adj (k + 1) v₀ v₀ := ⟨w, hw, hreach w v₀⟩
    obtain ⟨γ, hcyc⟩ := hwalk_to_cyc (k + 1) (by omega) hr1
    exact ⟨k + 1, γ, hcyc, by omega⟩

/-- General even-half-modulus `H = 2 h` (`h ≥ 1`) ceiling via 2-regular Euler balance and
Pair-Surgery cycle-splitting. -/
private theorem mod_2H_mixing_50_50_banach_ceiling (h : ℕ) (hh : 1 ≤ h)
    (tau : Fin (2 * (2 * h)) → Fin (2 * h))
    (h2to1 : ∀ y : Fin (2 * h), (Finset.univ.filter (fun r => tau r = y)).card = 2)
    (isExp : Fin (2 * (2 * h)) → Bool)
    (h50 : (Finset.univ.filter (fun r => isExp r = true)).card = 2 * h)
    (hodd : ∃ (L : ℕ) (γ : Fin L → Fin (2 * (2 * h))),
      IsDirCycle (PairAdj tau) L γ ∧ L % 2 = 1) :
    ∃ (L : ℕ) (γ : Fin L → Fin (2 * (2 * h))),
      IsDirCycle (PairAdj tau) L γ ∧
      L ≤ 2 * h ∧
      2 * expCount isExp γ < L ∧
      expCount isExp γ * (2 * h - 1) ≤ L * (h - 1) := by
  have hH_pos : 0 < 2 * h := by omega
  -- Step 1: Prove existence of a cycle with `2 * expCount < L` via 2-regular Euler balance.
  have hex_lt_half : ∃ (L : ℕ) (γ : Fin L → Fin (2 * (2 * h))),
      IsDirCycle (PairAdj tau) L γ ∧ 2 * expCount isExp γ < L := by
    by_contra hall
    push Not at hall
    obtain ⟨L₀, γ₀, hcyc₀, hL₀odd, hinj₀⟩ := exists_simple_odd_cycle hodd
    let Efull : Finset (Fin (2 * (2 * h)) × Fin (2 * (2 * h))) :=
      Finset.univ.filter (fun e => PairAdj tau e.1 e.2)
    have hEfull_mem : ∀ e : Fin (2 * (2 * h)) × Fin (2 * (2 * h)),
        e ∈ Efull ↔ e.2.val % (2 * h) = (tau e.1).val := by
      intro e
      dsimp only [Efull]
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      rfl
    have hout_full : ∀ u : Fin (2 * (2 * h)), outDeg Efull u = 2 := by
      intro u
      unfold outDeg
      have hset : Efull.filter (fun e => e.1 = u) =
          {(u, ⟨(tau u).val, by have := (tau u).isLt; omega⟩),
           (u, ⟨(tau u).val + 2 * h, by have := (tau u).isLt; omega⟩)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, hEfull_mem, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hmod, rfl⟩
          have hb := b.isLt
          have ht := (tau a).isLt
          by_cases hlt : b.val < 2 * h
          · left; refine ⟨rfl, Fin.ext ?_⟩; dsimp only; rw [Nat.mod_eq_of_lt hlt] at hmod; exact hmod
          · right; refine ⟨rfl, Fin.ext ?_⟩; dsimp only
            have hsub : b.val = (b.val - 2 * h) + 2 * h := by omega
            have hmod' : b.val % (2 * h) = b.val - 2 * h := by
              conv_lhs => rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨Nat.mod_eq_of_lt (tau a).isLt, rfl⟩
          · exact ⟨by dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (tau a).isLt], rfl⟩
      rw [hset, Finset.card_pair]
      intro heq
      have hval := congrArg (fun p : Fin (2 * (2 * h)) × Fin (2 * (2 * h)) => p.2.val) heq
      dsimp only at hval
      omega
    have hin_full : ∀ v : Fin (2 * (2 * h)), inDeg Efull v = 2 := by
      intro v
      unfold inDeg
      set y : Fin (2 * h) := ⟨v.val % (2 * h), Nat.mod_lt _ hH_pos⟩
      have hbij : (Efull.filter (fun e => e.2 = v)).card =
          (Finset.univ.filter (fun u : Fin (2 * (2 * h)) => tau u = y)).card := by
        refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
        · intro e he
          simp only [Finset.mem_filter, hEfull_mem, Finset.mem_univ, true_and] at he ⊢
          exact Fin.ext (by dsimp only [y]; rw [← he.2]; exact he.1.symm)
        · intro e₁ he₁ e₂ he₂ hf
          simp only [Finset.mem_filter] at he₁ he₂
          exact Prod.ext hf (he₁.2.trans he₂.2.symm)
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          refine ⟨(u, v), ?_, rfl⟩
          simp only [Finset.mem_filter, hEfull_mem, and_true]
          exact (congrArg Fin.val hu).symm
      rw [hbij, h2to1 y]
    have hEfull_bal : IsBalanced Efull := fun v => (hout_full v).trans (hin_full v).symm
    have hEfull_card : Efull.card = 4 * (2 * h) := by
      have hpart : Efull.card = ∑ u : Fin (2 * (2 * h)), outDeg Efull u := by
        unfold outDeg
        rw [← Finset.card_biUnion]
        · congr 1; ext e; simp
        · intro u₁ _ u₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_filter]
          intro e _ h1 h2; exact hne (h1.symm.trans h2)
      rw [hpart]
      simp_rw [hout_full]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    have hEfull_exp : Efull.sum (fun e => if isExp e.1 = true then 1 else 0) = 2 * (2 * h) := by
      have hpart : Efull.sum (fun e => if isExp e.1 = true then 1 else 0) =
          ∑ u : Fin (2 * (2 * h)), (Efull.filter (fun e => e.1 = u)).sum
            (fun e => if isExp e.1 = true then 1 else 0) := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext e; simp
        · intro u₁ _ u₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_filter]
          intro e _ h1 h2; exact hne (h1.symm.trans h2)
      rw [hpart]
      have hterm : ∀ u : Fin (2 * (2 * h)),
          (Efull.filter (fun e => e.1 = u)).sum (fun e => if isExp e.1 = true then 1 else 0) =
          if isExp u = true then 2 else 0 := by
        intro u
        have hcongr : (Efull.filter (fun e => e.1 = u)).sum (fun e => if isExp e.1 = true then 1 else 0) =
            (Efull.filter (fun e => e.1 = u)).sum (fun _ => if isExp u = true then 1 else 0) :=
          Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_filter.mp he).2])
        rw [hcongr, Finset.sum_const, smul_eq_mul]
        have ho : (Efull.filter (fun e => e.1 = u)).card = 2 := hout_full u
        rw [ho]
        split_ifs <;> ring
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, h50]
      ring
    let C₀ := cycleEdges γ₀
    have hsub₀ : C₀ ⊆ Efull := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcyc₀.2 i⟩
    obtain ⟨hC₀card, hC₀bal, hC₀sum⟩ := cycleEdges_props γ₀ hinj₀ isExp
    have hrem_bal : IsBalanced (Efull \ C₀) := isBalanced_sdiff hsub₀ hEfull_bal hC₀bal
    have hrem_ge := balanced_digraph_exp_ge_half isExp (Efull \ C₀) hrem_bal (fun L' γ' hL' _ hmem' =>
      hall L' γ' ⟨hL', fun i => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hmem' i)).1).2⟩)
    have hcard_sp : (Efull \ C₀).card + C₀.card = Efull.card :=
      Finset.card_sdiff_add_card_eq_card hsub₀
    have hC₀card' : C₀.card = L₀ := hC₀card
    have hC₀sum' : C₀.sum (fun e => if isExp e.1 = true then 1 else 0) = expCount isExp γ₀ := hC₀sum
    have hsum_sp :
        (Efull \ C₀).sum (fun e => if isExp e.1 = true then 1 else 0) +
        C₀.sum (fun e => if isExp e.1 = true then 1 else 0) =
        Efull.sum (fun e => if isExp e.1 = true then 1 else 0) := by
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hsub₀]
    have hge₀ : L₀ ≤ 2 * expCount isExp γ₀ := hall L₀ γ₀ hcyc₀
    omega
  -- Step 2: Pair-Surgery Length Reduction on a shortest cycle with `2 * expCount < L`.
  let Lmin := Nat.find hex_lt_half
  obtain ⟨γ, hcyc, hlt_half⟩ := Nat.find_spec hex_lt_half
  have hpair_inj : Function.Injective (fun i : Fin Lmin => (γ i).val % (2 * h)) := by
    intro i j hij
    by_contra hne
    have hsplit : ∀ a b : Fin Lmin, a.val < b.val → (γ a).val % (2 * h) = (γ b).val % (2 * h) → False := by
      intro a b hab hmod_eq
      set L₁ := b.val - a.val
      set L₂ := Lmin - L₁
      have hL₁ : 1 ≤ L₁ := by omega
      have hL₂ : 1 ≤ L₂ := by have := b.isLt; omega
      let γ₁ : Fin L₁ → Fin (2 * (2 * h)) :=
        fun t => γ ⟨a.val + t.val, by have := t.isLt; have := b.isLt; omega⟩
      have hcyc₁ : IsDirCycle (PairAdj tau) L₁ γ₁ := by
        refine ⟨hL₁, fun t => ?_⟩
        dsimp only [γ₁, finNext]
        by_cases hlast : t.val + 1 < L₁
        · have hmod : (t.val + 1) % L₁ = t.val + 1 := Nat.mod_eq_of_lt hlast
          simp only [hmod]
          have hstep := hcyc.2 ⟨a.val + t.val, by have := b.isLt; omega⟩
          have hnext : finNext (⟨a.val + t.val, by have := b.isLt; omega⟩ : Fin Lmin) =
              ⟨a.val + (t.val + 1), by have := b.isLt; omega⟩ := by
            ext; dsimp only [finNext]
            rw [show a.val + t.val + 1 = a.val + (t.val + 1) by omega]
            exact Nat.mod_eq_of_lt (by have := b.isLt; omega)
          exact hnext ▸ hstep
        · have hteq : t.val + 1 = L₁ := by have := t.isLt; omega
          have hmod : (t.val + 1) % L₁ = 0 := by rw [hteq, Nat.mod_self]
          simp only [hmod, add_zero]
          have hstep : PairAdj tau (γ ⟨a.val + t.val, by have := b.isLt; omega⟩)
              (γ (finNext (⟨a.val + t.val, by have := b.isLt; omega⟩ : Fin Lmin))) := hcyc.2 _
          have hnext : finNext (⟨a.val + t.val, by have := b.isLt; omega⟩ : Fin Lmin) = b := by
            ext; dsimp only [finNext]
            rw [show a.val + t.val + 1 = b.val by omega, Nat.mod_eq_of_lt b.isLt]
          rw [hnext] at hstep
          have ha_eq : (⟨a.val, by omega⟩ : Fin Lmin) = a := Fin.ext rfl
          rw [ha_eq]
          exact hmod_eq.trans hstep
      let γ₂ : Fin L₂ → Fin (2 * (2 * h)) := fun t =>
        if h : t.val < a.val then γ ⟨t.val, by have := a.isLt; omega⟩
        else γ ⟨t.val + L₁, by have := t.isLt; omega⟩
      have hcyc₂ : IsDirCycle (PairAdj tau) L₂ γ₂ := by
        refine ⟨hL₂, fun t => ?_⟩
        dsimp only [γ₂, finNext]
        by_cases hta : t.val + 1 < a.val
        · have hlt1 : t.val < a.val := by omega
          have hmod : (t.val + 1) % L₂ = t.val + 1 :=
            Nat.mod_eq_of_lt (by have := a.isLt; have := b.isLt; omega)
          simp only [hlt1, hmod, hta, ↓reduceDIte]
          have hstep := hcyc.2 ⟨t.val, by have := a.isLt; omega⟩
          have hnext : finNext (⟨t.val, by have := a.isLt; omega⟩ : Fin Lmin) =
              ⟨t.val + 1, by have := a.isLt; omega⟩ := by
            ext; dsimp only [finNext]; exact Nat.mod_eq_of_lt (by have := a.isLt; omega)
          exact hnext ▸ hstep
        · by_cases hteq : t.val + 1 = a.val
          · have hlt1 : t.val < a.val := by omega
            have hmod : (t.val + 1) % L₂ = a.val := by
              rw [hteq]; exact Nat.mod_eq_of_lt (by have := a.isLt; have := b.isLt; omega)
            simp only [hlt1, hmod, lt_irrefl, ↓reduceDIte]
            have hstep : PairAdj tau (γ ⟨t.val, by have := a.isLt; omega⟩)
                (γ (finNext (⟨t.val, by have := a.isLt; omega⟩ : Fin Lmin))) := hcyc.2 _
            have hnext : finNext (⟨t.val, by have := a.isLt; omega⟩ : Fin Lmin) = a := by
              ext; dsimp only [finNext]; rw [hteq, Nat.mod_eq_of_lt a.isLt]
            rw [hnext] at hstep
            have hbe : (⟨a.val + L₁, by have := b.isLt; omega⟩ : Fin Lmin) = b :=
              Fin.ext (by dsimp only [L₁]; omega)
            rw [hbe]
            exact hmod_eq.symm.trans hstep
          · have hge : ¬ (t.val < a.val) := by omega
            by_cases hlast : t.val + 1 < L₂
            · have hmod : (t.val + 1) % L₂ = t.val + 1 := Nat.mod_eq_of_lt hlast
              have hge2 : ¬ (t.val + 1 < a.val) := by omega
              simp only [hge, hmod, hge2, ↓reduceDIte]
              have hstep := hcyc.2 ⟨t.val + L₁, by omega⟩
              have hnext : finNext (⟨t.val + L₁, by omega⟩ : Fin Lmin) =
                  ⟨t.val + 1 + L₁, by omega⟩ := by
                ext; dsimp only [finNext]
                rw [show t.val + L₁ + 1 = t.val + 1 + L₁ by omega]
                exact Nat.mod_eq_of_lt (by omega)
              exact hnext ▸ hstep
            · have htlast : t.val + 1 = L₂ := by have := t.isLt; omega
              have hmod : (t.val + 1) % L₂ = 0 := by rw [htlast, Nat.mod_self]
              have hstep := hcyc.2 ⟨t.val + L₁, by omega⟩
              have hnext : finNext (⟨t.val + L₁, by omega⟩ : Fin Lmin) = ⟨0, by omega⟩ := by
                ext; dsimp only [finNext]
                rw [show t.val + L₁ + 1 = Lmin by omega, Nat.mod_self]
              have hstep' : PairAdj tau (γ ⟨t.val + L₁, by omega⟩) (γ ⟨0, by omega⟩) := hnext ▸ hstep
              by_cases ha0 : 0 < a.val
              · simp only [hge, hmod, ha0, ↓reduceDIte]
                exact hstep'
              · have ha_val : a.val = 0 := by omega
                simp only [hge, hmod, ha0, ↓reduceDIte, zero_add]
                have hbe : (⟨L₁, by have := b.isLt; omega⟩ : Fin Lmin) = b :=
                  Fin.ext (by dsimp only [L₁]; omega)
                have hga : γ a = γ ⟨0, by omega⟩ := congrArg γ (Fin.ext ha_val)
                rw [hbe]
                exact hmod_eq.symm.trans (hga ▸ hstep')
      have hexp_add : expCount isExp γ₁ + expCount isExp γ₂ = expCount isExp γ := by
        change (Finset.univ.filter (fun t : Fin L₁ => isExp (γ₁ t) = true)).card +
            (Finset.univ.filter (fun t : Fin L₂ => isExp (γ₂ t) = true)).card =
            (Finset.univ.filter (fun i : Fin Lmin => isExp (γ i) = true)).card
        let S₁ : Finset (Fin Lmin) :=
          Finset.univ.filter (fun k : Fin Lmin => a.val ≤ k.val ∧ k.val < b.val ∧ isExp (γ k) = true)
        let S₂ : Finset (Fin Lmin) :=
          Finset.univ.filter (fun k : Fin Lmin => ¬ (a.val ≤ k.val ∧ k.val < b.val) ∧ isExp (γ k) = true)
        have hc1 : (Finset.univ.filter (fun t : Fin L₁ => isExp (γ₁ t) = true)).card = S₁.card := by
          refine Finset.card_bij (fun t _ => ⟨a.val + t.val, by have := t.isLt; have := b.isLt; omega⟩)
            ?_ ?_ ?_
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁, γ₁] at ht ⊢
            exact ⟨by omega, by have := t.isLt; omega, ht⟩
          · intro t₁ _ t₂ _ heq
            exact Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; omega)
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁] at hk
            refine ⟨⟨k.val - a.val, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, γ₁]
            have hidx : (⟨a.val + (k.val - a.val), by have := b.isLt; omega⟩ : Fin Lmin) = k :=
              Fin.ext (by dsimp only; omega)
            rw [hidx]
            exact hk.2.2
        have hc2 : (Finset.univ.filter (fun t : Fin L₂ => isExp (γ₂ t) = true)).card = S₂.card := by
          refine Finset.card_bij (fun t _ =>
            if h : t.val < a.val then ⟨t.val, by have := a.isLt; omega⟩
            else ⟨t.val + L₁, by have := t.isLt; omega⟩) ?_ ?_ ?_
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₂, γ₂] at ht ⊢
            split_ifs with hlt
            · simp only [hlt, ↓reduceDIte] at ht
              exact ⟨by dsimp only; omega, ht⟩
            · simp only [hlt, ↓reduceDIte] at ht
              exact ⟨by dsimp only; omega, ht⟩
          · intro t₁ _ t₂ _ heq
            by_cases h1 : t₁.val < a.val <;> by_cases h2 : t₂.val < a.val
            · simp only [h1, h2, ↓reduceDIte] at heq
              have hv := congrArg Fin.val heq; dsimp only at hv
              exact Fin.ext hv
            · simp only [h1, h2, ↓reduceDIte] at heq
              have := congrArg Fin.val heq; dsimp only at this; omega
            · simp only [h1, h2, ↓reduceDIte] at heq
              have := congrArg Fin.val heq; dsimp only at this; omega
            · simp only [h1, h2, ↓reduceDIte] at heq
              have := congrArg Fin.val heq; dsimp only at this
              exact Fin.ext (by omega)
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₂] at hk
            by_cases hka : k.val < a.val
            · refine ⟨⟨k.val, by have := a.isLt; have := b.isLt; omega⟩, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, γ₂, hka, ↓reduceDIte]
                exact hk.2
              · simp only [hka, ↓reduceDIte]
            · have hkb : b.val ≤ k.val := by omega
              refine ⟨⟨k.val - L₁, by have := k.isLt; omega⟩, ?_, ?_⟩
              · have hge : ¬ (k.val - L₁ < a.val) := by omega
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, γ₂, hge, ↓reduceDIte]
                have hidx : (⟨k.val - L₁ + L₁, by have := k.isLt; omega⟩ : Fin Lmin) = k :=
                  Fin.ext (by dsimp only; omega)
                rw [hidx]
                exact hk.2
              · have hge : ¬ (k.val - L₁ < a.val) := by omega
                simp only [hge, ↓reduceDIte]
                exact Fin.ext (by dsimp only; omega)
        rw [hc1, hc2, ← Finset.card_union_of_disjoint]
        · congr 1; ext k
          dsimp only [S₁, S₂]
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and]
          tauto
        · rw [Finset.disjoint_filter]
          intro k _ h1 h2; exact h2.1 ⟨h1.1, h1.2.1⟩
      by_cases h1 : 2 * expCount isExp γ₁ < L₁
      · exact Nat.find_min hex_lt_half (show L₁ < Lmin by have := b.isLt; omega) ⟨γ₁, hcyc₁, h1⟩
      · have h2 : 2 * expCount isExp γ₂ < L₂ := by omega
        exact Nat.find_min hex_lt_half (show L₂ < Lmin by omega) ⟨γ₂, hcyc₂, h2⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hsplit i j hlt hij
    · exact hsplit j i hgt hij.symm
  have hL_le_H : Lmin ≤ 2 * h := by
    have hinj' : Function.Injective
        (fun i : Fin Lmin => (⟨(γ i).val % (2 * h), Nat.mod_lt _ hH_pos⟩ : Fin (2 * h))) :=
      fun i j h => hpair_inj (congrArg Fin.val h)
    have hle := Fintype.card_le_of_injective _ hinj'
    simpa only [Fintype.card_fin] using hle
  -- Step 3: Exact rational ceiling `expCount * (2 h - 1) ≤ Lmin * (h - 1)`.
  have hceil : expCount isExp γ * (2 * h - 1) ≤ Lmin * (h - 1) := by
    set p := expCount isExp γ
    by_cases heven : Lmin % 2 = 0
    · set k := Lmin / 2
      have hLk : Lmin = 2 * k := by omega
      have hpk : p + 1 ≤ k := by omega
      have hkh : k ≤ h := by omega
      rw [hLk]
      have h1 : p * (2 * h - 1) ≤ (k - 1) * (2 * h - 1) := Nat.mul_le_mul_right _ (by omega)
      have h2 : (k - 1) * (2 * h - 1) ≤ 2 * k * (h - 1) := by
        zify [hh, show 1 ≤ 2 * h by omega, show 1 ≤ k by omega]
        nlinarith
      exact h1.trans h2
    · set k := Lmin / 2
      have hLk : Lmin = 2 * k + 1 := by omega
      have hpk : p ≤ k := by omega
      have hkh : k + 1 ≤ h := by omega
      rw [hLk]
      have h1 : p * (2 * h - 1) ≤ k * (2 * h - 1) := Nat.mul_le_mul_right _ hpk
      have h2 : k * (2 * h - 1) ≤ (2 * k + 1) * (h - 1) := by
        zify [hh, show 1 ≤ 2 * h by omega]
        nlinarith
      exact h1.trans h2
  exact ⟨Lmin, γ, hcyc, hL_le_H, hlt_half, hceil⟩

/-- **Theorem 2C(1) (Exact Universal Mod-`2^M` Mixing `50/50` Banach Ceiling):**
For EVERY `M ≥ 2` (`H = 2^(M-1)`, `P = 2^M = 2 H`), EVERY exact `2`-to-`1` target map
`τ : Fin (2 H) → Fin H` (`100%` `m₂`-preserving), and EVERY `50/50` expanding-class indicator
`isExp : Fin (2 H) → Bool` (`#isExp = H`), if the transition digraph `PairAdj τ` is topologically
mixing (indeed, as soon as it admits ANY odd-length cycle), then there exists a directed cycle
`(L, γ)` with:
- `1 ≤ L ≤ 2^(M-1)` (via Pair-Surgery length reduction),
- `2 * expCount isExp γ < L` (strictly below `1/2`), AND
- **`expCount isExp γ * (2^(M-1) - 1) ≤ L * (2^(M-2) - 1)`**, i.e.
  `α_Banach ≤ (2^(M-2) - 1) / (2^(M-1) - 1)`! -/
theorem theorem_mod2M_mixing_50_50_banach_ceiling (M : ℕ) (hM : 2 ≤ M)
    (tau : Fin (2 * 2 ^ (M - 1)) → Fin (2 ^ (M - 1)))
    (h2to1 : ∀ y : Fin (2 ^ (M - 1)), (Finset.univ.filter (fun r => tau r = y)).card = 2)
    (isExp : Fin (2 * 2 ^ (M - 1)) → Bool)
    (h50 : (Finset.univ.filter (fun r => isExp r = true)).card = 2 ^ (M - 1))
    (hodd : ∃ (L : ℕ) (γ : Fin L → Fin (2 * 2 ^ (M - 1))),
      IsDirCycle (PairAdj tau) L γ ∧ L % 2 = 1) :
    ∃ (L : ℕ) (γ : Fin L → Fin (2 * 2 ^ (M - 1))),
      IsDirCycle (PairAdj tau) L γ ∧
      L ≤ 2 ^ (M - 1) ∧
      2 * expCount isExp γ < L ∧
      expCount isExp γ * (2 ^ (M - 1) - 1) ≤ L * (2 ^ (M - 2) - 1) := by
  have hpow : 2 ^ (M - 1) = 2 * 2 ^ (M - 2) := by
    have : M - 1 = (M - 2) + 1 := by omega
    rw [this, pow_succ']
  have hh : 1 ≤ 2 ^ (M - 2) := Nat.one_le_pow _ _ (by decide)
  have hgen : ∀ (H : ℕ) (hH : H = 2 * 2 ^ (M - 2))
      (tau : Fin (2 * H) → Fin H)
      (h2to1 : ∀ y : Fin H, (Finset.univ.filter (fun r => tau r = y)).card = 2)
      (isExp : Fin (2 * H) → Bool)
      (h50 : (Finset.univ.filter (fun r => isExp r = true)).card = H)
      (hodd : ∃ (L : ℕ) (γ : Fin L → Fin (2 * H)), IsDirCycle (PairAdj tau) L γ ∧ L % 2 = 1),
      ∃ (L : ℕ) (γ : Fin L → Fin (2 * H)),
        IsDirCycle (PairAdj tau) L γ ∧
        L ≤ H ∧
        2 * expCount isExp γ < L ∧
        expCount isExp γ * (H - 1) ≤ L * (2 ^ (M - 2) - 1) := by
    intro H hH
    subst hH
    exact mod_2H_mixing_50_50_banach_ceiling (2 ^ (M - 2)) hh
  exact hgen (2 ^ (M - 1)) hpow tau h2to1 isExp h50 hodd

/-- **Corollary (Exact Impossibility for `q = 5` at `mod 4`, `mod 8`, and `mod 16`):**
For EVERY `M ∈ {2, 3, 4}`, EVERY topologically mixing, `100%` `m₂`-preserving, `50/50` mod-`2^M`
map with multiplier multiset `{1/2, 5/2}` admits a directed cycle `(L, γ)` with strictly
contracting multiplier `5 ^ (expCount γ) < 2 ^ L` (negative Banach minimum Lyapunov exponent). -/
theorem corollary_mod4_8_16_no_positive_banach_lyapunov_q5 (M : ℕ)
    (hM : M = 2 ∨ M = 3 ∨ M = 4)
    (tau : Fin (2 * 2 ^ (M - 1)) → Fin (2 ^ (M - 1)))
    (h2to1 : ∀ y : Fin (2 ^ (M - 1)), (Finset.univ.filter (fun r => tau r = y)).card = 2)
    (isExp : Fin (2 * 2 ^ (M - 1)) → Bool)
    (h50 : (Finset.univ.filter (fun r => isExp r = true)).card = 2 ^ (M - 1))
    (hmix : ∃ k : ℕ, 1 ≤ k ∧ ∀ u v : Fin (2 * 2 ^ (M - 1)), ReachableIn (PairAdj tau) k u v) :
    ∃ (L : ℕ) (γ : Fin L → Fin (2 * 2 ^ (M - 1))),
      IsDirCycle (PairAdj tau) L γ ∧ 5 ^ expCount isExp γ < 2 ^ L := by
  have hM2 : 2 ≤ M := by omega
  have hne : Nonempty (Fin (2 * 2 ^ (M - 1))) := ⟨⟨0, by positivity⟩⟩
  have hodd := odd_cycle_of_mixing hmix
  obtain ⟨L, γ, hcyc, _, _, hceil⟩ :=
    theorem_mod2M_mixing_50_50_banach_ceiling M hM2 tau h2to1 isExp h50 hodd
  refine ⟨L, γ, hcyc, ?_⟩
  have hLpos : 1 ≤ L := hcyc.1
  rcases hM with rfl | rfl | rfl
  · norm_num at hceil
    rw [hceil, pow_zero]
    have : 2 ^ 1 ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hLpos
    omega
  · norm_num at hceil
    have hpow : (5 ^ expCount isExp γ) ^ 3 < (2 ^ L) ^ 3 := by
      calc (5 ^ expCount isExp γ) ^ 3
          = 5 ^ (expCount isExp γ * 3) := (pow_mul _ _ _).symm
        _ ≤ 5 ^ L := Nat.pow_le_pow_right (by decide) hceil
        _ < 8 ^ L := Nat.pow_lt_pow_left (by decide) (by omega)
        _ = (2 ^ L) ^ 3 := by rw [← pow_mul, mul_comm L 3, pow_mul]; norm_num
    by_contra hge
    push Not at hge
    have := Nat.pow_le_pow_left hge 3
    omega
  · norm_num at hceil
    have hpow : (5 ^ expCount isExp γ) ^ 7 < (2 ^ L) ^ 7 := by
      calc (5 ^ expCount isExp γ) ^ 7
          = 5 ^ (expCount isExp γ * 7) := (pow_mul _ _ _).symm
        _ ≤ 5 ^ (L * 3) := Nat.pow_le_pow_right (by decide) hceil
        _ = (5 ^ 3) ^ L := by rw [mul_comm L 3, pow_mul]
        _ < (2 ^ 7) ^ L := Nat.pow_lt_pow_left (by decide) (by omega)
        _ = (2 ^ L) ^ 7 := by rw [← pow_mul, mul_comm 7 L, pow_mul]
    by_contra hge
    push Not at hge
    have := Nat.pow_le_pow_left hge 7
    omega

/-- **Sharpness at `P_min(5) = 32` (`M = 5`):** Every directed cycle `(L, γ)` of `T_mix_32`
achieves `7 * L ≤ 15 * expCount γ`, hence strictly positive cycle Lyapunov exponent
`2 ^ L < 5 ^ expCount γ`! -/
theorem T_mix_32_every_cycle_positive_lyapunov (L : ℕ) (γ : Fin L → Fin 32)
    (hcyc : IsDirCycle Edge32 L γ) :
    7 * L ≤ 15 * expCount (fun r : Fin 32 => decide (a32 r = 5)) γ ∧
    2 ^ L < 5 ^ expCount (fun r : Fin 32 => decide (a32 r = 5)) γ := by
  have hLpos : 1 ≤ L := hcyc.1
  let isExp : Fin 32 → Bool := fun r => decide (a32 r = 5)
  let potOf : Fin L → ℤ := fun i => (pot16 ⟨(γ i).val % 16, Nat.mod_lt _ (by decide)⟩ : ℤ)
  have hstep_int : ∀ i : Fin L,
      potOf (finNext i) - potOf i ≤ (if isExp (γ i) = true then (15 : ℤ) else 0) - 7 := by
    intro i
    have hedge : Edge32 (γ i) (γ (finNext i)) := hcyc.2 i
    have hnext : (⟨(γ (finNext i)).val % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = tau32 (γ i) :=
      Fin.ext hedge
    dsimp only [potOf]
    rw [hnext]
    have hb := pot16_step_bound (γ i)
    by_cases ha : a32 (γ i) = 5
    · have h5 : isExp (γ i) = true := by simp [isExp, ha]
      rw [h5]; simp only [↓reduceIte]
      have := hb.1 ha
      omega
    · have ha1 : a32 (γ i) = 1 := by
        unfold a32 at ha ⊢; split_ifs at ha ⊢ <;> omega
      have h1 : isExp (γ i) = false := by simp [isExp, ha]
      rw [h1]; simp only [Bool.false_eq_true, ↓reduceIte]
      have := hb.2 ha1
      omega
  have hsum_le :
      (∑ i : Fin L, (potOf (finNext i) - potOf i)) ≤
      ∑ i : Fin L, ((if isExp (γ i) = true then (15 : ℤ) else 0) - 7) :=
    Finset.sum_le_sum (fun i _ => hstep_int i)
  have htele : (∑ i : Fin L, (potOf (finNext i) - potOf i)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hshift : (∑ i : Fin L, potOf (finNext i)) = ∑ i : Fin L, potOf i :=
      Fintype.sum_bijective finNext (finNext_bijective L) _ _ (fun _ => rfl)
    rw [hshift, sub_self]
  have hrhs : (∑ i : Fin L, ((if isExp (γ i) = true then (15 : ℤ) else 0) - 7)) =
      15 * (expCount isExp γ : ℤ) - 7 * (L : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    unfold expCount
    simp only [nsmul_eq_mul]
    ring
  rw [htele, hrhs] at hsum_le
  have h7_15 : 7 * L ≤ 15 * expCount isExp γ := by omega
  refine ⟨h7_15, ?_⟩
  have hpow : (2 ^ L) ^ 15 < (5 ^ expCount isExp γ) ^ 15 := by
    calc (2 ^ L) ^ 15
        = (2 ^ 15) ^ L := by rw [← pow_mul, mul_comm L 15, pow_mul]
      _ < (5 ^ 7) ^ L := Nat.pow_lt_pow_left (by decide) (by omega)
      _ = 5 ^ (7 * L) := (pow_mul _ _ _).symm
      _ ≤ 5 ^ (15 * expCount isExp γ) := Nat.pow_le_pow_right (by decide) h7_15
      _ = (5 ^ expCount isExp γ) ^ 15 := by rw [mul_comm 15, pow_mul]
  change 2 ^ L < 5 ^ expCount isExp γ
  by_contra hge
  push Not at hge
  have := Nat.pow_le_pow_left hge 15
  omega

end Collatz.Wave245.MixingMod32DivergentMap
