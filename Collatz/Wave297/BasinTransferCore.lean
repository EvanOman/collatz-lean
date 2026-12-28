import Collatz.Statement
import Collatz.Wave250.UnconditionalLowerNatDensityB1Pos
import Collatz.Wave285.CoalescenceGInfSlidingSplitHenselAndQ3Uniqueness
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wave 297 (Module 1): `BasinTransferCore` — Finite & Rate-Coupled Basin Transfer on Frozen `Collatz.iter`

This standalone zero-axiom module (`Collatz.Wave297.BasinTransferCore`) formalizes the complete
`BasinTransferCore` blueprint directly on frozen `Collatz.Statement.iter`, connecting:
- Wave 250 `theorem_unconditional_lower_nat_density_B1_pos` (unconditional positive lower natural
  density `c₀ > 0` of `ReachesOne` on frozen `Collatz.iter`), and
- Wave 285 `theorem_foster_lyapunov_uniform_coalescence_rate` (uniform Foster–Lyapunov coalescence
  rate `1 - c_+^{(δ)}(L) ≤ C₁ log(|δ| + 2) / √L`).

## Headline Theorems (all strictly `[propext, Classical.choice, Quot.sound]`)
1. `theorem_T0_coalPred_mod_invariance`:
   `∀ L q r δ, coalPred_qb 3 1 δ L (2 ^ L * q + r) ↔ coalPred_qb 3 1 δ L r`.
2. `theorem_T1_coalescence_shared_basin`:
   `∀ L x j, 1 ≤ x → coalPred_qb 3 1 (j : ℤ) L (x : ℤ) → (ReachesOne x ↔ ReachesOne (x + j))`.
3. `theorem_T2_finite_basin_transfer_inequality`:
   Pure finite double-counting transfer inequality (zero analysis) bounding short-interval
   `Basin(1)`-to-`Pset` pairs by `H * |Pset ∩ B| + M * ∑_{j=1}^H |bad_j(L)|`.
4. `theorem_T3_basin_transfer_with_foster_lyapunov_rate`:
   Coupling `T2` with Wave 285's Foster–Lyapunov rate to bound the bad-pair term by
   `M * H * 2^L * C₁ * log(H + 2) / √L`.
5. `theorem_dyadic_lower_density_of_prefix_lower_density`:
   Elementary dyadic pigeonhole transferring lower natural density on `[1, X]` to dyadic blocks
   `(Y, 2Y]` in every `[2^(N-m), 2^(N-1)]`, plus unconditional instantiation from Wave 250.
6. `theorem_C1_abstract_basin_transfer_and_specializations`:
   Abstract `Supply`/`Upper` transfer theorem `C1` (zero external number-theory axioms) together
   with explicit instantiations for `(log Y)^{2.1}` short-interval supply (Semiprimes / Primes
   under RH-supply) and Bombieri–Davenport `3/4`-density supply (explicit `δ_B > 3/4` threshold).

**Honest scope note:** `Collatz.Conjecture` (`Collatz/Statement.lean`) remains OPEN and untouched.
No analytic number theory (Matomäki–Teräväinen, Brun–Titchmarsh, Selberg RH, Bombieri–Davenport)
is axiomatized; every analytic input is carried explicitly as a theorem hypothesis.
-/

set_option maxHeartbeats 600000

namespace Collatz.Wave297.BasinTransferCore

open scoped BigOperators Classical
open Collatz.Wave285
  (T_qb T_plus K_qb K_plus isOddBit coalPred_qb c_qb c_plus
   theorem_foster_lyapunov_uniform_coalescence_rate)
open Collatz.Wave250.UnconditionalLowerNatDensityB1Pos
  (theorem_unconditional_lower_nat_density_B1_pos)
open Syracuse3Adic (ReachesOne)

/-! ============================================================================================
## SECTION 1 — T0: MOD-`2^L` INVARIANCE OF `coalPred_qb 3 1`
============================================================================================ -/

private lemma T_plus_add_two_mul (k r : ℤ) :
    T_plus (2 * k + r) = 3 ^ (isOddBit r) * k + T_plus r := by
  unfold T_plus T_qb isOddBit
  have hmod : (2 * k + r) % 2 = r % 2 := by omega
  rw [hmod]
  by_cases hr : r % 2 = 0
  · simp only [hr, ↓reduceIte, pow_zero, one_mul]; omega
  · simp only [hr, ↓reduceIte, pow_one]; omega

private lemma K_plus_zero (x : ℤ) : K_plus 0 x = 0 := by
  simp [K_plus, K_qb]

private lemma K_plus_succ (L : ℕ) (x : ℤ) :
    K_plus (L + 1) x = isOddBit x + K_plus L (T_plus x) := by
  unfold K_plus K_qb T_plus
  rw [Finset.sum_range_succ']
  simp only [Function.iterate_zero_apply, Function.iterate_succ_apply, add_comm]

private lemma T_plus_iter_add_two_pow_mul (L : ℕ) :
    ∀ k r : ℤ,
      K_plus L (2 ^ L * k + r) = K_plus L r ∧
      T_plus^[L] (2 ^ L * k + r) = 3 ^ (K_plus L r) * k + T_plus^[L] r := by
  induction L with
  | zero =>
    intro k r
    simp [K_plus_zero]
  | succ L ih =>
    intro k r
    have hrew : (2 : ℤ) ^ (L + 1) * k + r = 2 * (2 ^ L * k) + r := by
      rw [pow_succ']; ring
    have hbit : isOddBit (2 ^ (L + 1) * k + r) = isOddBit r := by
      rw [hrew]; unfold isOddBit
      have : (2 * (2 ^ L * k) + r) % 2 = r % 2 := by omega
      rw [this]
    have hstep : T_plus (2 ^ (L + 1) * k + r) = 2 ^ L * (3 ^ (isOddBit r) * k) + T_plus r := by
      rw [hrew, T_plus_add_two_mul]; ring
    obtain ⟨hK, hT⟩ := ih (3 ^ (isOddBit r) * k) (T_plus r)
    constructor
    · rw [K_plus_succ, K_plus_succ, hbit, hstep, hK]
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep, hT, K_plus_succ, pow_add]
      ring

/-- **Headline Theorem 1 (`BasinTransferCore` T0 — Class Invariance Mod `2^L`):**
For every horizon `L : ℕ` and all integers `q, r, δ : ℤ`,
`coalPred_qb 3 1 δ L (2 ^ L * q + r) ↔ coalPred_qb 3 1 δ L r`. -/
theorem theorem_T0_coalPred_mod_invariance (L : ℕ) (q r δ : ℤ) :
    coalPred_qb 3 1 δ L (2 ^ L * q + r) ↔ coalPred_qb 3 1 δ L r := by
  unfold coalPred_qb
  change (K_plus L (2 ^ L * q + r) = K_plus L (2 ^ L * q + r + δ) ∧
      T_plus^[L] (2 ^ L * q + r) = T_plus^[L] (2 ^ L * q + r + δ)) ↔
    (K_plus L r = K_plus L (r + δ) ∧ T_plus^[L] r = T_plus^[L] (r + δ))
  have h1 := T_plus_iter_add_two_pow_mul L q r
  have h2 := T_plus_iter_add_two_pow_mul L q (r + δ)
  rw [add_assoc (2 ^ L * q) r δ, h1.1, h2.1, h1.2, h2.2]
  constructor
  · rintro ⟨hK, hT⟩
    refine ⟨hK, ?_⟩
    rw [hK] at hT
    linarith
  · rintro ⟨hK, hT⟩
    refine ⟨hK, ?_⟩
    rw [hK, hT]

private lemma coalPred_mod_two_pow_nat (L x : ℕ) (δ : ℤ) :
    coalPred_qb 3 1 δ L (x : ℤ) ↔ coalPred_qb 3 1 δ L ((x % 2 ^ L : ℕ) : ℤ) := by
  have hdiv : (x : ℤ) = (2 : ℤ) ^ L * ((x / 2 ^ L : ℕ) : ℤ) + ((x % 2 ^ L : ℕ) : ℤ) := by
    have h := congrArg (Nat.cast (R := ℤ)) (Nat.div_add_mod x (2 ^ L))
    push_cast at h
    exact h.symm
  conv_lhs => rw [hdiv]
  exact theorem_T0_coalPred_mod_invariance L ((x / 2 ^ L : ℕ) : ℤ) ((x % 2 ^ L : ℕ) : ℤ) δ

/-! ============================================================================================
## SECTION 2 — T1: COALESCENCE IMPLIES SHARED BASIN MEMBERSHIP ON FROZEN `Collatz.iter`
============================================================================================ -/

private lemma iter_add (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => rw [Nat.succ_add, Collatz.iter, Collatz.iter, ih]

private lemma collatz_iter_one_mem_cycle (t : ℕ) :
    Collatz.iter t 1 = 1 ∨ Collatz.iter t 1 = 2 ∨ Collatz.iter t 1 = 4 := by
  induction t with
  | zero => left; rfl
  | succ t ih =>
    rw [iter_add]
    rcases ih with h | h | h
    · rw [h]; right; right; decide
    · rw [h]; left; decide
    · rw [h]; right; left; decide

private lemma reachesOne_iff_of_iter {t n y : ℕ} (h : Collatz.iter t n = y) :
    ReachesOne n ↔ ReachesOne y := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases htk : t ≤ k
    · refine ⟨k - t, ?_⟩
      have hsum : t + (k - t) = k := by omega
      rw [← h, ← iter_add, hsum, hk]
    · have hkt : k + (t - k) = t := by omega
      have hiter : Collatz.iter t n = Collatz.iter (t - k) (Collatz.iter k n) := by
        rw [← iter_add, hkt]
      have hy : y = Collatz.iter (t - k) 1 := by
        rw [← h, hiter, hk]
      rcases collatz_iter_one_mem_cycle (t - k) with hc | hc | hc
      · exact ⟨0, by rw [hy, hc]; rfl⟩
      · exact ⟨1, by rw [hy, hc]; decide⟩
      · exact ⟨2, by rw [hy, hc]; decide⟩
  · rintro ⟨k, hk⟩
    exact ⟨t + k, by rw [iter_add, h, hk]⟩

private lemma T_plus_nat_eq (n : ℕ) :
    T_plus (n : ℤ) = if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else (((3 * n + 1) / 2 : ℕ) : ℤ) := by
  unfold T_plus T_qb
  have hmod : ((n : ℤ) % 2 = 0) ↔ (n % 2 = 0) := by omega
  by_cases h : n % 2 = 0
  · rw [ite_eq_left (hmod.mpr h), ite_eq_left h]; omega
  · rw [ite_eq_right (fun hc => h (hmod.mp hc)), ite_eq_right h]; omega

private lemma K_plus_succ_nat (L n : ℕ) :
    K_plus (L + 1) (n : ℤ) =
      (if n % 2 = 0 then 0 else 1) + K_plus L (T_plus (n : ℤ)) := by
  rw [K_plus_succ]
  congr 1
  unfold isOddBit
  by_cases h : n % 2 = 0
  · have hz : (n : ℤ) % 2 = 0 := by omega
    simp [h, hz]
  · have hz : (n : ℤ) % 2 ≠ 0 := by omega
    simp [h, hz]

private lemma collatz_iter_of_T_plus (L n : ℕ) :
    ∃ y : ℕ, T_plus^[L] (n : ℤ) = (y : ℤ) ∧ Collatz.iter (L + K_plus L (n : ℤ)) n = y := by
  induction L generalizing n with
  | zero =>
    refine ⟨n, rfl, ?_⟩
    simp [K_plus_zero, Collatz.iter]
  | succ L ih =>
    rw [Function.iterate_succ_apply, K_plus_succ_nat]
    by_cases h : n % 2 = 0
    · have hT : T_plus (n : ℤ) = ((n / 2 : ℕ) : ℤ) := by rw [T_plus_nat_eq, ite_eq_left h]
      rw [hT, ite_eq_left h, zero_add]
      rcases ih (n / 2) with ⟨y, hyT, hyIter⟩
      refine ⟨y, hyT, ?_⟩
      have hstep : Collatz.iter 1 n = n / 2 := by simp [Collatz.iter, Collatz.step, h]
      have hadd : L + 1 + K_plus L ((n / 2 : ℕ) : ℤ) = 1 + (L + K_plus L ((n / 2 : ℕ) : ℤ)) := by omega
      rw [hadd, iter_add, hstep, hyIter]
    · have hT : T_plus (n : ℤ) = (((3 * n + 1) / 2 : ℕ) : ℤ) := by rw [T_plus_nat_eq, ite_eq_right h]
      rw [hT, ite_eq_right h]
      rcases ih ((3 * n + 1) / 2) with ⟨y, hyT, hyIter⟩
      refine ⟨y, hyT, ?_⟩
      have h3e : (3 * n + 1) % 2 = 0 := by omega
      have hstep : Collatz.iter 2 n = (3 * n + 1) / 2 := by
        simp [Collatz.iter, Collatz.step, h, h3e]
      have hadd : L + 1 + (1 + K_plus L (((3 * n + 1) / 2 : ℕ) : ℤ)) =
          2 + (L + K_plus L (((3 * n + 1) / 2 : ℕ) : ℤ)) := by omega
      rw [hadd, iter_add, hstep, hyIter]

/-- **Headline Theorem 2 (`BasinTransferCore` T1 — Coalescence Implies Shared Basin Membership):**
If `x` and `x + j` coalesce at horizon `L` under `T_plus`, then they have identical `ReachesOne`
membership on frozen `Collatz.Statement.iter`. -/
theorem theorem_T1_coalescence_shared_basin (L x j : ℕ) (_hx : 1 ≤ x)
    (hcoal : coalPred_qb 3 1 (j : ℤ) L (x : ℤ)) :
    ReachesOne x ↔ ReachesOne (x + j) := by
  obtain ⟨y₁, hy₁T, hy₁I⟩ := collatz_iter_of_T_plus L x
  obtain ⟨y₂, hy₂T, hy₂I⟩ := collatz_iter_of_T_plus L (x + j)
  have hT_eq : T_plus^[L] (x : ℤ) = T_plus^[L] ((x + j : ℕ) : ℤ) := by
    change (T_qb 3 1)^[L] (x : ℤ) = (T_qb 3 1)^[L] ((x + j : ℕ) : ℤ)
    simpa [Nat.cast_add] using hcoal.2
  have hy_eq : y₁ = y₂ := by
    have : (y₁ : ℤ) = (y₂ : ℤ) := by rw [← hy₁T, ← hy₂T, hT_eq]
    omega
  rw [reachesOne_iff_of_iter hy₁I, reachesOne_iff_of_iter hy₂I, hy_eq]

/-! ============================================================================================
## SECTION 3 — T2 & T3: FINITE TRANSFER INEQUALITY AND FOSTER–LYAPUNOV RATE COUPLING
============================================================================================ -/

private lemma card_filter_split {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

/-- **Headline Theorem 3 (`BasinTransferCore` T2 — Elementary Finite Transfer Inequality):**
For any `L H Y M : ℕ` and any finite target set `Pset : Finset ℕ` whose residue classes mod `2^L`
each have cardinality at most `M`,
```
#{ (x, j) ∈ ((Y, 2Y] ∩ B) × [1, H] : x + j ∈ Pset }
  ≤ H * |Pset ∩ B| + M * ∑_{j=1}^H #{ r < 2^L : ¬ coalPred_qb 3 1 j L r }.
```
Pure finite combinatorics (zero analysis). -/
theorem theorem_T2_finite_basin_transfer_inequality
    (L H Y M : ℕ) (Pset : Finset ℕ)
    (hM : ∀ a < 2 ^ L, (Pset.filter (fun n => n % 2 ^ L = a)).card ≤ M) :
    (((Finset.Ioc Y (2 * Y)).filter ReachesOne ×ˢ Finset.Icc 1 H).filter
        (fun p : ℕ × ℕ => p.1 + p.2 ∈ Pset)).card ≤
      H * (Pset.filter ReachesOne).card +
        M * ∑ j ∈ Finset.Icc 1 H,
          ((Finset.range (2 ^ L)).filter (fun r : ℕ => ¬ coalPred_qb 3 1 (j : ℤ) L (r : ℤ))).card := by
  set S := ((Finset.Ioc Y (2 * Y)).filter ReachesOne ×ˢ Finset.Icc 1 H).filter
      (fun p : ℕ × ℕ => p.1 + p.2 ∈ Pset)
  set good := S.filter (fun p => coalPred_qb 3 1 (p.2 : ℤ) L (p.1 : ℤ))
  set bad := S.filter (fun p => ¬ coalPred_qb 3 1 (p.2 : ℤ) L (p.1 : ℤ))
  have hsplit : S.card = good.card + bad.card :=
    (card_filter_split S (fun p : ℕ × ℕ => coalPred_qb 3 1 (p.2 : ℤ) L (p.1 : ℤ))).symm
  -- Bound 1: good pairs inject into (Pset ∩ B) × [1, H] via (x, j) ↦ (x + j, j)
  have hgood : good.card ≤ H * (Pset.filter ReachesOne).card := by
    have hinj : Set.InjOn (fun p : ℕ × ℕ => (p.1 + p.2, p.2)) (good : Set (ℕ × ℕ)) := by
      intro p₁ _ p₂ _ heq
      dsimp only at heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact Prod.ext (by omega) h2
    have himg : good.image (fun p : ℕ × ℕ => (p.1 + p.2, p.2)) ⊆
        (Pset.filter ReachesOne) ×ˢ Finset.Icc 1 H := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hpS, hpCoal⟩
      rcases Finset.mem_filter.mp hpS with ⟨hpProd, hpP⟩
      rcases Finset.mem_product.mp hpProd with ⟨hpX, hpJ⟩
      rcases Finset.mem_filter.mp hpX with ⟨hpIoc, hpB⟩
      have hx1 : 1 ≤ p.1 := by
        have := (Finset.mem_Ioc.mp hpIoc).1; omega
      have hBj : ReachesOne (p.1 + p.2) :=
        (theorem_T1_coalescence_shared_basin L p.1 p.2 hx1 hpCoal).mp hpB
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hpP, hBj⟩, hpJ⟩
    have hIcc : (Finset.Icc 1 H).card = H := by rw [Nat.card_Icc]; omega
    calc good.card
        = (good.image (fun p : ℕ × ℕ => (p.1 + p.2, p.2))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Pset.filter ReachesOne) ×ˢ Finset.Icc 1 H).card := Finset.card_le_card himg
      _ = (Pset.filter ReachesOne).card * (Finset.Icc 1 H).card := Finset.card_product _ _
      _ = H * (Pset.filter ReachesOne).card := by rw [hIcc, mul_comm]
  -- Bound 2: bad pairs partitioned by (j, x % 2^L)
  have hbad : bad.card ≤
      M * ∑ j ∈ Finset.Icc 1 H,
        ((Finset.range (2 ^ L)).filter (fun r : ℕ => ¬ coalPred_qb 3 1 (j : ℤ) L (r : ℤ))).card := by
    have h2pos : 0 < 2 ^ L := Nat.pos_of_ne_zero (by positivity)
    have hpart_j : bad.card = ∑ j ∈ Finset.Icc 1 H, (bad.filter (fun p => p.2 = j)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hp
          refine ⟨p.2, ?_, hp, rfl⟩
          exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
        · rintro ⟨j, _, hp, _⟩; exact hp
      · intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    rw [hpart_j, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    set bad_j := bad.filter (fun p => p.2 = j)
    set R_j := (Finset.range (2 ^ L)).filter (fun r : ℕ => ¬ coalPred_qb 3 1 (j : ℤ) L (r : ℤ))
    have hpart_r : bad_j.card = ∑ r ∈ R_j, (bad_j.filter (fun p => p.1 % 2 ^ L = r)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hp
          rcases Finset.mem_filter.mp hp with ⟨hpBad, hpJ⟩
          rcases Finset.mem_filter.mp hpBad with ⟨_, hpNotCoal⟩
          refine ⟨p.1 % 2 ^ L, ?_, hp, rfl⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ h2pos), ?_⟩
          rw [← coalPred_mod_two_pow_nat, ← hpJ]
          exact hpNotCoal
        · rintro ⟨r, _, hp, _⟩; exact hp
      · intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    rw [hpart_r]
    calc ∑ r ∈ R_j, (bad_j.filter (fun p => p.1 % 2 ^ L = r)).card
        ≤ ∑ _r ∈ R_j, M := by
          refine Finset.sum_le_sum fun r hr => ?_
          set slice := bad_j.filter (fun p => p.1 % 2 ^ L = r)
          have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 + j) (slice : Set (ℕ × ℕ)) := by
            intro p₁ hp₁ p₂ hp₂ heq
            dsimp only at heq
            have hJ1 : p₁.2 = j := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
            have hJ2 : p₂.2 = j := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
            exact Prod.ext (by omega) (hJ1.trans hJ2.symm)
          have himg : slice.image (fun p : ℕ × ℕ => p.1 + j) ⊆
              Pset.filter (fun n => n % 2 ^ L = (r + j) % 2 ^ L) := by
            intro n hn
            rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
            rcases Finset.mem_filter.mp hp with ⟨hpBadJ, hpMod⟩
            rcases Finset.mem_filter.mp hpBadJ with ⟨hpBad, hpJ⟩
            rcases Finset.mem_filter.mp hpBad with ⟨hpS, _⟩
            rcases Finset.mem_filter.mp hpS with ⟨_, hpP⟩
            refine Finset.mem_filter.mpr ⟨by rwa [hpJ] at hpP, ?_⟩
            rw [Nat.add_mod, hpMod, Nat.add_mod_mod]
          calc slice.card
              = (slice.image (fun p : ℕ × ℕ => p.1 + j)).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Pset.filter (fun n => n % 2 ^ L = (r + j) % 2 ^ L)).card := Finset.card_le_card himg
            _ ≤ M := hM ((r + j) % 2 ^ L) (Nat.mod_lt _ h2pos)
      _ = M * R_j.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- **Headline Theorem 4 (`BasinTransferCore` T3 — Transfer Inequality Coupled with Foster–Lyapunov Rate):**
Combining `T2` with Wave 285 `theorem_foster_lyapunov_uniform_coalescence_rate`, there is an
absolute constant `C₁ > 0` such that for all `L ≥ 1`, `H Y M : ℕ`, and `Pset : Finset ℕ` with every
residue class mod `2^L` having size `≤ M`:
```
#{ (x, j) ∈ ((Y, 2Y] ∩ B) × [1, H] : x + j ∈ Pset }
  ≤ H * |Pset ∩ B| + M * H * 2^L * C₁ * log(H + 2) / √L.
``` -/
theorem theorem_T3_basin_transfer_with_foster_lyapunov_rate :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (L H Y M : ℕ) (Pset : Finset ℕ), 1 ≤ L →
        (∀ a < 2 ^ L, (Pset.filter (fun n => n % 2 ^ L = a)).card ≤ M) →
        ((((Finset.Ioc Y (2 * Y)).filter ReachesOne ×ˢ Finset.Icc 1 H).filter
            (fun p : ℕ × ℕ => p.1 + p.2 ∈ Pset)).card : ℝ) ≤
          (H : ℝ) * ((Pset.filter ReachesOne).card : ℝ) +
            (M : ℝ) * (H : ℝ) * (2 ^ L : ℝ) * C₁ * Real.log ((H : ℝ) + 2) / Real.sqrt (L : ℝ) := by
  obtain ⟨C₁, hC₁_pos, hFL⟩ := theorem_foster_lyapunov_uniform_coalescence_rate
  refine ⟨C₁, hC₁_pos, fun L H Y M Pset hL hM => ?_⟩
  have hT2 := theorem_T2_finite_basin_transfer_inequality L H Y M Pset hM
  have hT2R : ((((Finset.Ioc Y (2 * Y)).filter ReachesOne ×ˢ Finset.Icc 1 H).filter
        (fun p : ℕ × ℕ => p.1 + p.2 ∈ Pset)).card : ℝ) ≤
      (H : ℝ) * ((Pset.filter ReachesOne).card : ℝ) +
        (M : ℝ) * ∑ j ∈ Finset.Icc 1 H,
          (((Finset.range (2 ^ L)).filter (fun r : ℕ => ¬ coalPred_qb 3 1 (j : ℤ) L (r : ℤ))).card : ℝ) := by
    exact_mod_cast hT2
  have h2pos : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
  have hsum_bd : ∑ j ∈ Finset.Icc 1 H,
        (((Finset.range (2 ^ L)).filter (fun r : ℕ => ¬ coalPred_qb 3 1 (j : ℤ) L (r : ℤ))).card : ℝ) ≤
      (H : ℝ) * (2 ^ L : ℝ) * C₁ * Real.log ((H : ℝ) + 2) / Real.sqrt (L : ℝ) := by
    calc ∑ j ∈ Finset.Icc 1 H,
            (((Finset.range (2 ^ L)).filter (fun r : ℕ => ¬ coalPred_qb 3 1 (j : ℤ) L (r : ℤ))).card : ℝ)
        ≤ ∑ _j ∈ Finset.Icc 1 H,
            ((2 ^ L : ℝ) * C₁ * Real.log ((H : ℝ) + 2) / Real.sqrt (L : ℝ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hjH : j ≤ H := (Finset.mem_Icc.mp hj).2
          have hj_ne : (j : ℤ) ≠ 0 := by omega
          have hcard_comp :
              (((Finset.range (2 ^ L)).filter (fun r : ℕ => ¬ coalPred_qb 3 1 (j : ℤ) L (r : ℤ))).card : ℝ) =
              (2 ^ L : ℝ) * (1 - c_plus (j : ℤ) L) := by
            have hadd := card_filter_split (Finset.range (2 ^ L))
              (fun r : ℕ => coalPred_qb 3 1 (j : ℤ) L (r : ℤ))
            rw [Finset.card_range] at hadd
            have haddR : (((Finset.range (2 ^ L)).filter (fun r : ℕ => coalPred_qb 3 1 (j : ℤ) L (r : ℤ))).card : ℝ) +
                (((Finset.range (2 ^ L)).filter (fun r : ℕ => ¬ coalPred_qb 3 1 (j : ℤ) L (r : ℤ))).card : ℝ) =
                (2 ^ L : ℝ) := by exact_mod_cast hadd
            unfold c_plus c_qb
            field_simp [ne_of_gt h2pos]
            linarith
          rw [hcard_comp]
          have hrate := (hFL L hL (j : ℤ) hj_ne).2.2
          have habs : |((j : ℤ) : ℝ)| = (j : ℝ) := by simp
          rw [habs] at hrate
          have hlog : Real.log ((j : ℝ) + 2) ≤ Real.log ((H : ℝ) + 2) :=
            Real.log_le_log (by positivity) (by exact_mod_cast (by omega : j + 2 ≤ H + 2))
          have hstep : 1 - c_plus (j : ℤ) L ≤ C₁ * Real.log ((H : ℝ) + 2) / Real.sqrt (L : ℝ) :=
            le_trans hrate (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog hC₁_pos.le) (Real.sqrt_nonneg _))
          calc (2 ^ L : ℝ) * (1 - c_plus (j : ℤ) L)
              ≤ (2 ^ L : ℝ) * (C₁ * Real.log ((H : ℝ) + 2) / Real.sqrt (L : ℝ)) :=
                mul_le_mul_of_nonneg_left hstep h2pos.le
            _ = (2 ^ L : ℝ) * C₁ * Real.log ((H : ℝ) + 2) / Real.sqrt (L : ℝ) := by ring
      _ = (H : ℝ) * (2 ^ L : ℝ) * C₁ * Real.log ((H : ℝ) + 2) / Real.sqrt (L : ℝ) := by
          have hIcc : (Finset.Icc 1 H).card = H := by rw [Nat.card_Icc]; omega
          rw [Finset.sum_const, hIcc, nsmul_eq_mul]; ring
  calc ((((Finset.Ioc Y (2 * Y)).filter ReachesOne ×ˢ Finset.Icc 1 H).filter
          (fun p : ℕ × ℕ => p.1 + p.2 ∈ Pset)).card : ℝ)
      ≤ (H : ℝ) * ((Pset.filter ReachesOne).card : ℝ) +
          (M : ℝ) * ∑ j ∈ Finset.Icc 1 H,
            (((Finset.range (2 ^ L)).filter (fun r : ℕ => ¬ coalPred_qb 3 1 (j : ℤ) L (r : ℤ))).card : ℝ) := hT2R
    _ ≤ (H : ℝ) * ((Pset.filter ReachesOne).card : ℝ) +
          (M : ℝ) * ((H : ℝ) * (2 ^ L : ℝ) * C₁ * Real.log ((H : ℝ) + 2) / Real.sqrt (L : ℝ)) := by
        gcongr
    _ = (H : ℝ) * ((Pset.filter ReachesOne).card : ℝ) +
          (M : ℝ) * (H : ℝ) * (2 ^ L : ℝ) * C₁ * Real.log ((H : ℝ) + 2) / Real.sqrt (L : ℝ) := by ring

/-! ============================================================================================
## SECTION 4 — DYADIC BLOCK LOWER DENSITY TRANSFER (CYCLE 7 §1 + WAVE 250 UNCONDITIONAL)
============================================================================================ -/

private lemma card_Icc_filter_dyadic_decomp (B : ℕ → Prop) (N m : ℕ) (hm : m ≤ N) :
    ((Finset.Icc 1 (2 ^ N)).filter B).card =
      ((Finset.Icc 1 (2 ^ (N - m))).filter B).card +
        ∑ i ∈ Finset.range m, ((Finset.Ioc (2 ^ (N - m + i)) (2 * 2 ^ (N - m + i))).filter B).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmN : m ≤ N := by omega
    have hsplit : Finset.Icc 1 (2 ^ (N - m)) =
        Finset.Icc 1 (2 ^ (N - (m + 1))) ∪ Finset.Ioc (2 ^ (N - (m + 1))) (2 * 2 ^ (N - (m + 1))) := by
      have hpow : 2 * 2 ^ (N - (m + 1)) = 2 ^ (N - m) := by
        rw [← pow_succ', show N - (m + 1) + 1 = N - m by omega]
      rw [hpow]; ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      have h1 : 1 ≤ 2 ^ (N - (m + 1)) := Nat.one_le_pow _ _ (by decide)
      omega
    have hdisj : Disjoint (Finset.Icc 1 (2 ^ (N - (m + 1))))
        (Finset.Ioc (2 ^ (N - (m + 1))) (2 * 2 ^ (N - (m + 1)))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have := (Finset.mem_Icc.mp hx1).2
      have := (Finset.mem_Ioc.mp hx2).1
      omega
    have hcard_step : ((Finset.Icc 1 (2 ^ (N - m))).filter B).card =
        ((Finset.Icc 1 (2 ^ (N - (m + 1)))).filter B).card +
          ((Finset.Ioc (2 ^ (N - (m + 1))) (2 * 2 ^ (N - (m + 1)))).filter B).card := by
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)]
    rw [ih hmN, hcard_step, add_assoc, Finset.sum_range_succ']
    have hsum_eq :
        ∑ i ∈ Finset.range m, ((Finset.Ioc (2 ^ (N - (m + 1) + (i + 1))) (2 * 2 ^ (N - (m + 1) + (i + 1)))).filter B).card =
        ∑ i ∈ Finset.range m, ((Finset.Ioc (2 ^ (N - m + i)) (2 * 2 ^ (N - m + i))).filter B).card := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have heq : N - (m + 1) + (i + 1) = N - m + i := by omega
      rw [heq]
    rw [hsum_eq, add_zero]
    omega

private lemma sum_two_pow_dyadic (a m : ℕ) :
    ∑ i ∈ Finset.range m, (2 ^ (a + i) : ℝ) = (2 ^ (a + m) : ℝ) - (2 ^ a : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show a + (m + 1) = (a + m) + 1 by omega, pow_succ]
    ring

/-- **Headline Theorem 5 (`BasinTransferCore` — Dyadic Lower Density Lemma + Wave 250 Unconditional Discharge):**
1. For ANY predicate `B : ℕ → Prop` with uniform lower natural density `c > 0` on `[1, X]`,
   and ANY margin `δ > 0`, there exists `m : ℕ` such that for EVERY `N ≥ m`, there exists a
   dyadic scale `Y ∈ [2^(N - m), 2^(N - 1)]` with `(c - δ) * Y ≤ #{n ∈ (Y, 2Y] : B n}`.
2. Unconditionally (via Wave 250 `theorem_unconditional_lower_nat_density_B1_pos`), there exists
   `c₀ > 0` such that for EVERY `δ > 0`, there exists `m : ℕ` such that for EVERY `N ≥ m`,
   there exists `Y ∈ [2^(N - m), 2^(N - 1)]` with `(c₀ - δ) * Y ≤ #{n ∈ (Y, 2Y] : ReachesOne n}`. -/
theorem theorem_dyadic_lower_density_of_prefix_lower_density :
    (∀ (B : ℕ → Prop) (c : ℝ), 0 < c →
      (∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ≤ (((Finset.Icc 1 X).filter B).card : ℝ)) →
      ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, 1 ≤ m ∧ ∀ N : ℕ, m ≤ N →
        ∃ Y : ℕ, 2 ^ (N - m) ≤ Y ∧ Y ≤ 2 ^ (N - 1) ∧
          (c - δ) * (Y : ℝ) ≤ (((Finset.Ioc Y (2 * Y)).filter B).card : ℝ)) ∧
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, 1 ≤ m ∧ ∀ N : ℕ, m ≤ N →
      ∃ Y : ℕ, 2 ^ (N - m) ≤ Y ∧ Y ≤ 2 ^ (N - 1) ∧
        (c₀ - δ) * (Y : ℝ) ≤ (((Finset.Ioc Y (2 * Y)).filter ReachesOne).card : ℝ)) := by
  have hgen : ∀ (B : ℕ → Prop) (c : ℝ), 0 < c →
      (∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ≤ (((Finset.Icc 1 X).filter B).card : ℝ)) →
      ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, 1 ≤ m ∧ ∀ N : ℕ, m ≤ N →
        ∃ Y : ℕ, 2 ^ (N - m) ≤ Y ∧ Y ≤ 2 ^ (N - 1) ∧
          (c - δ) * (Y : ℝ) ≤ (((Finset.Ioc Y (2 * Y)).filter B).card : ℝ) := by
    intro B c hc hB δ hδ
    obtain ⟨m0, hm0⟩ := exists_nat_gt (1 / δ)
    set m := max m0 1
    have hm1 : 1 ≤ m := le_max_right _ _
    have h2m_gt : 1 / δ < (2 ^ m : ℝ) := by
      have hlt : (m : ℝ) < (2 ^ m : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
      have hm0_le : (m0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left m0 1
      linarith
    have hinv_le : (1 : ℝ) ≤ δ * (2 ^ m : ℝ) := by
      have h := mul_lt_mul_of_pos_left h2m_gt hδ
      rw [mul_one_div_cancel (ne_of_gt hδ)] at h
      exact h.le
    refine ⟨m, hm1, fun N hN => ?_⟩
    have hX1 : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by decide)
    have hlow := hB (2 ^ N) hX1
    have hdecomp := card_Icc_filter_dyadic_decomp B N m hN
    have hdecompR : (((Finset.Icc 1 (2 ^ N)).filter B).card : ℝ) =
        (((Finset.Icc 1 (2 ^ (N - m))).filter B).card : ℝ) +
          ∑ i ∈ Finset.range m, (((Finset.Ioc (2 ^ (N - m + i)) (2 * 2 ^ (N - m + i))).filter B).card : ℝ) := by
      exact_mod_cast hdecomp
    have hhead_le : (((Finset.Icc 1 (2 ^ (N - m))).filter B).card : ℝ) ≤ (2 ^ (N - m) : ℝ) := by
      have hle : ((Finset.Icc 1 (2 ^ (N - m))).filter B).card ≤ (Finset.Icc 1 (2 ^ (N - m))).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [Nat.card_Icc] at hle
      have hsub : 2 ^ (N - m) + 1 - 1 = 2 ^ (N - m) := Nat.add_sub_cancel (2 ^ (N - m)) 1
      rw [hsub] at hle
      exact_mod_cast hle
    have h2N : (2 ^ N : ℝ) = (2 ^ (N - m) : ℝ) * (2 ^ m : ℝ) := by
      rw [← pow_add, show N - m + m = N by omega]
    have hhead_δ : (2 ^ (N - m) : ℝ) ≤ δ * (2 ^ N : ℝ) := by
      rw [h2N]
      calc (2 ^ (N - m) : ℝ) = (2 ^ (N - m) : ℝ) * 1 := by ring
        _ ≤ (2 ^ (N - m) : ℝ) * (δ * (2 ^ m : ℝ)) := mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = δ * ((2 ^ (N - m) : ℝ) * (2 ^ m : ℝ)) := by ring
    have hsum_ge : (c - δ) * (2 ^ N : ℝ) ≤
        ∑ i ∈ Finset.range m, (((Finset.Ioc (2 ^ (N - m + i)) (2 * 2 ^ (N - m + i))).filter B).card : ℝ) := by
      have h2Ncast : ((2 ^ N : ℕ) : ℝ) = (2 ^ N : ℝ) := by norm_cast
      rw [h2Ncast] at hlow
      linarith
    have hsum_len : ∑ i ∈ Finset.range m, (2 ^ (N - m + i) : ℝ) ≤ (2 ^ N : ℝ) := by
      rw [sum_two_pow_dyadic (N - m) m, show N - m + m = N by omega]
      have : (0 : ℝ) ≤ (2 ^ (N - m) : ℝ) := by positivity
      linarith
    -- By averaging, at least one i ∈ range m achieves ≥ (c - δ) * 2^(N - m + i)
    by_contra hcontra
    push Not at hcontra
    have hlt_all : ∀ i ∈ Finset.range m,
        (((Finset.Ioc (2 ^ (N - m + i)) (2 * 2 ^ (N - m + i))).filter B).card : ℝ) <
          (c - δ) * (2 ^ (N - m + i) : ℝ) := by
      intro i hi
      have him : i < m := Finset.mem_range.mp hi
      have hlo : 2 ^ (N - m) ≤ 2 ^ (N - m + i) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hhi : 2 ^ (N - m + i) ≤ 2 ^ (N - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hbad := hcontra (2 ^ (N - m + i)) hlo hhi
      simpa using hbad
    have hne : (Finset.range m).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hsum_lt : ∑ i ∈ Finset.range m,
          (((Finset.Ioc (2 ^ (N - m + i)) (2 * 2 ^ (N - m + i))).filter B).card : ℝ) <
        ∑ i ∈ Finset.range m, (c - δ) * (2 ^ (N - m + i) : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hne hlt_all
    rw [← Finset.mul_sum] at hsum_lt
    by_cases hcd : 0 ≤ c - δ
    · have := mul_le_mul_of_nonneg_left hsum_len hcd
      linarith
    · have h0 : (0 : ℝ) ≤ ∑ i ∈ Finset.range m,
          (((Finset.Ioc (2 ^ (N - m + i)) (2 * 2 ^ (N - m + i))).filter B).card : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hneg : (c - δ) * ∑ i ∈ Finset.range m, (2 ^ (N - m + i) : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hcd) (Finset.sum_nonneg fun _ _ => by positivity)
      linarith
  refine ⟨hgen, ?_⟩
  obtain ⟨c₀, hc₀_pos, hB1⟩ := theorem_unconditional_lower_nat_density_B1_pos
  exact ⟨c₀, hc₀_pos, hgen ReachesOne c₀ hc₀_pos hB1⟩

/-! ============================================================================================
## SECTION 5 — ABSTRACT `Supply` / `Upper` TRANSFER THEOREM `C1` & SPECIALIZATIONS
============================================================================================ -/

/-- Abstract short-interval supply hypothesis on dyadic block `(Y, 2Y]` (zero number-theory axioms):
all but at most `ε * Y` integers `x ∈ (Y, 2Y]` have at least `G` elements of `Pset` in `(x, x + H]`. -/
structure BasinSupplyAt (Pset : Finset ℕ) (Y H G : ℕ) (ε : ℝ) : Prop where
  hε_nonneg : 0 ≤ ε
  hH_pos : 1 ≤ H
  hG_pos : 1 ≤ G
  hExcept : (((Finset.Ioc Y (2 * Y)).filter
      (fun x => ((Finset.Icc 1 H).filter (fun j => x + j ∈ Pset)).card < G)).card : ℝ) ≤ ε * (Y : ℝ)

/-- Abstract mod-`2^L` upper-bound hypothesis on `Pset` (e.g., Brun–Titchmarsh):
every residue class mod `2^L` in `Pset` has cardinality at most `M`. -/
structure BasinUpperAt (Pset : Finset ℕ) (L M : ℕ) : Prop where
  hL_pos : 1 ≤ L
  hClass : ∀ a < 2 ^ L, (Pset.filter (fun n => n % 2 ^ L = a)).card ≤ M

/-- Elementary lower bound on `(B ∩ (Y, 2Y])`-to-`Pset` short-interval pairs from `BasinSupplyAt`. -/
private lemma pair_count_lower_of_supply
    {Pset : Finset ℕ} {Y H G : ℕ} {ε δB : ℝ}
    (hSup : BasinSupplyAt Pset Y H G ε)
    (hBasin : δB * (Y : ℝ) ≤ (((Finset.Ioc Y (2 * Y)).filter ReachesOne).card : ℝ)) :
    (δB - ε) * (G : ℝ) * (Y : ℝ) ≤
      ((((Finset.Ioc Y (2 * Y)).filter ReachesOne ×ˢ Finset.Icc 1 H).filter
          (fun p : ℕ × ℕ => p.1 + p.2 ∈ Pset)).card : ℝ) := by
  set Bset := (Finset.Ioc Y (2 * Y)).filter ReachesOne
  set Eset := (Finset.Ioc Y (2 * Y)).filter
      (fun x => ((Finset.Icc 1 H).filter (fun j => x + j ∈ Pset)).card < G)
  set GoodB := Bset.filter (fun x => G ≤ ((Finset.Icc 1 H).filter (fun j => x + j ∈ Pset)).card)
  set BadB := Bset.filter (fun x => ((Finset.Icc 1 H).filter (fun j => x + j ∈ Pset)).card < G)
  have hBsplit : Bset.card = GoodB.card + BadB.card := by
    have h := card_filter_split Bset
      (fun x => G ≤ ((Finset.Icc 1 H).filter (fun j => x + j ∈ Pset)).card)
    have hneg : Bset.filter (fun x => ¬ G ≤ ((Finset.Icc 1 H).filter (fun j => x + j ∈ Pset)).card) = BadB := by
      ext x; simp [BadB]
    rw [hneg] at h; exact h.symm
  have hBadB_le : BadB.card ≤ Eset.card := by
    refine Finset.card_le_card fun x hx => ?_
    rcases Finset.mem_filter.mp hx with ⟨hxB, hxLt⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxB).1, hxLt⟩
  have hGoodB_ge : (δB - ε) * (Y : ℝ) ≤ (GoodB.card : ℝ) := by
    have h1 : (Bset.card : ℝ) = (GoodB.card : ℝ) + (BadB.card : ℝ) := by exact_mod_cast hBsplit
    have h2 : (BadB.card : ℝ) ≤ (Eset.card : ℝ) := by exact_mod_cast hBadB_le
    have h3 : (Eset.card : ℝ) ≤ ε * (Y : ℝ) := hSup.hExcept
    linarith
  -- Double count pairs by x ∈ Bset
  have hpair_eq : ((Bset ×ˢ Finset.Icc 1 H).filter (fun p : ℕ × ℕ => p.1 + p.2 ∈ Pset)).card =
      ∑ x ∈ Bset, ((Finset.Icc 1 H).filter (fun j => x + j ∈ Pset)).card := by
    have hbi : (Bset ×ˢ Finset.Icc 1 H).filter (fun p : ℕ × ℕ => p.1 + p.2 ∈ Pset) =
        Bset.biUnion (fun x => ((Finset.Icc 1 H).filter (fun j => x + j ∈ Pset)).map
          ⟨fun j => (x, j), fun _ _ h => congrArg Prod.snd h⟩) := by
      ext ⟨x, j⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
      constructor
      · rintro ⟨⟨hx, hj⟩, hp⟩; exact ⟨x, hx, j, ⟨hj, hp⟩, rfl⟩
      · rintro ⟨x', hx', j', ⟨hj', hp'⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨⟨hx', hj'⟩, hp'⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun x _ => Finset.card_map _
    · intro x₁ _ x₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_map.mp hp1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_map.mp hp2 with ⟨j₂, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
  have hsum_ge : GoodB.card * G ≤
      ∑ x ∈ Bset, ((Finset.Icc 1 H).filter (fun j => x + j ∈ Pset)).card := by
    calc GoodB.card * G
        = ∑ _x ∈ GoodB, G := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ GoodB, ((Finset.Icc 1 H).filter (fun j => x + j ∈ Pset)).card :=
          Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x ∈ Bset, ((Finset.Icc 1 H).filter (fun j => x + j ∈ Pset)).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  rw [hpair_eq]
  have hsum_geR : (GoodB.card : ℝ) * (G : ℝ) ≤
      ((∑ x ∈ Bset, ((Finset.Icc 1 H).filter (fun j => x + j ∈ Pset)).card : ℕ) : ℝ) := by
    exact_mod_cast hsum_ge
  have hG_nonneg : (0 : ℝ) ≤ (G : ℝ) := Nat.cast_nonneg G
  calc (δB - ε) * (G : ℝ) * (Y : ℝ)
      = ((δB - ε) * (Y : ℝ)) * (G : ℝ) := by ring
    _ ≤ (GoodB.card : ℝ) * (G : ℝ) := mul_le_mul_of_nonneg_right hGoodB_ge hG_nonneg
    _ ≤ ((∑ x ∈ Bset, ((Finset.Icc 1 H).filter (fun j => x + j ∈ Pset)).card : ℕ) : ℝ) := hsum_geR

/-- Elementary log-over-sqrt-log decay lemma: for any `α > 0`, `log u ≤ u ^ α / α` for `u > 0`,
giving `log (C * (log Y)^β + 2) / √(c_L * log Y) → 0` as `Y → ∞` with zero heavy asymptotics. -/
private lemma log_le_rpow_div {u α : ℝ} (hu : 0 < u) (hα : 0 < α) :
    Real.log u ≤ u ^ α / α := by
  have h1 : Real.log (u ^ α) ≤ u ^ α - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu α)
  rw [Real.log_rpow hu] at h1
  have h2 : α * Real.log u ≤ u ^ α := by linarith
  exact (le_div_iff₀' hα).mpr h2

/-- **Headline Theorem 6 (`BasinTransferCore` C1 — Abstract Transfer Theorem & Concrete Parameter Specializations):**
There exists an absolute constant `C₁ > 0` (from Wave 285) and an unconditional positive density
`c₀ > 0` (from Wave 250) such that:
1. **Finite Pointwise Transfer:** At any dyadic block `(Y, 2Y]` with basin density `≥ δB`,
   `BasinSupplyAt Pset Y H G ε`, and `BasinUpperAt Pset L M`:
   `((δB - ε) * G * Y / H) - M * 2^L * C₁ * log(H + 2) / √L ≤ |Pset ∩ B|`.
2. **Asymptotic Abstract `C1` (Unconditional Wave 250 `c₀ > 0`):** Given families `Pset(Y), H(Y), G(Y), L(Y), M(Y)`
   satisfying `BasinSupplyAt (Pset Y) Y (H Y) (G Y) ε` (`ε < c₀`) and `BasinUpperAt (Pset Y) (L Y) (M Y)` for all
   `Y ≥ Y₀`, with error ratio `M(Y) * 2^{L(Y)} * H(Y) * log(H(Y) + 2) / √(L(Y)) = o(G(Y) * Y)`,
   there exists `m ≥ 1` and `N₁` such that for EVERY `N ≥ N₁`, there is a dyadic scale
   `Y ∈ [2^(N - m), 2^(N - 1)]` with
   `((c₀ - ε) / 2) * (G Y) * Y / (H Y) ≤ |(Pset Y) ∩ B|`.
3. **Semiprime / Prime-RH-Supply Specialization (`H ≍ (log Y)^{2.1}`, `G ≍ (log Y)^{1.1}`, `M ≍ Y/(2^L log Y)`):**
   Whenever `BasinSupplyAt` (`ε < c₀`) and `BasinUpperAt` hold at the `(log Y)^{2.1}` short-interval
   scale with `L(Y) ≥ c_L * log Y`, the `o(G * Y)` error condition is automatically discharged,
   yielding `≫ Y / log Y` elements of `Pset(Y) ∩ B` at dyadic scales `Y ∈ [2^(N - m), 2^(N - 1)]`.
4. **Bombieri–Davenport `3/4`-Density Specialization (`H ≍ log Y`, `G = 1`, `ε = 3/4 + η`):**
   If the dyadic lower density of `ReachesOne` exceeds `3/4 + 2η` (explicit hypothesis, NOT assumed!),
   and `BasinSupplyAt (Pset Y) Y (H Y) 1 (3/4 + η)` and `BasinUpperAt (Pset Y) (L Y) (M Y)` hold with
   `H(Y) ≤ C_H * log Y`, `M(Y) ≤ C_M * Y / (2^{L(Y)} * log Y)`, `L(Y) ≥ c_L * log Y`, then the
   `o(Y)` error condition is automatically discharged, yielding `≫ Y / log Y` elements of `Pset(Y) ∩ B`. -/
theorem theorem_C1_abstract_basin_transfer_and_specializations :
    ∃ C₁ c₀ : ℝ, 0 < C₁ ∧ 0 < c₀ ∧
      -- (1) Finite pointwise transfer
      (∀ (Pset : Finset ℕ) (Y H G L M : ℕ) (ε δB : ℝ),
        BasinSupplyAt Pset Y H G ε → BasinUpperAt Pset L M →
        δB * (Y : ℝ) ≤ (((Finset.Ioc Y (2 * Y)).filter ReachesOne).card : ℝ) →
        (δB - ε) * (G : ℝ) * (Y : ℝ) / (H : ℝ) -
          (M : ℝ) * (2 ^ L : ℝ) * C₁ * Real.log ((H : ℝ) + 2) / Real.sqrt (L : ℝ) ≤
          ((Pset.filter ReachesOne).card : ℝ)) ∧
      -- (2) Asymptotic C1 on unconditional Wave 250 c₀ > 0
      (∀ (Pset : ℕ → Finset ℕ) (H G L M : ℕ → ℕ) (ε : ℝ) (Y₀ : ℕ),
        ε < c₀ →
        (∀ Y ≥ Y₀, BasinSupplyAt (Pset Y) Y (H Y) (G Y) ε) →
        (∀ Y ≥ Y₀, BasinUpperAt (Pset Y) (L Y) (M Y)) →
        (∀ η : ℝ, 0 < η → ∃ Y₁ : ℕ, ∀ Y ≥ Y₁,
          (M Y : ℝ) * (2 ^ (L Y) : ℝ) * (H Y : ℝ) * Real.log ((H Y : ℝ) + 2) / Real.sqrt (L Y : ℝ) ≤
            η * (G Y : ℝ) * (Y : ℝ)) →
        ∃ m N₁ : ℕ, 1 ≤ m ∧ ∀ N ≥ N₁, ∃ Y : ℕ, 2 ^ (N - m) ≤ Y ∧ Y ≤ 2 ^ (N - 1) ∧
          ((c₀ - ε) / 2) * (G Y : ℝ) * (Y : ℝ) / (H Y : ℝ) ≤
            (((Pset Y).filter ReachesOne).card : ℝ)) ∧
      -- (3) Semiprime / Prime-RH-supply ((log Y)^{2.1} short interval) specialization
      (∀ (Pset : ℕ → Finset ℕ) (H G L M : ℕ → ℕ) (ε c_G C_H C_M c_L : ℝ) (Y₀ : ℕ),
        ε < c₀ → 0 < c_G → 0 < C_H → 0 < C_M → 0 < c_L →
        (∀ Y ≥ Y₀, BasinSupplyAt (Pset Y) Y (H Y) (G Y) ε) →
        (∀ Y ≥ Y₀, BasinUpperAt (Pset Y) (L Y) (M Y)) →
        (∀ Y ≥ Y₀, 3 ≤ Y →
          (H Y : ℝ) ≤ C_H * (Real.log (Y : ℝ)) ^ ((21 : ℝ) / 10) ∧
          c_G * (Real.log (Y : ℝ)) ^ ((11 : ℝ) / 10) ≤ (G Y : ℝ) ∧
          (M Y : ℝ) * (2 ^ (L Y) : ℝ) ≤ C_M * (Y : ℝ) / Real.log (Y : ℝ) ∧
          c_L * Real.log (Y : ℝ) ≤ (L Y : ℝ)) →
        ∃ m N₁ : ℕ, 1 ≤ m ∧ ∀ N ≥ N₁, ∃ Y : ℕ, 2 ^ (N - m) ≤ Y ∧ Y ≤ 2 ^ (N - 1) ∧
          ((c₀ - ε) * c_G / (2 * C_H)) * ((Y : ℝ) / Real.log (Y : ℝ)) ≤
            (((Pset Y).filter ReachesOne).card : ℝ)) ∧
      -- (4) Bombieri-Davenport 3/4-density specialization (explicit δB > 3/4 + 2η hypothesis)
      (∀ (Pset : ℕ → Finset ℕ) (H L M : ℕ → ℕ) (δB η C_H C_M c_L : ℝ) (Y₀ : ℕ),
        0 < η → (3 : ℝ) / 4 + 2 * η ≤ δB → 0 < C_H → 0 < C_M → 0 < c_L →
        (∀ Y ≥ Y₀, δB * (Y : ℝ) ≤ (((Finset.Ioc Y (2 * Y)).filter ReachesOne).card : ℝ)) →
        (∀ Y ≥ Y₀, BasinSupplyAt (Pset Y) Y (H Y) 1 ((3 : ℝ) / 4 + η)) →
        (∀ Y ≥ Y₀, BasinUpperAt (Pset Y) (L Y) (M Y)) →
        (∀ Y ≥ Y₀, 3 ≤ Y →
          (H Y : ℝ) ≤ C_H * Real.log (Y : ℝ) ∧
          (M Y : ℝ) * (2 ^ (L Y) : ℝ) ≤ C_M * (Y : ℝ) / Real.log (Y : ℝ) ∧
          c_L * Real.log (Y : ℝ) ≤ (L Y : ℝ)) →
        ∃ Y₁ : ℕ, ∀ Y ≥ Y₁,
          (η / (2 * C_H)) * ((Y : ℝ) / Real.log (Y : ℝ)) ≤
            (((Pset Y).filter ReachesOne).card : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hT3⟩ := theorem_T3_basin_transfer_with_foster_lyapunov_rate
  obtain ⟨c₀, hc₀_pos, hdyad⟩ := theorem_dyadic_lower_density_of_prefix_lower_density.2
  have hpt : ∀ (Pset : Finset ℕ) (Y H G L M : ℕ) (ε δB : ℝ),
      BasinSupplyAt Pset Y H G ε → BasinUpperAt Pset L M →
      δB * (Y : ℝ) ≤ (((Finset.Ioc Y (2 * Y)).filter ReachesOne).card : ℝ) →
      (δB - ε) * (G : ℝ) * (Y : ℝ) / (H : ℝ) -
        (M : ℝ) * (2 ^ L : ℝ) * C₁ * Real.log ((H : ℝ) + 2) / Real.sqrt (L : ℝ) ≤
        ((Pset.filter ReachesOne).card : ℝ) := by
    intro Pset Y H G L M ε δB hSup hUp hBasin
    have hlow := pair_count_lower_of_supply hSup hBasin
    have hup := hT3 L H Y M Pset hUp.hL_pos hUp.hClass
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hSup.hH_pos
    have hcomb : (δB - ε) * (G : ℝ) * (Y : ℝ) ≤
        (H : ℝ) * ((Pset.filter ReachesOne).card : ℝ) +
          (M : ℝ) * (H : ℝ) * (2 ^ L : ℝ) * C₁ * Real.log ((H : ℝ) + 2) / Real.sqrt (L : ℝ) :=
      le_trans hlow hup
    have hdiv := div_le_div_of_nonneg_right hcomb hH_pos.le
    have hH_ne : (H : ℝ) ≠ 0 := ne_of_gt hH_pos
    have hrhs : ((H : ℝ) * ((Pset.filter ReachesOne).card : ℝ) +
        (M : ℝ) * (H : ℝ) * (2 ^ L : ℝ) * C₁ * Real.log ((H : ℝ) + 2) / Real.sqrt (L : ℝ)) / (H : ℝ) =
        ((Pset.filter ReachesOne).card : ℝ) +
          (M : ℝ) * (2 ^ L : ℝ) * C₁ * Real.log ((H : ℝ) + 2) / Real.sqrt (L : ℝ) := by
      field_simp [hH_ne]
    rw [hrhs] at hdiv
    linarith
  have hC1 : ∀ (Pset : ℕ → Finset ℕ) (H G L M : ℕ → ℕ) (ε : ℝ) (Y₀ : ℕ),
      ε < c₀ →
      (∀ Y ≥ Y₀, BasinSupplyAt (Pset Y) Y (H Y) (G Y) ε) →
      (∀ Y ≥ Y₀, BasinUpperAt (Pset Y) (L Y) (M Y)) →
      (∀ η : ℝ, 0 < η → ∃ Y₁ : ℕ, ∀ Y ≥ Y₁,
        (M Y : ℝ) * (2 ^ (L Y) : ℝ) * (H Y : ℝ) * Real.log ((H Y : ℝ) + 2) / Real.sqrt (L Y : ℝ) ≤
          η * (G Y : ℝ) * (Y : ℝ)) →
      ∃ m N₁ : ℕ, 1 ≤ m ∧ ∀ N ≥ N₁, ∃ Y : ℕ, 2 ^ (N - m) ≤ Y ∧ Y ≤ 2 ^ (N - 1) ∧
        ((c₀ - ε) / 2) * (G Y : ℝ) * (Y : ℝ) / (H Y : ℝ) ≤
          (((Pset Y).filter ReachesOne).card : ℝ) := by
    intro Pset H G L M ε Y₀ hε hSup hUp ho
    have hgap : 0 < c₀ - ε := by linarith
    obtain ⟨m, hm1, hdy⟩ := hdyad ((c₀ - ε) / 4) (by linarith)
    obtain ⟨Y₁, hY₁⟩ := ho ((c₀ - ε) / (4 * C₁)) (by positivity)
    set Ymax := max Y₀ Y₁
    refine ⟨m, m + Ymax, hm1, fun N hN => ?_⟩
    obtain ⟨Y, hYlo, hYhi, hYbas⟩ := hdy N (by omega)
    have hY_ge_max : Ymax ≤ Y := by
      have h1 : Ymax ≤ 2 ^ (N - m) := by
        have hlt : N - m < 2 ^ (N - m) := Nat.lt_two_pow_self
        omega
      omega
    have hY_ge0 : Y₀ ≤ Y := le_trans (le_max_left _ _) hY_ge_max
    have hY_ge1 : Y₁ ≤ Y := le_trans (le_max_right _ _) hY_ge_max
    have hS := hSup Y hY_ge0
    have hU := hUp Y hY_ge0
    have hptY := hpt (Pset Y) Y (H Y) (G Y) (L Y) (M Y) ε (c₀ - (c₀ - ε) / 4) hS hU hYbas
    have herr := hY₁ Y hY_ge1
    have hH_pos : (0 : ℝ) < (H Y : ℝ) := by exact_mod_cast hS.hH_pos
    have hH_ne : (H Y : ℝ) ≠ 0 := ne_of_gt hH_pos
    have herr' : (M Y : ℝ) * (2 ^ (L Y) : ℝ) * C₁ * Real.log ((H Y : ℝ) + 2) / Real.sqrt (L Y : ℝ) ≤
        ((c₀ - ε) / 4) * (G Y : ℝ) * (Y : ℝ) / (H Y : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left herr hC₁_pos.le
      have h2 := div_le_div_of_nonneg_right h1 hH_pos.le
      have hL_eq : C₁ * ((M Y : ℝ) * (2 ^ (L Y) : ℝ) * (H Y : ℝ) * Real.log ((H Y : ℝ) + 2) /
          Real.sqrt (L Y : ℝ)) / (H Y : ℝ) =
          (M Y : ℝ) * (2 ^ (L Y) : ℝ) * C₁ * Real.log ((H Y : ℝ) + 2) / Real.sqrt (L Y : ℝ) := by
        field_simp [hH_ne]
      have hR_eq : C₁ * ((c₀ - ε) / (4 * C₁) * (G Y : ℝ) * (Y : ℝ)) / (H Y : ℝ) =
          ((c₀ - ε) / 4) * (G Y : ℝ) * (Y : ℝ) / (H Y : ℝ) := by
        field_simp [ne_of_gt hC₁_pos]
      rw [hL_eq, hR_eq] at h2
      exact h2
    refine ⟨Y, hYlo, hYhi, ?_⟩
    have halg : (c₀ - (c₀ - ε) / 4 - ε) * (G Y : ℝ) * (Y : ℝ) / (H Y : ℝ) -
        ((c₀ - ε) / 4) * (G Y : ℝ) * (Y : ℝ) / (H Y : ℝ) =
        ((c₀ - ε) / 2) * (G Y : ℝ) * (Y : ℝ) / (H Y : ℝ) := by ring
    linarith
  refine ⟨C₁, c₀, hC₁_pos, hc₀_pos, hpt, hC1, ?_, ?_⟩
  · -- (3) Semiprime / Prime-RH-supply ((log Y)^{2.1}) specialization
    intro Pset H G L M ε c_G C_H C_M c_L Y₀ hε hc_G hC_H hC_M hc_L hSup hUp hParams
    have ho : ∀ η : ℝ, 0 < η → ∃ Y₁ : ℕ, ∀ Y ≥ Y₁,
        (M Y : ℝ) * (2 ^ (L Y) : ℝ) * (H Y : ℝ) * Real.log ((H Y : ℝ) + 2) / Real.sqrt (L Y : ℝ) ≤
          η * (G Y : ℝ) * (Y : ℝ) := by
      intro η hη
      -- Since log(C_H * u^2.1 + 2) ≤ (C_H * u^2.1 + 2)^(1/10) * 10, the error ratio is O(u^{-29/100}) -> 0!
      set A : ℝ := 10 * C_M * C_H * ((C_H + 2) ^ ((1 : ℝ) / 10)) / (Real.sqrt c_L * c_G)
      have hA_pos : 0 < A := by positivity
      obtain ⟨K, hK⟩ := exists_nat_gt ((A / η) ^ 4)
      set U₀ : ℝ := max 3 (K : ℝ)
      obtain ⟨Y₁_raw, hY₁_raw⟩ := exists_nat_gt (Real.exp U₀)
      refine ⟨max (max Y₀ 3) Y₁_raw, fun Y hY => ?_⟩
      have hY0 : Y₀ ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hY
      have hY3 : 3 ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hY
      have hY1 : Y₁_raw ≤ Y := le_trans (le_max_right _ _) hY
      obtain ⟨hHle, hGge, hMle, hLge⟩ := hParams Y hY0 hY3
      set u : ℝ := Real.log (Y : ℝ)
      have hu_gt : U₀ < u := by
        have hY_gt : Real.exp U₀ < (Y : ℝ) := lt_of_lt_of_le hY₁_raw (by exact_mod_cast hY1)
        have := Real.log_lt_log (Real.exp_pos U₀) hY_gt
        rwa [Real.log_exp] at this
      have hu3 : 3 < u := lt_of_le_of_lt (le_max_left _ _) hu_gt
      have hu1 : 1 ≤ u := by linarith
      have hu_pos : 0 < u := by linarith
      have huK : (A / η) ^ 4 < u := lt_trans hK (lt_of_le_of_lt (le_max_right _ _) hu_gt)
      have hH_plus2 : (H Y : ℝ) + 2 ≤ (C_H + 2) * u ^ ((21 : ℝ) / 10) := by
        have h1u : (1 : ℝ) ≤ u ^ ((21 : ℝ) / 10) := Real.one_le_rpow hu1 (by norm_num)
        nlinarith
      have hlogH : Real.log ((H Y : ℝ) + 2) ≤ 10 * (C_H + 2) ^ ((1 : ℝ) / 10) * u ^ ((21 : ℝ) / 100) := by
        have h1 : Real.log ((H Y : ℝ) + 2) ≤ Real.log ((C_H + 2) * u ^ ((21 : ℝ) / 10)) :=
          Real.log_le_log (by positivity) hH_plus2
        have h2 := log_le_rpow_div (u := (C_H + 2) * u ^ ((21 : ℝ) / 10)) (α := (1 : ℝ) / 10)
          (by positivity) (by norm_num)
        have h3 : ((C_H + 2) * u ^ ((21 : ℝ) / 10)) ^ ((1 : ℝ) / 10) =
            (C_H + 2) ^ ((1 : ℝ) / 10) * u ^ ((21 : ℝ) / 100) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hu_pos.le]
          norm_num
        rw [h3] at h2
        linarith
      have hsqrtL : Real.sqrt c_L * u ^ ((1 : ℝ) / 2) ≤ Real.sqrt (L Y : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.mul_rpow hc_L.le hu_pos.le, ← Real.sqrt_eq_rpow]
        exact Real.sqrt_le_sqrt hLge
      have hsqrtL_pos : 0 < Real.sqrt c_L * u ^ ((1 : ℝ) / 2) := by positivity
      have hpow_comb : u ^ ((21 : ℝ) / 10) * u ^ ((21 : ℝ) / 100) / (u * u ^ ((1 : ℝ) / 2)) =
          u ^ ((81 : ℝ) / 100) := by
        rw [← Real.rpow_add hu_pos, show u * u ^ ((1 : ℝ) / 2) = u ^ (1 : ℝ) * u ^ ((1 : ℝ) / 2) by simp,
            ← Real.rpow_add hu_pos, ← Real.rpow_sub hu_pos]
        norm_num
      have hpow_ratio : u ^ ((81 : ℝ) / 100) ≤ (η / A) * u ^ ((11 : ℝ) / 10) := by
        have hq4 : A / η < u ^ ((1 : ℝ) / 4) := by
          have h1 := Real.rpow_lt_rpow (by positivity) huK (show (0 : ℝ) < (1 : ℝ) / 4 by norm_num)
          have h2 : ((A / η) ^ 4) ^ ((1 : ℝ) / 4) = A / η := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
          rwa [h2] at h1
        have hq : A / η ≤ u ^ ((29 : ℝ) / 100) := le_trans hq4.le
          (Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num))
        have hmul : A * u ^ ((81 : ℝ) / 100) ≤ η * u ^ ((11 : ℝ) / 10) := by
          have h1 := mul_le_mul_of_nonneg_right hq (show (0 : ℝ) ≤ η * u ^ ((81 : ℝ) / 100) by positivity)
          have hL : A / η * (η * u ^ ((81 : ℝ) / 100)) = A * u ^ ((81 : ℝ) / 100) := by
            field_simp [ne_of_gt hη]
          have hR : u ^ ((29 : ℝ) / 100) * (η * u ^ ((81 : ℝ) / 100)) = η * u ^ ((11 : ℝ) / 10) := by
            rw [mul_left_comm, ← Real.rpow_add hu_pos]; norm_num
          rw [hL, hR] at h1; exact h1
        have hdiv := div_le_div_of_nonneg_right hmul hA_pos.le
        field_simp [ne_of_gt hA_pos] at hdiv ⊢
        linarith
      have hnum_le : (M Y : ℝ) * (2 ^ (L Y) : ℝ) * (H Y : ℝ) * Real.log ((H Y : ℝ) + 2) ≤
          (C_M * (Y : ℝ) / u) * (C_H * u ^ ((21 : ℝ) / 10)) *
            (10 * (C_H + 2) ^ ((1 : ℝ) / 10) * u ^ ((21 : ℝ) / 100)) := by
        have h1 : (M Y : ℝ) * (2 ^ (L Y) : ℝ) * (H Y : ℝ) ≤
            (C_M * (Y : ℝ) / u) * (C_H * u ^ ((21 : ℝ) / 10)) :=
          mul_le_mul hMle hHle (by positivity) (by positivity)
        have hlog_nonneg : 0 ≤ Real.log ((H Y : ℝ) + 2) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (H Y)])
        exact mul_le_mul h1 hlogH hlog_nonneg (by positivity)
      calc (M Y : ℝ) * (2 ^ (L Y) : ℝ) * (H Y : ℝ) * Real.log ((H Y : ℝ) + 2) / Real.sqrt (L Y : ℝ)
          ≤ ((C_M * (Y : ℝ) / u) * (C_H * u ^ ((21 : ℝ) / 10)) *
              (10 * (C_H + 2) ^ ((1 : ℝ) / 10) * u ^ ((21 : ℝ) / 100))) /
            (Real.sqrt c_L * u ^ ((1 : ℝ) / 2)) :=
            div_le_div₀ (by positivity) hnum_le hsqrtL_pos hsqrtL
        _ = A * c_G * (Y : ℝ) * (u ^ ((21 : ℝ) / 10) * u ^ ((21 : ℝ) / 100) / (u * u ^ ((1 : ℝ) / 2))) := by
            dsimp only [A]; field_simp [ne_of_gt (Real.sqrt_pos.mpr hc_L), ne_of_gt hc_G, ne_of_gt hu_pos]
        _ = A * c_G * (Y : ℝ) * u ^ ((81 : ℝ) / 100) := by rw [hpow_comb]
        _ ≤ A * c_G * (Y : ℝ) * ((η / A) * u ^ ((11 : ℝ) / 10)) :=
            mul_le_mul_of_nonneg_left hpow_ratio (by positivity)
        _ = η * (c_G * u ^ ((11 : ℝ) / 10)) * (Y : ℝ) := by field_simp [ne_of_gt hA_pos]
        _ ≤ η * (G Y : ℝ) * (Y : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_left hGge hη.le
            exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg Y)
    obtain ⟨m, N₁, hm1, hres⟩ := hC1 Pset H G L M ε (max Y₀ 3) hε
      (fun Y hY => hSup Y (le_trans (le_max_left _ _) hY))
      (fun Y hY => hUp Y (le_trans (le_max_left _ _) hY)) ho
    refine ⟨m, max N₁ (m + max Y₀ 3), hm1, fun N hN => ?_⟩
    obtain ⟨Y, hYlo, hYhi, hYcard⟩ := hres N (le_trans (le_max_left _ _) hN)
    have hY_ge : max Y₀ 3 ≤ Y := by
      have hlt : N - m < 2 ^ (N - m) := Nat.lt_two_pow_self
      have hNm : max Y₀ 3 ≤ N - m := by have := le_trans (le_max_right _ _) hN; omega
      omega
    obtain ⟨hHle, hGge, _, _⟩ := hParams Y (le_trans (le_max_left _ _) hY_ge) (le_trans (le_max_right _ _) hY_ge)
    have hY3 : (3 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hY_ge
    have hu_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by linarith)
    have hH_pos : (0 : ℝ) < (H Y : ℝ) := by
      exact_mod_cast (hSup Y (le_trans (le_max_left _ _) hY_ge)).hH_pos
    have hGH : (c_G / C_H) * (1 / Real.log (Y : ℝ)) ≤ (G Y : ℝ) / (H Y : ℝ) := by
      have h1 : c_G * (Real.log (Y : ℝ)) ^ ((11 : ℝ) / 10) / (C_H * (Real.log (Y : ℝ)) ^ ((21 : ℝ) / 10)) ≤
          (G Y : ℝ) / (H Y : ℝ) :=
        div_le_div₀ (by positivity) hGge hH_pos hHle
      have hpow : (Real.log (Y : ℝ)) ^ ((11 : ℝ) / 10) / (Real.log (Y : ℝ)) ^ ((21 : ℝ) / 10) =
          1 / Real.log (Y : ℝ) := by
        rw [← Real.rpow_sub hu_pos, show (11 : ℝ) / 10 - (21 : ℝ) / 10 = -1 by norm_num,
            Real.rpow_neg_one, one_div]
      calc (c_G / C_H) * (1 / Real.log (Y : ℝ))
          = (c_G / C_H) * ((Real.log (Y : ℝ)) ^ ((11 : ℝ) / 10) / (Real.log (Y : ℝ)) ^ ((21 : ℝ) / 10)) := by
            rw [hpow]
        _ = c_G * (Real.log (Y : ℝ)) ^ ((11 : ℝ) / 10) / (C_H * (Real.log (Y : ℝ)) ^ ((21 : ℝ) / 10)) := by ring
        _ ≤ (G Y : ℝ) / (H Y : ℝ) := h1
    refine ⟨Y, hYlo, hYhi, ?_⟩
    calc ((c₀ - ε) * c_G / (2 * C_H)) * ((Y : ℝ) / Real.log (Y : ℝ))
        = ((c₀ - ε) / 2) * ((c_G / C_H) * (1 / Real.log (Y : ℝ))) * (Y : ℝ) := by ring
      _ ≤ ((c₀ - ε) / 2) * ((G Y : ℝ) / (H Y : ℝ)) * (Y : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hGH (by linarith : (0 : ℝ) ≤ (c₀ - ε) / 2)
          exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg Y)
      _ = ((c₀ - ε) / 2) * (G Y : ℝ) * (Y : ℝ) / (H Y : ℝ) := by ring
      _ ≤ (((Pset Y).filter ReachesOne).card : ℝ) := hYcard
  · -- (4) Bombieri-Davenport 3/4-density specialization (explicit δB ≥ 3/4 + 2η)
    intro Pset H L M δB η C_H C_M c_L Y₀ hη hδB hC_H hC_M hc_L hBasin hSup hUp hParams
    set A : ℝ := 4 * C_M * C_H * C₁ * ((C_H + 2) ^ ((1 : ℝ) / 4)) / Real.sqrt c_L
    have hA_pos : 0 < A := by positivity
    obtain ⟨K, hK⟩ := exists_nat_gt ((2 * A / η) ^ 4)
    set U₀ : ℝ := max 3 (K : ℝ)
    obtain ⟨Y₁_raw, hY₁_raw⟩ := exists_nat_gt (Real.exp U₀)
    refine ⟨max (max Y₀ 3) Y₁_raw, fun Y hY => ?_⟩
    have hY0 : Y₀ ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hY
    have hY3 : 3 ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hY
    have hY1 : Y₁_raw ≤ Y := le_trans (le_max_right _ _) hY
    obtain ⟨hHle, hMle, hLge⟩ := hParams Y hY0 hY3
    have hS := hSup Y hY0
    have hU := hUp Y hY0
    have hptY := hpt (Pset Y) Y (H Y) 1 (L Y) (M Y) ((3 : ℝ) / 4 + η) δB hS hU (hBasin Y hY0)
    set u : ℝ := Real.log (Y : ℝ)
    have hu_gt : U₀ < u := by
      have hY_gt : Real.exp U₀ < (Y : ℝ) := lt_of_lt_of_le hY₁_raw (by exact_mod_cast hY1)
      have := Real.log_lt_log (Real.exp_pos U₀) hY_gt
      rwa [Real.log_exp] at this
    have hu3 : 3 < u := lt_of_le_of_lt (le_max_left _ _) hu_gt
    have hu1 : 1 ≤ u := by linarith
    have hu_pos : 0 < u := by linarith
    have huK : (2 * A / η) ^ 4 < u := lt_trans hK (lt_of_le_of_lt (le_max_right _ _) hu_gt)
    have hH_plus2 : (H Y : ℝ) + 2 ≤ (C_H + 2) * u := by nlinarith
    have hlogH : Real.log ((H Y : ℝ) + 2) ≤ 4 * (C_H + 2) ^ ((1 : ℝ) / 4) * u ^ ((1 : ℝ) / 4) := by
      have h1 : Real.log ((H Y : ℝ) + 2) ≤ Real.log ((C_H + 2) * u) :=
        Real.log_le_log (by positivity) hH_plus2
      have h2 := log_le_rpow_div (u := (C_H + 2) * u) (α := (1 : ℝ) / 4) (by positivity) (by norm_num)
      rw [Real.mul_rpow (by positivity) hu_pos.le] at h2
      linarith
    have hsqrtL : Real.sqrt c_L * u ^ ((1 : ℝ) / 2) ≤ Real.sqrt (L Y : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.mul_rpow hc_L.le hu_pos.le, ← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt hLge
    have hsqrtL_pos : 0 < Real.sqrt c_L * u ^ ((1 : ℝ) / 2) := by positivity
    have hq4 : 2 * A / η < u ^ ((1 : ℝ) / 4) := by
      have h1 := Real.rpow_lt_rpow (by positivity) huK (show (0 : ℝ) < (1 : ℝ) / 4 by norm_num)
      have h2 : ((2 * A / η) ^ 4) ^ ((1 : ℝ) / 4) = 2 * A / η := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rwa [h2] at h1
    have herr_bd : (M Y : ℝ) * (2 ^ (L Y) : ℝ) * C₁ * Real.log ((H Y : ℝ) + 2) / Real.sqrt (L Y : ℝ) ≤
        (η / (2 * C_H)) * ((Y : ℝ) / u) := by
      have hlog_nonneg : 0 ≤ Real.log ((H Y : ℝ) + 2) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (H Y)])
      have hnum : (M Y : ℝ) * (2 ^ (L Y) : ℝ) * C₁ * Real.log ((H Y : ℝ) + 2) ≤
          (C_M * (Y : ℝ) / u) * C₁ * (4 * (C_H + 2) ^ ((1 : ℝ) / 4) * u ^ ((1 : ℝ) / 4)) := by
        have h1 : (M Y : ℝ) * (2 ^ (L Y) : ℝ) * C₁ ≤ (C_M * (Y : ℝ) / u) * C₁ :=
          mul_le_mul_of_nonneg_right hMle hC₁_pos.le
        exact mul_le_mul h1 hlogH hlog_nonneg (by positivity)
      have hpow_sub : u ^ ((1 : ℝ) / 4) / u ^ ((1 : ℝ) / 2) = 1 / u ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_sub hu_pos, show (1 : ℝ) / 4 - (1 : ℝ) / 2 = -((1 : ℝ) / 4) by norm_num,
            Real.rpow_neg hu_pos.le, inv_eq_one_div]
      have hinv : 1 / u ^ ((1 : ℝ) / 4) ≤ η / (2 * A) := by
        rw [one_div_le (Real.rpow_pos_of_pos hu_pos _) (by positivity)]
        have : 1 / (η / (2 * A)) = 2 * A / η := by field_simp [ne_of_gt hη, ne_of_gt hA_pos]
        rw [this]; exact hq4.le
      calc (M Y : ℝ) * (2 ^ (L Y) : ℝ) * C₁ * Real.log ((H Y : ℝ) + 2) / Real.sqrt (L Y : ℝ)
          ≤ ((C_M * (Y : ℝ) / u) * C₁ * (4 * (C_H + 2) ^ ((1 : ℝ) / 4) * u ^ ((1 : ℝ) / 4))) /
            (Real.sqrt c_L * u ^ ((1 : ℝ) / 2)) :=
            div_le_div₀ (by positivity) hnum hsqrtL_pos hsqrtL
        _ = (A / C_H) * ((Y : ℝ) / u) * (u ^ ((1 : ℝ) / 4) / u ^ ((1 : ℝ) / 2)) := by
            dsimp only [A]; field_simp [ne_of_gt (Real.sqrt_pos.mpr hc_L), ne_of_gt hC_H, ne_of_gt hu_pos]
        _ = (A / C_H) * ((Y : ℝ) / u) * (1 / u ^ ((1 : ℝ) / 4)) := by rw [hpow_sub]
        _ ≤ (A / C_H) * ((Y : ℝ) / u) * (η / (2 * A)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (η / (2 * C_H)) * ((Y : ℝ) / u) := by field_simp [ne_of_gt hA_pos, ne_of_gt hC_H]
    have hmain_ge : (η / C_H) * ((Y : ℝ) / u) ≤ (δB - ((3 : ℝ) / 4 + η)) * ((1 : ℕ) : ℝ) * (Y : ℝ) / (H Y : ℝ) := by
      have hH_pos : (0 : ℝ) < (H Y : ℝ) := by exact_mod_cast hS.hH_pos
      have hgap : η ≤ δB - ((3 : ℝ) / 4 + η) := by linarith
      have hnum_nn : 0 ≤ (δB - ((3 : ℝ) / 4 + η)) * (Y : ℝ) :=
        mul_nonneg (by linarith) (Nat.cast_nonneg Y)
      have h1 : η * (Y : ℝ) / (C_H * u) ≤ (δB - ((3 : ℝ) / 4 + η)) * (Y : ℝ) / (H Y : ℝ) :=
        div_le_div₀ hnum_nn (mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg Y)) hH_pos hHle
      calc (η / C_H) * ((Y : ℝ) / u) = η * (Y : ℝ) / (C_H * u) := by ring
        _ ≤ (δB - ((3 : ℝ) / 4 + η)) * (Y : ℝ) / (H Y : ℝ) := h1
        _ = (δB - ((3 : ℝ) / 4 + η)) * ((1 : ℕ) : ℝ) * (Y : ℝ) / (H Y : ℝ) := by simp
    have hhalf : (η / (2 * C_H)) * ((Y : ℝ) / u) =
        (η / C_H) * ((Y : ℝ) / u) - (η / (2 * C_H)) * ((Y : ℝ) / u) := by ring
    linarith

end Collatz.Wave297.BasinTransferCore

/-! ============================================================================================
## AXIOM AUDIT (ALL 6 HEADLINE THEOREMS STRICTLY `[propext, Classical.choice, Quot.sound]`)
============================================================================================ -/

#print axioms Collatz.Wave297.BasinTransferCore.theorem_T0_coalPred_mod_invariance
#print axioms Collatz.Wave297.BasinTransferCore.theorem_T1_coalescence_shared_basin
#print axioms Collatz.Wave297.BasinTransferCore.theorem_T2_finite_basin_transfer_inequality
#print axioms Collatz.Wave297.BasinTransferCore.theorem_T3_basin_transfer_with_foster_lyapunov_rate
#print axioms Collatz.Wave297.BasinTransferCore.theorem_dyadic_lower_density_of_prefix_lower_density
#print axioms Collatz.Wave297.BasinTransferCore.theorem_C1_abstract_basin_transfer_and_specializations
