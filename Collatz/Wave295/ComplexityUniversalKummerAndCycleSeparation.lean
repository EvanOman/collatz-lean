import Collatz.Statement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wave 295: Universal Ring Kummer Isomorphism (Lemma K), Complexity Bound `1.816822 L` (Theorem R / R′), & Rational Cycle Separation (Theorem S / S1 / S2 / Barrier R4)

This standalone zero-axiom module (`Collatz.Wave295.ComplexityUniversalKummerAndCycleSeparation`)
formalizes the three `cycle-algebra` theorems independently verified in `m2-r-k-referee.md`
(`adversarial-falsifier`), bridged directly onto frozen `Collatz.iter`:

1. **Lemma K (`theorem_universal_ring_kummer_isomorphism` & `theorem_kummer_comaximality_counterexample`):**
   - For ANY commutative ring `O`, comaximal `π, α : O` (`IsCoprime π α`), `1 ≤ S`, `1 ≤ K`,
     `Nat.Coprime S K`, `D := π^S - α^K`, proves `O[X] ⧸ Ideal.span {X^K - C π, X^S - C α} ≃+* O ⧸ Ideal.span {D}`
     via `X ↦ ρ := π^a α^b` (`a K + b S = 1`), including when `O ⧸ (D)` is the zero ring.
   - Proves the `adversarial-falsifier` non-comaximal counterexample (`O = ℤ`, `π = α = 2`,
     `(K, S) = (2, 3)`): `2 = 0` in `ℤ[X] ⧸ (X^2 - 2, X^3 - 2)` while `2 ≠ 0` in `ZMod 4`, so
     the two rings are not isomorphic.
2. **Theorem R & Corollary R′ (`theorem_run_pair_and_two_run_window`, `theorem_R_height_bounded_complexity`,
   `theorem_R_prime_divergent_collatz_complexity_1816822`):**
   - Fine–Wilf lemma on `[a, b)`, Run-Pair Lemma P (`g₁ ≠ g₂`, (P1), (P2) `max(g₁, g₂) ≥ |X| + 2`),
     and Two-Run Window Lemma W (`≤ 2` runs meeting `[N₀, N₀ + Z]` for `Z ≤ L / (1 + κ)`).
   - **Theorem R:** Under `(H)` `lcp(s, t) ≤ h t + C` (`h > 0`), for all `1 ≤ L`, `C ≤ L`:
     `p_w(L) ≥ L / h + h L / ((1 + 2h)(1 + h)²) - C / h - 3`.
   - **Corollary R′ (Divergent Collatz Orbits on Frozen `Collatz.iter`):** For any `n₀ ≥ 1` with
     unbounded `Collatz.iter` orbit, its compressed parity word satisfies for ALL `L : ℕ`:
     `p_w(L) ≥ 1.816822 · L - 1.7096 · log₂(n₀ + 1) - 3` (widening Wave 293's `1.709511 · L`).
3. **Theorem S, Corollaries S1 & S2, & Barrier R4 (`theorem_S_rational_cycle_separation`,
   `theorem_S2_criterion_E_and_barrier_R4_on_frozen_iter`):**
   - For any primitive cyclic word `w : Fin S → Bool` (`D = 2^S - 3^K ≠ 0`) and `s % S ≠ t % S`:
     `gcd(D, X_t) = g` is invariant, `X_s ≠ X_t`, exact `v_2(X_s - X_t) = a(s, t)`,
     `g · 2^{a(s,t)} · 3^{b(s,t)} ∣ (X_s - X_t)`, and resonance bound `g · 2^a · 3^b ≤ |X_s - X_t|`.
   - For any positive integer compressed cycle on frozen `Collatz.iter` (`D > 0`), proves Barrier R4
     (`x_min < K / (3 Λ)`), height bound (C2), and Criterion E (`a(s, t) < log₂(K/(3Λ)) + max(H_s, H_t) - H_min + λ`).

**Honest scope note:** `Collatz.Conjecture` (`Collatz/Statement.lean`) remains OPEN and untouched.
-/

set_option maxHeartbeats 600000

namespace Collatz.Wave295.ComplexityUniversalKummerAndCycleSeparation

open scoped BigOperators Classical Polynomial

/-! ============================================================================================
## SECTION 1 — LEMMA K: UNIVERSAL COMMUTATIVE-RING KUMMER ISOMORPHISM (`w294b` §3, `#232`)
============================================================================================ -/

/-- Universal Kummer ideal `J_{S, K}(π, α) = (X^K - C π, X^S - C α) ⊂ O[X]`. -/
noncomputable def univKummerIdeal {O : Type*} [CommRing O] (π α : O) (S K : ℕ) : Ideal O[X] :=
  Ideal.span {(Polynomial.X : O[X]) ^ K - Polynomial.C π, (Polynomial.X : O[X]) ^ S - Polynomial.C α}

/-- **Headline Theorem 1 (`cycle-algebra` Lemma K — Universal Ring Kummer Isomorphism):**
For ANY commutative ring `O`, comaximal elements `π, α : O` (`IsCoprime π α`), `1 ≤ S`, `1 ≤ K`,
and `Nat.Coprime S K`, let `D := π^S - α^K`, `I_D := Ideal.span {D}`, and
`J := univKummerIdeal π α S K`. Then:
1. There exists a unit `ρ : O ⧸ I_D` with `ρ^K = mk I_D π` and `ρ^S = mk I_D α`;
2. There is a ring isomorphism `e : (O[X] ⧸ J) ≃+* (O ⧸ I_D)` sending `mk J X ↦ ρ` and
   `mk J (C c) ↦ mk I_D c`;
3. `∀ F : O[X], F.eval₂ (Ideal.Quotient.mk I_D) ρ = 0 ↔ F ∈ J`. -/
theorem theorem_universal_ring_kummer_isomorphism {O : Type*} [CommRing O]
    {π α : O} (hcop_elem : IsCoprime π α) {S K : ℕ}
    (hS : 1 ≤ S) (hK : 1 ≤ K) (hcop : Nat.Coprime S K) :
    let D : O := π ^ S - α ^ K
    let I_D : Ideal O := Ideal.span {D}
    let J : Ideal O[X] := univKummerIdeal π α S K
    ∃ (ρ : O ⧸ I_D) (e : (O[X] ⧸ J) ≃+* (O ⧸ I_D)),
      IsUnit ρ ∧
      ρ ^ K = Ideal.Quotient.mk I_D π ∧
      ρ ^ S = Ideal.Quotient.mk I_D α ∧
      e (Ideal.Quotient.mk J Polynomial.X) = ρ ∧
      (∀ c : O, e (Ideal.Quotient.mk J (Polynomial.C c)) = Ideal.Quotient.mk I_D c) ∧
      (∀ F : O[X], Polynomial.eval₂ (Ideal.Quotient.mk I_D) ρ F = 0 ↔ F ∈ J) := by
  intro D I_D J
  set Q := O ⧸ I_D
  set R := O[X] ⧸ J
  set qπ : Q := Ideal.Quotient.mk I_D π
  set qα : Q := Ideal.Quotient.mk I_D α
  have hD_zero_Q : Ideal.Quotient.mk I_D D = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton D))
  have hqπS_eq_qαK : qπ ^ S = qα ^ K := by
    have h0 : qπ ^ S - qα ^ K = 0 := by
      simpa [D, qπ, qα] using hD_zero_Q
    exact sub_eq_zero.mp h0
  -- Comaximality makes qπ and qα units in Q = O / (D)!
  have hunit_qπ : IsUnit qπ := by
    rcases hcop_elem.pow_right (n := K) with ⟨u, v, huv⟩
    have hq := congrArg (Ideal.Quotient.mk I_D) huv
    rw [map_add, map_mul, map_mul, map_pow, map_one] at hq
    change Ideal.Quotient.mk I_D u * qπ + Ideal.Quotient.mk I_D v * qα ^ K = 1 at hq
    rw [← hqπS_eq_qαK] at hq
    have hfac : qπ * (Ideal.Quotient.mk I_D u + Ideal.Quotient.mk I_D v * qπ ^ (S - 1)) = 1 := by
      have hpow : qπ * qπ ^ (S - 1) = qπ ^ S := by rw [← pow_succ', Nat.sub_add_cancel hS]
      linear_combination hq + Ideal.Quotient.mk I_D v * hpow
    exact isUnit_iff_exists_inv.mpr ⟨_, hfac⟩
  have hunit_qα : IsUnit qα := by
    rcases hcop_elem.pow_left (m := S) with ⟨u, v, huv⟩
    have hq := congrArg (Ideal.Quotient.mk I_D) huv
    rw [map_add, map_mul, map_mul, map_pow, map_one] at hq
    change Ideal.Quotient.mk I_D u * qπ ^ S + Ideal.Quotient.mk I_D v * qα = 1 at hq
    rw [hqπS_eq_qαK] at hq
    have hfac : qα * (Ideal.Quotient.mk I_D u * qα ^ (K - 1) + Ideal.Quotient.mk I_D v) = 1 := by
      have hpow : qα * qα ^ (K - 1) = qα ^ K := by rw [← pow_succ', Nat.sub_add_cancel hK]
      linear_combination hq + Ideal.Quotient.mk I_D u * hpow
    exact isUnit_iff_exists_inv.mpr ⟨_, hfac⟩
  rcases hunit_qπ with ⟨uπ, huπ⟩
  rcases hunit_qα with ⟨uα, huα⟩
  have huπS_eq_uαK : uπ ^ S = uα ^ K := by
    ext; simp only [Units.val_pow_eq_pow_val, huπ, huα, hqπS_eq_qαK]
  -- Bézout: a * K + b * S = 1
  have hbez := Nat.gcd_eq_gcd_ab K S
  rw [hcop.symm.gcd_eq_one] at hbez
  set a : ℤ := Nat.gcdA K S
  set b : ℤ := Nat.gcdB K S
  have hab : a * (K : ℤ) + b * (S : ℤ) = 1 := by push_cast at hbez; linarith
  set uρ : Qˣ := uπ ^ a * uα ^ b
  set ρ : Q := (uρ : Q)
  have huρ_K : uρ ^ K = uπ := by
    have hK_z : uρ ^ (K : ℤ) = uπ := by
      calc
        uρ ^ (K : ℤ) = (uπ ^ a) ^ (K : ℤ) * (uα ^ b) ^ (K : ℤ) := mul_zpow (uπ ^ a) (uα ^ b) (K : ℤ)
        _ = uπ ^ (a * (K : ℤ)) * (uα ^ (K : ℤ)) ^ b := by
          rw [← zpow_mul uπ a (K : ℤ), ← zpow_mul uα b (K : ℤ), mul_comm b (K : ℤ), zpow_mul uα (K : ℤ) b]
        _ = uπ ^ (a * (K : ℤ)) * (uπ ^ (S : ℤ)) ^ b := by
          have : uα ^ (K : ℤ) = uπ ^ (S : ℤ) := by rw [zpow_natCast, zpow_natCast, huπS_eq_uαK]
          rw [this]
        _ = uπ ^ (a * (K : ℤ) + b * (S : ℤ)) := by
          rw [← zpow_mul uπ (S : ℤ) b, mul_comm (S : ℤ) b, ← zpow_add]
        _ = uπ ^ (1 : ℤ) := by rw [hab]
        _ = uπ := zpow_one uπ
    simpa [zpow_natCast] using hK_z
  have huρ_S : uρ ^ S = uα := by
    have hS_z : uρ ^ (S : ℤ) = uα := by
      calc
        uρ ^ (S : ℤ) = (uπ ^ a) ^ (S : ℤ) * (uα ^ b) ^ (S : ℤ) := mul_zpow (uπ ^ a) (uα ^ b) (S : ℤ)
        _ = (uπ ^ (S : ℤ)) ^ a * uα ^ (b * (S : ℤ)) := by
          rw [← zpow_mul uπ a (S : ℤ), mul_comm a (S : ℤ), zpow_mul uπ (S : ℤ) a, ← zpow_mul uα b (S : ℤ)]
        _ = (uα ^ (K : ℤ)) ^ a * uα ^ (b * (S : ℤ)) := by
          have : uπ ^ (S : ℤ) = uα ^ (K : ℤ) := by rw [zpow_natCast, zpow_natCast, huπS_eq_uαK]
          rw [this]
        _ = uα ^ (a * (K : ℤ) + b * (S : ℤ)) := by
          rw [← zpow_mul uα (K : ℤ) a, mul_comm (K : ℤ) a, ← zpow_add]
        _ = uα ^ (1 : ℤ) := by rw [hab]
        _ = uα := zpow_one uα
    simpa [zpow_natCast] using hS_z
  have hρK : ρ ^ K = qπ := by
    calc ρ ^ K = ((uρ ^ K : Qˣ) : Q) := (Units.val_pow_eq_pow_val uρ K).symm
      _ = (uπ : Q) := by rw [huρ_K]
      _ = qπ := huπ
  have hρS : ρ ^ S = qα := by
    calc ρ ^ S = ((uρ ^ S : Qˣ) : Q) := (Units.val_pow_eq_pow_val uρ S).symm
      _ = (uα : Q) := by rw [huρ_S]
      _ = qα := huα
  -- Forward ring hom φ : R = O[X] ⧸ J →+* Q = O ⧸ I_D
  let evalHom : O[X] →+* Q := Polynomial.eval₂RingHom (Ideal.Quotient.mk I_D) ρ
  have hJ_ker : J ≤ RingHom.ker evalHom := by
    dsimp only [J, univKummerIdeal]
    rw [Ideal.span_le]
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases hf with rfl | rfl
    · simp [evalHom, hρK, qπ]
    · simp [evalHom, hρS, qα]
  let φ : R →+* Q := Ideal.Quotient.lift J evalHom hJ_ker
  -- Backward ring hom ψ : Q = O ⧸ I_D →+* R = O[X] ⧸ J
  set tX : R := Ideal.Quotient.mk J Polynomial.X
  let cHom : O →+* R := (Ideal.Quotient.mk J).comp Polynomial.C
  have htXK : tX ^ K = cHom π := by
    have hmem : (Polynomial.X : O[X]) ^ K - Polynomial.C π ∈ J :=
      Ideal.subset_span (Set.mem_insert _ _)
    have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_sub, map_pow] at h0
    exact sub_eq_zero.mp h0
  have htXS : tX ^ S = cHom α := by
    have hmem : (Polynomial.X : O[X]) ^ S - Polynomial.C α ∈ J :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_sub, map_pow] at h0
    exact sub_eq_zero.mp h0
  have hID_ker : I_D ≤ RingHom.ker cHom := by
    dsimp only [I_D]
    rw [Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff.mp hx, SetLike.mem_coe, RingHom.mem_ker]
    dsimp only [D]
    rw [map_sub, map_pow, map_pow, ← htXK, ← htXS, ← pow_mul, ← pow_mul, mul_comm K S, sub_self]
  let ψ : Q →+* R := Ideal.Quotient.lift I_D cHom hID_ker
  -- φ ∘ ψ = id
  have hφψ : ∀ z : Q, φ (ψ z) = z := by
    intro z
    rcases Ideal.Quotient.mk_surjective z with ⟨x, rfl⟩
    change evalHom (Polynomial.C x) = Ideal.Quotient.mk I_D x
    simp [evalHom]
  -- ψ ρ = tX (using that tX^K = ψ qπ is a unit in R, hence tX is a unit in R!)
  have hψρ : ψ ρ = tX := by
    have hψ_qπ_unit : IsUnit (tX ^ K) := by
      have : tX ^ K = ψ qπ := htXK
      rw [this, ← huπ]
      exact (Units.isUnit uπ).map ψ
    have htX_unit : IsUnit tX := by
      rcases isUnit_iff_exists_inv.mp hψ_qπ_unit with ⟨invK, hinvK⟩
      refine isUnit_iff_exists_inv.mpr ⟨tX ^ (K - 1) * invK, ?_⟩
      calc
        tX * (tX ^ (K - 1) * invK) = (tX * tX ^ (K - 1)) * invK := by ring
        _ = tX ^ K * invK := by rw [← pow_succ', Nat.sub_add_cancel hK]
        _ = 1 := hinvK
    rcases htX_unit with ⟨utX, hutX⟩
    have hψuπ : Units.map ψ.toMonoidHom uπ = utX ^ K := by
      ext
      change ψ (uπ : Q) = (utX : R) ^ K
      rw [huπ, hutX, htXK]
      rfl
    have hψuα : Units.map ψ.toMonoidHom uα = utX ^ S := by
      ext
      change ψ (uα : Q) = (utX : R) ^ S
      rw [huα, hutX, htXS]
      rfl
    have hψuρ : Units.map ψ.toMonoidHom uρ = utX := by
      calc
        Units.map ψ.toMonoidHom (uπ ^ a * uα ^ b)
            = (Units.map ψ.toMonoidHom uπ) ^ a * (Units.map ψ.toMonoidHom uα) ^ b := by
              rw [map_mul, map_zpow, map_zpow]
        _ = (utX ^ K) ^ a * (utX ^ S) ^ b := by rw [hψuπ, hψuα]
        _ = utX ^ (a * (K : ℤ) + b * (S : ℤ)) := by
              rw [← zpow_natCast utX K, ← zpow_natCast utX S, ← zpow_mul, ← zpow_mul,
                  mul_comm (K : ℤ) a, mul_comm (S : ℤ) b, ← zpow_add]
        _ = utX ^ (1 : ℤ) := by rw [hab]
        _ = utX := zpow_one utX
    calc
      ψ ρ = ((Units.map ψ.toMonoidHom uρ : Rˣ) : R) := rfl
      _ = (utX : R) := by rw [hψuρ]
      _ = tX := hutX
  -- ψ ∘ φ = id
  have hψφ : ∀ r : R, ψ (φ r) = r := by
    intro r
    rcases Ideal.Quotient.mk_surjective r with ⟨F, rfl⟩
    change ψ (evalHom F) = Ideal.Quotient.mk J F
    induction F using Polynomial.induction_on' with
    | add p q ihp ihq => rw [map_add, map_add, map_add, ihp, ihq]
    | monomial n c =>
      have heval_m : evalHom (Polynomial.monomial n c) = Ideal.Quotient.mk I_D c * ρ ^ n := by
        simp [evalHom]
      rw [heval_m, map_mul, map_pow, hψρ, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      rfl
  let e : R ≃+* Q :=
    { toFun := φ
      invFun := ψ
      left_inv := hψφ
      right_inv := hφψ
      map_mul' := φ.map_mul
      map_add' := φ.map_add }
  refine ⟨ρ, e, ⟨uρ, rfl⟩, hρK, hρS, ?_, ?_, ?_⟩
  · exact Polynomial.eval₂_X (Ideal.Quotient.mk I_D) ρ
  · intro c
    exact Polynomial.eval₂_C (Ideal.Quotient.mk I_D) ρ
  · intro F
    change φ (Ideal.Quotient.mk J F) = 0 ↔ F ∈ J
    constructor
    · intro h0
      have hmk0 : Ideal.Quotient.mk J F = 0 := by
        calc
          Ideal.Quotient.mk J F = ψ (φ (Ideal.Quotient.mk J F)) := (hψφ _).symm
          _ = ψ 0 := by rw [h0]
          _ = 0 := map_zero ψ
      exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0
    · intro hmem
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]

/-- **Sharpness Counterexample (`adversarial-falsifier` #232 — Comaximality is Indispensable):**
For `O = ℤ`, `π = α = 2`, `(K, S) = (2, 3)`, we have `D = 2^3 - 2^2 = 4`, yet in
`R := ℤ[X] ⧸ univKummerIdeal 2 2 3 2` we have `(2 : R) = 0`, whereas `(2 : ZMod 4) ≠ 0`,
so `R` is NOT isomorphic to `ZMod 4`. -/
theorem theorem_kummer_comaximality_counterexample :
    let R := ℤ[X] ⧸ univKummerIdeal (2 : ℤ) (2 : ℤ) 3 2
    (2 : R) = 0 ∧ IsEmpty (R ≃+* ZMod 4) := by
  intro R
  set J : Ideal ℤ[X] := univKummerIdeal (2 : ℤ) (2 : ℤ) 3 2
  set tX : R := Ideal.Quotient.mk J Polynomial.X
  have hX2 : tX ^ 2 = (2 : R) := by
    have hmem : (Polynomial.X : ℤ[X]) ^ 2 - Polynomial.C 2 ∈ J :=
      Ideal.subset_span (Set.mem_insert _ _)
    have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_sub, map_pow, show Polynomial.C (2 : ℤ) = (2 : ℤ[X]) by simp, map_ofNat] at h0
    exact sub_eq_zero.mp h0
  have hX3 : tX ^ 3 = (2 : R) := by
    have hmem : (Polynomial.X : ℤ[X]) ^ 3 - Polynomial.C 2 ∈ J :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_sub, map_pow, show Polynomial.C (2 : ℤ) = (2 : ℤ[X]) by simp, map_ofNat] at h0
    exact sub_eq_zero.mp h0
  -- tX^2 * (tX - 1) = 0 and tX^6 = 4 = 2 * 2 = tX^2 * tX^2 = tX^4 ⇒ tX^4 * (tX^2 - 1) = 0
  -- Even simpler: (tX^2) * (1 - tX) = 0 and (1 - tX) * (1 + tX + tX^2) = 1 - tX^3 = 1 - tX^2!
  -- Multiply tX^2 * (1 - tX) = 0 by (1 + tX + tX^2): tX^2 * (1 - tX^3) = 0 ⇒ tX^2 = tX^5 = tX^2 * tX^3 = 4!
  -- Wait: tX^2 = tX^3 ⇒ tX^4 = tX^2 * tX^2 = 4, and tX^5 = tX^2 * tX^3 = 4, and tX^6 = (tX^3)^2 = 4,
  -- AND tX^6 = (tX^2)^3 = 8!! So 8 = 4 ⇒ 4 = 0! Then tX^2 * (tX - 1) = 0 ⇒ tX^2 = tX^3 = tX^4 = 4 = 0!!
  have h4zero : (4 : R) = 0 := by
    have h6a : tX ^ 6 = (8 : R) := by
      calc tX ^ 6 = (tX ^ 2) ^ 3 := by ring
        _ = (2 : R) ^ 3 := by rw [hX2]
        _ = (8 : R) := by norm_num
    have h6b : tX ^ 6 = (4 : R) := by
      calc tX ^ 6 = (tX ^ 3) ^ 2 := by ring
        _ = (2 : R) ^ 2 := by rw [hX3]
        _ = (4 : R) := by norm_num
    linear_combination h6a.symm.trans h6b
  have h2zero : (2 : R) = 0 := by
    calc
      (2 : R) = tX ^ 2 := hX2.symm
      _ = tX ^ 3 := by rw [hX2, hX3]
      _ = tX * tX ^ 2 := by ring
      _ = tX * tX ^ 3 := by rw [hX2, hX3]
      _ = (tX ^ 2) ^ 2 := by ring
      _ = (2 : R) ^ 2 := by rw [hX2]
      _ = (4 : R) := by norm_num
      _ = 0 := h4zero
  refine ⟨h2zero, ⟨fun e => ?_⟩⟩
  have he2 : (2 : ZMod 4) = 0 := by
    calc
      (2 : ZMod 4) = e (2 : R) := (map_ofNat e 2).symm
      _ = e 0 := by rw [h2zero]
      _ = 0 := map_zero e
  exact absurd he2 (by decide)

/-! ============================================================================================
## SECTION 2 — THEOREM R & COROLLARY R′ (`w294b` §1, `#231`): `1.816822 · L` COMPLEXITY BOUND
============================================================================================ -/

/-- Length-`L` factor of an infinite word `w : ℕ → α` starting at position `t`. -/
def wordFactor {α : Type*} (w : ℕ → α) (t L : ℕ) : Fin L → α :=
  fun i => w (t + i.val)

/-- Periodicity of `w : ℕ → α` with period `g ≥ 1` on the half-open interval `[a, b)`. -/
def IsPeriodicOn {α : Type*} (w : ℕ → α) (a b g : ℕ) : Prop :=
  1 ≤ g ∧ ∀ x : ℕ, a ≤ x → x + g < b → w x = w (x + g)

/-- Maximal minimal-period run `(a, b, g)` in `w : ℕ → α`. -/
def IsRun {α : Type*} (w : ℕ → α) (a b g : ℕ) : Prop :=
  IsPeriodicOn w a b g ∧
  a + g < b ∧
  (a = 0 ∨ w (a - 1) ≠ w (a - 1 + g)) ∧
  w (b - g) ≠ w b ∧
  ∀ g' : ℕ, 1 ≤ g' → g' < g → ¬ IsPeriodicOn w a b g'

/-- Height-bounded repetition hypothesis `(H)` on `w : ℕ → α`:
for all `0 ≤ s < t` and match length `m`, `w[s..s+m) = w[t..t+m) → m ≤ h * t + C`. -/
def HeightBoundedRep {α : Type*} (w : ℕ → α) (h C : ℝ) : Prop :=
  ∀ s t m : ℕ, s < t → (∀ i < m, w (s + i) = w (t + i)) → (m : ℝ) ≤ h * (t : ℝ) + C

private lemma isPeriodicOn_add_mul {α : Type*} {w : ℕ → α} {a b g : ℕ}
    (hp : IsPeriodicOn w a b g) :
    ∀ k x : ℕ, a ≤ x → x + k * g < b → w x = w (x + k * g) := by
  intro k
  induction k with
  | zero => intro x _ _; simp
  | succ k ih =>
    intro x hax hxb
    have hstep1 : w x = w (x + k * g) := ih x hax (by nlinarith [hp.1])
    have hstep2 : w (x + k * g) = w (x + k * g + g) :=
      hp.2 (x + k * g) (by omega) (by rw [show x + k * g + g = x + (k + 1) * g by ring]; exact hxb)
    rw [hstep1, hstep2, show x + k * g + g = x + (k + 1) * g by ring]

private lemma isPeriodicOn_sub {α : Type*} {w : ℕ → α} {a b a' b' g : ℕ}
    (hp : IsPeriodicOn w a b g) (ha : a ≤ a') (hb : b' ≤ b) :
    IsPeriodicOn w a' b' g :=
  ⟨hp.1, fun x h1 h2 => hp.2 x (le_trans ha h1) (lt_of_lt_of_le h2 hb)⟩

/-- **Fine–Wilf Lemma on `[a, b)`:**
If `w` is both `g₁`-periodic and `g₂`-periodic on `[a, b)` with `b - a ≥ g₁ + g₂ - gcd(g₁, g₂)`,
then `w` is `gcd(g₁, g₂)`-periodic on `[a, b)`. -/
private lemma fine_wilf_gcd {α : Type*} {w : ℕ → α} :
    ∀ n : ℕ, ∀ a b g₁ g₂ : ℕ, g₁ + g₂ = n →
      IsPeriodicOn w a b g₁ → IsPeriodicOn w a b g₂ →
      g₁ + g₂ - Nat.gcd g₁ g₂ ≤ b - a →
      IsPeriodicOn w a b (Nat.gcd g₁ g₂) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b g₁ g₂ hsum hp1 hp2 hlen
    by_cases heq : g₁ = g₂
    · subst heq; rwa [Nat.gcd_self]
    · -- Reduce to g₁ < g₂ by symmetry
      have hstep : ∀ (x y : ℕ), x + y = n → x < y →
          IsPeriodicOn w a b x → IsPeriodicOn w a b y →
          x + y - Nat.gcd x y ≤ b - a →
          IsPeriodicOn w a b (Nat.gcd x y) := by
        intro x y hxy hlt hpx hpy hlenxy
        set d : ℕ := Nat.gcd x y
        have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (by
          intro h0; have := (Nat.gcd_eq_zero_iff.mp h0).1; have := hpx.1; omega)
        have hd_dvd_x : d ∣ x := Nat.gcd_dvd_left x y
        have hd_dvd_y : d ∣ y := Nat.gcd_dvd_right x y
        have hd_eq : Nat.gcd x (y - x) = d := by
          have h1 : x + (y - x) = y := by omega
          have := Nat.gcd_add_self_right x (y - x)
          -- Wait: gcd x (y - x + x) = gcd x (y - x)
          simpa [Nat.sub_add_cancel hlt.le] using (Nat.gcd_add_self_right x (y - x)).symm
        have hd_le_sub : d ≤ y - x := by
          have hd_sub : d ∣ (y - x) := Nat.dvd_sub hd_dvd_y hd_dvd_x
          exact Nat.le_of_dvd (by omega) hd_sub
        -- On [a + x, b), w is both x-periodic and (y - x)-periodic!
        have hpx_sub : IsPeriodicOn w (a + x) b x := isPeriodicOn_sub hpx (by omega) le_rfl
        have hpy_sub : IsPeriodicOn w (a + x) b (y - x) := by
          refine ⟨by omega, fun u hu1 hu2 => ?_⟩
          have hu_eq : u - x + x = u := by omega
          have hu_y : u - x + y = u + (y - x) := by omega
          calc
            w u = w (u - x + x) := by rw [hu_eq]
            _ = w (u - x) := (hpx.2 (u - x) (by omega) (by omega)).symm
            _ = w (u - x + y) := hpy.2 (u - x) (by omega) (by omega)
            _ = w (u + (y - x)) := by rw [hu_y]
        have hlen_sub : x + (y - x) - Nat.gcd x (y - x) ≤ b - (a + x) := by
          rw [hd_eq]; omega
        have hpd_sub : IsPeriodicOn w (a + x) b d := by
          rw [← hd_eq]
          exact ih (x + (y - x)) (by have := hpx.1; omega) (a + x) b x (y - x) rfl hpx_sub hpy_sub hlen_sub
        -- Extend d-periodicity from [a + x, b) back to all of [a, b)
        refine ⟨hd_pos, fun u hu1 hu2 => ?_⟩
        by_cases hge : a + x ≤ u
        · exact hpd_sub.2 u hge hu2
        · have h2x : 2 * x ≤ b - a := by omega
          have hux_lt : u + x < b := by omega
          have hwu : w u = w (u + x) := hpx.2 u hu1 hux_lt
          by_cases hud : a + x ≤ u + d
          · -- Both u + d and u + x lie in [a + x, b), differing by x - d = k * d!
            rcases hd_dvd_x with ⟨kx, hkx⟩
            have hkx1 : 1 ≤ kx := by
              by_contra h0; have : kx = 0 := by omega
              rw [this, mul_zero] at hkx; have := hpx.1; omega
            have hdiff : u + x = (u + d) + (kx - 1) * d := by
              have hmul : (kx - 1) * d + d = kx * d := by
                have : (kx - 1 + 1) * d = kx * d := by rw [Nat.sub_add_cancel hkx1]
                linarith
              have hcomm : d * kx = kx * d := mul_comm d kx
              omega
            rw [hwu, hdiff]
            exact (isPeriodicOn_add_mul hpd_sub (kx - 1) (u + d) hud (by rw [← hdiff]; exact hux_lt)).symm
          · have hudx : u + d + x < b := by omega
            have hwud : w (u + d) = w (u + d + x) := hpx.2 (u + d) (by omega) hudx
            rw [hwu, hwud, show u + d + x = (u + x) + d by omega]
            exact hpd_sub.2 (u + x) (by omega) (by omega)
      by_cases hlt : g₁ < g₂
      · exact hstep g₁ g₂ hsum hlt hp1 hp2 hlen
      · rw [Nat.gcd_comm]
        exact hstep g₂ g₁ (by omega) (by omega) hp2 hp1 (by rw [Nat.gcd_comm]; omega)

/-- Propagate `d`-periodicity (`d ∣ g`, `1 ≤ d`) from a length-`≥ g` subinterval `[u, v) ⊆ [a, b)`
to all of `[a, b)` when `w` is `g`-periodic on `[a, b)`. -/
private lemma propagate_period_of_dvd {α : Type*} {w : ℕ → α} {a b u v g d : ℕ}
    (hpg : IsPeriodicOn w a b g) (hpd : IsPeriodicOn w u v d)
    (hau : a ≤ u) (hvb : v ≤ b) (hlen : u + g ≤ v) (hd_dvd : d ∣ g) :
    IsPeriodicOn w a b d := by
  have hg_pos : 0 < g := by have := hpg.1; omega
  -- Helper: any x ∈ [a, b) equals w x' for the unique x' ∈ [u, u + g) with x' ≡ x (mod g)
  have hshift : ∀ x : ℕ, a ≤ x → x < b →
      ∃ x' : ℕ, u ≤ x' ∧ x' < u + g ∧ x' % g = x % g ∧ w x = w x' := by
    intro x hax hxb
    let r : ℕ := (x + g - u % g) % g
    let x' : ℕ := u + (if u % g ≤ x % g then x % g - u % g else x % g + g - u % g)
    have hx'_lo : u ≤ x' := Nat.le_add_right u _
    have hx'_hi : x' < u + g := by
      dsimp only [x']
      have hu_lt : u % g < g := Nat.mod_lt u hg_pos
      have hx_lt : x % g < g := Nat.mod_lt x hg_pos
      split_ifs <;> omega
    have hx'_mod : x' % g = x % g := by
      have hu_lt : u % g < g := Nat.mod_lt u hg_pos
      have hx_lt : x % g < g := Nat.mod_lt x hg_pos
      have hdiv : u = g * (u / g) + u % g := (Nat.div_add_mod u g).symm
      dsimp only [x']
      split_ifs with hle
      · have hrew : u + (x % g - u % g) = x % g + g * (u / g) := by omega
        rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx_lt]
      · have hrew : u + (x % g + g - u % g) = x % g + g * (u / g + 1) := by ring_nf; omega
        rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx_lt]
    have hwx : w x = w x' := by
      by_cases hle : x ≤ x'
      · have hdvd : g ∣ (x' - x) := by
          have : x % g = x' % g := hx'_mod.symm
          exact Nat.dvd_of_mod_eq_zero (by
            have h1 := Nat.div_add_mod x g
            have h2 := Nat.div_add_mod x' g
            have : x' - x = g * (x' / g - x / g) := by
              have hq : x / g ≤ x' / g := Nat.div_le_div_right hle
              have : g * (x' / g - x / g) + g * (x / g) = g * (x' / g) := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hq]
              omega
            rw [this, Nat.mul_mod_right])
        rcases hdvd with ⟨k, hk⟩
        have hrew : x' = x + k * g := by rw [mul_comm]; omega
        rw [hrew]
        exact isPeriodicOn_add_mul hpg k x hax (by omega)
      · have hle' : x' ≤ x := by omega
        have hdvd : g ∣ (x - x') := by
          exact Nat.dvd_of_mod_eq_zero (by
            have h1 := Nat.div_add_mod x g
            have h2 := Nat.div_add_mod x' g
            have : x - x' = g * (x / g - x' / g) := by
              have hq : x' / g ≤ x / g := Nat.div_le_div_right hle'
              have : g * (x / g - x' / g) + g * (x' / g) = g * (x / g) := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hq]
              omega
            rw [this, Nat.mul_mod_right])
        rcases hdvd with ⟨k, hk⟩
        have hrew : x = x' + k * g := by rw [mul_comm]; omega
        rw [hrew]
        exact (isPeriodicOn_add_mul hpg k x' (by omega) (by omega)).symm
    exact ⟨x', hx'_lo, hx'_hi, hx'_mod, hwx⟩
  refine ⟨hpd.1, fun x hax hxd => ?_⟩
  rcases hshift x hax (by omega) with ⟨x', hx'1, hx'2, hx'm, hwx'⟩
  rcases hshift (x + d) (by omega) hxd with ⟨y', hy'1, hy'2, hy'm, hwy'⟩
  rw [hwx', hwy']
  -- Since x' ≡ x (mod g), y' ≡ x + d (mod g), and d ∣ g, we have d ∣ |y' - x'|!
  have hd_le_g : d ≤ g := Nat.le_of_dvd hg_pos hd_dvd
  have hmod_d : y' % d = x' % d := by
    have h1 : x' % d = x % d := by
      have := congrArg (· % d) hx'm
      rwa [Nat.mod_mod_of_dvd _ hd_dvd, Nat.mod_mod_of_dvd _ hd_dvd] at this
    have h2 : y' % d = (x + d) % d := by
      have := congrArg (· % d) hy'm
      rwa [Nat.mod_mod_of_dvd _ hd_dvd, Nat.mod_mod_of_dvd _ hd_dvd] at this
    rw [h2, Nat.add_mod_right, h1]
  by_cases hxy : x' ≤ y'
  · have hdvd : d ∣ (y' - x') := by
      have h1 := Nat.div_add_mod x' d
      have h2 := Nat.div_add_mod y' d
      have hq : x' / d ≤ y' / d := Nat.div_le_div_right hxy
      refine ⟨y' / d - x' / d, ?_⟩
      have : d * (y' / d - x' / d) + d * (x' / d) = d * (y' / d) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hq]
      omega
    rcases hdvd with ⟨k, hk⟩
    have hrew : y' = x' + k * d := by rw [mul_comm]; omega
    rw [hrew]
    exact isPeriodicOn_add_mul hpd k x' hx'1 (by omega)
  · have hxy' : y' ≤ x' := by omega
    have hdvd : d ∣ (x' - y') := by
      have h1 := Nat.div_add_mod x' d
      have h2 := Nat.div_add_mod y' d
      have hq : y' / d ≤ x' / d := Nat.div_le_div_right hxy'
      refine ⟨x' / d - y' / d, ?_⟩
      have : d * (x' / d - y' / d) + d * (y' / d) = d * (x' / d) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hq]
      omega
    rcases hdvd with ⟨k, hk⟩
    have hrew : x' = y' + k * d := by rw [mul_comm]; omega
    rw [hrew]
    exact (isPeriodicOn_add_mul hpd k y' hy'1 (by omega)).symm

/-- Lemma 2 (`w294b` §1): Under `(H)`, any `g`-periodic segment `[a, b)` satisfies
`(b - (a + g) : ℝ) ≤ h * (a + g) + C`, i.e., `b ≤ (1 + h) * (a + g) + C`. -/
private lemma periodic_right_bound {α : Type*} {w : ℕ → α} {h C : ℝ}
    (hH : HeightBoundedRep w h C) {a b g : ℕ} (hp : IsPeriodicOn w a b g) (hab : a + g ≤ b) :
    ((b - (a + g) : ℕ) : ℝ) ≤ h * ((a + g : ℕ) : ℝ) + C := by
  refine hH a (a + g) (b - (a + g)) (by have := hp.1; omega) fun i hi => ?_
  have := hp.2 (a + i) (by omega) (by omega)
  rwa [show a + i + g = a + g + i by omega] at this

/-- Lemma 1 (`w294b` §1): Under `(H)` (`h > 0`), any `g`-periodic segment `[a, b)` with `a + g < b`
extends to a maximal minimal-period run `(a', b', g')` with `a' + g' ≤ a + g` and `b ≤ b'`. -/
private lemma exists_run_covering {α : Type*} {w : ℕ → α} {h C : ℝ}
    (_hh : 0 < h) (hH : HeightBoundedRep w h C) :
    ∀ g a b : ℕ, IsPeriodicOn w a b g → a + g < b →
      ∃ a' b' g' : ℕ, IsRun w a' b' g' ∧ a' + g' ≤ a + g ∧ b ≤ b' := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro a b hp hab
    -- Step 1: Extend left to minimal a1 ≤ a
    have hex_a : ∃ a1 : ℕ, a1 ≤ a ∧ IsPeriodicOn w a1 b g := ⟨a, le_rfl, hp⟩
    let a1 : ℕ := Nat.find hex_a
    have ha1_spec : a1 ≤ a ∧ IsPeriodicOn w a1 b g := Nat.find_spec hex_a
    have ha1_left : a1 = 0 ∨ w (a1 - 1) ≠ w (a1 - 1 + g) := by
      by_cases h0 : a1 = 0
      · exact Or.inl h0
      · right
        intro heq
        have hlt : a1 - 1 < a1 := by omega
        have hnot := Nat.find_min hex_a hlt
        apply hnot
        refine ⟨by omega, ha1_spec.2.1, fun x hx1 hx2 => ?_⟩
        by_cases hxe : x = a1 - 1
        · rw [hxe]; exact heq
        · exact ha1_spec.2.2 x (by omega) hx2
    -- Step 2: Extend right to maximal b1 ≥ b (bounded above by Lemma 2!)
    let B_max : ℕ := a1 + g + Nat.floor (max 0 (h * ((a1 + g : ℕ) : ℝ) + C)) + 2
    have hnot_Bmax : ¬ IsPeriodicOn w a1 B_max g := by
      intro hpm
      have hbd := periodic_right_bound hH hpm (by dsimp only [B_max]; omega)
      have hsub : B_max - (a1 + g) = Nat.floor (max 0 (h * ((a1 + g : ℕ) : ℝ) + C)) + 2 := by
        dsimp only [B_max]; omega
      rw [hsub] at hbd
      have hfl : max 0 (h * ((a1 + g : ℕ) : ℝ) + C) <
          (Nat.floor (max 0 (h * ((a1 + g : ℕ) : ℝ) + C)) : ℝ) + 1 := Nat.lt_floor_add_one _
      have hle_max : h * ((a1 + g : ℕ) : ℝ) + C ≤ max 0 (h * ((a1 + g : ℕ) : ℝ) + C) := le_max_right _ _
      push_cast at hfl hle_max hbd
      linarith
    have hex_fail : ∃ k : ℕ, ¬ IsPeriodicOn w a1 (b + k) g := by
      refine ⟨B_max, fun hpm => hnot_Bmax (isPeriodicOn_sub hpm le_rfl (by omega))⟩
    let k0 : ℕ := Nat.find hex_fail
    have hk0_spec : ¬ IsPeriodicOn w a1 (b + k0) g := Nat.find_spec hex_fail
    have hk0_pos : 1 ≤ k0 := by
      by_contra h0
      have hk : k0 = 0 := by omega
      rw [hk, add_zero] at hk0_spec
      exact hk0_spec ha1_spec.2
    let b1 : ℕ := b + (k0 - 1)
    have hb1_per : IsPeriodicOn w a1 b1 g := by
      have hlt : k0 - 1 < k0 := by omega
      exact not_not.mp (Nat.find_min hex_fail hlt)
    have hb1_right : w (b1 - g) ≠ w b1 := by
      intro heq
      apply hk0_spec
      refine ⟨hb1_per.1, fun x hx1 hx2 => ?_⟩
      have hbk : b + k0 = b1 + 1 := by dsimp only [b1]; omega
      rw [hbk] at hx2
      by_cases hxe : x + g = b1
      · have hxb : x = b1 - g := by omega
        rw [hxe, hxb]; exact heq
      · exact hb1_per.2 x hx1 (by omega)
    -- Step 3: Check if g is minimal on [a1, b1); if not, recurse on smaller g' < g!
    by_cases hmin : ∀ g' : ℕ, 1 ≤ g' → g' < g → ¬ IsPeriodicOn w a1 b1 g'
    · refine ⟨a1, b1, g, ⟨hb1_per, by omega, ha1_left, hb1_right, hmin⟩, by omega, by omega⟩
    · push Not at hmin
      rcases hmin with ⟨g', hg'1, hg'lt, hpg'⟩
      obtain ⟨a', b', g'', hrun, htau, hb_le⟩ := ih g' hg'lt a1 b1 hpg' (by omega)
      exact ⟨a', b', g'', hrun, by omega, by omega⟩

/-- **Headline Theorem 2 (`cycle-algebra` Lemma P + Lemma W — Run-Pair & Two-Run Window Lemma):**
Under `(H)` (`h > 0`), for any two distinct runs `(a₁, b₁, g₁) ≠ (a₂, b₂, g₂)` with
`τ₁ := a₁ + g₁ ≤ τ₂ := a₂ + g₂` and nonempty overlap `X := [τ₂, min b₁ b₂)`:
1. `g₁ ≠ g₂`;
2. **(P1):** `((min b₁ b₂ - τ₂ : ℕ) : ℝ) ≤ h * ((τ₂ - min g₁ g₂ : ℕ) : ℝ) + C`;
3. **(P2):** `(min b₁ b₂ - τ₂) + 2 ≤ max g₁ g₂`;
4. **(Lemma W):** For any `L ≥ 1`, `C ≤ L`, `N₀ := (L - C) / h`, `Z := h * L / (1 + 2 * h)`,
   there cannot exist three pairwise distinct runs whose repeat intervals `[a + g, b - L]` all
   intersect `[N₀, N₀ + Z]`. -/
theorem theorem_run_pair_and_two_run_window {α : Type*} {w : ℕ → α} {h C : ℝ}
    (hh : 0 < h) (hH : HeightBoundedRep w h C) :
    (∀ a₁ b₁ g₁ a₂ b₂ g₂ : ℕ,
      IsRun w a₁ b₁ g₁ → IsRun w a₂ b₂ g₂ →
      (a₁, b₁, g₁) ≠ (a₂, b₂, g₂) →
      a₁ + g₁ ≤ a₂ + g₂ → a₂ + g₂ < min b₁ b₂ →
      g₁ ≠ g₂ ∧
      ((min b₁ b₂ - (a₂ + g₂) : ℕ) : ℝ) ≤ h * (((a₂ + g₂) - min g₁ g₂ : ℕ) : ℝ) + C ∧
      (min b₁ b₂ - (a₂ + g₂)) + 2 ≤ max g₁ g₂) ∧
    (∀ L : ℕ, 1 ≤ L → C ≤ (L : ℝ) →
      let N₀ : ℝ := ((L : ℝ) - C) / h
      let Z : ℝ := h * (L : ℝ) / (1 + 2 * h)
      ∀ (a₁ b₁ g₁ a₂ b₂ g₂ a₃ b₃ g₃ : ℕ),
        IsRun w a₁ b₁ g₁ → IsRun w a₂ b₂ g₂ → IsRun w a₃ b₃ g₃ →
        (a₁, b₁, g₁) ≠ (a₂, b₂, g₂) → (a₁, b₁, g₁) ≠ (a₃, b₃, g₃) → (a₂, b₂, g₂) ≠ (a₃, b₃, g₃) →
        (∃ t₁ : ℕ, a₁ + g₁ ≤ t₁ ∧ t₁ + L ≤ b₁ ∧ N₀ ≤ (t₁ : ℝ) ∧ (t₁ : ℝ) ≤ N₀ + Z) →
        (∃ t₂ : ℕ, a₂ + g₂ ≤ t₂ ∧ t₂ + L ≤ b₂ ∧ N₀ ≤ (t₂ : ℝ) ∧ (t₂ : ℝ) ≤ N₀ + Z) →
        (∃ t₃ : ℕ, a₃ + g₃ ≤ t₃ ∧ t₃ + L ≤ b₃ ∧ N₀ ≤ (t₃ : ℝ) ∧ (t₃ : ℝ) ≤ N₀ + Z) →
        False) := by
  -- Part 1: Lemma P (run pair)
  have hP : ∀ a₁ b₁ g₁ a₂ b₂ g₂ : ℕ,
      IsRun w a₁ b₁ g₁ → IsRun w a₂ b₂ g₂ →
      (a₁, b₁, g₁) ≠ (a₂, b₂, g₂) →
      a₁ + g₁ ≤ a₂ + g₂ → a₂ + g₂ < min b₁ b₂ →
      g₁ ≠ g₂ ∧
      ((min b₁ b₂ - (a₂ + g₂) : ℕ) : ℝ) ≤ h * (((a₂ + g₂) - min g₁ g₂ : ℕ) : ℝ) + C ∧
      (min b₁ b₂ - (a₂ + g₂)) + 2 ≤ max g₁ g₂ := by
    intro a₁ b₁ g₁ a₂ b₂ g₂ hr1 hr2 hne htau hXne
    have hg_ne : g₁ ≠ g₂ := by
      intro hgeq
      subst hgeq
      by_cases ha : a₁ = a₂
      · subst ha
        -- Both runs have same left end and same period g₁; right-maximality forces b₁ = b₂!
        have hb : b₁ = b₂ := by
          by_contra hbne
          rcases lt_or_gt_of_ne hbne with hlt | hgt
          · have h1 := hr2.1.2 (b₁ - g₁) (by have := hr1.2.1; omega) (by have := hr1.2.1; omega)
            rw [Nat.sub_add_cancel (by have := hr1.2.1; omega)] at h1
            exact hr1.2.2.2.1 h1
          · have h1 := hr1.1.2 (b₂ - g₁) (by have := hr2.2.1; omega) (by have := hr2.2.1; omega)
            rw [Nat.sub_add_cancel (by have := hr2.2.1; omega)] at h1
            exact hr2.2.2.2.1 h1
        exact hne (by rw [hb])
      · have halt : a₁ < a₂ := by omega
        rcases hr2.2.2.1 with h0 | hneq
        · omega
        · have h1 := hr1.1.2 (a₂ - 1) (by omega) (by omega)
          exact hneq h1
    -- (P1): compare τ₂ - max g₁ g₂ < τ₂ - min g₁ g₂ over X = [τ₂, min b₁ b₂)
    have hP1 : ((min b₁ b₂ - (a₂ + g₂) : ℕ) : ℝ) ≤ h * (((a₂ + g₂) - min g₁ g₂ : ℕ) : ℝ) + C := by
      have hmax_le : max g₁ g₂ ≤ a₂ + g₂ := by omega
      have hst_lt : (a₂ + g₂) - max g₁ g₂ < (a₂ + g₂) - min g₁ g₂ := by omega
      refine hH ((a₂ + g₂) - max g₁ g₂) ((a₂ + g₂) - min g₁ g₂) (min b₁ b₂ - (a₂ + g₂)) hst_lt fun i hi => ?_
      have hw1 : w ((a₂ + g₂) + i - g₁) = w ((a₂ + g₂) + i) := by
        have h := hr1.1.2 ((a₂ + g₂) + i - g₁) (by omega) (by omega)
        rwa [Nat.sub_add_cancel (by omega)] at h
      have hw2 : w ((a₂ + g₂) + i - g₂) = w ((a₂ + g₂) + i) := by
        have h := hr2.1.2 ((a₂ + g₂) + i - g₂) (by omega) (by omega)
        rwa [Nat.sub_add_cancel (by omega)] at h
      by_cases h12 : g₁ ≤ g₂
      · rw [max_eq_right h12, min_eq_left h12,
            show (a₂ + g₂) - g₂ + i = (a₂ + g₂) + i - g₂ by omega,
            show (a₂ + g₂) - g₁ + i = (a₂ + g₂) + i - g₁ by omega, hw2, hw1]
      · have h21 : g₂ ≤ g₁ := by omega
        rw [max_eq_left h21, min_eq_right h21,
            show (a₂ + g₂) - g₁ + i = (a₂ + g₂) + i - g₁ by omega,
            show (a₂ + g₂) - g₂ + i = (a₂ + g₂) + i - g₂ by omega, hw1, hw2]
    -- (P2): Fine–Wilf on overlap O = [max a₁ a₂, min b₁ b₂)
    have hP2 : (min b₁ b₂ - (a₂ + g₂)) + 2 ≤ max g₁ g₂ := by
      set O_lo : ℕ := max a₁ a₂
      set O_hi : ℕ := min b₁ b₂
      set d : ℕ := Nat.gcd g₁ g₂
      have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (by
        intro h0; have := (Nat.gcd_eq_zero_iff.mp h0).1; have := hr1.1.1; omega)
      have hO_len : (O_hi - (a₂ + g₂)) + min g₁ g₂ ≤ O_hi - O_lo := by
        dsimp only [O_lo, O_hi]; omega
      have hO_lt : O_hi - O_lo < g₁ + g₂ - d := by
        by_contra hge
        have hle : g₁ + g₂ - d ≤ O_hi - O_lo := by omega
        have hp1O : IsPeriodicOn w O_lo O_hi g₁ := isPeriodicOn_sub hr1.1 (le_max_left _ _) (min_le_left _ _)
        have hp2O : IsPeriodicOn w O_lo O_hi g₂ := isPeriodicOn_sub hr2.1 (le_max_right _ _) (min_le_right _ _)
        have hpdO : IsPeriodicOn w O_lo O_hi d := fine_wilf_gcd (g₁ + g₂) O_lo O_hi g₁ g₂ rfl hp1O hp2O hle
        have hd_le1 : d ≤ g₁ := Nat.le_of_dvd (by have := hr1.1.1; omega) (Nat.gcd_dvd_left g₁ g₂)
        have hd_le2 : d ≤ g₂ := Nat.le_of_dvd (by have := hr2.1.1; omega) (Nat.gcd_dvd_right g₁ g₂)
        by_cases h12 : g₁ < g₂
        · have hd_lt2 : d < g₂ := by omega
          have hlen2 : O_lo + g₂ ≤ O_hi := by omega
          have hpd2 : IsPeriodicOn w a₂ b₂ d :=
            propagate_period_of_dvd hr2.1 hpdO (le_max_right _ _) (min_le_right _ _) hlen2 (Nat.gcd_dvd_right g₁ g₂)
          exact hr2.2.2.2.2 d hd_pos hd_lt2 hpd2
        · have h21 : g₂ < g₁ := by omega
          have hd_lt1 : d < g₁ := by omega
          have hlen1 : O_lo + g₁ ≤ O_hi := by omega
          have hpd1 : IsPeriodicOn w a₁ b₁ d :=
            propagate_period_of_dvd hr1.1 hpdO (le_max_left _ _) (min_le_left _ _) hlen1 (Nat.gcd_dvd_left g₁ g₂)
          exact hr1.2.2.2.2 d hd_pos hd_lt1 hpd1
      have : g₁ + g₂ = max g₁ g₂ + min g₁ g₂ := (max_add_min g₁ g₂).symm
      omega
    exact ⟨hg_ne, hP1, hP2⟩
  refine ⟨hP, ?_⟩
  intro L hL hCL N₀ Z a₁ b₁ g₁ a₂ b₂ g₂ a₃ b₃ g₃ hr1 hr2 hr3 h12 h13 h23 ht1 ht2 ht3
  -- Helper: any two runs meeting W = [N₀, N₀ + Z] have min(g_i, g_j) ≤ L - Z < max(g_i, g_j)!
  have hsplit : ∀ (ai bi gi aj bj gj : ℕ),
      IsRun w ai bi gi → IsRun w aj bj gj → (ai, bi, gi) ≠ (aj, bj, gj) →
      (∃ ti : ℕ, ai + gi ≤ ti ∧ ti + L ≤ bi ∧ N₀ ≤ (ti : ℝ) ∧ (ti : ℝ) ≤ N₀ + Z) →
      (∃ tj : ℕ, aj + gj ≤ tj ∧ tj + L ≤ bj ∧ N₀ ≤ (tj : ℝ) ∧ (tj : ℝ) ≤ N₀ + Z) →
      ((min gi gj : ℕ) : ℝ) ≤ (L : ℝ) - Z ∧ (L : ℝ) - Z < ((max gi gj : ℕ) : ℝ) := by
    -- First handle the ordered case ai + gi ≤ aj + gj
    have hord : ∀ (ai bi gi aj bj gj : ℕ),
        IsRun w ai bi gi → IsRun w aj bj gj → (ai, bi, gi) ≠ (aj, bj, gj) →
        ai + gi ≤ aj + gj →
        (∃ ti : ℕ, ai + gi ≤ ti ∧ ti + L ≤ bi ∧ N₀ ≤ (ti : ℝ) ∧ (ti : ℝ) ≤ N₀ + Z) →
        (∃ tj : ℕ, aj + gj ≤ tj ∧ tj + L ≤ bj ∧ N₀ ≤ (tj : ℝ) ∧ (tj : ℝ) ≤ N₀ + Z) →
        ((min gi gj : ℕ) : ℝ) ≤ (L : ℝ) - Z ∧ (L : ℝ) - Z < ((max gi gj : ℕ) : ℝ) := by
      intro ai bi gi aj bj gj hri hrj hne htau hti htj
      rcases hti with ⟨ti, hti1, hti2, htiN, htiZ⟩
      rcases htj with ⟨tj, htj1, htj2, htjN, htjZ⟩
      have hN0_nn : 0 ≤ N₀ := div_nonneg (by linarith) hh.le
      have hZ_lt_L : Z < (L : ℝ) := by
        dsimp only [Z]
        have hpos : (0 : ℝ) < 1 + 2 * h := by positivity
        rw [div_lt_iff₀ hpos]
        have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
        nlinarith
      have htau_j_le : ((aj + gj : ℕ) : ℝ) ≤ N₀ + Z := le_trans (by exact_mod_cast htj1) htjZ
      have hbi_ge : N₀ + (L : ℝ) ≤ (bi : ℝ) := by
        have h1 : (ti : ℝ) + (L : ℝ) ≤ (bi : ℝ) := by exact_mod_cast hti2
        linarith
      have hbj_ge : ((aj + gj : ℕ) : ℝ) + (L : ℝ) ≤ (bj : ℝ) := by
        have h1 : (tj : ℝ) + (L : ℝ) ≤ (bj : ℝ) := by exact_mod_cast htj2
        have h2 : ((aj + gj : ℕ) : ℝ) ≤ (tj : ℝ) := by exact_mod_cast htj1
        linarith
      have hX_pos_r : (L : ℝ) - Z ≤ (min bi bj : ℕ) - ((aj + gj : ℕ) : ℝ) := by
        have hmin : (min bi bj : ℕ) = bi ∨ (min bi bj : ℕ) = bj := min_choice bi bj
        rcases hmin with h | h <;> rw [h]
        · linarith
        · have hZ_nn : 0 ≤ Z := by dsimp only [Z]; positivity
          linarith
      have hXne : aj + gj < min bi bj := by
        have : ((aj + gj : ℕ) : ℝ) < ((min bi bj : ℕ) : ℝ) := by linarith
        exact_mod_cast this
      obtain ⟨_, hP1, hP2⟩ := hP ai bi gi aj bj gj hri hrj hne htau hXne
      -- Also refine |X| ≥ L - D where D = max 0 (τ_j - (b_i - L)) ≤ Z
      set ci : ℕ := bi - L
      have hci_ge_N0 : N₀ ≤ (ci : ℝ) := by
        have : (ti : ℝ) ≤ (ci : ℝ) := by exact_mod_cast (by omega : ti ≤ ci)
        linarith
      set D_gap : ℝ := max 0 (((aj + gj : ℕ) : ℝ) - (ci : ℝ))
      have hD_le_Z : D_gap ≤ Z := max_le (by dsimp only [Z]; positivity) (by linarith)
      have hX_ge_LD : (L : ℝ) - D_gap ≤ ((min bi bj - (aj + gj) : ℕ) : ℝ) := by
        have hsub : ((min bi bj - (aj + gj) : ℕ) : ℝ) = ((min bi bj : ℕ) : ℝ) - ((aj + gj : ℕ) : ℝ) := by
          rw [Nat.cast_sub hXne.le]
        rw [hsub]
        have hmin : min bi bj = bi ∨ min bi bj = bj := min_choice bi bj
        rcases hmin with h | h <;> rw [h]
        · have hbi_eq : (bi : ℝ) = (ci : ℝ) + (L : ℝ) := by
            have : bi = ci + L := by dsimp only [ci]; omega
            exact_mod_cast this
          have hD_ge : ((aj + gj : ℕ) : ℝ) - (ci : ℝ) ≤ D_gap := le_max_right _ _
          linarith
        · have hD_nn : 0 ≤ D_gap := le_max_left _ _
          linarith
      have hmin_g_le_tau : min gi gj ≤ aj + gj := by omega
      have hmin_bound : ((min gi gj : ℕ) : ℝ) ≤ (L : ℝ) - Z := by
        have hP1' : (L : ℝ) - D_gap ≤ h * (((aj + gj : ℕ) : ℝ) - ((min gi gj : ℕ) : ℝ)) + C := by
          rw [Nat.cast_sub hmin_g_le_tau] at hP1
          linarith
        -- From (L - D_gap) ≤ h * (τ_j - min_g) + C, get h * min_g ≤ h * (τ_j - N₀) + D_gap ≤ (1 + h) * Z
        have hN0_eq : h * N₀ = (L : ℝ) - C := mul_div_cancel₀ _ hh.ne'
        have h1 : h * ((min gi gj : ℕ) : ℝ) ≤ h * (((aj + gj : ℕ) : ℝ) - N₀) + D_gap := by linarith
        have h2 : h * ((min gi gj : ℕ) : ℝ) ≤ (1 + h) * Z := by nlinarith
        have h3 : (1 + h) * Z = h * ((L : ℝ) - Z) := by
          dsimp only [Z]
          have hpos : (1 + 2 * h : ℝ) ≠ 0 := by positivity
          field_simp
          ring
        have h4 : h * ((min gi gj : ℕ) : ℝ) ≤ h * ((L : ℝ) - Z) := by linarith
        exact le_of_mul_le_mul_left h4 hh
      have hmax_bound : (L : ℝ) - Z < ((max gi gj : ℕ) : ℝ) := by
        have hP2_r : ((min bi bj - (aj + gj) : ℕ) : ℝ) + 2 ≤ ((max gi gj : ℕ) : ℝ) := by exact_mod_cast hP2
        have hsub : ((min bi bj - (aj + gj) : ℕ) : ℝ) = ((min bi bj : ℕ) : ℝ) - ((aj + gj : ℕ) : ℝ) := by
          rw [Nat.cast_sub hXne.le]
        linarith
      exact ⟨hmin_bound, hmax_bound⟩
    intro ai bi gi aj bj gj hri hrj hne hti htj
    by_cases hle : ai + gi ≤ aj + gj
    · exact hord ai bi gi aj bj gj hri hrj hne hle hti htj
    · rw [min_comm, max_comm]
      exact hord aj bj gj ai bi gi hrj hri hne.symm (by omega) htj hti
  -- Apply hsplit to all 3 pairs of (g₁, g₂, g₃) and derive pigeonhole contradiction!
  have hs12 := hsplit a₁ b₁ g₁ a₂ b₂ g₂ hr1 hr2 h12 ht1 ht2
  have hs13 := hsplit a₁ b₁ g₁ a₃ b₃ g₃ hr1 hr3 h13 ht1 ht3
  have hs23 := hsplit a₂ b₂ g₂ a₃ b₃ g₃ hr2 hr3 h23 ht2 ht3
  by_cases hg1 : (g₁ : ℝ) ≤ (L : ℝ) - Z <;>
  by_cases hg2 : (g₂ : ℝ) ≤ (L : ℝ) - Z <;>
  by_cases hg3 : (g₃ : ℝ) ≤ (L : ℝ) - Z
  · have : ((max g₁ g₂ : ℕ) : ℝ) ≤ (L : ℝ) - Z := by rw [Nat.cast_max]; exact max_le hg1 hg2
    linarith [hs12.2]
  · have : ((max g₁ g₂ : ℕ) : ℝ) ≤ (L : ℝ) - Z := by rw [Nat.cast_max]; exact max_le hg1 hg2
    linarith [hs12.2]
  · have : ((max g₁ g₃ : ℕ) : ℝ) ≤ (L : ℝ) - Z := by rw [Nat.cast_max]; exact max_le hg1 hg3
    linarith [hs13.2]
  · have : (L : ℝ) - Z < ((min g₂ g₃ : ℕ) : ℝ) := by rw [Nat.cast_min]; exact lt_min (by linarith) (by linarith)
    linarith [hs23.1]
  · have : ((max g₂ g₃ : ℕ) : ℝ) ≤ (L : ℝ) - Z := by rw [Nat.cast_max]; exact max_le hg2 hg3
    linarith [hs23.2]
  · have : (L : ℝ) - Z < ((min g₁ g₃ : ℕ) : ℝ) := by rw [Nat.cast_min]; exact lt_min (by linarith) (by linarith)
    linarith [hs13.1]
  · have : (L : ℝ) - Z < ((min g₁ g₂ : ℕ) : ℝ) := by rw [Nat.cast_min]; exact lt_min (by linarith) (by linarith)
    linarith [hs12.1]
  · have : (L : ℝ) - Z < ((min g₁ g₂ : ℕ) : ℝ) := by rw [Nat.cast_min]; exact lt_min (by linarith) (by linarith)
    linarith [hs12.1]

/-- Number of integers `t < M` falling inside a real closed interval `[u, v]` (`u ≤ v`) is at most `v - u + 1`. -/
private lemma card_nat_in_real_Icc_le (M : ℕ) {u v : ℝ} (huv : u ≤ v) :
    (((Finset.range M).filter (fun t : ℕ => u ≤ (t : ℝ) ∧ (t : ℝ) ≤ v)).card : ℝ) ≤ v - u + 1 := by
  set S : Finset ℕ := (Finset.range M).filter (fun t : ℕ => u ≤ (t : ℝ) ∧ (t : ℝ) ≤ v)
  by_cases hne : S.Nonempty
  · let tmin : ℕ := S.min' hne
    let tmax : ℕ := S.max' hne
    have hmin_mem : tmin ∈ S := Finset.min'_mem S hne
    have hmax_mem : tmax ∈ S := Finset.max'_mem S hne
    have hle : tmin ≤ tmax := Finset.min'_le S tmax hmax_mem
    have hsub : S ⊆ Finset.Icc tmin tmax := fun t ht =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le S t ht, Finset.le_max' S t ht⟩
    have hcard : S.card ≤ tmax - tmin + 1 := by
      calc S.card ≤ (Finset.Icc tmin tmax).card := Finset.card_le_card hsub
        _ = tmax + 1 - tmin := Nat.card_Icc tmin tmax
        _ = tmax - tmin + 1 := by omega
    have hmin_ge : u ≤ (tmin : ℝ) := (Finset.mem_filter.mp hmin_mem).2.1
    have hmax_le : (tmax : ℝ) ≤ v := (Finset.mem_filter.mp hmax_mem).2.2
    have hcard_r : (S.card : ℝ) ≤ (tmax : ℝ) - (tmin : ℝ) + 1 := by
      have : ((tmax - tmin + 1 : ℕ) : ℝ) = (tmax : ℝ) - (tmin : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_one]
      rw [← this]
      exact_mod_cast hcard
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    linarith

/-- Non-repeat count in `[0, N)` equals the number of distinct length-`L` factors in prefix `N`. -/
private lemma card_image_wordFactor_eq_nonRepeat {α : Type*} (w : ℕ → α) (N L : ℕ) :
    ((Finset.range N).image (fun t => wordFactor w t L)).card =
      ((Finset.range N).filter (fun t => ∀ s < t, wordFactor w s L ≠ wordFactor w t L)).card := by
  set U : Finset ℕ := (Finset.range N).filter (fun t => ∀ s < t, wordFactor w s L ≠ wordFactor w t L)
  have himg : (Finset.range N).image (fun t => wordFactor w t L) = U.image (fun t => wordFactor w t L) := by
    ext f
    simp only [Finset.mem_image, Finset.mem_range, U, Finset.mem_filter]
    constructor
    · rintro ⟨t, htN, rfl⟩
      have hex : ∃ s : ℕ, wordFactor w s L = wordFactor w t L := ⟨t, rfl⟩
      let s0 : ℕ := Nat.find hex
      have hs0_eq : wordFactor w s0 L = wordFactor w t L := Nat.find_spec hex
      have hs0_le : s0 ≤ t := Nat.find_min' hex rfl
      refine ⟨s0, ⟨lt_of_le_of_lt hs0_le htN, fun s hs hfeq => ?_⟩, hs0_eq⟩
      exact Nat.find_min hex hs (hfeq.trans hs0_eq)
    · rintro ⟨t, ⟨htN, _⟩, rfl⟩
      exact ⟨t, htN, rfl⟩
  rw [himg]
  refine Finset.card_image_of_injOn fun t₁ ht₁ t₂ ht₂ hfeq => ?_
  simp only [U, Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ht₂.2 t₁ hlt hfeq
  · exact ht₁.2 t₂ hgt hfeq.symm

/-- **Headline Theorem 3 (`cycle-algebra` Theorem R — Complexity of Height-Bounded Words):**
For any infinite word `w : ℕ → α` satisfying `(H)` (`HeightBoundedRep w h C`, `h > 0`), and any
`L ≥ 1` with `C ≤ L`, setting `N₀ := (L - C) / h`, `Z := h * L / (1 + 2 * h)`, and
`N_pref := Nat.floor (N₀ + Z) + 1`, for every `N ≥ N_pref`:
`L / h + h * L / ((1 + 2 * h) * (1 + h)²) - C / h - 3 ≤ #({wordFactor w t L | t < N})`. -/
theorem theorem_R_height_bounded_complexity {α : Type*} {w : ℕ → α} {h C : ℝ}
    (hh : 0 < h) (hH : HeightBoundedRep w h C) {L : ℕ} (hL : 1 ≤ L) (hCL : C ≤ (L : ℝ)) :
    let N₀ : ℝ := ((L : ℝ) - C) / h
    let Z : ℝ := h * (L : ℝ) / (1 + 2 * h)
    ∀ N : ℕ, Nat.floor (N₀ + Z) + 1 ≤ N →
      (L : ℝ) / h + h * (L : ℝ) / ((1 + 2 * h) * (1 + h) ^ 2) - C / h - 3 ≤
        (((Finset.range N).image (fun t => wordFactor w t L)).card : ℝ) := by
  intro N₀ Z N hN
  have hN0_nn : 0 ≤ N₀ := div_nonneg (by linarith) hh.le
  have hZ_nn : 0 ≤ Z := by dsimp only [Z]; positivity
  set M : ℕ := Nat.floor (N₀ + Z) + 1
  have hM_le_N : M ≤ N := hN
  have hmono : ((Finset.range M).image (fun t => wordFactor w t L)).card ≤
      ((Finset.range N).image (fun t => wordFactor w t L)).card :=
    Finset.card_le_card (Finset.image_subset_image (Finset.range_mono hM_le_N))
  have hmono_r : (((Finset.range M).image (fun t => wordFactor w t L)).card : ℝ) ≤
      (((Finset.range N).image (fun t => wordFactor w t L)).card : ℝ) := by exact_mod_cast hmono
  refine le_trans ?_ hmono_r
  rw [card_image_wordFactor_eq_nonRepeat]
  set R_set : Finset ℕ := (Finset.range M).filter (fun t => ∃ s < t, wordFactor w s L = wordFactor w t L)
  have hpart : ((Finset.range M).filter (fun t => ∀ s < t, wordFactor w s L ≠ wordFactor w t L)).card +
      R_set.card = M := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.range M) (fun t => ∀ s < t, wordFactor w s L ≠ wordFactor w t L)
    rw [Finset.card_range] at h
    convert h using 3
    ext t; simp [R_set]
  -- Every t ∈ R_set is covered by some run ρ = (a, b, g) with a + g ≤ t, t + L ≤ b, N₀ ≤ a + g ≤ t ≤ N₀ + Z!
  have hR_cover : ∀ t ∈ R_set, ∃ ρ : ℕ × ℕ × ℕ,
      IsRun w ρ.1 ρ.2.1 ρ.2.2 ∧ ρ.1 + ρ.2.2 ≤ t ∧ t + L ≤ ρ.2.1 ∧
      N₀ ≤ ((ρ.1 + ρ.2.2 : ℕ) : ℝ) ∧ ((ρ.1 + ρ.2.2 : ℕ) : ℝ) ≤ N₀ + Z ∧
      ((ρ.2.1 - L : ℕ) : ℝ) ≤ ((ρ.1 + ρ.2.2 : ℕ) : ℝ) + h * (((ρ.1 + ρ.2.2 : ℕ) : ℝ) - N₀) := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_range] at ht
    rcases ht with ⟨htM, s, hst, hfeq⟩
    have hper : IsPeriodicOn w s (t + L) (t - s) := by
      refine ⟨by omega, fun x hx1 hx2 => ?_⟩
      have hi : x - s < L := by omega
      have h := congrFun hfeq ⟨x - s, hi⟩
      dsimp only [wordFactor] at h
      rw [show s + (x - s) = x by omega, show t + (x - s) = x + (t - s) by omega] at h
      exact h
    obtain ⟨a, b, g, hrun, htau_le, hb_ge⟩ := exists_run_covering hh hH (t - s) s (t + L) hper (by omega)
    have htau_le_t : a + g ≤ t := by omega
    have hbd := periodic_right_bound hH hrun.1 (by have := hrun.2.1; omega)
    have hL_le : (L : ℝ) ≤ h * ((a + g : ℕ) : ℝ) + C := by
      have : L ≤ b - (a + g) := by omega
      exact le_trans (by exact_mod_cast this) hbd
    have hN0_le_tau : N₀ ≤ ((a + g : ℕ) : ℝ) := by
      dsimp only [N₀]
      exact (div_le_iff₀ hh).mpr (by linarith)
    have ht_le_NZ : (t : ℝ) ≤ N₀ + Z := by
      have : t ≤ Nat.floor (N₀ + Z) := by dsimp only [M] at htM; omega
      exact le_trans (by exact_mod_cast this) (Nat.floor_le (by linarith))
    have htau_le_NZ : ((a + g : ℕ) : ℝ) ≤ N₀ + Z :=
      le_trans (by exact_mod_cast htau_le_t) ht_le_NZ
    have hc_ub : ((b - L : ℕ) : ℝ) ≤ ((a + g : ℕ) : ℝ) + h * (((a + g : ℕ) : ℝ) - N₀) := by
      have hN0_eq : h * N₀ = (L : ℝ) - C := mul_div_cancel₀ _ hh.ne'
      have hb_cast : ((b - (a + g) : ℕ) : ℝ) = (b : ℝ) - ((a + g : ℕ) : ℝ) :=
        Nat.cast_sub (by have := hrun.2.1; omega)
      have hc_cast : ((b - L : ℕ) : ℝ) = (b : ℝ) - (L : ℝ) := Nat.cast_sub (by omega)
      rw [hb_cast] at hbd
      rw [hc_cast]
      linarith
    exact ⟨(a, b, g), hrun, htau_le_t, hb_ge, hN0_le_tau, htau_le_NZ, hc_ub⟩
  -- Pick one covering run per t ∈ R_set; by Lemma W, the set of chosen runs has card ≤ 2!
  choose runOf hrunOf using fun t (ht : t ∈ R_set) => hR_cover t ht
  set Runs : Finset (ℕ × ℕ × ℕ) := R_set.attach.image (fun x => runOf x.1 x.2)
  have hRuns_card : Runs.card ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ Runs.card := by omega
    obtain ⟨S3, hS3_sub, hS3_card⟩ := Finset.exists_subset_card_eq h3
    rw [Finset.card_eq_three] at hS3_card
    rcases hS3_card with ⟨ρ₁, ρ₂, ρ₃, h12, h13, h23, rfl⟩
    have hmem1 : ρ₁ ∈ Runs := hS3_sub (by simp)
    have hmem2 : ρ₂ ∈ Runs := hS3_sub (by simp)
    have hmem3 : ρ₃ ∈ Runs := hS3_sub (by simp)
    rcases Finset.mem_image.mp hmem1 with ⟨⟨t₁, ht₁⟩, _, hρ₁⟩
    rcases Finset.mem_image.mp hmem2 with ⟨⟨t₂, ht₂⟩, _, hρ₂⟩
    rcases Finset.mem_image.mp hmem3 with ⟨⟨t₃, ht₃⟩, _, hρ₃⟩
    have hr1 := hrunOf t₁ ht₁; rw [hρ₁] at hr1
    have hr2 := hrunOf t₂ ht₂; rw [hρ₂] at hr2
    have hr3 := hrunOf t₃ ht₃; rw [hρ₃] at hr3
    have ht_le : ∀ t ∈ R_set, N₀ ≤ (t : ℝ) ∧ (t : ℝ) ≤ N₀ + Z := by
      intro t ht
      have hr := hrunOf t ht
      have htM : t < M := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
      have htle : t ≤ Nat.floor (N₀ + Z) := by dsimp only [M] at htM; omega
      exact ⟨le_trans hr.2.2.2.1 (by exact_mod_cast hr.2.1),
             le_trans (by exact_mod_cast htle) (Nat.floor_le (by linarith))⟩
    exact (theorem_run_pair_and_two_run_window hh hH).2 L hL hCL
      ρ₁.1 ρ₁.2.1 ρ₁.2.2 ρ₂.1 ρ₂.2.1 ρ₂.2.2 ρ₃.1 ρ₃.2.1 ρ₃.2.2
      hr1.1 hr2.1 hr3.1 h12 h13 h23
      ⟨t₁, hr1.2.1, hr1.2.2.1, (ht_le t₁ ht₁).1, (ht_le t₁ ht₁).2⟩
      ⟨t₂, hr2.2.1, hr2.2.2.1, (ht_le t₂ ht₂).1, (ht_le t₂ ht₂).2⟩
      ⟨t₃, hr3.2.1, hr3.2.2.1, (ht_le t₃ ht₃).1, (ht_le t₃ ht₃).2⟩
  -- Extract 0 ≤ z₁ ≤ z₂ ≤ Z such that every t ∈ R_set lies in [N₀+z₁, N₀+(1+h)z₁] ∪ [N₀+z₂, N₀+(1+h)z₂]!
  have hex_z : ∃ z₁ z₂ : ℝ, 0 ≤ z₁ ∧ z₁ ≤ z₂ ∧ z₂ ≤ Z ∧
      ∀ t ∈ R_set,
        (N₀ + z₁ ≤ (t : ℝ) ∧ (t : ℝ) ≤ min (N₀ + (1 + h) * z₁) (N₀ + Z)) ∨
        (N₀ + z₂ ≤ (t : ℝ) ∧ (t : ℝ) ≤ min (N₀ + (1 + h) * z₂) (N₀ + Z)) := by
    have h012 : Runs.card = 0 ∨ Runs.card = 1 ∨ Runs.card = 2 := by omega
    rcases h012 with hc0 | hc1 | hc2
    · refine ⟨Z, Z, hZ_nn, le_rfl, le_rfl, fun t ht => ?_⟩
      have hmem : runOf t ht ∈ Runs := Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩
      rw [Finset.card_eq_zero.mp hc0] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    · rcases Finset.card_eq_one.mp hc1 with ⟨ρ₁, hRuns_eq⟩
      have hmem1 : ρ₁ ∈ Runs := by rw [hRuns_eq]; exact Finset.mem_singleton_self _
      rcases Finset.mem_image.mp hmem1 with ⟨⟨t₁, ht₁⟩, _, hρ₁⟩
      have hr1 := hrunOf t₁ ht₁; rw [hρ₁] at hr1
      set z₁ : ℝ := ((ρ₁.1 + ρ₁.2.2 : ℕ) : ℝ) - N₀
      refine ⟨z₁, Z, by linarith [hr1.2.2.2.1], by linarith [hr1.2.2.2.2.1], le_rfl, fun t ht => ?_⟩
      left
      have hmem : runOf t ht ∈ Runs := Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩
      rw [hRuns_eq, Finset.mem_singleton] at hmem
      have hrt := hrunOf t ht; rw [hmem] at hrt
      have htM : t < M := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
      have htle : (t : ℝ) ≤ N₀ + Z := le_trans (by exact_mod_cast (by omega : t ≤ Nat.floor (N₀ + Z))) (Nat.floor_le (by linarith))
      have ht_lo : N₀ + z₁ ≤ (t : ℝ) := by
        have h1 : ((ρ₁.1 + ρ₁.2.2 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hrt.2.1
        dsimp only [z₁]; linarith
      have ht_hi : (t : ℝ) ≤ N₀ + (1 + h) * z₁ := by
        have h1 : (t : ℝ) ≤ ((ρ₁.2.1 - L : ℕ) : ℝ) := by exact_mod_cast (by omega : t ≤ ρ₁.2.1 - L)
        dsimp only [z₁]; linarith [hrt.2.2.2.2.2]
      exact ⟨ht_lo, le_min ht_hi htle⟩
    · rcases Finset.card_eq_two.mp hc2 with ⟨ρa, ρb, _, hRuns_eq⟩
      have hmema : ρa ∈ Runs := by rw [hRuns_eq]; simp
      have hmemb : ρb ∈ Runs := by rw [hRuns_eq]; simp
      rcases Finset.mem_image.mp hmema with ⟨⟨ta, hta⟩, _, hρa⟩
      rcases Finset.mem_image.mp hmemb with ⟨⟨tb, htb⟩, _, hρb⟩
      have hra := hrunOf ta hta; rw [hρa] at hra
      have hrb := hrunOf tb htb; rw [hρb] at hrb
      set za : ℝ := ((ρa.1 + ρa.2.2 : ℕ) : ℝ) - N₀
      set zb : ℝ := ((ρb.1 + ρb.2.2 : ℕ) : ℝ) - N₀
      refine ⟨min za zb, max za zb, le_min (by linarith [hra.2.2.2.1]) (by linarith [hrb.2.2.2.1]),
        min_le_max, max_le (by linarith [hra.2.2.2.2.1]) (by linarith [hrb.2.2.2.2.1]), fun t ht => ?_⟩
      have hmem : runOf t ht ∈ Runs := Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩
      rw [hRuns_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
      have htM : t < M := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
      have htle : (t : ℝ) ≤ N₀ + Z := le_trans (by exact_mod_cast (by omega : t ≤ Nat.floor (N₀ + Z))) (Nat.floor_le (by linarith))
      have hrt := hrunOf t ht
      rcases hmem with hmem' | hmem'
      · rw [hmem'] at hrt
        have ht_lo : N₀ + za ≤ (t : ℝ) := by
          have h1 : ((ρa.1 + ρa.2.2 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hrt.2.1
          dsimp only [za]; linarith
        have ht_hi : (t : ℝ) ≤ N₀ + (1 + h) * za := by
          have h1 : (t : ℝ) ≤ ((ρa.2.1 - L : ℕ) : ℝ) := by exact_mod_cast (by omega : t ≤ ρa.2.1 - L)
          dsimp only [za]; linarith [hrt.2.2.2.2.2]
        by_cases hzab : za ≤ zb
        · left; rw [min_eq_left hzab]; exact ⟨ht_lo, le_min ht_hi htle⟩
        · right; rw [max_eq_left (by linarith)]; exact ⟨ht_lo, le_min ht_hi htle⟩
      · rw [hmem'] at hrt
        have ht_lo : N₀ + zb ≤ (t : ℝ) := by
          have h1 : ((ρb.1 + ρb.2.2 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hrt.2.1
          dsimp only [zb]; linarith
        have ht_hi : (t : ℝ) ≤ N₀ + (1 + h) * zb := by
          have h1 : (t : ℝ) ≤ ((ρb.2.1 - L : ℕ) : ℝ) := by exact_mod_cast (by omega : t ≤ ρb.2.1 - L)
          dsimp only [zb]; linarith [hrt.2.2.2.2.2]
        by_cases hzab : za ≤ zb
        · right; rw [max_eq_right hzab]; exact ⟨ht_lo, le_min ht_hi htle⟩
        · left; rw [min_eq_right (by linarith)]; exact ⟨ht_lo, le_min ht_hi htle⟩
  rcases hex_z with ⟨z₁, z₂, hz1_nn, hz12, hz2_Z, hcov⟩
  -- Gap chaining: Z ≤ (1 + h)² * (g₁ + g₂ + g₃)
  set g₁ : ℝ := z₁
  set g₂ : ℝ := max (z₂ - (1 + h) * z₁) 0
  set g₃ : ℝ := max (Z - (1 + h) * z₂) 0
  have hgap_lb : Z / (1 + h) ^ 2 ≤ g₁ + g₂ + g₃ := by
    have h1 : z₂ ≤ (1 + h) * z₁ + g₂ := by dsimp only [g₂]; linarith [le_max_left (z₂ - (1 + h) * z₁) 0]
    have h2 : Z ≤ (1 + h) * z₂ + g₃ := by dsimp only [g₃]; linarith [le_max_left (Z - (1 + h) * z₂) 0]
    have h1h : (1 : ℝ) ≤ 1 + h := by linarith
    have h1h_sq : (1 : ℝ) ≤ (1 + h) ^ 2 := by nlinarith
    have hg2_nn : 0 ≤ g₂ := le_max_right _ _
    have hg3_nn : 0 ≤ g₃ := le_max_right _ _
    have h3 : Z ≤ (1 + h) ^ 2 * (g₁ + g₂ + g₃) := by
      have h3a : (1 + h) * z₂ ≤ (1 + h) ^ 2 * z₁ + (1 + h) * g₂ := by nlinarith
      have h1h_le_sq : 1 + h ≤ (1 + h) ^ 2 := by nlinarith
      have h3b : (1 + h) * g₂ ≤ (1 + h) ^ 2 * g₂ := mul_le_mul_of_nonneg_right h1h_le_sq hg2_nn
      have h3c : g₃ ≤ (1 + h) ^ 2 * g₃ := by nlinarith
      dsimp only [g₁]
      linarith
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (1 + h) ^ 2)).mpr (by linarith)
  -- Bound R_set.card ≤ Z - (g₁ + g₂ + g₃) + 2 using at most 2 closed intervals!
  have hR_card_ub : (R_set.card : ℝ) ≤ Z - (g₁ + g₂ + g₃) + 2 := by
    by_cases hov : z₂ ≤ (1 + h) * z₁
    · -- Overlapping case: g₂ = 0, single interval [N₀ + z₁, min (N₀ + (1 + h) * z₂) (N₀ + Z)]
      have hg2_0 : g₂ = 0 := max_eq_right (by linarith)
      have huv : N₀ + z₁ ≤ min (N₀ + (1 + h) * z₂) (N₀ + Z) :=
        le_min (by nlinarith) (by linarith)
      have hsub : R_set ⊆ (Finset.range M).filter
          (fun t : ℕ => N₀ + z₁ ≤ (t : ℝ) ∧ (t : ℝ) ≤ min (N₀ + (1 + h) * z₂) (N₀ + Z)) := by
        intro t ht
        rw [Finset.mem_filter]
        refine ⟨(Finset.mem_filter.mp ht).1, ?_⟩
        rcases hcov t ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1, le_trans h2 (min_le_min_right _ (by nlinarith))⟩
        · exact ⟨by linarith, h2⟩
      have hcard := card_nat_in_real_Icc_le M huv
      have hle : (R_set.card : ℝ) ≤
          (((Finset.range M).filter
            (fun t : ℕ => N₀ + z₁ ≤ (t : ℝ) ∧ (t : ℝ) ≤ min (N₀ + (1 + h) * z₂) (N₀ + Z))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hmin_le : min (N₀ + (1 + h) * z₂) (N₀ + Z) = N₀ + Z - g₃ := by
        dsimp only [g₃]
        by_cases h3 : Z ≤ (1 + h) * z₂
        · rw [min_eq_right (by linarith), max_eq_right (by linarith), sub_zero]
        · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
      rw [hmin_le] at hcard hle
      dsimp only [g₁]
      linarith
    · -- Disjoint case: (1 + h) * z₁ < z₂ ≤ Z, two intervals of total length ≤ Z - (g₁ + g₂ + g₃)
      have h1h_lt : (1 + h) * z₁ < z₂ := lt_of_not_ge hov
      have hg2_eq : g₂ = z₂ - (1 + h) * z₁ := max_eq_left (by linarith)
      have huv1 : N₀ + z₁ ≤ N₀ + (1 + h) * z₁ := by nlinarith
      have huv2 : N₀ + z₂ ≤ min (N₀ + (1 + h) * z₂) (N₀ + Z) :=
        le_min (by nlinarith) (by linarith)
      set I1 := (Finset.range M).filter (fun t : ℕ => N₀ + z₁ ≤ (t : ℝ) ∧ (t : ℝ) ≤ N₀ + (1 + h) * z₁)
      set I2 := (Finset.range M).filter (fun t : ℕ => N₀ + z₂ ≤ (t : ℝ) ∧ (t : ℝ) ≤ min (N₀ + (1 + h) * z₂) (N₀ + Z))
      have hsub : R_set ⊆ I1 ∪ I2 := by
        intro t ht
        rw [Finset.mem_union]
        rcases hcov t ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; rw [Finset.mem_filter]; exact ⟨(Finset.mem_filter.mp ht).1, h1, le_trans h2 (min_le_left _ _)⟩
        · right; rw [Finset.mem_filter]; exact ⟨(Finset.mem_filter.mp ht).1, h1, h2⟩
      have hcard_u : (R_set.card : ℝ) ≤ (I1.card : ℝ) + (I2.card : ℝ) := by
        have : R_set.card ≤ I1.card + I2.card := le_trans (Finset.card_le_card hsub) (Finset.card_union_le I1 I2)
        exact_mod_cast this
      have hc1 := card_nat_in_real_Icc_le M huv1
      have hc2 := card_nat_in_real_Icc_le M huv2
      have hmin_le : min (N₀ + (1 + h) * z₂) (N₀ + Z) = N₀ + Z - g₃ := by
        dsimp only [g₃]
        by_cases h3 : Z ≤ (1 + h) * z₂
        · rw [min_eq_right (by linarith), max_eq_right (by linarith), sub_zero]
        · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
      dsimp only [I1, I2] at hcard_u
      rw [hmin_le] at hc2 hcard_u
      dsimp only [g₁]
      linarith
  -- Conclude: nonRepeat = M - R_set.card ≥ (N₀ + Z) - (Z - Z/(1+h)² + 2) ≥ N₀ + Z/(1+h)² - 3!
  have hM_gt : N₀ + Z < (M : ℝ) := by
    dsimp only [M]; push_cast; exact Nat.lt_floor_add_one (N₀ + Z)
  have hpart_r : (((Finset.range M).filter (fun t => ∀ s < t, wordFactor w s L ≠ wordFactor w t L)).card : ℝ) +
      (R_set.card : ℝ) = (M : ℝ) := by exact_mod_cast hpart
  have halg : (L : ℝ) / h + h * (L : ℝ) / ((1 + 2 * h) * (1 + h) ^ 2) - C / h =
      N₀ + Z / (1 + h) ^ 2 := by
    dsimp only [N₀, Z]; field_simp; ring
  linarith

/-- Local compressed Collatz map `Tcomp n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2`. -/
def Tcomp (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Compressed Collatz parity word `collatzWord n₀ t = (Tcomp^[t] n₀) % 2`. -/
def collatzWord (n₀ t : ℕ) : ℕ :=
  (Tcomp^[t] n₀) % 2

private lemma iter_add_w295 (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => rw [Nat.succ_add, Collatz.iter, Collatz.iter, ih]

private lemma collatz_iter_of_Tcomp_w295 (t n : ℕ) :
    ∃ s : ℕ, s ≤ 2 * t ∧ Collatz.iter s n = Tcomp^[t] n := by
  induction t generalizing n with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    rcases ih (Tcomp n) with ⟨s, hs, hiter⟩
    by_cases h : n % 2 = 0
    · refine ⟨1 + s, by omega, ?_⟩
      rw [iter_add_w295]
      have h1 : Collatz.iter 1 n = Tcomp n := by simp [Collatz.iter, Collatz.step, Tcomp, h]
      rw [h1, hiter]
    · refine ⟨2 + s, by omega, ?_⟩
      rw [iter_add_w295]
      have h3e : (3 * n + 1) % 2 = 0 := by omega
      have h2 : Collatz.iter 2 n = Tcomp n := by simp [Collatz.iter, Collatz.step, Tcomp, h, h3e]
      rw [h2, hiter]

private lemma Tcomp_growth_bound (k n : ℕ) :
    (Tcomp^[k] n : ℝ) + 1 ≤ (3 / 2 : ℝ) ^ k * ((n : ℝ) + 1) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, pow_succ, mul_assoc]
    have hstep : (Tcomp n : ℝ) + 1 ≤ (3 / 2 : ℝ) * ((n : ℝ) + 1) := by
      unfold Tcomp
      by_cases h : n % 2 = 0
      · simp only [h, ite_true]
        have h2 : 2 * (n / 2) = n := by omega
        have h2r : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h2
        linarith
      · simp only [h, ite_false]
        have h2 : 2 * ((3 * n + 1) / 2) = 3 * n + 1 := by omega
        have h2r : (2 : ℝ) * (((3 * n + 1) / 2 : ℕ) : ℝ) = 3 * (n : ℝ) + 1 := by exact_mod_cast h2
        linarith
    exact le_trans (ih (Tcomp n)) (mul_le_mul_of_nonneg_left hstep (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) k))

private lemma Tcomp_parity_dvd : ∀ m x y : ℕ,
    (∀ i < m, collatzWord x i = collatzWord y i) →
    ((2 ^ m : ℕ) : ℤ) ∣ ((x : ℤ) - (y : ℤ)) := by
  intro m
  induction m with
  | zero => intro x y _; simp
  | succ m ih =>
    intro x y hagree
    have h0 : x % 2 = y % 2 := hagree 0 (Nat.zero_lt_succ m)
    have hnext : ((2 ^ m : ℕ) : ℤ) ∣ ((Tcomp x : ℤ) - (Tcomp y : ℤ)) :=
      ih (Tcomp x) (Tcomp y) fun i hi => by
        simpa [collatzWord, Function.iterate_succ_apply] using hagree (i + 1) (by omega)
    rcases hnext with ⟨q, hq⟩
    unfold Tcomp at hq
    by_cases hp : x % 2 = 0
    · have hp' : y % 2 = 0 := by omega
      simp only [hp, hp', ite_true] at hq
      refine ⟨q, ?_⟩
      have hx : (x : ℤ) = 2 * ((x / 2 : ℕ) : ℤ) := by omega
      have hy : (y : ℤ) = 2 * ((y / 2 : ℕ) : ℤ) := by omega
      have hpow : ((2 ^ (m + 1) : ℕ) : ℤ) = 2 * ((2 ^ m : ℕ) : ℤ) := by push_cast; rw [pow_succ']
      rw [hpow]
      linarith
    · have hp' : y % 2 ≠ 0 := by omega
      simp only [hp, hp', ite_false] at hq
      have h3dvd : ((2 ^ (m + 1) : ℕ) : ℤ) ∣ (3 * ((x : ℤ) - (y : ℤ))) := by
        refine ⟨q, ?_⟩
        have hx : 3 * (x : ℤ) + 1 = 2 * (((3 * x + 1) / 2 : ℕ) : ℤ) := by omega
        have hy : 3 * (y : ℤ) + 1 = 2 * (((3 * y + 1) / 2 : ℕ) : ℤ) := by omega
        have hpow : ((2 ^ (m + 1) : ℕ) : ℤ) = 2 * ((2 ^ m : ℕ) : ℤ) := by push_cast; rw [pow_succ']
        rw [hpow]
        linarith
      have hcop : IsCoprime ((2 ^ (m + 1) : ℕ) : ℤ) (3 : ℤ) := by
        have : Nat.Coprime (2 ^ (m + 1)) 3 := (by decide : Nat.Coprime 2 3).pow_left _
        exact Nat.isCoprime_iff_coprime.mpr this
      exact hcop.dvd_of_dvd_mul_left h3dvd

/-- Morse–Hedlund lower bound: if `w` is not eventually periodic (`∀ g ≥ 1, ∀ a, ∃ x ≥ a, w x ≠ w (x + g)`),
then for every `L : ℕ`, there exists `N : ℕ` with `L + 1 ≤ #({wordFactor w t L | t < N})`. -/
private lemma morse_hedlund_lower {α : Type*} {w : ℕ → α}
    (haper : ∀ a g : ℕ, 1 ≤ g → ∃ x : ℕ, a ≤ x ∧ w x ≠ w (x + g)) :
    ∀ L : ℕ, ∃ N : ℕ, L + 1 ≤ ((Finset.range N).image (fun t => wordFactor w t L)).card := by
  intro L
  induction L with
  | zero =>
    refine ⟨1, ?_⟩
    simp
  | succ L ih =>
    rcases ih with ⟨N, hN⟩
    set S_L : Finset (Fin L → α) := (Finset.range N).image (fun t => wordFactor w t L)
    -- If every factor in S_L has a unique right-extension over all t : ℕ, then w is eventually periodic!
    by_cases hbranch : ∃ f ∈ S_L, ∃ t₁ t₂ : ℕ,
        wordFactor w t₁ L = f ∧ wordFactor w t₂ L = f ∧ w (t₁ + L) ≠ w (t₂ + L)
    · rcases hbranch with ⟨f, hf, t₁, t₂, ht1, ht2, hne⟩
      set M : ℕ := max N (max (t₁ + 1) (t₂ + 1))
      refine ⟨M, ?_⟩
      -- Map each length-(L+1) factor to its length-L prefix: surjective onto S_L, and f has ≥ 2 preimages!
      let pref : (Fin (L + 1) → α) → (Fin L → α) := fun g i => g ⟨i.val, by omega⟩
      set S_L1 : Finset (Fin (L + 1) → α) := (Finset.range M).image (fun t => wordFactor w t (L + 1))
      have hcard_eq : S_L1.card = ∑ g ∈ S_L1.image pref, (S_L1.filter (fun u => pref u = g)).card :=
        Finset.card_eq_sum_card_image pref S_L1
      have hSL_sub : S_L ⊆ S_L1.image pref := by
        intro g hg
        rcases Finset.mem_image.mp hg with ⟨t, htN, rfl⟩
        rw [Finset.mem_image]
        refine ⟨wordFactor w t (L + 1), Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by
          have := Finset.mem_range.mp htN; omega), rfl⟩, rfl⟩
      have hf_ge2 : 2 ≤ (S_L1.filter (fun u => pref u = f)).card := by
        let u₁ := wordFactor w t₁ (L + 1)
        let u₂ := wordFactor w t₂ (L + 1)
        have hu1 : u₁ ∈ S_L1.filter (fun u => pref u = f) := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_image.mpr ⟨t₁, Finset.mem_range.mpr (by omega), rfl⟩, ht1⟩
        have hu2 : u₂ ∈ S_L1.filter (fun u => pref u = f) := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_image.mpr ⟨t₂, Finset.mem_range.mpr (by omega), rfl⟩, ht2⟩
        have h12 : u₁ ≠ u₂ := fun h => hne (congrFun h ⟨L, Nat.lt_succ_self L⟩)
        have hsub : ({u₁, u₂} : Finset _) ⊆ S_L1.filter (fun u => pref u = f) := by
          intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h2 : ({u₁, u₂} : Finset _).card = 2 := Finset.card_pair h12
        calc 2 = ({u₁, u₂} : Finset _).card := h2.symm
          _ ≤ (S_L1.filter (fun u => pref u = f)).card := Finset.card_le_card hsub
      have hge1 : ∀ g ∈ S_L, 1 ≤ (S_L1.filter (fun u => pref u = g)).card := by
        intro g hg
        have hg' : g ∈ S_L1.image pref := hSL_sub hg
        rcases Finset.mem_image.mp hg' with ⟨u, hu, rfl⟩
        exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
      have hsum_ge : S_L.card + 1 ≤ ∑ g ∈ S_L, (S_L1.filter (fun u => pref u = g)).card := by
        rw [← Finset.add_sum_erase _ _ hf]
        have herase : (S_L.erase f).card ≤ ∑ g ∈ S_L.erase f, (S_L1.filter (fun u => pref u = g)).card := by
          calc (S_L.erase f).card = ∑ _g ∈ S_L.erase f, 1 := by simp
            _ ≤ ∑ g ∈ S_L.erase f, (S_L1.filter (fun u => pref u = g)).card :=
              Finset.sum_le_sum fun g hg => hge1 g (Finset.mem_of_mem_erase hg)
        have hcard_er : (S_L.erase f).card + 1 = S_L.card := Finset.card_erase_add_one hf
        omega
      have hsum_le : ∑ g ∈ S_L, (S_L1.filter (fun u => pref u = g)).card ≤ S_L1.card := by
        rw [hcard_eq]
        exact Finset.sum_le_sum_of_subset hSL_sub
      omega
    · -- No factor in S_L right-branches: check if any repeat occurs among [0, S_L.card]!
      -- Actually S_L only covers [0, N); use pigeonhole on [0, N] directly if S_L = all factors,
      -- OR pick M large enough that some factor repeats OR a new factor outside S_L appears!
      by_cases hnew : ∃ t : ℕ, wordFactor w t L ∉ S_L
      · rcases hnew with ⟨t_new, ht_new⟩
        set M : ℕ := max N (t_new + 1)
        refine ⟨M, ?_⟩
        let pref : (Fin (L + 1) → α) → (Fin L → α) := fun g i => g ⟨i.val, by omega⟩
        set S_L1 : Finset (Fin (L + 1) → α) := (Finset.range M).image (fun t => wordFactor w t (L + 1))
        have hsub : insert (wordFactor w t_new L) S_L ⊆ S_L1.image pref := by
          intro g hg
          rw [Finset.mem_insert] at hg
          rcases hg with rfl | hg
          · exact Finset.mem_image.mpr ⟨wordFactor w t_new (L + 1),
              Finset.mem_image.mpr ⟨t_new, Finset.mem_range.mpr (by omega), rfl⟩, rfl⟩
          · rcases Finset.mem_image.mp hg with ⟨t, htN, rfl⟩
            exact Finset.mem_image.mpr ⟨wordFactor w t (L + 1),
              Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by have := Finset.mem_range.mp htN; omega), rfl⟩, rfl⟩
        calc
          L + 1 + 1 ≤ S_L.card + 1 := by omega
          _ = (insert (wordFactor w t_new L) S_L).card := (Finset.card_insert_of_notMem ht_new).symm
          _ ≤ (S_L1.image pref).card := Finset.card_le_card hsub
          _ ≤ S_L1.card := Finset.card_image_le
      · -- Every length-L factor of w lies in S_L AND none right-branches ⇒ eventually periodic!
        push Not at hnew hbranch
        -- Pigeonhole on Finset.range (S_L.card + 1) → S_L gives s < t with wordFactor w s L = wordFactor w t L!
        have hcard_lt : S_L.card < (Finset.range (S_L.card + 1)).card := by simp
        obtain ⟨s, hs, t, ht, hne, heq⟩ :=
          Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt (fun u _ => hnew u)
        -- WLOG s < t; set g = t - s ≥ 1, prove ∀ k, w (s + k) = w (t + k) by induction on k!
        have hper_from : ∀ (a b : ℕ), a < b → wordFactor w a L = wordFactor w b L →
            ∀ k : ℕ, w (a + k) = w (b + k) := by
          intro a b hab hfab k
          induction k using Nat.strong_induction_on with
          | ind k ihk =>
            by_cases hkL : k < L
            · exact congrFun hfab ⟨k, hkL⟩
            · have hf_eq : wordFactor w (a + (k - L)) L = wordFactor w (b + (k - L)) L := by
                ext i
                dsimp only [wordFactor]
                rw [add_assoc, add_assoc]
                exact ihk (k - L + i.val) (by omega)
              have hsame := hbranch (wordFactor w (a + (k - L)) L) (hnew _) (a + (k - L)) (b + (k - L))
                rfl hf_eq.symm
              rwa [show a + (k - L) + L = a + k by omega, show b + (k - L) + L = b + k by omega] at hsame
        rcases lt_or_gt_of_ne hne with hst | hts
        · rcases haper s (t - s) (by omega) with ⟨x, hxs, hne_x⟩
          have h := hper_from s t hst heq (x - s)
          rw [show s + (x - s) = x by omega, show t + (x - s) = x + (t - s) by omega] at h
          exact absurd h hne_x
        · rcases haper t (s - t) (by omega) with ⟨x, hxt, hne_x⟩
          have h := hper_from t s hts heq.symm (x - t)
          rw [show t + (x - t) = x by omega, show s + (x - t) = x + (s - t) by omega] at h
          exact absurd h hne_x

/-- Numerical bounds on `h = log₂(3/2)` via `Real.sum_le_exp_of_nonneg` and `Real.log_two_{gt,lt}_d9`. -/
private lemma log2_three_halves_bounds :
    let h : ℝ := Real.log (3 / 2 : ℝ) / Real.log 2
    (0.58495 : ℝ) < h ∧ h < (0.5849626 : ℝ) ∧
    (1.816822 : ℝ) ≤ 1 / h + h / ((1 + 2 * h) * (1 + h) ^ 2) ∧
    1 / h ≤ (1.7096 : ℝ) := by
  intro h
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
  -- Upper bound: log(3/2) < 0.40546515 via 10-term Taylor sum of exp(0.40546515) > 3/2
  have hlog32_hi : Real.log (3 / 2 : ℝ) < (0.40546515 : ℝ) := by
    have hexp_gt : (3 / 2 : ℝ) < Real.exp (0.40546515 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.40546515) 10
      have hnum : (3 / 2 : ℝ) < ∑ i ∈ Finset.range 10, (0.40546515 : ℝ) ^ i / (i.factorial : ℝ) := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      linarith
    have := Real.log_lt_log (by norm_num) hexp_gt
    rwa [Real.log_exp] at this
  -- Lower bound: log(4/3) < 0.28769 via 7-term Taylor sum of exp(0.28769) > 4/3,
  -- hence log(3/2) = log 2 - log(4/3) > 0.6931471803 - 0.28769 = 0.4054571803!
  have hlog43_hi : Real.log (4 / 3 : ℝ) < (0.28769 : ℝ) := by
    have hexp_gt : (4 / 3 : ℝ) < Real.exp (0.28769 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.28769) 7
      have hnum : (4 / 3 : ℝ) < ∑ i ∈ Finset.range 7, (0.28769 : ℝ) ^ i / (i.factorial : ℝ) := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      linarith
    have := Real.log_lt_log (by norm_num) hexp_gt
    rwa [Real.log_exp] at this
  have hlog32_lo : (0.4054571803 : ℝ) < Real.log (3 / 2 : ℝ) := by
    have hmul : Real.log (3 / 2 : ℝ) + Real.log (4 / 3 : ℝ) = Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hh_lo : (0.58495 : ℝ) < h := by
    dsimp only [h]
    rw [lt_div_iff₀ hlog2_pos]
    linarith
  have hh_hi : h < (0.5849626 : ℝ) := by
    dsimp only [h]
    rw [div_lt_iff₀ hlog2_pos]
    linarith
  have hh_pos : 0 < h := by linarith
  have hinv_le : 1 / h ≤ (1.7096 : ℝ) := by
    rw [div_le_iff₀ hh_pos]
    linarith
  have hc_ge : (1.816822 : ℝ) ≤ 1 / h + h / ((1 + 2 * h) * (1 + h) ^ 2) := by
    let h₀ : ℝ := 0.5849626
    have h1 : 1 / h₀ ≤ 1 / h := one_div_le_one_div_of_le hh_pos hh_hi.le
    have h2 : h₀ / ((1 + 2 * h₀) * (1 + h₀) ^ 2) ≤ h / ((1 + 2 * h) * (1 + h) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hfac : h * ((1 + 2 * h₀) * (1 + h₀) ^ 2) - h₀ * ((1 + 2 * h) * (1 + h) ^ 2) =
          (h₀ - h) * (5 * h * h₀ + 2 * h * h₀ * (h₀ + h) - 1) := by ring
      have hpos1 : 0 < h₀ - h := by dsimp only [h₀]; linarith
      have hpos2 : 0 < 5 * h * h₀ + 2 * h * h₀ * (h₀ + h) - 1 := by
        have hhh : 0 < 2 * h * h₀ * (h₀ + h) := by positivity
        nlinarith
      nlinarith
    have hnum : (1.816822 : ℝ) ≤ 1 / h₀ + h₀ / ((1 + 2 * h₀) * (1 + h₀) ^ 2) := by
      dsimp only [h₀]; norm_num
    linarith
  exact ⟨hh_lo, hh_hi, hc_ge, hinv_le⟩

/-- **Headline Theorem 4 (`cycle-algebra` Corollary R′ — `1.816822 · L` Complexity of Divergent Collatz Orbits on Frozen `Collatz.iter`):**
For EVERY `n₀ ≥ 1` whose orbit under frozen `Collatz.iter` is unbounded (`∀ B, ∃ t, B ≤ Collatz.iter t n₀`):
1. Its compressed parity word `collatzWord n₀` satisfies `(H)` with `h = log₂(3/2)` and `C = log₂(n₀ + 1)`;
2. For EVERY `L : ℕ`, there exists a finite prefix `N : ℕ` such that the distinct length-`L` factors satisfy
   `(1.816822 : ℝ) * (L : ℝ) - (1.7096 : ℝ) * (Real.log ((n₀ : ℝ) + 1) / Real.log 2) - 3 ≤ p_{w, N}(L)`. -/
theorem theorem_R_prime_divergent_collatz_complexity_1816822 {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hdiv : ∀ B : ℕ, ∃ t : ℕ, B ≤ Collatz.iter t n₀) :
    HeightBoundedRep (collatzWord n₀) (Real.log (3 / 2 : ℝ) / Real.log 2)
      (Real.log ((n₀ : ℝ) + 1) / Real.log 2) ∧
    ∀ L : ℕ, ∃ N : ℕ,
      (1.816822 : ℝ) * (L : ℝ) - (1.7096 : ℝ) * (Real.log ((n₀ : ℝ) + 1) / Real.log 2) - 3 ≤
        (((Finset.range N).image (fun t => wordFactor (collatzWord n₀) t L)).card : ℝ) := by
  -- First show Tcomp^[t] n₀ is injective (otherwise Collatz.iter would be eventually periodic, hence bounded!)
  have hT_inj : Function.Injective (fun t : ℕ => Tcomp^[t] n₀) := by
    intro s t hst
    by_contra hne
    have hper : ∀ (a b : ℕ), a < b → Tcomp^[a] n₀ = Tcomp^[b] n₀ → False := by
      intro a b hab heq
      -- Both a and b correspond to steps sa, sb on Collatz.iter with Collatz.iter sa n₀ = Collatz.iter sb n₀!
      -- Even simpler: since Collatz.iter hits Tcomp^[k] n₀ infinitely often and each step from Tcomp^[k]
      -- to Tcomp^[k+1] takes 1 or 2 Collatz.step steps, ALL Collatz.iter t n₀ lie in a finite set!
      -- Specifically: every Tcomp^[k] n₀ is bounded by M_T := max_{j < b} Tcomp^[j] n₀!
      have hT_mod : ∀ k : ℕ, Tcomp^[a + k] n₀ = Tcomp^[a + k % (b - a)] n₀ := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ihk =>
          by_cases hlt : k < b - a
          · rw [Nat.mod_eq_of_lt hlt]
          · have hsub : a + k = b + (k - (b - a)) := by omega
            have hstep : Tcomp^[a + k] n₀ = Tcomp^[a + (k - (b - a))] n₀ := by
              rw [hsub, add_comm b, Function.iterate_add_apply, ← heq, ← Function.iterate_add_apply, add_comm]
            rw [hstep, ihk (k - (b - a)) (by omega)]
            congr 2
            have : k = (k - (b - a)) + (b - a) := by omega
            conv_rhs => rw [this]
            rw [Nat.add_mod_right]
      set M_T : ℕ := (Finset.range b).sup (fun j => Tcomp^[j] n₀)
      have hT_le : ∀ k : ℕ, Tcomp^[k] n₀ ≤ M_T := by
        intro k
        by_cases hkb : k < b
        · exact Finset.le_sup (f := fun j => Tcomp^[j] n₀) (Finset.mem_range.mpr hkb)
        · have hrew : k = a + (k - a) := by omega
          rw [hrew, hT_mod (k - a)]
          have hlt : a + (k - a) % (b - a) < b := by
            have := Nat.mod_lt (k - a) (by omega : 0 < b - a); omega
          exact Finset.le_sup (f := fun j => Tcomp^[j] n₀) (Finset.mem_range.mpr hlt)
      -- Every Collatz.iter t n₀ is ≤ 3 * M_T + 1!
      have hC_le : ∀ t : ℕ, Collatz.iter t n₀ ≤ 3 * M_T + 1 := by
        -- Prove ∀ t, ∃ k, Collatz.iter t n₀ = Tcomp^[k] n₀ ∨ Collatz.iter t n₀ = 3 * Tcomp^[k] n₀ + 1
        have hstep_inv : ∀ t : ℕ, ∃ k : ℕ,
            Collatz.iter t n₀ = Tcomp^[k] n₀ ∨
            (Collatz.iter t n₀ = 3 * Tcomp^[k] n₀ + 1 ∧ (Tcomp^[k] n₀) % 2 = 1) := by
          intro t
          induction t with
          | zero => exact ⟨0, Or.inl rfl⟩
          | succ t iht =>
            rcases iht with ⟨k, hk | ⟨hk, hodd⟩⟩
            · rw [iter_add_w295 t 1 n₀, hk]
              by_cases hp : (Tcomp^[k] n₀) % 2 = 0
              · refine ⟨k + 1, Or.inl ?_⟩
                rw [Function.iterate_succ_apply']
                simp [Collatz.iter, Collatz.step, Tcomp, hp]
              · refine ⟨k, Or.inr ⟨?_, by omega⟩⟩
                simp [Collatz.iter, Collatz.step, hp]
            · rw [iter_add_w295 t 1 n₀, hk]
              refine ⟨k + 1, Or.inl ?_⟩
              rw [Function.iterate_succ_apply']
              have heven : (3 * Tcomp^[k] n₀ + 1) % 2 = 0 := by omega
              have hne : (Tcomp^[k] n₀) % 2 ≠ 0 := by omega
              simp [Collatz.iter, Collatz.step, Tcomp, heven, hne]
        intro t
        rcases hstep_inv t with ⟨k, hk | ⟨hk, _⟩⟩
        · have := hT_le k; omega
        · have := hT_le k; omega
      rcases hdiv (3 * M_T + 2) with ⟨t, ht⟩
      have := hC_le t
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hper s t hlt hst
    · exact hper t s hgt hst.symm
  -- Verify (H) with h = log₂(3/2), C = log₂(n₀ + 1)
  set h : ℝ := Real.log (3 / 2 : ℝ) / Real.log 2
  set C : ℝ := Real.log ((n₀ : ℝ) + 1) / Real.log 2
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hH : HeightBoundedRep (collatzWord n₀) h C := by
    intro s t m hst hagree
    have hagree' : ∀ i < m, collatzWord (Tcomp^[s] n₀) i = collatzWord (Tcomp^[t] n₀) i := by
      intro i hi
      simpa [collatzWord, ← Function.iterate_add_apply, add_comm] using hagree i hi
    have hdvd := Tcomp_parity_dvd m (Tcomp^[s] n₀) (Tcomp^[t] n₀) hagree'
    have hne : (Tcomp^[s] n₀ : ℤ) - (Tcomp^[t] n₀ : ℤ) ≠ 0 := by
      intro h0
      have heq : Tcomp^[s] n₀ = Tcomp^[t] n₀ := by omega
      exact (ne_of_lt hst) (hT_inj heq)
    have hpow_le_abs : ((2 ^ m : ℕ) : ℝ) ≤ |((Tcomp^[s] n₀ : ℤ) - (Tcomp^[t] n₀ : ℤ) : ℝ)| := by
      have habs : (2 ^ m : ℕ) ≤ ((Tcomp^[s] n₀ : ℤ) - (Tcomp^[t] n₀ : ℤ)).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.ofNat_dvd_left.mp hdvd)
      have hcast : (((((Tcomp^[s] n₀ : ℤ) - (Tcomp^[t] n₀ : ℤ)).natAbs : ℕ) : ℤ) : ℝ) =
          |((Tcomp^[s] n₀ : ℤ) - (Tcomp^[t] n₀ : ℤ) : ℝ)| := by
        rw [Int.natCast_natAbs, Int.cast_abs]; push_cast; rfl
      rw [← hcast]
      exact_mod_cast habs
    have hmax_lt : |((Tcomp^[s] n₀ : ℤ) - (Tcomp^[t] n₀ : ℤ) : ℝ)| ≤ (3 / 2 : ℝ) ^ t * ((n₀ : ℝ) + 1) := by
      have hs_ub := Tcomp_growth_bound s n₀
      have ht_ub := Tcomp_growth_bound t n₀
      have h32_mono : (3 / 2 : ℝ) ^ s ≤ (3 / 2 : ℝ) ^ t :=
        pow_le_pow_right₀ (by norm_num) hst.le
      have hs_ub' : (Tcomp^[s] n₀ : ℝ) ≤ (3 / 2 : ℝ) ^ t * ((n₀ : ℝ) + 1) := by
        have : (Tcomp^[s] n₀ : ℝ) + 1 ≤ (3 / 2 : ℝ) ^ t * ((n₀ : ℝ) + 1) :=
          le_trans hs_ub (mul_le_mul_of_nonneg_right h32_mono (by positivity))
        linarith
      have ht_ub' : (Tcomp^[t] n₀ : ℝ) ≤ (3 / 2 : ℝ) ^ t * ((n₀ : ℝ) + 1) := by linarith
      rw [abs_le]
      push_cast
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Tcomp^[s] n₀), Nat.cast_nonneg (α := ℝ) (Tcomp^[t] n₀)]
    have h2m_le : (2 : ℝ) ^ m ≤ (3 / 2 : ℝ) ^ t * ((n₀ : ℝ) + 1) := by
      have h1 := le_trans hpow_le_abs hmax_lt
      simpa using h1
    have hlog := Real.log_le_log (by positivity) h2m_le
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
    dsimp only [h, C]
    rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hlog2_pos]
    linarith
  refine ⟨hH, fun L => ?_⟩
  obtain ⟨hh_lo, _, hc_ge, hinv_le⟩ := log2_three_halves_bounds
  have hh_pos : 0 < h := by linarith
  have hn0_r : (1 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀
  have hC_nn : 0 ≤ C := div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le
  by_cases hLC : C ≤ (L : ℝ) ∧ 1 ≤ L
  · -- Apply Theorem R directly!
    set N₀ : ℝ := ((L : ℝ) - C) / h
    set Z : ℝ := h * (L : ℝ) / (1 + 2 * h)
    refine ⟨Nat.floor (N₀ + Z) + 1, ?_⟩
    have hR := theorem_R_height_bounded_complexity hh_pos hH hLC.2 hLC.1 (Nat.floor (N₀ + Z) + 1) le_rfl
    have hR' : (L : ℝ) / h + h * (L : ℝ) / ((1 + 2 * h) * (1 + h) ^ 2) - C / h - 3 ≤
        (((Finset.range (Nat.floor (N₀ + Z) + 1)).image (fun t => wordFactor (collatzWord n₀) t L)).card : ℝ) := by
      convert hR using 2
      congr 1; ext f; simp
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    have h1 : (1.816822 : ℝ) * (L : ℝ) ≤ (L : ℝ) / h + h * (L : ℝ) / ((1 + 2 * h) * (1 + h) ^ 2) := by
      have hfac : (L : ℝ) / h + h * (L : ℝ) / ((1 + 2 * h) * (1 + h) ^ 2) =
          (1 / h + h / ((1 + 2 * h) * (1 + h) ^ 2)) * (L : ℝ) := by ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_right hc_ge hL_nn
    have h2 : C / h ≤ (1.7096 : ℝ) * C := by
      rw [show C / h = (1 / h) * C by ring]
      exact mul_le_mul_of_nonneg_right hinv_le hC_nn
    linarith
  · -- L = 0 or L < C: use Morse–Hedlund (p_w(L) ≥ L + 1)!
    have haper : ∀ a g : ℕ, 1 ≤ g → ∃ x : ℕ, a ≤ x ∧ collatzWord n₀ x ≠ collatzWord n₀ (x + g) := by
      intro a g hg
      by_contra hall
      push Not at hall
      let m : ℕ := Nat.floor (max 0 (h * ((a + g : ℕ) : ℝ) + C)) + 1
      have hm_agree : ∀ i < m, collatzWord n₀ (a + i) = collatzWord n₀ (a + g + i) := by
        intro i _
        have := hall (a + i) (by omega)
        rwa [show a + i + g = a + g + i by omega] at this
      have hbd := hH a (a + g) m (by omega) hm_agree
      have hfl : max 0 (h * ((a + g : ℕ) : ℝ) + C) < (m : ℝ) := by
        dsimp only [m]; push_cast; exact Nat.lt_floor_add_one _
      linarith [le_max_right (0 : ℝ) (h * ((a + g : ℕ) : ℝ) + C)]
    obtain ⟨N, hMH⟩ := morse_hedlund_lower haper L
    refine ⟨N, ?_⟩
    have hMH' : L + 1 ≤ ((Finset.range N).image (fun t => wordFactor (collatzWord n₀) t L)).card := by
      convert hMH
    have hMH_r : (L : ℝ) + 1 ≤ (((Finset.range N).image (fun t => wordFactor (collatzWord n₀) t L)).card : ℝ) := by
      exact_mod_cast hMH'
    by_cases hL0 : L = 0
    · subst hL0; simp only [Nat.cast_zero, mul_zero, zero_sub] at hMH_r ⊢; linarith
    · have hLltC : (L : ℝ) < C := by
        have h1L : 1 ≤ L := by omega
        by_contra hge; push Not at hge; exact hLC ⟨hge, h1L⟩
      linarith

/-! ============================================================================================
## SECTION 3 — THEOREM S, COROLLARIES S1 & S2, & BARRIER R4 (`w294a` §2 & §5)
============================================================================================ -/

/-- Exact affine cycle offset `C(w) : ℤ` of a finite Boolean parity word `w : Fin S → Bool`:
`C(0 :: u) = 2 * C(u)`, `C(1 :: u) = 3^{ones u} + 2 * C(u)`. -/
def cycleOffsetS : ∀ {S : ℕ}, (Fin S → Bool) → ℤ
  | 0, _ => 0
  | _ + 1, w =>
    let tail : Fin _ → Bool := fun i => w i.succ
    let ktail : ℕ := (Finset.univ.filter (fun i => tail i = true)).card
    (if w 0 then (3 : ℤ) ^ ktail else 0) + 2 * cycleOffsetS tail

/-- Number of `true` entries in `w : Fin S → Bool`. -/
def wordOnesS {S : ℕ} (w : Fin S → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin S => w i = true)).card

/-- Cyclic rotation `σ^t w` of `w : Fin S → Bool` (`hS : 1 ≤ S`). -/
def rotWord {S : ℕ} (hS : 1 ≤ S) (w : Fin S → Bool) (t : ℕ) : Fin S → Bool :=
  fun i => w ⟨(t + i.val) % S, Nat.mod_lt _ (by omega)⟩

/-- Primitivity of a cyclic word `w : Fin S → Bool`: no non-trivial rotation equals `w`. -/
def IsPrimitiveWord {S : ℕ} (hS : 1 ≤ S) (w : Fin S → Bool) : Prop :=
  ∀ t : ℕ, 0 < t → t < S → rotWord hS w t ≠ w

/-- Exact forward LCP length `a(s, t)` of the infinite periodic words `(σ^s w)^∞` and `(σ^t w)^∞`
(returns `S` if `rotWord hS w s = rotWord hS w t`, otherwise the smallest `j < S` where they differ). -/
noncomputable def cycleLcp {S : ℕ} (hS : 1 ≤ S) (w : Fin S → Bool) (s t : ℕ) : ℕ :=
  if h : ∃ j : ℕ, j < S ∧ w ⟨(s + j) % S, Nat.mod_lt _ (by omega)⟩ ≠
      w ⟨(t + j) % S, Nat.mod_lt _ (by omega)⟩ then
    Nat.find h
  else S

private lemma wordOnesS_rotWord {S : ℕ} (hS : 1 ≤ S) (w : Fin S → Bool) (t : ℕ) :
    wordOnesS (rotWord hS w t) = wordOnesS w := by
  unfold wordOnesS rotWord
  let e : Fin S ≃ Fin S :=
    { toFun := fun i => ⟨(t + i.val) % S, Nat.mod_lt _ (by omega)⟩
      invFun := fun i => ⟨(i.val + S - t % S) % S, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i => by
        ext; dsimp only
        have hi := i.isLt
        have ht : t % S < S := Nat.mod_lt t (by omega)
        have h1 : (t + i.val) % S = (t % S + i.val) % S := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt hi]
        rw [h1]
        by_cases hlt : t % S + i.val < S
        · rw [Nat.mod_eq_of_lt hlt, show t % S + i.val + S - t % S = i.val + S by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · rw [show (t % S + i.val) % S = t % S + i.val - S by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)],
              show t % S + i.val - S + S - t % S = i.val by omega, Nat.mod_eq_of_lt hi]
      right_inv := fun i => by
        ext; dsimp only
        have hi := i.isLt
        have ht : t % S < S := Nat.mod_lt t (by omega)
        have h1 : (t + (i.val + S - t % S) % S) % S = (t % S + (i.val + S - t % S)) % S := by
          rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
        rw [h1, show t % S + (i.val + S - t % S) = i.val + S by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi] }
  refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
  · intro i₁ _ i₂ _ h; exact e.injective h
  · intro j hj; rw [Finset.mem_filter] at hj
    refine ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply j⟩
    change w (e (e.symm j)) = true
    rw [e.apply_symm_apply]
    exact hj.2

/-- Closed-form sum for `cycleOffsetS w`: `C(w) = ∑_{j < S, w j} 3^{ones after j} * 2^j`. -/
private lemma cycleOffsetS_eq_sum : ∀ {S : ℕ} (w : Fin S → Bool),
    cycleOffsetS w =
      ∑ j : Fin S,
        if w j then
          (3 : ℤ) ^ ((Finset.univ.filter (fun i : Fin S => j.val < i.val ∧ w i = true)).card) *
          (2 : ℤ) ^ j.val
        else 0 := by
  intro S
  induction S with
  | zero => intro w; simp [cycleOffsetS]
  | succ S ih =>
    intro w
    rw [cycleOffsetS, ih, Fin.sum_univ_succ, Finset.mul_sum]
    congr 1
    · -- j = 0 term
      have hcard0 : (Finset.univ.filter (fun i : Fin (S + 1) => (0 : ℕ) < i.val ∧ w i = true)).card =
          (Finset.univ.filter (fun i : Fin S => w i.succ = true)).card := by
        symm
        refine Finset.card_bij (fun i _ => i.succ) ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, Nat.succ_pos _, hi.2⟩
        · intro i₁ _ i₂ _ h; exact Fin.succ_injective _ h
        · intro j hj; rw [Finset.mem_filter] at hj
          refine ⟨j.pred (Fin.ne_of_gt (by exact hj.2.1)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Fin.succ_pred _ _⟩
          simpa using hj.2.2
      rw [Fin.val_zero, hcard0, pow_zero, mul_one]
    · -- j = i.succ terms
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcardj : (Finset.univ.filter (fun i : Fin (S + 1) => j.succ.val < i.val ∧ w i = true)).card =
          (Finset.univ.filter (fun i : Fin S => j.val < i.val ∧ w i.succ = true)).card := by
        symm
        refine Finset.card_bij (fun i _ => i.succ) ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_filter] at hi ⊢
          exact ⟨Finset.mem_univ _, Nat.succ_lt_succ hi.2.1, hi.2.2⟩
        · intro i₁ _ i₂ _ h; exact Fin.succ_injective _ h
        · intro i hi; rw [Finset.mem_filter] at hi
          have hi0 : i ≠ 0 := by intro h0; subst h0; simp at hi
          refine ⟨i.pred hi0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Fin.succ_pred i hi0⟩
          · have hlt := hi.2.1; simp only [Fin.val_succ, Fin.val_pred] at hlt ⊢; omega
          · simpa using hi.2.2
      rw [hcardj, Fin.val_succ, pow_succ']
      split_ifs <;> ring

/-- **Exact 1-Step Rotation Recurrence:** `2 * X_{t+1} = 3^{w_t} * X_t + w_t * (2^S - 3^K)`. -/
private lemma cycleOffsetS_rot_step {S : ℕ} (hS : 1 ≤ S) (w : Fin S → Bool) (t : ℕ) :
    let X : ℕ → ℤ := fun u => cycleOffsetS (rotWord hS w u)
    let K : ℕ := wordOnesS w
    let D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ K
    let bt : Bool := w ⟨t % S, Nat.mod_lt _ (by omega)⟩
    2 * X (t + 1) = (if bt then 3 else 1) * X t + (if bt then D else 0) := by
  obtain ⟨S', rfl⟩ : ∃ S', S = S' + 1 := ⟨S - 1, by omega⟩
  intro X K D bt
  -- Express via rotWord hS w t; since rotWord hS w (t + 1) = rotWord hS (rotWord hS w t) 1,
  -- it suffices to prove the recurrence for t = 0 on u := rotWord hS w t!
  have hshift : ∀ u : Fin (S' + 1) → Bool,
      2 * cycleOffsetS (rotWord hS u 1) =
        (if u 0 then 3 else 1) * cycleOffsetS u +
          (if u 0 then ((2 : ℤ) ^ (S' + 1) - (3 : ℤ) ^ (wordOnesS u)) else 0) := by
    intro u
    rw [cycleOffsetS_eq_sum, cycleOffsetS_eq_sum]
    · -- Split u at index 0 and rotWord u 1 at index S'
      have hrot_last : rotWord (by omega : 1 ≤ S' + 1) u 1 ⟨S', by omega⟩ = u ⟨0, by omega⟩ := by
        unfold rotWord; congr 1; ext; dsimp only; rw [add_comm, Nat.mod_self]
      have hrot_cast : ∀ j : Fin S',
          rotWord (by omega : 1 ≤ S' + 1) u 1 ⟨j.val, by omega⟩ = u j.succ := by
        intro j; unfold rotWord; congr 1; ext
        have := j.isLt
        simp [add_comm]
      -- Compute LHS = 2 * ∑_{j < S'+1} ... = 2 * (∑_{j < S'} ... + last term)
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, mul_add, Finset.mul_sum]
      have hlast_card : (Finset.univ.filter (fun i : Fin (S' + 1) =>
          (Fin.last S').val < i.val ∧ rotWord (by omega) u 1 i = true)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; simp [Fin.val_last]; omega
      have hlast_term : 2 * (if rotWord (by omega) u 1 (Fin.last S') then
          (3 : ℤ) ^ (Finset.univ.filter (fun i : Fin (S' + 1) =>
            (Fin.last S').val < i.val ∧ rotWord (by omega) u 1 i = true)).card *
          (2 : ℤ) ^ (Fin.last S').val else 0) =
          if u 0 then (2 : ℤ) ^ (S' + 1) else 0 := by
        rw [hlast_card, pow_zero, one_mul, Fin.val_last, show Fin.last S' = ⟨S', by omega⟩ from rfl, hrot_last]
        change 2 * (if u 0 then (2 : ℤ) ^ S' else 0) = if u 0 then (2 : ℤ) ^ (S' + 1) else 0
        split_ifs
        · rw [pow_succ']
        · ring
      rw [hlast_term]
      -- For j : Fin S', compare the (j.castSucc) term of rotWord u 1 with the (j.succ) term of u!
      have hcard_shift : ∀ j : Fin S',
          (Finset.univ.filter (fun i : Fin (S' + 1) =>
            j.castSucc.val < i.val ∧ rotWord (by omega) u 1 i = true)).card =
          (Finset.univ.filter (fun i : Fin (S' + 1) =>
            j.succ.val < i.val ∧ u i = true)).card + (if u 0 then 1 else 0) := by
        intro j
        set A := Finset.univ.filter (fun i : Fin (S' + 1) =>
          j.castSucc.val < i.val ∧ rotWord (by omega) u 1 i = true)
        set B := Finset.univ.filter (fun i : Fin (S' + 1) => j.succ.val < i.val ∧ u i = true)
        -- Split A into i < S' (bijects with B via i ↦ i.succ) and i = Fin.last S'
        have hpart : A = (A.filter (· ≠ Fin.last S')) ∪ (A.filter (· = Fin.last S')) := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        have hdisj : Disjoint (A.filter (· ≠ Fin.last S')) (A.filter (· = Fin.last S')) := by
          rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; exact h1.2 h2.2
        rw [hpart, Finset.card_union_of_disjoint hdisj]
        congr 1
        · refine Finset.card_bij (fun i hi => ⟨i.val + 1, by
            rw [Finset.mem_filter] at hi
            have hne : i.val ≠ S' := fun h => hi.2 (Fin.ext h)
            have := i.isLt; omega⟩) ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_filter, Finset.mem_filter] at hi
            have hilt : i.val < S' := by
              have hne : i.val ≠ S' := fun h => hi.2 (Fin.ext h)
              have := i.isLt; omega
            have hval := hrot_cast ⟨i.val, hilt⟩
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_, ?_⟩
            · have := hi.1.2.1; simp only [Fin.val_castSucc, Fin.val_succ] at this ⊢; omega
            · simpa [Fin.succ] using hval.symm.trans hi.1.2.2
          · intro i₁ _ i₂ _ h; ext; have := congrArg Fin.val h; dsimp at this; omega
          · intro i hi
            rw [Finset.mem_filter] at hi
            have hi1 : 1 ≤ i.val := by have := hi.2.1; simp only [Fin.val_succ] at this; omega
            refine ⟨⟨i.val - 1, by omega⟩, ?_, by ext; dsimp; omega⟩
            rw [Finset.mem_filter, Finset.mem_filter]
            have hilt : i.val - 1 < S' := by have := i.isLt; omega
            have hval := hrot_cast ⟨i.val - 1, hilt⟩
            refine ⟨⟨Finset.mem_univ _, ?_, ?_⟩, fun h => by
              have := congrArg Fin.val h; dsimp [Fin.val_last] at this; omega⟩
            · have := hi.2.1; simp only [Fin.val_castSucc, Fin.val_succ] at this ⊢; omega
            · have hsucc_eq : (⟨i.val - 1, hilt⟩ : Fin S').succ = i := by ext; simp; omega
              rw [hval, hsucc_eq]; exact hi.2.2
        · by_cases hu0 : u 0 = true
          · have hmem : Fin.last S' ∈ A := by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, by simp [Fin.val_last, Fin.val_castSucc, j.isLt], ?_⟩
              simpa [show Fin.last S' = ⟨S', by omega⟩ from rfl, hrot_last] using hu0
            have heq : A.filter (· = Fin.last S') = {Fin.last S'} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
              exact ⟨fun h => h.2, fun h => ⟨h ▸ hmem, h⟩⟩
            rw [heq, Finset.card_singleton, hu0]; simp
          · have hnot : Fin.last S' ∉ A := by
              rw [Finset.mem_filter]; rintro ⟨_, _, h⟩
              rw [show Fin.last S' = ⟨S', by omega⟩ from rfl, hrot_last] at h
              exact hu0 h
            have heq : A.filter (· = Fin.last S') = ∅ := by
              ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
              rintro ⟨hi, rfl⟩; exact hnot hi
            rw [heq, Finset.card_empty]
            simp [hu0]
      have hsum_eq : ∑ j : Fin S', 2 * (if rotWord (by omega) u 1 j.castSucc then
          (3 : ℤ) ^ (Finset.univ.filter (fun i : Fin (S' + 1) =>
            j.castSucc.val < i.val ∧ rotWord (by omega) u 1 i = true)).card *
          (2 : ℤ) ^ j.castSucc.val else 0) =
          (if u 0 then 3 else 1) * ∑ j : Fin S', (if u j.succ then
            (3 : ℤ) ^ (Finset.univ.filter (fun i : Fin (S' + 1) =>
              j.succ.val < i.val ∧ u i = true)).card *
            (2 : ℤ) ^ j.succ.val else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hrotj : rotWord (by omega) u 1 j.castSucc = u j.succ := hrot_cast j
        rw [hrotj, hcard_shift j, Fin.val_castSucc, Fin.val_succ, pow_succ']
        by_cases hu0 : u 0 = true <;> by_cases huj : u j.succ = true <;>
          simp [hu0, huj, pow_succ] <;> ring
      rw [hsum_eq]
      -- Combine the j = 0 term of u with the (if u 0 then 2^(S'+1) - 3^(wordOnesS u) else 0) term!
      have hcard0_ones : (Finset.univ.filter (fun i : Fin (S' + 1) => (0 : ℕ) < i.val ∧ u i = true)).card +
          (if u 0 then 1 else 0) = wordOnesS u := by
        unfold wordOnesS
        set A := Finset.univ.filter (fun i : Fin (S' + 1) => u i = true)
        have hpart : A = (A.filter (fun i => 0 < i.val)) ∪ (A.filter (fun i => i = 0)) := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · intro h; by_cases h0 : i = 0; · exact Or.inr ⟨h, h0⟩
            · exact Or.inl ⟨h, Nat.pos_of_ne_zero (fun hv => h0 (Fin.ext hv))⟩
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        have hdisj : Disjoint (A.filter (fun i => 0 < i.val)) (A.filter (fun i => i = 0)) := by
          rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; rw [h2.2] at h1; simp at h1
        rw [show (Finset.univ.filter (fun i : Fin (S' + 1) => 0 < i.val ∧ u i = true)) =
            A.filter (fun i => 0 < i.val) by ext i; simp [A]; tauto]
        conv_rhs => rw [hpart, Finset.card_union_of_disjoint hdisj]
        congr 1
        by_cases hu0 : u 0 = true
        · have hmem : (0 : Fin (S' + 1)) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩
          have heq : A.filter (fun i => i = 0) = {0} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ hmem, h⟩⟩
          rw [heq, Finset.card_singleton, hu0]; simp
        · have heq : A.filter (fun i => i = 0) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
            rintro ⟨hi, rfl⟩; exact hu0 (Finset.mem_filter.mp hi).2
          rw [heq, Finset.card_empty]; simp [hu0]
      by_cases hu0 : u 0 = true
      · have hfilt0 : (Finset.univ.filter (fun i : Fin (S' + 1) => (0 : Fin (S' + 1)).val < i.val ∧ u i = true)).card =
            (Finset.univ.filter (fun i : Fin (S' + 1) => (0 : ℕ) < i.val ∧ u i = true)).card := by
          congr 1
        rw [hfilt0]
        simp only [hu0, ite_true, Fin.val_zero, pow_zero, mul_one] at hcard0_ones ⊢
        rw [← hcard0_ones, pow_succ]
        ring
      · simp only [Bool.eq_false_iff.mpr hu0, Bool.false_eq_true, ite_false, zero_add, one_mul, add_zero]
  have hrot_comp : rotWord hS (rotWord hS w t) 1 = rotWord hS w (t + 1) := by
    ext i; unfold rotWord; congr 1; ext; dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; ring
  have hu0 : rotWord hS w t 0 = bt := by
    unfold rotWord; dsimp only [bt]; rfl
  have hstep := hshift (rotWord hS w t)
  rw [hrot_comp, hu0, wordOnesS_rotWord] at hstep
  exact hstep

private lemma coprime_D_six_of_primitive {S : ℕ} (hS : 1 ≤ S) {w : Fin S → Bool}
    (hprim : IsPrimitiveWord hS w) (hS2 : 2 ≤ S) :
    let D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ (wordOnesS w)
    Nat.Coprime D.natAbs 2 ∧ Nat.Coprime D.natAbs 3 := by
  intro D
  have hK1 : 1 ≤ wordOnesS w := by
    by_contra h0
    have hK0 : wordOnesS w = 0 := by omega
    have hall : ∀ i : Fin S, w i = false := by
      intro i
      by_contra htrue
      have ht : w i = true := by cases h : w i <;> simp_all
      have hpos : 0 < wordOnesS w := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
      omega
    have hrot1 : rotWord hS w 1 = w := by ext i; simp [rotWord, hall]
    exact hprim 1 (by omega) (by omega) hrot1
  have h2odd : (2 : ℤ) ^ S % 2 = 0 := by
    have : (2 : ℤ) ∣ (2 : ℤ) ^ S := dvd_pow_self 2 (by omega); omega
  have h3odd : (3 : ℤ) ^ (wordOnesS w) % 2 = 1 := by
    have : (3 : ℤ) ^ (wordOnesS w) ≡ (1 : ℤ) ^ (wordOnesS w) [ZMOD 2] :=
      (by decide : (3 : ℤ) ≡ 1 [ZMOD 2]).pow _
    rw [one_pow, Int.ModEq] at this; simpa using this
  have h2ndvd : ¬ (2 ∣ D.natAbs) := by
    intro hd; have := Int.ofNat_dvd_left.mpr hd; dsimp only [D] at this; omega
  have h3ndvd : ¬ (3 ∣ D.natAbs) := by
    intro hd
    have hzi : (3 : ℤ) ∣ D := Int.ofNat_dvd_left.mpr hd
    have h3dvd3 : (3 : ℤ) ∣ (3 : ℤ) ^ (wordOnesS w) := dvd_pow_self 3 (by omega)
    have h3dvd2 : (3 : ℤ) ∣ (2 : ℤ) ^ S := by
      have := dvd_add hzi h3dvd3
      rwa [show D + (3 : ℤ) ^ (wordOnesS w) = (2 : ℤ) ^ S by dsimp only [D]; ring] at this
    have hn : 3 ∣ 2 ^ S := by exact_mod_cast h3dvd2
    have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow hn
    omega
  exact ⟨((Nat.prime_two.coprime_iff_not_dvd).mpr h2ndvd).symm,
         ((Nat.prime_three.coprime_iff_not_dvd).mpr h3ndvd).symm⟩

/-- **Headline Theorem 5 (`cycle-algebra` Theorem S & Corollary S1 — Rational Cycle Separation):**
For any primitive cyclic word `w : Fin S → Bool` (`1 ≤ S`, `D := 2^S - 3^K ≠ 0`,
`X t := cycleOffsetS (rotWord hS w t)`, `g := Int.gcd D (X 0)`) and any `s, t : ℕ` with `s % S ≠ t % S`:
1. `Int.gcd D (X u) = g` for EVERY `u : ℕ`;
2. `X s ≠ X t`, AND for `a := cycleLcp hS w s t`, `a < S`,
   `((2 ^ a : ℕ) : ℤ) ∣ (X s - X t)` AND `¬ (((2 ^ (a + 1) : ℕ) : ℤ) ∣ (X s - X t))`;
3. For any common backward extension of length `m` (`∀ j < m, w ((s + m * S - 1 - j) % S) = w ((t + m * S - 1 - j) % S)`)
   with `b := #{j < m : w ((s + m * S - 1 - j) % S) = true}`:
   `((g : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ b) ∣ (X s - X t)`;
4. **Corollary S1 (Resonance Bound):** `(g : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ b ≤ |X s - X t|`. -/
theorem theorem_S_rational_cycle_separation {S : ℕ} (hS : 1 ≤ S) (w : Fin S → Bool)
    (hprim : IsPrimitiveWord hS w)
    (hD : (2 : ℤ) ^ S - (3 : ℤ) ^ (wordOnesS w) ≠ 0) :
    let X : ℕ → ℤ := fun u => cycleOffsetS (rotWord hS w u)
    let D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ (wordOnesS w)
    let g : ℕ := Int.gcd D (X 0)
    (∀ u : ℕ, Int.gcd D (X u) = g) ∧
    (∀ s t : ℕ, s % S ≠ t % S →
      let a := cycleLcp hS w s t
      X s ≠ X t ∧ a < S ∧
      ((2 ^ a : ℕ) : ℤ) ∣ (X s - X t) ∧
      ¬ (((2 ^ (a + 1) : ℕ) : ℤ) ∣ (X s - X t)) ∧
      ∀ m : ℕ,
        (∀ j < m, w ⟨(s + m * S - 1 - j) % S, Nat.mod_lt _ (by omega)⟩ =
          w ⟨(t + m * S - 1 - j) % S, Nat.mod_lt _ (by omega)⟩) →
        let b := ((Finset.range m).filter (fun j =>
          w ⟨(s + m * S - 1 - j) % S, Nat.mod_lt _ (by omega)⟩ = true)).card
        ((g : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ b) ∣ (X s - X t) ∧
        (g : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ b ≤ |X s - X t|) := by
  intro X D g
  -- Handle S = 1 (vacuous for s % 1 ≠ t % 1!) and S ≥ 2 uniformly
  by_cases hS1 : S = 1
  · subst hS1
    refine ⟨fun u => ?_, fun s t hst => absurd (by omega) hst⟩
    have hrot : rotWord hS w u = rotWord hS w 0 := by
      ext i; unfold rotWord; congr 1; ext; omega
    simp only [X, g, hrot]
  have hS2 : 2 ≤ S := by omega
  obtain ⟨hcop2, hcop3⟩ := coprime_D_six_of_primitive hS hprim hS2
  have hD_odd : D % 2 ≠ 0 := by
    intro h0
    have h2 : 2 ∣ D.natAbs := Int.ofNat_dvd_left.mp ⟨D / 2, by omega⟩
    exact Nat.not_coprime_of_dvd_of_dvd (by decide) h2 (dvd_refl 2) hcop2
  have hD_mod2 : D % 2 = 1 := by omega
  -- Part 1: gcd invariance along rotations
  have hgcd_step : ∀ u : ℕ, Int.gcd D (X (u + 1)) = Int.gcd D (X u) := by
    intro u
    have hrec := cycleOffsetS_rot_step hS w u
    dsimp only at hrec
    have hmul2 : Int.gcd D (2 * X (u + 1)) = Int.gcd D (X (u + 1)) := by
      unfold Int.gcd
      rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 by rfl, Nat.gcd_comm, hcop2.symm.gcd_mul_left_cancel, Nat.gcd_comm]
    rw [← hmul2, hrec]
    by_cases hb : w ⟨u % S, Nat.mod_lt _ (by omega)⟩ = true
    · simp only [hb, ite_true]
      have hadd : Int.gcd D (3 * X u + D) = Int.gcd D (3 * X u) := by
        have h1 : Int.gcd D (3 * X u + D) = Int.gcd (3 * X u + 1 * D) D := by
          rw [Int.gcd_comm]; congr 1; ring
        rw [h1, Int.gcd_add_mul_right_left D (3 * X u) 1, Int.gcd_comm]
      rw [hadd]
      unfold Int.gcd
      rw [Int.natAbs_mul, show (3 : ℤ).natAbs = 3 by rfl, Nat.gcd_comm, hcop3.symm.gcd_mul_left_cancel, Nat.gcd_comm]
    · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ite_false, one_mul, add_zero]
      rfl
  have hgcd_all : ∀ u : ℕ, Int.gcd D (X u) = g := by
    intro u
    induction u with
    | zero => rfl
    | succ u ih => rw [hgcd_step u, ih]
  -- Core 2-adic exactness lemma: 2^k ∣ (X s - X t) ↔ ∀ j < k, w (s+j) = w (t+j)!
  have hX_parity : ∀ u : ℕ, X u % 2 = if w ⟨u % S, Nat.mod_lt _ (by omega)⟩ then 1 else 0 := by
    intro u
    have hrec := cycleOffsetS_rot_step hS w u
    dsimp only at hrec
    by_cases hb : w ⟨u % S, Nat.mod_lt _ (by omega)⟩ = true
    · simp only [hb, ite_true] at hrec ⊢; change 2 * X (u + 1) = 3 * X u + D at hrec; omega
    · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ite_false, one_mul, add_zero] at hrec ⊢
      change 2 * X (u + 1) = X u at hrec; omega
  have h2pow_iff : ∀ k s t : ℕ,
      ((2 ^ k : ℕ) : ℤ) ∣ (X s - X t) ↔
        ∀ j < k, w ⟨(s + j) % S, Nat.mod_lt _ (by omega)⟩ =
          w ⟨(t + j) % S, Nat.mod_lt _ (by omega)⟩ := by
    intro k
    induction k with
    | zero => intro s t; simp
    | succ k ih =>
      intro s t
      constructor
      · intro hdvd
        have h2 : (2 : ℤ) ∣ (X s - X t) :=
          dvd_trans (by exact_mod_cast dvd_pow_self 2 (Nat.succ_ne_zero k)) hdvd
        have hbit0 : w ⟨s % S, Nat.mod_lt _ (by omega)⟩ = w ⟨t % S, Nat.mod_lt _ (by omega)⟩ := by
          have hs := hX_parity s; have ht := hX_parity t
          have hsub : (X s - X t) % 2 = 0 := by rcases h2 with ⟨q2, hq2⟩; omega
          cases h1 : w ⟨s % S, Nat.mod_lt _ (by omega)⟩ <;>
          cases h2' : w ⟨t % S, Nat.mod_lt _ (by omega)⟩ <;>
          simp only [h1, h2', Bool.false_eq_true, ite_true, ite_false] at hs ht <;>
          first | rfl | omega
        have hrec_s := cycleOffsetS_rot_step hS w s
        have hrec_t := cycleOffsetS_rot_step hS w t
        dsimp only at hrec_s hrec_t
        rw [hbit0] at hrec_s
        have hdiff : 2 * (X (s + 1) - X (t + 1)) =
            (if w ⟨t % S, Nat.mod_lt _ (by omega)⟩ then 3 else 1) * (X s - X t) := by linarith
        have hdvd_next : ((2 ^ k : ℕ) : ℤ) ∣ (X (s + 1) - X (t + 1)) := by
          rcases hdvd with ⟨q, hq⟩
          refine ⟨(if w ⟨t % S, Nat.mod_lt _ (by omega)⟩ then 3 else 1) * q, ?_⟩
          have hpow : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 * ((2 ^ k : ℕ) : ℤ) := by push_cast; rw [pow_succ']
          rw [hpow] at hq
          rw [hq] at hdiff
          by_cases hb : w ⟨t % S, Nat.mod_lt _ (by omega)⟩ = true
          · simp only [hb, ite_true] at hdiff ⊢; linarith
          · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ite_false] at hdiff ⊢; linarith
        have htail := (ih (s + 1) (t + 1)).mp hdvd_next
        intro j hj
        cases j with
        | zero => simpa using hbit0
        | succ j' =>
          have := htail j' (by omega)
          rwa [show s + 1 + j' = s + (j' + 1) by omega, show t + 1 + j' = t + (j' + 1) by omega] at this
      · intro hagree
        have hbit0 : w ⟨s % S, Nat.mod_lt _ (by omega)⟩ = w ⟨t % S, Nat.mod_lt _ (by omega)⟩ := by
          simpa using hagree 0 (Nat.zero_lt_succ k)
        have htail : ((2 ^ k : ℕ) : ℤ) ∣ (X (s + 1) - X (t + 1)) :=
          (ih (s + 1) (t + 1)).mpr fun j hj => by
            have := hagree (j + 1) (by omega)
            rwa [show s + (j + 1) = s + 1 + j by omega, show t + (j + 1) = t + 1 + j by omega] at this
        have hrec_s := cycleOffsetS_rot_step hS w s
        have hrec_t := cycleOffsetS_rot_step hS w t
        rw [hbit0] at hrec_s
        have hdiff : 2 * (X (s + 1) - X (t + 1)) =
            (if w ⟨t % S, Nat.mod_lt _ (by omega)⟩ then 3 else 1) * (X s - X t) := by linarith
        have h2k1 : ((2 ^ (k + 1) : ℕ) : ℤ) ∣
            ((if w ⟨t % S, Nat.mod_lt _ (by omega)⟩ then 3 else 1) * (X s - X t)) := by
          rcases htail with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          have hpow : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 * ((2 ^ k : ℕ) : ℤ) := by push_cast; rw [pow_succ']
          rw [hpow]; linarith
        by_cases hb : w ⟨t % S, Nat.mod_lt _ (by omega)⟩ = true
        · simp only [hb, ite_true] at h2k1
          have hcop : IsCoprime ((2 ^ (k + 1) : ℕ) : ℤ) (3 : ℤ) :=
            Nat.isCoprime_iff_coprime.mpr ((by decide : Nat.Coprime 2 3).pow_left _)
          exact hcop.dvd_of_dvd_mul_left h2k1
        · simpa [hb] using h2k1
  -- Helper: X is S-periodic!
  have hX_per : ∀ u : ℕ, X (u + S) = X u := by
    intro u; dsimp only [X]; congr 1; ext i; unfold rotWord; congr 1; ext
    dsimp only; rw [show u + S + i.val = (u + i.val) + S by omega, Nat.add_mod_right]
  have hX_mod : ∀ u : ℕ, X (u % S) = X u := by
    intro u; dsimp only [X]; congr 1; ext i; unfold rotWord; congr 1; ext
    dsimp only; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  refine ⟨hgcd_all, fun s t hst => ?_⟩
  -- Primitivity gives a mismatch j < S between rotWord s and rotWord t!
  have hex_diff : ∃ j : ℕ, j < S ∧
      w ⟨(s + j) % S, Nat.mod_lt _ (by omega)⟩ ≠ w ⟨(t + j) % S, Nat.mod_lt _ (by omega)⟩ := by
    by_contra hall
    push Not at hall
    set d_rot : ℕ := (t % S + S - s % S) % S
    have hd_pos : 0 < d_rot := by
      dsimp only [d_rot]
      have hs := Nat.mod_lt s (by omega : 0 < S); have ht := Nat.mod_lt t (by omega : 0 < S)
      by_cases hlt : s % S < t % S
      · rw [show t % S + S - s % S = (t % S - s % S) + S by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hd_lt : d_rot < S := Nat.mod_lt _ (by omega)
    have hrot_eq : rotWord hS w d_rot = w := by
      ext i
      unfold rotWord
      set j : ℕ := (i.val + S - s % S) % S
      have hj : j < S := Nat.mod_lt _ (by omega)
      have heq := hall j hj
      have hsj : (s + j) % S = i.val := by
        dsimp only [j]
        have hi := i.isLt; have hs := Nat.mod_lt s (by omega : 0 < S)
        rw [Nat.add_mod_mod, ← Nat.mod_add_mod, show s % S + (i.val + S - s % S) = i.val + S by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have htj : (t + j) % S = (d_rot + i.val) % S := by
        dsimp only [j, d_rot]
        have hi := i.isLt; have hs := Nat.mod_lt s (by omega : 0 < S); have ht := Nat.mod_lt t (by omega : 0 < S)
        rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
        conv_rhs => rw [Nat.mod_add_mod]
        congr 1; omega
      have h1 : (⟨(s + j) % S, Nat.mod_lt _ (by omega)⟩ : Fin S) = i := Fin.ext hsj
      have h2 : (⟨(t + j) % S, Nat.mod_lt _ (by omega)⟩ : Fin S) = ⟨(d_rot + i.val) % S, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext htj
      rw [← h2, ← h1]
      exact heq.symm
    exact hprim d_rot hd_pos hd_lt hrot_eq
  set a : ℕ := cycleLcp hS w s t
  have ha_def : a = Nat.find hex_diff := by dsimp only [a, cycleLcp]; simp only [hex_diff, dite_true]
  have ha_spec := Nat.find_spec hex_diff
  have ha_lt : a < S := by rw [ha_def]; exact ha_spec.1
  have ha_agree : ∀ j < a, w ⟨(s + j) % S, Nat.mod_lt _ (by omega)⟩ =
      w ⟨(t + j) % S, Nat.mod_lt _ (by omega)⟩ := by
    intro j hj
    rw [ha_def] at hj
    have hnot := Nat.find_min hex_diff hj
    push Not at hnot
    exact hnot (lt_trans hj ha_spec.1)
  have h2a_dvd : ((2 ^ a : ℕ) : ℤ) ∣ (X s - X t) := (h2pow_iff a s t).mpr ha_agree
  have h2a1_ndvd : ¬ (((2 ^ (a + 1) : ℕ) : ℤ) ∣ (X s - X t)) := by
    intro hdvd
    have h := (h2pow_iff (a + 1) s t).mp hdvd a (Nat.lt_succ_self a)
    rw [ha_def] at h
    exact ha_spec.2 h
  have hX_ne : X s ≠ X t := by
    intro heq
    rw [heq, sub_self] at h2a1_ndvd
    exact h2a1_ndvd (dvd_zero _)
  refine ⟨hX_ne, ha_lt, h2a_dvd, h2a1_ndvd, fun m hback => ?_⟩
  set b : ℕ := ((Finset.range m).filter (fun j =>
    w ⟨(s + m * S - 1 - j) % S, Nat.mod_lt _ (by omega)⟩ = true)).card
  -- Shift backward by m steps: s' = s + m * S - m, t' = t + m * S - m
  set s' : ℕ := s + m * S - m
  set t' : ℕ := t + m * S - m
  have hs'_add : s' + m = s + m * S := by dsimp only [s']; have : m ≤ m * S := Nat.le_mul_of_pos_right m (by omega); omega
  have ht'_add : t' + m = t + m * S := by dsimp only [t']; have : m ≤ m * S := Nat.le_mul_of_pos_right m (by omega); omega
  -- Iterate 2 * (X (u+1) - X (v+1)) = 3^{w_u} * (X u - X v) forward m steps from (s', t') to (s' + m, t' + m)!
  have hfwd : ∀ k ≤ m,
      (2 : ℤ) ^ k * (X (s' + k) - X (t' + k)) =
        (3 : ℤ) ^ (((Finset.range k).filter (fun i =>
          w ⟨(s' + i) % S, Nat.mod_lt _ (by omega)⟩ = true)).card) * (X s' - X t') := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_agree : w ⟨(s' + k) % S, Nat.mod_lt _ (by omega)⟩ =
          w ⟨(t' + k) % S, Nat.mod_lt _ (by omega)⟩ := by
        have hj : m - 1 - k < m := by omega
        have h := hback (m - 1 - k) hj
        have h1 : s + m * S - 1 - (m - 1 - k) = s' + k := by omega
        have h2 : t + m * S - 1 - (m - 1 - k) = t' + k := by omega
        simpa [h1, h2] using h
      have hrec_s := cycleOffsetS_rot_step hS w (s' + k)
      have hrec_t := cycleOffsetS_rot_step hS w (t' + k)
      rw [hk_agree] at hrec_s
      have hstep : 2 * (X (s' + k + 1) - X (t' + k + 1)) =
          (if w ⟨(t' + k) % S, Nat.mod_lt _ (by omega)⟩ then 3 else 1) * (X (s' + k) - X (t' + k)) := by
        linarith
      rw [show s' + (k + 1) = s' + k + 1 by omega, show t' + (k + 1) = t' + k + 1 by omega,
          pow_succ, mul_assoc, hstep, ← mul_assoc, mul_comm ((2 : ℤ) ^ k), mul_assoc, ih (by omega),
          Finset.range_add_one, Finset.filter_insert, hk_agree]
      by_cases hb : w ⟨(t' + k) % S, Nat.mod_lt _ (by omega)⟩ = true
      · simp only [hb, ite_true]
        rw [Finset.card_insert_of_notMem (by simp), pow_succ']
        ring
      · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ite_false, one_mul]
  have hfwd_m := hfwd m le_rfl
  -- Identify card of backward ones with b!
  have hb_eq : ((Finset.range m).filter (fun i =>
      w ⟨(s' + i) % S, Nat.mod_lt _ (by omega)⟩ = true)).card = b := by
    dsimp only [b]
    refine Finset.card_bij (fun i _ => m - 1 - i) ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_filter, Finset.mem_range] at hi ⊢
      refine ⟨by omega, ?_⟩
      have h1 : s + m * S - 1 - (m - 1 - i) = s' + i := by omega
      simpa [h1] using hi.2
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂; omega
    · intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨m - 1 - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      have h1 : s' + (m - 1 - j) = s + m * S - 1 - j := by omega
      simpa [h1] using hj.2
  have hXs_eq : X (s' + m) = X s := by
    rw [hs'_add, ← hX_mod (s + m * S), Nat.add_mul_mod_self_right, hX_mod]
  have hXt_eq : X (t' + m) = X t := by
    rw [ht'_add, ← hX_mod (t + m * S), Nat.add_mul_mod_self_right, hX_mod]
  rw [hb_eq, hXs_eq, hXt_eq] at hfwd_m
  -- At (s', t'), forward agreement holds for m + a steps!
  have h2ma_dvd : ((2 ^ (m + a) : ℕ) : ℤ) ∣ (X s' - X t') := by
    refine (h2pow_iff (m + a) s' t').mpr fun j hj => ?_
    by_cases hjm : j < m
    · have h := hback (m - 1 - j) (by omega)
      have h1 : s + m * S - 1 - (m - 1 - j) = s' + j := by omega
      have h2 : t + m * S - 1 - (m - 1 - j) = t' + j := by omega
      simpa [h1, h2] using h
    · have h := ha_agree (j - m) (by omega)
      have h1 : (s' + j) % S = (s + (j - m)) % S := by
        rw [show s' + j = (s + (j - m)) + m * S by omega, Nat.add_mul_mod_self_right]
      have h2 : (t' + j) % S = (t + (j - m)) % S := by
        rw [show t' + j = (t + (j - m)) + m * S by omega, Nat.add_mul_mod_self_right]
      have hf1 : (⟨(s' + j) % S, Nat.mod_lt _ (by omega)⟩ : Fin S) = ⟨(s + (j - m)) % S, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext h1
      have hf2 : (⟨(t' + j) % S, Nat.mod_lt _ (by omega)⟩ : Fin S) = ⟨(t + (j - m)) % S, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext h2
      rw [hf1, hf2]; exact h
  -- Cancel 2^m to get (2^a * 3^b) ∣ (X s - X t)
  have h2a3b_dvd : ((2 : ℤ) ^ a * (3 : ℤ) ^ b) ∣ (X s - X t) := by
    rcases h2ma_dvd with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have h2m_ne : (2 : ℤ) ^ m ≠ 0 := by positivity
    apply mul_left_cancel₀ h2m_ne
    rw [hfwd_m, hq]
    push_cast; rw [pow_add]; ring
  -- Combine with g ∣ (X s - X t) and Nat.Coprime g (2^a * 3^b)!
  have hg_dvd_diff : (g : ℤ) ∣ (X s - X t) := by
    have hs : (g : ℤ) ∣ X s := by rw [← hgcd_all s]; exact Int.gcd_dvd_right D (X s)
    have ht : (g : ℤ) ∣ X t := by rw [← hgcd_all t]; exact Int.gcd_dvd_right D (X t)
    exact dvd_sub hs ht
  have hcop_g : IsCoprime (g : ℤ) ((2 : ℤ) ^ a * (3 : ℤ) ^ b) := by
    have hgD : g ∣ D.natAbs := Nat.gcd_dvd_left D.natAbs (X 0).natAbs
    have hcg2 : Nat.Coprime g (2 ^ a) := (hcop2.coprime_dvd_left hgD).pow_right a
    have hcg3 : Nat.Coprime g (3 ^ b) := (hcop3.coprime_dvd_left hgD).pow_right b
    have hcg : Nat.Coprime g (2 ^ a * 3 ^ b) := hcg2.mul_right hcg3
    simpa using Nat.isCoprime_iff_coprime.mpr hcg
  have hprod_dvd : ((g : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ b) ∣ (X s - X t) := by
    rw [mul_assoc]
    exact hcop_g.mul_dvd hg_dvd_diff h2a3b_dvd
  refine ⟨hprod_dvd, ?_⟩
  have hprod_dvd_abs : ((g : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ b) ∣ |X s - X t| := by
    rcases abs_choice (X s - X t) with h | h
    · rw [h]; exact hprod_dvd
    · rw [h]; exact hprod_dvd.neg_right
  exact Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hX_ne)) hprod_dvd_abs

/-- Compressed parity word `parityWordS S n₀ : Fin S → Bool`. -/
def parityWordS (S n₀ : ℕ) : Fin S → Bool :=
  fun i => decide ((Tcomp^[i.val] n₀) % 2 ≠ 0)

private lemma affine_orbit_nat (S n₀ : ℕ) :
    (2 : ℤ) ^ S * (Tcomp^[S] n₀ : ℤ) =
      (3 : ℤ) ^ (wordOnesS (parityWordS S n₀)) * (n₀ : ℤ) + cycleOffsetS (parityWordS S n₀) := by
  induction S generalizing n₀ with
  | zero => simp [wordOnesS, cycleOffsetS]
  | succ S ih =>
    have htail : (fun i : Fin S => parityWordS (S + 1) n₀ i.succ) = parityWordS S (Tcomp n₀) := by
      ext i; simp [parityWordS, Function.iterate_succ_apply]
    have hK_step : wordOnesS (parityWordS (S + 1) n₀) =
        (if n₀ % 2 = 0 then 0 else 1) + wordOnesS (parityWordS S (Tcomp n₀)) := by
      unfold wordOnesS
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
      congr 1
      unfold parityWordS; by_cases h : n₀ % 2 = 0 <;> simp [h]
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc, ih (Tcomp n₀),
        cycleOffsetS, htail, hK_step]
    have hpw0 : parityWordS (S + 1) n₀ 0 = decide (n₀ % 2 ≠ 0) := by simp [parityWordS]
    rw [hpw0]
    unfold Tcomp
    by_cases h : n₀ % 2 = 0
    · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_true, ite_false, zero_add]
      have h2 : 2 * ((n₀ / 2 : ℕ) : ℤ) = (n₀ : ℤ) := by omega
      calc
        (2 : ℤ) * ((3 : ℤ) ^ wordOnesS (parityWordS S (n₀ / 2)) * ((n₀ / 2 : ℕ) : ℤ) +
            cycleOffsetS (parityWordS S (n₀ / 2)))
            = (3 : ℤ) ^ wordOnesS (parityWordS S (n₀ / 2)) * (2 * ((n₀ / 2 : ℕ) : ℤ)) +
              2 * cycleOffsetS (parityWordS S (n₀ / 2)) := by ring
        _ = (3 : ℤ) ^ wordOnesS (parityWordS S (n₀ / 2)) * (n₀ : ℤ) +
              2 * cycleOffsetS (parityWordS S (n₀ / 2)) := by rw [h2]
    · simp only [h, ne_eq, not_false_eq_true, decide_true, ite_false, ite_true]
      have h2 : 2 * (((3 * n₀ + 1) / 2 : ℕ) : ℤ) = 3 * (n₀ : ℤ) + 1 := by omega
      rw [pow_add, pow_one]
      calc
        (2 : ℤ) * ((3 : ℤ) ^ wordOnesS (parityWordS S ((3 * n₀ + 1) / 2)) * (((3 * n₀ + 1) / 2 : ℕ) : ℤ) +
            cycleOffsetS (parityWordS S ((3 * n₀ + 1) / 2)))
            = (3 : ℤ) ^ wordOnesS (parityWordS S ((3 * n₀ + 1) / 2)) *
                (2 * (((3 * n₀ + 1) / 2 : ℕ) : ℤ)) +
              2 * cycleOffsetS (parityWordS S ((3 * n₀ + 1) / 2)) := by ring
        _ = (3 : ℤ) ^ wordOnesS (parityWordS S ((3 * n₀ + 1) / 2)) * (3 * (n₀ : ℤ) + 1) +
              2 * cycleOffsetS (parityWordS S ((3 * n₀ + 1) / 2)) := by rw [h2]
        _ = 3 * (3 : ℤ) ^ wordOnesS (parityWordS S ((3 * n₀ + 1) / 2)) * (n₀ : ℤ) +
              ((3 : ℤ) ^ wordOnesS (parityWordS S ((3 * n₀ + 1) / 2)) +
                2 * cycleOffsetS (parityWordS S ((3 * n₀ + 1) / 2))) := by ring

/-- **Headline Theorem 6 (`cycle-algebra` Corollary S2 / Criterion E + Barrier R4 on Frozen `Collatz.iter`):**
For ANY positive integer compressed cycle `Tcomp^[S] n₀ = n₀` (`1 ≤ n₀`, `1 ≤ S`,
`w := parityWordS S n₀`, `K := wordOnesS w`, `D := 2^S - 3^K > 0`) with primitive word `w`:
1. **Comparator Bridge on Frozen `Collatz.iter`:** `Collatz.iter (S + K) n₀ = n₀`, and
   `cycleOffsetS (rotWord hS w u) = D * (Tcomp^[u] n₀ : ℤ)` for all `u : ℕ`;
2. **Barrier R4 (`x_min < K / (3 Λ)`):** letting `Λ := S * Real.log 2 - K * Real.log 3 > 0`,
   `x_min := (Finset.range S).inf' _ (fun u => Tcomp^[u] n₀)`:
   `(x_min : ℝ) < (K : ℝ) / (3 * Λ)`;
3. **Height Bound (C2) & Criterion E (Corollary S2):** letting `δ := Real.log 3 / Real.log 2`,
   `λ := (S : ℝ) - (K : ℝ) * δ`, `H u := δ * (#{j < u : w j = true}) - u`, and
   `H_min := (Finset.range S).inf' _ H`:
   - `∀ u < S, (Tcomp^[u] n₀ : ℝ) ≤ (x_min : ℝ) * (2 : ℝ) ^ (H u - H_min + λ)`;
   - `∀ s t : ℕ, s < S → t < S → s ≠ t → (cycleLcp hS w s t : ℝ) < Real.log ((K : ℝ) / (3 * Λ)) / Real.log 2 + max (H s) (H t) - H_min + λ`. -/
theorem theorem_S2_criterion_E_and_barrier_R4_on_frozen_iter {S n₀ : ℕ}
    (hS : 1 ≤ S) (hn₀ : 1 ≤ n₀)
    (hcyc : Tcomp^[S] n₀ = n₀)
    (hprim : IsPrimitiveWord hS (parityWordS S n₀))
    (hDpos : 0 < (2 : ℤ) ^ S - (3 : ℤ) ^ (wordOnesS (parityWordS S n₀))) :
    let w := parityWordS S n₀
    let K := wordOnesS w
    let D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ K
    let δ : ℝ := Real.log 3 / Real.log 2
    let Λ : ℝ := (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3
    let lam : ℝ := (S : ℝ) - (K : ℝ) * δ
    let H : ℕ → ℝ := fun u => δ * (((Finset.range u).filter (fun j =>
      w ⟨j % S, Nat.mod_lt _ (by omega)⟩ = true)).card : ℝ) - (u : ℝ)
    let S_ne : (Finset.range S).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    let x_min : ℕ := (Finset.range S).inf' S_ne (fun u => Tcomp^[u] n₀)
    let H_min : ℝ := (Finset.range S).inf' S_ne H
    Collatz.iter (S + K) n₀ = n₀ ∧
    (∀ u : ℕ, cycleOffsetS (rotWord hS w u) = D * (Tcomp^[u] n₀ : ℤ)) ∧
    0 < Λ ∧
    (x_min : ℝ) < (K : ℝ) / (3 * Λ) ∧
    (∀ u < S, (Tcomp^[u] n₀ : ℝ) ≤ (x_min : ℝ) * (2 : ℝ) ^ (H u - H_min + lam)) ∧
    (∀ s t : ℕ, s < S → t < S → s ≠ t →
      (cycleLcp hS w s t : ℝ) <
        Real.log ((K : ℝ) / (3 * Λ)) / Real.log 2 + max (H s) (H t) - H_min + lam) := by
  intro w K D δ Λ lam H S_ne x_min H_min
  -- Helper: Collatz.iter (t + wordOnesS (parityWordS t n)) n = Tcomp^[t] n
  have hbridge : ∀ t n : ℕ, Collatz.iter (t + wordOnesS (parityWordS t n)) n = Tcomp^[t] n := by
    intro t
    induction t with
    | zero => intro n; simp [wordOnesS, Collatz.iter]
    | succ t ih =>
      intro n
      have hK_step : wordOnesS (parityWordS (t + 1) n) =
          (if n % 2 = 0 then 0 else 1) + wordOnesS (parityWordS t (Tcomp n)) := by
        unfold wordOnesS
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
        congr 1
        unfold parityWordS; by_cases h : n % 2 = 0 <;> simp [h]
      rw [hK_step, Function.iterate_succ_apply]
      by_cases h : n % 2 = 0
      · simp only [h, ite_true, zero_add]
        rw [show t + 1 + wordOnesS (parityWordS t (Tcomp n)) =
          1 + (t + wordOnesS (parityWordS t (Tcomp n))) by omega, iter_add_w295]
        have h1 : Collatz.iter 1 n = Tcomp n := by simp [Collatz.iter, Collatz.step, Tcomp, h]
        rw [h1, ih (Tcomp n)]
      · simp only [h, ite_false]
        rw [show t + 1 + (1 + wordOnesS (parityWordS t (Tcomp n))) =
          2 + (t + wordOnesS (parityWordS t (Tcomp n))) by omega, iter_add_w295]
        have h3e : (3 * n + 1) % 2 = 0 := by omega
        have h2 : Collatz.iter 2 n = Tcomp n := by simp [Collatz.iter, Collatz.step, Tcomp, h, h3e]
        rw [h2, ih (Tcomp n)]
  have hcol_cyc : Collatz.iter (S + K) n₀ = n₀ := by rw [hbridge S n₀, hcyc]
  -- Every Tcomp^[u] n₀ is periodic of period S and positive!
  have hT_per : ∀ u : ℕ, Tcomp^[u + S] n₀ = Tcomp^[u] n₀ := by
    intro u; rw [Function.iterate_add_apply, hcyc]
  have hT_mod : ∀ u : ℕ, Tcomp^[u % S] n₀ = Tcomp^[u] n₀ := by
    intro u
    have hdiv := Nat.div_add_mod u S
    have hmul : ∀ q : ℕ, Tcomp^[S * q + u % S] n₀ = Tcomp^[u % S] n₀ := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show S * (q + 1) + u % S = (S * q + u % S) + S by ring, hT_per, ih]
    conv_rhs => rw [← hdiv]
    rw [hmul]
  have hT_pos : ∀ u : ℕ, 1 ≤ Tcomp^[u] n₀ := by
    intro u
    induction u with
    | zero => exact hn₀
    | succ u ih =>
      rw [Function.iterate_succ_apply']
      have hTstep : Tcomp (Tcomp^[u] n₀) =
          if (Tcomp^[u] n₀) % 2 = 0 then (Tcomp^[u] n₀) / 2 else (3 * Tcomp^[u] n₀ + 1) / 2 := rfl
      rw [hTstep]
      by_cases h : (Tcomp^[u] n₀) % 2 = 0 <;> simp [h] <;> omega
  -- Prove cycleOffsetS (rotWord hS w u) = D * Tcomp^[u] n₀ by induction on u!
  have hX_eq : ∀ u : ℕ, cycleOffsetS (rotWord hS w u) = D * (Tcomp^[u] n₀ : ℤ) := by
    intro u
    induction u with
    | zero =>
      have hrot0 : rotWord hS w 0 = w := by
        ext i; unfold rotWord; congr 1; ext; dsimp only; rw [zero_add, Nat.mod_eq_of_lt i.isLt]
      rw [hrot0, Function.iterate_zero_apply]
      have haff := affine_orbit_nat S n₀
      rw [hcyc] at haff
      dsimp only [D, K, w] at haff ⊢
      linarith
    | succ u ih =>
      have hrec := cycleOffsetS_rot_step hS w u
      dsimp only at hrec
      rw [ih] at hrec
      have hbit : w ⟨u % S, Nat.mod_lt _ (by omega)⟩ = decide ((Tcomp^[u] n₀) % 2 ≠ 0) := by
        dsimp only [w, parityWordS]
        rw [hT_mod u]
      rw [hbit] at hrec
      rw [Function.iterate_succ_apply']
      have hTstep : Tcomp (Tcomp^[u] n₀) =
          if (Tcomp^[u] n₀) % 2 = 0 then (Tcomp^[u] n₀) / 2 else (3 * Tcomp^[u] n₀ + 1) / 2 := rfl
      rw [hTstep]
      by_cases hp : (Tcomp^[u] n₀) % 2 = 0
      · simp only [hp, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_true, ite_false,
          one_mul, add_zero] at hrec ⊢
        have h2 : 2 * (((Tcomp^[u] n₀) / 2 : ℕ) : ℤ) = (Tcomp^[u] n₀ : ℤ) := by omega
        rw [← h2] at hrec
        linarith
      · simp only [hp, ne_eq, not_false_eq_true, decide_true, ite_false, ite_true] at hrec ⊢
        have h2 : 2 * (((3 * Tcomp^[u] n₀ + 1) / 2 : ℕ) : ℤ) = 3 * (Tcomp^[u] n₀ : ℤ) + 1 := by omega
        have hD_def : (2 : ℤ) ^ S - (3 : ℤ) ^ wordOnesS w = D := rfl
        rw [hD_def, show 3 * (D * (Tcomp^[u] n₀ : ℤ)) + D = D * (3 * (Tcomp^[u] n₀ : ℤ) + 1) by ring, ← h2] at hrec
        linarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h3K_lt_2S : (3 : ℝ) ^ K < (2 : ℝ) ^ S := by
    have : (3 : ℤ) ^ K < (2 : ℤ) ^ S := by change (0 : ℤ) < (2 : ℤ) ^ S - (3 : ℤ) ^ K at hDpos; omega
    exact_mod_cast this
  have hΛ_pos : 0 < Λ := by
    have hlog := Real.log_lt_log (by positivity) h3K_lt_2S
    rw [Real.log_pow, Real.log_pow] at hlog
    dsimp only [Λ]; linarith
  have hlam_eq : lam = Λ / Real.log 2 := by
    dsimp only [lam, Λ, δ]; field_simp
  have hlam_pos : 0 < lam := by rw [hlam_eq]; exact div_pos hΛ_pos hlog2_pos
  have hK_pos : 1 ≤ K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    have haff := affine_orbit_nat S n₀
    rw [hcyc] at haff
    have hC0 : cycleOffsetS w = 0 := by
      rw [cycleOffsetS_eq_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hjf : w j = false := by
        by_contra ht
        have htrue : w j = true := by cases h : w j <;> simp_all
        have : 0 < K := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩⟩
        omega
      simp [hjf]
    have hD_eq : ((2 : ℤ) ^ S - 1) * (n₀ : ℤ) = 0 := by
      change (2 : ℤ) ^ S * (n₀ : ℤ) = (3 : ℤ) ^ K * (n₀ : ℤ) + cycleOffsetS w at haff
      rw [hK0, pow_zero, one_mul, hC0, add_zero] at haff
      linarith
    have h2S_gt1 : (1 : ℤ) < (2 : ℤ) ^ S := by
      have : 1 < 2 ^ S := by calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS
      exact_mod_cast this
    nlinarith
  -- Step-by-step telescoping of log(Tcomp^[u] n₀)
  have hstep_log : ∀ j : ℕ,
      Real.log (Tcomp^[j + 1] n₀ : ℝ) - Real.log (Tcomp^[j] n₀ : ℝ) =
        (if w ⟨j % S, Nat.mod_lt _ (by omega)⟩ then
          Real.log 3 - Real.log 2 + Real.log (1 + 1 / (3 * (Tcomp^[j] n₀ : ℝ)))
        else -Real.log 2) := by
    intro j
    have hj_pos : (0 : ℝ) < (Tcomp^[j] n₀ : ℝ) := by exact_mod_cast hT_pos j
    have hbit : w ⟨j % S, Nat.mod_lt _ (by omega)⟩ = decide ((Tcomp^[j] n₀) % 2 ≠ 0) := by
      dsimp only [w, parityWordS]; rw [hT_mod j]
    rw [hbit, Function.iterate_succ_apply']
    have hTstep : Tcomp (Tcomp^[j] n₀) =
        if (Tcomp^[j] n₀) % 2 = 0 then (Tcomp^[j] n₀) / 2 else (3 * Tcomp^[j] n₀ + 1) / 2 := rfl
    rw [hTstep]
    by_cases hp : (Tcomp^[j] n₀) % 2 = 0
    · simp only [hp, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_true, ite_false]
      have hdiv : (((Tcomp^[j] n₀) / 2 : ℕ) : ℝ) = (Tcomp^[j] n₀ : ℝ) / 2 := by
        have h2 : 2 * ((Tcomp^[j] n₀) / 2) = Tcomp^[j] n₀ := by omega
        have h2r : (2 : ℝ) * (((Tcomp^[j] n₀) / 2 : ℕ) : ℝ) = (Tcomp^[j] n₀ : ℝ) := by exact_mod_cast h2
        linarith
      rw [hdiv, Real.log_div hj_pos.ne' (by norm_num)]
      ring
    · simp only [hp, ne_eq, not_false_eq_true, decide_true, ite_false, ite_true]
      have hdiv : (((3 * Tcomp^[j] n₀ + 1) / 2 : ℕ) : ℝ) =
          (3 / 2 : ℝ) * (Tcomp^[j] n₀ : ℝ) * (1 + 1 / (3 * (Tcomp^[j] n₀ : ℝ))) := by
        have h2 : 2 * ((3 * Tcomp^[j] n₀ + 1) / 2) = 3 * Tcomp^[j] n₀ + 1 := by omega
        have h2r : (2 : ℝ) * (((3 * Tcomp^[j] n₀ + 1) / 2 : ℕ) : ℝ) = 3 * (Tcomp^[j] n₀ : ℝ) + 1 := by
          exact_mod_cast h2
        field_simp
        linarith
      rw [hdiv, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hj_pos.ne',
          Real.log_div (by norm_num) (by norm_num)]
      ring
  -- Telescope from u to v (u ≤ v):
  have htele : ∀ u v : ℕ, u ≤ v →
      Real.log (Tcomp^[v] n₀ : ℝ) - Real.log (Tcomp^[u] n₀ : ℝ) =
        (H v - H u) * Real.log 2 +
        ∑ j ∈ (Finset.Ico u v).filter (fun j => w ⟨j % S, Nat.mod_lt _ (by omega)⟩ = true),
          Real.log (1 + 1 / (3 * (Tcomp^[j] n₀ : ℝ))) := by
    intro u v huv
    -- Induct on v ≥ u
    induction v, huv using Nat.le_induction with
    | base => simp
    | succ v huv ih =>
      have hH_step : (H (v + 1) - H v) * Real.log 2 =
          (if w ⟨v % S, Nat.mod_lt _ (by omega)⟩ then Real.log 3 - Real.log 2 else -Real.log 2) := by
        dsimp only [H, δ]
        rw [Finset.range_add_one, Finset.filter_insert]
        by_cases hb : w ⟨v % S, Nat.mod_lt _ (by omega)⟩ = true
        · simp only [hb, ite_true]
          rw [Finset.card_insert_of_notMem (by simp)]
          push_cast; field_simp; ring
        · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ite_false]
          push_cast; field_simp; ring
      have hIco : Finset.Ico u (v + 1) = insert v (Finset.Ico u v) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.filter_insert]
      have hnotmem : v ∉ (Finset.Ico u v).filter (fun j => w ⟨j % S, Nat.mod_lt _ (by omega)⟩ = true) := by
        simp
      have hstep := hstep_log v
      by_cases hb : w ⟨v % S, Nat.mod_lt _ (by omega)⟩ = true
      · simp only [hb, ite_true, Finset.sum_insert hnotmem] at hstep hH_step ⊢
        linarith
      · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ite_false] at hstep hH_step ⊢
        linarith
  -- Full-period telescoping [0, S): gives EXACT identity Λ = ∑_{j < S, w j} log(1 + 1/(3 * x_j))!
  have hΛ_eq_sum : Λ = ∑ j ∈ (Finset.range S).filter (fun j => w ⟨j % S, Nat.mod_lt _ (by omega)⟩ = true),
      Real.log (1 + 1 / (3 * (Tcomp^[j] n₀ : ℝ))) := by
    have ht := htele 0 S (Nat.zero_le S)
    rw [Function.iterate_zero_apply, hcyc, sub_self] at ht
    have hIco0 : Finset.Ico 0 S = Finset.range S := by ext j; simp
    have hH0 : H 0 = 0 := by simp [H]
    have hHS : H S = -lam := by
      dsimp only [H, lam, K, wordOnesS]
      have hcard : ((Finset.range S).filter (fun j => w ⟨j % S, Nat.mod_lt _ (by omega)⟩ = true)).card =
          (Finset.univ.filter (fun i : Fin S => w i = true)).card := by
        refine Finset.card_bij (fun j hj => ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩) ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simpa [Nat.mod_eq_of_lt hj.1] using hj.2
        · intro j₁ _ j₂ _ h; exact congrArg Fin.val h
        · intro i hi; rw [Finset.mem_filter] at hi
          refine ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, ?_⟩, by ext; rfl⟩
          simpa [Nat.mod_eq_of_lt i.isLt] using hi.2
      rw [hcard]; ring
    rw [hIco0, hH0, hHS, sub_zero, neg_mul, hlam_eq, div_mul_cancel₀ _ hlog2_pos.ne'] at ht
    linarith
  -- Barrier R4: x_min < K / (3 * Λ)!
  have hxmin_pos : 1 ≤ x_min := by
    obtain ⟨u_m, hu_m, hxm_eq⟩ := Finset.exists_mem_eq_inf' S_ne (fun u => Tcomp^[u] n₀)
    change x_min = Tcomp^[u_m] n₀ at hxm_eq
    rw [hxm_eq]; exact hT_pos u_m
  have hR4 : (x_min : ℝ) < (K : ℝ) / (3 * Λ) := by
    set O_idx := (Finset.range S).filter (fun j => w ⟨j % S, Nat.mod_lt _ (by omega)⟩ = true)
    have hO_card : O_idx.card = K := by
      dsimp only [O_idx, K, wordOnesS]
      refine Finset.card_bij (fun j hj => ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩) ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [Nat.mod_eq_of_lt hj.1] using hj.2
      · intro j₁ _ j₂ _ h; exact congrArg Fin.val h
      · intro i hi; rw [Finset.mem_filter] at hi
        refine ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, ?_⟩, by ext; rfl⟩
        simpa [Nat.mod_eq_of_lt i.isLt] using hi.2
    have hO_ne : O_idx.Nonempty := Finset.card_pos.mp (by omega)
    have hsum_lt : Λ < ∑ _j ∈ O_idx, (1 / (3 * (x_min : ℝ))) := by
      rw [hΛ_eq_sum]
      refine Finset.sum_lt_sum_of_nonempty hO_ne fun j hj => ?_
      have hjS : j < S := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hxj_pos : (0 : ℝ) < (Tcomp^[j] n₀ : ℝ) := by exact_mod_cast hT_pos j
      have hlog_lt : Real.log (1 + 1 / (3 * (Tcomp^[j] n₀ : ℝ))) < 1 / (3 * (Tcomp^[j] n₀ : ℝ)) := by
        have hpos_inv : (0 : ℝ) < 1 / (3 * (Tcomp^[j] n₀ : ℝ)) := by positivity
        have hne1 : 1 + 1 / (3 * (Tcomp^[j] n₀ : ℝ)) ≠ 1 := by linarith
        have h1 := Real.log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 1 / (3 * (Tcomp^[j] n₀ : ℝ))) hne1
        linarith
      have hxmin_le : (x_min : ℝ) ≤ (Tcomp^[j] n₀ : ℝ) := by
        exact_mod_cast Finset.inf'_le (fun u => Tcomp^[u] n₀) (Finset.mem_range.mpr hjS)
      have hxmin_r1 : (1 : ℝ) ≤ (x_min : ℝ) := by exact_mod_cast hxmin_pos
      have hinv_le : 1 / (3 * (Tcomp^[j] n₀ : ℝ)) ≤ 1 / (3 * (x_min : ℝ)) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      exact lt_of_lt_of_le hlog_lt hinv_le
    rw [Finset.sum_const, nsmul_eq_mul, hO_card] at hsum_lt
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * Λ)]
    have hxmin_r : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast hxmin_pos
    have hmul := mul_lt_mul_of_pos_right hsum_lt (show (0 : ℝ) < 3 * (x_min : ℝ) by positivity)
    have hrhs : (K : ℝ) * (1 / (3 * (x_min : ℝ))) * (3 * (x_min : ℝ)) = (K : ℝ) := by
      field_simp
    linarith
  -- Height bound (C2): ∀ u < S, x_u ≤ x_min * 2^(H u - H_min + lam)
  have hC2 : ∀ u < S, (Tcomp^[u] n₀ : ℝ) ≤ (x_min : ℝ) * (2 : ℝ) ^ (H u - H_min + lam) := by
    obtain ⟨u_m, hu_m_mem, hxm_eq⟩ := Finset.exists_mem_eq_inf' S_ne (fun u => Tcomp^[u] n₀)
    change x_min = Tcomp^[u_m] n₀ at hxm_eq
    have hu_m_lt : u_m < S := Finset.mem_range.mp hu_m_mem
    have hHmin_le : H_min ≤ H u_m := Finset.inf'_le H hu_m_mem
    intro u hu
    have hlog_nn : ∀ j : ℕ, 0 ≤ Real.log (1 + 1 / (3 * (Tcomp^[j] n₀ : ℝ))) := fun j => by
      have hj : (0 : ℝ) < (Tcomp^[j] n₀ : ℝ) := by exact_mod_cast hT_pos j
      have hinv : (0 : ℝ) < 1 / (3 * (Tcomp^[j] n₀ : ℝ)) := by positivity
      exact Real.log_nonneg (by linarith)
    have hlog_ub : Real.log (Tcomp^[u] n₀ : ℝ) - Real.log (x_min : ℝ) ≤ (H u - H_min + lam) * Real.log 2 := by
      rw [hxm_eq]
      by_cases hle : u_m ≤ u
      · rw [htele u_m u hle]
        have hsub : (Finset.Ico u_m u).filter (fun j => w ⟨j % S, Nat.mod_lt _ (by omega)⟩ = true) ⊆
            (Finset.range S).filter (fun j => w ⟨j % S, Nat.mod_lt _ (by omega)⟩ = true) :=
          Finset.filter_subset_filter _ (fun j hj => Finset.mem_range.mpr (lt_trans (Finset.mem_Ico.mp hj).2 hu))
        have hsum_le : ∑ j ∈ (Finset.Ico u_m u).filter (fun j => w ⟨j % S, Nat.mod_lt _ (by omega)⟩ = true),
            Real.log (1 + 1 / (3 * (Tcomp^[j] n₀ : ℝ))) ≤ Λ := by
          rw [hΛ_eq_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hlog_nn j
        have hlam2 : lam * Real.log 2 = Λ := by rw [hlam_eq, div_mul_cancel₀ _ hlog2_pos.ne']
        nlinarith
      · have hgt : u ≤ u_m := by omega
        have ht := htele u u_m hgt
        have hsum_nn : 0 ≤ ∑ j ∈ (Finset.Ico u u_m).filter (fun j => w ⟨j % S, Nat.mod_lt _ (by omega)⟩ = true),
            Real.log (1 + 1 / (3 * (Tcomp^[j] n₀ : ℝ))) :=
          Finset.sum_nonneg fun j _ => hlog_nn j
        nlinarith
    have hxu_pos : (0 : ℝ) < (Tcomp^[u] n₀ : ℝ) := by exact_mod_cast hT_pos u
    have hxm_pos : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast hxmin_pos
    have hexp := Real.exp_le_exp.mpr (show Real.log (Tcomp^[u] n₀ : ℝ) ≤
      Real.log (x_min : ℝ) + Real.log 2 * (H u - H_min + lam) by linarith)
    rw [Real.exp_log hxu_pos, Real.exp_add, Real.exp_log hxm_pos,
        ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at hexp
    exact hexp
  refine ⟨hcol_cyc, hX_eq, hΛ_pos, hR4, hC2, fun s t hs ht hst => ?_⟩
  -- Criterion E: from Theorem S, 2^a ∣ D * (x_s - x_t) with D odd ⇒ 2^a ∣ (x_s - x_t) and x_s ≠ x_t!
  have hS2 : 2 ≤ S := by omega
  have hmod_ne : s % S ≠ t % S := by rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht]; exact hst
  have hS_thm := (theorem_S_rational_cycle_separation hS w hprim (ne_of_gt hDpos)).2 s t hmod_ne
  set a := cycleLcp hS w s t
  have hXs_ne : cycleOffsetS (rotWord hS w s) ≠ cycleOffsetS (rotWord hS w t) := hS_thm.1
  have h2a_X : ((2 ^ a : ℕ) : ℤ) ∣ (cycleOffsetS (rotWord hS w s) - cycleOffsetS (rotWord hS w t)) := hS_thm.2.2.1
  rw [hX_eq s, hX_eq t, ← mul_sub] at h2a_X
  rw [hX_eq s, hX_eq t] at hXs_ne
  have hx_ne : (Tcomp^[s] n₀ : ℤ) - (Tcomp^[t] n₀ : ℤ) ≠ 0 := by
    intro h0; apply hXs_ne; rw [sub_eq_zero.mp h0]
  have hcop2 : IsCoprime ((2 ^ a : ℕ) : ℤ) D := by
    have hc := (coprime_D_six_of_primitive hS hprim hS2).1.symm.pow_left a
    have hnat := Nat.isCoprime_iff_coprime.mpr hc
    have hD_cast : ((D.natAbs : ℕ) : ℤ) = D := Int.natAbs_of_nonneg hDpos.le
    rwa [hD_cast] at hnat
  have h2a_x : ((2 ^ a : ℕ) : ℤ) ∣ ((Tcomp^[s] n₀ : ℤ) - (Tcomp^[t] n₀ : ℤ)) :=
    hcop2.dvd_of_dvd_mul_left h2a_X
  have h2a_lt_max : (2 : ℝ) ^ a < max (Tcomp^[s] n₀ : ℝ) (Tcomp^[t] n₀ : ℝ) := by
    have habs : (2 ^ a : ℕ) ≤ ((Tcomp^[s] n₀ : ℤ) - (Tcomp^[t] n₀ : ℤ)).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hx_ne) (Int.ofNat_dvd_left.mp h2a_x)
    have h2a_r : (2 : ℝ) ^ a ≤ |(Tcomp^[s] n₀ : ℝ) - (Tcomp^[t] n₀ : ℝ)| := by
      have hcast : (((((Tcomp^[s] n₀ : ℤ) - (Tcomp^[t] n₀ : ℤ)).natAbs : ℕ) : ℤ) : ℝ) =
          |(Tcomp^[s] n₀ : ℝ) - (Tcomp^[t] n₀ : ℝ)| := by
        rw [Int.natCast_natAbs, Int.cast_abs]; push_cast; rfl
      rw [← hcast]; exact_mod_cast habs
    have hpos_s : (0 : ℝ) < (Tcomp^[s] n₀ : ℝ) := by exact_mod_cast hT_pos s
    have hpos_t : (0 : ℝ) < (Tcomp^[t] n₀ : ℝ) := by exact_mod_cast hT_pos t
    have habs_lt : |(Tcomp^[s] n₀ : ℝ) - (Tcomp^[t] n₀ : ℝ)| < max (Tcomp^[s] n₀ : ℝ) (Tcomp^[t] n₀ : ℝ) := by
      rw [abs_lt]
      constructor
      · linarith [le_max_right (Tcomp^[s] n₀ : ℝ) (Tcomp^[t] n₀ : ℝ)]
      · linarith [le_max_left (Tcomp^[s] n₀ : ℝ) (Tcomp^[t] n₀ : ℝ)]
    exact lt_of_le_of_lt h2a_r habs_lt
  have hmax_ub : max (Tcomp^[s] n₀ : ℝ) (Tcomp^[t] n₀ : ℝ) ≤
      (x_min : ℝ) * (2 : ℝ) ^ (max (H s) (H t) - H_min + lam) := by
    refine max_le ?_ ?_
    · exact le_trans (hC2 s hs) (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [le_max_left (H s) (H t)]))
        (Nat.cast_nonneg _))
    · exact le_trans (hC2 t ht) (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [le_max_right (H s) (H t)]))
        (Nat.cast_nonneg _))
  have h2a_final : (2 : ℝ) ^ a < ((K : ℝ) / (3 * Λ)) * (2 : ℝ) ^ (max (H s) (H t) - H_min + lam) :=
    lt_of_lt_of_le h2a_lt_max (le_trans hmax_ub (mul_le_mul_of_nonneg_right hR4.le (by positivity)))
  have hlog := Real.log_lt_log (by positivity) h2a_final
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num)] at hlog
  have hdiv := div_lt_div_of_pos_right hlog hlog2_pos
  rw [mul_div_cancel_right₀ _ hlog2_pos.ne', add_div, mul_div_cancel_right₀ _ hlog2_pos.ne'] at hdiv
  linarith

end Collatz.Wave295.ComplexityUniversalKummerAndCycleSeparation

#print axioms Collatz.Wave295.ComplexityUniversalKummerAndCycleSeparation.theorem_universal_ring_kummer_isomorphism
#print axioms Collatz.Wave295.ComplexityUniversalKummerAndCycleSeparation.theorem_kummer_comaximality_counterexample
#print axioms Collatz.Wave295.ComplexityUniversalKummerAndCycleSeparation.theorem_run_pair_and_two_run_window
#print axioms Collatz.Wave295.ComplexityUniversalKummerAndCycleSeparation.theorem_R_height_bounded_complexity
#print axioms Collatz.Wave295.ComplexityUniversalKummerAndCycleSeparation.theorem_R_prime_divergent_collatz_complexity_1816822
#print axioms Collatz.Wave295.ComplexityUniversalKummerAndCycleSeparation.theorem_S_rational_cycle_separation
#print axioms Collatz.Wave295.ComplexityUniversalKummerAndCycleSeparation.theorem_S2_criterion_E_and_barrier_R4_on_frozen_iter
