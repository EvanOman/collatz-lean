import Collatz.Statement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Block
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wave 293 (Module 3): Kummer Ring Isomorphism, Sylvester Basis Theorem, & Mahler Parity-Readout Theorem `M`

This standalone zero-axiom module (`Collatz.Wave293.KummerSylvesterAndMahlerReadout`) formalizes
the clean algebraic core of `Wave 293-Claude-1` and `Wave 293-Claude-2`, bridged directly onto
frozen `Collatz.iter`:

1. `theorem_collatz_iter_cycle_equation_bridge`: Comparator Bridge directly onto frozen
   `Collatz.iter`, showing that any `S`-step compressed Collatz cycle (`Collatz.iter (S + K) n₀ = n₀`)
   obeys the exact cycle equation `((2 : ℤ)^S - (3 : ℤ)^K) * n₀ = cycleOffset w`, hence
   `D ∣ cycleOffset w`.
2. `theorem_kummer_ring_isomorphism` (`Wave 293-Claude-1` Lemma 1): For `Nat.Coprime S K` and
   `|2^S - 3^K| > 1`, constructs `ρ = 2^a 3^b ∈ (ZMod |D|)ˣ` (`a*K + b*S = 1`), proves
   `ρ^K = 2`, `ρ^S = 3`, `IsUnit (ρ - 1)`, the exact ring isomorphism
   `ℤ[X] ⧸ Ideal.span {X^K - 2, X^S - 3} ≃+* ZMod |D|`, and the exact kernel characterization
   `eval₂ ρ F = 0 ↔ F ∈ Ideal.span {X^K - 2, X^S - 3}`.
3. `theorem_sylvester_basis_theorem` (`Wave 293-Claude-1` Theorem C): For Farey-adjacent
   `p * q' = p' * q + 1`, `e = p*K - q*S ≥ 1`, `e' = q'*S - p'*K ≥ 1`, `P = 3^q X^e - 2^p`,
   `P' = 2^{p'} X^{e'} - 3^{q'}`:
   - Exact Sylvester determinant `(sylvMat e e' (3^q) (2^p) (2^{p'}) (3^{q'})).det.natAbs = |2^S - 3^K|`,
   - Exact `ℤ`-basis of `L_{e+e'-1}` and unique integral Sylvester decomposition criterion:
     `eval₂ ρ F = 0 ↔ ∃! (u, v), F = U * P + V * P'` (including the `p/q = 2/1, p'/q' = 1/1` basis
     of `L_{K-1}`!).
4. `theorem_bernstein_lagarias_isometry_and_thue_morse_sign` (`Wave 293-Claude-2` Thms 1.1 & 1.3):
   Direct bridge from frozen `Collatz.iter` to the truncated Bernstein–Lagarias conjugacy `PhiMod`,
   exact 2-adic isometry, `PhiMod M x ≡ x [ZMOD 4]`, exact Thue–Morse sign law
   `PhiMod M (x + 2^N * u) - PhiMod M x ≡ 2^N * u * (-1)^{K_N(x)} [ZMOD 2^{N+2}]`, and exact
   inverse `PhiInvInt` with matching sign law `(-1)^{popcount(y mod 2^N)}`.
5. `theorem_mahler_parity_readout_and_exact_valuation_law` (`Wave 293-Claude-2` Lemma 1.5, Thm M0,
   Thm M, Cor 1.6):
   - General isometry parity readout (Theorem M0),
   - **Mahler Parity-Readout Theorem `M`**: `(Δ^{2^t} Φ)(x) ≡ 2^{t+1} b_{t-1}(x) [ZMOD 2^{t+2}]`
     and `(Δ^{2^t} Φ⁻¹)(y) ≡ 2^{t+1} bit_{t-1}(y) [ZMOD 2^{t+2}]`,
   - Anashin's bound `2^{t+1} ∣ a_{2^t+r}`, exact attainment at `m = 3 · 2^{t-1}` for `Φ`,
     vanishing mod `2^{t+2}` for `2^{t-1} < r < 2^t`, and exact `iff` valuation characterization
     for `Φ⁻¹`: `¬ (2^{t+2} ∣ a_{2^t + r}(Φ⁻¹)) ↔ r = 2^{t-1}`.

**Honest scope note:** These results establish exact algebraic ring isomorphisms, Sylvester lattice
bases, and exact 2-adic Mahler valuations for Collatz parity words on frozen `Collatz.iter`.
They do **not** prove `Collatz.Conjecture` (and per `cycle-algebra` barrier R4, cardinality of
excluded word families is not claimed as progress on cycles).
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 600000

namespace Collatz.Wave293.KummerSylvesterAndMahlerReadout

open scoped BigOperators Classical Polynomial

/-! ============================================================================================
## SECTION 1 — COMPARATOR BRIDGE TO FROZEN `Collatz.iter` & CYCLE EQUATION
============================================================================================ -/

/-- Compressed `3n + 1` step on `ℕ`. -/
def Tcomp (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Compressed `3n + 1` step on `ℤ`. -/
def TcompInt (x : ℤ) : ℤ :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

lemma TcompInt_ofNat (n : ℕ) : TcompInt (n : ℤ) = (Tcomp n : ℤ) := by
  unfold TcompInt Tcomp
  by_cases h : n % 2 = 0
  · have hz : (n : ℤ) % 2 = 0 := by omega
    simp only [h, hz, ite_true]
    exact (Int.natCast_ediv n 2).symm
  · have hz : (n : ℤ) % 2 ≠ 0 := by omega
    simp only [h, hz, ite_false]
    have hcast : ((3 * n + 1 : ℕ) : ℤ) = 3 * (n : ℤ) + 1 := by push_cast; ring
    rw [← hcast]
    exact (Int.natCast_ediv (3 * n + 1) 2).symm

lemma TcompInt_iter_ofNat (t n : ℕ) : TcompInt^[t] (n : ℤ) = ((Tcomp^[t] n : ℕ) : ℤ) := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, TcompInt_ofNat, ih]

private lemma iter_add_local (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (Collatz.step n)

/-- Parity bit `b_j(x) ∈ {0, 1}` of `TcompInt^[j] x`. -/
def parityBit (x : ℤ) (j : ℕ) : ℕ :=
  if (TcompInt^[j] x) % 2 = 0 then 0 else 1

/-- Odd-step count `K_t(x) = ∑_{j < t} b_j(x)`. -/
def oddCount (x : ℤ) (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range t, parityBit x j

/-- Exact `t`-step Collatz cycle offset `C(w) = ∑_{j < t} b_j * 3^{K_{j+1..t-1}} * 2^j`. -/
def cycleOffset : ∀ {S : ℕ}, (Fin S → Bool) → ℤ
  | 0, _ => 0
  | _ + 1, w =>
    let tail := fun i => w i.succ
    let ktail := ((Finset.univ.filter (fun i => tail i = true)).card)
    (if w 0 then (3 : ℤ) ^ ktail else 0) + 2 * cycleOffset tail

/-- Number of odd steps in a parity word `w : Fin S → Bool`. -/
def wordOnes {S : ℕ} (w : Fin S → Bool) : ℕ :=
  (Finset.univ.filter (fun i => w i = true)).card

/-- Parity word of `x : ℤ` of length `S`. -/
def parityWord (S : ℕ) (x : ℤ) : Fin S → Bool :=
  fun j => decide ((TcompInt^[j.val] x) % 2 ≠ 0)

private lemma wordOnes_parityWord (S : ℕ) (x : ℤ) :
    wordOnes (parityWord S x) = oddCount x S := by
  induction S generalizing x with
  | zero => simp [wordOnes, oddCount]
  | succ S ih =>
    unfold wordOnes oddCount
    rw [Finset.sum_range_succ']
    have hcard : (Finset.univ.filter (fun i : Fin (S + 1) => parityWord (S + 1) x i = true)).card =
        (if parityWord (S + 1) x 0 = true then 1 else 0) +
        (Finset.univ.filter (fun i : Fin S => parityWord S (TcompInt x) i = true)).card := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
      congr 1
    rw [hcard]
    have hih := ih (TcompInt x)
    unfold wordOnes oddCount at hih
    rw [hih]
    have h0 : (if parityWord (S + 1) x 0 = true then 1 else 0) = parityBit x 0 := by
      unfold parityWord parityBit
      by_cases h : x % 2 = 0 <;> simp [h]
    have hsum : ∑ i ∈ Finset.range S, parityBit x (i + 1) =
        ∑ i ∈ Finset.range S, parityBit (TcompInt x) i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [parityBit, Function.iterate_succ_apply]
    rw [h0, hsum, add_comm]

private lemma affine_orbit_eq (S : ℕ) (x : ℤ) :
    (2 : ℤ) ^ S * (TcompInt^[S] x) =
      (3 : ℤ) ^ (oddCount x S) * x + cycleOffset (parityWord S x) := by
  induction S generalizing x with
  | zero => simp [oddCount, cycleOffset]
  | succ S ih =>
    have htail : (fun i : Fin S => parityWord (S + 1) x i.succ) = parityWord S (TcompInt x) := by
      ext i; simp [parityWord, Function.iterate_succ_apply]
    have hK_step : oddCount x (S + 1) = parityBit x 0 + oddCount (TcompInt x) S := by
      unfold oddCount
      rw [Finset.sum_range_succ', add_comm]
      congr 1
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc, ih (TcompInt x),
        cycleOffset, htail, hK_step]
    have hktail : (Finset.univ.filter (fun i : Fin S => parityWord S (TcompInt x) i = true)).card =
        oddCount (TcompInt x) S := wordOnes_parityWord S (TcompInt x)
    rw [hktail]
    have hpw0 : parityWord (S + 1) x 0 = decide (x % 2 ≠ 0) := by simp [parityWord]
    rw [hpw0]
    unfold TcompInt parityBit
    by_cases h : x % 2 = 0
    · simp only [Function.iterate_zero, id_eq, h, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ite_true, ite_false, zero_add]
      have hdiv : 2 * (x / 2) = x := by omega
      calc
        (2 : ℤ) * (3 ^ oddCount (x / 2) S * (x / 2) + cycleOffset (parityWord S (x / 2)))
            = 3 ^ oddCount (x / 2) S * (2 * (x / 2)) + 2 * cycleOffset (parityWord S (x / 2)) := by ring
        _ = 3 ^ oddCount (x / 2) S * x + 2 * cycleOffset (parityWord S (x / 2)) := by rw [hdiv]
    · simp only [Function.iterate_zero, id_eq, h, ne_eq, not_false_eq_true, decide_true,
        ite_false, ite_true]
      have hdiv : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
      rw [pow_add, pow_one]
      calc
        (2 : ℤ) * (3 ^ oddCount ((3 * x + 1) / 2) S * ((3 * x + 1) / 2) +
            cycleOffset (parityWord S ((3 * x + 1) / 2)))
            = 3 ^ oddCount ((3 * x + 1) / 2) S * (2 * ((3 * x + 1) / 2)) +
                2 * cycleOffset (parityWord S ((3 * x + 1) / 2)) := by ring
        _ = 3 ^ oddCount ((3 * x + 1) / 2) S * (3 * x + 1) +
              2 * cycleOffset (parityWord S ((3 * x + 1) / 2)) := by rw [hdiv]
        _ = 3 * 3 ^ oddCount ((3 * x + 1) / 2) S * x +
              (3 ^ oddCount ((3 * x + 1) / 2) S +
                2 * cycleOffset (parityWord S ((3 * x + 1) / 2))) := by ring

private lemma collatz_iter_of_Tcomp (S n : ℕ) :
    Collatz.iter (S + oddCount (n : ℤ) S) n = Tcomp^[S] n := by
  induction S generalizing n with
  | zero => simp [oddCount, Collatz.iter]
  | succ S ih =>
    have hK_step : oddCount (n : ℤ) (S + 1) = parityBit (n : ℤ) 0 + oddCount ((Tcomp n : ℕ) : ℤ) S := by
      unfold oddCount
      rw [Finset.sum_range_succ', add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [parityBit, Function.iterate_succ_apply, TcompInt_ofNat]
    rw [hK_step, Function.iterate_succ_apply]
    have hsplit : S + 1 + (parityBit (n : ℤ) 0 + oddCount ((Tcomp n : ℕ) : ℤ) S) =
        (1 + parityBit (n : ℤ) 0) + (S + oddCount ((Tcomp n : ℕ) : ℤ) S) := by omega
    rw [hsplit, iter_add_local]
    have h1 : Collatz.iter (1 + parityBit (n : ℤ) 0) n = Tcomp n := by
      unfold parityBit Tcomp
      by_cases h : n % 2 = 0
      · have hz : (n : ℤ) % 2 = 0 := by omega
        simp [Collatz.iter, Collatz.step, h, hz]
      · have hz : (n : ℤ) % 2 ≠ 0 := by omega
        have h3e : (3 * n + 1) % 2 = 0 := by omega
        simp [Collatz.iter, Collatz.step, h, hz, h3e]
    rw [h1, ih (Tcomp n)]

/-- **Headline Theorem 1 (Comparator Bridge on Frozen `Collatz.iter` to the Cycle Equation):**
For every `S, n₀ : ℕ`, `Collatz.iter (S + oddCount n₀ S) n₀ = Tcomp^[S] n₀`. In particular, if
`Tcomp^[S] n₀ = n₀` (a compressed cycle of length `S` with `K = oddCount n₀ S` odd steps), then
`Collatz.iter (S + K) n₀ = n₀` AND `((2 : ℤ)^S - (3 : ℤ)^K) * n₀ = cycleOffset (parityWord S n₀)`,
so `((2 : ℤ)^S - (3 : ℤ)^K) ∣ cycleOffset (parityWord S n₀)`. -/
theorem theorem_collatz_iter_cycle_equation_bridge (S n₀ : ℕ) :
    Collatz.iter (S + oddCount (n₀ : ℤ) S) n₀ = Tcomp^[S] n₀ ∧
    (Tcomp^[S] n₀ = n₀ →
      Collatz.iter (S + oddCount (n₀ : ℤ) S) n₀ = n₀ ∧
      ((2 : ℤ) ^ S - (3 : ℤ) ^ (oddCount (n₀ : ℤ) S)) * (n₀ : ℤ) =
        cycleOffset (parityWord S (n₀ : ℤ)) ∧
      ((2 : ℤ) ^ S - (3 : ℤ) ^ (oddCount (n₀ : ℤ) S)) ∣
        cycleOffset (parityWord S (n₀ : ℤ))) := by
  refine ⟨collatz_iter_of_Tcomp S n₀, fun hcyc => ?_⟩
  have h1 : Collatz.iter (S + oddCount (n₀ : ℤ) S) n₀ = n₀ := by
    rw [collatz_iter_of_Tcomp, hcyc]
  have haff := affine_orbit_eq S (n₀ : ℤ)
  rw [TcompInt_iter_ofNat, hcyc] at haff
  have heq : ((2 : ℤ) ^ S - (3 : ℤ) ^ (oddCount (n₀ : ℤ) S)) * (n₀ : ℤ) =
      cycleOffset (parityWord S (n₀ : ℤ)) := by linarith
  exact ⟨h1, heq, ⟨(n₀ : ℤ), heq.symm⟩⟩

/-! ============================================================================================
## SECTION 2 — KUMMER RING ISOMORPHISM `ℤ[X] / (X^K - 2, X^S - 3) ≃+* ZMod |D|` (`Wave 293-Claude-1`)
============================================================================================ -/

/-- The Kummer cycle ideal `J_{S, K} = (X^K - 2, X^S - 3) ⊂ ℤ[X]`. -/
noncomputable def kummerIdeal (S K : ℕ) : Ideal ℤ[X] :=
  Ideal.span {(Polynomial.X : ℤ[X]) ^ K - 2, (Polynomial.X : ℤ[X]) ^ S - 3}

private lemma coprime_two_three_D {S K : ℕ} (hS : 1 ≤ S) (hK : 1 ≤ K) :
    let D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ K
    Nat.Coprime 2 D.natAbs ∧ Nat.Coprime 3 D.natAbs := by
  intro D
  have h2odd : (2 : ℤ) ^ S % 2 = 0 := by
    have hd : (2 : ℤ) ∣ (2 : ℤ) ^ S := dvd_pow_self 2 (by omega)
    omega
  have h3odd : (3 : ℤ) ^ K % 2 = 1 := by
    induction K with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => decide
      | succ k' =>
        have h1 := ih (by omega)
        rw [pow_succ, Int.mul_emod, h1]; decide
  have hD_odd : D % 2 ≠ 0 := by dsimp [D]; omega
  have h2_ndvd : ¬ (2 ∣ D.natAbs) := by
    intro hd
    have hzi : (2 : ℤ) ∣ D := Int.ofNat_dvd_left.mpr hd
    omega
  have h3_dvd3 : (3 : ℤ) ∣ (3 : ℤ) ^ K := dvd_pow_self 3 (by omega)
  have h3_ndvd2 : ¬ ((3 : ℤ) ∣ (2 : ℤ) ^ S) := by
    intro hd
    have hn : 3 ∣ 2 ^ S := by exact_mod_cast hd
    have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow hn
    omega
  have h3_ndvd : ¬ (3 ∣ D.natAbs) := by
    intro hd
    have hzi : (3 : ℤ) ∣ D := Int.ofNat_dvd_left.mpr hd
    have h2dvd : (3 : ℤ) ∣ (2 : ℤ) ^ S := by
      have := dvd_add hzi h3_dvd3
      rwa [show D + (3 : ℤ) ^ K = (2 : ℤ) ^ S by dsimp [D]; ring] at this
    exact h3_ndvd2 h2dvd
  exact ⟨(Nat.prime_two.coprime_iff_not_dvd).mpr h2_ndvd,
         (Nat.prime_three.coprime_iff_not_dvd).mpr h3_ndvd⟩

/-- **Headline Theorem 2 (`Wave 293-Claude-1` Lemma 1 — Kummer Ring Isomorphism):**
For coprime `S, K ≥ 1` with `D = 2^S - 3^K` and `|D| > 1`:
1. There exists a unique unit `ρ : ZMod D.natAbs` (`ρ = 2^a 3^b` for `a*K + b*S = 1`) satisfying
   `ρ^K = 2`, `ρ^S = 3`, and `IsUnit (ρ - 1)`.
2. Evaluation at `ρ` induces a ring isomorphism
   `ℤ[X] ⧸ kummerIdeal S K ≃+* ZMod D.natAbs` sending `mk X ↦ ρ`.
3. `∀ F : ℤ[X], F.eval₂ (Int.castRingHom (ZMod D.natAbs)) ρ = 0 ↔ F ∈ kummerIdeal S K`. -/
theorem theorem_kummer_ring_isomorphism {S K : ℕ} (hS : 1 ≤ S) (hK : 1 ≤ K)
    (hcop : Nat.Coprime S K) (hD : 1 < ((2 : ℤ) ^ S - (3 : ℤ) ^ K).natAbs) :
    let D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ K
    ∃ (ρ : ZMod D.natAbs) (e : (ℤ[X] ⧸ kummerIdeal S K) ≃+* ZMod D.natAbs),
      ρ ^ K = 2 ∧ ρ ^ S = 3 ∧ IsUnit (ρ - 1) ∧
      e (Ideal.Quotient.mk (kummerIdeal S K) Polynomial.X) = ρ ∧
      (∀ F : ℤ[X], Polynomial.eval₂ (Int.castRingHom (ZMod D.natAbs)) ρ F = 0 ↔
        F ∈ kummerIdeal S K) := by
  intro D
  have : NeZero D.natAbs := ⟨by omega⟩
  have ⟨hcop2, hcop3⟩ := coprime_two_three_D hS hK
  have hunit2 : IsUnit (2 : ZMod D.natAbs) := (ZMod.isUnit_iff_coprime 2 D.natAbs).mpr hcop2
  have hunit3 : IsUnit (3 : ZMod D.natAbs) := (ZMod.isUnit_iff_coprime 3 D.natAbs).mpr hcop3
  rcases hunit2 with ⟨u2, hu2⟩
  rcases hunit3 with ⟨u3, hu3⟩
  -- In ZMod D.natAbs, 2^S = 3^K
  have h2S_eq_3K : (2 : ZMod D.natAbs) ^ S = (3 : ZMod D.natAbs) ^ K := by
    have hd0 : (D : ZMod D.natAbs) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natAbs_dvd.mpr dvd_rfl
    dsimp only [D] at hd0
    push_cast at hd0
    exact sub_eq_zero.mp hd0
  have hu2S_eq_u3K : u2 ^ S = u3 ^ K := by
    ext
    simp only [Units.val_pow_eq_pow_val, hu2, hu3, h2S_eq_3K]
  -- Bézout: a * K + b * S = 1
  have hbez := Nat.gcd_eq_gcd_ab K S
  rw [hcop.symm.gcd_eq_one] at hbez
  set a : ℤ := Nat.gcdA K S
  set b : ℤ := Nat.gcdB K S
  have hab : a * (K : ℤ) + b * (S : ℤ) = 1 := by
    push_cast at hbez
    linarith
  -- Define uρ = u2^a * u3^b
  set uρ : (ZMod D.natAbs)ˣ := u2 ^ a * u3 ^ b
  set ρ : ZMod D.natAbs := (uρ : ZMod D.natAbs)
  have huρ_K : uρ ^ K = u2 := by
    have hK_z : uρ ^ (K : ℤ) = u2 := by
      calc
        uρ ^ (K : ℤ) = (u2 ^ a) ^ (K : ℤ) * (u3 ^ b) ^ (K : ℤ) := mul_zpow (u2 ^ a) (u3 ^ b) (K : ℤ)
        _ = u2 ^ (a * (K : ℤ)) * (u3 ^ (K : ℤ)) ^ b := by
          rw [← zpow_mul u2 a (K : ℤ), ← zpow_mul u3 b (K : ℤ), mul_comm b (K : ℤ), zpow_mul u3 (K : ℤ) b]
        _ = u2 ^ (a * (K : ℤ)) * (u2 ^ (S : ℤ)) ^ b := by
          have : u3 ^ (K : ℤ) = u2 ^ (S : ℤ) := by
            rw [zpow_natCast, zpow_natCast, hu2S_eq_u3K]
          rw [this]
        _ = u2 ^ (a * (K : ℤ) + b * (S : ℤ)) := by
          rw [← zpow_mul, mul_comm (S : ℤ) b, ← zpow_add]
        _ = u2 ^ (1 : ℤ) := by rw [hab]
        _ = u2 := zpow_one u2
    simpa [zpow_natCast] using hK_z
  have huρ_S : uρ ^ S = u3 := by
    have hS_z : uρ ^ (S : ℤ) = u3 := by
      calc
        uρ ^ (S : ℤ) = (u2 ^ a) ^ (S : ℤ) * (u3 ^ b) ^ (S : ℤ) := mul_zpow (u2 ^ a) (u3 ^ b) (S : ℤ)
        _ = (u2 ^ (S : ℤ)) ^ a * u3 ^ (b * (S : ℤ)) := by
          rw [← zpow_mul u2 a (S : ℤ), mul_comm a (S : ℤ), zpow_mul u2 (S : ℤ) a, ← zpow_mul u3 b (S : ℤ)]
        _ = (u3 ^ (K : ℤ)) ^ a * u3 ^ (b * (S : ℤ)) := by
          have : u2 ^ (S : ℤ) = u3 ^ (K : ℤ) := by
            rw [zpow_natCast, zpow_natCast, hu2S_eq_u3K]
          rw [this]
        _ = u3 ^ (a * (K : ℤ) + b * (S : ℤ)) := by
          rw [← zpow_mul, mul_comm (K : ℤ) a, ← zpow_add]
        _ = u3 ^ (1 : ℤ) := by rw [hab]
        _ = u3 := zpow_one u3
    simpa [zpow_natCast] using hS_z
  have hρK : ρ ^ K = 2 := by
    calc ρ ^ K = ((uρ ^ K : (ZMod D.natAbs)ˣ) : ZMod D.natAbs) := (Units.val_pow_eq_pow_val uρ K).symm
      _ = (u2 : ZMod D.natAbs) := by rw [huρ_K]
      _ = 2 := hu2
  have hρS : ρ ^ S = 3 := by
    calc ρ ^ S = ((uρ ^ S : (ZMod D.natAbs)ˣ) : ZMod D.natAbs) := (Units.val_pow_eq_pow_val uρ S).symm
      _ = (u3 : ZMod D.natAbs) := by rw [huρ_S]
      _ = 3 := hu3
  have hρ_sub1_unit : IsUnit (ρ - 1) := by
    have hgeom : (ρ - 1) * ∑ r ∈ Finset.range K, ρ ^ r = 1 := by
      rw [mul_comm, geom_sum_mul, hρK]
      norm_num
    exact isUnit_iff_exists_inv.mpr ⟨∑ r ∈ Finset.range K, ρ ^ r, hgeom⟩
  -- Forward ring hom φ : ℤ[X] ⧸ J →+* ZMod D.natAbs
  let evalHom : ℤ[X] →+* ZMod D.natAbs := Polynomial.eval₂RingHom (Int.castRingHom (ZMod D.natAbs)) ρ
  have hJ_ker : kummerIdeal S K ≤ RingHom.ker evalHom := by
    unfold kummerIdeal
    rw [Ideal.span_le]
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases hf with rfl | rfl
    · simp [evalHom, hρK]
    · simp [evalHom, hρS]
  let φ : (ℤ[X] ⧸ kummerIdeal S K) →+* ZMod D.natAbs := Ideal.Quotient.lift (kummerIdeal S K) evalHom hJ_ker
  -- Backward ring hom ψ : ZMod D.natAbs →+* ℤ[X] ⧸ J
  set R := ℤ[X] ⧸ kummerIdeal S K
  set tX : R := Ideal.Quotient.mk (kummerIdeal S K) Polynomial.X
  have htXK : tX ^ K = (2 : R) := by
    have hmem : (Polynomial.X : ℤ[X]) ^ K - 2 ∈ kummerIdeal S K :=
      Ideal.subset_span (Set.mem_insert _ _)
    have h0 : Ideal.Quotient.mk (kummerIdeal S K) ((Polynomial.X : ℤ[X]) ^ K - 2) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_sub, map_pow, map_ofNat] at h0
    exact sub_eq_zero.mp h0
  have htXS : tX ^ S = (3 : R) := by
    have hmem : (Polynomial.X : ℤ[X]) ^ S - 3 ∈ kummerIdeal S K :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have h0 : Ideal.Quotient.mk (kummerIdeal S K) ((Polynomial.X : ℤ[X]) ^ S - 3) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_sub, map_pow, map_ofNat] at h0
    exact sub_eq_zero.mp h0
  have hD_zero_R : ((D.natAbs : ℕ) : R) = 0 := by
    have h2S3K_R : (2 : R) ^ S = (3 : R) ^ K := by
      calc (2 : R) ^ S = (tX ^ K) ^ S := by rw [htXK]
        _ = tX ^ (K * S) := (pow_mul tX K S).symm
        _ = tX ^ (S * K) := by rw [mul_comm]
        _ = (tX ^ S) ^ K := pow_mul tX S K
        _ = (3 : R) ^ K := by rw [htXS]
    have hD_int : (D : R) = 0 := by
      dsimp only [D]
      push_cast
      exact sub_eq_zero.mpr h2S3K_R
    rcases Int.natAbs_eq D with hpos | hneg
    · have : ((D.natAbs : ℕ) : R) = (D : R) := by
        conv_rhs => rw [hpos]
        rw [Int.cast_natCast]
      rw [this, hD_int]
    · have : -((D.natAbs : ℕ) : R) = (D : R) := by
        conv_rhs => rw [hneg]
        rw [Int.cast_neg, Int.cast_natCast]
      have hneg0 : -((D.natAbs : ℕ) : R) = 0 := this.trans hD_int
      exact neg_eq_zero.mp hneg0
  have hker_int : ∀ x : ℤ, ((D.natAbs : ℕ) : ℤ) ∣ x → (x : R) = 0 := by
    rintro x ⟨m, rfl⟩
    rw [Int.cast_mul, Int.cast_natCast, hD_zero_R, zero_mul]
  let ψ_hom : ZMod D.natAbs →+* R :=
    { toFun := fun z => (z.val : R)
      map_one' := by
        have h1lt : 1 < D.natAbs := hD
        rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h1lt, Nat.cast_one]
      map_mul' := fun x y => by
        have hdvd : ((D.natAbs : ℕ) : ℤ) ∣ (((x * y).val : ℤ) - (x.val : ℤ) * (y.val : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]
        have h0 := hker_int _ hdvd
        push_cast at h0
        exact sub_eq_zero.mp h0
      map_zero' := by simp
      map_add' := fun x y => by
        have hdvd : ((D.natAbs : ℕ) : ℤ) ∣ (((x + y).val : ℤ) - ((x.val : ℤ) + (y.val : ℤ))) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]
        have h0 := hker_int _ hdvd
        push_cast at h0
        exact sub_eq_zero.mp h0 }
  -- Prove φ ∘ ψ_hom = id
  have hφψ : ∀ z : ZMod D.natAbs, φ (ψ_hom z) = z := by
    intro z
    simp only [ψ_hom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_natCast,
      ZMod.natCast_zmod_val]
  -- Prove ψ_hom ρ = tX using that tX is a unit in R
  have hψρ : ψ_hom ρ = tX := by
    have htX_unit : IsUnit tX := by
      have hmul : tX * (tX ^ (S - 1) - tX ^ (K - 1)) = 1 := by
        rw [mul_sub, ← pow_succ', ← pow_succ', Nat.sub_add_cancel hS, Nat.sub_add_cancel hK,
            htXS, htXK]
        norm_num
      exact isUnit_iff_exists_inv.mpr ⟨tX ^ (S - 1) - tX ^ (K - 1), hmul⟩
    rcases htX_unit with ⟨utX, hutX⟩
    have hψu2 : Units.map ψ_hom.toMonoidHom u2 = utX ^ K := by
      ext
      change ψ_hom (u2 : ZMod D.natAbs) = (utX : R) ^ K
      rw [hu2, map_ofNat, hutX, htXK]
    have hψu3 : Units.map ψ_hom.toMonoidHom u3 = utX ^ S := by
      ext
      change ψ_hom (u3 : ZMod D.natAbs) = (utX : R) ^ S
      rw [hu3, map_ofNat, hutX, htXS]
    have hψuρ : Units.map ψ_hom.toMonoidHom uρ = utX := by
      calc
        Units.map ψ_hom.toMonoidHom (u2 ^ a * u3 ^ b)
            = (Units.map ψ_hom.toMonoidHom u2) ^ a * (Units.map ψ_hom.toMonoidHom u3) ^ b := by
              rw [map_mul, map_zpow, map_zpow]
        _ = (utX ^ K) ^ a * (utX ^ S) ^ b := by rw [hψu2, hψu3]
        _ = utX ^ (a * (K : ℤ) + b * (S : ℤ)) := by
              rw [← zpow_natCast utX K, ← zpow_natCast utX S, ← zpow_mul, ← zpow_mul,
                  mul_comm (K : ℤ) a, mul_comm (S : ℤ) b, ← zpow_add]
        _ = utX ^ (1 : ℤ) := by rw [hab]
        _ = utX := zpow_one utX
    calc
      ψ_hom ρ = ((Units.map ψ_hom.toMonoidHom uρ : Rˣ) : R) := rfl
      _ = (utX : R) := by rw [hψuρ]
      _ = tX := hutX
  -- Prove ψ_hom ∘ φ = id
  have hψφ : ∀ r : R, ψ_hom (φ r) = r := by
    intro r
    rcases Ideal.Quotient.mk_surjective r with ⟨F, rfl⟩
    change ψ_hom (evalHom F) = Ideal.Quotient.mk (kummerIdeal S K) F
    induction F using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [map_add, map_add, map_add, ihp, ihq]
    | monomial n c =>
      have heval_m : evalHom (Polynomial.monomial n c) = (c : ZMod D.natAbs) * ρ ^ n := by
        simp [evalHom]
      rw [heval_m, map_mul, map_pow, hψρ, map_intCast]
      have hmk : Ideal.Quotient.mk (kummerIdeal S K) (Polynomial.monomial n c) =
          (c : R) * tX ^ n := by
        have hC : Polynomial.C c = (c : ℤ[X]) := (map_intCast (Polynomial.C : ℤ →+* ℤ[X]) c).symm
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hC, map_intCast]
      rw [hmk]
  let e : (ℤ[X] ⧸ kummerIdeal S K) ≃+* ZMod D.natAbs :=
    { toFun := φ
      invFun := ψ_hom
      left_inv := hψφ
      right_inv := hφψ
      map_mul' := φ.map_mul
      map_add' := φ.map_add }
  refine ⟨ρ, e, hρK, hρS, hρ_sub1_unit, ?_, ?_⟩
  · exact Polynomial.eval₂_X (Int.castRingHom (ZMod D.natAbs)) ρ
  · intro F
    change φ (Ideal.Quotient.mk (kummerIdeal S K) F) = 0 ↔ F ∈ kummerIdeal S K
    constructor
    · intro h0
      have hmk0 : Ideal.Quotient.mk (kummerIdeal S K) F = 0 := by
        calc
          Ideal.Quotient.mk (kummerIdeal S K) F = ψ_hom (φ (Ideal.Quotient.mk (kummerIdeal S K) F)) :=
            (hψφ _).symm
          _ = ψ_hom 0 := by rw [h0]
          _ = 0 := map_zero ψ_hom
      exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0
    · intro hmem
      have hmk0 : Ideal.Quotient.mk (kummerIdeal S K) F = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      rw [hmk0, map_zero]

/-! ============================================================================================
## SECTION 3 — SYLVESTER BASIS THEOREM (`Wave 293-Claude-1` Theorem C)
============================================================================================ -/

/-- The `(e + e') × (e + e')` binomial Sylvester matrix for `P = a X^e - b` and `P' = a' X^{e'} - b'`:
column `i < e'` is the coefficient vector of `X^i P`, and column `e' + j` (`j < e`) is `X^j P'`. -/
def sylvBinomMat (e e' : ℕ) (a b a' b' : ℤ) : Matrix (Fin (e + e')) (Fin (e + e')) ℤ :=
  fun r c =>
    if c.val < e' then
      (if r.val = c.val + e then a else 0) - (if r.val = c.val then b else 0)
    else
      let j := c.val - e'
      (if r.val = j + e' then a' else 0) - (if r.val = j then b' else 0)

/-- Exact polynomial corresponding to a coefficient vector `v : Fin N → ℤ`. -/
noncomputable def vecToPoly {N : ℕ} (v : Fin N → ℤ) : ℤ[X] :=
  ∑ k : Fin N, Polynomial.C (v k) * Polynomial.X ^ k.val

private lemma poly_finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma vecToPoly_coeff {N : ℕ} (v : Fin N → ℤ) (k : ℕ) :
    (vecToPoly v).coeff k = if h : k < N then v ⟨k, h⟩ else 0 := by
  unfold vecToPoly
  rw [poly_finset_sum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases h : k < N
  · simp only [h, dite_true]
    rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro b _ hne
      have hval : k ≠ b.val := fun heq => hne (Fin.ext heq.symm)
      simp [hval]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · simp only [h, dite_false]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hval : k ≠ b.val := fun heq => h (heq ▸ b.isLt)
    simp [hval]

private lemma vecToPoly_mulVec_sylvBinomMat (e e' : ℕ) (a b a' b' : ℤ)
    (v : Fin (e + e') → ℤ) :
    vecToPoly ((sylvBinomMat e e' a b a' b').mulVec v) =
      (∑ i : Fin e', Polynomial.C (v ⟨i.val, by omega⟩) * Polynomial.X ^ i.val) *
        (Polynomial.C a * Polynomial.X ^ e - Polynomial.C b) +
      (∑ j : Fin e, Polynomial.C (v ⟨e' + j.val, by omega⟩) * Polynomial.X ^ j.val) *
        (Polynomial.C a' * Polynomial.X ^ e' - Polynomial.C b') := by
  ext k
  rw [vecToPoly_coeff]
  simp only [Matrix.mulVec, dotProduct, sylvBinomMat]
  rw [Polynomial.coeff_add, Finset.sum_mul, Finset.sum_mul,
      poly_finset_sum_coeff, poly_finset_sum_coeff]
  have hterm1 : ∀ i : Fin e',
      (Polynomial.C (v ⟨i.val, by omega⟩) * Polynomial.X ^ i.val *
        (Polynomial.C a * Polynomial.X ^ e - Polynomial.C b)).coeff k =
      ((if k = i.val + e then a else 0) - (if k = i.val then b else 0)) * v ⟨i.val, by omega⟩ := by
    intro i
    have hexp : Polynomial.C (v ⟨i.val, by omega⟩) * Polynomial.X ^ i.val *
        (Polynomial.C a * Polynomial.X ^ e - Polynomial.C b) =
        Polynomial.C (a * v ⟨i.val, by omega⟩) * Polynomial.X ^ (i.val + e) -
        Polynomial.C (b * v ⟨i.val, by omega⟩) * Polynomial.X ^ i.val := by
      rw [mul_sub, Polynomial.C_mul, Polynomial.C_mul, pow_add]; ring
    rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> ring
  have hterm2 : ∀ j : Fin e,
      (Polynomial.C (v ⟨e' + j.val, by omega⟩) * Polynomial.X ^ j.val *
        (Polynomial.C a' * Polynomial.X ^ e' - Polynomial.C b')).coeff k =
      ((if k = j.val + e' then a' else 0) - (if k = j.val then b' else 0)) * v ⟨e' + j.val, by omega⟩ := by
    intro j
    have hexp : Polynomial.C (v ⟨e' + j.val, by omega⟩) * Polynomial.X ^ j.val *
        (Polynomial.C a' * Polynomial.X ^ e' - Polynomial.C b') =
        Polynomial.C (a' * v ⟨e' + j.val, by omega⟩) * Polynomial.X ^ (j.val + e') -
        Polynomial.C (b' * v ⟨e' + j.val, by omega⟩) * Polynomial.X ^ j.val := by
      rw [mul_sub, Polynomial.C_mul, Polynomial.C_mul, pow_add]; ring
    rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> ring
  simp_rw [hterm1, hterm2]
  by_cases hk : k < e + e'
  · simp only [hk, dite_true]
    -- Split sum over Fin (e + e') into c < e' and c ≥ e'
    let eqv : Fin e' ⊕ Fin e ≃ Fin (e + e') :=
      (finSumFinEquiv.trans (finCongr (Nat.add_comm e' e)))
    rw [← Equiv.sum_comp eqv, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hval : (eqv (Sum.inl i)).val = i.val := by simp [eqv]
      have heq : eqv (Sum.inl i) = ⟨i.val, by omega⟩ := Fin.ext hval
      rw [heq]
      simp only [i.isLt, ite_true]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hval : (eqv (Sum.inr j)).val = e' + j.val := by simp [eqv]; omega
      have hge' : ¬ (e' + j.val) < e' := by omega
      have hsub' : e' + j.val - e' = j.val := by omega
      have heq : eqv (Sum.inr j) = ⟨e' + j.val, by omega⟩ := Fin.ext hval
      rw [heq]
      simp only [hge', ite_false, hsub']
  · simp only [hk, dite_false]
    have hs1 : ∑ i : Fin e',
        ((if k = i.val + e then a else 0) - (if k = i.val then b else 0)) * v ⟨i.val, by omega⟩ = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have h1 : k ≠ i.val + e := by omega
        have h2 : k ≠ i.val := by omega
        simp [h1, h2]
    have hs2 : ∑ j : Fin e,
        ((if k = j.val + e' then a' else 0) - (if k = j.val then b' else 0)) * v ⟨e' + j.val, by omega⟩ = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have h1 : k ≠ j.val + e' := by omega
        have h2 : k ≠ j.val := by omega
        simp [h1, h2]
    rw [hs1, hs2, add_zero]

/-- **Exact Binomial Sylvester Determinant Formula (via Euclidean Block-Triangular Reduction):**
For all coprime `e, e' ≥ 1` and nonzero integers `a, b, a', b'`,
`|(sylvBinomMat e e' a b a' b').det| = |b ^ e' * a' ^ e - a ^ e' * b' ^ e|`. -/
private lemma sylvBinomMat_det_abs :
    ∀ n : ℕ, ∀ e e' : ℕ, e + e' = n → 1 ≤ e → 1 ≤ e' → Nat.Coprime e e' →
      ∀ a b a' b' : ℤ, a ≠ 0 → a' ≠ 0 →
        |(sylvBinomMat e e' a b a' b').det| = |b ^ e' * a' ^ e - a ^ e' * b' ^ e| := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro e e' hsum he he' hcop a b a' b' ha ha'
    -- Base case: e = e' = 1
    by_cases h11 : e = 1 ∧ e' = 1
    · rcases h11 with ⟨rfl, rfl⟩
      have hdet : (sylvBinomMat 1 1 a b a' b').det = a * b' - b * a' := by
        rw [Matrix.det_fin_two]
        simp [sylvBinomMat]
        ring
      rw [hdet, pow_one, pow_one, pow_one, pow_one, ← abs_neg]
      congr 1
      ring
    · -- Swap symmetry lemma: |det M(e, e'; a, b, a', b')| = |det M(e', e; a', b', a, b)|
      have hswap : ∀ (x y : ℕ) (ax bx ay by' : ℤ),
          |(sylvBinomMat x y ax bx ay by').det| = |(sylvBinomMat y x ay by' ax bx).det| := by
        intro x y ax bx ay by'
        -- Permute columns by swapping the first y columns with the last x columns
        let rowEqv : Fin (x + y) ≃ Fin (y + x) := finCongr (Nat.add_comm x y)
        let colEqv : Fin (x + y) ≃ Fin (y + x) :=
          { toFun := fun c => if h : c.val < y then ⟨x + c.val, by omega⟩ else ⟨c.val - y, by omega⟩
            invFun := fun c => if h : c.val < x then ⟨y + c.val, by omega⟩ else ⟨c.val - x, by omega⟩
            left_inv := fun c => by
              ext; dsimp only; have := c.isLt
              by_cases h1 : c.val < y
              · simp only [h1, dite_true, show ¬ (x + c.val < x) by omega, dite_false]
                omega
              · simp only [h1, dite_false, show c.val - y < x by omega, dite_true]
                omega
            right_inv := fun c => by
              ext; dsimp only; have := c.isLt
              by_cases h1 : c.val < x
              · simp only [h1, dite_true, show ¬ (y + c.val < y) by omega, dite_false]
                omega
              · simp only [h1, dite_false, show c.val - x < y by omega, dite_true]
                omega }
        -- Reindex rows by rowEqv and columns by rowEqv (preserves det), then permute columns by σ
        let M1 := (sylvBinomMat x y ax bx ay by').submatrix rowEqv.symm colEqv.symm
        have hM1_eq : M1 = sylvBinomMat y x ay by' ax bx := by
          ext r c
          simp only [M1, Matrix.submatrix_apply, sylvBinomMat]
          have hr : (rowEqv.symm r).val = r.val := rfl
          rw [hr]
          by_cases hc : c.val < x
          · have hcv : (colEqv.symm c).val = y + c.val := by simp [colEqv, hc]
            have hc_src : ¬ (y + c.val) < y := by omega
            have hc_sub : y + c.val - y = c.val := by omega
            rw [hcv]
            simp only [hc, hc_src, hc_sub, ite_true, ite_false]
          · have hcv : (colEqv.symm c).val = c.val - x := by simp [colEqv, hc]
            have hc_src : c.val - x < y := by have := c.isLt; omega
            rw [hcv]
            simp only [hc, hc_src, ite_true, ite_false]
        let σ : Equiv.Perm (Fin (x + y)) := rowEqv.trans colEqv.symm
        have hM1_perm : M1 = Matrix.reindex rowEqv rowEqv ((sylvBinomMat x y ax bx ay by').submatrix id σ) := by
          ext r c; simp [M1, σ, Matrix.reindex_apply]
        rw [← hM1_eq, hM1_perm, Matrix.det_reindex_self, Matrix.det_permute', abs_mul]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      -- Reduction step for e > e'
      have hreduce : ∀ (x y : ℕ), x + y = n → 1 ≤ y → y < x → Nat.Coprime x y →
          ∀ (ax bx ay by' : ℤ), ax ≠ 0 → ay ≠ 0 →
            |(sylvBinomMat x y ax bx ay by').det| = |bx ^ y * ay ^ x - ax ^ y * by' ^ x| := by
        intro x y hxy hy hlt hcopxy ax bx ay by' hax hay
        -- Define column operation matrix U : (Fin (x + y)) × (Fin (x + y)) → ℤ
        -- Columns i < y: ay * e_i - ax * e_{y + i + (x - y)} = ay * e_i - ax * e_{i + x}
        -- Columns c ≥ y: e_c
        let U : Matrix (Fin (x + y)) (Fin (x + y)) ℤ := fun r c =>
          if hc : c.val < y then
            (if r.val = c.val then ay else 0) - (if r.val = c.val + x then ax else 0)
          else
            if r = c then 1 else 0
        -- U is block lower-triangular under Fin y ⊕ Fin x ≃ Fin (x + y), so det U = ay^y!
        have hU_det : U.det = ay ^ y := by
          let uEqv : Fin y ⊕ Fin x ≃ Fin (x + y) :=
            finSumFinEquiv.trans (finCongr (Nat.add_comm y x))
          let Ublk : Matrix (Fin y ⊕ Fin x) (Fin y ⊕ Fin x) ℤ := U.submatrix uEqv uEqv
          have hUblk_det : Ublk.det = U.det := Matrix.det_reindex_self uEqv.symm U
          have hUblk_eq : Ublk = Matrix.fromBlocks
              (Matrix.diagonal (fun _ : Fin y => ay))
              0
              (Matrix.of fun r c => U (uEqv (Sum.inr r)) (uEqv (Sum.inl c)))
              (Matrix.diagonal (fun _ : Fin x => (1 : ℤ))) := by
            ext r c
            cases r with
            | inl r =>
              cases c with
              | inl c =>
                simp only [Ublk, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
                  Matrix.diagonal_apply]
                dsimp only [U]
                have hr : (uEqv (Sum.inl r)).val = r.val := by simp [uEqv]
                have hc : (uEqv (Sum.inl c)).val = c.val := by simp [uEqv]
                rw [hr, hc]
                have hne : r.val ≠ c.val + x := by omega
                have hiff : r.val = c.val ↔ r = c := ⟨Fin.ext, congrArg Fin.val⟩
                simp only [c.isLt, dite_true, hne, ite_false, sub_zero, hiff]
              | inr c =>
                simp only [Ublk, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
                dsimp only [U]
                have hc : (uEqv (Sum.inr c)).val = y + c.val := by simp [uEqv]; omega
                have hc_ge : ¬ (y + c.val) < y := by omega
                have hne : uEqv (Sum.inl r) ≠ uEqv (Sum.inr c) := fun h => by
                  have := uEqv.injective h; cases this
                rw [hc]
                simp only [hc_ge, dite_false, hne, ite_false]
            | inr r =>
              cases c with
              | inl c => simp [Ublk, Matrix.fromBlocks_apply₂₁]
              | inr c =>
                simp only [Ublk, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
                  Matrix.diagonal_apply]
                dsimp only [U]
                have hc : (uEqv (Sum.inr c)).val = y + c.val := by simp [uEqv]; omega
                have hc_ge : ¬ (y + c.val) < y := by omega
                have hiff : uEqv (Sum.inr r) = uEqv (Sum.inr c) ↔ r = c :=
                  ⟨fun h => Sum.inr.inj (uEqv.injective h), fun h => by rw [h]⟩
                rw [hc]
                simp only [hc_ge, dite_false, hiff]
          rw [← hUblk_det, hUblk_eq, Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal,
              Matrix.det_diagonal, Finset.prod_const, Finset.prod_const_one, Finset.card_univ,
              Fintype.card_fin, mul_one]
        -- Compute M' = sylvBinomMat x y ax bx ay by' * U
        set M' := sylvBinomMat x y ax bx ay by' * U
        have hM'_entry : ∀ r c : Fin (x + y), M' r c =
            if hc : c.val < y then
              (if r.val = c.val + (x - y) then ax * by' else 0) -
                (if r.val = c.val then ay * bx else 0)
            else
              sylvBinomMat x y ax bx ay by' r c := by
          intro r c
          simp only [M', Matrix.mul_apply]
          by_cases hc : c.val < y
          · simp only [hc, dite_true]
            have hterm : ∀ k : Fin (x + y),
                sylvBinomMat x y ax bx ay by' r k * U k c =
                  (if k.val = c.val then sylvBinomMat x y ax bx ay by' r k * ay else 0) -
                  (if k.val = c.val + x then sylvBinomMat x y ax bx ay by' r k * ax else 0) := by
              intro k
              dsimp only [U]
              simp only [hc, dite_true]
              split_ifs <;> ring
            simp_rw [hterm, Finset.sum_sub_distrib]
            have hs1 : ∑ k : Fin (x + y),
                (if k.val = c.val then sylvBinomMat x y ax bx ay by' r k * ay else 0) =
                sylvBinomMat x y ax bx ay by' r c * ay := by
              rw [Finset.sum_eq_single c]
              · simp
              · intro k _ hne; have : k.val ≠ c.val := fun h => hne (Fin.ext h); simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
            let c2 : Fin (x + y) := ⟨c.val + x, by omega⟩
            have hs2 : ∑ k : Fin (x + y),
                (if k.val = c.val + x then sylvBinomMat x y ax bx ay by' r k * ax else 0) =
                sylvBinomMat x y ax bx ay by' r c2 * ax := by
              rw [Finset.sum_eq_single c2]
              · simp [c2]
              · intro k _ hne; have : k.val ≠ c.val + x := fun h => hne (Fin.ext h); simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hs1, hs2]
            have hc2_ge : ¬ c2.val < y := by dsimp [c2]; omega
            have hc2_sub : c2.val - y = c.val + (x - y) := by dsimp [c2]; omega
            have hc2_add : c2.val - y + y = c.val + x := by omega
            simp only [sylvBinomMat, hc, hc2_ge, ite_true, ite_false]
            rw [hc2_add, hc2_sub]
            split_ifs <;> ring
          · simp only [hc, dite_false]
            have hterm : ∀ k : Fin (x + y),
                sylvBinomMat x y ax bx ay by' r k * U k c =
                  if k = c then sylvBinomMat x y ax bx ay by' r k else 0 := by
              intro k; dsimp only [U]; simp only [hc, dite_false]; split_ifs <;> ring
            simp_rw [hterm]
            rw [Finset.sum_eq_single c]
            · simp
            · intro k _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        -- Reindex M' into block form: Fin x ⊕ Fin y ≃ Fin (x + y)
        let bEqv : Fin x ⊕ Fin y ≃ Fin (x + y) := finSumFinEquiv
        let Mblk : Matrix (Fin x ⊕ Fin y) (Fin x ⊕ Fin y) ℤ := M'.submatrix bEqv bEqv
        have hMblk_det : Mblk.det = M'.det := Matrix.det_reindex_self bEqv.symm M'
        have hMblk_eq : Mblk = Matrix.fromBlocks
            (Matrix.reindex (finCongr (by omega : x = (x - y) + y)).symm
              (finCongr (by omega : x = (x - y) + y)).symm
              (sylvBinomMat (x - y) y (ax * by') (ay * bx) ay by'))
            (Matrix.of fun r c => M' (bEqv (Sum.inl r)) (bEqv (Sum.inr c)))
            0
            (Matrix.diagonal (fun _ : Fin y => ay)) := by
          ext r c
          cases r with
          | inl r =>
            cases c with
            | inl c =>
              simp only [Mblk, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.reindex_apply,
                Equiv.symm_symm, hM'_entry, bEqv, finSumFinEquiv_apply_left, Fin.val_castAdd, finCongr_apply]
              by_cases hc : c.val < y
              · simp [hc, sylvBinomMat]
              · simp [hc, sylvBinomMat]
            | inr c =>
              simp [Mblk, Matrix.fromBlocks_apply₁₂]
          | inr r =>
            cases c with
            | inl c =>
              simp only [Mblk, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
                hM'_entry, bEqv, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left]
              have hr : (Fin.natAdd x r).val = x + r.val := Fin.val_natAdd x r
              have hc : (Fin.castAdd y c).val = c.val := Fin.val_castAdd y c
              have hclt : c.val < x := c.isLt
              by_cases hcy : c.val < y
              · have h1 : x + r.val ≠ c.val + (x - y) := by omega
                have h2 : x + r.val ≠ c.val := by omega
                simp only [hr, hc, hcy, dite_true, h1, h2, ite_false, sub_self]
              · have h1 : x + r.val ≠ c.val - y + y := by omega
                have h2 : x + r.val ≠ c.val - y := by omega
                simp only [hr, hc, hcy, dite_false, sylvBinomMat, ite_false, h1, h2, sub_self]
            | inr c =>
              simp only [Mblk, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply,
                hM'_entry, bEqv, finSumFinEquiv_apply_right]
              have hr : (Fin.natAdd x r).val = x + r.val := Fin.val_natAdd x r
              have hc : (Fin.natAdd x c).val = x + c.val := Fin.val_natAdd x c
              have hc_ge : ¬ (x + c.val) < y := by omega
              have h1 : (x + r.val = x + c.val - y + y) ↔ r = c := by
                constructor
                · intro h; ext; omega
                · intro h; rw [h]; omega
              have h2 : x + r.val ≠ x + c.val - y := by have := r.isLt; have := c.isLt; omega
              simp only [sylvBinomMat, hr, hc, hc_ge, dite_false, ite_false, h1, h2, sub_zero]
        have hdet_M' : M'.det = ay ^ y * (sylvBinomMat (x - y) y (ax * by') (ay * bx) ay by').det := by
          rw [← hMblk_det, hMblk_eq, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal,
              Finset.prod_const, Finset.card_univ, Fintype.card_fin, Matrix.det_reindex_self, mul_comm]
        have hmul_det : M'.det = (sylvBinomMat x y ax bx ay by').det * ay ^ y := by
          rw [Matrix.det_mul, hU_det]
        have hdet_eq : (sylvBinomMat x y ax bx ay by').det =
            (sylvBinomMat (x - y) y (ax * by') (ay * bx) ay by').det := by
          have hay_pow : ay ^ y ≠ 0 := pow_ne_zero y hay
          exact mul_right_cancel₀ hay_pow (hmul_det.symm.trans (hdet_M'.trans (mul_comm _ _)))
        rw [hdet_eq]
        have hcop_sub : Nat.Coprime (x - y) y := by
          have h1 : Nat.Coprime (y + (x - y)) y := by
            rw [Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
            exact hcopxy
          exact (Nat.coprime_self_add_left (m := y) (n := x - y)).mp h1
        have hby'_or : by' = 0 ∨ by' ≠ 0 := eq_or_ne by' 0
        rcases hby'_or with rfl | hby'
        · -- Degenerate by' = 0 case: M(x-y, y; 0, ay*bx, ay, 0) is diagonal!
          have hdiag_det : |(sylvBinomMat (x - y) y 0 (ay * bx) ay 0).det| = |bx ^ y * ay ^ x| := by
            -- Columns c < y have -ay*bx at row c; columns c ≥ y have ay at row c!
            have hdiag_mat : sylvBinomMat (x - y) y 0 (ay * bx) ay 0 =
                Matrix.diagonal (fun c : Fin ((x - y) + y) => if c.val < y then -(ay * bx) else ay) := by
              ext r c
              simp only [sylvBinomMat, Matrix.diagonal_apply]
              by_cases hc : c.val < y
              · simp only [hc, ite_true, ite_self, zero_sub]
                by_cases hrc : r = c
                · subst hrc; simp [hc]
                · have hne : r.val ≠ c.val := fun h => hrc (Fin.ext h)
                  simp [hrc, hne]
              · simp only [hc, ite_false, ite_self, sub_zero]
                have hadd : c.val - y + y = c.val := by omega
                rw [hadd]
                by_cases hrc : r = c
                · subst hrc; simp [hc]
                · have hne : r.val ≠ c.val := fun h => hrc (Fin.ext h)
                  simp [hrc, hne]
            rw [hdiag_mat, Matrix.det_diagonal, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
            have hc1 : (Finset.univ.filter (fun c : Fin ((x - y) + y) => c.val < y)).card = y := by
              trans (Finset.univ : Finset (Fin y)).card
              · symm
                refine Finset.card_bij (fun (j : Fin y) _ => ⟨j.val, by omega⟩) ?_ ?_ ?_
                · intro j _; simp [j.isLt]
                · intro j₁ _ j₂ _ h; ext; simpa using congrArg Fin.val h
                · intro i hi; rw [Finset.mem_filter] at hi
                  exact ⟨⟨i.val, hi.2⟩, Finset.mem_univ _, by ext; rfl⟩
              · simp
            have hc2 : (Finset.univ.filter (fun c : Fin ((x - y) + y) => ¬ c.val < y)).card = x - y := by
              have hpart := Finset.card_filter_add_card_filter_not
                (s := (Finset.univ : Finset (Fin ((x - y) + y)))) (fun c => c.val < y)
              rw [Finset.card_univ, Fintype.card_fin, hc1] at hpart
              omega
            rw [hc1, hc2, neg_pow, mul_pow, abs_mul, abs_mul, abs_mul, abs_neg_one_pow, one_mul,
                ← abs_mul, ← abs_mul]
            congr 1
            have hexp : y + (x - y) = x := by omega
            calc
              ay ^ y * bx ^ y * ay ^ (x - y) = bx ^ y * (ay ^ y * ay ^ (x - y)) := by ring
              _ = bx ^ y * ay ^ (y + (x - y)) := by rw [← pow_add]
              _ = bx ^ y * ay ^ x := by rw [hexp]
          rw [mul_zero, hdiag_det, zero_pow (by omega : x ≠ 0), mul_zero, sub_zero]
        · have hrec := ih ((x - y) + y) (by omega) (x - y) y rfl (by omega) hy hcop_sub
            (ax * by') (ay * bx) ay by' (mul_ne_zero hax hby') hay
          rw [hrec]
          congr 1
          have hexp : y + (x - y) = x := by omega
          calc
            (ay * bx) ^ y * ay ^ (x - y) - (ax * by') ^ y * by' ^ (x - y)
                = bx ^ y * (ay ^ y * ay ^ (x - y)) - ax ^ y * (by' ^ y * by' ^ (x - y)) := by
                  rw [mul_pow, mul_pow]; ring
            _ = bx ^ y * ay ^ (y + (x - y)) - ax ^ y * by' ^ (y + (x - y)) := by
                  rw [← pow_add, ← pow_add]
            _ = bx ^ y * ay ^ x - ax ^ y * by' ^ x := by rw [hexp]
      -- Dispatch on e > e' vs e' > e (e = e' forces e = e' = 1 by coprimality!)
      by_cases hgt : e' < e
      · exact hreduce e e' hsum he' hgt hcop a b a' b' ha ha'
      · have hlt : e < e' := by
          have hne : e ≠ e' := by
            intro heq
            subst heq
            have h1 : e = 1 := by simpa [Nat.Coprime] using hcop
            exact h11 ⟨h1, h1⟩
          omega
        rw [hswap e e' a b a' b',
            hreduce e' e (by omega) he hlt hcop.symm a' b' a b ha' ha, ← abs_neg]
        congr 1
        ring

/-- **Headline Theorem 3 (`Wave 293-Claude-1` Theorem C — Sylvester Basis Theorem):**
Let `S, K ≥ 1` with `Nat.Coprime S K`, `D = 2^S - 3^K`, `|D| > 1`, and let `(p, q, p', q')` be
Farey-adjacent opposite-side approximations (`p * q' = p' * q + 1`, `e = p*K - q*S ≥ 1`,
`e' = q'*S - p'*K ≥ 1`). Let `P = 3^q X^e - 2^p`, `P' = 2^{p'} X^{e'} - 3^{q'}` in `ℤ[X]`. Then:
1. **Exact Sylvester Determinant:**
   `|(sylvBinomMat e e' (3^q) (2^p) (2^{p'}) (3^{q'})).det| = |2^S - 3^K|`.
2. **Exact `ℤ`-Basis & Integral Sylvester Decomposition Criterion:**
   For `ρ : ZMod D.natAbs` (`ρ^K = 2, ρ^S = 3`) and every `F : ℤ[X]` with `∀ k ≥ e + e', F.coeff k = 0`:
   `F.eval₂ (Int.castRingHom _) ρ = 0` iff there exists a **unique** pair `(u, v) : (Fin e' → ℤ) × (Fin e → ℤ)`
   such that `F = vecToPoly u * P + vecToPoly v * P'`! -/
theorem theorem_sylvester_basis_theorem {S K p q p' q' : ℕ}
    (hcop : Nat.Coprime S K)
    (hD : 1 < ((2 : ℤ) ^ S - (3 : ℤ) ^ K).natAbs)
    (hfarey : p * q' = p' * q + 1)
    (he_pos : q * S < p * K) (he'_pos : p' * K < q' * S) :
    let D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ K
    let e : ℕ := p * K - q * S
    let e' : ℕ := q' * S - p' * K
    let P : ℤ[X] := Polynomial.C ((3 : ℤ) ^ q) * Polynomial.X ^ e - Polynomial.C ((2 : ℤ) ^ p)
    let P' : ℤ[X] := Polynomial.C ((2 : ℤ) ^ p') * Polynomial.X ^ e' - Polynomial.C ((3 : ℤ) ^ q')
    (sylvBinomMat e e' ((3 : ℤ) ^ q) ((2 : ℤ) ^ p) ((2 : ℤ) ^ p') ((3 : ℤ) ^ q')).det.natAbs = D.natAbs ∧
    (∀ ρ : ZMod D.natAbs, ρ ^ K = 2 → ρ ^ S = 3 →
      ∀ F : ℤ[X], (∀ k : ℕ, e + e' ≤ k → F.coeff k = 0) →
        (Polynomial.eval₂ (Int.castRingHom (ZMod D.natAbs)) ρ F = 0 ↔
          ∃! uv : (Fin e' → ℤ) × (Fin e → ℤ),
            F = vecToPoly uv.1 * P + vecToPoly uv.2 * P')) := by
  intro D e e' P P'
  have : NeZero D.natAbs := ⟨by omega⟩
  have h1e : 1 ≤ e := by omega
  have h1e' : 1 ≤ e' := by omega
  -- Exact Farey identities: p * e' + p' * e = S and q * e' + q' * e = K
  have hS_eq : p * e' + p' * e = S := by
    have hz : (p : ℤ) * (e' : ℤ) + (p' : ℤ) * (e : ℤ) = (S : ℤ) := by
      have hez : (e : ℤ) = (p : ℤ) * (K : ℤ) - (q : ℤ) * (S : ℤ) := by omega
      have he'z : (e' : ℤ) = (q' : ℤ) * (S : ℤ) - (p' : ℤ) * (K : ℤ) := by omega
      have hfz : (p : ℤ) * (q' : ℤ) - (p' : ℤ) * (q : ℤ) = 1 := by exact_mod_cast (by omega : (p * q' : ℤ) - (p' * q : ℤ) = 1)
      rw [hez, he'z]
      calc
        (p : ℤ) * ((q' : ℤ) * (S : ℤ) - (p' : ℤ) * (K : ℤ)) +
            (p' : ℤ) * ((p : ℤ) * (K : ℤ) - (q : ℤ) * (S : ℤ))
            = ((p : ℤ) * (q' : ℤ) - (p' : ℤ) * (q : ℤ)) * (S : ℤ) := by ring
        _ = 1 * (S : ℤ) := by rw [hfz]
        _ = (S : ℤ) := one_mul _
    exact_mod_cast hz
  have hK_eq : q * e' + q' * e = K := by
    have hz : (q : ℤ) * (e' : ℤ) + (q' : ℤ) * (e : ℤ) = (K : ℤ) := by
      have hez : (e : ℤ) = (p : ℤ) * (K : ℤ) - (q : ℤ) * (S : ℤ) := by omega
      have he'z : (e' : ℤ) = (q' : ℤ) * (S : ℤ) - (p' : ℤ) * (K : ℤ) := by omega
      have hfz : (p : ℤ) * (q' : ℤ) - (p' : ℤ) * (q : ℤ) = 1 := by exact_mod_cast (by omega : (p * q' : ℤ) - (p' * q : ℤ) = 1)
      rw [hez, he'z]
      calc
        (q : ℤ) * ((q' : ℤ) * (S : ℤ) - (p' : ℤ) * (K : ℤ)) +
            (q' : ℤ) * ((p : ℤ) * (K : ℤ) - (q : ℤ) * (S : ℤ))
            = ((p : ℤ) * (q' : ℤ) - (p' : ℤ) * (q : ℤ)) * (K : ℤ) := by ring
        _ = 1 * (K : ℤ) := by rw [hfz]
        _ = (K : ℤ) := one_mul _
    exact_mod_cast hz
  have hcop_ee' : Nat.Coprime e e' := by
    set g := Nat.gcd e e'
    have hg_e : g ∣ e := Nat.gcd_dvd_left e e'
    have hg_e' : g ∣ e' := Nat.gcd_dvd_right e e'
    have hg_S : g ∣ S := by
      rw [← hS_eq]
      exact dvd_add (dvd_mul_of_dvd_right hg_e' p) (dvd_mul_of_dvd_right hg_e p')
    have hg_K : g ∣ K := by
      rw [← hK_eq]
      exact dvd_add (dvd_mul_of_dvd_right hg_e' q) (dvd_mul_of_dvd_right hg_e q')
    have hg1 : g ∣ Nat.gcd S K := Nat.dvd_gcd hg_S hg_K
    rw [hcop.gcd_eq_one] at hg1
    exact Nat.eq_one_of_dvd_one hg1
  set M := sylvBinomMat e e' ((3 : ℤ) ^ q) ((2 : ℤ) ^ p) ((2 : ℤ) ^ p') ((3 : ℤ) ^ q')
  have hdet_abs : |M.det| = |D| := by
    have h := sylvBinomMat_det_abs (e + e') e e' rfl h1e h1e' hcop_ee'
      ((3 : ℤ) ^ q) ((2 : ℤ) ^ p) ((2 : ℤ) ^ p') ((3 : ℤ) ^ q') (by positivity) (by positivity)
    rw [h]
    congr 1
    dsimp only [D]
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, hS_eq, hK_eq]
  have hdet_natAbs : M.det.natAbs = D.natAbs := by
    have : ((M.det.natAbs : ℕ) : ℤ) = ((D.natAbs : ℕ) : ℤ) := by
      simpa [Int.natCast_natAbs] using hdet_abs
    exact_mod_cast this
  refine ⟨hdet_natAbs, fun ρ hρK hρS F hFdeg => ?_⟩
  have hP_zero : Polynomial.eval₂ (Int.castRingHom (ZMod D.natAbs)) ρ P = 0 := by
    have hpow : (3 : ZMod D.natAbs) ^ q * ρ ^ e = (2 : ZMod D.natAbs) ^ p := by
      have hexp : S * q + e = K * p := by
        have h1 : S * q = q * S := mul_comm S q
        have h2 : K * p = p * K := mul_comm K p
        omega
      rw [← hρS, ← hρK, ← pow_mul, ← pow_add, hexp, pow_mul]
    dsimp only [P]
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow]
    simp only [map_pow, map_ofNat]
    exact sub_eq_zero.mpr hpow
  have hP'_zero : Polynomial.eval₂ (Int.castRingHom (ZMod D.natAbs)) ρ P' = 0 := by
    have hpow : (2 : ZMod D.natAbs) ^ p' * ρ ^ e' = (3 : ZMod D.natAbs) ^ q' := by
      have hexp : K * p' + e' = S * q' := by
        have h1 : K * p' = p' * K := mul_comm K p'
        have h2 : S * q' = q' * S := mul_comm S q'
        omega
      rw [← hρK, ← hρS, ← pow_mul, ← pow_add, hexp, pow_mul]
    dsimp only [P']
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow]
    simp only [map_pow, map_ofNat]
    exact sub_eq_zero.mpr hpow
  -- Lattice proof on E = Fin (e + e') → ℤ
  let evalVec : (Fin (e + e') → ℤ) →+ ZMod D.natAbs :=
    { toFun := fun v => ∑ k : Fin (e + e'), (v k : ZMod D.natAbs) * ρ ^ k.val
      map_zero' := by simp
      map_add' := fun u v => by
        simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib] }
  have heval_poly : ∀ v : Fin (e + e') → ℤ,
      Polynomial.eval₂ (Int.castRingHom (ZMod D.natAbs)) ρ (vecToPoly v) = evalVec v := by
    intro v
    change Polynomial.eval₂RingHom (Int.castRingHom (ZMod D.natAbs)) ρ (vecToPoly v) = evalVec v
    unfold vecToPoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change Polynomial.eval₂ (Int.castRingHom (ZMod D.natAbs)) ρ (Polynomial.C (v k) * Polynomial.X ^ k.val) =
      (v k : ZMod D.natAbs) * ρ ^ k.val
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    rfl
  -- M.mulVecLin is injective because M.det ≠ 0
  have hdet_ne0 : M.det ≠ 0 := by
    intro h0
    rw [h0, Int.natAbs_zero] at hdet_natAbs
    omega
  have hM_inj : Function.Injective M.mulVecLin := by
    intro v₁ v₂ h12
    have hsub : M.mulVec (v₁ - v₂) = 0 := by
      change M.mulVec v₁ = M.mulVec v₂ at h12
      rw [Matrix.mulVec_sub, h12, sub_self]
    have hadj := congrArg (M.adjugate.mulVec ·) hsub
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec] at hadj
    ext i
    have hi := congrFun hadj i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hdet_ne0)
  -- Submodule H₁ = range M.mulVecLin ≤ ker evalVec = H₂
  let H₁ : AddSubgroup (Fin (e + e') → ℤ) := (LinearMap.range M.mulVecLin).toAddSubgroup
  let H₂ : AddSubgroup (Fin (e + e') → ℤ) := evalVec.ker
  have hH1_le_H2 : H₁ ≤ H₂ := by
    rintro w ⟨v, rfl⟩
    rw [AddMonoidHom.mem_ker, ← heval_poly]
    change Polynomial.eval₂ (Int.castRingHom (ZMod D.natAbs)) ρ (vecToPoly (M.mulVec v)) = 0
    rw [vecToPoly_mulVec_sylvBinomMat, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul]
    change _ * Polynomial.eval₂ (Int.castRingHom (ZMod D.natAbs)) ρ P +
      _ * Polynomial.eval₂ (Int.castRingHom (ZMod D.natAbs)) ρ P' = 0
    rw [hP_zero, hP'_zero]
    ring
  -- H₁.index = |det M| = D.natAbs
  have hH1_index : H₁.index = D.natAbs := by
    let bE : Module.Basis (Fin (e + e')) ℤ (Fin (e + e') → ℤ) := Pi.basisFun ℤ (Fin (e + e'))
    let eLin : (Fin (e + e') → ℤ) ≃ₗ[ℤ] LinearMap.range M.mulVecLin :=
      LinearEquiv.ofInjective M.mulVecLin hM_inj
    let bN : Module.Basis (Fin (e + e')) ℤ H₁ := bE.map eLin
    rw [AddSubgroup.index_eq_natAbs_det bE H₁ bN]
    have hdet_eq : bE.det (fun i => (bN i : Fin (e + e') → ℤ)) = M.det := by
      rw [Module.Basis.det_apply]
      congr 1
      ext r c
      rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr]
      have hcol : (bN c : Fin (e + e') → ℤ) = M.mulVec (Pi.single c 1) := by
        change (eLin (Pi.basisFun ℤ (Fin (e + e')) c) : Fin (e + e') → ℤ) = _
        rw [Pi.basisFun_apply]
        rfl
      rw [hcol]
      simp [Matrix.mulVec_single]
    rw [hdet_eq, hdet_natAbs]
  -- H₂.index = D.natAbs (evalVec is surjective via constant vectors v(0) = z.val)
  have heval_surj : Function.Surjective evalVec := by
    intro z
    refine ⟨fun k => if k.val = 0 then (z.val : ℤ) else 0, ?_⟩
    dsimp only [evalVec, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (e + e'))]
    · simp
    · intro k _ hne
      have hk0 : k.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [hk0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hH2_index : H₂.index = D.natAbs := by
    rw [AddSubgroup.index]
    let eQ : ((Fin (e + e') → ℤ) ⧸ H₂) ≃+ ZMod D.natAbs :=
      QuotientAddGroup.quotientKerEquivOfSurjective evalVec heval_surj
    rw [Nat.card_congr eQ.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
  -- H₁ ≤ H₂ and H₁.index = H₂.index > 0 ⇒ H₁ = H₂!
  have hH1_eq_H2 : H₁ = H₂ := by
    have hrel : H₁.relIndex H₂ * H₂.index = H₁.index :=
      AddSubgroup.relIndex_mul_index hH1_le_H2
    rw [hH1_index, hH2_index] at hrel
    have hrel1 : H₁.relIndex H₂ = 1 := by
      have hpos : 0 < D.natAbs := by omega
      nlinarith
    exact (AddSubgroup.relIndex_eq_one.mp hrel1).antisymm hH1_le_H2 |>.symm
  -- Identify F with vecToPoly f where f k = F.coeff k
  let f : Fin (e + e') → ℤ := fun k => F.coeff k.val
  have hF_eq : F = vecToPoly f := by
    ext k
    rw [vecToPoly_coeff]
    by_cases hk : k < e + e'
    · simp [hk, f]
    · simp [hk, hFdeg k (by omega)]
  -- Pack/unpack equivalence between (Fin e' → ℤ) × (Fin e → ℤ) and Fin (e + e') → ℤ
  let pack : (Fin e' → ℤ) × (Fin e → ℤ) ≃ (Fin (e + e') → ℤ) :=
    { toFun := fun uv c => if h : c.val < e' then uv.1 ⟨c.val, h⟩ else uv.2 ⟨c.val - e', by omega⟩
      invFun := fun v => (fun i => v ⟨i.val, by omega⟩, fun j => v ⟨e' + j.val, by omega⟩)
      left_inv := fun ⟨u, v⟩ => by
        ext i
        · simp [i.isLt]
        · have hge : ¬ (e' + i.val) < e' := by omega
          have hsub : e' + i.val - e' = i.val := by omega
          simp [hge, hsub]
      right_inv := fun v => by
        ext c
        by_cases h : c.val < e'
        · simp [h]
        · have hadd : e' + (c.val - e') = c.val := by omega
          simp [h, hadd] }
  have hpack_poly : ∀ uv : (Fin e' → ℤ) × (Fin e → ℤ),
      vecToPoly (M.mulVec (pack uv)) = vecToPoly uv.1 * P + vecToPoly uv.2 * P' := by
    intro uv
    rw [vecToPoly_mulVec_sylvBinomMat]
    congr 1
    · congr 1; unfold vecToPoly
      refine Finset.sum_congr rfl fun i _ => by simp [pack, i.isLt]
    · congr 1; unfold vecToPoly
      refine Finset.sum_congr rfl fun j _ => by
        have hge : ¬ (e' + j.val) < e' := by omega
        have hsub : e' + j.val - e' = j.val := by omega
        simp [pack, hge, hsub]
  have hvec_inj : Function.Injective (vecToPoly (N := e + e')) := by
    intro v₁ v₂ h12
    ext k
    have hc := congrArg (fun p : ℤ[X] => p.coeff k.val) h12
    simpa [vecToPoly_coeff, k.isLt] using hc
  constructor
  · intro h0
    have hf_H2 : f ∈ H₂ := by
      rw [AddMonoidHom.mem_ker, ← heval_poly, ← hF_eq]
      exact h0
    have hf_H1 : f ∈ H₁ := hH1_eq_H2 ▸ hf_H2
    rcases hf_H1 with ⟨v, hv⟩
    refine ⟨pack.symm v, ?_, ?_⟩
    · dsimp only
      rw [← hpack_poly, Equiv.apply_symm_apply, hF_eq]
      exact congrArg vecToPoly hv.symm
    · intro uv huv
      have hMv : M.mulVec (pack uv) = f := by
        apply hvec_inj
        rw [hpack_poly, ← huv, hF_eq]
      have hpv : pack uv = v := hM_inj (hMv.trans hv.symm)
      rw [← Equiv.symm_apply_apply pack uv, hpv]
  · rintro ⟨uv, huv, _⟩
    rw [huv]
    simp [hP_zero, hP'_zero]

/-! ============================================================================================
## SECTION 4 — BERNSTEIN–LAGARIAS CONJUGACY `Φ`, THUE–MORSE SIGN LAW, & MAHLER READOUT `M`
============================================================================================ -/

/-- Truncated Bernstein–Lagarias conjugacy `Φ_M(x) = ∑_{j < M} b_j(x) 2^j` (`Wave 293-Claude-2`). -/
def PhiMod (M : ℕ) (x : ℤ) : ℤ :=
  ∑ j ∈ Finset.range M, (parityBit x j : ℤ) * 2 ^ j

/-- Binary digit `bit_j(y) = (y / 2^j) % 2` of a natural number `y`. -/
def natBit (y j : ℕ) : ℕ :=
  (y / 2 ^ j) % 2

/-- Binary popcount `s_2(y mod 2^N) = ∑_{j < N} bit_j(y)`. -/
def bitPopcount (y N : ℕ) : ℕ :=
  ∑ j ∈ Finset.range N, natBit y j

/-- Truncated Bernstein inverse formula `Φ⁻¹_M(y) = - ∑_{j < M, bit_j(y) = 1} 2^j * (3⁻¹)^{1 + s_2(y mod 2^j)}`
    in `ZMod (2^M)`. -/
noncomputable def PhiInvZMod (M : ℕ) (y : ℕ) : ZMod (2 ^ M) :=
  - ∑ j ∈ Finset.range M,
      if natBit y j = 1 then
        (2 : ZMod (2 ^ M)) ^ j * ((3 : ZMod (2 ^ M))⁻¹) ^ (bitPopcount y j + 1)
      else 0

/-- Integer representative of `Φ⁻¹_M(y mod 2^M)` in `[0, 2^M)`. -/
noncomputable def PhiInvInt (M : ℕ) (y : ℤ) : ℤ :=
  ((PhiInvZMod M (y.emod (2 ^ M)).toNat).val : ℤ)

/-- Forward difference operator `(Δ f)(x) = f(x + 1) - f(x)`. -/
def diffOp (f : ℤ → ℤ) (x : ℤ) : ℤ :=
  f (x + 1) - f x

/-- Dyadic difference operator `(D_i f)(x) = f(x + 2^i) - f(x)`. -/
def dyadicOp (i : ℕ) (f : ℤ → ℤ) (x : ℤ) : ℤ :=
  f (x + 2 ^ i) - f x

/-- Action of a shift polynomial `P ∈ ℤ[X]` on `f : ℤ → ℤ`: `(P(E) f)(x) = ∑_k P.coeff k * f(x + k)`. -/
def shiftAct (P : ℤ[X]) (f : ℤ → ℤ) (x : ℤ) : ℤ :=
  P.sum fun k c => c * f (x + (k : ℤ))

private lemma shiftAct_zero (f : ℤ → ℤ) (x : ℤ) : shiftAct 0 f x = 0 := by
  simp [shiftAct]

private lemma shiftAct_add (P Q : ℤ[X]) (f : ℤ → ℤ) (x : ℤ) :
    shiftAct (P + Q) f x = shiftAct P f x + shiftAct Q f x := by
  unfold shiftAct
  rw [Polynomial.sum_add_index]
  · intro _ ; ring
  · intro _ _ _; ring

private lemma shiftAct_neg (P : ℤ[X]) (f : ℤ → ℤ) (x : ℤ) :
    shiftAct (-P) f x = -shiftAct P f x := by
  have h := shiftAct_add P (-P) f x
  rw [add_neg_cancel, shiftAct_zero] at h
  linarith

private lemma shiftAct_sub (P Q : ℤ[X]) (f : ℤ → ℤ) (x : ℤ) :
    shiftAct (P - Q) f x = shiftAct P f x - shiftAct Q f x := by
  rw [sub_eq_add_neg, shiftAct_add, shiftAct_neg, sub_eq_add_neg]

private lemma shiftAct_monomial (n : ℕ) (c : ℤ) (f : ℤ → ℤ) (x : ℤ) :
    shiftAct (Polynomial.monomial n c) f x = c * f (x + (n : ℤ)) := by
  unfold shiftAct
  rw [Polynomial.sum_monomial_index]
  ring

private lemma shiftAct_C_mul (c : ℤ) (P : ℤ[X]) (f : ℤ → ℤ) (x : ℤ) :
    shiftAct (Polynomial.C c * P) f x = c * shiftAct P f x := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [mul_add, shiftAct_add, shiftAct_add, ihp, ihq, mul_add]
  | monomial n a =>
    rw [Polynomial.C_mul_monomial, shiftAct_monomial, shiftAct_monomial]; ring

private lemma shiftAct_mul (P Q : ℤ[X]) (f : ℤ → ℤ) (x : ℤ) :
    shiftAct (P * Q) f x = shiftAct P (shiftAct Q f) x := by
  induction P using Polynomial.induction_on' generalizing x with
  | add p q ihp ihq =>
    rw [add_mul, shiftAct_add, shiftAct_add, ihp, ihq]
  | monomial n a =>
    rw [shiftAct_monomial]
    induction Q using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [mul_add, shiftAct_add, shiftAct_add, ihp, ihq, mul_add]
    | monomial m b =>
      rw [Polynomial.monomial_mul_monomial, shiftAct_monomial, shiftAct_monomial]
      push_cast
      rw [add_assoc]
      ring

private lemma shiftAct_X_sub_one (f : ℤ → ℤ) :
    shiftAct (Polynomial.X - 1) f = diffOp f := by
  ext x
  have hX : (Polynomial.X : ℤ[X]) = Polynomial.monomial 1 1 := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul, pow_one]
  have h1 : (1 : ℤ[X]) = Polynomial.monomial 0 1 := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul, pow_zero]
  rw [shiftAct_sub, hX, h1, shiftAct_monomial, shiftAct_monomial]
  simp [diffOp]

private lemma shiftAct_X_sub_one_pow (m : ℕ) (f : ℤ → ℤ) :
    shiftAct ((Polynomial.X - 1) ^ m) f = diffOp^[m] f := by
  induction m with
  | zero =>
    ext x
    have h1 : (1 : ℤ[X]) = Polynomial.monomial 0 1 := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul, pow_zero]
    rw [pow_zero, h1, shiftAct_monomial]
    simp
  | succ m ih =>
    rw [pow_succ', Function.iterate_succ_apply']
    ext x
    rw [shiftAct_mul, ih, shiftAct_X_sub_one]

private lemma shiftAct_dyadic_raw (i : ℕ) (f : ℤ → ℤ) :
    shiftAct ((Polynomial.X : ℤ[X]) ^ (2 ^ i) - 1) f = dyadicOp i f := by
  ext x
  have hXp : (Polynomial.X : ℤ[X]) ^ (2 ^ i) = Polynomial.monomial (2 ^ i) 1 := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]
  have h1 : (1 : ℤ[X]) = Polynomial.monomial 0 1 := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul, pow_zero]
  rw [shiftAct_sub, hXp, h1, shiftAct_monomial, shiftAct_monomial]
  simp [dyadicOp]

private lemma shiftAct_dvd_of_dvd (P : ℤ[X]) (f : ℤ → ℤ) (d : ℤ)
    (hf : ∀ x, d ∣ f x) (x : ℤ) : d ∣ shiftAct P f x := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => rw [shiftAct_add]; exact dvd_add ihp ihq
  | monomial n c => rw [shiftAct_monomial]; exact dvd_mul_of_dvd_right (hf _) c

private lemma parityBit_congr_mod {k : ℕ} {x x' : ℤ} (h : ((2 ^ k : ℕ) : ℤ) ∣ (x - x')) :
    ∀ j < k, parityBit x j = parityBit x' j := by
  induction k generalizing x x' with
  | zero => intro j hj; omega
  | succ k ih =>
    have h2 : (2 : ℤ) ∣ (x - x') :=
      dvd_trans (by exact_mod_cast dvd_pow_self 2 (Nat.succ_ne_zero k)) h
    have hm0 : x % 2 = x' % 2 := by omega
    have hT : ((2 ^ k : ℕ) : ℤ) ∣ (TcompInt x - TcompInt x') := by
      rcases h with ⟨q, hq⟩
      have hpow : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 * ((2 ^ k : ℕ) : ℤ) := by
        push_cast; rw [pow_succ']
      rw [hpow] at hq
      have hmn : x = x' + 2 * (((2 ^ k : ℕ) : ℤ) * q) := by linarith
      unfold TcompInt
      by_cases hp : x' % 2 = 0
      · have hp' : x % 2 = 0 := by omega
        simp only [hp, hp', ite_true]
        refine ⟨q, by omega⟩
      · have hp' : x % 2 ≠ 0 := by omega
        simp only [hp, hp', ite_false]
        refine ⟨3 * q, ?_⟩
        have hrew : (3 * x + 1) - (3 * x' + 1) = 2 * (((2 ^ k : ℕ) : ℤ) * (3 * q)) := by
          rw [hmn]; ring
        omega
    intro j hj
    cases j with
    | zero => simp [parityBit, hm0]
    | succ j' =>
      simpa [parityBit, Function.iterate_succ_apply] using ih hT j' (by omega)

private lemma parityBit_eq_imp_dvd {k : ℕ} {x x' : ℤ}
    (h : ∀ j < k, parityBit x j = parityBit x' j) :
    ((2 ^ k : ℕ) : ℤ) ∣ (x - x') ∧
    TcompInt^[k] x - TcompInt^[k] x' = (3 : ℤ) ^ (oddCount x k) * ((x - x') / ((2 ^ k : ℕ) : ℤ)) := by
  have hpw : parityWord k x = parityWord k x' := by
    ext j
    have hj := h j.val j.isLt
    unfold parityBit at hj
    unfold parityWord
    by_cases h1 : (TcompInt^[j.val] x) % 2 = 0 <;> by_cases h2 : (TcompInt^[j.val] x') % 2 = 0 <;>
      simp_all
  have hK : oddCount x k = oddCount x' k := by
    unfold oddCount
    exact Finset.sum_congr rfl fun j hj => h j (Finset.mem_range.mp hj)
  have h1 := affine_orbit_eq k x
  have h2 := affine_orbit_eq k x'
  rw [← hpw, ← hK] at h2
  have hdiff : (2 : ℤ) ^ k * (TcompInt^[k] x - TcompInt^[k] x') =
      (3 : ℤ) ^ (oddCount x k) * (x - x') := by linarith
  have hcop : Nat.Coprime (2 ^ k) (3 ^ oddCount x k) :=
    ((by decide : Nat.Coprime 2 3).pow_left k).pow_right _
  have hdvd : ((2 ^ k : ℕ) : ℤ) ∣ (x - x') := by
    have hmul : ((2 ^ k : ℕ) : ℤ) ∣ ((3 : ℤ) ^ (oddCount x k) * (x - x')) :=
      ⟨TcompInt^[k] x - TcompInt^[k] x', by push_cast; linarith⟩
    have hcop_int : IsCoprime ((2 ^ k : ℕ) : ℤ) ((3 ^ oddCount x k : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr hcop
    have hmul' : ((2 ^ k : ℕ) : ℤ) ∣ (((3 ^ oddCount x k : ℕ) : ℤ) * (x - x')) := by
      push_cast; exact hmul
    exact hcop_int.dvd_of_dvd_mul_left hmul'
  refine ⟨hdvd, ?_⟩
  have h2k_ne : ((2 ^ k : ℕ) : ℤ) ≠ 0 := by positivity
  apply mul_left_cancel₀ h2k_ne
  calc
    ((2 ^ k : ℕ) : ℤ) * (TcompInt^[k] x - TcompInt^[k] x')
        = (3 : ℤ) ^ (oddCount x k) * (x - x') := by push_cast; exact hdiff
    _ = (3 : ℤ) ^ (oddCount x k) * (((2 ^ k : ℕ) : ℤ) * ((x - x') / ((2 ^ k : ℕ) : ℤ))) := by
        rw [Int.mul_ediv_cancel' hdvd]
    _ = ((2 ^ k : ℕ) : ℤ) * ((3 : ℤ) ^ (oddCount x k) * ((x - x') / ((2 ^ k : ℕ) : ℤ))) := by ring

private lemma PhiMod_mod_four {M : ℕ} (hM : 2 ≤ M) (x : ℤ) :
    PhiMod M x ≡ x [ZMOD 4] := by
  have hsplit : PhiMod M x = (parityBit x 0 : ℤ) + 2 * (parityBit x 1 : ℤ) +
      ∑ j ∈ Finset.Ico 2 M, (parityBit x j : ℤ) * 2 ^ j := by
    unfold PhiMod
    have hIco : Finset.range M = insert 0 (insert 1 (Finset.Ico 2 M)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hIco, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    ring
  have htail_dvd : (4 : ℤ) ∣ ∑ j ∈ Finset.Ico 2 M, (parityBit x j : ℤ) * 2 ^ j := by
    refine Finset.dvd_sum fun j hj => ?_
    have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
    have h4 : (4 : ℤ) ∣ (2 : ℤ) ^ j := by
      have : 2 ^ 2 ∣ 2 ^ j := pow_dvd_pow 2 hj2
      exact_mod_cast this
    exact dvd_mul_of_dvd_right h4 _
  rw [Int.modEq_iff_dvd, hsplit]
  have hlow : (4 : ℤ) ∣ (x - ((parityBit x 0 : ℤ) + 2 * (parityBit x 1 : ℤ))) := by
    have h4mod : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases h4mod with h0 | h1 | h2 | h3
    · have hb0 : parityBit x 0 = 0 := by unfold parityBit; simp [show x % 2 = 0 by omega]
      have hb1 : parityBit x 1 = 0 := by
        unfold parityBit TcompInt; simp only [Function.iterate_one]; split_ifs <;> omega
      rw [hb0, hb1]; omega
    · have hb0 : parityBit x 0 = 1 := by unfold parityBit; simp [show x % 2 ≠ 0 by omega]
      have hb1 : parityBit x 1 = 0 := by
        unfold parityBit TcompInt; simp only [Function.iterate_one]; split_ifs <;> omega
      rw [hb0, hb1]; omega
    · have hb0 : parityBit x 0 = 0 := by unfold parityBit; simp [show x % 2 = 0 by omega]
      have hb1 : parityBit x 1 = 1 := by
        unfold parityBit TcompInt; simp only [Function.iterate_one]; split_ifs <;> omega
      rw [hb0, hb1]; omega
    · have hb0 : parityBit x 0 = 1 := by unfold parityBit; simp [show x % 2 ≠ 0 by omega]
      have hb1 : parityBit x 1 = 1 := by
        unfold parityBit TcompInt; simp only [Function.iterate_one]; split_ifs <;> omega
      rw [hb0, hb1]; omega
  have := dvd_sub hlow htail_dvd
  rwa [show x - ((parityBit x 0 : ℤ) + 2 * (parityBit x 1 : ℤ)) -
      ∑ j ∈ Finset.Ico 2 M, (parityBit x j : ℤ) * 2 ^ j =
      x - ((parityBit x 0 : ℤ) + 2 * (parityBit x 1 : ℤ) +
        ∑ j ∈ Finset.Ico 2 M, (parityBit x j : ℤ) * 2 ^ j) by ring] at this

private lemma PhiMod_sub_of_shift {N M : ℕ} (hNM : N + 2 ≤ M) (x u : ℤ) :
    PhiMod M (x + ((2 ^ N : ℕ) : ℤ) * u) - PhiMod M x ≡
      ((2 ^ N : ℕ) : ℤ) * u * (-1 : ℤ) ^ (oddCount x N) [ZMOD ((2 ^ (N + 2) : ℕ) : ℤ)] := by
  have hagree : ∀ j < N, parityBit (x + ((2 ^ N : ℕ) : ℤ) * u) j = parityBit x j :=
    parityBit_congr_mod ⟨u, by ring⟩
  have hTdiff := (parityBit_eq_imp_dvd hagree).2
  have hdiv_u : (x + ((2 ^ N : ℕ) : ℤ) * u - x) / ((2 ^ N : ℕ) : ℤ) = u := by
    rw [add_sub_cancel_left, Int.mul_ediv_cancel_left _ (by positivity)]
  rw [hdiv_u] at hTdiff
  -- Split PhiMod M into j < N (cancels!) and j ≥ N (equals 2^N * PhiMod (M - N) (TcompInt^[N] _))
  have hPhi_split : ∀ z : ℤ,
      PhiMod M z = PhiMod N z + ((2 ^ N : ℕ) : ℤ) * PhiMod (M - N) (TcompInt^[N] z) := by
    intro z
    unfold PhiMod
    have hrange : Finset.range M = Finset.range N ∪ (Finset.range (M - N)).image (· + N) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hj
        by_cases hlt : j < N
        · exact Or.inl hlt
        · exact Or.inr ⟨j - N, by omega, by omega⟩
      · rintro (h | ⟨k, hk, rfl⟩) <;> omega
    have hdisj : Disjoint (Finset.range N) ((Finset.range (M - N)).image (· + N)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [Finset.mem_range] at hj1
      rcases Finset.mem_image.mp hj2 with ⟨k, _, rfl⟩
      omega
    rw [hrange, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => by omega), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpb : parityBit z (k + N) = parityBit (TcompInt^[N] z) k := by
      simp [parityBit, Function.iterate_add_apply]
    rw [hpb, pow_add]
    push_cast
    ring
  have hlow_eq : PhiMod N (x + ((2 ^ N : ℕ) : ℤ) * u) = PhiMod N x := by
    unfold PhiMod
    exact Finset.sum_congr rfl fun j hj => by rw [hagree j (Finset.mem_range.mp hj)]
  rw [hPhi_split (x + ((2 ^ N : ℕ) : ℤ) * u), hPhi_split x, hlow_eq]
  have hsub_eq : PhiMod N x + ((2 ^ N : ℕ) : ℤ) * PhiMod (M - N) (TcompInt^[N] (x + ((2 ^ N : ℕ) : ℤ) * u)) -
      (PhiMod N x + ((2 ^ N : ℕ) : ℤ) * PhiMod (M - N) (TcompInt^[N] x)) =
      ((2 ^ N : ℕ) : ℤ) *
        (PhiMod (M - N) (TcompInt^[N] (x + ((2 ^ N : ℕ) : ℤ) * u)) -
          PhiMod (M - N) (TcompInt^[N] x)) := by ring
  rw [hsub_eq]
  have hmod4_1 := PhiMod_mod_four (by omega : 2 ≤ M - N) (TcompInt^[N] (x + ((2 ^ N : ℕ) : ℤ) * u))
  have hmod4_2 := PhiMod_mod_four (by omega : 2 ≤ M - N) (TcompInt^[N] x)
  have hmod4_diff := hmod4_1.sub hmod4_2
  rw [hTdiff] at hmod4_diff
  have h3mod4 : (3 : ℤ) ^ (oddCount (x + ((2 ^ N : ℕ) : ℤ) * u) N) ≡
      (-1 : ℤ) ^ (oddCount x N) [ZMOD 4] := by
    have hK_eq : oddCount (x + ((2 ^ N : ℕ) : ℤ) * u) N = oddCount x N := by
      unfold oddCount
      exact Finset.sum_congr rfl fun j hj => hagree j (Finset.mem_range.mp hj)
    rw [hK_eq]
    have h3 : (3 : ℤ) ≡ (-1 : ℤ) [ZMOD 4] := by decide
    exact h3.pow _
  have h4_final : PhiMod (M - N) (TcompInt^[N] (x + ((2 ^ N : ℕ) : ℤ) * u)) -
      PhiMod (M - N) (TcompInt^[N] x) ≡ u * (-1 : ℤ) ^ (oddCount x N) [ZMOD 4] := by
    have hmul := h3mod4.mul_right u
    rw [mul_comm ((-1 : ℤ) ^ _) u] at hmul
    exact hmod4_diff.trans hmul
  rw [Int.modEq_iff_dvd] at h4_final ⊢
  rcases h4_final with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  have hpow : ((2 ^ (N + 2) : ℕ) : ℤ) = ((2 ^ N : ℕ) : ℤ) * 4 := by
    push_cast; rw [pow_add]; ring
  rw [hpow]
  calc
    ((2 ^ N : ℕ) : ℤ) * u * (-1 : ℤ) ^ oddCount x N -
        ((2 ^ N : ℕ) : ℤ) *
          (PhiMod (M - N) (TcompInt^[N] (x + ((2 ^ N : ℕ) : ℤ) * u)) -
            PhiMod (M - N) (TcompInt^[N] x))
        = ((2 ^ N : ℕ) : ℤ) * (u * (-1 : ℤ) ^ oddCount x N -
            (PhiMod (M - N) (TcompInt^[N] (x + ((2 ^ N : ℕ) : ℤ) * u)) -
              PhiMod (M - N) (TcompInt^[N] x))) := by ring
    _ = ((2 ^ N : ℕ) : ℤ) * (4 * q) := by rw [hq]
    _ = ((2 ^ N : ℕ) : ℤ) * 4 * q := by ring

private lemma PhiMod_isometry_iff {k M : ℕ} (hkM : k ≤ M) (x x' : ℤ) :
    ((2 ^ k : ℕ) : ℤ) ∣ (PhiMod M x - PhiMod M x') ↔ ((2 ^ k : ℕ) : ℤ) ∣ (x - x') := by
  constructor
  · intro h
    have hbits : ∀ j < k, parityBit x j = parityBit x' j := by
      intro j hj
      induction j using Nat.strong_induction_on with
      | ind j ihj =>
        have hdvd_j1 : ((2 ^ (j + 1) : ℕ) : ℤ) ∣ (PhiMod M x - PhiMod M x') :=
          dvd_trans (by exact_mod_cast pow_dvd_pow 2 (by omega : j + 1 ≤ k)) h
        have hsplit : ∀ z : ℤ, PhiMod M z =
            (∑ i ∈ Finset.range j, (parityBit z i : ℤ) * 2 ^ i) +
            (parityBit z j : ℤ) * 2 ^ j +
            ∑ i ∈ Finset.Ico (j + 1) M, (parityBit z i : ℤ) * 2 ^ i := by
          intro z; unfold PhiMod
          have hr : Finset.range M = Finset.range j ∪ insert j (Finset.Ico (j + 1) M) := by
            ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]; omega
          have hdisj : Disjoint (Finset.range j) (insert j (Finset.Ico (j + 1) M)) := by
            rw [Finset.disjoint_left]; intro i h1 h2
            simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico] at h1 h2; omega
          rw [hr, Finset.sum_union hdisj, Finset.sum_insert (by simp), add_assoc]
        have hlow : ∑ i ∈ Finset.range j, (parityBit x i : ℤ) * 2 ^ i =
            ∑ i ∈ Finset.range j, (parityBit x' i : ℤ) * 2 ^ i :=
          Finset.sum_congr rfl fun i hi => by
            have hij : i < j := Finset.mem_range.mp hi
            rw [ihj i hij (by omega)]
        have htail : ∀ z : ℤ, ((2 ^ (j + 1) : ℕ) : ℤ) ∣
            ∑ i ∈ Finset.Ico (j + 1) M, (parityBit z i : ℤ) * 2 ^ i := fun z =>
          Finset.dvd_sum fun i hi => dvd_mul_of_dvd_right
            (by exact_mod_cast pow_dvd_pow 2 (Finset.mem_Ico.mp hi).1) _
        rw [hsplit x, hsplit x', hlow] at hdvd_j1
        have hterm : ((2 ^ (j + 1) : ℕ) : ℤ) ∣
            (((parityBit x j : ℤ) - (parityBit x' j : ℤ)) * 2 ^ j) := by
          have hsub := dvd_sub hdvd_j1 (dvd_sub (htail x) (htail x'))
          convert hsub using 1; ring
        have h2dvd : (2 : ℤ) ∣ ((parityBit x j : ℤ) - (parityBit x' j : ℤ)) := by
          rcases hterm with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          have hpow : ((2 ^ (j + 1) : ℕ) : ℤ) = 2 * (2 : ℤ) ^ j := by push_cast; rw [pow_succ']
          rw [hpow] at hq
          have h2j_ne : (2 : ℤ) ^ j ≠ 0 := by positivity
          apply mul_right_cancel₀ h2j_ne
          linarith
        have hpbx : parityBit x j = 0 ∨ parityBit x j = 1 := by unfold parityBit; split_ifs <;> simp
        have hpbx' : parityBit x' j = 0 ∨ parityBit x' j = 1 := by unfold parityBit; split_ifs <;> simp
        omega
    exact (parityBit_eq_imp_dvd hbits).1
  · intro h
    have hbits := parityBit_congr_mod h
    unfold PhiMod
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun j hj => ?_
    by_cases hjk : j < k
    · rw [hbits j hjk, sub_self]; exact dvd_zero _
    · rw [← sub_mul]
      exact dvd_mul_of_dvd_right (by exact_mod_cast pow_dvd_pow 2 (by omega : k ≤ j)) _

private lemma PhiInvZMod_shift_sign {N M : ℕ} (hNM : N + 2 ≤ M) (y : ℕ) :
    ((2 ^ (N + 2) : ℕ) : ℤ) ∣
      (((PhiInvZMod M (y + 2 ^ N)).val : ℤ) - ((PhiInvZMod M y).val : ℤ) -
        ((2 ^ N : ℕ) : ℤ) * (-1 : ℤ) ^ (bitPopcount y N)) := by
  -- Prove directly in ZMod (2^(N+2)) via castHom!
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hdvd_pow : 2 ^ (N + 2) ∣ 2 ^ M := pow_dvd_pow 2 hNM
  let proj : ZMod (2 ^ M) →+* ZMod (2 ^ (N + 2)) := ZMod.castHom hdvd_pow (ZMod (2 ^ (N + 2)))
  have hproj_val : ∀ z : ZMod (2 ^ M), ((z.val : ℕ) : ZMod (2 ^ (N + 2))) = proj z := by
    intro z
    have hz : ((z.val : ℕ) : ZMod (2 ^ M)) = z := ZMod.natCast_zmod_val z
    calc
      ((z.val : ℕ) : ZMod (2 ^ (N + 2))) = proj ((z.val : ℕ) : ZMod (2 ^ M)) := by
        rw [map_natCast]
      _ = proj z := by rw [hz]
  push_cast
  rw [hproj_val, hproj_val]
  -- Evaluate proj (PhiInvZMod M z) directly on j < N + 2!
  have hproj_inv3 : proj (3 : ZMod (2 ^ M))⁻¹ = (3 : ZMod (2 ^ (N + 2)))⁻¹ := by
    have hcopM : Nat.Coprime 3 (2 ^ M) := (by decide : Nat.Coprime 3 2).pow_right M
    have hcopN : Nat.Coprime 3 (2 ^ (N + 2)) := (by decide : Nat.Coprime 3 2).pow_right (N + 2)
    have h3M : (3 : ZMod (2 ^ M)) * (3 : ZMod (2 ^ M))⁻¹ = 1 := ZMod.coe_mul_inv_eq_one 3 hcopM
    have h3N : (3 : ZMod (2 ^ (N + 2)))⁻¹ * (3 : ZMod (2 ^ (N + 2))) = 1 := by
      rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one 3 hcopN
    have h1 : (3 : ZMod (2 ^ (N + 2))) * proj (3 : ZMod (2 ^ M))⁻¹ = 1 := by
      rw [← map_ofNat proj 3, ← map_mul, h3M, map_one]
    calc
      proj (3 : ZMod (2 ^ M))⁻¹ = (3 : ZMod (2 ^ (N + 2)))⁻¹ * ((3 : ZMod (2 ^ (N + 2))) * proj (3 : ZMod (2 ^ M))⁻¹) := by
        rw [← mul_assoc, h3N, one_mul]
      _ = (3 : ZMod (2 ^ (N + 2)))⁻¹ := by rw [h1, mul_one]
  have hproj_PhiInv : ∀ z : ℕ, proj (PhiInvZMod M z) = PhiInvZMod (N + 2) z := by
    intro z
    unfold PhiInvZMod
    rw [map_neg, map_sum]
    congr 1
    have hrange : Finset.range M = Finset.range (N + 2) ∪ Finset.Ico (N + 2) M := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (N + 2)) (Finset.Ico (N + 2) M) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hrange, Finset.sum_union hdisj]
    have htail0 : ∑ j ∈ Finset.Ico (N + 2) M,
        proj (if natBit z j = 1 then
          (2 : ZMod (2 ^ M)) ^ j * ((3 : ZMod (2 ^ M))⁻¹) ^ (bitPopcount z j + 1) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj2 : N + 2 ≤ j := (Finset.mem_Ico.mp hj).1
      split_ifs
      · rw [map_mul, map_pow, map_ofNat]
        have h2j0 : (2 : ZMod (2 ^ (N + 2))) ^ j = 0 := by
          have : (2 ^ (N + 2) : ℕ) ∣ 2 ^ j := pow_dvd_pow 2 hj2
          simpa using (ZMod.natCast_eq_zero_iff (2 ^ j) (2 ^ (N + 2))).mpr this
        rw [h2j0, zero_mul]
      · exact map_zero proj
    rw [htail0, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [map_mul, map_pow, map_pow, map_ofNat, hproj_inv3]
    · exact map_zero proj
  rw [hproj_PhiInv, hproj_PhiInv]
  -- Now compare PhiInvZMod (N + 2) (y + 2^N) and PhiInvZMod (N + 2) y term by term!
  -- Bits j < N are identical!
  have hbit_lt : ∀ j < N, natBit (y + 2 ^ N) j = natBit y j := by
    intro j hj
    unfold natBit
    have hd : 2 ^ j ∣ 2 ^ N := pow_dvd_pow 2 (by omega)
    have h2 : 2 ∣ (2 ^ N / 2 ^ j) := by
      have : 2 ^ (j + 1) ∣ 2 ^ N := pow_dvd_pow 2 (by omega)
      rcases this with ⟨r, hr⟩
      have hdiv : 2 ^ N / 2 ^ j = 2 * r := by
        rw [hr, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
      rw [hdiv]; exact dvd_mul_right 2 r
    rw [Nat.add_div_of_dvd_left hd]
    rcases h2 with ⟨r, hr⟩
    rw [hr, Nat.add_mul_mod_self_left]
  have hpop_N : bitPopcount (y + 2 ^ N) N = bitPopcount y N := by
    unfold bitPopcount
    exact Finset.sum_congr rfl fun j hj => hbit_lt j (Finset.mem_range.mp hj)
  -- Split range (N + 2) = range N ∪ {N, N + 1}
  have hrange2 : Finset.range (N + 2) = insert (N + 1) (insert N (Finset.range N)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert]; omega
  have hdiff_2 : PhiInvZMod (N + 2) (y + 2 ^ N) - PhiInvZMod (N + 2) y =
      - ((if natBit (y + 2 ^ N) (N + 1) = 1 then
            (2 : ZMod (2 ^ (N + 2))) ^ (N + 1) * ((3 : ZMod (2 ^ (N + 2)))⁻¹) ^ (bitPopcount (y + 2 ^ N) (N + 1) + 1) else 0) +
         (if natBit (y + 2 ^ N) N = 1 then
            (2 : ZMod (2 ^ (N + 2))) ^ N * ((3 : ZMod (2 ^ (N + 2)))⁻¹) ^ (bitPopcount y N + 1) else 0) -
         (if natBit y (N + 1) = 1 then
            (2 : ZMod (2 ^ (N + 2))) ^ (N + 1) * ((3 : ZMod (2 ^ (N + 2)))⁻¹) ^ (bitPopcount y (N + 1) + 1) else 0) -
         (if natBit y N = 1 then
            (2 : ZMod (2 ^ (N + 2))) ^ N * ((3 : ZMod (2 ^ (N + 2)))⁻¹) ^ (bitPopcount y N + 1) else 0)) := by
    unfold PhiInvZMod
    rw [hrange2, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), Finset.sum_insert (by simp), hpop_N]
    have hlow : ∑ j ∈ Finset.range N,
        (if natBit (y + 2 ^ N) j = 1 then
          (2 : ZMod (2 ^ (N + 2))) ^ j * ((3 : ZMod (2 ^ (N + 2)))⁻¹) ^ (bitPopcount (y + 2 ^ N) j + 1) else 0) =
        ∑ j ∈ Finset.range N,
        (if natBit y j = 1 then
          (2 : ZMod (2 ^ (N + 2))) ^ j * ((3 : ZMod (2 ^ (N + 2)))⁻¹) ^ (bitPopcount y j + 1) else 0) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjN := Finset.mem_range.mp hj
      have hpj : bitPopcount (y + 2 ^ N) j = bitPopcount y j := by
        unfold bitPopcount
        exact Finset.sum_congr rfl fun i hi => hbit_lt i (by have := Finset.mem_range.mp hi; omega)
      rw [hbit_lt j hjN, hpj]
    rw [hlow]
    ring
  rw [hdiff_2]
  -- Useful mod-4 facts: 2^(N+1) * x depends only on x mod 2; 2^N * x depends only on x mod 4!
  -- Specifically, in ZMod (2^(N+2)): 2^N * 3⁻¹ = 2^N * (-1) (since 3 * (-1) = -3 ≡ 1 mod 4!)
  have h2N_3inv : (2 : ZMod (2 ^ (N + 2))) ^ N * (3 : ZMod (2 ^ (N + 2)))⁻¹ =
      (2 : ZMod (2 ^ (N + 2))) ^ N * (-1 : ZMod (2 ^ (N + 2))) := by
    have hcopN : Nat.Coprime 3 (2 ^ (N + 2)) := (by decide : Nat.Coprime 3 2).pow_right (N + 2)
    have h3inv : (3 : ZMod (2 ^ (N + 2)))⁻¹ * (3 : ZMod (2 ^ (N + 2))) = 1 := by
      rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one 3 hcopN
    have h4 : (2 : ZMod (2 ^ (N + 2))) ^ N * 4 = 0 := by
      have : (2 : ZMod (2 ^ (N + 2))) ^ N * 4 = ((2 ^ (N + 2) : ℕ) : ZMod (2 ^ (N + 2))) := by
        push_cast; rw [pow_add]; ring
      rw [this, ZMod.natCast_self]
    have h3_neg1 : (2 : ZMod (2 ^ (N + 2))) ^ N * 3 = (2 : ZMod (2 ^ (N + 2))) ^ N * (-1) := by
      linear_combination h4
    calc
      (2 : ZMod (2 ^ (N + 2))) ^ N * (3 : ZMod (2 ^ (N + 2)))⁻¹
          = (2 : ZMod (2 ^ (N + 2))) ^ N * (-1) * (-1) * (3 : ZMod (2 ^ (N + 2)))⁻¹ := by ring
      _ = (2 : ZMod (2 ^ (N + 2))) ^ N * 3 * (-1) * (3 : ZMod (2 ^ (N + 2)))⁻¹ := by rw [← h3_neg1]
      _ = (2 : ZMod (2 ^ (N + 2))) ^ N * (-1) * ((3 : ZMod (2 ^ (N + 2)))⁻¹ * 3) := by ring
      _ = (2 : ZMod (2 ^ (N + 2))) ^ N * (-1) := by rw [h3inv, mul_one]
  have h2N_3inv_pow : ∀ k : ℕ,
      (2 : ZMod (2 ^ (N + 2))) ^ N * ((3 : ZMod (2 ^ (N + 2)))⁻¹) ^ k =
      (2 : ZMod (2 ^ (N + 2))) ^ N * (-1 : ZMod (2 ^ (N + 2))) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ ((3 : ZMod (2 ^ (N + 2)))⁻¹) k, pow_succ (-1 : ZMod (2 ^ (N + 2))) k,
          ← mul_assoc, ih]
      calc
        (2 : ZMod (2 ^ (N + 2))) ^ N * (-1 : ZMod (2 ^ (N + 2))) ^ k * (3 : ZMod (2 ^ (N + 2)))⁻¹
            = ((2 : ZMod (2 ^ (N + 2))) ^ N * (3 : ZMod (2 ^ (N + 2)))⁻¹) * (-1 : ZMod (2 ^ (N + 2))) ^ k := by ring
        _ = ((2 : ZMod (2 ^ (N + 2))) ^ N * (-1 : ZMod (2 ^ (N + 2)))) * (-1 : ZMod (2 ^ (N + 2))) ^ k := by rw [h2N_3inv]
        _ = (2 : ZMod (2 ^ (N + 2))) ^ N * ((-1 : ZMod (2 ^ (N + 2))) ^ k * (-1)) := by ring
  have h2N1_3inv_pow : ∀ k : ℕ,
      (2 : ZMod (2 ^ (N + 2))) ^ (N + 1) * ((3 : ZMod (2 ^ (N + 2)))⁻¹) ^ k =
      (2 : ZMod (2 ^ (N + 2))) ^ (N + 1) := by
    intro k
    have h2 : (2 : ZMod (2 ^ (N + 2))) ^ (N + 1) * 2 = 0 := by
      have : (2 : ZMod (2 ^ (N + 2))) ^ (N + 1) * 2 = ((2 ^ (N + 2) : ℕ) : ZMod (2 ^ (N + 2))) := by
        rw [show N + 2 = (N + 1) + 1 by rfl, pow_succ 2 (N + 1)]; push_cast; rfl
      rw [this, ZMod.natCast_self]
    have hneg : (2 : ZMod (2 ^ (N + 2))) ^ (N + 1) * (-1) = (2 : ZMod (2 ^ (N + 2))) ^ (N + 1) := by
      linear_combination -h2
    have hpow : (2 : ZMod (2 ^ (N + 2))) ^ (N + 1) * (-1 : ZMod (2 ^ (N + 2))) ^ k =
        (2 : ZMod (2 ^ (N + 2))) ^ (N + 1) := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ (-1 : ZMod (2 ^ (N + 2))) k, ← mul_assoc, ih, hneg]
    calc
      (2 : ZMod (2 ^ (N + 2))) ^ (N + 1) * ((3 : ZMod (2 ^ (N + 2)))⁻¹) ^ k
          = 2 * ((2 : ZMod (2 ^ (N + 2))) ^ N * ((3 : ZMod (2 ^ (N + 2)))⁻¹) ^ k) := by
            rw [pow_succ (2 : ZMod (2 ^ (N + 2))) N]; ring
      _ = 2 * ((2 : ZMod (2 ^ (N + 2))) ^ N * (-1 : ZMod (2 ^ (N + 2))) ^ k) := by rw [h2N_3inv_pow]
      _ = (2 : ZMod (2 ^ (N + 2))) ^ (N + 1) * (-1 : ZMod (2 ^ (N + 2))) ^ k := by
            rw [pow_succ (2 : ZMod (2 ^ (N + 2))) N]; ring
      _ = (2 : ZMod (2 ^ (N + 2))) ^ (N + 1) := hpow
  -- Case split on (bit N of y, bit (N+1) of y) ∈ {0, 1} × {0, 1}
  set q := y / 2 ^ N
  have hbitN_y : natBit y N = q % 2 := rfl
  have hbitN_y1 : natBit (y + 2 ^ N) N = (q + 1) % 2 := by
    unfold natBit
    rw [Nat.add_div_right _ (by positivity)]
  have hbitN1_y : natBit y (N + 1) = (q / 2) % 2 := by
    unfold natBit
    rw [pow_succ 2 N, ← Nat.div_div_eq_div_mul]
  have hbitN1_y1 : natBit (y + 2 ^ N) (N + 1) = ((q + 1) / 2) % 2 := by
    unfold natBit
    rw [pow_succ 2 N, ← Nat.div_div_eq_div_mul, Nat.add_div_right _ (by positivity)]
  have h2N_2N1 : (2 : ZMod (2 ^ (N + 2))) ^ (N + 1) = 2 * (2 : ZMod (2 ^ (N + 2))) ^ N := by
    rw [pow_succ (2 : ZMod (2 ^ (N + 2))) N]; ring
  have hq4 : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hq4 with h0 | h1 | h2 | h3
  · -- q ≡ 0 (mod 4): bit N: 0 → 1, bit N+1: 0 → 0
    have hb1 : natBit y N = 0 := by rw [hbitN_y]; omega
    have hb2 : natBit (y + 2 ^ N) N = 1 := by rw [hbitN_y1]; omega
    have hb3 : natBit y (N + 1) = 0 := by rw [hbitN1_y]; omega
    have hb4 : natBit (y + 2 ^ N) (N + 1) = 0 := by rw [hbitN1_y1]; omega
    simp only [hb1, hb2, hb3, hb4, zero_ne_one, ite_true, ite_false, zero_add, sub_zero, h2N_3inv_pow]
    rw [pow_succ (-1 : ZMod (2 ^ (N + 2))) (bitPopcount y N)]
    ring
  · -- q ≡ 1 (mod 4): bit N: 1 → 0, bit N+1: 0 → 1
    have hb1 : natBit y N = 1 := by rw [hbitN_y]; omega
    have hb2 : natBit (y + 2 ^ N) N = 0 := by rw [hbitN_y1]; omega
    have hb3 : natBit y (N + 1) = 0 := by rw [hbitN1_y]; omega
    have hb4 : natBit (y + 2 ^ N) (N + 1) = 1 := by rw [hbitN1_y1]; omega
    simp only [hb1, hb2, hb3, hb4, zero_ne_one, ite_true, ite_false, add_zero, sub_zero,
      h2N_3inv_pow, h2N1_3inv_pow]
    have h4 : (2 : ZMod (2 ^ (N + 2))) ^ N * 4 = 0 := by
      have : (2 : ZMod (2 ^ (N + 2))) ^ N * 4 = ((2 ^ (N + 2) : ℕ) : ZMod (2 ^ (N + 2))) := by
        push_cast; rw [pow_add (2 : ZMod (2 ^ (N + 2))) N 2]; ring
      rw [this, ZMod.natCast_self]
    have hparity : (-1 : ZMod (2 ^ (N + 2))) ^ bitPopcount y N = 1 ∨
        (-1 : ZMod (2 ^ (N + 2))) ^ bitPopcount y N = -1 := by
      rcases Nat.even_or_odd (bitPopcount y N) with he | ho
      · left; exact he.neg_one_pow
      · right; exact ho.neg_one_pow
    rw [pow_succ (-1 : ZMod (2 ^ (N + 2))) (bitPopcount y N), h2N_2N1]
    rcases hparity with hp | hp <;> rw [hp]
    · linear_combination -h4
    · ring
  · -- q ≡ 2 (mod 4): bit N: 0 → 1, bit N+1: 1 → 1
    have hb1 : natBit y N = 0 := by rw [hbitN_y]; omega
    have hb2 : natBit (y + 2 ^ N) N = 1 := by rw [hbitN_y1]; omega
    have hb3 : natBit y (N + 1) = 1 := by rw [hbitN1_y]; omega
    have hb4 : natBit (y + 2 ^ N) (N + 1) = 1 := by rw [hbitN1_y1]; omega
    simp only [hb1, hb2, hb3, hb4, zero_ne_one, ite_true, ite_false, sub_zero,
      h2N_3inv_pow, h2N1_3inv_pow]
    rw [pow_succ (-1 : ZMod (2 ^ (N + 2))) (bitPopcount y N)]
    ring
  · -- q ≡ 3 (mod 4): bit N: 1 → 0, bit N+1: 1 → 0
    have hb1 : natBit y N = 1 := by rw [hbitN_y]; omega
    have hb2 : natBit (y + 2 ^ N) N = 0 := by rw [hbitN_y1]; omega
    have hb3 : natBit y (N + 1) = 1 := by rw [hbitN1_y]; omega
    have hb4 : natBit (y + 2 ^ N) (N + 1) = 0 := by rw [hbitN1_y1]; omega
    simp only [hb1, hb2, hb3, hb4, zero_ne_one, ite_true, ite_false, add_zero, zero_sub,
      h2N_3inv_pow, h2N1_3inv_pow]
    have h4 : (2 : ZMod (2 ^ (N + 2))) ^ N * 4 = 0 := by
      have : (2 : ZMod (2 ^ (N + 2))) ^ N * 4 = ((2 ^ (N + 2) : ℕ) : ZMod (2 ^ (N + 2))) := by
        push_cast; rw [pow_add (2 : ZMod (2 ^ (N + 2))) N 2]; ring
      rw [this, ZMod.natCast_self]
    have hparity : (-1 : ZMod (2 ^ (N + 2))) ^ bitPopcount y N = 1 ∨
        (-1 : ZMod (2 ^ (N + 2))) ^ bitPopcount y N = -1 := by
      rcases Nat.even_or_odd (bitPopcount y N) with he | ho
      · left; exact he.neg_one_pow
      · right; exact ho.neg_one_pow
    rw [pow_succ (-1 : ZMod (2 ^ (N + 2))) (bitPopcount y N), h2N_2N1]
    rcases hparity with hp | hp <;> rw [hp]
    · ring
    · linear_combination h4

/-- **Headline Theorem 4 (`Wave 293-Claude-2` Theorems 1.1 & 1.3 — 2-adic Isometry & Thue–Morse Sign Law):**
For the truncated Bernstein–Lagarias conjugacy `PhiMod M` (bridged directly to frozen `Collatz.iter`):
1. Exact 2-adic isometry: `2^k ∣ (PhiMod M x - PhiMod M x') ↔ 2^k ∣ (x - x')` (`k ≤ M`).
2. `PhiMod M x ≡ x [ZMOD 4]` (`2 ≤ M`).
3. Exact Thue–Morse sign law: for `N + 2 ≤ M` and all `x, u : ℤ`,
   `PhiMod M (x + 2^N * u) - PhiMod M x ≡ 2^N * u * (-1)^{oddCount x N} [ZMOD 2^{N+2}]`.
4. Exact inverse sign law: for `N + 2 ≤ M` and all `y : ℕ`,
   `((PhiInvZMod M (y + 2^N)).val : ℤ) - ((PhiInvZMod M y).val : ℤ) ≡ 2^N * (-1)^{bitPopcount y N} [ZMOD 2^{N+2}]`. -/
theorem theorem_bernstein_lagarias_isometry_and_thue_morse_sign :
    (∀ k M : ℕ, k ≤ M → ∀ x x' : ℤ,
      ((2 ^ k : ℕ) : ℤ) ∣ (PhiMod M x - PhiMod M x') ↔ ((2 ^ k : ℕ) : ℤ) ∣ (x - x')) ∧
    (∀ M : ℕ, 2 ≤ M → ∀ x : ℤ, PhiMod M x ≡ x [ZMOD 4]) ∧
    (∀ N M : ℕ, N + 2 ≤ M → ∀ x u : ℤ,
      PhiMod M (x + ((2 ^ N : ℕ) : ℤ) * u) - PhiMod M x ≡
        ((2 ^ N : ℕ) : ℤ) * u * (-1 : ℤ) ^ (oddCount x N) [ZMOD ((2 ^ (N + 2) : ℕ) : ℤ)]) ∧
    (∀ N M : ℕ, N + 2 ≤ M → ∀ y : ℕ,
      ((PhiInvZMod M (y + 2 ^ N)).val : ℤ) - ((PhiInvZMod M y).val : ℤ) ≡
        ((2 ^ N : ℕ) : ℤ) * (-1 : ℤ) ^ (bitPopcount y N) [ZMOD ((2 ^ (N + 2) : ℕ) : ℤ)]) := by
  refine ⟨fun k M hk x x' => PhiMod_isometry_iff hk x x',
    fun M hM x => PhiMod_mod_four hM x,
    fun N M hNM x u => PhiMod_sub_of_shift hNM x u,
    fun N M hNM y => ?_⟩
  have h := PhiInvZMod_shift_sign hNM y
  rw [Int.modEq_iff_dvd]
  simpa using dvd_neg.mpr h

/-! ============================================================================================
## SECTION 5 — MAHLER PARITY-READOUT THEOREM `M` & EXACT VALUATION LAW (`Wave 293-Claude-2` §1.5–1.6)
============================================================================================ -/

/-- Dyadic operator polynomial `D_i = X^{2^i} - 1 ∈ ℤ[X]`. -/
noncomputable def dyadicPoly (i : ℕ) : ℤ[X] :=
  (Polynomial.X : ℤ[X]) ^ (2 ^ i) - 1

private lemma shiftAct_dyadic (i : ℕ) (f : ℤ → ℤ) :
    shiftAct (dyadicPoly i) f = dyadicOp i f :=
  shiftAct_dyadic_raw i f

/-- Operator ideal `J_t = (2^{t + 2 - i} D_i : 0 ≤ i ≤ t) ⊂ ℤ[X]` from Lemma 1.5. -/
noncomputable def opIdealJ (t : ℕ) : Ideal ℤ[X] :=
  Ideal.span {P : ℤ[X] | ∃ i ≤ t, P = Polynomial.C ((2 : ℤ) ^ (t + 2 - i)) * dyadicPoly i}

/-- Coarse operator ideal `I_t = (2^{t - i} D_i : 0 ≤ i ≤ t) ⊂ ℤ[X]`. -/
noncomputable def opIdealI (t : ℕ) : Ideal ℤ[X] :=
  Ideal.span {P : ℤ[X] | ∃ i ≤ t, P = Polynomial.C ((2 : ℤ) ^ (t - i)) * dyadicPoly i}

private lemma dyadicPoly_succ (i : ℕ) :
    dyadicPoly (i + 1) = (dyadicPoly i) ^ 2 + 2 * dyadicPoly i := by
  unfold dyadicPoly
  rw [pow_succ, pow_mul]
  ring

private lemma opIdealJ_mem_gen {t i : ℕ} (hi : i ≤ t) :
    Polynomial.C ((2 : ℤ) ^ (t + 2 - i)) * dyadicPoly i ∈ opIdealJ t :=
  Ideal.subset_span ⟨i, hi, rfl⟩

private lemma opIdealI_mem_gen {t i : ℕ} (hi : i ≤ t) :
    Polynomial.C ((2 : ℤ) ^ (t - i)) * dyadicPoly i ∈ opIdealI t :=
  Ideal.subset_span ⟨i, hi, rfl⟩

private lemma two_mul_I_mul_J_le {t : ℕ} {r j : ℤ[X]} (_hr : r ∈ opIdealI t) (hj : j ∈ opIdealJ t) :
    2 * r * j ∈ opIdealJ (t + 1) := by
  -- 2 * (2^{t-i} D_i) * (2^{t+2-i'} D_{i'}) = (2^{t+3-i'} D_{i'}) * (2^{t-i} D_i) ∈ J_{t+1}
  have hgen : ∀ x ∈ opIdealJ t, 2 * x ∈ opIdealJ (t + 1) := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, hi, rfl⟩
      have hexp : t + 1 + 2 - i = (t + 2 - i) + 1 := by omega
      have hmem := opIdealJ_mem_gen (t := t + 1) (i := i) (by omega)
      rw [hexp, pow_succ', map_mul, map_ofNat, mul_assoc] at hmem
      exact hmem
    · simp
    · intro a b _ _ ha hb; rw [mul_add]; exact (opIdealJ (t + 1)).add_mem ha hb
    · intro c a _ ha; rw [smul_eq_mul, ← mul_assoc, mul_comm 2 c, mul_assoc]; exact (opIdealJ (t + 1)).mul_mem_left c ha
  have h2j := hgen j hj
  have hrew : 2 * r * j = (2 * j) * r := by ring
  rw [hrew]
  exact (opIdealJ (t + 1)).mul_mem_right r h2j

private lemma sq_J_mem_J_succ {t : ℕ} {j : ℤ[X]} (hj : j ∈ opIdealJ t) :
    j ^ 2 ∈ opIdealJ (t + 1) := by
  have h2 : 2 * j ∈ opIdealJ (t + 1) := by
    have hgen : ∀ x ∈ opIdealJ t, 2 * x ∈ opIdealJ (t + 1) := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, hi, rfl⟩
        have hexp : t + 1 + 2 - i = (t + 2 - i) + 1 := by omega
        have hmem := opIdealJ_mem_gen (t := t + 1) (i := i) (by omega)
        rw [hexp, pow_succ', map_mul, map_ofNat, mul_assoc] at hmem
        exact hmem
      · simp
      · intro a b _ _ ha hb; rw [mul_add]; exact (opIdealJ (t + 1)).add_mem ha hb
      · intro c a _ ha; rw [smul_eq_mul, ← mul_assoc, mul_comm 2 c, mul_assoc]; exact (opIdealJ (t + 1)).mul_mem_left c ha
    exact hgen j hj
  -- In fact j ∈ (2) * ℤ[X], so j^2 = (2 * j') * j ∈ J_{t+1}
  have hJ_even : ∀ x ∈ opIdealJ t, ∃ y : ℤ[X], x = 2 * y := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, hi, rfl⟩
      have hexp : t + 2 - i = (t + 1 - i) + 1 := by omega
      refine ⟨Polynomial.C ((2 : ℤ) ^ (t + 1 - i)) * dyadicPoly i, ?_⟩
      rw [hexp, pow_succ', map_mul, map_ofNat, mul_assoc]
    · exact ⟨0, by ring⟩
    · rintro _ _ _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩; exact ⟨y₁ + y₂, by ring⟩
    · rintro c _ _ ⟨y, rfl⟩; exact ⟨c * y, by simp [smul_eq_mul]; ring⟩
  rcases hJ_even j hj with ⟨y, hy⟩
  have hsq : j ^ 2 = (2 * j) * y := by rw [sq]; conv_rhs => rw [mul_comm 2 j, mul_assoc, ← hy]
  rw [hsq]
  exact (opIdealJ (t + 1)).mul_mem_right y h2

/-- **Lemma 1.5 (`Wave 293-Claude-2` — Exact Operator Congruence in `ℤ[X]`):**
For every `t ≥ 2`, setting `R_t = D_t + 2 D_{t-1} + ε_t · 4 D_{t-2} D_{t-1} - 8 D_{t-2}`
(`ε_2 = -1`, `ε_t = +1` for `t ≥ 3`), we have `(X - 1)^{2^t} - R_t ∈ J_t`. -/
private lemma operator_congruence_lemma15 (t : ℕ) (ht : 2 ≤ t) :
    (Polynomial.X - 1 : ℤ[X]) ^ (2 ^ t) -
      (dyadicPoly t + 2 * dyadicPoly (t - 1) +
        (if t = 2 then (-4 : ℤ[X]) else 4) * dyadicPoly (t - 2) * dyadicPoly (t - 1) -
        8 * dyadicPoly (t - 2)) ∈ opIdealJ t := by
  induction t, ht using Nat.le_induction with
  | base =>
    -- t = 2: exact algebraic identity (X - 1)^4 = D_2 + 2 D_1 - 4 D_0 D_1 - 8 D_0!
    have hexact : (Polynomial.X - 1 : ℤ[X]) ^ (2 ^ 2) -
        (dyadicPoly 2 + 2 * dyadicPoly 1 + (-4 : ℤ[X]) * dyadicPoly 0 * dyadicPoly 1 -
          8 * dyadicPoly 0) = 0 := by
      unfold dyadicPoly
      ring
    simp only [ite_true, show 2 - 1 = 1 by rfl, show 2 - 2 = 0 by rfl, hexact]
    exact (opIdealJ 2).zero_mem
  | succ t ht ih =>
    set R := dyadicPoly t + 2 * dyadicPoly (t - 1) +
      (if t = 2 then (-4 : ℤ[X]) else 4) * dyadicPoly (t - 2) * dyadicPoly (t - 1) -
      8 * dyadicPoly (t - 2)
    set R' := dyadicPoly (t + 1) + 2 * dyadicPoly t +
      4 * dyadicPoly (t - 1) * dyadicPoly t - 8 * dyadicPoly (t - 1)
    have hR_I : R ∈ opIdealI t := by
      have h1 : dyadicPoly t ∈ opIdealI t := by
        simpa using opIdealI_mem_gen (t := t) (i := t) le_rfl
      have h2 : 2 * dyadicPoly (t - 1) ∈ opIdealI t := by
        have hm := opIdealI_mem_gen (t := t) (i := t - 1) (by omega)
        have : t - (t - 1) = 1 := by omega
        rw [this, pow_one, map_ofNat] at hm
        exact hm
      have h3 : (if t = 2 then (-4 : ℤ[X]) else 4) * dyadicPoly (t - 2) * dyadicPoly (t - 1) ∈ opIdealI t := by
        have hm := opIdealI_mem_gen (t := t) (i := t - 2) (by omega)
        have : t - (t - 2) = 2 := by omega
        rw [this, show ((2 : ℤ) ^ 2) = 4 by norm_num, map_ofNat] at hm
        by_cases ht2 : t = 2
        · have hrew : (if t = 2 then (-4 : ℤ[X]) else 4) * dyadicPoly (t - 2) * dyadicPoly (t - 1) =
              (-dyadicPoly (t - 1)) * (4 * dyadicPoly (t - 2)) := by simp only [ht2, ite_true]; ring
          rw [hrew]; exact (opIdealI t).mul_mem_left _ hm
        · simp only [ht2, ite_false]
          exact (opIdealI t).mul_mem_right _ hm
      have h4 : 8 * dyadicPoly (t - 2) ∈ opIdealI t := by
        have hm := opIdealI_mem_gen (t := t) (i := t - 2) (by omega)
        have : t - (t - 2) = 2 := by omega
        rw [this, show ((2 : ℤ) ^ 2) = 4 by norm_num, map_ofNat] at hm
        have : (8 : ℤ[X]) * dyadicPoly (t - 2) = 2 * (4 * dyadicPoly (t - 2)) := by ring
        rw [this]; exact (opIdealI t).mul_mem_left _ hm
      exact (opIdealI t).sub_mem ((opIdealI t).add_mem ((opIdealI t).add_mem h1 h2) h3) h4
    set j := (Polynomial.X - 1 : ℤ[X]) ^ (2 ^ t) - R
    have hj_J : j ∈ opIdealJ t := ih
    have hsq_eq : (Polynomial.X - 1 : ℤ[X]) ^ (2 ^ (t + 1)) - R' =
        (R ^ 2 - R') + 2 * R * j + j ^ 2 := by
      have hpow : (Polynomial.X - 1 : ℤ[X]) ^ (2 ^ (t + 1)) = ((Polynomial.X - 1 : ℤ[X]) ^ (2 ^ t)) ^ 2 := by
        rw [pow_succ, pow_mul]
      have hRj : (Polynomial.X - 1 : ℤ[X]) ^ (2 ^ t) = R + j := by dsimp [j]; ring
      rw [hpow, hRj]; ring
    have ht1_ne2 : t + 1 ≠ 2 := by omega
    have hsub1 : t + 1 - 1 = t := by omega
    have hsub2 : t + 1 - 2 = t - 1 := by omega
    simp only [ht1_ne2, ite_false, hsub1, hsub2]
    change (Polynomial.X - 1 : ℤ[X]) ^ (2 ^ (t + 1)) - R' ∈ opIdealJ (t + 1)
    rw [hsq_eq]
    have hterm2 := two_mul_I_mul_J_le hR_I hj_J
    have hterm3 := sq_J_mem_J_succ hj_J
    -- Show R^2 - R' ∈ J_{t+1}
    have hR2_mem : R ^ 2 - R' ∈ opIdealJ (t + 1) := by
      have hDt : (8 : ℤ[X]) * dyadicPoly t ∈ opIdealJ (t + 1) := by
        have hm := opIdealJ_mem_gen (t := t + 1) (i := t) (by omega)
        have : t + 1 + 2 - t = 3 := by omega
        rw [this, show ((2 : ℤ) ^ 3) = 8 by norm_num, map_ofNat] at hm; exact hm
      have hDt1 : (16 : ℤ[X]) * dyadicPoly (t - 1) ∈ opIdealJ (t + 1) := by
        have hm := opIdealJ_mem_gen (t := t + 1) (i := t - 1) (by omega)
        have : t + 1 + 2 - (t - 1) = 4 := by omega
        rw [this, show ((2 : ℤ) ^ 4) = 16 by norm_num, map_ofNat] at hm; exact hm
      have hDt2 : (32 : ℤ[X]) * dyadicPoly (t - 2) ∈ opIdealJ (t + 1) := by
        have hm := opIdealJ_mem_gen (t := t + 1) (i := t - 2) (by omega)
        have : t + 1 + 2 - (t - 2) = 5 := by omega
        rw [this, show ((2 : ℤ) ^ 5) = 32 by norm_num, map_ofNat] at hm; exact hm
      set A := dyadicPoly t
      set B := 2 * dyadicPoly (t - 1)
      set ε : ℤ[X] := if t = 2 then (-1 : ℤ[X]) else 1
      set C := 4 * ε * dyadicPoly (t - 2) * dyadicPoly (t - 1)
      set F := -8 * dyadicPoly (t - 2)
      have hR_def : R = A + B + C + F := by
        dsimp only [R, A, B, C, F, ε]
        by_cases h : t = 2 <;> simp [h] <;> ring
      have hA2 : A ^ 2 = dyadicPoly (t + 1) - 2 * dyadicPoly t := by
        dsimp only [A]; rw [dyadicPoly_succ t]; ring
      have hB2 : B ^ 2 = 4 * dyadicPoly t - 8 * dyadicPoly (t - 1) := by
        dsimp only [B]
        have hsucc : dyadicPoly t = (dyadicPoly (t - 1)) ^ 2 + 2 * dyadicPoly (t - 1) := by
          have : t = (t - 1) + 1 := by omega
          conv_lhs => rw [this]
          exact dyadicPoly_succ (t - 1)
        rw [hsucc]; ring
      have hdecomp : R ^ 2 - R' =
          (C + F) ^ 2 + 2 * A * C + 2 * A * F + 2 * B * C + 2 * B * F := by
        rw [hR_def]
        have hAB : (A + B) ^ 2 = R' := by
          dsimp only [R']
          rw [add_sq, hA2, hB2]
          dsimp only [A, B]; ring
        linear_combination hAB
      rw [hdecomp]
      -- Each of (C+F)^2, 2AC, 2AF, 2BC, 2BF is a multiple of 8*D_t, 16*D_{t-1}, or 32*D_{t-2}!
      have hCF2 : (C + F) ^ 2 ∈ opIdealJ (t + 1) := by
        -- 16 * D_{t-2}^2 = 16 * (D_{t-1} - 2 D_{t-2}) = 16 D_{t-1} - 32 D_{t-2} ∈ J_{t+1}
        have hD2_sq : (16 : ℤ[X]) * (dyadicPoly (t - 2)) ^ 2 ∈ opIdealJ (t + 1) := by
          have hsucc : dyadicPoly (t - 1) = (dyadicPoly (t - 2)) ^ 2 + 2 * dyadicPoly (t - 2) := by
            have : t - 1 = (t - 2) + 1 := by omega
            conv_lhs => rw [this]
            exact dyadicPoly_succ (t - 2)
          have heq : (16 : ℤ[X]) * (dyadicPoly (t - 2)) ^ 2 =
              16 * dyadicPoly (t - 1) - 32 * dyadicPoly (t - 2) := by
            rw [hsucc]; ring
          rw [heq]; exact (opIdealJ (t + 1)).sub_mem hDt1 hDt2
        have hfac : (C + F) ^ 2 =
            (ε * dyadicPoly (t - 1) - 2) ^ 2 * (16 * (dyadicPoly (t - 2)) ^ 2) := by
          dsimp [C, F]; ring
        rw [hfac]; exact (opIdealJ (t + 1)).mul_mem_left _ hD2_sq
      have h2AC : 2 * A * C ∈ opIdealJ (t + 1) := by
        have hfac : 2 * A * C = (ε * dyadicPoly (t - 2) * dyadicPoly (t - 1)) * (8 * dyadicPoly t) := by
          dsimp [A, C]; ring
        rw [hfac]; exact (opIdealJ (t + 1)).mul_mem_left _ hDt
      have h2AF : 2 * A * F ∈ opIdealJ (t + 1) := by
        have hfac : 2 * A * F = (-2 * dyadicPoly (t - 2)) * (8 * dyadicPoly t) := by
          dsimp [A, F]; ring
        rw [hfac]; exact (opIdealJ (t + 1)).mul_mem_left _ hDt
      have h2BC : 2 * B * C ∈ opIdealJ (t + 1) := by
        have hfac : 2 * B * C = (ε * dyadicPoly (t - 2) * dyadicPoly (t - 1)) * (16 * dyadicPoly (t - 1)) := by
          dsimp [B, C]; ring
        rw [hfac]; exact (opIdealJ (t + 1)).mul_mem_left _ hDt1
      have h2BF : 2 * B * F ∈ opIdealJ (t + 1) := by
        have hfac : 2 * B * F = (-dyadicPoly (t - 1)) * (32 * dyadicPoly (t - 2)) := by
          dsimp [B, F]; ring
        rw [hfac]; exact (opIdealJ (t + 1)).mul_mem_left _ hDt2
      exact (opIdealJ (t + 1)).add_mem
        ((opIdealJ (t + 1)).add_mem
          ((opIdealJ (t + 1)).add_mem ((opIdealJ (t + 1)).add_mem hCF2 h2AC) h2AF) h2BC) h2BF
    exact (opIdealJ (t + 1)).add_mem ((opIdealJ (t + 1)).add_mem hR2_mem hterm2) hterm3

private lemma shiftAct_opIdealJ_dvd {t : ℕ} {P : ℤ[X]} (hP : P ∈ opIdealJ t)
    {f : ℤ → ℤ} (hlip : ∀ i ≤ t, ∀ x : ℤ, ((2 ^ i : ℕ) : ℤ) ∣ dyadicOp i f x) (x : ℤ) :
    ((2 ^ (t + 2) : ℕ) : ℤ) ∣ shiftAct P f x := by
  refine Submodule.span_induction (p := fun Q _ => ∀ z : ℤ, ((2 ^ (t + 2) : ℕ) : ℤ) ∣ shiftAct Q f z)
    ?_ ?_ ?_ ?_ hP x
  · rintro _ ⟨i, hi, rfl⟩ z
    rw [shiftAct_C_mul, shiftAct_dyadic]
    rcases hlip i hi z with ⟨m, hm⟩
    rw [hm]
    refine ⟨m, ?_⟩
    have hexp : (t + 2 - i) + i = t + 2 := by omega
    push_cast
    rw [← mul_assoc, ← pow_add, hexp]
  · intro z; rw [shiftAct_zero]; exact dvd_zero _
  · intro a b _ _ ha hb z; rw [shiftAct_add]; exact dvd_add (ha z) (hb z)
  · intro c a _ ha z
    rw [smul_eq_mul, shiftAct_mul]
    exact shiftAct_dvd_of_dvd c (shiftAct a f) _ ha z

/-- **Theorem M0 (`Wave 293-Claude-2` — General 2-adic Isometry Parity Readout):**
For any `f : ℤ → ℤ` and `κ : ℕ → ℤ → ℕ` such that for all `i ≤ t` and all `x : ℤ`,
`dyadicOp i f x ≡ 2^i * (1 + 2 * κ i x) [ZMOD 2^{i+2}]`, we have for every `t ≥ 1` and `x : ℤ`:
`diffOp^[2^t] f x ≡ 2^{t+1} * (κ t x + κ (t - 1) x) [ZMOD 2^{t+2}]`. -/
theorem theorem_M0_general_isometry_readout {t : ℕ} (ht : 1 ≤ t)
    {f : ℤ → ℤ} {κ : ℕ → ℤ → ℕ}
    (hiso : ∀ i ≤ t, ∀ x : ℤ,
      dyadicOp i f x ≡ ((2 ^ i : ℕ) : ℤ) * (1 + 2 * (κ i x : ℤ)) [ZMOD ((2 ^ (i + 2) : ℕ) : ℤ)])
    (x : ℤ) :
    diffOp^[2 ^ t] f x ≡
      ((2 ^ (t + 1) : ℕ) : ℤ) * ((κ t x : ℤ) + (κ (t - 1) x : ℤ)) [ZMOD ((2 ^ (t + 2) : ℕ) : ℤ)] := by
  have hlip : ∀ i ≤ t, ∀ z : ℤ, ((2 ^ i : ℕ) : ℤ) ∣ dyadicOp i f z := by
    intro i hi z
    have h := hiso i hi z
    rw [Int.modEq_iff_dvd] at h
    have hpow : ((2 ^ i : ℕ) : ℤ) ∣ ((2 ^ (i + 2) : ℕ) : ℤ) := by
      exact_mod_cast pow_dvd_pow 2 (by omega : i ≤ i + 2)
    have h1 := dvd_trans hpow h
    have h2 : ((2 ^ i : ℕ) : ℤ) ∣ (((2 ^ i : ℕ) : ℤ) * (1 + 2 * (κ i z : ℤ))) := dvd_mul_right _ _
    have := dvd_sub h2 h1
    rwa [sub_sub_cancel] at this
  by_cases ht1 : t = 1
  · subst ht1
    have h2 : diffOp^[2 ^ 1] f x = dyadicOp 1 f x - 2 * dyadicOp 0 f x := by
      simp [diffOp, dyadicOp]; ring
    rw [h2]
    have hd1 := hiso 1 (by omega) x
    have hd0' : 2 * dyadicOp 0 f x ≡ 2 * (1 + 2 * (κ 0 x : ℤ)) [ZMOD 8] := by
      have h0 := hiso 0 (by omega) x
      rw [Int.modEq_iff_dvd] at h0 ⊢
      rcases h0 with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      push_cast at hm
      linarith
    have hsub := hd1.sub hd0'
    refine hsub.trans ?_
    rw [Int.modEq_iff_dvd]
    refine ⟨(κ 0 x : ℤ), ?_⟩
    push_cast
    ring
  · have ht2 : 2 ≤ t := by omega
    have hcong := operator_congruence_lemma15 t ht2
    have hdvdJ := shiftAct_opIdealJ_dvd hcong hlip x
    rw [shiftAct_sub, shiftAct_X_sub_one_pow] at hdvdJ
    have hmain : diffOp^[2 ^ t] f x ≡
        shiftAct (dyadicPoly t + 2 * dyadicPoly (t - 1) +
          (if t = 2 then (-4 : ℤ[X]) else 4) * dyadicPoly (t - 2) * dyadicPoly (t - 1) -
          8 * dyadicPoly (t - 2)) f x [ZMOD ((2 ^ (t + 2) : ℕ) : ℤ)] :=
      (Int.modEq_iff_dvd.mpr hdvdJ).symm
    refine hmain.trans ?_
    rw [shiftAct_sub, shiftAct_add, shiftAct_add,
        show (2 : ℤ[X]) = Polynomial.C 2 by simp, shiftAct_C_mul,
        show (8 : ℤ[X]) = Polynomial.C 8 by simp, shiftAct_C_mul,
        shiftAct_dyadic, shiftAct_dyadic, shiftAct_dyadic]
    -- Term 1: D_t f x ≡ 2^t + 2^{t+1} κ_t (mod 2^{t+2})
    have hT1 : dyadicOp t f x ≡ ((2 ^ t : ℕ) : ℤ) + ((2 ^ (t + 1) : ℕ) : ℤ) * (κ t x : ℤ)
        [ZMOD ((2 ^ (t + 2) : ℕ) : ℤ)] := by
      have h := hiso t le_rfl x
      have hrhs : ((2 ^ t : ℕ) : ℤ) * (1 + 2 * (κ t x : ℤ)) =
          ((2 ^ t : ℕ) : ℤ) + ((2 ^ (t + 1) : ℕ) : ℤ) * (κ t x : ℤ) := by
        push_cast; rw [pow_succ]; ring
      rwa [hrhs] at h
    -- Term 2: 2 * D_{t-1} f x ≡ 2^t + 2^{t+1} κ_{t-1} (mod 2^{t+2})
    have hT2 : 2 * dyadicOp (t - 1) f x ≡
        ((2 ^ t : ℕ) : ℤ) + ((2 ^ (t + 1) : ℕ) : ℤ) * (κ (t - 1) x : ℤ)
        [ZMOD ((2 ^ (t + 2) : ℕ) : ℤ)] := by
      have h := hiso (t - 1) (by omega) x
      rw [Int.modEq_iff_dvd] at h ⊢
      rcases h with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have he1 : t - 1 + 2 = t + 1 := by omega
      have he2 : t - 1 + 1 = t := by omega
      have hpow1 : ((2 ^ (t + 2) : ℕ) : ℤ) = 2 * ((2 ^ (t - 1 + 2) : ℕ) : ℤ) := by
        rw [he1]; push_cast; rw [pow_succ']
      have hpow2 : ((2 ^ t : ℕ) : ℤ) = 2 * ((2 ^ (t - 1) : ℕ) : ℤ) := by
        have ht_eq : t = (t - 1) + 1 := by omega
        calc
          ((2 ^ t : ℕ) : ℤ) = ((2 ^ ((t - 1) + 1) : ℕ) : ℤ) := by rw [← ht_eq]
          _ = 2 * ((2 ^ (t - 1) : ℕ) : ℤ) := by push_cast; rw [pow_succ']
      have hpow3 : ((2 ^ (t + 1) : ℕ) : ℤ) = 4 * ((2 ^ (t - 1) : ℕ) : ℤ) := by
        rw [show t + 1 = (t - 1) + 2 by omega]; push_cast; rw [pow_add]; ring
      rw [hpow1, hpow2, hpow3]
      linarith
    -- Term 3: ±4 * D_{t-2} (D_{t-1} f) x ≡ 0 (mod 2^{t+2})
    have hT3 : shiftAct ((if t = 2 then (-4 : ℤ[X]) else 4) * dyadicPoly (t - 2) * dyadicPoly (t - 1)) f x ≡
        0 [ZMOD ((2 ^ (t + 2) : ℕ) : ℤ)] := by
      have hdiff_t : ((2 ^ t : ℕ) : ℤ) ∣
          (dyadicOp (t - 1) f (x + 2 ^ (t - 2)) - dyadicOp (t - 1) f x) := by
        have h1 := hiso (t - 1) (by omega) (x + 2 ^ (t - 2))
        have h2 := hiso (t - 1) (by omega) x
        have hsub := h1.sub h2
        rw [Int.modEq_iff_dvd] at hsub
        have hpow_le : ((2 ^ t : ℕ) : ℤ) ∣ ((2 ^ (t - 1 + 2) : ℕ) : ℤ) := by
          exact_mod_cast pow_dvd_pow 2 (by omega : t ≤ t - 1 + 2)
        have hsub_t := dvd_trans hpow_le hsub
        have hd_rhs : ((2 ^ t : ℕ) : ℤ) ∣
            (((2 ^ (t - 1) : ℕ) : ℤ) * (1 + 2 * (κ (t - 1) (x + 2 ^ (t - 2)) : ℤ)) -
             ((2 ^ (t - 1) : ℕ) : ℤ) * (1 + 2 * (κ (t - 1) x : ℤ))) := by
          refine ⟨(κ (t - 1) (x + 2 ^ (t - 2)) : ℤ) - (κ (t - 1) x : ℤ), ?_⟩
          have h2t : ((2 ^ t : ℕ) : ℤ) = 2 * ((2 ^ (t - 1) : ℕ) : ℤ) := by
            have he : t = (t - 1) + 1 := by omega
            calc
              ((2 ^ t : ℕ) : ℤ) = ((2 ^ ((t - 1) + 1) : ℕ) : ℤ) := by rw [← he]
              _ = 2 * ((2 ^ (t - 1) : ℕ) : ℤ) := by push_cast; rw [pow_succ']
          rw [h2t]; ring
        have hres := dvd_sub hd_rhs hsub_t
        rwa [sub_sub_cancel] at hres
      have hshift_eq : shiftAct ((if t = 2 then (-4 : ℤ[X]) else 4) * dyadicPoly (t - 2) * dyadicPoly (t - 1)) f x =
          (if t = 2 then (-4 : ℤ) else 4) * (dyadicOp (t - 1) f (x + 2 ^ (t - 2)) - dyadicOp (t - 1) f x) := by
        have hinner : shiftAct (dyadicPoly (t - 2) * dyadicPoly (t - 1)) f =
            dyadicOp (t - 2) (dyadicOp (t - 1) f) := by
          ext z; rw [shiftAct_mul, shiftAct_dyadic, shiftAct_dyadic]
        rw [mul_assoc, shiftAct_mul, hinner]
        have hshift_C : ∀ (c : ℤ) (g : ℤ → ℤ), shiftAct (Polynomial.C c) g x = c * g x := by
          intro c g
          have hC0 : Polynomial.C c = Polynomial.monomial 0 c := by
            rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, mul_one]
          rw [hC0, shiftAct_monomial]; simp
        by_cases h2 : t = 2
        · simp only [h2, ite_true, show (-4 : ℤ[X]) = Polynomial.C (-4) by simp, hshift_C]
          rfl
        · simp only [h2, ite_false, show (4 : ℤ[X]) = Polynomial.C 4 by simp, hshift_C]
          rfl
      rw [hshift_eq, Int.modEq_iff_dvd, zero_sub]
      rcases hdiff_t with ⟨m, hm⟩
      rw [hm]
      have hpow : ((2 ^ (t + 2) : ℕ) : ℤ) = 4 * ((2 ^ t : ℕ) : ℤ) := by
        push_cast; rw [pow_add]; ring
      rw [hpow]
      by_cases h2 : t = 2
      · simp only [h2, ite_true]; refine ⟨m, by ring⟩
      · simp only [h2, ite_false]; refine ⟨-m, by ring⟩
    -- Term 4: 8 * D_{t-2} f x ≡ 2^{t+1} (mod 2^{t+2})
    have hT4 : 8 * dyadicOp (t - 2) f x ≡ ((2 ^ (t + 1) : ℕ) : ℤ)
        [ZMOD ((2 ^ (t + 2) : ℕ) : ℤ)] := by
      have h := hiso (t - 2) (by omega) x
      rw [Int.modEq_iff_dvd] at h ⊢
      rcases h with ⟨m, hm⟩
      refine ⟨2 * m - (κ (t - 2) x : ℤ), ?_⟩
      have he1 : t - 2 + 2 = t := by omega
      have hpow1 : ((2 ^ (t + 2) : ℕ) : ℤ) = 4 * ((2 ^ (t - 2 + 2) : ℕ) : ℤ) := by
        rw [he1]; push_cast; rw [pow_add]; ring
      have hpow2 : ((2 ^ (t + 1) : ℕ) : ℤ) = 8 * ((2 ^ (t - 2) : ℕ) : ℤ) := by
        rw [show t + 1 = (t - 2) + 3 by omega]; push_cast; rw [pow_add]; ring
      have hpow3 : ((2 ^ (t + 2) : ℕ) : ℤ) = 16 * ((2 ^ (t - 2) : ℕ) : ℤ) := by
        rw [show t + 2 = (t - 2) + 4 by omega]; push_cast; rw [pow_add]; ring
      have hmul : 8 * (((2 ^ (t - 2) : ℕ) : ℤ) * (1 + 2 * (κ (t - 2) x : ℤ)) - dyadicOp (t - 2) f x) =
          8 * (((2 ^ (t - 2 + 2) : ℕ) : ℤ) * m) := congrArg (8 * ·) hm
      have hrhs : ((2 ^ (t + 2) : ℕ) : ℤ) * (2 * m - (κ (t - 2) x : ℤ)) =
          8 * (((2 ^ (t - 2 + 2) : ℕ) : ℤ) * m) - 16 * ((2 ^ (t - 2) : ℕ) : ℤ) * (κ (t - 2) x : ℤ) := by
        linear_combination 2 * m * hpow1 - (κ (t - 2) x : ℤ) * hpow3
      rw [hrhs, ← hmul, hpow2]
      ring
    have hcomb := ((hT1.add hT2).add hT3).sub hT4
    refine hcomb.trans ?_
    have hEq : ((2 ^ t : ℕ) : ℤ) + ((2 ^ (t + 1) : ℕ) : ℤ) * (κ t x : ℤ) +
        (((2 ^ t : ℕ) : ℤ) + ((2 ^ (t + 1) : ℕ) : ℤ) * (κ (t - 1) x : ℤ)) + 0 -
        ((2 ^ (t + 1) : ℕ) : ℤ) =
        ((2 ^ (t + 1) : ℕ) : ℤ) * ((κ t x : ℤ) + (κ (t - 1) x : ℤ)) := by
      have hpow : ((2 ^ (t + 1) : ℕ) : ℤ) = 2 * ((2 ^ t : ℕ) : ℤ) := by
        push_cast; rw [pow_succ']
      linarith
    rw [hEq]

private lemma neg_one_pow_mod_four (n : ℕ) :
    (-1 : ℤ) ^ n ≡ 1 + 2 * (n : ℤ) [ZMOD 4] := by
  rw [Int.modEq_iff_dvd]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (-1 : ℤ) ^ (k + k) = 1 := by
      rw [← two_mul]; exact (even_two_mul k).neg_one_pow
    rw [h1]
    refine ⟨k, by push_cast; ring⟩
  · have h1 : (-1 : ℤ) ^ (2 * k + 1) = -1 := (odd_two_mul_add_one k).neg_one_pow
    rw [h1]
    refine ⟨k + 1, by push_cast; ring⟩

private lemma natBit_mod_pow (y j M : ℕ) (hj : j < M) :
    natBit (y % 2 ^ M) j = natBit y j := by
  unfold natBit
  have hM : 2 ^ M = 2 ^ j * (2 * 2 ^ (M - j - 1)) := by
    rw [← pow_succ', ← pow_add]
    congr 1; omega
  have hdiv : y % 2 ^ M / 2 ^ j = (y / 2 ^ j) % (2 * 2 ^ (M - j - 1)) := by
    rw [hM, Nat.mod_mul_right_div_self]
  rw [hdiv, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 _)]

private lemma PhiInvZMod_mod_eq (M y : ℕ) :
    PhiInvZMod M (y % 2 ^ M) = PhiInvZMod M y := by
  unfold PhiInvZMod
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjM : j < M := Finset.mem_range.mp hj
  have hpop : bitPopcount (y % 2 ^ M) j = bitPopcount y j := by
    unfold bitPopcount
    exact Finset.sum_congr rfl fun i hi => natBit_mod_pow y i M (by have := Finset.mem_range.mp hi; omega)
  rw [natBit_mod_pow y j M hjM, hpop]

private lemma PhiInvInt_shift_sign {i M : ℕ} (hiM : i + 2 ≤ M) (y : ℤ) :
    dyadicOp i (PhiInvInt M) y ≡
      ((2 ^ i : ℕ) : ℤ) * (1 + 2 * (bitPopcount (y.emod (2 ^ M)).toNat i : ℤ))
      [ZMOD ((2 ^ (i + 2) : ℕ) : ℤ)] := by
  set y₀ : ℕ := (y.emod (2 ^ M)).toNat
  have hy0_nonneg : 0 ≤ y.emod (2 ^ M) := Int.emod_nonneg y (by positivity)
  have hy0_cast : (y₀ : ℤ) = y.emod (2 ^ M) := Int.toNat_of_nonneg hy0_nonneg
  have hy_add_mod : ((y + (2 ^ i : ℤ)).emod (2 ^ M)).toNat = (y₀ + 2 ^ i) % 2 ^ M := by
    have hnonneg : 0 ≤ (y + (2 ^ i : ℤ)).emod (2 ^ M) := Int.emod_nonneg _ (by positivity)
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg hnonneg, Int.natCast_emod, Nat.cast_add, Nat.cast_pow, Nat.cast_pow,
        Nat.cast_ofNat, hy0_cast]
    exact (Int.emod_add_emod y (2 ^ M) (2 ^ i)).symm
  have hshift_eq : dyadicOp i (PhiInvInt M) y =
      ((PhiInvZMod M (y₀ + 2 ^ i)).val : ℤ) - ((PhiInvZMod M y₀).val : ℤ) := by
    unfold dyadicOp PhiInvInt
    rw [hy_add_mod, PhiInvZMod_mod_eq]
  rw [hshift_eq]
  have h1 : ((PhiInvZMod M (y₀ + 2 ^ i)).val : ℤ) - ((PhiInvZMod M y₀).val : ℤ) ≡
      ((2 ^ i : ℕ) : ℤ) * (-1 : ℤ) ^ (bitPopcount y₀ i) [ZMOD ((2 ^ (i + 2) : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    simpa using dvd_neg.mpr (PhiInvZMod_shift_sign hiM y₀)
  refine h1.trans ?_
  have h4 := neg_one_pow_mod_four (bitPopcount y₀ i)
  rw [Int.modEq_iff_dvd] at h4 ⊢
  rcases h4 with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  have hpow : ((2 ^ (i + 2) : ℕ) : ℤ) = ((2 ^ i : ℕ) : ℤ) * 4 := by
    push_cast; rw [pow_add]; ring
  rw [hpow]
  calc
    ((2 ^ i : ℕ) : ℤ) * (1 + 2 * (bitPopcount y₀ i : ℤ)) -
        ((2 ^ i : ℕ) : ℤ) * (-1 : ℤ) ^ (bitPopcount y₀ i)
        = ((2 ^ i : ℕ) : ℤ) * ((1 + 2 * (bitPopcount y₀ i : ℤ)) - (-1 : ℤ) ^ (bitPopcount y₀ i)) := by ring
    _ = ((2 ^ i : ℕ) : ℤ) * (4 * m) := by rw [hm]
    _ = ((2 ^ i : ℕ) : ℤ) * 4 * m := by ring

private lemma diffOp_iter_congr {r : ℕ} {d : ℤ} {f g : ℤ → ℤ}
    (h : ∀ x : ℤ, f x ≡ g x [ZMOD d]) (x : ℤ) :
    diffOp^[r] f x ≡ diffOp^[r] g x [ZMOD d] := by
  induction r generalizing x with
  | zero => exact h x
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (ih (x + 1)).sub (ih x)

private lemma diffOp_iter_const_mul (r : ℕ) (c : ℤ) (h : ℤ → ℤ) (x : ℤ) :
    diffOp^[r] (fun z => c * h z) x = c * diffOp^[r] h x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change diffOp^[r] (fun z => c * h z) (x + 1) - diffOp^[r] (fun z => c * h z) x =
      c * (diffOp^[r] h (x + 1) - diffOp^[r] h x)
    rw [ih (x + 1), ih x]
    ring

private lemma diffOp_pow_two_mod_two (k : ℕ) (h : ℤ → ℤ) (x : ℤ) :
    diffOp^[2 ^ k] h x ≡ dyadicOp k h x [ZMOD 2] := by
  induction k generalizing h x with
  | zero => simp [diffOp, dyadicOp]
  | succ k ih =>
    have hstep : diffOp^[2 ^ (k + 1)] h x = diffOp^[2 ^ k] (diffOp^[2 ^ k] h) x := by
      rw [pow_succ, mul_two, Function.iterate_add_apply]
    rw [hstep]
    have h1 : diffOp^[2 ^ k] (diffOp^[2 ^ k] h) x ≡ diffOp^[2 ^ k] (dyadicOp k h) x [ZMOD 2] :=
      diffOp_iter_congr (fun z => ih h z) x
    have h2 : diffOp^[2 ^ k] (dyadicOp k h) x ≡ dyadicOp k (dyadicOp k h) x [ZMOD 2] :=
      ih (dyadicOp k h) x
    refine (h1.trans h2).trans ?_
    rw [Int.modEq_iff_dvd]
    unfold dyadicOp
    have hexp : x + (2 : ℤ) ^ k + (2 : ℤ) ^ k = x + (2 : ℤ) ^ (k + 1) := by
      rw [pow_succ]; ring
    rw [hexp]
    refine ⟨h (x + (2 : ℤ) ^ k) - h x, by ring⟩

private lemma diffOp_iter_zero_of_prefix {r : ℕ} {h : ℤ → ℤ} {x : ℤ}
    (hz : ∀ j ≤ r, h (x + (j : ℤ)) = 0) :
    diffOp^[r] h x = 0 := by
  induction r generalizing x with
  | zero => simpa using hz 0 le_rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    change diffOp^[r] h (x + 1) - diffOp^[r] h x = 0
    have h1 : diffOp^[r] h (x + 1) = 0 := ih fun j hj => by
      have := hz (j + 1) (by omega)
      push_cast at this
      rwa [add_assoc, add_comm (1 : ℤ)]
    have h2 : diffOp^[r] h x = 0 := ih fun j hj => hz j (by omega)
    rw [h1, h2, sub_self]

/-- **Headline Theorem 5 (`Wave 293-Claude-2` Theorem M & Corollary 1.6 — Mahler Parity-Readout & Exact Valuation Law):**
For every `t ≥ 1` and truncation `M ≥ t + 2`:
1. **Forward Mahler Parity Readout (`Φ`):** for all `x : ℤ`,
   `diffOp^[2^t] (PhiMod M) x ≡ 2^{t+1} * parityBit x (t - 1) [ZMOD 2^{t+2}]`.
2. **Inverse Mahler Parity Readout (`Φ⁻¹`):** for all `y : ℤ`,
   `diffOp^[2^t] (PhiInvInt M) y ≡ 2^{t+1} * natBit (y.emod (2^M)).toNat (t - 1) [ZMOD 2^{t+2}]`.
3. **Anashin Divisibility Bound (`v_2(a_m) ≥ t + 1` for `m ≥ 2^t`):**
   for all `r : ℕ` and `x : ℤ`, `2^{t+1} ∣ diffOp^[2^t + r] (PhiMod M) x` and
   `2^{t+1} ∣ diffOp^[2^t + r] (PhiInvInt M) x`.
4. **Sharp Attainment & Exact Valuation Cutoff for `Φ`:**
   at `r = 2^{t-1}` (`m = 3 · 2^{t-1}`), `¬ (2^{t+2} ∣ diffOp^[2^t + 2^{t-1}] (PhiMod M) x)` for all `x : ℤ`;
   and for every `r > 2^{t-1}`, `2^{t+2} ∣ diffOp^[2^t + r] (PhiMod M) x` for all `x : ℤ`.
5. **Exact Unique-Attainment Characterization for `Φ⁻¹` (`Corollary 1.6`):**
   for every `r : ℕ`,
   `¬ (2^{t+2} ∣ diffOp^[2^t + r] (PhiInvInt M) 0) ↔ r = 2^{t-1}`! -/
theorem theorem_mahler_parity_readout_and_exact_valuation_law {t M : ℕ}
    (ht : 1 ≤ t) (htM : t + 2 ≤ M) :
    (∀ x : ℤ,
      diffOp^[2 ^ t] (PhiMod M) x ≡
        ((2 ^ (t + 1) : ℕ) : ℤ) * (parityBit x (t - 1) : ℤ) [ZMOD ((2 ^ (t + 2) : ℕ) : ℤ)]) ∧
    (∀ y : ℤ,
      diffOp^[2 ^ t] (PhiInvInt M) y ≡
        ((2 ^ (t + 1) : ℕ) : ℤ) * (natBit (y.emod (2 ^ M)).toNat (t - 1) : ℤ)
        [ZMOD ((2 ^ (t + 2) : ℕ) : ℤ)]) ∧
    (∀ r : ℕ, ∀ x : ℤ,
      ((2 ^ (t + 1) : ℕ) : ℤ) ∣ diffOp^[2 ^ t + r] (PhiMod M) x ∧
      ((2 ^ (t + 1) : ℕ) : ℤ) ∣ diffOp^[2 ^ t + r] (PhiInvInt M) x) ∧
    (∀ x : ℤ,
      ¬ (((2 ^ (t + 2) : ℕ) : ℤ) ∣ diffOp^[2 ^ t + 2 ^ (t - 1)] (PhiMod M) x) ∧
      (∀ r : ℕ, 2 ^ (t - 1) < r → ((2 ^ (t + 2) : ℕ) : ℤ) ∣ diffOp^[2 ^ t + r] (PhiMod M) x)) ∧
    (∀ r : ℕ,
      (¬ (((2 ^ (t + 2) : ℕ) : ℤ) ∣ diffOp^[2 ^ t + r] (PhiInvInt M) 0)) ↔ r = 2 ^ (t - 1)) := by
  -- Part 1: Forward Mahler parity readout via Theorem M0
  have hPhi_readout : ∀ x : ℤ,
      diffOp^[2 ^ t] (PhiMod M) x ≡
        ((2 ^ (t + 1) : ℕ) : ℤ) * (parityBit x (t - 1) : ℤ) [ZMOD ((2 ^ (t + 2) : ℕ) : ℤ)] := by
    intro x
    have hiso : ∀ i ≤ t, ∀ z : ℤ,
        dyadicOp i (PhiMod M) z ≡
          ((2 ^ i : ℕ) : ℤ) * (1 + 2 * (oddCount z i : ℤ)) [ZMOD ((2 ^ (i + 2) : ℕ) : ℤ)] := by
      intro i hi z
      have h1 := PhiMod_sub_of_shift (by omega : i + 2 ≤ M) z 1
      rw [mul_one] at h1
      have hdyad : dyadicOp i (PhiMod M) z = PhiMod M (z + ((2 ^ i : ℕ) : ℤ)) - PhiMod M z := by
        unfold dyadicOp; push_cast; rfl
      rw [hdyad]
      refine h1.trans ?_
      have h4 := neg_one_pow_mod_four (oddCount z i)
      rw [Int.modEq_iff_dvd] at h4 ⊢
      rcases h4 with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have hpow : ((2 ^ (i + 2) : ℕ) : ℤ) = ((2 ^ i : ℕ) : ℤ) * 4 := by
        push_cast; rw [pow_add]; ring
      rw [hpow]
      calc
        ((2 ^ i : ℕ) : ℤ) * (1 + 2 * (oddCount z i : ℤ)) -
            ((2 ^ i : ℕ) : ℤ) * (-1 : ℤ) ^ (oddCount z i)
            = ((2 ^ i : ℕ) : ℤ) * ((1 + 2 * (oddCount z i : ℤ)) - (-1 : ℤ) ^ (oddCount z i)) := by ring
        _ = ((2 ^ i : ℕ) : ℤ) * (4 * m) := by rw [hm]
        _ = ((2 ^ i : ℕ) : ℤ) * 4 * m := by ring
    have hM0 := theorem_M0_general_isometry_readout ht hiso x
    refine hM0.trans ?_
    have hodd_succ : oddCount x t = oddCount x (t - 1) + parityBit x (t - 1) := by
      have he : t = (t - 1) + 1 := by omega
      conv_lhs => rw [he]
      unfold oddCount
      rw [Finset.sum_range_succ]
    rw [hodd_succ, Int.modEq_iff_dvd]
    refine ⟨-(oddCount x (t - 1) : ℤ), ?_⟩
    have hpow : ((2 ^ (t + 2) : ℕ) : ℤ) = 2 * ((2 ^ (t + 1) : ℕ) : ℤ) := by
      push_cast; rw [pow_succ']
    rw [hpow]
    push_cast
    ring
  -- Part 2: Inverse Mahler parity readout via Theorem M0
  have hPhiInv_readout : ∀ y : ℤ,
      diffOp^[2 ^ t] (PhiInvInt M) y ≡
        ((2 ^ (t + 1) : ℕ) : ℤ) * (natBit (y.emod (2 ^ M)).toNat (t - 1) : ℤ)
        [ZMOD ((2 ^ (t + 2) : ℕ) : ℤ)] := by
    intro y
    have hiso : ∀ i ≤ t, ∀ z : ℤ,
        dyadicOp i (PhiInvInt M) z ≡
          ((2 ^ i : ℕ) : ℤ) * (1 + 2 * (bitPopcount (z.emod (2 ^ M)).toNat i : ℤ))
          [ZMOD ((2 ^ (i + 2) : ℕ) : ℤ)] :=
      fun i hi z => PhiInvInt_shift_sign (by omega : i + 2 ≤ M) z
    have hM0 := theorem_M0_general_isometry_readout ht hiso y
    refine hM0.trans ?_
    have hpop_succ : bitPopcount (y.emod (2 ^ M)).toNat t =
        bitPopcount (y.emod (2 ^ M)).toNat (t - 1) + natBit (y.emod (2 ^ M)).toNat (t - 1) := by
      have he : t = (t - 1) + 1 := by omega
      conv_lhs => rw [he]
      unfold bitPopcount
      rw [Finset.sum_range_succ]
    rw [hpop_succ, Int.modEq_iff_dvd]
    refine ⟨-(bitPopcount (y.emod (2 ^ M)).toNat (t - 1) : ℤ), ?_⟩
    have hpow : ((2 ^ (t + 2) : ℕ) : ℤ) = 2 * ((2 ^ (t + 1) : ℕ) : ℤ) := by
      push_cast; rw [pow_succ']
    rw [hpow]
    push_cast
    ring
  -- Helper: lift readout through diffOp^[r]
  have hlift : ∀ (f h : ℤ → ℤ),
      (∀ z : ℤ, diffOp^[2 ^ t] f z ≡ ((2 ^ (t + 1) : ℕ) : ℤ) * h z [ZMOD ((2 ^ (t + 2) : ℕ) : ℤ)]) →
      ∀ (r : ℕ) (x : ℤ),
        diffOp^[2 ^ t + r] f x ≡ ((2 ^ (t + 1) : ℕ) : ℤ) * diffOp^[r] h x
        [ZMOD ((2 ^ (t + 2) : ℕ) : ℤ)] := by
    intro f h hf r x
    rw [add_comm (2 ^ t) r, Function.iterate_add_apply]
    have h1 := diffOp_iter_congr (r := r) hf x
    rwa [diffOp_iter_const_mul] at h1
  -- Helper: divisibility criteria from lifted readout
  have hdvd_t1 : ∀ (f h : ℤ → ℤ),
      (∀ z : ℤ, diffOp^[2 ^ t] f z ≡ ((2 ^ (t + 1) : ℕ) : ℤ) * h z [ZMOD ((2 ^ (t + 2) : ℕ) : ℤ)]) →
      ∀ (r : ℕ) (x : ℤ), ((2 ^ (t + 1) : ℕ) : ℤ) ∣ diffOp^[2 ^ t + r] f x := by
    intro f h hf r x
    have h1 := hlift f h hf r x
    rw [Int.modEq_iff_dvd] at h1
    have hpow : ((2 ^ (t + 1) : ℕ) : ℤ) ∣ ((2 ^ (t + 2) : ℕ) : ℤ) := by
      exact_mod_cast pow_dvd_pow 2 (by omega : t + 1 ≤ t + 2)
    have h2 := dvd_trans hpow h1
    have h3 : ((2 ^ (t + 1) : ℕ) : ℤ) ∣ (((2 ^ (t + 1) : ℕ) : ℤ) * diffOp^[r] h x) := dvd_mul_right _ _
    have := dvd_sub h3 h2
    rwa [sub_sub_cancel] at this
  have hdvd_t2_iff : ∀ (f h : ℤ → ℤ),
      (∀ z : ℤ, diffOp^[2 ^ t] f z ≡ ((2 ^ (t + 1) : ℕ) : ℤ) * h z [ZMOD ((2 ^ (t + 2) : ℕ) : ℤ)]) →
      ∀ (r : ℕ) (x : ℤ),
        (((2 ^ (t + 2) : ℕ) : ℤ) ∣ diffOp^[2 ^ t + r] f x) ↔ (2 : ℤ) ∣ diffOp^[r] h x := by
    intro f h hf r x
    have h1 := hlift f h hf r x
    rw [Int.modEq_iff_dvd] at h1
    have hpow : ((2 ^ (t + 2) : ℕ) : ℤ) = ((2 ^ (t + 1) : ℕ) : ℤ) * 2 := by
      push_cast; rw [pow_succ]
    have h2t1_ne : ((2 ^ (t + 1) : ℕ) : ℤ) ≠ 0 := by positivity
    have heq_dvd : (((2 ^ (t + 2) : ℕ) : ℤ) ∣ diffOp^[2 ^ t + r] f x) ↔
        (((2 ^ (t + 2) : ℕ) : ℤ) ∣ (((2 ^ (t + 1) : ℕ) : ℤ) * diffOp^[r] h x)) := by
      constructor
      · intro hfx
        have := dvd_add h1 hfx
        rwa [sub_add_cancel] at this
      · intro hmul
        have := dvd_sub hmul h1
        rwa [sub_sub_cancel] at this
    rw [heq_dvd, hpow]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      apply mul_left_cancel₀ h2t1_ne
      linarith
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      rw [hm]; ring
  -- Helper: if dyadicOp (t-1) h z ≡ 1 [ZMOD 2] for all z, then r = 2^(t-1) is odd and r > 2^(t-1) is even!
  have hflip_conseq : ∀ (h : ℤ → ℤ),
      (∀ z : ℤ, dyadicOp (t - 1) h z ≡ 1 [ZMOD 2]) →
      (∀ x : ℤ, ¬ ((2 : ℤ) ∣ diffOp^[2 ^ (t - 1)] h x)) ∧
      (∀ r : ℕ, 2 ^ (t - 1) < r → ∀ x : ℤ, (2 : ℤ) ∣ diffOp^[r] h x) := by
    intro h hflip
    have hconst : ∀ z : ℤ, diffOp^[2 ^ (t - 1)] h z ≡ 1 [ZMOD 2] :=
      fun z => (diffOp_pow_two_mod_two (t - 1) h z).trans (hflip z)
    refine ⟨fun x => ?_, fun r hr x => ?_⟩
    · intro hdvd
      have h0 : diffOp^[2 ^ (t - 1)] h x ≡ 0 [ZMOD 2] := by
        rw [Int.modEq_iff_dvd, zero_sub]; exact dvd_neg.mpr hdvd
      have h10 := h0.symm.trans (hconst x)
      rw [Int.modEq_iff_dvd] at h10
      omega
    · have hdecomp : r = (r - 2 ^ (t - 1) - 1) + 1 + 2 ^ (t - 1) := by omega
      rw [hdecomp, Function.iterate_add_apply, Function.iterate_add_apply]
      have hstep0 : ∀ z : ℤ, diffOp^[1] (diffOp^[2 ^ (t - 1)] h) z ≡ 0 [ZMOD 2] := by
        intro z
        simp only [Function.iterate_one, diffOp]
        have := (hconst (z + 1)).sub (hconst z)
        rwa [sub_self] at this
      have hiter0 : diffOp^[r - 2 ^ (t - 1) - 1] (diffOp^[1] (diffOp^[2 ^ (t - 1)] h)) x ≡
          diffOp^[r - 2 ^ (t - 1) - 1] (fun _ => (0 : ℤ)) x [ZMOD 2] :=
        diffOp_iter_congr hstep0 x
      have hzero : diffOp^[r - 2 ^ (t - 1) - 1] (fun _ => (0 : ℤ)) x = 0 :=
        diffOp_iter_zero_of_prefix fun _ _ => rfl
      rw [hzero, Int.modEq_iff_dvd, zero_sub] at hiter0
      exact dvd_neg.mp hiter0
  -- Verify flip property for h₁(z) = parityBit z (t - 1)
  have h1_flip : ∀ z : ℤ, dyadicOp (t - 1) (fun u => (parityBit u (t - 1) : ℤ)) z ≡ 1 [ZMOD 2] := by
    intro z
    have hagree : ∀ j < t - 1, parityBit (z + 2 ^ (t - 1)) j = parityBit z j :=
      parityBit_congr_mod ⟨1, by push_cast; ring⟩
    have hTdiff := (parityBit_eq_imp_dvd hagree).2
    have hdiv1 : (z + (2 : ℤ) ^ (t - 1) - z) / ((2 ^ (t - 1) : ℕ) : ℤ) = 1 := by
      have hrew : z + (2 : ℤ) ^ (t - 1) - z = ((2 ^ (t - 1) : ℕ) : ℤ) := by push_cast; ring
      rw [hrew, Int.ediv_self (by positivity)]
    rw [hdiv1, mul_one] at hTdiff
    have hodd3 : ((3 : ℤ) ^ (oddCount (z + 2 ^ (t - 1)) (t - 1))) % 2 = 1 := by
      have : (3 : ℤ) ^ (oddCount (z + 2 ^ (t - 1)) (t - 1)) ≡ (1 : ℤ) ^ (oddCount (z + 2 ^ (t - 1)) (t - 1)) [ZMOD 2] :=
        (by decide : (3 : ℤ) ≡ 1 [ZMOD 2]).pow _
      rw [one_pow, Int.ModEq] at this
      simpa using this
    unfold dyadicOp parityBit
    rw [Int.modEq_iff_dvd]
    by_cases hp : (TcompInt^[t - 1] z) % 2 = 0
    · have hp' : (TcompInt^[t - 1] (z + 2 ^ (t - 1))) % 2 ≠ 0 := by omega
      simp only [hp, hp', ite_true, ite_false]; decide
    · have hp' : (TcompInt^[t - 1] (z + 2 ^ (t - 1))) % 2 = 0 := by omega
      simp only [hp, hp', ite_true, ite_false]; decide
  -- Verify flip property for h₂(z) = natBit (z.emod (2^M)).toNat (t - 1)
  have h2_flip : ∀ z : ℤ,
      dyadicOp (t - 1) (fun u => (natBit (u.emod (2 ^ M)).toNat (t - 1) : ℤ)) z ≡ 1 [ZMOD 2] := by
    intro z
    set z₀ : ℕ := (z.emod (2 ^ M)).toNat
    have hz0_cast : (z₀ : ℤ) = z.emod (2 ^ M) := Int.toNat_of_nonneg (Int.emod_nonneg z (by positivity))
    have hz_add : ((z + (2 ^ (t - 1) : ℤ)).emod (2 ^ M)).toNat = (z₀ + 2 ^ (t - 1)) % 2 ^ M := by
      have hnonneg : 0 ≤ (z + (2 ^ (t - 1) : ℤ)).emod (2 ^ M) := Int.emod_nonneg _ (by positivity)
      apply Int.ofNat_inj.mp
      rw [Int.toNat_of_nonneg hnonneg, Int.natCast_emod, Nat.cast_add, Nat.cast_pow, Nat.cast_pow,
          Nat.cast_ofNat, hz0_cast]
      exact (Int.emod_add_emod z (2 ^ M) (2 ^ (t - 1))).symm
    dsimp only [dyadicOp]
    rw [hz_add, natBit_mod_pow _ (t - 1) M (by omega)]
    have hbit_flip : natBit (z₀ + 2 ^ (t - 1)) (t - 1) = (z₀ / 2 ^ (t - 1) + 1) % 2 := by
      unfold natBit; rw [Nat.add_div_right _ (by positivity)]
    have hbit_z0 : natBit z₀ (t - 1) = (z₀ / 2 ^ (t - 1)) % 2 := rfl
    rw [hbit_flip, hbit_z0, Int.modEq_iff_dvd]
    have hq2 : (z₀ / 2 ^ (t - 1)) % 2 = 0 ∨ (z₀ / 2 ^ (t - 1)) % 2 = 1 := by omega
    rcases hq2 with h0 | h1
    · have h0' : (z₀ / 2 ^ (t - 1) + 1) % 2 = 1 := by omega
      rw [h0, h0']; decide
    · have h1' : (z₀ / 2 ^ (t - 1) + 1) % 2 = 0 := by omega
      rw [h1, h1']; decide
  have h1_c := hflip_conseq _ h1_flip
  have h2_c := hflip_conseq _ h2_flip
  refine ⟨hPhi_readout, hPhiInv_readout,
    fun r x => ⟨hdvd_t1 _ _ hPhi_readout r x, hdvd_t1 _ _ hPhiInv_readout r x⟩,
    fun x => ⟨?_, fun r hr => ?_⟩,
    fun r => ?_⟩
  · rw [hdvd_t2_iff _ _ hPhi_readout]
    exact h1_c.1 x
  · rw [hdvd_t2_iff _ _ hPhi_readout]
    exact h1_c.2 r hr x
  · rw [hdvd_t2_iff _ _ hPhiInv_readout]
    constructor
    · intro hndvd
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · -- 0 ≤ r < 2^(t-1): prefix of h₂ at 0 is identically 0!
        have hzero : diffOp^[r] (fun u => (natBit (u.emod (2 ^ M)).toNat (t - 1) : ℤ)) 0 = 0 := by
          refine diffOp_iter_zero_of_prefix fun j hj => ?_
          have hj_lt : j < 2 ^ (t - 1) := by omega
          have hjM : j < 2 ^ M := lt_of_lt_of_le hj_lt (Nat.pow_le_pow_right (by omega) (by omega))
          have heval : (((0 : ℤ) + (j : ℤ)).emod (2 ^ M)).toNat = j := by
            rw [zero_add]
            have : ((j : ℤ).emod ((2 ^ M : ℕ) : ℤ)) = (j : ℤ) :=
              Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hjM)
            rw [show (j : ℤ).emod (2 ^ M) = (j : ℤ).emod ((2 ^ M : ℕ) : ℤ) by push_cast; rfl, this]
            exact Int.toNat_natCast j
          rw [heval]
          have hdiv0 : j / 2 ^ (t - 1) = 0 := Nat.div_eq_of_lt hj_lt
          simp [natBit, hdiv0]
        rw [hzero] at hndvd
        exact hndvd (dvd_zero 2)
      · exact hndvd (h2_c.2 r hgt 0)
    · rintro rfl
      exact h2_c.1 0

end Collatz.Wave293.KummerSylvesterAndMahlerReadout

#print axioms Collatz.Wave293.KummerSylvesterAndMahlerReadout.theorem_collatz_iter_cycle_equation_bridge
#print axioms Collatz.Wave293.KummerSylvesterAndMahlerReadout.theorem_kummer_ring_isomorphism
#print axioms Collatz.Wave293.KummerSylvesterAndMahlerReadout.theorem_sylvester_basis_theorem
#print axioms Collatz.Wave293.KummerSylvesterAndMahlerReadout.theorem_bernstein_lagarias_isometry_and_thue_morse_sign
#print axioms Collatz.Wave293.KummerSylvesterAndMahlerReadout.theorem_M0_general_isometry_readout
#print axioms Collatz.Wave293.KummerSylvesterAndMahlerReadout.theorem_mahler_parity_readout_and_exact_valuation_law
