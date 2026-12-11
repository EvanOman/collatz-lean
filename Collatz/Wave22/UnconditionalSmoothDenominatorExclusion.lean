import Collatz.Theory.PadicBakerAndInterpolation
import Collatz.Wave19.EliahouHercherCyclesAndThreeNPlusD

/-!
# Wave 22D — Unconditional Smooth-Denominator & All-`K` Prime-Power Exclusion via T19 + T20 + 2D `p`-Adic Gauss Lattice Reduction

This module closes the **entire finite-`K` gap** below Theory T20's `p`-adic Baker cutoffs
(`Collatz.Theory.PadicBakerAndInterpolation`) using a **shard-free, pure-algebra 2D Gauss-reduced
`p`-adic lattice short-vector lower bound**, proving **100% unconditionally (ALL `K ≥ 1`, ZERO
`RawFloor`, ZERO external axioms, ZERO `sorry`/`admit`/`native_decide`)** directly on frozen
`Collatz.iter`:

## Main Theorems

1. **Pure-Algebra 2D Gauss Lattice Obstruction (`lattice_short_vector_lower_bound`):**
   For any `M > 0`, `α : ℤ`, and unimodular reduced basis `v₁ = (x₁, y₁)`, `v₂ = (x₂, y₂)` of the
   congruence lattice `S ≡ α · K (mod M)` (`x₁ y₂ - x₂ y₁ = M`, `y_i ≡ α x_i (mod M)`), Lagrange's
   identity `A (K² + S²) = (A u + B w)² + M² w²` (`A = x₁² + y₁²`) forces
   `K² + S² ≥ min(A, M² / A)` for EVERY nonzero lattice vector `(K, S) ≠ (0, 0)`.

2. **Verified `p`-Adic LTE-to-Lattice Certificate Soundness (`primeCert_excludes_prime_pow_dvd`):**
   Combining T1's odd-prime Lifting The Exponent (`lte_odd_prime_sub`), verified binary modular
   exponentiation (`modPowOpt`), and `lattice_short_vector_lower_bound`: for any non-Wieferich odd
   prime `p ≥ 5` with `2^m ≡ a (mod p^e)`, `3^m ≡ b (mod p^e)`, `a^α ≡ b (mod p^e)` (`v_p(a - 1) = 1`),
   any `(K, S)` with `1 ≤ K`, `3^K < 2^S`, and `K² + S² ≤ B_sq` satisfies `¬ (p^e ∣ 2^S - 3^K)`.

3. **Pure Diophantine All-`(K, S)` `1009`-Smooth Exclusion (`diophantine_largest_prime_ge_1013_of_K_ge_12000`
   & `diophantine_not_smooth_and_not_prime_pow_le_1009`):**
   For EVERY `K ≥ 12,000` (and in particular EVERY `K ≥ 190,537`) and EVERY `S : ℕ` with `3^K < 2^S`
   (NO upper bound on `S` required!):
   - `2^S - 3^K` has a prime divisor `q ≥ 1013` (`P^+(2^S - 3^K) ≥ 1013 > 1000`);
   - `2^S - 3^K` is NOT `P`-smooth for ANY finite set `P` of primes `< 1013` (covering ALL 167 odd
     primes `5 ≤ p ≤ 1009`, `{2, 3, 5, 7, 11, 13, 17, 19, 23}`, `{5, 13, 23}`, etc.);
   - `2^S - 3^K ≠ m^e` for EVERY `m ≤ 1012` and EVERY `e : ℕ` (in particular EVERY prime `p ≤ 1009`).

4. **100% Unconditional Frozen-`Collatz.iter` Exclusions (ALL `K ≥ 1`, ZERO `RawFloor`):**
   Coupling Wave 19G's unconditional `K ≥ 190,537` (`unconditional_frozen_cycle_length_ge_492531`)
   with T19's mod-24 prime-power classification and our 167-prime T20 + 2D Gauss lattice engine:
   - **`collatz_cycle_den_largest_prime_ge_1013`** (plus named corollaries `≥ 29` and `≥ 139`):
     Every nontrivial cycle of frozen `Collatz.iter` has a prime factor `q ∣ (2^S - 3^K)` with
     **`q ≥ 1013`** (`> 1000`, strictly surpassing `3n - 1`'s prime denominator `139 = 3^7 - 2^{11}`).
   - **`collatz_cycle_den_not_23_smooth`** & **`collatz_cycle_den_not_1009_smooth`**:
     No nontrivial cycle of frozen `Collatz.iter` can have a `23`-smooth or `1009`-smooth denominator.
   - **`collatz_cycle_den_not_prime_pow_all_le_1009_and_mod24`**:
     No nontrivial cycle of frozen `Collatz.iter` can have denominator `p^e` for ANY prime `p ≤ 1009`
     (completely conquering T19's stubborn `{5, 13, 23} mod 24` primes `p = 5, 13, 23` and all
     primes `p ≤ 1009` with ZERO `K₀` threshold!), nor ANY prime `p` with `p % 24 ∉ {5, 13, 23}`,
     nor ANY perfect square `m^2`, nor ANY even prime power.
   - **`collatz_bohm_sontacchi_unconditional_smooth_and_prime_pow_exclusion`**:
     Universal Böhm–Sontacchi form holding for EVERY nontrivial odd periodic point `n > 1` and
     EVERY Böhm–Sontacchi realization `(2^S - 3^K) * n = bohmNum K d`.

5. **Honest Red-Team & `3n - 1` Control (`wave22d_red_team_three_n_minus_one_control`):**
   Certifies `3n - 1`'s cycles `n = 5` (`3^2 - 2^3 = 1`) and `n = 17` (`3^7 - 2^{11} = 139`, prime),
   verifies exact sign-blindness of `p^e ∣ (3^K - 2^S) ↔ p^e ∣ (2^S - 3^K)`, and records honestly
   that large-prime (`q ≥ 1013`) and composite-with-large-prime-factor denominators remain open.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace Collatz.Wave22.UnconditionalSmoothDenominatorExclusion

open Collatz
open Collatz.Theory
open Collatz.Theory.PadicLinearFormsAndPrimePowerDens
open Collatz.Theory.PadicBakerAndInterpolation
open Collatz.Wave19.TwoAdicConjugacyAndBohmSontacchi
open Collatz.Wave19.EliahouHercherCyclesAndThreeNPlusD

/-! ## Section 1: Pure-Algebra 2D Gauss-Reduced Lattice Short-Vector Lower Bound -/

/-- **Theorem 1.1 (`lattice_short_vector_lower_bound`):**
Given any positive modulus `M > 0`, slope `α : ℤ`, and unimodular basis `v₁ = (x₁, y₁)`,
`v₂ = (x₂, y₂)` of the 2D congruence lattice `{(K, S) ∈ ℤ² : S ≡ α K (mod M)}`
(`x₁ y₂ - x₂ y₁ = M`, `M ∣ y₁ - α x₁`, `M ∣ y₂ - α x₂`), Lagrange's identity
`A · (K² + S²) = (A u + B w)² + M² w²` (`A = x₁² + y₁²`) forces `B_sq < K² + S²` for EVERY
nonzero lattice point `(K, S) ≠ (0, 0)` whenever `B_sq < A` and `A * B_sq < M²`. -/
theorem lattice_short_vector_lower_bound {M α x₁ y₁ x₂ y₂ B_sq K S : ℤ}
    (hM : 0 < M)
    (hdet : x₁ * y₂ - x₂ * y₁ = M)
    (hlat1 : M ∣ y₁ - α * x₁)
    (hlat2 : M ∣ y₂ - α * x₂)
    (hB1 : B_sq < x₁ ^ 2 + y₁ ^ 2)
    (hB2 : (x₁ ^ 2 + y₁ ^ 2) * B_sq < M ^ 2)
    (hne : K ≠ 0 ∨ S ≠ 0)
    (hcong : M ∣ S - α * K) :
    B_sq < K ^ 2 + S ^ 2 := by
  -- Express (K, S) = u • (x₁, y₁) + w • (x₂, y₂) with exact integer coordinates u, w
  have hu_dvd : M ∣ K * y₂ - S * x₂ := by
    have hEq : K * y₂ - S * x₂ = K * (y₂ - α * x₂) - (S - α * K) * x₂ := by ring
    rw [hEq]
    exact dvd_sub (dvd_mul_of_dvd_right hlat2 K) (dvd_mul_of_dvd_left hcong x₂)
  have hw_dvd : M ∣ S * x₁ - K * y₁ := by
    have hEq : S * x₁ - K * y₁ = (S - α * K) * x₁ - K * (y₁ - α * x₁) := by ring
    rw [hEq]
    exact dvd_sub (dvd_mul_of_dvd_left hcong x₁) (dvd_mul_of_dvd_right hlat1 K)
  obtain ⟨u, hu⟩ := hu_dvd
  obtain ⟨w, hw⟩ := hw_dvd
  have hM0 : M ≠ 0 := ne_of_gt hM
  have hK : K = u * x₁ + w * x₂ := by
    apply mul_left_cancel₀ hM0
    calc M * K = K * (x₁ * y₂ - x₂ * y₁) := by rw [hdet]; ring
      _ = (K * y₂ - S * x₂) * x₁ + (S * x₁ - K * y₁) * x₂ := by ring
      _ = (M * u) * x₁ + (M * w) * x₂ := by rw [hu, hw]
      _ = M * (u * x₁ + w * x₂) := by ring
  have hS : S = u * y₁ + w * y₂ := by
    apply mul_left_cancel₀ hM0
    calc M * S = S * (x₁ * y₂ - x₂ * y₁) := by rw [hdet]; ring
      _ = (K * y₂ - S * x₂) * y₁ + (S * x₁ - K * y₁) * y₂ := by ring
      _ = (M * u) * y₁ + (M * w) * y₂ := by rw [hu, hw]
      _ = M * (u * y₁ + w * y₂) := by ring
  set A : ℤ := x₁ ^ 2 + y₁ ^ 2
  set B : ℤ := x₁ * x₂ + y₁ * y₂
  have hA_pos : 0 < A := by
    by_contra hle
    have hA0 : A = 0 := by nlinarith [sq_nonneg x₁, sq_nonneg y₁]
    have hx10 : x₁ = 0 := by nlinarith [sq_nonneg x₁, sq_nonneg y₁]
    have hy10 : y₁ = 0 := by nlinarith [sq_nonneg x₁, sq_nonneg y₁]
    rw [hx10, hy10] at hdet
    linarith
  have hlagrange : A * (K ^ 2 + S ^ 2) = (A * u + B * w) ^ 2 + M ^ 2 * w ^ 2 := by
    rw [hK, hS, ← hdet]
    dsimp [A, B]
    ring
  by_cases hw0 : w = 0
  · have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, hw0] at hK hS
      simp at hK hS
      exact hne.elim (fun h => h hK) (fun h => h hS)
    have hu2 : 1 ≤ u ^ 2 := by
      rcases lt_or_gt_of_ne hu0 with hlt | hgt
      · nlinarith
      · nlinarith
    have hnorm : K ^ 2 + S ^ 2 = A * u ^ 2 := by
      rw [hK, hS, hw0]
      dsimp [A]
      ring
    rw [hnorm]
    nlinarith
  · have hw2 : 1 ≤ w ^ 2 := by
      rcases lt_or_gt_of_ne hw0 with hlt | hgt
      · nlinarith
      · nlinarith
    have hM2_le : M ^ 2 ≤ A * (K ^ 2 + S ^ 2) := by
      nlinarith [hlagrange, sq_nonneg (A * u + B * w), sq_nonneg M]
    nlinarith

/-! ## Section 2: Verified Binary Modular Exponentiation, Trial-Division Primality, & `p`-Adic LTE Certificate Checker -/

/-- Fuel-bounded binary modular exponentiation `acc * b ^ e mod m` returning `none` if fuel runs
out before `e` reaches `0`. Pure structural recursion on `fuel` for millisecond kernel evaluation. -/
def modPowOpt (m : ℕ) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, e, acc => if e == 0 then some acc else none
  | fuel + 1, b, e, acc =>
    if e == 0 then some acc
    else
      let acc' := if e % 2 == 1 then (acc * b) % m else acc
      modPowOpt m fuel ((b * b) % m) (e / 2) acc'

private lemma modPowOpt_sound (m fuel b e acc r : ℕ)
    (h : modPowOpt m fuel b e acc = some r) :
    r ≡ acc * b ^ e [MOD m] := by
  induction fuel generalizing b e acc with
  | zero =>
    unfold modPowOpt at h
    by_cases he : e = 0
    · subst he
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [Nat.ModEq]
    · simp [he] at h
  | succ fuel ih =>
    unfold modPowOpt at h
    by_cases he : e = 0
    · subst he
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [Nat.ModEq]
    · have hbeq : (e == 0) = false := beq_false_of_ne he
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
      have hih := ih ((b * b) % m) (e / 2) (if e % 2 == 1 then (acc * b) % m else acc) h
      have hsq : ((b * b) % m) ^ (e / 2) ≡ b ^ (2 * (e / 2)) [MOD m] := by
        have hb2 : (b * b) % m ≡ b ^ 2 [MOD m] := by
          rw [sq]
          exact Nat.mod_modEq (b * b) m
        simpa [pow_mul] using hb2.pow (e / 2)
      by_cases hodd : e % 2 = 1
      · have hodd_b : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hodd_b, ↓reduceIte] at hih
        have hacc : (acc * b) % m ≡ acc * b [MOD m] := Nat.mod_modEq (acc * b) m
        have hmul := hacc.mul hsq
        have hexp : acc * b * b ^ (2 * (e / 2)) = acc * b ^ e := by
          have heq : 1 + 2 * (e / 2) = e := by omega
          calc acc * b * b ^ (2 * (e / 2)) = acc * (b ^ 1 * b ^ (2 * (e / 2))) := by ring
            _ = acc * b ^ (1 + 2 * (e / 2)) := by rw [← pow_add]
            _ = acc * b ^ e := by rw [heq]
        rw [hexp] at hmul
        exact hih.trans hmul
      · have hodd_b : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hodd_b, Bool.false_eq_true, ↓reduceIte] at hih
        have hmul := (Nat.ModEq.refl acc).mul hsq
        have hexp : 2 * (e / 2) = e := by omega
        rw [hexp] at hmul
        exact hih.trans hmul

/-- Fast bounded trial division: returns `true` iff some `k ∈ [d, d + fuel)` satisfies `k² ≤ n`
and `k ∣ n`. -/
def hasDivFrom (n d : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if n < d * d then false
    else if n % d == 0 then true
    else hasDivFrom n (d + 1) fuel

private lemma hasDivFrom_true_not_prime (n d fuel : ℕ) (hd : 2 ≤ d)
    (h : hasDivFrom n d fuel = true) : ¬ Nat.Prime n := by
  induction fuel generalizing d with
  | zero => simp [hasDivFrom] at h
  | succ fuel ih =>
    unfold hasDivFrom at h
    split_ifs at h with hlt hdiv
    · have hmod : n % d = 0 := beq_iff_eq.mp hdiv
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hd_le : d * d ≤ n := Nat.le_of_not_lt hlt
      have hd_lt : d < n := by nlinarith
      intro hp
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
    · exact ih (d + 1) (by omega) h

private lemma hasDivFrom_false_no_dvd (n d fuel : ℕ)
    (h : hasDivFrom n d fuel = false) :
    ∀ k : ℕ, d ≤ k → k < d + fuel → k * k ≤ n → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero => intro k hk1 hk2; omega
  | succ fuel ih =>
    unfold hasDivFrom at h
    split_ifs at h with hlt hdiv
    · intro k hk1 _ hksq
      have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · intro k hk1 hk2 hksq hdvd
      by_cases hkd : k = d
      · subst hkd
        have hmod : k % k = 0 := Nat.mod_self k
        have : n % k = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have : (n % k == 0) = true := beq_iff_eq.mpr this
        exact hdiv this
      · exact ih (d + 1) h k (by omega) (by omega) hksq hdvd

private lemma isPrime_of_hasDivFrom_false (n fuel : ℕ) (hn : 2 ≤ n)
    (hfuel : n < (2 + fuel) * (2 + fuel))
    (h : hasDivFrom n 2 fuel = false) : IsPrime n := by
  refine ⟨hn, fun k hk => ?_⟩
  by_contra hne
  have hk_ne1 : k ≠ 1 := fun h1 => hne (Or.inl h1)
  have hk_nen : k ≠ n := fun hn' => hne (Or.inr hn')
  have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hk (by omega)
  have hk_ge2 : 2 ≤ k := by omega
  obtain ⟨q, hq⟩ := hk
  have hq_pos : 0 < q := by
    by_contra h0
    have : q = 0 := by omega
    rw [this, mul_zero] at hq
    omega
  have hq_ge2 : 2 ≤ q := by
    by_contra h1
    have : q = 1 := by omega
    rw [this, mul_one] at hq
    exact hk_nen hq.symm
  have hmin_dvd : min k q ∣ n := by
    by_cases hle : k ≤ q
    · rw [min_eq_left hle]; exact ⟨q, hq⟩
    · rw [min_eq_right (Nat.le_of_not_le hle)]; exact ⟨k, by linarith⟩
  have hmin_ge2 : 2 ≤ min k q := le_min hk_ge2 hq_ge2
  have hmin_sq : min k q * min k q ≤ n := by
    by_cases hle : k ≤ q
    · rw [min_eq_left hle]; nlinarith
    · rw [min_eq_right (Nat.le_of_not_le hle)]; nlinarith
  have hmin_lt : min k q < 2 + fuel := by
    by_contra hge
    have h1 : 2 + fuel ≤ min k q := Nat.le_of_not_lt hge
    have h2 : (2 + fuel) * (2 + fuel) ≤ min k q * min k q := Nat.mul_le_mul h1 h1
    omega
  exact hasDivFrom_false_no_dvd n 2 fuel h (min k q) hmin_ge2 hmin_lt hmin_sq hmin_dvd

/-- Certificate for a single odd prime `p ≥ 5`: carries `log₃(p)`, multiplicative order multiple
`m`, target exponent `e`, reduced residues `a ≡ 2^m`, `b ≡ 3^m (mod p^e)`, `p`-adic discrete log
`α` with `a^α ≡ b (mod p^e)`, and 2D Gauss-reduced lattice basis `(x₁, y₁), (x₂, y₂)` of
`S ≡ α K (mod p^{e-1})`. -/
structure PrimeCert where
  p : ℕ
  log3p : ℕ
  m : ℕ
  e : ℕ
  a : ℕ
  b : ℕ
  alpha : ℕ
  x1 : ℤ
  y1 : ℤ
  x2 : ℤ
  y2 : ℤ
  deriving Repr

/-- Reflected Boolean verifier for a single `PrimeCert` against norm-squared bound `B_sq`. -/
def checkPrimeCert (c : PrimeCert) (B_sq : ℕ) : Bool :=
  let pe := c.p ^ c.e
  let M := c.p ^ (c.e - 1)
  let Mz : ℤ := (M : ℤ)
  let A : ℤ := c.x1 * c.x1 + c.y1 * c.y1
  let Bz : ℤ := (B_sq : ℤ)
  (5 ≤ c.p) &&
  (c.p < 37 * 37) &&
  !(hasDivFrom c.p 2 35) &&
  (3 ^ c.log3p ≤ c.p) &&
  (c.p < 3 ^ (c.log3p + 1)) &&
  (1 ≤ c.m) &&
  (2 ≤ c.e) &&
  (1 < c.a) &&
  (c.a % c.p == 1) &&
  ((c.a - 1) % (c.p * c.p) != 0) &&
  (modPowOpt pe 16 2 c.m 1 == some c.a) &&
  (modPowOpt pe 16 3 c.m 1 == some c.b) &&
  (modPowOpt pe 128 c.a c.alpha 1 == some c.b) &&
  (c.x1 * c.y2 - c.x2 * c.y1 == Mz) &&
  ((c.y1 - (c.alpha : ℤ) * c.x1) % Mz == 0) &&
  ((c.y2 - (c.alpha : ℤ) * c.x2) % Mz == 0) &&
  (Bz < A) &&
  (A * Bz < Mz * Mz)

private lemma primeCert_isPrime_and_ge5 {c : PrimeCert} {B_sq : ℕ}
    (hc : checkPrimeCert c B_sq = true) : IsPrime c.p ∧ 5 ≤ c.p := by
  unfold checkPrimeCert at hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h5, hlt⟩, hndiv⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact ⟨isPrime_of_hasDivFrom_false c.p 35 (by omega) (by omega) hndiv, h5⟩

private lemma primeCert_log3_eq {c : PrimeCert} {B_sq : ℕ}
    (hc : checkPrimeCert c B_sq = true) : Nat.log 3 c.p = c.log3p := by
  unfold checkPrimeCert at hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h5, _⟩, _⟩, hle⟩, hlt⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have h1 : c.log3p ≤ Nat.log 3 c.p := Nat.le_log_of_pow_le (by decide : 1 < 3) hle
  have h2 : Nat.log 3 c.p < c.log3p + 1 := Nat.log_lt_of_lt_pow (by omega) hlt
  omega

/-- **Theorem 2.1 (`primeCert_excludes_prime_pow_dvd`):**
Soundness of the reflected 2D `p`-adic Gauss lattice certificate: if `checkPrimeCert c B_sq = true`,
then for EVERY `(S, K)` with `1 ≤ K`, `3^K < 2^S`, and `K² + S² ≤ B_sq`,
`¬ (c.p ^ c.e ∣ 2^S - 3^K)` and `padicVal c.p (2^S - 3^K) ≤ c.e - 1`. -/
theorem primeCert_excludes_prime_pow_dvd (c : PrimeCert) (B_sq : ℕ)
    (hc : checkPrimeCert c B_sq = true)
    (S K : ℕ) (hK : 1 ≤ K) (hlt : 3 ^ K < 2 ^ S) (hB : K ^ 2 + S ^ 2 ≤ B_sq) :
    ¬ (c.p ^ c.e ∣ (2 ^ S - 3 ^ K)) ∧ padicVal c.p (2 ^ S - 3 ^ K) ≤ c.e - 1 := by
  have hp5 := primeCert_isPrime_and_ge5 hc
  have hp : IsPrime c.p := hp5.1
  have h5 : 5 ≤ c.p := hp5.2
  unfold checkPrimeCert at hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hm1⟩, he2⟩, ha1⟩, ha_mod⟩, ha_nwie⟩,
    hmp2⟩, hmp3⟩, hmpa⟩, hdet⟩, hlat1⟩, hlat2⟩, hB1⟩, hB2⟩
  -- Deduce 2^m ≡ a, 3^m ≡ b, a^alpha ≡ b (mod p^e)
  have h2m : c.a ≡ 2 ^ c.m [MOD c.p ^ c.e] := by
    simpa [one_mul] using modPowOpt_sound (c.p ^ c.e) 16 2 c.m 1 c.a hmp2
  have h3m : c.b ≡ 3 ^ c.m [MOD c.p ^ c.e] := by
    simpa [one_mul] using modPowOpt_sound (c.p ^ c.e) 16 3 c.m 1 c.b hmp3
  have ha_alp : c.b ≡ c.a ^ c.alpha [MOD c.p ^ c.e] := by
    simpa [one_mul] using modPowOpt_sound (c.p ^ c.e) 128 c.a c.alpha 1 c.b hmpa
  -- Non-Wieferich valuation v_p(a - 1) = 1 and ¬ p ∣ a
  have hp_dvd_a1 : c.p ∣ c.a - 1 := by
    refine ⟨c.a / c.p, ?_⟩
    have hdm := Nat.div_add_mod c.a c.p
    omega
  have hp_ndvd_a : ¬ (c.p ∣ c.a) := by
    intro hd
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  have hv_a1 : padicVal c.p (c.a - 1) = 1 := by
    apply (padicVal_eq_iff hp.1 (by omega : 0 < c.a - 1)).2
    refine ⟨by simpa using hp_dvd_a1, ?_⟩
    intro h2
    have hsq : c.p ^ 2 = c.p * c.p := sq c.p
    rw [hsq] at h2
    exact ha_nwie (Nat.mod_eq_zero_of_dvd h2)
  -- Core contradiction: assume p^e ∣ (2^S - 3^K)
  have hndvd : ¬ (c.p ^ c.e ∣ (2 ^ S - 3 ^ K)) := by
    intro hdvd
    -- Step 1: 2^S ≡ 3^K [MOD p^e]
    have h23 : 2 ^ S ≡ 3 ^ K [MOD c.p ^ c.e] := by
      have hsub := Nat.sub_add_cancel hlt.le
      obtain ⟨q, hq⟩ := hdvd
      have hEq : 2 ^ S = 3 ^ K + c.p ^ c.e * q := by linarith
      rw [Nat.ModEq, hEq, Nat.add_mul_mod_self_left]
    -- Step 2: raise to power m and substitute 2^m ≡ a, 3^m ≡ a^alpha
    have h23m : (2 ^ c.m) ^ S ≡ (3 ^ c.m) ^ K [MOD c.p ^ c.e] := by
      have hpow := h23.pow c.m
      simpa [← pow_mul, mul_comm] using hpow
    have haSK : c.a ^ S ≡ c.a ^ (c.alpha * K) [MOD c.p ^ c.e] := by
      have hL : c.a ^ S ≡ (2 ^ c.m) ^ S [MOD c.p ^ c.e] := h2m.pow S
      have hR1 : (3 ^ c.m) ^ K ≡ c.b ^ K [MOD c.p ^ c.e] := h3m.symm.pow K
      have hR2 : c.b ^ K ≡ (c.a ^ c.alpha) ^ K [MOD c.p ^ c.e] := ha_alp.pow K
      have hR : (3 ^ c.m) ^ K ≡ c.a ^ (c.alpha * K) [MOD c.p ^ c.e] := by
        simpa [← pow_mul] using hR1.trans hR2
      exact (hL.trans h23m).trans hR
    -- Step 3: deduce p^(e - 1) ∣ (S - alpha * K) in ℤ via LTE
    have hM_dvd : ((c.p ^ (c.e - 1) : ℕ) : ℤ) ∣ (S : ℤ) - (c.alpha : ℤ) * (K : ℤ) := by
      have hlte_step : ∀ d : ℕ, 0 < d → c.a ^ d ≡ 1 [MOD c.p ^ c.e] → c.p ^ (c.e - 1) ∣ d := by
        intro d hd hcong
        have ha_pow_gt : 1 < c.a ^ d := by
          calc 1 = 1 ^ d := (one_pow d).symm
            _ < c.a ^ d := Nat.pow_lt_pow_left ha1 (by omega)
        have hdvd_pow : c.p ^ c.e ∣ c.a ^ d - 1 := by
          have h1 : (c.a ^ d - 1) + 1 = c.a ^ d := Nat.sub_add_cancel ha_pow_gt.le
          have hmod : c.a ^ d % c.p ^ c.e = 1 % c.p ^ c.e := hcong
          have hpe1 : 1 < c.p ^ c.e := by
            calc 1 < c.p := by omega
              _ = c.p ^ 1 := (pow_one _).symm
              _ ≤ c.p ^ c.e := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.mod_eq_of_lt hpe1] at hmod
          apply Nat.dvd_of_mod_eq_zero
          have hdm := Nat.div_add_mod (c.a ^ d) (c.p ^ c.e)
          rw [hmod] at hdm
          have : c.a ^ d - 1 = c.p ^ c.e * (c.a ^ d / c.p ^ c.e) := by omega
          rw [this, Nat.mul_mod_right]
        have hv_ge : c.e ≤ padicVal c.p (c.a ^ d - 1) :=
          (padicVal_dvd_iff hp.1 (by omega : 0 < c.a ^ d - 1)).mp hdvd_pow
        have hlte := lte_odd_prime_sub hp (by omega : 3 ≤ c.p) ha1 hd hp_dvd_a1 hp_ndvd_a
        rw [one_pow, hv_a1] at hlte
        have hv_d : c.e - 1 ≤ padicVal c.p d := by omega
        exact (padicVal_dvd_iff hp.1 hd).mpr hv_d
      have hcop : ∀ n : ℕ, Nat.Coprime (c.a ^ n) (c.p ^ c.e) := fun n =>
        ((hp.coprime_of_not_dvd hp_ndvd_a).symm.pow_left n).pow_right c.e
      by_cases hEq : S = c.alpha * K
      · rw [hEq]; simp
      · rcases lt_or_gt_of_ne hEq with hlt' | hgt'
        · set d := c.alpha * K - S
          have hd_pos : 0 < d := by omega
          have hmul : c.a ^ S * 1 ≡ c.a ^ S * c.a ^ d [MOD c.p ^ c.e] := by
            rw [mul_one, ← pow_add, show S + d = c.alpha * K by omega]
            exact haSK
          have hd_cong : c.a ^ d ≡ 1 [MOD c.p ^ c.e] :=
            (Nat.ModEq.cancel_left_of_coprime (hcop S).symm hmul).symm
          have hdvd_d : c.p ^ (c.e - 1) ∣ d := hlte_step d hd_pos hd_cong
          have hsubZ : (S : ℤ) - (c.alpha : ℤ) * (K : ℤ) = -(d : ℤ) := by
            dsimp [d]; omega
          rw [hsubZ]
          exact dvd_neg.mpr (Int.ofNat_dvd.mpr hdvd_d)
        · set d := S - c.alpha * K
          have hd_pos : 0 < d := by omega
          have hmul : c.a ^ (c.alpha * K) * c.a ^ d ≡ c.a ^ (c.alpha * K) * 1 [MOD c.p ^ c.e] := by
            rw [mul_one, ← pow_add, show c.alpha * K + d = S by omega]
            exact haSK
          have hd_cong : c.a ^ d ≡ 1 [MOD c.p ^ c.e] :=
            Nat.ModEq.cancel_left_of_coprime (hcop (c.alpha * K)).symm hmul
          have hdvd_d : c.p ^ (c.e - 1) ∣ d := hlte_step d hd_pos hd_cong
          have hsubZ : (S : ℤ) - (c.alpha : ℤ) * (K : ℤ) = (d : ℤ) := by
            dsimp [d]; omega
          rw [hsubZ]
          exact Int.ofNat_dvd.mpr hdvd_d
    -- Step 4: Contradict via 2D Gauss lattice lower bound!
    have hM_pos : (0 : ℤ) < ((c.p ^ (c.e - 1) : ℕ) : ℤ) := by
      exact_mod_cast pow_pos (by omega : 0 < c.p) (c.e - 1)
    have hB1' : (B_sq : ℤ) < c.x1 ^ 2 + c.y1 ^ 2 := by
      simpa only [sq] using hB1
    have hB2' : (c.x1 ^ 2 + c.y1 ^ 2) * (B_sq : ℤ) < ((c.p ^ (c.e - 1) : ℕ) : ℤ) ^ 2 := by
      simpa only [sq] using hB2
    have hshort := lattice_short_vector_lower_bound
      (M := ((c.p ^ (c.e - 1) : ℕ) : ℤ)) (α := (c.alpha : ℤ))
      (x₁ := c.x1) (y₁ := c.y1) (x₂ := c.x2) (y₂ := c.y2)
      (B_sq := (B_sq : ℤ)) (K := (K : ℤ)) (S := (S : ℤ))
      hM_pos hdet
      (Int.dvd_iff_emod_eq_zero.mpr hlat1)
      (Int.dvd_iff_emod_eq_zero.mpr hlat2)
      hB1' hB2' (Or.inl (by omega)) hM_dvd
    have hB_Z : (K : ℤ) ^ 2 + (S : ℤ) ^ 2 ≤ (B_sq : ℤ) := by exact_mod_cast hB
    linarith
  refine ⟨hndvd, ?_⟩
  by_contra hge
  have hle : c.e ≤ padicVal c.p (2 ^ S - 3 ^ K) := by omega
  exact hndvd ((padicVal_dvd_iff hp.1 (Nat.sub_pos_of_lt hlt)).mpr hle)

/-! ## Section 3: Generic `P`-Smooth Exclusion Engine (T20 Large-`S` + 2D Gauss Lattice Medium-`S`) -/

/-- Strict ascending sort check on a list of natural numbers (implies `Nodup`). -/
def isStrictlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a < b) && isStrictlySorted (b :: rest)

private lemma isStrictlySorted_pairwise_lt (l : List ℕ)
    (h : isStrictlySorted l = true) : l.Pairwise (· < ·) := by
  match l with
  | [] => exact List.Pairwise.nil
  | [_] => exact List.pairwise_singleton _ _
  | a :: b :: rest =>
    unfold isStrictlySorted at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := isStrictlySorted_pairwise_lt (b :: rest) h.2
    rw [List.pairwise_cons]
    refine ⟨?_, ih⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 x hx')

private lemma isStrictlySorted_nodup (l : List ℕ)
    (h : isStrictlySorted l = true) : l.Nodup :=
  (isStrictlySorted_pairwise_lt l h).imp (fun hlt => ne_of_lt hlt)

/-- Linear-time `O(target)` verifier checking that every integer `q ∈ [cur, target]` is either
in the sorted list `ps` or composite (via `hasDivFrom`). -/
def checkCoversFrom (cur target : ℕ) (ps : List ℕ) : ℕ → Bool
  | 0 => decide (target < cur)
  | fuel + 1 =>
    if target < cur then true
    else match ps with
      | p :: rest =>
        if cur == p then checkCoversFrom (cur + 1) target rest fuel
        else hasDivFrom cur 2 35 && checkCoversFrom (cur + 1) target (p :: rest) fuel
      | [] => hasDivFrom cur 2 35 && checkCoversFrom (cur + 1) target [] fuel

private lemma checkCoversFrom_sound (cur target : ℕ) (ps : List ℕ) (fuel : ℕ)
    (hcur : 2 ≤ cur) (h : checkCoversFrom cur target ps fuel = true) :
    ∀ q : ℕ, Nat.Prime q → cur ≤ q → q ≤ target → q ∈ ps := by
  induction fuel generalizing cur ps with
  | zero =>
    unfold checkCoversFrom at h
    have hlt : target < cur := of_decide_eq_true h
    intro q _ h1 h2; omega
  | succ fuel ih =>
    unfold checkCoversFrom at h
    by_cases hlt : target < cur
    · intro q _ h1 h2; omega
    · simp only [hlt, ↓reduceIte] at h
      intro q hq h1 h2
      cases ps with
      | nil =>
        simp only [Bool.and_eq_true] at h
        by_cases hqc : q = cur
        · subst hqc
          exact absurd hq (hasDivFrom_true_not_prime q 2 35 (by decide) h.1)
        · exact ih (cur + 1) [] (by omega) h.2 q hq (by omega) h2
      | cons p rest =>
        by_cases hcp : cur = p
        · have hbeq : (cur == p) = true := beq_iff_eq.mpr hcp
          simp only [hbeq, ↓reduceIte] at h
          by_cases hqc : q = cur
          · subst hqc; rw [hcp]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem p (ih (cur + 1) rest (by omega) h q hq (by omega) h2)
        · have hbeq : (cur == p) = false := beq_false_of_ne hcp
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
          by_cases hqc : q = cur
          · subst hqc
            exact absurd hq (hasDivFrom_true_not_prime q 2 35 (by decide) h.1)
          · exact ih (cur + 1) (p :: rest) (by omega) h.2 q hq (by omega) h2

/-- Reflected `smoothWeight` computed over a certificate list using verified `log3p`. -/
def certSmoothWeight : List PrimeCert → ℕ
  | [] => 0
  | c :: cs => 2 * (c.log3p + 1) * (192 * (c.p - 2) * (c.p - 1) + 1) + certSmoothWeight cs

/-- Reflected exponent-budget sum `∑ (log3p + 1) * (e - 1)` over a certificate list. -/
def certExpSum : List PrimeCert → ℕ
  | [] => 0
  | c :: cs => (c.log3p + 1) * (c.e - 1) + certExpSum cs

/-- Single reflected verifier checking an entire `P`-smooth certificate suite! -/
def checkSmoothCertSuite (certs : List PrimeCert) (S₀ L5 maxPrime expBudget : ℕ) : Bool :=
  let ps := certs.map PrimeCert.p
  let B_sq := 2 * S₀ * S₀
  let A := certSmoothWeight certs
  let m₁ := max 24 (2 * L5 + 8)
  isStrictlySorted ps &&
  certs.all (fun c => checkPrimeCert c B_sq) &&
  checkCoversFrom 5 maxPrime ps (maxPrime + 1) &&
  (5 ^ L5 ≤ A + 20) &&
  (A + 20 < 5 ^ (L5 + 1)) &&
  (max 4 (A * m₁ * m₁ + 18 * (2 * m₁ + 1) + 1) == S₀) &&
  (certExpSum certs ≤ expBudget)

private lemma smoothWeight_eq_certSmoothWeight (certs : List PrimeCert) (B_sq : ℕ)
    (hnodup : (certs.map PrimeCert.p).Nodup)
    (hall : ∀ c ∈ certs, checkPrimeCert c B_sq = true) :
    smoothWeight (certs.map PrimeCert.p).toFinset = certSmoothWeight certs := by
  induction certs with
  | nil => simp [smoothWeight, certSmoothWeight]
  | cons c cs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hc : checkPrimeCert c B_sq = true := hall c (by simp)
    have hcs : ∀ x ∈ cs, checkPrimeCert x B_sq = true := fun x hx => hall x (by simp [hx])
    have hnotmem : c.p ∉ (cs.map PrimeCert.p).toFinset := by
      simpa [List.mem_toFinset] using hnodup.1
    rw [List.map_cons, List.toFinset_cons, smoothWeight, Finset.sum_insert hnotmem,
      ← smoothWeight, ih hnodup.2 hcs, certSmoothWeight, primeCert_log3_eq hc]

private lemma prod_bound_of_cert_list (certs : List PrimeCert) (B_sq S K : ℕ)
    (hnodup : (certs.map PrimeCert.p).Nodup)
    (hall : ∀ c ∈ certs, checkPrimeCert c B_sq = true)
    (hK : 1 ≤ K) (hlt : 3 ^ K < 2 ^ S) (hB : K ^ 2 + S ^ 2 ≤ B_sq) :
    ∏ p ∈ (certs.map PrimeCert.p).toFinset, p ^ padicVal p (2 ^ S - 3 ^ K) ≤
      3 ^ certExpSum certs := by
  induction certs with
  | nil => simp [certExpSum]
  | cons c cs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hc : checkPrimeCert c B_sq = true := hall c (by simp)
    have hcs : ∀ x ∈ cs, checkPrimeCert x B_sq = true := fun x hx => hall x (by simp [hx])
    have hnotmem : c.p ∉ (cs.map PrimeCert.p).toFinset := by
      simpa [List.mem_toFinset] using hnodup.1
    have hv_le : padicVal c.p (2 ^ S - 3 ^ K) ≤ c.e - 1 :=
      (primeCert_excludes_prime_pow_dvd c B_sq hc S K hK hlt hB).2
    have hlog3 : Nat.log 3 c.p = c.log3p := primeCert_log3_eq hc
    have hp_le_3 : c.p ≤ 3 ^ (c.log3p + 1) := by
      rw [← hlog3]
      exact (Nat.lt_pow_succ_log_self (by decide) c.p).le
    have hterm : c.p ^ padicVal c.p (2 ^ S - 3 ^ K) ≤ 3 ^ ((c.log3p + 1) * (c.e - 1)) := by
      calc c.p ^ padicVal c.p (2 ^ S - 3 ^ K)
          ≤ c.p ^ (c.e - 1) := Nat.pow_le_pow_right (by have := (primeCert_isPrime_and_ge5 hc).2; omega) hv_le
        _ ≤ (3 ^ (c.log3p + 1)) ^ (c.e - 1) := Nat.pow_le_pow_left hp_le_3 _
        _ = 3 ^ ((c.log3p + 1) * (c.e - 1)) := (pow_mul _ _ _).symm
    have hrest := ih hnodup.2 hcs
    rw [List.map_cons, List.toFinset_cons, Finset.prod_insert hnotmem, certExpSum, pow_add]
    exact Nat.mul_le_mul hterm hrest

/-- Elementary induction proving `(12000 + m) ^ 9 < 3 ^ (88 + m)` for every `m : ℕ`, so that
`3 ^ 11912 < 2 ^ S - 3 ^ K` for ALL `K ≥ 12,000` (and in particular ALL `K ≥ 190,537`)! -/
theorem pow9_lt_three_pow_from_12000 : ∀ m : ℕ, (12000 + m) ^ 9 < 3 ^ (88 + m) := by
  intro m
  induction m with
  | zero =>
    norm_num
  | succ m ih =>
    have h11 : 11 ^ 9 < 3 * 10 ^ 9 := by norm_num
    have hlin : 10 * (12000 + m + 1) ≤ 11 * (12000 + m) := by omega
    have hpow : (10 * (12000 + m + 1)) ^ 9 ≤ (11 * (12000 + m)) ^ 9 :=
      Nat.pow_le_pow_left hlin 9
    rw [mul_pow, mul_pow] at hpow
    have hpos : 0 < (12000 + m) ^ 9 := by positivity
    have hstep : 10 ^ 9 * (12000 + m + 1) ^ 9 < 10 ^ 9 * (3 * (12000 + m) ^ 9) := by
      calc 10 ^ 9 * (12000 + m + 1) ^ 9 ≤ 11 ^ 9 * (12000 + m) ^ 9 := hpow
        _ < (3 * 10 ^ 9) * (12000 + m) ^ 9 := Nat.mul_lt_mul_of_pos_right h11 hpos
        _ = 10 ^ 9 * (3 * (12000 + m) ^ 9) := by ring
    have hnext : (12000 + m + 1) ^ 9 < 3 * (12000 + m) ^ 9 := Nat.lt_of_mul_lt_mul_left hstep
    calc (12000 + (m + 1)) ^ 9 = (12000 + m + 1) ^ 9 := by rw [Nat.add_assoc]
      _ < 3 * (12000 + m) ^ 9 := hnext
      _ < 3 * 3 ^ (88 + m) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 3 ^ (88 + (m + 1)) := by rw [← Nat.add_assoc, pow_succ, mul_comm]

/-- Helper: reconstruct any positive natural number whose prime factors all lie in `P` as
`∏ p ∈ P, p ^ padicVal p m`. -/
private lemma prod_padicVal_of_prime_factors_mem (P : Finset ℕ) (hP : ∀ p ∈ P, IsPrime p)
    (m : ℕ) (hm : 0 < m) (hpf : ∀ q : ℕ, Nat.Prime q → q ∣ m → q ∈ P) :
    m = ∏ p ∈ P, p ^ padicVal p m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      have h1 : ∀ p ∈ P, p ^ padicVal p 1 = 1 := by
        intro p hp
        have h2 : 2 ≤ p := (hP p hp).1
        have hv : padicVal p 1 = 0 := by
          apply (padicVal_eq_iff h2 (by decide)).2
          refine ⟨by simp, ?_⟩
          intro hd
          rw [zero_add, pow_one] at hd
          have := Nat.le_of_dvd (by decide) hd
          omega
        simp [hv]
      rw [Finset.prod_eq_one h1]
    · set q := m.minFac
      have hq_prime : Nat.Prime q := Nat.minFac_prime hm1
      have hq_dvd : q ∣ m := Nat.minFac_dvd m
      have hq_mem : q ∈ P := hpf q hq_prime hq_dvd
      have hq_isP : IsPrime q := hP q hq_mem
      obtain ⟨m', hm'⟩ := hq_dvd
      have hm'_pos : 0 < m' := by
        by_contra h0
        have : m' = 0 := by omega
        rw [this, mul_zero] at hm'
        omega
      have hm'_lt : m' < m := by
        have hq2 : 2 ≤ q := hq_prime.two_le
        nlinarith
      have hpf' : ∀ r : ℕ, Nat.Prime r → r ∣ m' → r ∈ P :=
        fun r hr hrm' => hpf r hr (dvd_trans hrm' ⟨q, by linarith⟩)
      have hih := ih m' hm'_lt hm'_pos hpf'
      have hsplit : ∀ p ∈ P, p ^ padicVal p m =
          (if p = q then q else 1) * p ^ padicVal p m' := by
        intro p hp
        have hp_isP : IsPrime p := hP p hp
        rw [hm', padicVal_mul hp_isP hq_prime.pos hm'_pos]
        by_cases hpq : p = q
        · subst hpq
          rw [padicVal_self hp_isP.1, pow_add, pow_one]
          simp
        · have hv0 : padicVal p q = 0 := by
            apply (padicVal_eq_iff hp_isP.1 hq_prime.pos).2
            refine ⟨by simp, ?_⟩
            intro hd
            rcases hq_prime.eq_one_or_self_of_dvd p (by simpa using hd) with h1 | hself
            · have := hp_isP.1; omega
            · exact hpq hself
          rw [hv0, zero_add]
          simp [hpq]
      calc m = q * m' := hm'
        _ = q * ∏ p ∈ P, p ^ padicVal p m' := by rw [← hih]
        _ = (∏ p ∈ P, (if p = q then q else 1)) * ∏ p ∈ P, p ^ padicVal p m' := by
              rw [Finset.prod_ite_eq' P q (fun _ => q)]
              simp [hq_mem]
        _ = ∏ p ∈ P, ((if p = q then q else 1) * p ^ padicVal p m') := by
              rw [Finset.prod_mul_distrib]
        _ = ∏ p ∈ P, p ^ padicVal p m := Finset.prod_congr rfl (fun p hp => (hsplit p hp).symm)

/-- Helper: `2^S - 3^K` is coprime to `2` and `3` whenever `1 ≤ K` and `3^K < 2^S`. -/
private lemma collatz_den_not_dvd_two_three (S K : ℕ) (hK : 1 ≤ K) (hlt : 3 ^ K < 2 ^ S) :
    ¬ (2 ∣ (2 ^ S - 3 ^ K)) ∧ ¬ (3 ∣ (2 ^ S - 3 ^ K)) := by
  have hS1 : 1 ≤ S := by have := (collatz_den_archimedean_lower_bound S K hlt).2.2 hK; omega
  have hadd : (2 ^ S - 3 ^ K) + 3 ^ K = 2 ^ S := Nat.sub_add_cancel hlt.le
  constructor
  · have h2e : 2 ^ S % 2 = 0 := by
      have : S = (S - 1) + 1 := by omega
      rw [this, pow_succ]; omega
    have h3o : 3 ^ K % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    intro h2
    have := Nat.mod_eq_zero_of_dvd h2
    omega
  · intro h3
    have h3K : 3 ∣ 3 ^ K := dvd_pow_self 3 (by omega)
    have h3_2S : 3 ∣ 2 ^ S := by rw [← hadd]; exact Nat.dvd_add h3 h3K
    have hcop : Nat.Coprime 3 (2 ^ S) := (by decide : Nat.Coprime 3 2).pow_right S
    have h1 := Nat.dvd_gcd (dvd_refl 3) h3_2S
    rw [hcop.gcd_eq_one] at h1
    exact (by decide : ¬ (3 ∣ 1)) h1

/-- **Theorem 3.1 (`diophantine_largest_prime_of_cert_suite`):**
Master pure-Diophantine theorem uniting T20's `collatz_den_not_smooth_large` (`S ≥ S₀`) with our
reflected 2D `p`-adic Gauss lattice certificate suite (`S < S₀`) and T13's Archimedean bound
(`K ≥ 12,000`): for EVERY `K ≥ 12,000` and EVERY `S` with `3^K < 2^S` (no upper bound on `S`),
`2^S - 3^K` MUST have a prime divisor `q > maxPrime`! -/
theorem diophantine_largest_prime_of_cert_suite
    (certs : List PrimeCert) (S₀ L5 maxPrime : ℕ)
    (hsuite : checkSmoothCertSuite certs S₀ L5 maxPrime 11912 = true)
    (S K : ℕ) (hK : 12000 ≤ K) (hlt : 3 ^ K < 2 ^ S) :
    ∃ q : ℕ, Nat.Prime q ∧ maxPrime < q ∧ q ∣ (2 ^ S - 3 ^ K) := by
  unfold checkSmoothCertSuite at hsuite
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hsuite
  rcases hsuite with ⟨⟨⟨⟨⟨⟨hsort, hall⟩, hcov⟩, h5lo⟩, h5hi⟩, hcut⟩, hexp⟩
  set P : Finset ℕ := (certs.map PrimeCert.p).toFinset
  have hnodup : (certs.map PrimeCert.p).Nodup := isStrictlySorted_nodup _ hsort
  have hP_prime : ∀ p ∈ P, IsPrime p ∧ 5 ≤ p := by
    intro p hp
    have hmem : p ∈ certs.map PrimeCert.p := List.mem_toFinset.mp hp
    obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hmem
    exact primeCert_isPrime_and_ge5 (hall c hc_mem)
  -- Verify smoothCutoff P = S₀
  have hA_eq : smoothWeight P = certSmoothWeight certs :=
    smoothWeight_eq_certSmoothWeight certs (2 * S₀ * S₀) hnodup hall
  have hL5_eq : Nat.log 5 (smoothWeight P + 20) = L5 := by
    rw [hA_eq]
    have h1 : L5 ≤ Nat.log 5 (certSmoothWeight certs + 20) :=
      Nat.le_log_of_pow_le (by decide : 1 < 5) h5lo
    have h2 : Nat.log 5 (certSmoothWeight certs + 20) < L5 + 1 :=
      Nat.log_lt_of_lt_pow (by omega) h5hi
    omega
  have hS0_eq : smoothCutoff P = S₀ := by
    unfold smoothCutoff
    dsimp only
    rw [hL5_eq, hA_eq]
    simpa only [sq, mul_assoc] using hcut
  -- Prove ¬ IsSmoothOver P (2^S - 3^K) by splitting at S₀
  have hnot_smooth : ¬ IsSmoothOver P (2 ^ S - 3 ^ K) := by
    by_cases hS_big : S₀ ≤ S
    · rw [← hS0_eq] at hS_big
      exact collatz_den_not_smooth_large P hP_prime S K (by omega) hlt hS_big
    · intro ⟨_, hprod⟩
      have hKltS : K < S := ((collatz_den_archimedean_lower_bound S K hlt).2.2 (by omega)).2
      have hB : K ^ 2 + S ^ 2 ≤ 2 * S₀ * S₀ := by nlinarith
      generalize hE : (11912 : ℕ) = E at hexp
      have hD_le : 2 ^ S - 3 ^ K ≤ 3 ^ E := by
        rw [hprod]
        exact (prod_bound_of_cert_list certs (2 * S₀ * S₀) S K hnodup hall (by omega) hlt hB).trans
          (Nat.pow_le_pow_right (n := 3) (Nat.succ_pos 2) hexp)
      -- Archimedean lower bound: 3^E < 2^S - 3^K for all K ≥ 12000 (E = 11912)
      have harch := (collatz_den_archimedean_lower_bound S K hlt).1 (by omega)
      obtain ⟨m, hm⟩ : ∃ m, K = 12000 + m := ⟨K - 12000, by omega⟩
      have h9 := pow9_lt_three_pow_from_12000 m
      have h3pos : 0 < 3 ^ E := pow_pos (Nat.succ_pos 2) E
      have hK9_mul : K ^ 9 * 3 ^ E < 3 ^ K := by
        calc K ^ 9 * 3 ^ E = (12000 + m) ^ 9 * 3 ^ E := by rw [hm]
          _ < 3 ^ (88 + m) * 3 ^ E := Nat.mul_lt_mul_of_pos_right h9 h3pos
          _ = 3 ^ (12000 + m) := by rw [← pow_add]; congr 1; omega
          _ = 3 ^ K := by rw [← hm]
      have hmul : K ^ 9 * (2 ^ S - 3 ^ K) ≤ K ^ 9 * 3 ^ E :=
        Nat.mul_le_mul_left (K ^ 9) hD_le
      exact absurd (lt_of_le_of_lt (harch.trans hmul) hK9_mul) (Nat.lt_irrefl _)
  -- Conclude existence of a prime divisor q > maxPrime
  by_contra hall_small
  push Not at hall_small
  apply hnot_smooth
  refine ⟨Nat.sub_pos_of_lt hlt, ?_⟩
  apply prod_padicVal_of_prime_factors_mem P (fun p hp => (hP_prime p hp).1) (2 ^ S - 3 ^ K)
    (Nat.sub_pos_of_lt hlt)
  intro q hq hqdvd
  have h23 := collatz_den_not_dvd_two_three S K (by omega) hlt
  have hq2 : q ≠ 2 := fun h2 => h23.1 (h2 ▸ hqdvd)
  have hq3 : q ≠ 3 := fun h3 => h23.2 (h3 ▸ hqdvd)
  have hq5 : 5 ≤ q := by
    have := hq.two_le
    by_contra hlt5
    interval_cases q
    · exact hq2 rfl
    · exact hq3 rfl
    · exact (by decide : ¬ Nat.Prime 4) hq
  have hqle : q ≤ maxPrime := by
    by_contra hgt
    exact hall_small q hq (by omega) hqdvd
  exact List.mem_toFinset.mpr
    (checkCoversFrom_sound 5 maxPrime (certs.map PrimeCert.p) (maxPrime + 1) (by decide) hcov q hq hq5 hqle)

/-! ## Section 4: The 167-Prime Certificate Suite (`5 ≤ p ≤ 1009`) & Pure Diophantine Flagship Theorems -/

/-- Exact 167-prime 2D Gauss-reduced `p`-adic lattice certificate suite covering ALL odd primes
`5 ≤ p ≤ 1009` (generated by `scripts/wave22_22d.py`, zero Wieferich primes since `1009 < 1093`). -/
def primeCerts1009 : List PrimeCert := [
  ⟨5, 1, 4, 44, 16, 81, 419982941596076574942669889357, -792083063009347, 326305615680121, -484891771794879, -1235533891312178⟩,
  ⟨7, 1, 6, 37, 64, 729, 988387230838188742054953643180, -321404070159221, -805221870447309, 2768522234423629, -1314408351060440⟩,
  ⟨11, 2, 10, 30, 1024, 59049, 728939090509758700004838378050, -151231254984743, -1275053439233893, 1291752196697160, 401661573669323⟩,
  ⟨13, 2, 12, 28, 4096, 531441, 344669752813770479219480417146, -702994311888108, 543337553254675, -986844860994775, -933639731073824⟩,
  ⟨17, 2, 16, 25, 65536, 43046721, 276114035638558766814170609913, 186494013867851, 377728559115796, -785733278768896, 228719255869155⟩,
  ⟨19, 2, 18, 25, 262144, 387420489, 4547604493834135243554008205178, -481179440787838, 190226566393701, -3594368889704851, -8759764282153615⟩,
  ⟨23, 2, 11, 23, 2048, 177147, 776674708024427242437839258019, -253318523421141, 129779670945173, -1527132506743718, -2801436195731015⟩,
  ⟨29, 3, 28, 22, 268435456, 22876792454961, 1246342066401728719917197708136, -131028876520198, -908271237387581, 5490426118175251, -1114613725773201⟩,
  ⟨31, 3, 30, 21, 1073741824, 205891132094649, 172481135548204649987667926215, -764372676728532, -269989218450851, 356744153250383, -752870257161849⟩,
  ⟨37, 3, 36, 20, 68719476736, 150094635296999121, 495425070590490559919173298957, -354194058377692, -370333720004973, 1034833653575821, -682389184004995⟩,
  ⟨41, 3, 40, 20, 1099511627776, 12157665459056928801, 4227908507493150081257034915413, 423307502488476, -283985862757949, 4867005012109369, 7115809510935055⟩,
  ⟨43, 3, 42, 20, 4398046511104, 109418989131512359209, 3065595663688966634526980615578, -1510369791917813, -1509500918626578, 3140261438920292, -4053009964605887⟩,
  ⟨47, 3, 23, 19, 8388608, 94143178827, 1111788801708504013905834858477, 147591475251696, 1168609743717007, -1128054448261519, -445841494180364⟩,
  ⟨53, 3, 52, 19, 4503599627370496, 6461081889226673298932241, 4515031523731253270533869093786, -2928444529754381, 923151341466822, -1330910738449562, -3298613864822225⟩,
  ⟨59, 3, 58, 19, 288230376151711744, 4710128697246244834921603689, 49985210181659614844928408023518, -5672429803751412, -5791653485919713, 8352893676664469, -4701764798644877⟩,
  ⟨61, 3, 60, 18, 1152921504606846976, 42391158275216203514294433201, 734044943481334598424485523783, 775951979618817, 339929464705892, -904241863726430, 2493034264187333⟩,
  ⟨67, 3, 66, 18, 73786976294838206464, 30903154382632612361920641803529, 3196996233278548985785010480295, -2220910892036141, -1108472574443156, 2717174253100799, -3618236610004563⟩,
  ⟨71, 3, 35, 17, 34359738368, 50031545098999707, 335734245503347875485747759437, 496687136213334, -155646817627297, 216183422524153, 771812542397020⟩,
  ⟨73, 3, 36, 17, 68719476736, 150094635296999121, 241761597518656849775788358671, 596779766013398, -504086123312605, 482405650997609, 682335274304842⟩,
  ⟨79, 3, 78, 17, 302231454903657293676544, 142587356171426555944174084056491, 1862246120564840184116482455731, -1024355169765286, -1040777125509181, 1118621831666585, -1110340592963426⟩,
  ⟨83, 4, 82, 17, 4835703278458516698824704, 362775851213116356908322070750938, 2861721363755759248799792088955, -1818028508618811, 648811864775960, -1459998409462403, -2269247148096091⟩,
  ⟨89, 4, 88, 17, 309485009821345068724781056, 1050527971365339813525676730987418, 4915241540613328210674420707383, -433626440861103, 1748407310360594, -8378267760512315, -1955846656528917⟩,
  ⟨97, 4, 48, 16, 281474976710656, 79766443076872509863361, 105408841463933281760688176751, 223721993923033, -291008886961256, 1344962541275262, 1081052125250137⟩,
  ⟨101, 4, 100, 16, 1267650600228229401496703205376, 8273437852055589651896547918045, 507888518466530685023784665796, -123790379516987, 794141755632552, -1417160990419542, -287116321663591⟩,
  ⟨103, 4, 102, 16, 5070602400912917605986812821504, 49326522936498982221236394063149, 11620002132085153003347528182, -455846573455183, -112860857861813, 732881442772134, -3236294565244855⟩,
  ⟨107, 4, 106, 16, 81129638414606681695789005144064, 29510143903429092903249129692718, 1843269329604991819733465927696, -1237782184503574, -412263393059351, 903921268674051, -1927946549327933⟩,
  ⟨109, 4, 108, 16, 324518553658426726783156020576256, 130970771311197915914772416649578, 2358629086271210085097496780613, -930382310133482, 888091415276039, -1634323611907803, -2355003600460676⟩,
  ⟨113, 4, 112, 16, 245168989776275810793054442882809, 647306104614925588380460487718527, 4243170486932956898744709589975, 1324361560531054, -2096141732438301, 1658271941072661, 2097839020010024⟩,
  ⟨127, 4, 126, 15, 22895780277574910658207335407296, 8458827132263166178168951089267, 254544660228927884554752359670, -77096817968647, 492623799174424, -533541137083789, -273962284534959⟩,
  ⟨131, 4, 130, 15, 26495171956611716753564103920168, 30899895531703674438948322442963, 333550841527303652663352434427, 182302735988207, -592930302674996, 585100344522749, 501381344879931⟩,
  ⟨137, 4, 136, 15, 4945109755638742650722907868016, 112198715184649260439210733788122, 218280190916893198446494185172, 342413917319998, 812542007877607, -837135034842675, 409768075336618⟩,
  ⟨139, 4, 138, 15, 105392172701958028668763065628947, 53143738269601608863772238414240, 400973552621963712439423390118, -342036187037850, -467849298565633, 1383138126089527, -1046658283906893⟩,
  ⟨149, 4, 148, 15, 119106006671031236427380282588996, 238672550316061110329048128016798, 2454415754409453915580254947982, 788150116307027, -752674921932578, 1987504947136892, 1474817930870475⟩,
  ⟨151, 4, 150, 15, 194390542426938152185759781460754, 331164824570738938939867198281948, 1444638333038415452622682339155, 721955542151913, 219935623272937, -1566878510983660, 3960458727903837⟩,
  ⟨157, 4, 156, 15, 266272361979671998340085568103047, 160577229911593184047332063975043, 2405918565340064325658611669995, 1731088328365421, -654862986495502, 1353738843655626, 2681452709265857⟩,
  ⟨163, 4, 162, 15, 972730860862723267264129493204701, 1296668987148950514217323276429781, 9210708063828503968878613097910, -29747761121489, 1135940726318941, -8207672039951129, -759243760723300⟩,
  ⟨167, 4, 83, 15, 9671406556917033397649408, 1952729035111652130773496776369480, 6633021448470699558486380975358, 2977541687702387, 1717604295467142, -1479868566169839, 3553634498522093⟩,
  ⟨173, 4, 172, 15, 1083898790584546014797040477219844, 2643361063158218461158579072006144, 4010074040714447248463393456916, 4242270053735493, -921702047504582, 2395591164269843, 4549976256559931⟩,
  ⟨179, 4, 178, 15, 3429197733587907205960045170798858, 4710250315509741674748256363446133, 30424290801960487210068088125322, 1585870610382829, -970568488551446, 9087260018202317, 16299741554556231⟩,
  ⟨181, 4, 180, 15, 4164302810178173601356143939897982, 1699999624689161559494349601410241, 9754241337085623388007147615276, 4638247320392055, -201155102223314, 638858547673454, 8704945329690843⟩,
  ⟨191, 4, 95, 15, 39614081257132168796771975168, 5382640146146770818433529313284927, 1550387805966729025765021706167, -3048463310266876, 6171572112783367, -10474285865836387, -7003853241849357⟩,
  ⟨193, 4, 96, 14, 79228162514264337593543950336, 38698453442110564355753124981960, 265024251336454838372624282088, -335868260162000, 478697500079113, -780521315361161, -422444806339531⟩,
  ⟨197, 4, 196, 15, 9164514265160496604519092676596922, 21989785379069240333245878578807045, 103411531505312422711245608643962, 4239395887338823, -932685872540980, 8449659884630333, 29417900709239123⟩,
  ⟨199, 4, 198, 14, 128451423556908958825062243762582, 17288414382857073886018170666766, 648062651344858575807518795002, 5115502192887, -765567828712850, 1001927832881366, 93207048535677⟩,
  ⟨211, 4, 210, 14, 309849540455795485800354109648904, 295126505666784442018126971714181, 850996546324635543797087601035, 749237449365698, 166361144925691, -175698082123483, 2154057627625461⟩,
  ⟨223, 4, 222, 14, 393844733479579125875316897745778, 702554540313065025990329193803127, 534557590418218217679817687447, 1104887761987856, -146356701535867, 481978505378109, 2988581084528705⟩,
  ⟨227, 4, 226, 14, 714603359297009731696369546300207, 90543655047332613073767418371355, 2865028298731042537310136564473, -1090915977953365, -612628527159576, 1264864626627957, -3185021926501199⟩,
  ⟨229, 4, 228, 14, 527149311105523103796948783498565, 3816606282486601906705362335163, 3585737909335391148343368270739, -450409152447010, -1355250739091419, 3089090159115201, -1279495524124957⟩,
  ⟨233, 4, 232, 14, 1198028190813074259997540845970295, 653068116620198116067963339865710, 638683645809546799878838923433, 510495089346979, -461053511742114, 5700063581809064, 6537168949369523⟩,
  ⟨239, 4, 119, 14, 1913830812406179264589319536583794, 1980314741318050497502593138700177, 6671626438668027731982641431685, -1915721362156735, 1943284279251509, -2266675722996926, -2034227576283751⟩,
  ⟨241, 4, 120, 14, 350778525570621744390603026731820, 1674314743715835270249434297601670, 645232446265787684939991892351, 773363959368029, 926266370460769, -6251367776688667, 4475601000266862⟩,
  ⟨251, 5, 250, 14, 588654983661259558222724068215125, 900632873656959446532201789181512, 11192570682379118261895911428441, -3043997030164961, 1250460918352395, -2315629698553690, -4204764050999341⟩,
  ⟨257, 5, 256, 14, 4004714045949290092608170173270651, 756717193989291483650146221895095, 21107319501958618380937952009173, 2848712394178289, -3003886221489869, 4485412838318549, 2760262809820784⟩,
  ⟨263, 5, 131, 14, 6839205234048553243898524260582273, 158308191526351332596392192964818, 336060208385762221138759197048, 3471668487894758, 4498432169643245, -2359281576827031, 5239287723226426⟩,
  ⟨269, 5, 268, 14, 5032980685403622572470131538828944, 8923647224495021636420643575106291, 13004343418395017527938916694271, 790431231185773, -1683113896523412, 18448881768000515, 9571394618167973⟩,
  ⟨271, 5, 270, 14, 6671875184237080123624191174169589, 7155381005554021475064695417817082, 27281442997840587561257294649588, 374585158675614, 1362027980294357, -29087440421749871, 7749450297586726⟩,
  ⟨277, 5, 276, 14, 11732060256014494306206856049795794, 6419840994815168545800807540639393, 19096809569822839760377058346045, -3400807317995791, -6627633245261463, 8329796731586225, -387465996131362⟩,
  ⟨281, 5, 280, 14, 4417667323805571216414199577960740, 671364428958235141250124490118199, 4315927369666720446793470284399, 5381423319218236, 6174478001652745, -6566769700933977, 5121158304241466⟩,
  ⟨283, 5, 282, 14, 6286535789278925970142284696172218, 11412798740480024097197946063041480, 11590281779105399044065906284593, -4392059857081127, 1214168789571324, -3122432192985662, -16140984064489925⟩,
  ⟨293, 5, 292, 13, 60451731809393611358635430990183, 74829049445159605147216333480370, 9335491713010808648624890489, -299976154898961, 357155690902856, -745548910668461, -446858167340185⟩,
  ⟨307, 5, 102, 13, 5070602400912917605986812821504, 190463216667519195020318555630185, 342174400463531572360354493559, -684436299171713, -392109481157599, 324646750703393, -838076686839538⟩,
  ⟨311, 5, 155, 13, 212239857103302053034085374458182, 69695179151263447467514246763633, 777910094679576481864435404790, 242657502510026, 849657888153209, -1006631386599517, -150799080271682⟩,
  ⟨313, 5, 156, 13, 26040353634180510718336719699988, 162512671148828262686437229113219, 155399830142692508615787837688, -215969128321975, 773490316728483, -1036428327460857, -381976547212570⟩,
  ⟨317, 5, 316, 13, 112699350199152066921429115942965, 322540442718378640415097610920903, 430513377741379224601406776589, 250597183954677, -602392494535141, 1581022460004355, 308482976061178⟩,
  ⟨331, 5, 330, 13, 31499122056459912179095113402649, 454548265394200289663744006934686, 1495900157626958941245703160950, 507299447898189, -1055210404302688, 1232217838880359, 846269561709621⟩,
  ⟨337, 5, 168, 13, 692373369085890648455937852880188, 265190431553035758962596936854407, 1741635350051851216527941400341, 695043342960970, -196443991237279, 1126859865308919, 2768582451136444⟩,
  ⟨347, 5, 346, 13, 348415192511556874283399050602985, 205584271491396342937532373819045, 445290287020706114855961198541, 340777170327963, 9955395920974, -414725376407218, 8930883767680143⟩,
  ⟨349, 5, 348, 13, 1110365981462547392154798874900568, 540665502598062492120269353940980, 2992557224251203339271268315258, 463331384602406, 350405755462223, -3273184399584975, 4571721990073496⟩,
  ⟨353, 5, 352, 13, 966531615087639229165608968201282, 839242645964717343710764998311982, 1085009751971685456832064411652, 1605510832917641, -80592146620600, 773104674572006, 2292948963018601⟩,
  ⟨359, 5, 179, 13, 518870435779990287473996987656372, 1002385787527398427547238061856711, 2322131353129299222392754772715, 404622776438661, -221475033959689, 4729395662682112, 8737479190452333⟩,
  ⟨367, 5, 366, 13, 277554835721364390416438422310072, 1383597369653305957577564223950861, 3466330617586786631122451480232, -1341595102544353, 1891029751604682, -2240836681733582, -1291570497865429⟩,
  ⟨373, 5, 372, 13, 1025251029406371297286819910670559, 2309939057770682381920770961950833, 296730152925207315513150967376, -2157690798701859, 166597392250250, 20042874410014, -3362921031529119⟩,
  ⟨379, 5, 378, 13, 3027138004538783392707037743575351, 145248733428883129832862517314931, 4573880014261429775729942661174, 68834470339393, 1985701228782717, -4426003504033766, -74986583241917⟩,
  ⟨383, 5, 191, 13, 2944080072679521088017194060913443, 1694416114748770638578197343361154, 2911495391219507374202046437055, -1932290752549851, -1875367737339605, 3168102086647919, -2081225332589266⟩,
  ⟨389, 5, 388, 13, 2645090422166402601364374063271656, 323829070055362705915544604012305, 9745186653016671647437072878557, -409573916444209, 3647220564425084, -3056417628191799, -2096042743267645⟩,
  ⟨397, 5, 396, 13, 5078770164520387758144350026355395, 5433955892333078734895874733663329, 14572108947157025997955338996460, -2439958891579667, -2479882538593899, 2708662789487891, -3529098493522496⟩,
  ⟨401, 5, 400, 13, 2358111705287480773818847639564442, 4023666098650652142625630386234133, 10152942260125049252343534006659, -32042230454599, 4025611280375045, -4303990683750480, 1207230820127801⟩,
  ⟨409, 5, 204, 13, 8010300606535426446157077365780446, 5157951199166203715591440720151263, 19066482106222542406937654705717, -579491004312591, -236125389574327, 13322349879662188, -32383829243426755⟩,
  ⟨419, 5, 418, 13, 5576676506332298444799007702063397, 2200900695729160931622077398513125, 6938904693781577846328822988787, 2805324880510663, 1815365097008303, -4761652649888324, 7355894342402403⟩,
  ⟨421, 5, 420, 13, 12367369152738824112321803185034720, 11823305572338402161720294199312804, 18016024309990148295009468038009, 672779765004271, 732789788288948, -23170607960311476, 20842614744376783⟩,
  ⟨431, 5, 43, 13, 8796093022208, 328256967394537077627, 38361628528380507276349715707883, 6342256785417592, 319715740195867, 633070862013245, 6510546975681978⟩,
  ⟨433, 5, 216, 13, 1490242941370214552214151077064507, 9924469604810140022691316569830512, 11862356623719138734163781798950, -3167049069423091, 2508571522297341, -6927183912935350, -8228213832730321⟩,
  ⟨439, 5, 146, 13, 5017641368674928346315187379774952, 18642213728986698832432868080595164, 40677184937588524825477442122633, -4225071316865116, 409079831708175, 299949920498917, -12155673761410981⟩,
  ⟨443, 5, 442, 13, 7058281276313606702434804648861202, 19014899670528839496444283374041249, 9938332588601825298117210218846, -480684841450117, 719586822906852, -55066603732334823, -36411032189075665⟩,
  ⟨449, 5, 448, 13, 19451327841515449817830401544515288, 8767764116306634264117637285683884, 20684198304649218517069003791121, 34348504977143, 5043937133444936, -13297740974939861, 1837863796909935⟩,
  ⟨457, 5, 228, 13, 5205909384819917162528596925672223, 6688889830909805826758332564778761, 37642890691535154912402206651831, 4909173486792343, -6676616853839929, 8113942558742866, 5868670420407609⟩,
  ⟨461, 5, 460, 13, 31468721555783848614400867556616550, 10576891324304529584676965329325198, 63582523084481503092145331637529, 2347946135308287, 6438664998581605, -12224392959762139, 5717063617775798⟩,
  ⟨463, 5, 462, 13, 30003041771971215701381850937070794, 23969894957187758977054722884962467, 59876670821975771541238440621736, 4380223137403867, 3973108062757507, -10683515705165075, 12464651145138968⟩,
  ⟨467, 5, 466, 13, 11260082599666902931435522500807407, 7891264099326088262582901772896810, 81792873848620805690638480594142, 7352369208000911, 6759152527428588, -5084642323919534, 9960017045143079⟩,
  ⟨479, 5, 239, 12, 13478434170879176073480375927071, 42597459178375318501663135740668, 282815142922012403176387013894, -274593804031467, -393219028473200, 425255084163796, -500208229385437⟩,
  ⟨487, 5, 486, 12, 84564228498582785540732486596413, 98962041053265130314736774816000, 36105343552743747627986844625, -321308223280654, -30598043616373, 123391456542077, -1125606295796573⟩,
  ⟨491, 5, 490, 12, 33401547261609929844488786746712, 83998743144048007629420624946002, 69184701748820837892014784112, 19162855514954, 528692158518799, -755446060107065, 23532991935414⟩,
  ⟨499, 5, 166, 12, 112769344737035549428101660605423, 218344335711565806383637576640803, 280648799128992443859832118830, 141151845327486, 252517807543991, -1473085276529915, 748595087898769⟩,
  ⟨503, 5, 251, 12, 40964829425665949669894961327010, 86033596266544568840306635315170, 133736725987887663759198371648, 443747384012927, -210342364067325, 415487116849926, 978254059749511⟩,
  ⟨509, 5, 508, 12, 295054773200037115535731901085599, 154519343911585348448541911640005, 530843043724027248162255326414, 512009716540129, 308243530691263, -287552552697909, 987311551584698⟩,
  ⟨521, 5, 520, 12, 226233937519416203950729180920513, 13573758093207663914419710754988, 630059629481434133830423233834, 383781503538928, 640560308036801, -769871959992265, 715490378058327⟩,
  ⟨523, 5, 522, 12, 186417352790692991245872327249818, 205870029299579146968827315762583, 121459000862139386771628513734, -386842613348326, -261733443577495, 895127056509635, -1464433276398077⟩,
  ⟨541, 5, 540, 13, 278254879283304487480605742311778193, 230483606584999912110958497238283333, 43090934076234459668512951267591, 1680173606053157, 9614850972743260, -63181749198774729, 12562084420898513⟩,
  ⟨547, 5, 546, 13, 378396758458662666615055618263562425, 366033560322514567019544587296515166, 360438885521140711068985842997947, -24420527416681451, 11138695882309434, -21816663780935498, -19431758470927559⟩,
  ⟨557, 5, 556, 12, 208465599317417568565553441499833, 97677391588418672930982985931474, 530856337199985237065009280526, -1059740258855556, -206629502510695, 63694707804251, -1498383290626558⟩,
  ⟨563, 5, 562, 12, 485215513799907247656376419961146, 112312117397078148336073808032976, 505069218188376394786920222245, -1211339693142886, 116273988876527, 344491357990443, -1520119832333768⟩,
  ⟨569, 5, 568, 12, 790041033981542004644177971102603, 10770406776059354589908804441798, 1635317034986694101553094301788, 208607756451825, -1379868827608261, 1480545761367779, -90337594218214⟩,
  ⟨571, 5, 570, 12, 403424912299759940518326383061205, 696985347576458995953068405029914, 611992346090611391164085717803, -291151524483647, -433305080258422, 3213535884530893, -2443138184221275⟩,
  ⟨577, 5, 144, 12, 1211429893382048690333117543228833, 266611372518115911843789696942012, 2041421163793158148749723579763, -189731235188822, -1120126729471599, 2097416889841117, -56640729126245⟩,
  ⟨587, 5, 586, 12, 694917028857511308798079325775414, 120140590721060743403281177403292, 2084972209996882910735265127549, -1017729493767829, 9404777269818, 223153479445815, -2803537160515877⟩,
  ⟨593, 5, 592, 12, 1815213414984354391504497817290619, 1850934207219081361525219316066836, 2428933622909012460876749894585, -9373750750589, 1825013213043519, -1750876205018211, 721223532850268⟩,
  ⟨599, 5, 299, 12, 1770627446871414262155452823519482, 2108273550969026142664424357533758, 2211172991481194432608617722845, 1387132970643182, 79312519441031, 427616572192893, 2592343128833551⟩,
  ⟨601, 5, 75, 12, 37778931862957161709568, 2010422932645617402289357170415434, 3642625324966350242478633219940, -1452742437739937, -595290511695880, 1548401584766155, -1909004351875473⟩,
  ⟨607, 5, 606, 12, 2004318757618257367433442630731918, 2371047012471269523539698234008906, 3601884542261671604927901359504, -412363914812375, 1775447192423079, -2160043659672342, -695136431509187⟩,
  ⟨613, 5, 612, 12, 2374181473679578079525908353063835, 1925561434244712431124405174634375, 1641723874733909169152837790005, -1740839329527559, 338970240388580, -384532845132877, -2563317883013903⟩,
  ⟨617, 5, 616, 12, 400097096967126304916322426209363, 2367217064624936128991900511968583, 4630807488869414473129837279743, -1175723460538959, -895708965361783, 2208363819650435, -2513550700566892⟩,
  ⟨619, 5, 618, 12, 85722242319663706064705627250052, 2024426419101778162122352668036120, 1036095993659485663537245720061, -1491443286014088, -1304749623314587, 1905854489654761, -1760315785408524⟩,
  ⟨631, 5, 630, 12, 2838733803783731889713184390198961, 1622933375956888520582696961658340, 1702800535140237331631337263141, -1406642694399870, -1871514680615857, 2440537409019613, -1241797619054707⟩,
  ⟨641, 5, 640, 12, 3140202200084330308578727916675971, 4017973961858594870360752221349443, 4711414542811130709045330306010, 1083210614059281, -2400547636208045, 2833520539621789, 650393749018856⟩,
  ⟨643, 5, 214, 12, 1488893738096223701543163523162011, 1519538227723498392619068966412051, 979522399803980537818430509490, 1798805786448315, -173356816188587, 744194411754821, 4246814368411372⟩,
  ⟨647, 5, 323, 12, 424936912211356179422542636577680, 1388016724014759512248197894188923, 3376186907750157399004285347104, -51428762271428, -2541119270212381, 3270141854944423, -132297608114555⟩,
  ⟨653, 5, 652, 12, 1023443995561545116006934206822381, 4028872316300671939365584065449317, 1988212906825493479867625866343, 1894295720307687, -1806953551968998, 3357420724257991, 1656946188269917⟩,
  ⟨659, 5, 658, 12, 3396326374155779730261156946871178, 544132112108228534612199860549189, 4589772051333029395618179076525, 1194011785843857, 1842700300852687, -3818678589287444, 2632408853690383⟩,
  ⟨661, 5, 660, 12, 652973687905781437208746163834134, 6220583116105060851810888261597137, 10225667485992367617093717755893, -1539310667422908, -2662628928906055, 3070848843976027, -1525567553355372⟩,
  ⟨673, 5, 336, 12, 3425583152234314816829094963312747, 6496077484804819582330651543938219, 3532358528468337340635952473913, 1350754381335456, 2030130093233347, -3840035394442219, 3725642640959539⟩,
  ⟨677, 5, 676, 12, 2395946001734266894116032769554659, 5459852000499026993423399251764889, 10349276645554197225998970370173, -1021850576190272, 3264993402061137, -3489028365392429, -2251417518216550⟩,
  ⟨683, 5, 682, 12, 5059943481075407933421184860046325, 2720526590349234341555195959999708, 7826544100628518341158789749554, -1463411471940497, 530158330870392, -2742144528568961, -9316650027653515⟩,
  ⟨691, 5, 690, 12, 10700159657312863525072013217462899, 4543358934402531408949723262715006, 3474346147484887509204304169893, 609030220099033, 2461415883585597, -6800312692577446, 675469038943813⟩,
  ⟨701, 5, 700, 12, 13230864870103973639701621305722007, 11183042168776742022301708192690459, 18135361629302964650334748136984, 40512622642458, -481096447323059, 41450179446315121, 3571358985801189⟩,
  ⟨709, 5, 708, 12, 14195987117366529943554322056147685, 10476660338255094908378803279784720, 4909922326992410726197367129372, -35842579470857, -3785046396607614, 6027707774617553, 1631861569765369⟩,
  ⟨719, 5, 359, 12, 10662280356449507613796527203857827, 17902627876224645232749946653932770, 9350271541021008439348633811495, -2629415499707661, -3314938492376615, 5205986229227767, -3532959763962374⟩,
  ⟨727, 5, 242, 12, 9383292022660952763679141300078806, 15387161562117965140765210610910484, 27989617289564979259421442310296, -4255481483142458, -1732649669659251, 3959183902095777, -5433781944075362⟩,
  ⟨733, 6, 732, 12, 9502857337530676208806865644703886, 15678741266515772389134068502467036, 26388617899179811337760089868242, -2704780245672379, 2192030028612012, -5816629314212153, -7420256294060539⟩,
  ⟨739, 6, 738, 12, 21503901764309897565011439106767296, 13377575370970304883774270670664742, 26805524500527209418644353410623, -1645249925197055, -3465399081435928, 8773053191082238, -3341379548887605⟩,
  ⟨743, 6, 371, 12, 8324657084669119057066427547127987, 12459964889233777151015377069027135, 24283451172897732208806852534946, 4344609662808141, -1474173363028778, 3625491115899436, 7538349182921339⟩,
  ⟨751, 6, 750, 12, 25418160198887332553318807824002526, 18585501381621135628279947495695578, 12868820988026347118149655647716, -1065107303603983, 1547466476984101, -19309832662311377, -12184135954571078⟩,
  ⟨757, 6, 756, 12, 20784286260674790038142159710059686, 10630573438579087094913963821724971, 10615577563260376264950511036652, -581185707277383, -3758621374133926, 11949588307327225, -3209688221080721⟩,
  ⟨761, 6, 760, 12, 35618267679493449553806265226004761, 16255095590846000377417028206470311, 27186488719606238638590835708063, 1848125474409422, -5993136153082309, 6732207014268419, 4991204032261995⟩,
  ⟨769, 6, 384, 12, 25922323055242042749771776987440352, 40367921827641178937378672019229342, 37078042348434935171171390437835, -1752428786284252, -5641208471667393, 9844094664429385, -46865000796082⟩,
  ⟨773, 6, 772, 12, 43827780024145256558021437400798699, 34708727798675204051648771801111621, 53842559189373195433357546388415, -708853435779458, -1260084036009729, 35816221098174325, -19396746897720244⟩,
  ⟨787, 6, 786, 12, 34509160867576813447386618169428273, 47900582887888943122569340116856986, 10009774642364608776077733735967, 412607714030269, -7217536268649989, 9746518703073528, 3363130256282959⟩,
  ⟨797, 6, 796, 12, 38199754783210575978900692513401739, 4687017086406242173463169387827695, 22720988243031003224091170290599, -2204776007153958, -7662067116173443, 8937268163658197, -6324336475506529⟩,
  ⟨809, 6, 808, 12, 36154052736537456168187429998199307, 70316301431229610196024967385580318, 78780694619364790921869727552813, 7707710400860723, -1469583013595607, -1471529178209676, 12884566342367167⟩,
  ⟨811, 6, 810, 12, 6023523046289509500923127194063271, 62827164519359664532214720122479110, 33207505475266099189294483978951, -3430212372183867, -6065987674944230, 13290139194632972, -5598749184468753⟩,
  ⟨821, 6, 820, 12, 53165332757004646677160280978048183, 13177297301554143575032847156743003, 71788833514909948609961960406533, 6150846054939418, 1081113710816589, -4059892130918451, 17857602173412599⟩,
  ⟨823, 6, 822, 12, 38202740194886791193119752222171305, 47647309264222513649787342528269787, 62952098244428192906837177576496, -10026819912889868, -2705639881946471, 1287287311647609, -11353961163017066⟩,
  ⟨827, 6, 826, 12, 100106285020867066941216274397485258, 60294864312423298941638991322116068, 107209525383217115347020785221424, 2299486559873133, -4048662208245238, 22628302971017429, 13977047308936937⟩,
  ⟨829, 6, 828, 12, 96835793114072095314561383826958672, 86093281746568989799781487379823289, 11447466727064621835466817331195, 2218177059771661, 6871143689929762, -17770062224275973, 2247778652238023⟩,
  ⟨839, 6, 419, 12, 9454933591733483341398685299289727, 11218441712418669934094896034220204, 96311569891005794958478955035266, 4767214532572339, -9666637794654979, 12530136657402003, 5009264207235818⟩,
  ⟨853, 6, 852, 12, 46155021899449783461640218684111012, 23676508993681267216783830496355154, 85415600743669550730116271507538, 6167824654016893, 2148216722101777, -7889681328463498, 25455851199330207⟩,
  ⟨857, 6, 856, 12, 54699509082927059225232287768817077, 39473695790073207646435946515389049, 129612072957477744374565314187698, 1022355544984993, -10892493020716838, 17175947521696261, -3860134052853525⟩,
  ⟨859, 6, 858, 12, 3001296156862959352166650939664166, 85652087435085048824038621384232049, 35116964945728084686413275863479, 6263049277101227, 7782580511392538, -12355296252356722, 14648305057556749⟩,
  ⟨863, 6, 431, 12, 53001536351381360157303917719994675, 131436134279283955043583336306348814, 44362965495143773260022430620331, 8807073023656761, -1278740196290513, 599855748773650, 22366564827279317⟩,
  ⟨877, 6, 876, 11, 132764309535234024922470121750849, 184806742113140789530745242245065, 133064468615839636794708663415, -238024678598507, 238101098074951, -489153303197722, -641458787282361⟩,
  ⟨881, 6, 880, 11, 37628667310175283670566969243219, 111475491550758259293600229689104, 145900330883857574775753055326, 303832098008419, 373847023108113, -519956377520212, 287322666730255⟩,
  ⟨883, 6, 882, 11, 118820104020448298416664568555012, 81996433609970038883695011764011, 46901693408093515164973735764, -246346830561599, 354128644592647, -585326220462649, -328242625270854⟩,
  ⟨887, 6, 443, 11, 190268924866965405658509031632461, 197226573868125740646875261289610, 101610273238983744119219166463, -494298942808119, 124005835531253, -122094883271714, -579252779135153⟩,
  ⟨907, 6, 906, 11, 84559929777297656243314955803450, 47166695319999773924713066638774, 180851970575974040009373702043, -285320815363989, 71267999907263, -354704020250351, -1231904392158824⟩,
  ⟨911, 6, 455, 12, 178560215516149355177205008904220440, 229421476235904152130036145070906035, 34517683530175600184592929140616, -6859043767253917, -392335812177783, 4766714308260764, -52019744743740647⟩,
  ⟨919, 6, 306, 11, 188680872663666033062834765171153, 318352337986473578136921105951864, 191482357077265023409252993887, 427011091663951, -508397813606979, 357338508340700, 580827423712051⟩,
  ⟨929, 6, 928, 11, 111953724140746179498950411680869, 372688523443587075343177515838039, 417932392829467653643039295346, 37876134888033, -476160809031523, 982487299116550, 289928164116047⟩,
  ⟨937, 6, 234, 11, 438604475718093924968053920796372, 178794459475541033160899579991832, 35388278550907020658094176966, 235911537956303, -462586850354429, 859548030609845, 525851515941648⟩,
  ⟨941, 6, 940, 12, 296871255675294451636459604649384357, 152228482001815789060476222545740387, 326522462183996173674611006831771, 7651055976851104, -10174423476632775, 32060871982649251, 24317388474597479⟩,
  ⟨947, 6, 946, 11, 34616690591060843199378887884333, 224199034739114644966665191980799, 348483181576844687116620234305, -632452579030801, -459293142279491, 683096244137920, -421145364011129⟩,
  ⟨953, 6, 952, 11, 233575919257414759272862970540049, 451703594813514238657519100550879, 113701975535496583700826801168, 352057429477361, 206690606815650, -753363526407619, 1312860285974459⟩,
  ⟨967, 6, 966, 11, 621372887829906019325947065456054, 565366636394715609356422007671137, 151302559129170965994394536349, 318842607925245, 354634117623674, -963448819545326, 1170672225652905⟩,
  ⟨971, 6, 970, 11, 7310342077495284327871074721003, 286751518968455395983830006742350, 511969006680480147300753556366, -33252295921471, 611504446815653, -1230029833468614, 213726890709371⟩,
  ⟨977, 6, 976, 11, 420084585589493343458204536075233, 178363118421296997742723311336218, 551913382380392065049930754022, -290297514590104, -689081725886877, 1074568853314149, -178907406015394⟩,
  ⟨983, 6, 491, 11, 751883241993803900083404723545609, 425341503826505446019330937158220, 239426819393096552113649441358, 256652602501364, 566810790797933, -1253533189322197, 513988508237032⟩,
  ⟨991, 6, 990, 11, 640589371831910178588832314620867, 165015155956154248005283671284720, 71821899962113970227397772203, -504271308647736, -181090679340245, 735601680868277, -1547477045682051⟩,
  ⟨997, 6, 332, 11, 281166226304983282740839799193865, 77223930112621143836120863688303, 861497130362688598116707363232, -267037098792934, -396217295275497, 1583230140542787, -1284835007627365⟩,
  ⟨1009, 6, 504, 11, 39590183856125425456980447731283, 651491321429733760292360728039005, 21874265027650178711831649347, 256975157711087, -836856813331081, 1276418530064384, 99442800166831⟩
]

/-- Kernel-verified soundness check of all 167 `p`-adic Gauss lattice certificates (`5 ≤ p ≤ 1009`),
covering every prime `5 ≤ p ≤ 1012` against T20's `smoothCutoff = 183,009,317,129,723` (`expBudget = 11,912`). -/
private theorem primeCerts1009_verified :
    checkSmoothCertSuite primeCerts1009 183009317129723 15 1012 11912 = true := by
  decide

/-- Finite set of all 167 odd primes `5 ≤ p ≤ 1009`. -/
def primes5To1009 : Finset ℕ :=
  (primeCerts1009.map PrimeCert.p).toFinset

/-- Finite set of all 169 primes `2 ≤ p ≤ 1009` (`{2, 3} ∪ primes5To1009`). -/
def primes2To1009 : Finset ℕ :=
  insert 2 (insert 3 primes5To1009)

/-- Helper: any positive number having a prime divisor `q ≥ B` cannot be `P`-smooth over primes
`< B`, nor equal to any power `m^e` with `m < B`. -/
private lemma exclusions_of_large_prime_factor_pos {D B : ℕ} (hD : 0 < D)
    (hex : ∃ q : ℕ, Nat.Prime q ∧ B ≤ q ∧ q ∣ D) :
    (∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ p < B) → ¬ IsSmoothOver P D) ∧
    (∀ m e : ℕ, m < B → D ≠ m ^ e) := by
  obtain ⟨q, hq_prime, hqB, hqdvd⟩ := hex
  constructor
  · intro P hP ⟨_, hprod⟩
    rw [hprod] at hqdvd
    have hmem_dvd : ∃ p ∈ P, q ∣ p ^ padicVal p D := by
      have hP' : ∀ s : Finset ℕ, q ∣ ∏ p ∈ s, p ^ padicVal p D → ∃ p ∈ s, q ∣ p ^ padicVal p D := by
        intro s
        induction s using Finset.induction with
        | empty =>
          intro h1
          simp only [Finset.prod_empty] at h1
          exact absurd h1 hq_prime.not_dvd_one
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          intro hmul
          rcases hq_prime.dvd_mul.mp hmul with h1 | h2
          · exact ⟨a, Finset.mem_insert_self a s, h1⟩
          · obtain ⟨p, hp, hpd⟩ := ih h2
            exact ⟨p, Finset.mem_insert_of_mem hp, hpd⟩
      exact hP' P hqdvd
    obtain ⟨p, hp_mem, hqp⟩ := hmem_dvd
    have hq_dvd_p : q ∣ p := hq_prime.dvd_of_dvd_pow hqp
    obtain ⟨hp_prime, hp_lt⟩ := hP p hp_mem
    rcases hp_prime.eq_one_or_self_of_dvd q hq_dvd_p with h1 | hself
    · exact hq_prime.ne_one h1
    · omega
  · intro m e hm hme
    by_cases hm0 : m = 0
    · subst hm0
      cases e with
      | zero =>
        simp only [pow_zero] at hme
        rw [hme] at hqdvd
        exact hq_prime.not_dvd_one hqdvd
      | succ e' =>
        simp only [zero_pow (Nat.succ_ne_zero e')] at hme
        omega
    · rw [hme] at hqdvd
      have hqm : q ∣ m := hq_prime.dvd_of_dvd_pow hqdvd
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hqm
      omega

/-- **Theorem 4.1 (`diophantine_largest_prime_ge_1013_of_K_ge_12000`):**
Pure Diophantine all-`(K, S)` `p`-adic non-resonance theorem: for EVERY `K ≥ 12,000` (hence EVERY
`K ≥ 190,537`) and EVERY `S : ℕ` with `3^K < 2^S` (NO upper bound on `S` required!),
`2^S - 3^K` has a prime divisor **`q ≥ 1013`**! -/
theorem diophantine_largest_prime_ge_1013_of_K_ge_12000 (S K : ℕ)
    (hK : 12000 ≤ K) (hlt : 3 ^ K < 2 ^ S) :
    ∃ q : ℕ, Nat.Prime q ∧ 1013 ≤ q ∧ q ∣ (2 ^ S - 3 ^ K) := by
  obtain ⟨q, hq, hgt, hdvd⟩ :=
    diophantine_largest_prime_of_cert_suite primeCerts1009 183009317129723 15 1012
      primeCerts1009_verified S K hK hlt
  exact ⟨q, hq, by omega, hdvd⟩

/-- **Theorem 4.2 (`diophantine_not_smooth_and_not_prime_pow_le_1009`):**
Pure Diophantine corollary for EVERY `K ≥ 190,537` (in fact `K ≥ 12,000`) and EVERY `S` with
`3^K < 2^S`:
1. `∃ q, Nat.Prime q ∧ 1013 ≤ q ∧ q ∣ (2^S - 3^K)`;
2. `¬ IsSmoothOver P (2^S - 3^K)` for EVERY finite set `P` of primes `< 1013` (in particular
   `{2, 3, 5, 7, 11, 13, 17, 19, 23}`, `{5, 7, 11, 13, 17, 19, 23}`, `{5, 13, 23}`, `primes5To1009`,
   and `primes2To1009`);
3. `2^S - 3^K ≠ m^e` for EVERY `m ≤ 1012` and EVERY `e : ℕ` (in particular EVERY prime `p ≤ 1009`). -/
theorem diophantine_not_smooth_and_not_prime_pow_le_1009 (S K : ℕ)
    (hK : 190537 ≤ K) (hlt : 3 ^ K < 2 ^ S) :
    (∃ q : ℕ, Nat.Prime q ∧ 1013 ≤ q ∧ q ∣ (2 ^ S - 3 ^ K)) ∧
    (∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ p < 1013) → ¬ IsSmoothOver P (2 ^ S - 3 ^ K)) ∧
    ¬ IsSmoothOver ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) (2 ^ S - 3 ^ K) ∧
    ¬ IsSmoothOver ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ) (2 ^ S - 3 ^ K) ∧
    (∀ m e : ℕ, m ≤ 1012 → 2 ^ S - 3 ^ K ≠ m ^ e) := by
  have hex := diophantine_largest_prime_ge_1013_of_K_ge_12000 S K (by omega) hlt
  have hEx := exclusions_of_large_prime_factor_pos (Nat.sub_pos_of_lt hlt) hex
  refine ⟨hex, hEx.1, ?_, ?_, fun m e hm => hEx.2 m e (by omega)⟩
  · apply hEx.1
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide⟩
  · apply hEx.1
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide⟩

/-! ## Section 5: 100% Unconditional All-`K` Exclusions Directly on Frozen `Collatz.iter` -/

private lemma primes5To1009_all_prime_lt_1013 :
    ∀ p ∈ primes5To1009, Nat.Prime p ∧ p < 1013 := by
  have hsuite := primeCerts1009_verified
  unfold checkSmoothCertSuite at hsuite
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hsuite
  have hall := hsuite.1.1.1.1.1.2
  have hcov : ∀ c ∈ primeCerts1009, c.p < 1013 := by
    have hchk : primeCerts1009.all (fun c => decide (c.p < 1013)) = true := by decide
    simpa [List.all_eq_true] using hchk
  intro p hp
  have hmem : p ∈ primeCerts1009.map PrimeCert.p := List.mem_toFinset.mp hp
  obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hmem
  have hp_isP := (primeCert_isPrime_and_ge5 (hall c hc_mem)).1
  have hp_natP : Nat.Prime c.p := by
    rw [Nat.prime_def_lt]
    refine ⟨hp_isP.1, fun m hlt hd => ?_⟩
    rcases hp_isP.2 m hd with rfl | rfl
    · rfl
    · omega
  exact ⟨hp_natP, hcov c hc_mem⟩

private lemma primes2To1009_all_prime_lt_1013 :
    ∀ p ∈ primes2To1009, Nat.Prime p ∧ p < 1013 := by
  intro p hp
  simp only [primes2To1009, Finset.mem_insert] at hp
  rcases hp with rfl | rfl | hp'
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact primes5To1009_all_prime_lt_1013 p hp'

/-- Helper: every nontrivial frozen `Collatz.iter` cycle satisfies `K ≥ 190,537`, `S ≥ 301,994`,
`3^K < 2^S`, and `S < 2 * K`. -/
private lemma frozen_cycle_unconditional_KS_bounds {n L : ℕ} (h : IsNontrivialFrozenCycle n L) :
    190537 ≤ oddCount L n ∧
    301994 ≤ evenCount L n ∧
    3 ^ oddCount L n < 2 ^ evenCount L n ∧
    evenCount L n < 2 * oddCount L n := by
  have hlen := unconditional_frozen_cycle_length_ge_492531 h
  obtain ⟨_, hKpos, h32, _, x_min, _, _, _, hx3, _, _, heliahou, _⟩ :=
    frozen_cycle_exact_step_ratio_and_min h
  have hS_lt_2K : evenCount L n < 2 * oddCount L n := by
    have h4x : 3 * x_min + 1 < 4 * x_min := by omega
    have hpow : (3 * x_min + 1) ^ oddCount L n < (4 * x_min) ^ oddCount L n :=
      Nat.pow_lt_pow_left h4x (by omega)
    have h4pow : (4 * x_min) ^ oddCount L n = 2 ^ (2 * oddCount L n) * x_min ^ oddCount L n := by
      rw [mul_pow, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    have hlt2 : 2 ^ evenCount L n * x_min ^ oddCount L n <
        2 ^ (2 * oddCount L n) * x_min ^ oddCount L n := by
      rw [← h4pow]; exact lt_trans heliahou hpow
    have h2lt : 2 ^ evenCount L n < 2 ^ (2 * oddCount L n) := Nat.lt_of_mul_lt_mul_right hlt2
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2lt
  exact ⟨hlen.2.2.1, hlen.2.2.2.1, h32, hS_lt_2K⟩

/-- **Theorem 5.1 (`collatz_cycle_den_largest_prime_ge_1013`, Flagship Unconditional Theorem):**
100% unconditionally (ZERO `RawFloor`, ZERO external axioms), for EVERY nontrivial cycle
`IsNontrivialFrozenCycle n L` of frozen `Collatz.iter`, the cycle denominator
`D = 2 ^ evenCount L n - 3 ^ oddCount L n` has a prime divisor **`q ≥ 1013`** (`> 1000`)! -/
theorem collatz_cycle_den_largest_prime_ge_1013 {n L : ℕ} (h : IsNontrivialFrozenCycle n L) :
    ∃ q : ℕ, Nat.Prime q ∧ 1013 ≤ q ∧ q ∣ (2 ^ evenCount L n - 3 ^ oddCount L n) := by
  obtain ⟨hK, _, h32, _⟩ := frozen_cycle_unconditional_KS_bounds h
  exact diophantine_largest_prime_ge_1013_of_K_ge_12000 (evenCount L n) (oddCount L n) (by omega) h32

/-- **Corollary 5.1a (`collatz_cycle_den_largest_prime_ge_29`):**
Every nontrivial cycle of frozen `Collatz.iter` has a prime factor `q ∣ (2^S - 3^K)` with `q ≥ 29`. -/
theorem collatz_cycle_den_largest_prime_ge_29 {n L : ℕ} (h : IsNontrivialFrozenCycle n L) :
    ∃ q : ℕ, Nat.Prime q ∧ 29 ≤ q ∧ q ∣ (2 ^ evenCount L n - 3 ^ oddCount L n) := by
  obtain ⟨q, hq, h1013, hdvd⟩ := collatz_cycle_den_largest_prime_ge_1013 h
  exact ⟨q, hq, by omega, hdvd⟩

/-- **Corollary 5.1b (`collatz_cycle_den_largest_prime_ge_139`):**
Every nontrivial cycle of frozen `Collatz.iter` has a prime factor `q ∣ (2^S - 3^K)` with `q ≥ 139`
(matching and surpassing `3n - 1`'s prime denominator `139 = 3^7 - 2^{11}`). -/
theorem collatz_cycle_den_largest_prime_ge_139 {n L : ℕ} (h : IsNontrivialFrozenCycle n L) :
    ∃ q : ℕ, Nat.Prime q ∧ 139 ≤ q ∧ q ∣ (2 ^ evenCount L n - 3 ^ oddCount L n) := by
  obtain ⟨q, hq, h1013, hdvd⟩ := collatz_cycle_den_largest_prime_ge_1013 h
  exact ⟨q, hq, by omega, hdvd⟩

/-- **Theorem 5.2 (`collatz_cycle_den_not_23_smooth`):**
100% unconditionally on frozen `Collatz.iter`, NO nontrivial cycle can have a
`{2, 3, 5, 7, 11, 13, 17, 19, 23}`-smooth (or `{5, 7, 11, 13, 17, 19, 23}`-smooth) denominator! -/
theorem collatz_cycle_den_not_23_smooth {n L : ℕ} (h : IsNontrivialFrozenCycle n L) :
    ¬ IsSmoothOver ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ)
        (2 ^ evenCount L n - 3 ^ oddCount L n) ∧
    ¬ IsSmoothOver ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ)
        (2 ^ evenCount L n - 3 ^ oddCount L n) := by
  obtain ⟨hK, _, h32, _⟩ := frozen_cycle_unconditional_KS_bounds h
  have hD := diophantine_not_smooth_and_not_prime_pow_le_1009 (evenCount L n) (oddCount L n) hK h32
  exact ⟨hD.2.2.1, hD.2.2.2.1⟩

/-- **Theorem 5.3 (`collatz_cycle_den_not_1009_smooth`):**
100% unconditionally on frozen `Collatz.iter`, NO nontrivial cycle can have a `P`-smooth denominator
for ANY finite set `P` of primes `< 1013` (in particular `primes5To1009` and `primes2To1009`)! -/
theorem collatz_cycle_den_not_1009_smooth {n L : ℕ} (h : IsNontrivialFrozenCycle n L) :
    (∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ p < 1013) →
      ¬ IsSmoothOver P (2 ^ evenCount L n - 3 ^ oddCount L n)) ∧
    ¬ IsSmoothOver primes5To1009 (2 ^ evenCount L n - 3 ^ oddCount L n) ∧
    ¬ IsSmoothOver primes2To1009 (2 ^ evenCount L n - 3 ^ oddCount L n) := by
  obtain ⟨hK, _, h32, _⟩ := frozen_cycle_unconditional_KS_bounds h
  have hD := diophantine_not_smooth_and_not_prime_pow_le_1009 (evenCount L n) (oddCount L n) hK h32
  exact ⟨hD.2.1, hD.2.1 primes5To1009 primes5To1009_all_prime_lt_1013,
    hD.2.1 primes2To1009 primes2To1009_all_prime_lt_1013⟩

/-- **Theorem 5.4 (`collatz_cycle_den_not_prime_pow_all_le_1009_and_mod24`):**
100% ALL-`K` unconditional prime-power exclusion directly on frozen `Collatz.iter` (ZERO `K₀`
threshold, ZERO `RawFloor`): for EVERY nontrivial cycle `IsNontrivialFrozenCycle n L`, let
`D := 2 ^ evenCount L n - 3 ^ oddCount L n`. Then:
1. `D ≠ m^e` for EVERY `m ≤ 1012` and EVERY `e : ℕ` — excluding EVERY prime `p ≤ 1009` (all 169
   primes `2, 3, 5, 7, 11, 13, 17, 19, 23, ..., 1009`, completely conquering T19's three stubborn
   `{5, 13, 23} mod 24` classes at `p = 5, 13, 23` and eliminating T20's `K ≥ K₀` thresholds!);
2. `D ≠ m^2` (never a perfect square) and `D ≠ p^e` for any even `e ≥ 1`;
3. `D ≠ p^e` for EVERY prime `p` (even `p ≥ 1013`!) with `p % 24 ∉ {5, 13, 23}` (`5/8` of all
   primes excluded unconditionally via T19!). -/
theorem collatz_cycle_den_not_prime_pow_all_le_1009_and_mod24 {n L : ℕ}
    (h : IsNontrivialFrozenCycle n L) :
    let D := 2 ^ evenCount L n - 3 ^ oddCount L n
    (∀ m e : ℕ, m ≤ 1012 → D ≠ m ^ e) ∧
    (∀ e : ℕ, D ≠ 5 ^ e ∧ D ≠ 7 ^ e ∧ D ≠ 11 ^ e ∧ D ≠ 13 ^ e ∧
      D ≠ 17 ^ e ∧ D ≠ 19 ^ e ∧ D ≠ 23 ^ e) ∧
    (∀ m : ℕ, D ≠ m ^ 2) ∧
    (∀ p e : ℕ, IsPrime p → 1 ≤ e → e % 2 = 0 → D ≠ p ^ e) ∧
    (∀ p e : ℕ, IsPrime p → 1 ≤ e →
      p % 24 ≠ 5 → p % 24 ≠ 13 → p % 24 ≠ 23 → D ≠ p ^ e) := by
  obtain ⟨hK, hS, h32, _⟩ := frozen_cycle_unconditional_KS_bounds h
  have hD := diophantine_not_smooth_and_not_prime_pow_le_1009 (evenCount L n) (oddCount L n) hK h32
  have hle := hD.2.2.2.2
  refine ⟨hle, fun e => ⟨hle 5 e (by decide), hle 7 e (by decide), hle 11 e (by decide),
    hle 13 e (by decide), hle 17 e (by decide), hle 19 e (by decide), hle 23 e (by decide)⟩,
    ?_, ?_, ?_⟩
  · intro m hsq
    have hcl := (collatz_den_never_perfect_square (oddCount L n) (evenCount L n) m
      (by omega) (by omega) h32).mp hsq
    omega
  · intro p e hp he he_even hpe
    have hcl := collatz_den_prime_pow_classification_mod_24 p (oddCount L n) (evenCount L n) e
      hp (by omega) (by omega) he h32 hpe
    omega
  · intro p e hp he hp5 hp13 hp23 hpe
    have hcl := collatz_den_prime_pow_classification_mod_24 p (oddCount L n) (evenCount L n) e
      hp (by omega) (by omega) he h32 hpe
    rcases hcl.2.2.2.2.2.2 with (h5 | h13 | h23) | ⟨hK2, _, _, _⟩
    · exact hp5 h5
    · exact hp13 h13
    · exact hp23 h23
    · omega

/-! ### Section 5.1: Universal Böhm–Sontacchi Bridge for Every Odd Periodic Point `n > 1` -/

private lemma oddCount_iter_add (a b n : ℕ) :
    oddCount (a + b) n = oddCount a n + oddCount b (Collatz.iter a n) := by
  have hstep : ∀ k m : ℕ, oddCount (k + 1) m = oddCount k m + (if Collatz.iter k m % 2 = 1 then 1 else 0) := by
    intro k m
    unfold oddCount
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem]; simp
    · rfl
  have hiter_add : ∀ x y z : ℕ, Collatz.iter (x + y) z = Collatz.iter y (Collatz.iter x z) := by
    intro x y z
    induction x generalizing z with
    | zero => simp [Collatz.iter]
    | succ x ih => rw [Nat.succ_add]; exact ih (Collatz.step z)
  induction b with
  | zero => simp [oddCount]
  | succ b ih =>
    rw [← Nat.add_assoc, hstep, hstep, ih, hiter_add]
    omega

private lemma oddCount_add_evenCount_local (L n : ℕ) : oddCount L n + evenCount L n = L := by
  unfold oddCount evenCount
  have hdisj : Disjoint
      ((Finset.range L).filter (fun i => Collatz.iter i n % 2 = 1))
      ((Finset.range L).filter (fun i => Collatz.iter i n % 2 = 0)) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h0
    omega
  have hunion :
      ((Finset.range L).filter (fun i => Collatz.iter i n % 2 = 1)) ∪
      ((Finset.range L).filter (fun i => Collatz.iter i n % 2 = 0)) = Finset.range L := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · intro hi
      by_cases h : Collatz.iter i n % 2 = 0
      · exact Or.inr ⟨hi, h⟩
      · exact Or.inl ⟨hi, by omega⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]

private lemma oddCount_compressed_eq_onesCount (S n : ℕ) :
    oddCount (S + onesCount S n) n = onesCount S n ∧
    evenCount (S + onesCount S n) n = S := by
  have hodd : oddCount (S + onesCount S n) n = onesCount S n := by
    induction S generalizing n with
    | zero => simp [onesCount, oddCount]
    | succ S ih =>
      have hones_succ : onesCount (S + 1) n = n % 2 + onesCount S (T n) := by
        unfold onesCount
        rw [Finset.sum_range_succ']
        simp only [T_iter, add_comm]
      rw [hones_succ]
      by_cases hev : n % 2 = 0
      · have hTn : T n = Collatz.iter 1 n := by simp [T, Collatz.iter, Collatz.step, hev]
        have hlen : S + 1 + (0 + onesCount S (T n)) = 1 + (S + onesCount S (T n)) := by omega
        rw [hev, hlen, oddCount_iter_add, ← hTn, ih (T n)]
        have h1 : oddCount 1 n = 0 := by
          unfold oddCount
          have : (Finset.range 1).filter (fun i => Collatz.iter i n % 2 = 1) = ∅ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
            intro hi
            have hi0 : i = 0 := by omega
            subst hi0
            simp [Collatz.iter, hev]
          rw [this, Finset.card_empty]
        omega
      · have hoddn : n % 2 = 1 := by omega
        have hTn : T n = Collatz.iter 2 n := by
          simp only [T, Collatz.iter, Collatz.step, hev, ↓reduceIte]
          have h31 : (3 * n + 1) % 2 = 0 := by omega
          simp [h31]
        have hlen : S + 1 + (1 + onesCount S (T n)) = 2 + (S + onesCount S (T n)) := by omega
        rw [hoddn, hlen, oddCount_iter_add, ← hTn, ih (T n)]
        have h2 : oddCount 2 n = 1 := by
          unfold oddCount
          have : (Finset.range 2).filter (fun i => Collatz.iter i n % 2 = 1) = {0} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
            constructor
            · rintro ⟨hi, hmod⟩
              interval_cases i
              · rfl
              · simp only [Collatz.iter, Collatz.step, hev, ↓reduceIte] at hmod
                omega
            · rintro rfl
              exact ⟨by decide, by simp [Collatz.iter, hoddn]⟩
          rw [this, Finset.card_singleton]
        omega
  have hsum := oddCount_add_evenCount_local (S + onesCount S n) n
  exact ⟨hodd, by omega⟩

/-- Helper: construct the binary word of length `S` with `true` at strictly increasing positions
`d 0 < ... < d (K - 1) < S`. -/
private def idxWord (S K : ℕ) (d : ℕ → ℕ) : List Bool :=
  List.ofFn (fun i : Fin S => decide (∃ j < K, d j = i.val))

private lemma idxWord_onesIndices (S K : ℕ) (d : ℕ → ℕ)
    (hmono : ∀ i j, i < j → j < K → d i < d j) (hlt : ∀ j < K, d j < S) :
    onesIndices (idxWord S K d) = List.ofFn (fun j : Fin K => d j) := by
  induction S generalizing K d with
  | zero =>
    have hK0 : K = 0 := by
      by_contra hne
      have := hlt 0 (by omega)
      omega
    subst hK0
    simp [idxWord, onesIndices]
  | succ S ih =>
    have hcons : idxWord (S + 1) K d =
        decide (∃ j < K, d j = 0) ::
          List.ofFn (fun i : Fin S => decide (∃ j < K, d j = i.val + 1)) := by
      unfold idxWord
      rw [List.ofFn_succ]
      rfl
    rw [hcons]
    by_cases h0 : ∃ j < K, d j = 0
    · have hKpos : 1 ≤ K := by obtain ⟨j, hj, _⟩ := h0; omega
      have hd0 : d 0 = 0 := by
        obtain ⟨j, hj, hdj⟩ := h0
        by_cases hj0 : j = 0
        · rwa [hj0] at hdj
        · have := hmono 0 j (by omega) hj; omega
      let d' : ℕ → ℕ := fun j => d (j + 1) - 1
      have hmono' : ∀ i j, i < j → j < K - 1 → d' i < d' j := by
        intro i j hij hj
        have hlt1 := hmono (i + 1) (j + 1) (by omega) (by omega)
        have hgt0 : 0 < d (i + 1) := by have := hmono 0 (i + 1) (by omega) (by omega); omega
        dsimp [d']; omega
      have hlt' : ∀ j < K - 1, d' j < S := by
        intro j hj
        have h1 := hlt (j + 1) (by omega)
        have hgt0 : 0 < d (j + 1) := by have := hmono 0 (j + 1) (by omega) (by omega); omega
        dsimp [d']; omega
      have htail : List.ofFn (fun i : Fin S => decide (∃ j < K, d j = i.val + 1)) =
          idxWord S (K - 1) d' := by
        unfold idxWord
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        simp only [List.getElem_ofFn, decide_eq_decide]
        constructor
        · rintro ⟨j, hj, hdj⟩
          have hjne0 : j ≠ 0 := by intro h; rw [h, hd0] at hdj; omega
          refine ⟨j - 1, by omega, ?_⟩
          dsimp [d']
          rw [show j - 1 + 1 = j by omega, hdj]
          omega
        · rintro ⟨j, hj, hdj⟩
          have hgt0 : 0 < d (j + 1) := by have := hmono 0 (j + 1) (by omega) (by omega); omega
          refine ⟨j + 1, by omega, ?_⟩
          dsimp [d'] at hdj
          omega
      rw [decide_eq_true h0, htail, onesIndices, ih (K - 1) d' hmono' hlt']
      rw [List.map_ofFn]
      have hKeq : K = (K - 1) + 1 := by omega
      conv_rhs => rw [hKeq, List.ofFn_succ]
      congr 1
      · exact hd0.symm
      · apply List.ext_getElem (by simp)
        intro j hj1 hj2
        simp only [List.getElem_ofFn, Function.comp_apply, Fin.val_succ, d']
        have hgt0 : 0 < d (j + 1) := by
          have hj' : j < K - 1 := by simp at hj1; exact hj1
          have := hmono 0 (j + 1) (by omega) (by omega); omega
        omega
    · let d' : ℕ → ℕ := fun j => d j - 1
      have hgt0 : ∀ j < K, 0 < d j := by
        intro j hj
        by_contra hle
        exact h0 ⟨j, hj, by omega⟩
      have hmono' : ∀ i j, i < j → j < K → d' i < d' j := by
        intro i j hij hj
        have := hmono i j hij hj
        have := hgt0 i (by omega)
        dsimp [d']; omega
      have hlt' : ∀ j < K, d' j < S := by
        intro j hj
        have := hlt j hj
        have := hgt0 j hj
        dsimp [d']; omega
      have htail : List.ofFn (fun i : Fin S => decide (∃ j < K, d j = i.val + 1)) =
          idxWord S K d' := by
        unfold idxWord
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        simp only [List.getElem_ofFn, decide_eq_decide]
        constructor
        · rintro ⟨j, hj, hdj⟩
          exact ⟨j, hj, by dsimp [d']; omega⟩
        · rintro ⟨j, hj, hdj⟩
          have := hgt0 j hj
          exact ⟨j, hj, by dsimp [d'] at hdj; omega⟩
      rw [decide_eq_false h0, htail, onesIndices, ih K d' hmono' hlt', List.map_ofFn]
      apply List.ext_getElem (by simp)
      intro j hj1 hj2
      simp only [List.getElem_ofFn, Function.comp_apply, d']
      have hj' : j < K := by simp at hj1; exact hj1
      have := hgt0 j hj'
      omega

private lemma onesIndices_length_eq_count (w : List Bool) :
    (onesIndices w).length = w.count true := by
  induction w with
  | nil => simp [onesIndices]
  | cons b ws ih =>
    cases b <;> simp [onesIndices, ih]

private lemma onesCount_eq_count_true_parityWord (S n : ℕ) :
    onesCount S n = (parityWord S n).count true := by
  induction S with
  | zero => simp [onesCount, parityWord]
  | succ S ih =>
    have hpw : parityWord (S + 1) n =
        parityWord S n ++ [decide (T_iter S n % 2 = 1)] := by
      unfold parityWord
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    have hsum : onesCount (S + 1) n = onesCount S n + T_iter S n % 2 := by
      unfold onesCount
      rw [Finset.sum_range_succ]
    rw [hsum, hpw, List.count_append, ih]
    by_cases h : T_iter S n % 2 = 1
    · simp [h]
    · have h0 : T_iter S n % 2 = 0 := by omega
      simp [h0]

/-- **Theorem 5.5 (`collatz_bohm_sontacchi_unconditional_smooth_and_prime_pow_exclusion`):**
Universal Böhm–Sontacchi form directly on frozen `Collatz.iter`: for EVERY odd `n > 1` and EVERY
Böhm–Sontacchi realization `(2^S - 3^K) * n = bohmNum K d` (`1 ≤ S`, `1 ≤ K`, strictly increasing
`d`, `3^K < 2^S`):
1. `190,537 ≤ K`, `301,994 ≤ S`, and `S < 2 * K` (zero `RawFloor`, zero external axioms!);
2. `2^S - 3^K` has a prime factor **`q ≥ 1013`**;
3. `2^S - 3^K` is NOT `P`-smooth for any finite set `P` of primes `< 1013` (in particular not
   `23`-smooth and not `1009`-smooth);
4. `2^S - 3^K ≠ m^e` for every `m ≤ 1012` and every `e : ℕ` (excluding every prime `p ≤ 1009`),
   AND `2^S - 3^K ≠ p^e` for every prime `p` with `p % 24 ∉ {5, 13, 23}`, AND never a square or
   even prime power. -/
theorem collatz_bohm_sontacchi_unconditional_smooth_and_prime_pow_exclusion
    (n S K : ℕ) (d : ℕ → ℕ)
    (hn_odd : n % 2 = 1) (hn_gt : 1 < n)
    (hS : 1 ≤ S) (hK : 1 ≤ K)
    (hmono : ∀ i j, i < j → j < K → d i < d j)
    (hlt : ∀ j < K, d j < S)
    (hpow : 3 ^ K < 2 ^ S)
    (hdioph : (2 ^ S - 3 ^ K) * n = bohmNum K d) :
    190537 ≤ K ∧ 301994 ≤ S ∧ S < 2 * K ∧
    (∃ q : ℕ, Nat.Prime q ∧ 1013 ≤ q ∧ q ∣ (2 ^ S - 3 ^ K)) ∧
    ¬ IsSmoothOver ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) (2 ^ S - 3 ^ K) ∧
    ¬ IsSmoothOver primes2To1009 (2 ^ S - 3 ^ K) ∧
    (∀ m e : ℕ, m ≤ 1012 → 2 ^ S - 3 ^ K ≠ m ^ e) ∧
    (∀ p e : ℕ, IsPrime p → 1 ≤ e →
      p % 24 ≠ 5 → p % 24 ≠ 13 → p % 24 ≠ 23 → 2 ^ S - 3 ^ K ≠ p ^ e) := by
  let w := idxWord S K d
  have hw_len : w.length = S := by simp [w, idxWord]
  have hones : onesIndices w = List.ofFn (fun j : Fin K => d j) :=
    idxWord_onesIndices S K d hmono hlt
  have hw_cnt : w.count true = K := by
    rw [← onesIndices_length_eq_count w, hones, List.length_ofFn]
  have hbern_cyc := bernstein_periodic_rational_cycle w (by rw [hw_len]; exact hS)
  have hw_num : wordBohmNum w = bohmNum K d := by
    rw [hbern_cyc.2.2.2.2.2, hones]
    simp only [List.length_ofFn, bohmNum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < K := Finset.mem_range.mp hj
    have hget : (List.ofFn (fun i : Fin K => d i)).getD j 0 = d j := by
      simp [List.getD_eq_getElem?_getD, hj']
    rw [hget]
  have hden_eq : (wordDen w : ℚ) = ((2 ^ S - 3 ^ K : ℕ) : ℚ) := by
    unfold wordDen
    rw [hw_len, hw_cnt, Nat.cast_sub hpow.le]
    push_cast; rfl
  have hbern_eq : bernsteinRat w = (n : ℚ) := by
    unfold bernsteinRat
    rw [hw_num, hden_eq]
    have hne : ((2 ^ S - 3 ^ K : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (show 2 ^ S - 3 ^ K ≠ 0 by omega)
    rw [div_eq_iff hne, mul_comm]
    exact_mod_cast hdioph.symm
  have hcorr := bohm_sontacchi_nontrivial_correspondence n hn_odd w (by rw [hw_len]; exact hS) hbern_eq
  rw [hw_len] at hcorr
  have hTS : T_iter S n = n := hcorr.1
  have hones_eq : onesCount S n = K := by
    rw [onesCount_eq_count_true_parityWord, ← hcorr.2.1, hw_cnt]
  have hiter : Collatz.iter (S + K) n = n := by
    have hbr := (terras_compressed_bridge S n).1
    rw [hTS, hones_eq] at hbr
    exact hbr.symm
  have hfrz : IsNontrivialFrozenCycle n (S + K) :=
    nontrivial_frozen_cycle_of_odd_gt_one.2 n (S + K) hn_gt hn_odd (by omega) hiter
  have hcnts := oddCount_compressed_eq_onesCount S n
  rw [hones_eq] at hcnts
  have hbounds := frozen_cycle_unconditional_KS_bounds hfrz
  rw [hcnts.1, hcnts.2] at hbounds
  have h1013 := collatz_cycle_den_largest_prime_ge_1013 hfrz
  have h23 := collatz_cycle_den_not_23_smooth hfrz
  have h1009 := collatz_cycle_den_not_1009_smooth hfrz
  have hpp := collatz_cycle_den_not_prime_pow_all_le_1009_and_mod24 hfrz
  rw [hcnts.1, hcnts.2] at h1013 h23 h1009 hpp
  exact ⟨hbounds.1, hbounds.2.1, hbounds.2.2.2, h1013, h23.1, h1009.2.2, hpp.1, hpp.2.2.2.2⟩

/-! ## Section 6: Honest Red-Team & `3n - 1` Control Comparison -/

/-- **Theorem 6.1 (`wave22d_red_team_three_n_minus_one_control`):**
Honest red-team control comparing our unconditional `3n + 1` floor `P^+(2^S - 3^K) ≥ 1013` against
the sign-flipped `3n - 1` map (`iterMinus`):
1. `3n - 1` genuinely realizes nontrivial odd cycles at `n = 5` (`3^2 - 2^3 = 1`) and `n = 17`
   (`K = 7`, `S = 11`, prime denominator `3^7 - 2^{11} = 139`).
2. Our unconditional `3n + 1` bound strictly exceeds `3n - 1`'s `139` (`139 < 1013`) and excludes
   `139^e` and `139`-smooth denominators completely on frozen `Collatz.iter`.
3. **Sign-blindness & open frontier:** Our 2D `p`-adic lattice obstruction is strictly sign-blind
   (`(p : ℤ)^e ∣ (3 : ℤ)^K - (2 : ℤ)^S ↔ (p : ℤ)^e ∣ (2 : ℤ)^S - (3 : ℤ)^K`), so `p`-adic smooth
   exclusion forces `P^+(2^S - 3^K) ≥ 1013` unconditionally, while single large prime denominators
   `q ≥ 1013` (especially `q ≡ 5, 13, 23 mod 24`) and composite denominators with a prime factor
   `≥ 1013` remain open. -/
theorem wave22d_red_team_three_n_minus_one_control :
    (iterMinus 5 5 = 5 ∧ 3 ^ 2 - 2 ^ 3 = 1) ∧
    (iterMinus 18 17 = 17 ∧ 3 ^ 7 - 2 ^ 11 = 139 ∧ Nat.Prime 139 ∧ 139 < 1013) ∧
    (∀ (n L : ℕ), IsNontrivialFrozenCycle n L →
      ∀ e : ℕ, 2 ^ evenCount L n - 3 ^ oddCount L n ≠ 139 ^ e) ∧
    (∀ (p e S K : ℕ),
      ((p : ℤ) ^ e ∣ (3 : ℤ) ^ K - (2 : ℤ) ^ S) ↔
      ((p : ℤ) ^ e ∣ (2 : ℤ) ^ S - (3 : ℤ) ^ K)) := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide⟩, ?_, ?_⟩
  · intro n L h e
    exact (collatz_cycle_den_not_prime_pow_all_le_1009_and_mod24 h).1 139 e (by decide)
  · intro p e S K
    rw [show (3 : ℤ) ^ K - (2 : ℤ) ^ S = -((2 : ℤ) ^ S - (3 : ℤ) ^ K) by ring, dvd_neg]

end Collatz.Wave22.UnconditionalSmoothDenominatorExclusion

/-! ## Axiom Audit (Every Public Theorem) -/

#print axioms Collatz.Wave22.UnconditionalSmoothDenominatorExclusion.lattice_short_vector_lower_bound
#print axioms Collatz.Wave22.UnconditionalSmoothDenominatorExclusion.primeCert_excludes_prime_pow_dvd
#print axioms Collatz.Wave22.UnconditionalSmoothDenominatorExclusion.pow9_lt_three_pow_from_12000
#print axioms Collatz.Wave22.UnconditionalSmoothDenominatorExclusion.diophantine_largest_prime_of_cert_suite
#print axioms Collatz.Wave22.UnconditionalSmoothDenominatorExclusion.diophantine_largest_prime_ge_1013_of_K_ge_12000
#print axioms Collatz.Wave22.UnconditionalSmoothDenominatorExclusion.diophantine_not_smooth_and_not_prime_pow_le_1009
#print axioms Collatz.Wave22.UnconditionalSmoothDenominatorExclusion.collatz_cycle_den_largest_prime_ge_1013
#print axioms Collatz.Wave22.UnconditionalSmoothDenominatorExclusion.collatz_cycle_den_largest_prime_ge_29
#print axioms Collatz.Wave22.UnconditionalSmoothDenominatorExclusion.collatz_cycle_den_largest_prime_ge_139
#print axioms Collatz.Wave22.UnconditionalSmoothDenominatorExclusion.collatz_cycle_den_not_23_smooth
#print axioms Collatz.Wave22.UnconditionalSmoothDenominatorExclusion.collatz_cycle_den_not_1009_smooth
#print axioms Collatz.Wave22.UnconditionalSmoothDenominatorExclusion.collatz_cycle_den_not_prime_pow_all_le_1009_and_mod24
#print axioms Collatz.Wave22.UnconditionalSmoothDenominatorExclusion.collatz_bohm_sontacchi_unconditional_smooth_and_prime_pow_exclusion
#print axioms Collatz.Wave22.UnconditionalSmoothDenominatorExclusion.wave22d_red_team_three_n_minus_one_control
