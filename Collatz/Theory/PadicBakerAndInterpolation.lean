import Collatz.Theory.PadicLinearFormsAndPrimePowerDens
import Collatz.Theory.EffectiveLinearFormsAndPade

/-!
# Theory T20 — Non-Archimedean `p`-Adic Baker & Interpolation Determinant

This module formalizes **effective non-Archimedean `p`-adic linear forms in two logarithms**
(`v_p(2^S - 3^K)` and general `v_p(α₁^{b₁} - α₂^{b₂})`) using a completely elementary,
purely algebraic **`p`-adic interpolation determinant** over `ℤ` and `ℤ_{(p)} ⊂ ℚ` (Bugeaud–Laurent /
Yu style, parallel to Archimedean T10 `InterpolationDeterminantTwoLogs` and building on T1
`ValuationsAndOrders`, T13 `EffectiveLinearFormsAndPade`, and T19 `PadicLinearFormsAndPrimePowerDens`),
together with unconditional prime-power and `P`-smooth denominator finiteness consequences directly
anchored on frozen `Collatz.iter`.

## Architectural Highlights (Zero `ℚ_p` Bloat, Zero `sorry`, Standard Axioms Only)

1. **Exact `p`-Local Divisibility & Legendre Factorial Bound (Section 1):**
   - `PLocalDvd p k q` (`¬ p ∣ q.den ∧ (p : ℤ)^k ∣ q.num`), closed under sums, products, and
     matrix determinants (`det_pLocalDvd`).
   - Elementary proof of Legendre's bound `(p - 1) * padicVal p k.factorial ≤ k`
     (`mul_padicVal_factorial_le`), yielding `valExp p r := ((p - 2) * r + (p - 2)) / (p - 1)`
     with `valExp p r ≤ k - padicVal p k.factorial` for all `k ≥ r`.
2. **Exact Non-Archimedean `p`-Adic Interpolation Determinant (Section 2):**
   - `exists_common_base_mod_pow`: if `γ₁ ≡ γ₂ ≡ 1 (mod p)`, `gcd(b₁, b₂) = 1`, and
     `p^V ∣ γ₁^{b₁} - γ₂^{b₂}`, then there exists a single integer `u` such that
     `γ₁^r γ₂^s ≡ (1 + p u)^{r b₂ + s b₁} (mod p^V)` for all `r, s : ℕ`.
   - `padic_exp_poly_det_dvd`: expanding `(1 + p u_i)^{x_c}` by the exact integer binomial theorem
     and falling factorial polynomials `fallingPoly k` (zero formal power series, zero `ℚ_p`),
     multilinear row expansion forces `p^{valExp p (N.choose 2 - ∑ d_i)} ∣ M.det` whenever
     `valExp p N ≤ V`.
3. **Rectangular Two-Block Zero Estimate & Pure-`ℕ` Contradiction (Section 3):**
   - `twoLog_rect_grid_minor`: extracts a nonzero square minor of size `N = J * L` on a
     rectangular grid `Fin R1 × Fin R2` for arbitrary bases `γ₁ ≥ 2, γ₂ ≥ 1` via T10's
     `gridInterpolation_independent`.
   - `padic_two_log_grid_contradiction`: combines the `p`-adic determinant divisibility with the
     pure-`ℕ` Leibniz upper bound (`padic_grid_leibniz_upper`) into a single natural-number
     budget criterion forcing `¬ (p^{valExp p (J * L)} ∣ γ₁^{b₁} - γ₂^{b₂})`.
4. **Unconditional `O((log B)^2)` Effective `p`-Adic Linear-Form Bounds (Section 4):**
   - `padic_baker_of_admissible_profile`: reusable parametric theorem handling both primitive and
     non-primitive `(b₁, b₂)` (via T1's `lte_odd_prime_sub_int`) and all heights `B ≥ 1`.
   - `padic_baker_principal_units_general` & `padic_baker_general_bases`: all odd primes `p ≥ 5`
     and arbitrary integer bases `α₁, α₂ ≥ 2` coprime to `p`.
   - `padic_baker_two_three_all_primes` & `padic_baker_two_three_real_log`: universal bound
     `v_p(2^S - 3^K) ≤ (192 (p - 2)(p - 1) + 1) · max(Nat.log p (max S K) + 1, 24)^2` for
     EVERY prime `p ≥ 5` and ALL `S, K ≥ 1`.
   - `padic_baker_two_three_specialized_primes` & `padic_baker_beats_trivial_bound`: sharp
     order-aware constants for `p ∈ {5, 7, 11, 13, 17, 19, 23}` (including all three stubborn T19
     mod-24 classes `{5, 13, 23}`), with explicit crossovers beating the trivial linear bound.
5. **Unconditional Collatz Denominator, Prime-Power, & `P`-Smooth Finiteness + Control/Wall (Section 5):**
   - `collatz_den_archimedean_lower_bound`: `3^K ≤ K^9 * (2^S - 3^K)` (`K ≥ 2`, from T13) and
     unified `3^S ≤ S^18 * (2^S - 3^K)^2` (`S ≥ 4`, all `K ≥ 1, 3^K < 2^S`).
   - `collatz_den_not_prime_pow_large_all_primes` & `collatz_den_not_prime_pow_specialized`:
     unconditional exclusion of `2^S - 3^K = p^e` for every prime `p ≥ 5` above explicit thresholds
     (in particular conquering T19's surviving `p = 5, 13, 23` above `K₀ = 873118, 257083, 588460`).
   - `collatz_den_not_smooth_large` & `collatz_den_not_smooth_concrete_sets`: effective `P`-smooth
     finiteness for any finite set `P` of primes `≥ 5`, with explicit concrete bounds for
     `{5, 7}`, `{5, 13, 23}`, `{5, 7, 11, 13}`, and `{5, 7, 11, 13, 17, 19, 23}`.
   - `collatz_iter_nontrivial_cycle_padic_and_smooth_exclusions`: direct bridge on frozen `Collatz.iter`.
   - `t20_sign_blindness_control` & `t20_wall_unbounded_prime_factor_growth`: honest red-team
     control check (`3n - 1` symmetry + cycles `n = 5` and `n = 17` with `3^7 - 2^11 = 139` prime)
     and exact statement of what `p`-adic Baker does and does not resolve.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace Collatz.Theory.PadicBakerAndInterpolation

open Collatz
open Collatz.Theory
open Collatz.Theory.InterpolationDeterminantTwoLogs
open Collatz.Theory.EffectiveLinearFormsAndPade
open Collatz.Theory.PadicLinearFormsAndPrimePowerDens
open Collatz.Wave19.TwoAdicConjugacyAndBohmSontacchi
open Finset Matrix Polynomial

/-! ## Section 1: Exact `p`-Local Divisibility (`PLocalDvd`) and Legendre Factorial Bound -/

/-- A rational number `q : ℚ` is `p`-locally divisible by `p^k` (`q ∈ p^k · ℤ_{(p)}`) if `p` does
not divide its reduced denominator and `(p : ℤ)^k` divides its reduced numerator. -/
def PLocalDvd (p k : ℕ) (q : ℚ) : Prop :=
  ¬ (p ∣ q.den) ∧ (p : ℤ) ^ k ∣ q.num

/-- Exact non-Archimedean exponent floor `⌈(p - 2) * r / (p - 1)⌉` for an odd prime `p ≥ 3`. -/
def valExp (p r : ℕ) : ℕ :=
  ((p - 2) * r + (p - 2)) / (p - 1)

private lemma isPrime_to_natPrime {p : ℕ} (hp : IsPrime p) : Nat.Prime p := by
  rw [Nat.prime_def_lt]
  refine ⟨hp.1, fun m hlt hd => ?_⟩
  rcases hp.2 m hd with rfl | rfl
  · rfl
  · omega

private lemma isPrime_of_natPrime {p : ℕ} (hp : Nat.Prime p) : IsPrime p :=
  ⟨hp.two_le, fun d hd => hp.eq_one_or_self_of_dvd d hd⟩

private lemma int_dvd_mul_cancel_right {p k : ℕ} {a b : ℤ}
    (hp : IsPrime p) (hb : ¬ (p ∣ b.natAbs)) :
    (p : ℤ) ^ k ∣ a * b ↔ (p : ℤ) ^ k ∣ a := by
  constructor
  · intro h
    have hnat : p ^ k ∣ a.natAbs * b.natAbs := by
      have h1 := Int.natAbs_dvd_natAbs.mpr h
      simpa only [Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul] using h1
    have hcop : Nat.Coprime (p ^ k) b.natAbs := (hp.coprime_of_not_dvd hb).pow_left k
    have hda : p ^ k ∣ a.natAbs := hcop.dvd_of_dvd_mul_right hnat
    have h2 : ((p ^ k : ℕ) : ℤ) ∣ a := Int.ofNat_dvd_left.mpr hda
    simpa only [Nat.cast_pow] using h2
  · intro h
    exact dvd_mul_of_dvd_left h b

private lemma rat_div_pLocalDvd {p k : ℕ} (hp : IsPrime p) {a b : ℤ}
    (hb0 : b ≠ 0) (hb : ¬ (p ∣ b.natAbs)) (ha : (p : ℤ) ^ k ∣ a) :
    PLocalDvd p k ((a : ℚ) / (b : ℚ)) := by
  let q : ℚ := (a : ℚ) / (b : ℚ)
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb0
  have hqden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq_eq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := Rat.num_div_den q
  have hcrossQ : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    field_simp [hqden0, hbQ] at hq_eq
    linarith
  have hcrossZ : q.num * b = a * (q.den : ℤ) := by exact_mod_cast hcrossQ
  have hdvd_nat : q.den ∣ b.natAbs := by
    have h1 : q.den ∣ (a * (q.den : ℤ)).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_left q.den a.natAbs
    rw [← hcrossZ, Int.natAbs_mul] at h1
    exact q.reduced.symm.dvd_of_dvd_mul_left h1
  have hloc : ¬ (p ∣ q.den) := fun hpd => hb (dvd_trans hpd hdvd_nat)
  have hden_not : ¬ (p ∣ (q.den : ℤ).natAbs) := by simpa only [Int.natAbs_natCast] using hloc
  refine ⟨hloc, ?_⟩
  rw [← int_dvd_mul_cancel_right hp hb, hcrossZ, int_dvd_mul_cancel_right hp hden_not]
  exact ha

private lemma pLocalDvd_zero {p : ℕ} (hp : IsPrime p) (k : ℕ) : PLocalDvd p k 0 := by
  refine ⟨?_, by simp⟩
  intro h
  have h1 := Nat.le_of_dvd (by decide : 0 < 1) h
  have := hp.1
  omega

private lemma pLocalDvd_intCast_iff {p k : ℕ} (hp : IsPrime p) (z : ℤ) :
    PLocalDvd p k (z : ℚ) ↔ (p : ℤ) ^ k ∣ z := by
  unfold PLocalDvd
  simp only [Rat.den_intCast, Rat.num_intCast]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    intro hd
    have h1 := Nat.le_of_dvd (by decide : 0 < 1) hd
    have := hp.1
    omega

private lemma pLocalDvd_mono {p k₁ k₂ : ℕ} {q : ℚ} (hle : k₁ ≤ k₂)
    (hq : PLocalDvd p k₂ q) : PLocalDvd p k₁ q :=
  ⟨hq.1, dvd_trans (pow_dvd_pow (p : ℤ) hle) hq.2⟩

private lemma pLocalDvd_neg {p k : ℕ} {q : ℚ} (hq : PLocalDvd p k q) : PLocalDvd p k (-q) := by
  unfold PLocalDvd at hq ⊢
  exact ⟨by simpa [Rat.neg_den] using hq.1, by simpa [Rat.neg_num] using dvd_neg.mpr hq.2⟩

private lemma pLocalDvd_add {p k : ℕ} (hp : IsPrime p) {x y : ℚ}
    (hx : PLocalDvd p k x) (hy : PLocalDvd p k y) : PLocalDvd p k (x + y) := by
  have hxden : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hyden : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  have hEq : x + y = (((x.num * (y.den : ℤ) + y.num * (x.den : ℤ)) : ℤ) : ℚ) /
      ((((x.den : ℤ) * (y.den : ℤ)) : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    field_simp [hxden, hyden]
  rw [hEq]
  have hb0 : (x.den : ℤ) * (y.den : ℤ) ≠ 0 :=
    mul_ne_zero (Int.natCast_ne_zero.mpr x.den_nz) (Int.natCast_ne_zero.mpr y.den_nz)
  have hb : ¬ (p ∣ ((x.den : ℤ) * (y.den : ℤ)).natAbs) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    intro h
    exact (hp.dvd_mul h).elim hx.1 hy.1
  exact rat_div_pLocalDvd hp hb0 hb (Int.dvd_add (dvd_mul_of_dvd_left hx.2 _) (dvd_mul_of_dvd_left hy.2 _))

private lemma pLocalDvd_sum {p k : ℕ} (hp : IsPrime p) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, PLocalDvd p k (f i)) : PLocalDvd p k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using pLocalDvd_zero hp k
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact pLocalDvd_add hp (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma pLocalDvd_mul {p k₁ k₂ : ℕ} (hp : IsPrime p) {x y : ℚ}
    (hx : PLocalDvd p k₁ x) (hy : PLocalDvd p k₂ y) : PLocalDvd p (k₁ + k₂) (x * y) := by
  have hxden : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hyden : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  have hEq : x * y = (((x.num * y.num : ℤ)) : ℚ) / ((((x.den : ℤ) * (y.den : ℤ)) : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    field_simp [hxden, hyden]
  rw [hEq]
  have hb0 : (x.den : ℤ) * (y.den : ℤ) ≠ 0 :=
    mul_ne_zero (Int.natCast_ne_zero.mpr x.den_nz) (Int.natCast_ne_zero.mpr y.den_nz)
  have hb : ¬ (p ∣ ((x.den : ℤ) * (y.den : ℤ)).natAbs) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    intro h
    exact (hp.dvd_mul h).elim hx.1 hy.1
  refine rat_div_pLocalDvd hp hb0 hb ?_
  rw [pow_add]
  exact mul_dvd_mul hx.2 hy.2

private lemma pLocalDvd_prod {p : ℕ} (hp : IsPrime p) {ι : Type*} (s : Finset ι)
    (e : ι → ℕ) (f : ι → ℚ) (hf : ∀ i ∈ s, PLocalDvd p (e i) (f i)) :
    PLocalDvd p (∑ i ∈ s, e i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    exact (pLocalDvd_intCast_iff hp 1).mpr (by simp)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact pLocalDvd_mul hp (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- **Theorem 1.1 (`det_pLocalDvd`):** If every entry in row `i` of a rational matrix `A` is
`p`-locally divisible by `p ^ e i`, then `A.det` is `p`-locally divisible by `p ^ (∑ i, e i)`. -/
theorem det_pLocalDvd {p N : ℕ} (hp : IsPrime p) (e : Fin N → ℕ) (A : Matrix (Fin N) (Fin N) ℚ)
    (hA : ∀ i j, PLocalDvd p (e i) (A i j)) :
    PLocalDvd p (∑ i, e i) A.det := by
  classical
  rw [Matrix.det_apply]
  apply pLocalDvd_sum hp
  intro σ _
  have hprod : PLocalDvd p (∑ i, e (σ i)) (∏ i, A (σ i) i) :=
    pLocalDvd_prod hp Finset.univ (fun i => e (σ i)) (fun i => A (σ i) i) (fun i _ => hA (σ i) i)
  rw [Equiv.sum_comp σ e] at hprod
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa [h] using hprod
  · simpa [h, Units.neg_smul] using pLocalDvd_neg hprod

/-- Exact Legendre recurrence `v_p(k!) = k / p + v_p((k / p)!)`. -/
private lemma padicVal_factorial_rec {p : ℕ} (hp : IsPrime p) (k : ℕ) :
    padicVal p k.factorial = k / p + padicVal p (k / p).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp0 : 0 < p := by have := hp.1; omega
    have hfac_pos : 0 < k.factorial := Nat.factorial_pos k
    rw [Nat.factorial_succ, padicVal_mul hp (Nat.succ_pos k) hfac_pos, ih]
    by_cases hd : p ∣ k + 1
    · obtain ⟨m, hm⟩ := hd
      have hm0 : 0 < m := by
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hpos
        · simp at hm
        · exact hpos
      have hdiv_succ : (k + 1) / p = m := by
        rw [hm, Nat.mul_div_right m hp0]
      have hdiv_k : k / p = m - 1 := by
        have hk : k = p * (m - 1) + (p - 1) := by
          have : p * (m - 1) + p = p * m := by
            rw [← Nat.mul_add_one, Nat.sub_add_cancel hm0]
          omega
        rw [hk, Nat.mul_add_div hp0, Nat.div_eq_of_lt (by omega : p - 1 < p), add_zero]
      have hvp : padicVal p (k + 1) = 1 + padicVal p m := by
        rw [hm, padicVal_mul hp hp0 hm0, padicVal_self hp.1]
      have hfm : m.factorial = m * (m - 1).factorial := by
        conv_lhs => rw [← Nat.sub_add_cancel hm0, Nat.factorial_succ, Nat.sub_add_cancel hm0]
      rw [hdiv_succ, hdiv_k, hvp, hfm, padicVal_mul hp hm0 (Nat.factorial_pos _)]
      omega
    · have hvp0 : padicVal p (k + 1) = 0 := by
        apply (padicVal_eq_iff hp.1 (Nat.succ_pos k)).2
        exact ⟨by simp, by simpa only [zero_add, pow_one] using hd⟩
      have hdiv_eq : (k + 1) / p = k / p := by
        have hr1 : k % p < p := Nat.mod_lt k hp0
        have hlt_rem : k % p + 1 < p := by
          by_contra hge
          have hrem : k % p = p - 1 := by omega
          apply hd
          refine ⟨k / p + 1, ?_⟩
          have hdm := Nat.div_add_mod k p
          have : p * (k / p + 1) = p * (k / p) + p := by ring
          omega
        have hk1 : k + 1 = p * (k / p) + (k % p + 1) := by
          have := Nat.div_add_mod k p
          omega
        rw [hk1, Nat.mul_add_div hp0, Nat.div_eq_of_lt hlt_rem, add_zero]
      rw [hvp0, hdiv_eq, zero_add]

/-- **Theorem 1.2 (`mul_padicVal_factorial_le`):** Legendre's factorial valuation inequality
`(p - 1) * padicVal p k.factorial ≤ k` for every prime `p` and every `k : ℕ`. -/
theorem mul_padicVal_factorial_le {p : ℕ} (hp : IsPrime p) (k : ℕ) :
    (p - 1) * padicVal p k.factorial ≤ k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
    · simp
    · rw [padicVal_factorial_rec hp k, Nat.mul_add]
      have hlt : k / p < k := Nat.div_lt_self hkpos hp.1
      have hih := ih (k / p) hlt
      have hp1 : 1 ≤ p := by have := hp.1; omega
      have hdiv : (p - 1) * (k / p) + k / p = p * (k / p) := by
        have : (p - 1 + 1) * (k / p) = p * (k / p) := by rw [Nat.sub_add_cancel hp1]
        linarith [Nat.add_mul (p - 1) 1 (k / p)]
      have hle : p * (k / p) ≤ k := Nat.mul_div_le k p
      omega

private lemma valExp_mul_ge {p : ℕ} (h3 : 3 ≤ p) (r : ℕ) :
    (p - 2) * r ≤ (p - 1) * valExp p r := by
  unfold valExp
  have hpos : 0 < p - 1 := by omega
  have hdm := Nat.div_add_mod ((p - 2) * r + (p - 2)) (p - 1)
  have hmod := Nat.mod_lt ((p - 2) * r + (p - 2)) hpos
  omega

private lemma valExp_le_of_mul_le {p r m : ℕ} (h3 : 3 ≤ p)
    (h : (p - 2) * r ≤ (p - 1) * m) : valExp p r ≤ m := by
  unfold valExp
  have hpos : 0 < p - 1 := by omega
  rw [Nat.div_le_iff_le_mul_add_pred hpos]
  omega

private lemma valExp_le_self {p : ℕ} (h3 : 3 ≤ p) (r : ℕ) : valExp p r ≤ r :=
  valExp_le_of_mul_le h3 (Nat.mul_le_mul_right r (by omega))

private lemma valExp_mono {p r₁ r₂ : ℕ} (h3 : 3 ≤ p) (hle : r₁ ≤ r₂) :
    valExp p r₁ ≤ valExp p r₂ :=
  valExp_le_of_mul_le h3 ((Nat.mul_le_mul_left (p - 2) hle).trans (valExp_mul_ge h3 r₂))

private lemma valExp_le_sub_padicVal_factorial {p r k : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p)
    (hrk : r ≤ k) : valExp p r ≤ k - padicVal p k.factorial := by
  have hleg := mul_padicVal_factorial_le hp k
  have hvle : padicVal p k.factorial ≤ k := by
    have : 1 ≤ p - 1 := by omega
    nlinarith
  apply valExp_le_of_mul_le h3
  have hmul : (p - 1) * (k - padicVal p k.factorial) + (p - 1) * padicVal p k.factorial =
      (p - 1) * k := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hvle]
  have hpk : (p - 2) * r ≤ (p - 2) * k := Nat.mul_le_mul_left (p - 2) hrk
  have hdiff : (p - 1) * k = (p - 2) * k + k := by
    have : p - 1 = (p - 2) + 1 := by omega
    rw [this, Nat.add_mul, one_mul]
  omega

private lemma pLocalDvd_pow_div_factorial {p r k : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p)
    (u : ℤ) (hrk : r ≤ k) :
    PLocalDvd p (valExp p r) ((((p : ℤ) * u) ^ k : ℚ) / (k.factorial : ℚ)) := by
  obtain ⟨w, hw, hpw⟩ := padicVal_factor hp.1 (Nat.factorial_pos k)
  set v := padicVal p k.factorial
  have hv_le : v ≤ k := by
    have hleg := mul_padicVal_factorial_le hp k
    have : 1 ≤ p - 1 := by omega
    nlinarith
  have hw0 : w ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hw; exact (Nat.factorial_pos k).ne' hw
  have hpZ0 : (p : ℚ) ≠ 0 := by
    have : 0 < p := by omega
    exact_mod_cast this.ne'
  have hEq : ((((p : ℤ) * u) ^ k : ℚ) / (k.factorial : ℚ)) =
      ((((p : ℤ) ^ (k - v) * u ^ k : ℤ) : ℚ) / ((w : ℤ) : ℚ)) := by
    rw [hw]
    push_cast
    have hk_eq : (p : ℚ) ^ k = (p : ℚ) ^ v * (p : ℚ) ^ (k - v) := by
      rw [← pow_add, Nat.add_sub_of_le hv_le]
    rw [mul_pow, hk_eq]
    have hpv0 : (p : ℚ) ^ v ≠ 0 := pow_ne_zero v hpZ0
    have hwQ0 : (w : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hw0
    field_simp [hpv0, hwQ0]
  rw [hEq]
  have hpdvd : (p : ℤ) ^ (valExp p r) ∣ (p : ℤ) ^ (k - v) * u ^ k :=
    dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (valExp_le_sub_padicVal_factorial hp h3 hrk)) _
  exact rat_div_pLocalDvd hp (Int.natCast_ne_zero.mpr hw0) (by simpa using hpw) hpdvd

/-! ## Section 2: Exact Non-Archimedean `p`-Adic Interpolation Determinant Engine -/

/-- **Theorem 2.1 (`one_add_mul_pow_prime_pow_dvd`):** In the principal-unit group `1 + p ℤ`,
every element has order dividing `p^(V - 1)` modulo `p^V`:
`(p : ℤ)^V ∣ (1 + p * u)^(p^(V - 1)) - 1` for all `p ≥ 2`, `V ≥ 1`, `u : ℤ`. -/
theorem one_add_mul_pow_prime_pow_dvd {p V : ℕ} (hV : 1 ≤ V) (u : ℤ) :
    (p : ℤ) ^ V ∣ (1 + (p : ℤ) * u) ^ (p ^ (V - 1)) - 1 := by
  induction V, hV using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, pow_zero, pow_one, add_sub_cancel_left]
    exact dvd_mul_right _ _
  | succ k hk ih =>
    obtain ⟨t, ht⟩ := ih
    have hpow_eq : (1 + (p : ℤ) * u) ^ (p ^ (k + 1 - 1)) =
        (1 + (p : ℤ) ^ k * t) ^ p := by
      have hk1 : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hk1, pow_succ, pow_mul]
      have h1 : (1 + (p : ℤ) * u) ^ (p ^ (k - 1)) = 1 + (p : ℤ) ^ k * t := by linarith
      rw [h1]
    rw [hpow_eq, add_comm (1 : ℤ), add_pow]
    have hsplit : ∑ m ∈ Finset.range (p + 1), ((p : ℤ) ^ k * t) ^ m * 1 ^ (p - m) * (p.choose m : ℤ) - 1 =
        ∑ m ∈ Finset.range p, ((p : ℤ) ^ k * t) ^ (m + 1) * (p.choose (m + 1) : ℤ) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
    rw [hsplit]
    apply Finset.dvd_sum
    intro m hm
    rcases m with _ | m
    · simp only [zero_add, pow_one, Nat.choose_one_right]
      refine ⟨t, ?_⟩
      rw [pow_succ]
      ring
    · have hexp : k + 1 ≤ k * (m + 2) := by
        have : 2 ≤ m + 2 := by omega
        nlinarith
      rw [mul_pow, ← pow_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hexp) _) _

private lemma dvd_sub_of_pow_dvd_sub_pow_principal {p V b : ℕ} {A B : ℤ}
    (hp : IsPrime p) (hpb : ¬ (p ∣ b))
    (hA : (p : ℤ) ∣ A - 1) (hB : (p : ℤ) ∣ B - 1)
    (hdvd : (p : ℤ) ^ V ∣ A ^ b - B ^ b) :
    (p : ℤ) ^ V ∣ A - B := by
  have hfac : A ^ b - B ^ b = (A - B) * ∑ m ∈ Finset.range b, A ^ m * B ^ (b - 1 - m) := by
    have h := geom_sum₂_mul A B b
    linarith
  set C : ℤ := ∑ m ∈ Finset.range b, A ^ m * B ^ (b - 1 - m)
  have hC_mod : (p : ℤ) ∣ C - (b : ℤ) := by
    have hsum1 : (b : ℤ) = ∑ _m ∈ Finset.range b, (1 : ℤ) := by simp
    rw [hsum1]
    dsimp [C]
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro m _
    have hAm : (p : ℤ) ∣ A ^ m - 1 := by
      have := sub_dvd_pow_sub_pow A 1 m
      simpa only [one_pow] using dvd_trans hA this
    have hBm : (p : ℤ) ∣ B ^ (b - 1 - m) - 1 := by
      have := sub_dvd_pow_sub_pow B 1 (b - 1 - m)
      simpa only [one_pow] using dvd_trans hB this
    have hid : A ^ m * B ^ (b - 1 - m) - 1 =
        (A ^ m - 1) * B ^ (b - 1 - m) + (B ^ (b - 1 - m) - 1) := by ring
    rw [hid]
    exact Int.dvd_add (dvd_mul_of_dvd_left hAm _) hBm
  have hpC : ¬ (p ∣ C.natAbs) := by
    intro hpd
    have hpCZ : (p : ℤ) ∣ C := Int.ofNat_dvd_left.mpr hpd
    have hpbZ : (p : ℤ) ∣ (b : ℤ) := by
      have := Int.dvd_sub hpCZ hC_mod
      simpa using this
    exact hpb (Int.ofNat_dvd.mp hpbZ)
  rw [hfac] at hdvd
  exact (int_dvd_mul_cancel_right hp hpC).mp hdvd

private lemma principal_pow_mod_pow_of_modEq {p V : ℕ} (hV : 1 ≤ V)
    {γ : ℤ} (hγ : (p : ℤ) ∣ γ - 1) {e₁ e₂ : ℕ} (hmod : e₁ ≡ e₂ [MOD p ^ (V - 1)]) :
    (p : ℤ) ^ V ∣ γ ^ e₁ - γ ^ e₂ := by
  obtain ⟨u, hu⟩ := hγ
  have hγ_eq : γ = 1 + (p : ℤ) * u := by linarith
  have hstep : ∀ a b : ℕ, a ≤ b → a ≡ b [MOD p ^ (V - 1)] → (p : ℤ) ^ V ∣ γ ^ b - γ ^ a := by
    intro a b hab hm
    have hd : p ^ (V - 1) ∣ b - a := (Nat.modEq_iff_dvd' hab).mp hm
    obtain ⟨q, hq⟩ := hd
    have hba : b = a + p ^ (V - 1) * q := by omega
    rw [hba, pow_add, show γ ^ a * γ ^ (p ^ (V - 1) * q) - γ ^ a =
      γ ^ a * ((γ ^ (p ^ (V - 1))) ^ q - 1) by rw [pow_mul]; ring]
    apply dvd_mul_of_dvd_right
    have h1 := one_add_mul_pow_prime_pow_dvd (p := p) hV u
    rw [← hγ_eq] at h1
    exact dvd_trans h1 (by simpa only [one_pow] using sub_dvd_pow_sub_pow (γ ^ (p ^ (V - 1))) 1 q)
  rcases le_total e₁ e₂ with hle | hle
  · have := hstep e₁ e₂ hle hmod
    simpa only [neg_sub] using dvd_neg.mpr this
  · exact hstep e₂ e₁ hle hmod.symm

private lemma exists_nat_mul_modEq_one {a m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime a m) :
    ∃ z : ℕ, a * z ≡ 1 [MOD m] := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm1
  · exact ⟨0, by simp [Nat.ModEq]⟩
  · refine ⟨Nat.gcdA a m % m |>.toNat, ?_⟩
    have hbez := Nat.gcd_eq_gcd_ab a m
    rw [hcop.gcd_eq_one] at hbez
    have hmodZ : ((a : ℤ) * (Nat.gcdA a m % (m : ℤ))) % (m : ℤ) = 1 % (m : ℤ) := by
      have h1 : ((a : ℤ) * Nat.gcdA a m) % (m : ℤ) = 1 % (m : ℤ) := by
        have hbez' : (1 : ℤ) = (a : ℤ) * a.gcdA m + (m : ℤ) * a.gcdB m := by
          simpa using hbez
        have heq : (a : ℤ) * Nat.gcdA a m = 1 + (-(Nat.gcdB a m)) * (m : ℤ) := by linarith
        rw [heq, Int.add_mul_emod_self_right]
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, h1]
    have hnn : 0 ≤ Nat.gcdA a m % (m : ℤ) := Int.emod_nonneg _ (by omega)
    have hcast : ((Int.toNat (Nat.gcdA a m % (m : ℤ)) : ℕ) : ℤ) = Nat.gcdA a m % (m : ℤ) :=
      Int.toNat_of_nonneg hnn
    have hnatZ : (((a * (Nat.gcdA a m % (m : ℤ)).toNat) % m : ℕ) : ℤ) = ((1 % m : ℕ) : ℤ) := by
      rw [Int.natCast_emod, Int.natCast_emod, Nat.cast_mul, hcast]
      simpa using hmodZ
    exact_mod_cast hnatZ

/-- **Theorem 2.2 (`exists_common_base_mod_pow`):** Whenever `γ₁ ≡ γ₂ ≡ 1 (mod p)`,
`Nat.Coprime b₁ b₂`, and `p^V ∣ γ₁^{b₁} - γ₂^{b₂}`, there exists a single integer `u` such that
`γ₁^r γ₂^s ≡ (1 + p u)^{r b₂ + s b₁} (mod p^V)` for EVERY `r, s : ℕ`. -/
theorem exists_common_base_mod_pow {p V b₁ b₂ : ℕ} {γ₁ γ₂ : ℤ}
    (hp : IsPrime p) (hV : 1 ≤ V)
    (hγ₁ : (p : ℤ) ∣ γ₁ - 1) (hγ₂ : (p : ℤ) ∣ γ₂ - 1)
    (hcop : Nat.Coprime b₁ b₂)
    (hdvd : (p : ℤ) ^ V ∣ γ₁ ^ b₁ - γ₂ ^ b₂) :
    ∃ u : ℤ, ∀ r s : ℕ,
      (p : ℤ) ^ V ∣ γ₁ ^ r * γ₂ ^ s - (1 + (p : ℤ) * u) ^ (r * b₂ + s * b₁) := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hmod_pos : 0 < p ^ (V - 1) := pow_pos hp0 _
  -- Helper when p ∤ b₂ (the symmetric case p ∤ b₁ swaps the roles)
  have hcase : ∀ (a₁ a₂ : ℕ) (g₁ g₂ : ℤ),
      (p : ℤ) ∣ g₁ - 1 → (p : ℤ) ∣ g₂ - 1 → ¬ (p ∣ a₂) →
      (p : ℤ) ^ V ∣ g₁ ^ a₁ - g₂ ^ a₂ →
      ∃ u : ℤ, ∀ r s : ℕ,
        (p : ℤ) ^ V ∣ g₁ ^ r * g₂ ^ s - (1 + (p : ℤ) * u) ^ (r * a₂ + s * a₁) := by
    intro a₁ a₂ g₁ g₂ hg₁ hg₂ hpa₂ hdiv
    have ha₂_pos : 0 < a₂ := by
      rcases eq_or_lt_of_le (Nat.zero_le a₂) with rfl | hpos
      · exact False.elim (hpa₂ (dvd_zero p))
      · exact hpos
    have hcop_mod : Nat.Coprime a₂ (p ^ (V - 1)) := (hp.coprime_of_not_dvd hpa₂).symm.pow_right _
    obtain ⟨z, hz⟩ := exists_nat_mul_modEq_one hmod_pos hcop_mod
    have hg₁z_one : (p : ℤ) ∣ g₁ ^ z - 1 :=
      dvd_trans hg₁ (by simpa only [one_pow] using sub_dvd_pow_sub_pow g₁ 1 z)
    obtain ⟨u, hu⟩ := hg₁z_one
    have hβ_eq : g₁ ^ z = 1 + (p : ℤ) * u := by linarith
    refine ⟨u, ?_⟩
    -- First show p^V ∣ g₂ - g₁^(z * a₁)
    have hg₂_eq : (p : ℤ) ^ V ∣ g₂ - g₁ ^ (z * a₁) := by
      have hg₁za_one : (p : ℤ) ∣ g₁ ^ (z * a₁) - 1 :=
        dvd_trans hg₁ (by simpa only [one_pow] using sub_dvd_pow_sub_pow g₁ 1 (z * a₁))
      apply dvd_sub_of_pow_dvd_sub_pow_principal hp hpa₂ hg₂ hg₁za_one
      have hexp : z * a₁ * a₂ ≡ a₁ [MOD p ^ (V - 1)] := by
        have h1 : a₂ * z * a₁ ≡ 1 * a₁ [MOD p ^ (V - 1)] := hz.mul_right a₁
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, one_mul] using h1
      have hpow_mod : (p : ℤ) ^ V ∣ g₁ ^ a₁ - g₁ ^ (z * a₁ * a₂) :=
        principal_pow_mod_pow_of_modEq hV hg₁ hexp.symm
      rw [← pow_mul]
      have hsub := Int.dvd_sub hpow_mod hdiv
      have hid : (g₁ ^ a₁ - g₁ ^ (z * a₁ * a₂)) - (g₁ ^ a₁ - g₂ ^ a₂) =
          g₂ ^ a₂ - g₁ ^ (z * a₁ * a₂) := by ring
      rwa [hid] at hsub
    -- Now for any r, s: g₁^r * g₂^s ≡ g₁^r * (g₁^(z*a₁))^s = g₁^(r + z*a₁*s) ≡ g₁^(z*(r*a₂ + s*a₁))
    intro r s
    have h1 : (p : ℤ) ^ V ∣ g₂ ^ s - (g₁ ^ (z * a₁)) ^ s :=
      dvd_trans hg₂_eq (sub_dvd_pow_sub_pow g₂ (g₁ ^ (z * a₁)) s)
    have h2 : (p : ℤ) ^ V ∣ g₁ ^ r * g₂ ^ s - g₁ ^ (r + z * a₁ * s) := by
      have hid : g₁ ^ r * g₂ ^ s - g₁ ^ (r + z * a₁ * s) =
          g₁ ^ r * (g₂ ^ s - (g₁ ^ (z * a₁)) ^ s) := by
        rw [← pow_mul, pow_add]; ring
      rw [hid]
      exact dvd_mul_of_dvd_right h1 _
    have hmod_rs : r + z * a₁ * s ≡ z * (r * a₂ + s * a₁) [MOD p ^ (V - 1)] := by
      have hmul : r * (a₂ * z) ≡ r * 1 [MOD p ^ (V - 1)] := hz.mul_left r
      have hadd := hmul.symm.add_right (z * a₁ * s)
      have hL : r * 1 + z * a₁ * s = r + z * a₁ * s := by ring
      have hR : r * (a₂ * z) + z * a₁ * s = z * (r * a₂ + s * a₁) := by ring
      rwa [hL, hR] at hadd
    have h3 : (p : ℤ) ^ V ∣ g₁ ^ (r + z * a₁ * s) - g₁ ^ (z * (r * a₂ + s * a₁)) :=
      principal_pow_mod_pow_of_modEq hV hg₁ hmod_rs
    have hsum := Int.dvd_add h2 h3
    rw [pow_mul, hβ_eq] at hsum
    have hid : (g₁ ^ r * g₂ ^ s - g₁ ^ (r + z * a₁ * s)) +
        (g₁ ^ (r + z * a₁ * s) - (1 + (p : ℤ) * u) ^ (r * a₂ + s * a₁)) =
        g₁ ^ r * g₂ ^ s - (1 + (p : ℤ) * u) ^ (r * a₂ + s * a₁) := by ring
    rwa [hid] at hsum
  by_cases hpb₂ : p ∣ b₂
  · have hpb₁ : ¬ (p ∣ b₁) := by
      intro h1
      have hd := Nat.dvd_gcd h1 hpb₂
      rw [hcop.gcd_eq_one] at hd
      have := Nat.le_of_dvd (by decide : 0 < 1) hd
      have := hp.1
      omega
    obtain ⟨u, hu⟩ := hcase b₂ b₁ γ₂ γ₁ hγ₂ hγ₁ hpb₁
      (by simpa only [neg_sub] using dvd_neg.mpr hdvd)
    refine ⟨u, fun r s => ?_⟩
    have h := hu s r
    rwa [mul_comm (γ₂ ^ s), add_comm (s * b₁)] at h
  · exact hcase b₁ b₂ γ₁ γ₂ hγ₁ hγ₂ hpb₂ hdvd

/-- Falling factorial integer polynomial `X (X - 1) ⋯ (X - k + 1) ∈ ℤ[X]`. -/
private noncomputable def fallingPoly : ℕ → Polynomial ℤ
  | 0 => 1
  | k + 1 => fallingPoly k * (Polynomial.X - Polynomial.C (k : ℤ))

private lemma fallingPoly_natDegree_le (k : ℕ) : (fallingPoly k).natDegree ≤ k := by
  induction k with
  | zero => simp [fallingPoly]
  | succ k ih =>
    simp only [fallingPoly]
    have hlin : (Polynomial.X - Polynomial.C (k : ℤ)).natDegree ≤ 1 := by
      calc (Polynomial.X - Polynomial.C (k : ℤ)).natDegree
          ≤ max (Polynomial.X : Polynomial ℤ).natDegree (Polynomial.C (k : ℤ)).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ ≤ 1 := by simp [Polynomial.natDegree_X]
    exact (Polynomial.natDegree_mul_le).trans (by omega)

private lemma fallingPoly_eval_nat (k x : ℕ) :
    (fallingPoly k).eval (x : ℤ) = (Nat.descFactorial x k : ℤ) := by
  induction k with
  | zero => simp [fallingPoly]
  | succ k ih =>
    simp only [fallingPoly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, ih, Nat.descFactorial_succ]
    by_cases hkx : k ≤ x
    · have hsub : ((x - k : ℕ) : ℤ) = (x : ℤ) - (k : ℤ) := Int.ofNat_sub hkx
      rw [Nat.cast_mul, hsub, mul_comm]
    · have hlt : x < k := by omega
      have hzero : Nat.descFactorial x k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      simp [hzero]

private lemma choose_eq_fallingPoly_div_factorial (x k : ℕ) :
    (Nat.choose x k : ℚ) = (((fallingPoly k).eval (x : ℤ) : ℤ) : ℚ) / (k.factorial : ℚ) := by
  rw [fallingPoly_eval_nat, Nat.descFactorial_eq_factorial_mul_choose]
  have hf0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
  push_cast
  field_simp [hf0]

private lemma eval_X_pow_mul_fallingPoly_eq_sum {d k N : ℕ} (hdk : d + k < N) (x : ℕ) :
    ((x : ℚ) ^ d) * (((fallingPoly k).eval (x : ℤ) : ℤ) : ℚ) =
      ∑ m ∈ Finset.range N, (((Polynomial.X ^ d * fallingPoly k).coeff m : ℤ) : ℚ) * (x : ℚ) ^ m := by
  set P : Polynomial ℤ := Polynomial.X ^ d * fallingPoly k
  have hdeg : P.natDegree < N := by
    have h1 : P.natDegree ≤ (Polynomial.X ^ d : Polynomial ℤ).natDegree + (fallingPoly k).natDegree :=
      Polynomial.natDegree_mul_le
    have h2 : (Polynomial.X ^ d : Polynomial ℤ).natDegree ≤ d := by
      simp
    have h3 := fallingPoly_natDegree_le k
    omega
  have heval : P.eval (x : ℤ) = ∑ m ∈ Finset.range N, P.coeff m * (x : ℤ) ^ m := by
    rw [Polynomial.eval_eq_sum_range' hdeg]
  have hcast := congrArg (Int.cast : ℤ → ℚ) heval
  have hL : ((P.eval (x : ℤ) : ℤ) : ℚ) = (x : ℚ) ^ d * (((fallingPoly k).eval (x : ℤ) : ℤ) : ℚ) := by
    have hZ : P.eval (x : ℤ) = (x : ℤ) ^ d * (fallingPoly k).eval (x : ℤ) := by
      dsimp [P]
      simp [Polynomial.eval_mul, Polynomial.eval_pow]
    rw [hZ]
    push_cast
    rfl
  rw [hL] at hcast
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using hcast

private lemma choose_two_le_sum_of_distinct_low' {n : ℕ} (e : Fin n → ℕ)
    (he : ∀ i j, e i = e j → e i < n → i = j) : n.choose 2 ≤ ∑ i, e i := by
  let σ := Tuple.sort e
  let g := e ∘ σ
  have hg : Monotone g := Tuple.monotone_sort e
  have hmin (i : Fin n) : i.val ≤ g i := by
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ i hi =>
        by_cases h : g i.succ < n + 1
        · have hne : g i.castSucc ≠ g i.succ := by
            intro hEq
            apply (Fin.castSucc_lt_succ (i := i)).ne
            exact σ.injective (he _ _ hEq (le_of_eq hEq |>.trans_lt h))
          exact Nat.succ_le_of_lt (lt_of_le_of_lt hi
            (lt_of_le_of_ne (hg Fin.castSucc_lt_succ.le) hne))
        · exact le_trans (Nat.le_of_lt i.succ.isLt) (by omega)
  calc
    n.choose 2 = ∑ i : Fin n, i.val := by
      simpa only [id_eq, Finset.sum_range_id, Nat.choose_two_right] using
        (Finset.sum_range (n := n) id)
    _ ≤ ∑ i, g i := sum_le_sum fun i _ => hmin i
    _ = ∑ i, e i := Equiv.sum_comp σ e

/-- **Theorem 2.3 (`padic_exp_poly_det_dvd`):** Core Non-Archimedean `p`-Adic Interpolation
Determinant Theorem.
Let `p ≥ 3` be an odd prime and let `M` be an `N × N` integer matrix whose entries satisfy
`M i c ≡ (x c)^d i * (1 + p * u i)^(x c) (mod p^V)` where `d i < N` and `valExp p N ≤ V`.
Then `(p : ℤ) ^ (valExp p (N.choose 2 - ∑ i, d i)) ∣ M.det`. -/
theorem padic_exp_poly_det_dvd {p N V : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p)
    (d x : Fin N → ℕ) (u : Fin N → ℤ) (M : Matrix (Fin N) (Fin N) ℤ)
    (hd : ∀ i, d i < N)
    (hV : valExp p N ≤ V)
    (hM : ∀ i c, (p : ℤ) ^ V ∣ M i c - (x c : ℤ) ^ (d i) * (1 + (p : ℤ) * u i) ^ (x c)) :
    (p : ℤ) ^ (valExp p (N.choose 2 - ∑ i, d i)) ∣ M.det := by
  classical
  -- Step 1: Decompose each entry M i c = ∑_{m < N} C i m * (x c)^m + R i c
  let C (i : Fin N) (m : ℕ) : ℚ :=
    ∑ k ∈ Finset.range (N - d i),
      (((Polynomial.X ^ d i * fallingPoly k).coeff m : ℤ) : ℚ) *
        ((((p : ℤ) * u i) ^ k : ℚ) / (k.factorial : ℚ))
  let T (i c : Fin N) : ℤ :=
    (x c : ℤ) ^ d i *
      ∑ k ∈ (Finset.range (x c + 1)).filter (fun k => N - d i ≤ k),
        ((p : ℤ) * u i) ^ k * (Nat.choose (x c) k : ℤ)
  let R (i c : Fin N) : ℤ :=
    (M i c - (x c : ℤ) ^ d i * (1 + (p : ℤ) * u i) ^ (x c)) + T i c
  -- Step 1a: Exact binomial split for each (i, c)
  have hbinom_split (i c : Fin N) :
      ((1 + (p : ℤ) * u i) ^ (x c) : ℤ) =
        (∑ k ∈ Finset.range (N - d i), ((p : ℤ) * u i) ^ k * (Nat.choose (x c) k : ℤ)) +
        (∑ k ∈ (Finset.range (x c + 1)).filter (fun k => N - d i ≤ k),
          ((p : ℤ) * u i) ^ k * (Nat.choose (x c) k : ℤ)) := by
    rw [add_comm (1 : ℤ), add_pow]
    simp only [one_pow, mul_one]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (x c + 1)) (fun k => k < N - d i)]
    have hnot : (Finset.range (x c + 1)).filter (fun k => ¬ k < N - d i) =
        (Finset.range (x c + 1)).filter (fun k => N - d i ≤ k) := by
      ext k; simp [not_lt]
    rw [hnot]
    congr 1
    apply Finset.sum_subset_zero_on_sdiff
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      exact hk.2
    · intro k hk
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_filter, not_and] at hk
      have hgt : x c < k := by omega
      simp [Nat.choose_eq_zero_of_lt hgt]
    · intro _ _; rfl
  -- Step 1b: Exact rational entry identity M i c = ∑_{m < N} C i m * (x c)^m + R i c
  have hentry (i c : Fin N) :
      (M i c : ℚ) = (∑ m ∈ Finset.range N, C i m * (x c : ℚ) ^ m) + (R i c : ℚ) := by
    have hM_eq : (M i c : ℚ) =
        ((x c : ℤ) ^ d i * (∑ k ∈ Finset.range (N - d i),
          ((p : ℤ) * u i) ^ k * (Nat.choose (x c) k : ℤ)) : ℤ) + (R i c : ℚ) := by
      have hZ : M i c = (x c : ℤ) ^ d i * (∑ k ∈ Finset.range (N - d i),
          ((p : ℤ) * u i) ^ k * (Nat.choose (x c) k : ℤ)) + R i c := by
        dsimp [R, T]
        rw [hbinom_split i c]
        ring
      exact_mod_cast hZ
    rw [hM_eq]
    congr 1
    push_cast
    rw [Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range (N - d i),
        (x c : ℚ) ^ d i * (((p : ℚ) * (u i : ℚ)) ^ k * (Nat.choose (x c) k : ℚ)) =
          ∑ m ∈ Finset.range N,
            (((Polynomial.X ^ d i * fallingPoly k).coeff m : ℤ) : ℚ) *
              ((((p : ℤ) * u i) ^ k : ℚ) / (k.factorial : ℚ)) * (x c : ℚ) ^ m := by
      intro k hk
      have hdk : d i + k < N := by
        have := Finset.mem_range.mp hk
        have := hd i
        omega
      rw [choose_eq_fallingPoly_div_factorial (x c) k]
      have hmul : (x c : ℚ) ^ d i * (((p : ℚ) * (u i : ℚ)) ^ k *
          (((fallingPoly k).eval (x c : ℤ) : ℤ) : ℚ) / (k.factorial : ℚ)) =
          ((x c : ℚ) ^ d i * (((fallingPoly k).eval (x c : ℤ) : ℤ) : ℚ)) *
            ((((p : ℤ) * u i) ^ k : ℚ) / (k.factorial : ℚ)) := by
        push_cast; ring
      rw [← mul_div_assoc, hmul, eval_X_pow_mul_fallingPoly_eq_sum hdk (x c), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    dsimp [C]
    rw [Finset.sum_mul]
  -- Step 2: Vanishing and p-local divisibility of C i m and R i c
  have hC_zero (i : Fin N) (m : ℕ) (hm : m < d i) : C i m = 0 := by
    dsimp [C]
    apply Finset.sum_eq_zero
    intro k _
    have hc0 : (Polynomial.X ^ d i * fallingPoly k).coeff m = 0 := by
      rw [Polynomial.coeff_X_pow_mul']
      simp [hm]
    simp [hc0]
  have hC_dvd (i : Fin N) (m : ℕ) (hm : d i ≤ m) :
      PLocalDvd p (valExp p (m - d i)) (C i m) := by
    dsimp [C]
    apply pLocalDvd_sum hp
    intro k _
    by_cases hkm : k < m - d i
    · have hdeg : (Polynomial.X ^ d i * fallingPoly k).natDegree < m := by
        have h1 : (Polynomial.X ^ d i * fallingPoly k).natDegree ≤
            (Polynomial.X ^ d i : Polynomial ℤ).natDegree + (fallingPoly k).natDegree :=
          Polynomial.natDegree_mul_le
        have h2 : (Polynomial.X ^ d i : Polynomial ℤ).natDegree ≤ d i := by
          simp
        have h3 := fallingPoly_natDegree_le k
        omega
      have hc0 : (Polynomial.X ^ d i * fallingPoly k).coeff m = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt hdeg
      simpa [hc0] using pLocalDvd_zero hp (valExp p (m - d i))
    · have hrk : m - d i ≤ k := by omega
      have h1 : PLocalDvd p 0 (((Polynomial.X ^ d i * fallingPoly k).coeff m : ℤ) : ℚ) :=
        (pLocalDvd_intCast_iff hp _).mpr (by simp)
      have h2 := pLocalDvd_pow_div_factorial hp h3 (u i) hrk
      simpa only [zero_add] using pLocalDvd_mul hp h1 h2
  have hR_dvd (i c : Fin N) : PLocalDvd p (valExp p (N - d i)) (R i c : ℚ) := by
    rw [pLocalDvd_intCast_iff hp]
    dsimp [R]
    apply Int.dvd_add
    · have hle : valExp p (N - d i) ≤ V :=
        (valExp_mono h3 (Nat.sub_le N (d i))).trans hV
      exact dvd_trans (pow_dvd_pow (p : ℤ) hle) (hM i c)
    · dsimp [T]
      apply dvd_mul_of_dvd_right
      apply Finset.dvd_sum
      intro k hk
      have hge : N - d i ≤ k := (Finset.mem_filter.mp hk).2
      have hve : valExp p (N - d i) ≤ k := (valExp_le_self h3 (N - d i)).trans hge
      rw [mul_pow]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hve) _) _
  -- Step 3: Multilinear expansion of det M over modes m : Fin (N + 1)
  let row (i : Fin N) (m : Fin (N + 1)) (c : Fin N) : ℚ :=
    if h : m.val < N then C i m.val * (x c : ℚ) ^ m.val else (R i c : ℚ)
  have hrow_sum (i c : Fin N) : (M i c : ℚ) = ∑ m : Fin (N + 1), row i m c := by
    rw [Fin.sum_univ_castSucc]
    have hlast : row i (Fin.last N) c = (R i c : ℚ) := by
      simp [row]
    rw [hlast, hentry i c]
    congr 1
    rw [Finset.sum_range]
    apply Finset.sum_congr rfl
    intro m _
    simp [row, m.isLt]
  let D := (Matrix.detRowAlternating (n := Fin N) (R := ℚ)).toMultilinearMap
  have hdet_expand : (M.det : ℚ) =
      ∑ μ : Fin N → Fin (N + 1), (Matrix.of fun i c => row i (μ i) c).det := by
    have hmap : (M.det : ℚ) = (M.map (fun z => (z : ℚ))).det := by
      rw [← Int.cast_det]
    rw [hmap]
    convert D.map_sum row using 1
    · change Matrix.det _ = Matrix.det _
      congr 1
      ext i c
      simpa using hrow_sum i c
    · rfl
  -- Step 4: Every summand det (W_μ) satisfies PLocalDvd p E_min
  set E_min := valExp p (N.choose 2 - ∑ i, d i)
  suffices hQ : PLocalDvd p E_min (M.det : ℚ) by
    exact (pLocalDvd_intCast_iff hp M.det).mp hQ
  rw [hdet_expand]
  apply pLocalDvd_sum hp
  intro μ _
  let W : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun i c => row i (μ i) c
  change PLocalDvd p E_min W.det
  by_cases hlow : ∃ i : Fin N, (μ i).val < d i
  · obtain ⟨i₀, hi₀⟩ := hlow
    have hltN : (μ i₀).val < N := lt_trans hi₀ (hd i₀)
    have hrow0 : W i₀ = 0 := by
      ext c
      simp [W, row, hltN, hC_zero i₀ (μ i₀).val hi₀]
    have hdet0 : W.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i₀ (fun c => congrFun hrow0 c)
    rw [hdet0]
    exact pLocalDvd_zero hp E_min
  · push Not at hlow
    by_cases hdup : ∃ i₁ i₂ : Fin N, i₁ ≠ i₂ ∧ (μ i₁).val = (μ i₂).val ∧ (μ i₁).val < N
    · obtain ⟨i₁, i₂, hne, heq, hltN⟩ := hdup
      have hltN₂ : (μ i₂).val < N := heq ▸ hltN
      -- Rows i₁ and i₂ are both scalar multiples of the same vector c ↦ (x c)^(μ i₁)
      let v : Fin N → ℚ := fun c => (x c : ℚ) ^ (μ i₁).val
      let W' : Matrix (Fin N) (Fin N) ℚ :=
        (W.updateRow i₁ v).updateRow i₂ v
      have hW_eq : W = (W'.updateRow i₁ (C i₁ (μ i₁).val • v)).updateRow i₂ (C i₂ (μ i₂).val • v) := by
        ext i c
        by_cases h2 : i = i₂
        · subst h2; simp [W, W', row, hltN₂, v, heq]
        · by_cases h1 : i = i₁
          · subst h1; simp [W, W', row, hltN, v, h2]
          · simp [W', h1, h2]
      have hdet0 : W.det = 0 := by
        rw [hW_eq, Matrix.det_updateRow_smul]
        have hsame : ((W'.updateRow i₁ v).updateRow i₂ v).det = 0 := by
          apply Matrix.det_zero_of_row_eq hne
          simp [W', hne]
        have hW'_upd : ((W'.updateRow i₁ (C i₁ (μ i₁).val • v)).updateRow i₂ v).det =
            C i₁ (μ i₁).val * ((W'.updateRow i₁ v).updateRow i₂ v).det := by
          have hswap1 : (W'.updateRow i₁ (C i₁ (μ i₁).val • v)).updateRow i₂ v =
              (W'.updateRow i₂ v).updateRow i₁ (C i₁ (μ i₁).val • v) := by
            ext i c
            by_cases h1 : i = i₁ <;> by_cases h2 : i = i₂ <;> simp [h1, h2, hne, hne.symm]
          have hswap2 : (W'.updateRow i₂ v).updateRow i₁ v = (W'.updateRow i₁ v).updateRow i₂ v := by
            ext i c
            by_cases h1 : i = i₁ <;> by_cases h2 : i = i₂ <;> simp [h1, h2, hne, hne.symm]
          rw [hswap1, Matrix.det_updateRow_smul, hswap2]
        rw [hW'_upd, hsame, mul_zero, mul_zero]
      rw [hdet0]
      exact pLocalDvd_zero hp E_min
    · -- Surviving mode assignment μ: all modes < N are distinct and every μ i ≥ d i!
      push Not at hdup
      have hdistinct : ∀ i₁ i₂ : Fin N, (μ i₁).val = (μ i₂).val → (μ i₁).val < N → i₁ = i₂ := by
        intro i₁ i₂ heq hlt
        by_contra hne
        exact (not_lt_of_ge (hdup i₁ i₂ hne heq)) hlt
      have hsum_ge : N.choose 2 ≤ ∑ i : Fin N, (μ i).val :=
        choose_two_le_sum_of_distinct_low' (fun i => (μ i).val) hdistinct
      -- Row-wise p-local divisibility of W
      have hW_dvd : ∀ i c : Fin N, PLocalDvd p (valExp p ((μ i).val - d i)) (W i c) := by
        intro i c
        dsimp [W, row]
        split_ifs with hlt
        · have hxZ : PLocalDvd p 0 (((x c : ℤ) ^ (μ i).val : ℤ) : ℚ) :=
            (pLocalDvd_intCast_iff hp _).mpr (by simp)
          have hmul := pLocalDvd_mul hp (hC_dvd i (μ i).val (hlow i)) hxZ
          simpa only [add_zero, Int.cast_pow, Int.cast_natCast] using hmul
        · have hμN : (μ i).val = N := by
            have := (μ i).isLt
            omega
          rw [hμN]
          exact hR_dvd i c
      have hdet_dvd := det_pLocalDvd hp (fun i => valExp p ((μ i).val - d i)) W hW_dvd
      -- Compare E_min with ∑ i, valExp p ((μ i).val - d i)
      have hE_le : E_min ≤ ∑ i : Fin N, valExp p ((μ i).val - d i) := by
        apply valExp_le_of_mul_le h3
        rw [Finset.mul_sum]
        have hstep : ∑ i : Fin N, (p - 2) * ((μ i).val - d i) ≤
            ∑ i : Fin N, (p - 1) * valExp p ((μ i).val - d i) :=
          Finset.sum_le_sum fun i _ => valExp_mul_ge h3 _
        have hsub_sum : ∑ i : Fin N, ((μ i).val - d i) + ∑ i : Fin N, d i =
            ∑ i : Fin N, (μ i).val := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          exact Nat.sub_add_cancel (hlow i)
        have hcomb : (p - 2) * (N.choose 2 - ∑ i, d i) ≤
            ∑ i : Fin N, (p - 2) * ((μ i).val - d i) := by
          rw [← Finset.mul_sum]
          apply Nat.mul_le_mul_left
          omega
        exact hcomb.trans hstep
      exact pLocalDvd_mono hE_le hdet_dvd

/-! ## Section 3: Nonzero Rectangular Grid Minor & Pure-`ℕ` Contradiction Engine -/

private lemma rect_grid_additive_injective {R1 R2 b₁ b₂ : ℕ}
    (hcop : Nat.Coprime b₁ b₂)
    (hside : (0 < b₁ ∧ R1 ≤ b₁) ∨ (0 < b₂ ∧ R2 ≤ b₂)) :
    Function.Injective (fun t : Fin R1 × Fin R2 =>
      (t.1.val : ℤ) * b₂ + (t.2.val : ℤ) * b₁) := by
  rintro ⟨r, s⟩ ⟨r', s'⟩ h
  dsimp only at h
  have hn : r.val * b₂ + s.val * b₁ = r'.val * b₂ + s'.val * b₁ := by exact_mod_cast h
  rcases hside with ⟨hb₁, hR1⟩ | ⟨hb₂, hR2⟩
  · have hm : r.val * b₂ ≡ r'.val * b₂ [MOD b₁] := by
      simpa [Nat.ModEq, Nat.add_mod] using congrArg (· % b₁) hn
    have hr := Nat.ModEq.cancel_right_of_coprime hcop hm
    change r.val % b₁ = r'.val % b₁ at hr
    rw [Nat.mod_eq_of_lt (r.isLt.trans_le hR1), Nat.mod_eq_of_lt (r'.isLt.trans_le hR1)] at hr
    have he : r = r' := Fin.ext hr
    subst r'
    exact Prod.ext rfl (Fin.ext (Nat.eq_of_mul_eq_mul_right hb₁ (Nat.add_left_cancel hn)))
  · have hm : s.val * b₁ ≡ s'.val * b₁ [MOD b₂] := by
      simpa [Nat.ModEq, Nat.add_mod] using congrArg (· % b₂) hn
    have hs := Nat.ModEq.cancel_right_of_coprime hcop.symm hm
    change s.val % b₂ = s'.val % b₂ at hs
    rw [Nat.mod_eq_of_lt (s.isLt.trans_le hR2), Nat.mod_eq_of_lt (s'.isLt.trans_le hR2)] at hs
    have he : s = s' := Fin.ext hs
    subst s'
    exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_right hb₂ (Nat.add_right_cancel hn))) rfl

/-- **Theorem 3.1 (`twoLog_rect_grid_minor`):** Generalizes T10's two-block zero estimate to a
rectangular grid `Fin R1 × Fin R2` and arbitrary integer bases `γ₁ ≥ 2, γ₂ ≥ 1`. -/
theorem twoLog_rect_grid_minor {J L R1 R2 b₁ b₂ : ℕ} {γ₁ γ₂ : ℤ}
    (hγ₁ : 2 ≤ γ₁) (hγ₂ : 1 ≤ γ₂)
    (hcard : (J - 1) * L < R1 * R2)
    (hcop : Nat.Coprime b₁ b₂)
    (hside : (0 < b₁ ∧ R1 ≤ b₁) ∨ (0 < b₂ ∧ R2 ≤ b₂)) :
    ∃ e : (Fin J × Fin L) ↪ (Fin (R1 + L) × Fin R2),
      ((gridInterpolationMatrix J L
        (fun t : Fin (R1 + L) × Fin R2 => (t.1.val : ℤ) * b₂ + (t.2.val : ℤ) * b₁)
        (fun t => γ₁ ^ t.1.val * γ₂ ^ t.2.val)).submatrix id e).det ≠ 0 := by
  classical
  let x (i : Fin L) : ℚ := (i.val : ℚ) * (b₂ : ℚ)
  let y (i : Fin L) : ℚ := (γ₁ : ℚ) ^ i.val
  let u (t : Fin R1 × Fin R2) : ℚ := (t.1.val : ℚ) * (b₂ : ℚ) + (t.2.val : ℚ) * (b₁ : ℚ)
  let v (t : Fin R1 × Fin R2) : ℚ := (γ₁ : ℚ) ^ t.1.val * (γ₂ : ℚ) ^ t.2.val
  let X (t : Fin (R1 + L) × Fin R2) : ℚ := (t.1.val : ℚ) * (b₂ : ℚ) + (t.2.val : ℚ) * (b₁ : ℚ)
  let Y (t : Fin (R1 + L) × Fin R2) : ℚ := (γ₁ : ℚ) ^ t.1.val * (γ₂ : ℚ) ^ t.2.val
  let node (i : Fin L) (t : Fin R1 × Fin R2) : Fin (R1 + L) × Fin R2 :=
    (⟨t.1.val + i.val, by have := i.isLt; have := t.1.isLt; omega⟩, t.2)
  have hγ₁Q : (1 : ℚ) < (γ₁ : ℚ) := by exact_mod_cast (by omega : (1 : ℤ) < γ₁)
  have hγ₂Q : (0 : ℚ) < (γ₂ : ℚ) := by exact_mod_cast (by omega : (0 : ℤ) < γ₂)
  have hu := rect_grid_additive_injective hcop hside
  have hi := gridInterpolation_independent (k := J) X Y x y u v node
    (by intro i t; simp [X, x, u, node]; ring)
    (by intro i t; simp [Y, y, v, node, pow_add]; ring)
    (fun _ _ he => Fin.ext (pow_right_injective₀ (by linarith) (by linarith) he))
    (by intro i; exact pow_ne_zero _ (by linarith))
    (by intro a b he; apply hu; dsimp [u] at he; dsimp; exact_mod_cast he)
    (by intro t; dsimp [v]; exact mul_ne_zero (pow_ne_zero _ (by linarith)) (pow_ne_zero _ hγ₂Q.ne'))
    (by simpa using hcard)
  obtain ⟨e, he⟩ := exists_nonzero_column_minor _ hi
  refine ⟨e, fun h => he ?_⟩
  have hc := congrArg (Int.castRingHom ℚ) h
  rw [RingHom.map_det_submatrix, map_zero] at hc
  convert hc using 2
  ext ij t
  simp [gridInterpolationMatrix, X, Y]

/-- Pure-`ℕ` Leibniz upper bound on the determinant of any integer matrix with row-uniform bounds. -/
private lemma int_det_natAbs_le_factorial_mul_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (B : ι → ℕ) (hB : ∀ i j, (M i j).natAbs ≤ B i) :
    M.det.natAbs ≤ (Fintype.card ι).factorial * ∏ i, B i := by
  classical
  rw [Matrix.det_apply]
  calc
    (∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ i, M (σ i) i).natAbs
        ≤ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ • ∏ i, M (σ i) i).natAbs :=
          Int.natAbs_sum_le _ _
    _ = ∑ σ : Equiv.Perm ι, ∏ i, (M (σ i) i).natAbs := by
          apply Finset.sum_congr rfl
          intro σ _
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
          · simp [h, Int.natAbs_prod]
          · simp [h, Units.neg_smul, Int.natAbs_prod]
    _ ≤ ∑ _σ : Equiv.Perm ι, ∏ i, B i := by
          apply Finset.sum_le_sum
          intro σ _
          rw [← Equiv.prod_comp σ B]
          exact Finset.prod_le_prod (fun i _ => hB (σ i) i)
    _ = (Fintype.card ι).factorial * ∏ i, B i := by
          simp [Finset.sum_const, Fintype.card_perm]

/-- **Theorem 3.2 (`padic_grid_leibniz_upper`):** Pure natural-number Leibniz upper bound on the
rectangular interpolation minor `M`. -/
theorem padic_grid_leibniz_upper {J L R1 R2 b₁ b₂ : ℕ} {γ₁ γ₂ : ℤ}
    (hγ₁ : 1 ≤ γ₁) (hγ₂ : 1 ≤ γ₂)
    (e : (Fin J × Fin L) ↪ (Fin (R1 + L) × Fin R2)) :
    (((gridInterpolationMatrix J L
      (fun t : Fin (R1 + L) × Fin R2 => (t.1.val : ℤ) * b₂ + (t.2.val : ℤ) * b₁)
      (fun t => γ₁ ^ t.1.val * γ₂ ^ t.2.val)).submatrix id e).det).natAbs ≤
      (J * L).factorial *
        ((R1 + L + R2) * max b₁ b₂) ^ (L * J.choose 2) *
        (γ₁.natAbs ^ (R1 + L) * γ₂.natAbs ^ R2) ^ (J * L.choose 2) := by
  let M := (gridInterpolationMatrix J L
      (fun t : Fin (R1 + L) × Fin R2 => (t.1.val : ℤ) * b₂ + (t.2.val : ℤ) * b₁)
      (fun t => γ₁ ^ t.1.val * γ₂ ^ t.2.val)).submatrix id e
  let Xmax := (R1 + L + R2) * max b₁ b₂
  let Ymax := γ₁.natAbs ^ (R1 + L) * γ₂.natAbs ^ R2
  let B (ij : Fin J × Fin L) : ℕ := Xmax ^ ij.1.val * Ymax ^ ij.2.val
  have hB : ∀ ij c, (M ij c).natAbs ≤ B ij := by
    intro ij c
    dsimp [M, gridInterpolationMatrix, B]
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_mul,
      Int.natAbs_pow, Int.natAbs_pow]
    apply Nat.mul_le_mul
    · apply Nat.pow_le_pow_left
      have hnn : 0 ≤ ((e c).1.val : ℤ) * b₂ + ((e c).2.val : ℤ) * b₁ := by positivity
      have hnat : (((e c).1.val : ℤ) * b₂ + ((e c).2.val : ℤ) * b₁).natAbs =
          (e c).1.val * b₂ + (e c).2.val * b₁ := by
        have hcast : (((e c).1.val * b₂ + (e c).2.val * b₁ : ℕ) : ℤ) =
            ((e c).1.val : ℤ) * b₂ + ((e c).2.val : ℤ) * b₁ := by push_cast; rfl
        rw [← hcast, Int.natAbs_natCast]
      rw [hnat]
      have h1 : (e c).1.val ≤ R1 + L := (e c).1.isLt.le
      have h2 : (e c).2.val ≤ R2 := (e c).2.isLt.le
      calc
        (e c).1.val * b₂ + (e c).2.val * b₁
            ≤ (R1 + L) * max b₁ b₂ + R2 * max b₁ b₂ :=
              Nat.add_le_add (Nat.mul_le_mul h1 (le_max_right _ _))
                (Nat.mul_le_mul h2 (le_max_left _ _))
        _ = Xmax := by dsimp [Xmax]; ring
    · apply Nat.pow_le_pow_left
      have hγ₁_pos : 1 ≤ γ₁.natAbs := by omega
      have hγ₂_pos : 1 ≤ γ₂.natAbs := by omega
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hγ₁_pos (e c).1.isLt.le)
        (Nat.pow_le_pow_right hγ₂_pos (e c).2.isLt.le)
  have hle := int_det_natAbs_le_factorial_mul_prod M B hB
  have hcard : Fintype.card (Fin J × Fin L) = J * L := by simp
  have hsumJ : ∑ i : Fin J, i.val = J.choose 2 := by
    simpa only [id_eq, Finset.sum_range_id, Nat.choose_two_right] using
      (Finset.sum_range (n := J) id).symm
  have hsumL : ∑ j : Fin L, j.val = L.choose 2 := by
    simpa only [id_eq, Finset.sum_range_id, Nat.choose_two_right] using
      (Finset.sum_range (n := L) id).symm
  have hprodB : ∏ ij : Fin J × Fin L, B ij =
      Xmax ^ (L * J.choose 2) * Ymax ^ (J * L.choose 2) := by
    dsimp [B]
    rw [Finset.prod_mul_distrib, Fintype.prod_prod_type, Fintype.prod_prod_type]
    simp only [Finset.prod_pow_eq_pow_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hsumL]
    congr 1
    rw [← Finset.mul_sum, hsumJ]
  rw [hcard, hprodB, ← Nat.mul_assoc] at hle
  exact hle

/-- **Theorem 3.3 (`padic_two_log_grid_contradiction`):** Pure natural-number non-Archimedean
interpolation-determinant criterion: if the Leibniz majorant of the rectangular minor is strictly
smaller than `p ^ (valExp p ((J * L).choose 2 - L * J.choose 2))`, then
`¬ (p ^ (valExp p (J * L)) ∣ γ₁^b₁ - γ₂^b₂)` (so `γ₁^b₁ ≠ γ₂^b₂` and
`padicValInt p (γ₁^b₁ - γ₂^b₂) < valExp p (J * L)`). -/
theorem padic_two_log_grid_contradiction {p J L R1 R2 b₁ b₂ : ℕ} {γ₁ γ₂ : ℤ}
    (hp : IsPrime p) (h3 : 3 ≤ p)
    (hγ₁ : 2 ≤ γ₁) (hγ₂ : 1 ≤ γ₂)
    (hγ₁_mod : (p : ℤ) ∣ γ₁ - 1) (hγ₂_mod : (p : ℤ) ∣ γ₂ - 1)
    (hJ : 1 ≤ J) (hL : 1 ≤ L)
    (hcard : (J - 1) * L < R1 * R2)
    (hcop : Nat.Coprime b₁ b₂)
    (hside : (0 < b₁ ∧ R1 ≤ b₁) ∨ (0 < b₂ ∧ R2 ≤ b₂))
    (hbudget : (J * L).factorial *
        ((R1 + L + R2) * max b₁ b₂) ^ (L * J.choose 2) *
        (γ₁.natAbs ^ (R1 + L) * γ₂.natAbs ^ R2) ^ (J * L.choose 2) <
        p ^ (valExp p ((J * L).choose 2 - L * J.choose 2))) :
    ¬ ((p : ℤ) ^ (valExp p (J * L)) ∣ γ₁ ^ b₁ - γ₂ ^ b₂) := by
  intro hdvd
  obtain ⟨e, hdet_ne⟩ := twoLog_rect_grid_minor hγ₁ hγ₂ hcard hcop hside
  have hV_pos : 1 ≤ valExp p (J * L) := by
    have hJL : 1 ≤ J * L := Nat.mul_pos hJ hL
    have hve := valExp_mul_ge h3 (J * L)
    have hp2 : 1 ≤ p - 2 := by omega
    have hprod : 1 ≤ (p - 2) * (J * L) := Nat.mul_pos hp2 hJL
    by_contra h0
    have hz : valExp p (J * L) = 0 := by omega
    rw [hz, mul_zero] at hve
    omega
  obtain ⟨u0, hu0⟩ := exists_common_base_mod_pow hp hV_pos hγ₁_mod hγ₂_mod hcop hdvd
  -- Reindex minor from Fin J × Fin L to Fin (J * L) via finProdFinEquiv
  let eqv : Fin (J * L) ≃ Fin J × Fin L := finProdFinEquiv.symm
  let M0 := (gridInterpolationMatrix J L
      (fun t : Fin (R1 + L) × Fin R2 => (t.1.val : ℤ) * b₂ + (t.2.val : ℤ) * b₁)
      (fun t => γ₁ ^ t.1.val * γ₂ ^ t.2.val)).submatrix id e
  let M : Matrix (Fin (J * L)) (Fin (J * L)) ℤ := M0.submatrix eqv eqv
  have hdet_eq : M.det = M0.det := Matrix.det_submatrix_equiv_self eqv M0
  let d : Fin (J * L) → ℕ := fun i => (eqv i).1.val
  let j : Fin (J * L) → ℕ := fun i => (eqv i).2.val
  let x : Fin (J * L) → ℕ := fun c => (e (eqv c)).1.val * b₂ + (e (eqv c)).2.val * b₁
  have hex_u : ∀ k : ℕ, ∃ u : ℤ, (1 + (p : ℤ) * u0) ^ k = 1 + (p : ℤ) * u := by
    intro k
    have hd : (p : ℤ) ∣ (1 + (p : ℤ) * u0) ^ k - 1 := by
      have h1 : (p : ℤ) ∣ (1 + (p : ℤ) * u0) - 1 := by simp
      exact dvd_trans h1 (by simpa only [one_pow] using sub_dvd_pow_sub_pow (1 + (p : ℤ) * u0) 1 k)
    obtain ⟨u, hu⟩ := hd
    exact ⟨u, by linarith⟩
  let u : Fin (J * L) → ℤ := fun i => (hex_u (j i)).choose
  have hd_lt : ∀ i, d i < J * L := by
    intro i
    have h1 : (eqv i).1.val < J := (eqv i).1.isLt
    calc (eqv i).1.val < J := h1
      _ = J * 1 := (mul_one J).symm
      _ ≤ J * L := Nat.mul_le_mul_left J hL
  have hM_congr : ∀ i c,
      (p : ℤ) ^ (valExp p (J * L)) ∣ M i c - (x c : ℤ) ^ (d i) * (1 + (p : ℤ) * u i) ^ (x c) := by
    intro i c
    have hpowu : 1 + (p : ℤ) * u i = (1 + (p : ℤ) * u0) ^ (j i) :=
      (hex_u (j i)).choose_spec.symm
    rw [hpowu, ← pow_mul, mul_comm (j i) (x c), pow_mul]
    have hentry : M i c = (x c : ℤ) ^ (d i) * (γ₁ ^ (e (eqv c)).1.val * γ₂ ^ (e (eqv c)).2.val) ^ (j i) := by
      dsimp [M, M0, gridInterpolationMatrix, x, d, j]
    rw [hentry, ← mul_sub]
    apply dvd_mul_of_dvd_right
    exact dvd_trans (hu0 (e (eqv c)).1.val (e (eqv c)).2.val)
      (sub_dvd_pow_sub_pow _ _ (j i))
  have hdet_dvd := padic_exp_poly_det_dvd hp h3 d x u M hd_lt le_rfl hM_congr
  -- Compute ∑ i, d i = L * J.choose 2
  have hsum_d : ∑ i : Fin (J * L), d i = L * J.choose 2 := by
    change ∑ i : Fin (J * L), (eqv i).1.val = L * J.choose 2
    rw [Equiv.sum_comp eqv (fun p : Fin J × Fin L => p.1.val), Fintype.sum_prod_type]
    have hsumJ : ∑ a : Fin J, a.val = J.choose 2 := by
      simpa only [id_eq, Finset.sum_range_id, Nat.choose_two_right] using
        (Finset.sum_range (n := J) id).symm
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← Finset.mul_sum, hsumJ]
  rw [hsum_d, hdet_eq] at hdet_dvd
  -- Combine lower bound p^E_min ≤ |M0.det| with Leibniz upper bound < p^E_min
  have hpos_abs : 0 < M0.det.natAbs := Int.natAbs_pos.mpr hdet_ne
  have hdvd_nat : p ^ (valExp p ((J * L).choose 2 - L * J.choose 2)) ∣ M0.det.natAbs := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdet_dvd
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using h1
  have hlower : p ^ (valExp p ((J * L).choose 2 - L * J.choose 2)) ≤ M0.det.natAbs :=
    Nat.le_of_dvd hpos_abs hdvd_nat
  have hupper := padic_grid_leibniz_upper (b₁ := b₁) (b₂ := b₂) (by omega : 1 ≤ γ₁) hγ₂ e
  exact not_lt_of_ge (hlower.trans hupper) hbudget

/-! ## Section 4: Effective Unconditional `p`-Adic Linear Forms in Two Logarithms -/

private lemma linear_le_pow_of_base {p A m0 : ℕ} (hp : 2 ≤ p) (hbase : A * (m0 + 1) ≤ p ^ m0) :
    ∀ m : ℕ, m0 ≤ m → A * (m + 1) ≤ p ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact hbase
  | succ k hk ih =>
    have hstep : A * (k + 2) ≤ 2 * (A * (k + 1)) := by nlinarith
    calc A * (k + 2) ≤ 2 * (A * (k + 1)) := hstep
      _ ≤ p * p ^ k := Nat.mul_le_mul hp ih
      _ = p ^ (k + 1) := by rw [pow_succ, mul_comm]

private lemma quad_le_pow_of_base {p A t0 : ℕ} (hp : 4 ≤ p) (ht0 : 1 ≤ t0)
    (hbase : A * t0 * t0 ≤ p ^ t0) :
    ∀ t : ℕ, t0 ≤ t → A * t * t ≤ p ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact hbase
  | succ k hk ih =>
    have hk1 : 1 ≤ k := le_trans ht0 hk
    have hstep : A * (k + 1) * (k + 1) ≤ 4 * (A * k * k) := by
      have hk2 : (k + 1) * (k + 1) ≤ 4 * (k * k) := by nlinarith only [hk1]
      calc A * (k + 1) * (k + 1) = A * ((k + 1) * (k + 1)) := by ring
        _ ≤ A * (4 * (k * k)) := Nat.mul_le_mul_left A hk2
        _ = 4 * (A * k * k) := by ring
    calc A * (k + 1) * (k + 1) ≤ 4 * (A * k * k) := hstep
      _ ≤ p * p ^ k := Nat.mul_le_mul hp ih
      _ = p ^ (k + 1) := by rw [pow_succ, mul_comm]

private lemma choose_two_sub_identity (J L : ℕ) (hJ : 1 ≤ J) (hL : 1 ≤ L) :
    2 * ((J * L).choose 2 - L * J.choose 2) = J * L * (J * L - J) := by
  have h1 : 2 * (J * L).choose 2 = J * L * (J * L - 1) := by
    rw [Nat.choose_two_right, mul_comm, Nat.div_mul_cancel]
    exact Nat.even_mul_pred_self (J * L) |>.two_dvd
  have h2 : 2 * J.choose 2 = J * (J - 1) := by
    rw [Nat.choose_two_right, mul_comm, Nat.div_mul_cancel]
    exact Nat.even_mul_pred_self J |>.two_dvd
  have hle_prod : L * (J * (J - 1)) ≤ J * L * (J * L - 1) := by
    have hJL : J ≤ J * L := Nat.le_mul_of_pos_right J hL
    have hpred : J - 1 ≤ J * L - 1 := by omega
    calc L * (J * (J - 1)) = J * L * (J - 1) := by ring
      _ ≤ J * L * (J * L - 1) := Nat.mul_le_mul_left (J * L) hpred
  have hle : L * J.choose 2 ≤ (J * L).choose 2 := by
    have : 2 * (L * J.choose 2) ≤ 2 * (J * L).choose 2 := by
      rw [show 2 * (L * J.choose 2) = L * (2 * J.choose 2) by ring, h2, h1]
      exact hle_prod
    omega
  rw [Nat.mul_sub_left_distrib, h1, show 2 * (L * J.choose 2) = L * (2 * J.choose 2) by ring, h2]
  have hJL : J ≤ J * L := Nat.le_mul_of_pos_right J hL
  have hJL1 : 1 ≤ J * L := Nat.mul_pos hJ hL
  zify [hle_prod, hJL, hJL1, hJ]
  ring

private lemma valExp_mul_sq_le {p A T : ℕ} (h3 : 3 ≤ p) :
    valExp p (A * T * T) ≤ valExp p A * T * T := by
  apply valExp_le_of_mul_le h3
  have h1 := valExp_mul_ge h3 A
  have h2 := Nat.mul_le_mul_right (T * T) h1
  nlinarith

/-- **Theorem 4.1 (`padic_baker_of_admissible_profile`):** Reusable parametric `p`-adic Baker
engine for principal units `γ₁, γ₂ ≥ 2` (`γ₁ ≡ γ₂ ≡ 1 (mod p)`), handling BOTH primitive and
non-primitive exponent pairs `(b₁, b₂)` (via T1's `lte_odd_prime_sub_int`) and ALL heights
`B = max b₁ b₂ ≥ 1` (via the `T = max (Nat.log p B + 1) t₀` regime split). -/
theorem padic_baker_of_admissible_profile
    {p d h₁ h₂ cL cJ cR1 cR2 q_b t₀ : ℕ} {γ₁ γ₂ : ℤ}
    (hp : IsPrime p) (h5 : 5 ≤ p)
    (hγ₁ : 2 ≤ γ₁) (hγ₂ : 2 ≤ γ₂)
    (hγ₁_mod : (p : ℤ) ∣ γ₁ - 1) (hγ₂_mod : (p : ℤ) ∣ γ₂ - 1)
    (hd : 1 ≤ d) (hcL : 1 ≤ cL) (hcJ : 2 ≤ cJ) (hqb : 1 ≤ q_b)
    (ht0_ge : q_b ≤ t₀)
    (hgrid : cJ * cL ≤ cR1 * cR2)
    (hh₁ : γ₁.natAbs ^ d ≤ p ^ h₁) (hh₂ : γ₂.natAbs ^ d ≤ p ^ h₂)
    (hb_base : (cR1 + cL + cR2) * q_b * (t₀ / q_b + 1) ≤ p ^ (t₀ / q_b))
    (ha_base : cJ * cL * t₀ * t₀ ≤ p ^ t₀)
    (hpoly :
      2 * (p - 1) * q_b * d + (p - 2) * q_b * d * cJ +
        ((p - 1) * d * (q_b + 1) * cJ +
          (p - 1) * q_b * ((cR1 + cL) * h₁ + cR2 * h₂) * cL) * t₀ ≤
        (p - 2) * q_b * d * cJ * cL * t₀)
    (hsmall : max cR1 cR2 * max h₁ h₂ + d ≤ d * (valExp p (cJ * cL) + 1) * t₀)
    (b₁ b₂ : ℕ) (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) :
    padicValInt p (γ₁ ^ b₁ - γ₂ ^ b₂) ≤
      (valExp p (cJ * cL) + 1) * (max (Nat.log p (max b₁ b₂) + 1) t₀) ^ 2 := by
  have h3 : 3 ≤ p := by omega
  have hp0 : 0 < p := by omega
  have ht0_pos : 1 ≤ t₀ := le_trans hqb ht0_ge
  -- If γ₁^b₁ = γ₂^b₂, padicValInt p 0 = 0 trivially
  by_cases heq0 : γ₁ ^ b₁ - γ₂ ^ b₂ = 0
  · rw [heq0, padicValInt_zero]
    exact Nat.zero_le _
  -- Reduce to primitive pair (b₁', b₂') via g = gcd(b₁, b₂) and LTE!
  obtain ⟨g, b₁', b₂', hg_pos, hcop, hb₁_eq, hb₂_eq⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b₂ hb₁)
  have hb₁'_pos : 1 ≤ b₁' := by
    by_contra h0; push Not at h0
    have hz : b₁' = 0 := by omega
    rw [hz, zero_mul] at hb₁_eq; omega
  have hb₂'_pos : 1 ≤ b₂' := by
    by_contra h0; push Not at h0
    have hz : b₂' = 0 := by omega
    rw [hz, zero_mul] at hb₂_eq; omega
  have hne_prim : γ₁ ^ b₁' ≠ γ₂ ^ b₂' := by
    intro h
    apply heq0
    rw [hb₁_eq, hb₂_eq, pow_mul, pow_mul, h, sub_self]
  have hdvd_prim : (p : ℤ) ∣ γ₁ ^ b₁' - γ₂ ^ b₂' := by
    have h1 : (p : ℤ) ∣ γ₁ ^ b₁' - 1 :=
      dvd_trans hγ₁_mod (by simpa only [one_pow] using sub_dvd_pow_sub_pow γ₁ 1 b₁')
    have h2 : (p : ℤ) ∣ γ₂ ^ b₂' - 1 :=
      dvd_trans hγ₂_mod (by simpa only [one_pow] using sub_dvd_pow_sub_pow γ₂ 1 b₂')
    have hid : γ₁ ^ b₁' - γ₂ ^ b₂' = (γ₁ ^ b₁' - 1) - (γ₂ ^ b₂' - 1) := by ring
    rw [hid]
    exact Int.dvd_sub h1 h2
  have hndvd_γ₁ : ¬ ((p : ℤ) ∣ γ₁ ^ b₁') := by
    intro h
    have h1 : (p : ℤ) ∣ γ₁ ^ b₁' - 1 :=
      dvd_trans hγ₁_mod (by simpa only [one_pow] using sub_dvd_pow_sub_pow γ₁ 1 b₁')
    have hone : (p : ℤ) ∣ 1 := by
      have := Int.dvd_sub h h1
      simpa using this
    have := Int.le_of_dvd (by decide) hone
    omega
  have hlte : padicValInt p (γ₁ ^ b₁ - γ₂ ^ b₂) =
      padicValInt p (γ₁ ^ b₁' - γ₂ ^ b₂') + padicVal p g := by
    rw [hb₁_eq, hb₂_eq, pow_mul, pow_mul]
    exact lte_odd_prime_sub_int hp h3 hne_prim hg_pos hdvd_prim hndvd_γ₁
  -- Bound padicVal p g ≤ Nat.log p (max b₁ b₂) < T
  set B := max b₁ b₂
  set B' := max b₁' b₂'
  have hB'_le : B' ≤ B := max_le_max (hb₁_eq ▸ Nat.le_mul_of_pos_right b₁' hg_pos)
    (hb₂_eq ▸ Nat.le_mul_of_pos_right b₂' hg_pos)
  set T := max (Nat.log p B + 1) t₀
  have hT_ge_t0 : t₀ ≤ T := le_max_right _ _
  have hT_pos : 1 ≤ T := le_trans ht0_pos hT_ge_t0
  have hB_lt_pT : B < p ^ T := by
    calc B < p ^ (Nat.log p B + 1) := Nat.lt_pow_succ_log_self hp.1 B
      _ ≤ p ^ T := Nat.pow_le_pow_right hp0 (le_max_left _ _)
  have hB'_lt_pT : B' < p ^ T := lt_of_le_of_lt hB'_le hB_lt_pT
  have hvg_lt_T : padicVal p g < T := by
    have hg_le_B : g ≤ B := le_trans (hb₁_eq ▸ Nat.le_mul_of_pos_left g hb₁'_pos) (le_max_left _ _)
    have hpow_g : p ^ padicVal p g ≤ g := Nat.le_of_dvd hg_pos (pow_padicVal_dvd hp.1 g)
    have hlt : p ^ padicVal p g < p ^ T := lt_of_le_of_lt (hpow_g.trans hg_le_B) hB_lt_pT
    exact (Nat.pow_lt_pow_iff_right hp.1).mp hlt
  -- Now bound padicValInt p (γ₁^b₁' - γ₂^b₂')
  let J := cJ * T
  let L := cL * T
  let R1 := cR1 * T
  let R2 := cR2 * T
  by_cases hbig : max R1 R2 ≤ B'
  · -- Large-B' branch: run the p-adic interpolation determinant contradiction!
    have hside : (0 < b₁' ∧ R1 ≤ b₁') ∨ (0 < b₂' ∧ R2 ≤ b₂') := by
      rcases le_total b₁' b₂' with hle | hle
      · right
        have hB'eq : B' = b₂' := max_eq_right hle
        exact ⟨hb₂'_pos, (le_max_right R1 R2).trans (hB'eq ▸ hbig)⟩
      · left
        have hB'eq : B' = b₁' := max_eq_left hle
        exact ⟨hb₁'_pos, (le_max_left R1 R2).trans (hB'eq ▸ hbig)⟩
    have hJ1 : 1 ≤ J := Nat.mul_pos (by omega) hT_pos
    have hL1 : 1 ≤ L := Nat.mul_pos hcL hT_pos
    have hcard : (J - 1) * L < R1 * R2 := by
      have hJL_le : J * L ≤ R1 * R2 := by
        dsimp [J, L, R1, R2]
        have : cJ * T * (cL * T) = (cJ * cL) * (T * T) := by ring
        have : cR1 * T * (cR2 * T) = (cR1 * cR2) * (T * T) := by ring
        nlinarith [Nat.mul_le_mul_right (T * T) hgrid]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega : J - 1 < J) hL1) hJL_le
    -- Verify the pure-ℕ budget by raising to power d
    have hbudget : (J * L).factorial *
        ((R1 + L + R2) * B') ^ (L * J.choose 2) *
        (γ₁.natAbs ^ (R1 + L) * γ₂.natAbs ^ R2) ^ (J * L.choose 2) <
        p ^ (valExp p ((J * L).choose 2 - L * J.choose 2)) := by
      -- Bound 1: (J * L)! ≤ (J * L)^(J * L) ≤ p^(T * (J * L))
      have hN_le : J * L ≤ p ^ T := by
        have h := quad_le_pow_of_base (by omega : 4 ≤ p) ht0_pos ha_base T hT_ge_t0
        have heq : J * L = cJ * cL * T * T := by dsimp [J, L]; ring
        rwa [heq]
      have hfac_le : (J * L).factorial ≤ p ^ (T * (J * L)) := by
        calc (J * L).factorial ≤ (J * L) ^ (J * L) := Nat.factorial_le_pow (J * L)
          _ ≤ (p ^ T) ^ (J * L) := Nat.pow_le_pow_left hN_le _
          _ = p ^ (T * (J * L)) := (pow_mul _ _ _).symm
      -- Bound 2: R1 + L + R2 ≤ p^(T / q_b), so (R1 + L + R2) * B' < p^(T + T / q_b)
      have hR_le : R1 + L + R2 ≤ p ^ (T / q_b) := by
        have hm_ge : t₀ / q_b ≤ T / q_b := Nat.div_le_div_right hT_ge_t0
        have hlin := linear_le_pow_of_base hp.1 hb_base (T / q_b) hm_ge
        have hT_le : T ≤ q_b * (T / q_b + 1) := by
          have := Nat.div_add_mod T q_b
          have := Nat.mod_lt T (by omega : 0 < q_b)
          nlinarith
        have hSR : R1 + L + R2 = (cR1 + cL + cR2) * T := by dsimp [R1, L, R2]; ring
        rw [hSR]
        calc (cR1 + cL + cR2) * T
            ≤ (cR1 + cL + cR2) * (q_b * (T / q_b + 1)) := Nat.mul_le_mul_left _ hT_le
          _ = (cR1 + cL + cR2) * q_b * (T / q_b + 1) := by ring
          _ ≤ p ^ (T / q_b) := hlin
      have hX_lt : (R1 + L + R2) * B' < p ^ (T + T / q_b) := by
        have hR_pos : 0 < R1 + L + R2 := by dsimp [R1, L, R2]; omega
        calc (R1 + L + R2) * B'
            < (R1 + L + R2) * p ^ T := Nat.mul_lt_mul_of_pos_left hB'_lt_pT hR_pos
          _ ≤ p ^ (T / q_b) * p ^ T := Nat.mul_le_mul_right _ hR_le
          _ = p ^ (T + T / q_b) := by rw [← pow_add, add_comm]
      have hJ2_pos : 0 < L * J.choose 2 := by
        have hJ2 : 2 ≤ J := by
          dsimp [J]
          exact le_trans hcJ (Nat.le_mul_of_pos_right cJ hT_pos)
        have hc2 : 1 ≤ J.choose 2 := by
          rw [Nat.choose_two_right]
          have hpred : 1 ≤ J - 1 := by omega
          have : 2 ≤ J * (J - 1) := by nlinarith only [hJ2, hpred]
          exact Nat.div_pos this (by decide)
        exact Nat.mul_pos hL1 hc2
      -- Bound 3: raise to power d and compare exponents of p
      have hLHS_lt :
          ((J * L).factorial * ((R1 + L + R2) * B') ^ (L * J.choose 2) *
            (γ₁.natAbs ^ (R1 + L) * γ₂.natAbs ^ R2) ^ (J * L.choose 2)) ^ d <
          p ^ (d * (T * (J * L)) + d * ((T + T / q_b) * (L * J.choose 2)) +
            ((R1 + L) * h₁ + R2 * h₂) * (J * L.choose 2)) := by
        rw [mul_pow, mul_pow]
        have h1 : (J * L).factorial ^ d ≤ p ^ (d * (T * (J * L))) := by
          calc (J * L).factorial ^ d ≤ (p ^ (T * (J * L))) ^ d := Nat.pow_le_pow_left hfac_le d
            _ = p ^ (d * (T * (J * L))) := by rw [← pow_mul, mul_comm]
        have h2 : (((R1 + L + R2) * B') ^ (L * J.choose 2)) ^ d <
            p ^ (d * ((T + T / q_b) * (L * J.choose 2))) := by
          have hpow := Nat.pow_lt_pow_left hX_lt (Nat.ne_of_gt hJ2_pos)
          have hpowd := Nat.pow_lt_pow_left hpow (Nat.ne_of_gt hd)
          calc (((R1 + L + R2) * B') ^ (L * J.choose 2)) ^ d
              < ((p ^ (T + T / q_b)) ^ (L * J.choose 2)) ^ d := hpowd
            _ = p ^ (d * ((T + T / q_b) * (L * J.choose 2))) := by
                rw [← pow_mul, ← pow_mul]; congr 1; ring
        have h3p : ((γ₁.natAbs ^ (R1 + L) * γ₂.natAbs ^ R2) ^ (J * L.choose 2)) ^ d ≤
            p ^ (((R1 + L) * h₁ + R2 * h₂) * (J * L.choose 2)) := by
          have hbase_le : (γ₁.natAbs ^ (R1 + L) * γ₂.natAbs ^ R2) ^ d ≤
              p ^ ((R1 + L) * h₁ + R2 * h₂) := by
            rw [mul_pow]
            have ha1 : (γ₁.natAbs ^ (R1 + L)) ^ d ≤ p ^ ((R1 + L) * h₁) := by
              rw [← pow_mul, mul_comm (R1 + L) d, pow_mul]
              calc (γ₁.natAbs ^ d) ^ (R1 + L) ≤ (p ^ h₁) ^ (R1 + L) := Nat.pow_le_pow_left hh₁ _
                _ = p ^ ((R1 + L) * h₁) := by rw [← pow_mul, mul_comm]
            have ha2 : (γ₂.natAbs ^ R2) ^ d ≤ p ^ (R2 * h₂) := by
              rw [← pow_mul, mul_comm R2 d, pow_mul]
              calc (γ₂.natAbs ^ d) ^ R2 ≤ (p ^ h₂) ^ R2 := Nat.pow_le_pow_left hh₂ _
                _ = p ^ (R2 * h₂) := by rw [← pow_mul, mul_comm]
            calc (γ₁.natAbs ^ (R1 + L)) ^ d * (γ₂.natAbs ^ R2) ^ d
                ≤ p ^ ((R1 + L) * h₁) * p ^ (R2 * h₂) := Nat.mul_le_mul ha1 ha2
              _ = p ^ ((R1 + L) * h₁ + R2 * h₂) := (pow_add _ _ _).symm
          calc ((γ₁.natAbs ^ (R1 + L) * γ₂.natAbs ^ R2) ^ (J * L.choose 2)) ^ d
              = ((γ₁.natAbs ^ (R1 + L) * γ₂.natAbs ^ R2) ^ d) ^ (J * L.choose 2) := by
                rw [← pow_mul, ← pow_mul]; congr 1; ring
            _ ≤ (p ^ ((R1 + L) * h₁ + R2 * h₂)) ^ (J * L.choose 2) := Nat.pow_le_pow_left hbase_le _
            _ = p ^ (((R1 + L) * h₁ + R2 * h₂) * (J * L.choose 2)) := (pow_mul _ _ _).symm
        have h1_pos : 0 < (J * L).factorial ^ d := pow_pos (Nat.factorial_pos _) d
        have h3_pos : 0 < ((γ₁.natAbs ^ (R1 + L) * γ₂.natAbs ^ R2) ^ (J * L.choose 2)) ^ d := by
          have hγ₁0 : 0 < γ₁.natAbs := by omega
          have hγ₂0 : 0 < γ₂.natAbs := by omega
          exact pow_pos (pow_pos (Nat.mul_pos (pow_pos hγ₁0 _) (pow_pos hγ₂0 _)) _) _
        have h12 : (J * L).factorial ^ d * (((R1 + L + R2) * B') ^ (L * J.choose 2)) ^ d <
            p ^ (d * (T * (J * L))) * p ^ (d * ((T + T / q_b) * (L * J.choose 2))) :=
          lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h2 h1_pos) (Nat.mul_le_mul_right _ h1)
        have h123 := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h12 h3_pos)
          (Nat.mul_le_mul_left _ h3p)
        simpa only [pow_add] using h123
      -- Exponent inequality: LHS_exp ≤ d * valExp p ((J * L).choose 2 - L * J.choose 2)
      have hexp_le :
          d * (T * (J * L)) + d * ((T + T / q_b) * (L * J.choose 2)) +
            ((R1 + L) * h₁ + R2 * h₂) * (J * L.choose 2) ≤
          d * valExp p ((J * L).choose 2 - L * J.choose 2) := by
        suffices hs : 2 * (p - 1) * q_b *
            (d * (T * (J * L)) + d * ((T + T / q_b) * (L * J.choose 2)) +
              ((R1 + L) * h₁ + R2 * h₂) * (J * L.choose 2)) ≤
            2 * (p - 1) * q_b * (d * valExp p ((J * L).choose 2 - L * J.choose 2)) by
          have hpos_m : 0 < 2 * (p - 1) * q_b :=
            Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hqb
          exact Nat.le_of_mul_le_mul_left hs hpos_m
        have hve := valExp_mul_ge h3 ((J * L).choose 2 - L * J.choose 2)
        have hsub_id := choose_two_sub_identity J L hJ1 hL1
        have hRHS_ge : (p - 2) * q_b * d * (J * L * (J * L - J)) ≤
            2 * (p - 1) * q_b * (d * valExp p ((J * L).choose 2 - L * J.choose 2)) := by
          have h1 : (p - 2) * (2 * ((J * L).choose 2 - L * J.choose 2)) ≤
              (p - 1) * (2 * valExp p ((J * L).choose 2 - L * J.choose 2)) := by
            have hve2 := Nat.mul_le_mul_left 2 hve
            linarith only [hve2]
          rw [hsub_id] at h1
          have h2 := Nat.mul_le_mul_left (q_b * d) h1
          linarith only [h2]
        have hJ2_le : 2 * J.choose 2 ≤ J * J := by
          rw [Nat.choose_two_right]
          have h1 : 2 * (J * (J - 1) / 2) ≤ J * (J - 1) := Nat.mul_div_le _ 2
          have h2 : J * (J - 1) ≤ J * J := Nat.mul_le_mul_left J (Nat.sub_le J 1)
          exact h1.trans h2
        have hL2_le : 2 * L.choose 2 ≤ L * L := by
          rw [Nat.choose_two_right]
          have h1 : 2 * (L * (L - 1) / 2) ≤ L * (L - 1) := Nat.mul_div_le _ 2
          have h2 : L * (L - 1) ≤ L * L := Nat.mul_le_mul_left L (Nat.sub_le L 1)
          exact h1.trans h2
        have hTqb : q_b * (T + T / q_b) ≤ (q_b + 1) * T := by
          have h1 : q_b * (T / q_b) ≤ T := Nat.mul_div_le T q_b
          linarith only [h1]
        have hLHS_le :
            2 * (p - 1) * q_b *
              (d * (T * (J * L)) + d * ((T + T / q_b) * (L * J.choose 2)) +
                ((R1 + L) * h₁ + R2 * h₂) * (J * L.choose 2)) ≤
            (J * L) * (2 * (p - 1) * q_b * d * T +
              (p - 1) * d * (q_b + 1) * T * J +
              (p - 1) * q_b * ((R1 + L) * h₁ + R2 * h₂) * L) := by
          have ha : 2 * (p - 1) * q_b * (d * (T * (J * L))) =
              (J * L) * (2 * (p - 1) * q_b * d * T) := by ring
          have hb : 2 * (p - 1) * q_b * (d * ((T + T / q_b) * (L * J.choose 2))) ≤
              (J * L) * ((p - 1) * d * (q_b + 1) * T * J) := by
            have h1 : 2 * (L * J.choose 2) ≤ L * (J * J) := by
              calc 2 * (L * J.choose 2) = L * (2 * J.choose 2) := by ring
                _ ≤ L * (J * J) := Nat.mul_le_mul_left L hJ2_le
            have h2 := Nat.mul_le_mul hTqb h1
            have h3m := Nat.mul_le_mul_left ((p - 1) * d) h2
            calc 2 * (p - 1) * q_b * (d * ((T + T / q_b) * (L * J.choose 2)))
                = (p - 1) * d * (q_b * (T + T / q_b) * (2 * (L * J.choose 2))) := by ring
              _ ≤ (p - 1) * d * ((q_b + 1) * T * (L * (J * J))) := h3m
              _ = (J * L) * ((p - 1) * d * (q_b + 1) * T * J) := by ring
          have hc : 2 * (p - 1) * q_b * (((R1 + L) * h₁ + R2 * h₂) * (J * L.choose 2)) ≤
              (J * L) * ((p - 1) * q_b * ((R1 + L) * h₁ + R2 * h₂) * L) := by
            have h1 : 2 * (J * L.choose 2) ≤ J * (L * L) := by
              calc 2 * (J * L.choose 2) = J * (2 * L.choose 2) := by ring
                _ ≤ J * (L * L) := Nat.mul_le_mul_left J hL2_le
            have h2 := Nat.mul_le_mul_left ((p - 1) * q_b * ((R1 + L) * h₁ + R2 * h₂)) h1
            calc 2 * (p - 1) * q_b * (((R1 + L) * h₁ + R2 * h₂) * (J * L.choose 2))
                = (p - 1) * q_b * ((R1 + L) * h₁ + R2 * h₂) * (2 * (J * L.choose 2)) := by ring
              _ ≤ (p - 1) * q_b * ((R1 + L) * h₁ + R2 * h₂) * (J * (L * L)) := h2
              _ = (J * L) * ((p - 1) * q_b * ((R1 + L) * h₁ + R2 * h₂) * L) := by ring
          calc 2 * (p - 1) * q_b *
                (d * (T * (J * L)) + d * ((T + T / q_b) * (L * J.choose 2)) +
                  ((R1 + L) * h₁ + R2 * h₂) * (J * L.choose 2))
              = 2 * (p - 1) * q_b * (d * (T * (J * L))) +
                2 * (p - 1) * q_b * (d * ((T + T / q_b) * (L * J.choose 2))) +
                2 * (p - 1) * q_b * (((R1 + L) * h₁ + R2 * h₂) * (J * L.choose 2)) := by ring
            _ ≤ (J * L) * (2 * (p - 1) * q_b * d * T) +
                (J * L) * ((p - 1) * d * (q_b + 1) * T * J) +
                (J * L) * ((p - 1) * q_b * ((R1 + L) * h₁ + R2 * h₂) * L) :=
                Nat.add_le_add (Nat.add_le_add ha.le hb) hc
            _ = (J * L) * (2 * (p - 1) * q_b * d * T +
                (p - 1) * d * (q_b + 1) * T * J +
                (p - 1) * q_b * ((R1 + L) * h₁ + R2 * h₂) * L) := by ring
        -- Now prove the factored inner inequality using hpoly and t₀ ≤ T!
        have hinner :
            2 * (p - 1) * q_b * d * T +
              (p - 1) * d * (q_b + 1) * T * J +
              (p - 1) * q_b * ((R1 + L) * h₁ + R2 * h₂) * L ≤
            (p - 2) * q_b * d * (J * L - J) := by
          have hJ_le_JL : J ≤ J * L := Nat.le_mul_of_pos_right J hL1
          have hsub : (p - 2) * q_b * d * (J * L - J) + (p - 2) * q_b * d * J =
              (p - 2) * q_b * d * (J * L) := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hJ_le_JL]
          suffices hsum_in :
              (2 * (p - 1) * q_b * d + (p - 2) * q_b * d * cJ) * T +
                ((p - 1) * d * (q_b + 1) * cJ +
                  (p - 1) * q_b * ((cR1 + cL) * h₁ + cR2 * h₂) * cL) * (T * T) ≤
              (p - 2) * q_b * d * cJ * cL * (T * T) by
            have hL_eq : 2 * (p - 1) * q_b * d * T +
                (p - 1) * d * (q_b + 1) * T * J +
                (p - 1) * q_b * ((R1 + L) * h₁ + R2 * h₂) * L + (p - 2) * q_b * d * J =
                (2 * (p - 1) * q_b * d + (p - 2) * q_b * d * cJ) * T +
                  ((p - 1) * d * (q_b + 1) * cJ +
                    (p - 1) * q_b * ((cR1 + cL) * h₁ + cR2 * h₂) * cL) * (T * T) := by
              dsimp [J, L, R1, R2]; ring
            have hR_eq : (p - 2) * q_b * d * (J * L) = (p - 2) * q_b * d * cJ * cL * (T * T) := by
              dsimp [J, L]; ring
            omega
          set A1 := 2 * (p - 1) * q_b * d + (p - 2) * q_b * d * cJ
          set A2 := (p - 1) * d * (q_b + 1) * cJ +
            (p - 1) * q_b * ((cR1 + cL) * h₁ + cR2 * h₂) * cL
          set B2 := (p - 2) * q_b * d * cJ * cL
          have hA2_le_B2 : A2 ≤ B2 := by
            have h1 : A2 * t₀ ≤ B2 * t₀ := by linarith only [hpoly]
            exact Nat.le_of_mul_le_mul_right h1 ht0_pos
          have hgap : A1 ≤ (B2 - A2) * t₀ := by
            have h1 : A2 * t₀ + (B2 - A2) * t₀ = B2 * t₀ := by
              rw [← Nat.add_mul, Nat.add_sub_of_le hA2_le_B2]
            omega
          have hgapT : A1 * T ≤ (B2 - A2) * (T * T) := by
            calc A1 * T ≤ ((B2 - A2) * t₀) * T := Nat.mul_le_mul_right T hgap
              _ ≤ ((B2 - A2) * T) * T := Nat.mul_le_mul_right T (Nat.mul_le_mul_left _ hT_ge_t0)
              _ = (B2 - A2) * (T * T) := by ring
          have hsplit2 : A2 * (T * T) + (B2 - A2) * (T * T) = B2 * (T * T) := by
            rw [← Nat.add_mul, Nat.add_sub_of_le hA2_le_B2]
          omega
        have hmid : (J * L) * (2 * (p - 1) * q_b * d * T +
              (p - 1) * d * (q_b + 1) * T * J +
              (p - 1) * q_b * ((R1 + L) * h₁ + R2 * h₂) * L) ≤
            (p - 2) * q_b * d * (J * L * (J * L - J)) := by
          have h1 := Nat.mul_le_mul_left (J * L) hinner
          calc (J * L) * (2 * (p - 1) * q_b * d * T +
                (p - 1) * d * (q_b + 1) * T * J +
                (p - 1) * q_b * ((R1 + L) * h₁ + R2 * h₂) * L)
              ≤ (J * L) * ((p - 2) * q_b * d * (J * L - J)) := h1
            _ = (p - 2) * q_b * d * (J * L * (J * L - J)) := by ring
        exact hLHS_le.trans (hmid.trans hRHS_ge)
      have hpow_lt :
          ((J * L).factorial * ((R1 + L + R2) * B') ^ (L * J.choose 2) *
            (γ₁.natAbs ^ (R1 + L) * γ₂.natAbs ^ R2) ^ (J * L.choose 2)) ^ d <
          (p ^ valExp p ((J * L).choose 2 - L * J.choose 2)) ^ d := by
        rw [← pow_mul, mul_comm _ d]
        exact lt_of_lt_of_le hLHS_lt (Nat.pow_le_pow_right hp0 hexp_le)
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (Nat.pow_le_pow_left hge d) hpow_lt
    -- Conclude ¬ p^(valExp p (J * L)) ∣ γ₁^b₁' - γ₂^b₂'
    have hndvd := padic_two_log_grid_contradiction hp h3 hγ₁ (by omega) hγ₁_mod hγ₂_mod
      hJ1 hL1 hcard hcop hside hbudget
    have hvp_lt : padicValInt p (γ₁ ^ b₁' - γ₂ ^ b₂') < valExp p (J * L) := by
      by_contra hge
      push Not at hge
      exact hndvd (dvd_trans (pow_dvd_pow (p : ℤ) hge) (pow_padicValInt_dvd hp.1 _))
    have hve_le : valExp p (J * L) ≤ valExp p (cJ * cL) * T * T := by
      have heq : J * L = cJ * cL * T * T := by dsimp [J, L]; ring
      rw [heq]
      exact valExp_mul_sq_le h3
    rw [hlte]
    have hT2 : T ≤ T * T := Nat.le_mul_of_pos_left T hT_pos
    have hsq_eq : (valExp p (cJ * cL) + 1) * T ^ 2 = valExp p (cJ * cL) * T * T + T * T := by ring
    omega
  · -- Small-B' branch: B' < max R1 R2 = max cR1 cR2 * T, trivial bound closes immediately!
    push Not at hbig
    have hdiff_ne : γ₁ ^ b₁' - γ₂ ^ b₂' ≠ 0 := sub_ne_zero.mpr hne_prim
    have hpow_le : p ^ padicValInt p (γ₁ ^ b₁' - γ₂ ^ b₂') ≤ (γ₁ ^ b₁' - γ₂ ^ b₂').natAbs := by
      have hdvd := pow_padicValInt_dvd hp.1 (γ₁ ^ b₁' - γ₂ ^ b₂')
      have hnat := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa only [Int.natAbs_pow, Int.natAbs_natCast] using
        Nat.le_of_dvd (Int.natAbs_pos.mpr hdiff_ne) hnat
    have hpos₁ : (0 : ℤ) < γ₁ ^ b₁' := pow_pos (by omega) b₁'
    have hpos₂ : (0 : ℤ) < γ₂ ^ b₂' := pow_pos (by omega) b₂'
    have habs_lt : (γ₁ ^ b₁' - γ₂ ^ b₂').natAbs < max (γ₁.natAbs ^ b₁') (γ₂.natAbs ^ b₂') := by
      have h1 : (γ₁ ^ b₁').natAbs = γ₁.natAbs ^ b₁' := Int.natAbs_pow _ _
      have h2 : (γ₂ ^ b₂').natAbs = γ₂.natAbs ^ b₂' := Int.natAbs_pow _ _
      omega
    have hpowd_lt : p ^ (d * padicValInt p (γ₁ ^ b₁' - γ₂ ^ b₂')) < p ^ (B' * max h₁ h₂) := by
      have hmax_le : (max (γ₁.natAbs ^ b₁') (γ₂.natAbs ^ b₂')) ^ d ≤ p ^ (B' * max h₁ h₂) := by
        rcases le_total (γ₁.natAbs ^ b₁') (γ₂.natAbs ^ b₂') with hle | hle
        · rw [max_eq_right hle, ← pow_mul, mul_comm b₂' d, pow_mul]
          calc (γ₂.natAbs ^ d) ^ b₂' ≤ (p ^ h₂) ^ b₂' := Nat.pow_le_pow_left hh₂ _
            _ = p ^ (b₂' * h₂) := by rw [← pow_mul, mul_comm]
            _ ≤ p ^ (B' * max h₁ h₂) := Nat.pow_le_pow_right hp0
                (Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _))
        · rw [max_eq_left hle, ← pow_mul, mul_comm b₁' d, pow_mul]
          calc (γ₁.natAbs ^ d) ^ b₁' ≤ (p ^ h₁) ^ b₁' := Nat.pow_le_pow_left hh₁ _
            _ = p ^ (b₁' * h₁) := by rw [← pow_mul, mul_comm]
            _ ≤ p ^ (B' * max h₁ h₂) := Nat.pow_le_pow_right hp0
                (Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _))
      calc p ^ (d * padicValInt p (γ₁ ^ b₁' - γ₂ ^ b₂'))
          = (p ^ padicValInt p (γ₁ ^ b₁' - γ₂ ^ b₂')) ^ d := by rw [← pow_mul, mul_comm]
        _ < (max (γ₁.natAbs ^ b₁') (γ₂.natAbs ^ b₂')) ^ d :=
            Nat.pow_lt_pow_left (lt_of_le_of_lt hpow_le habs_lt) (Nat.ne_of_gt hd)
        _ ≤ p ^ (B' * max h₁ h₂) := hmax_le
    have hdv_lt : d * padicValInt p (γ₁ ^ b₁' - γ₂ ^ b₂') < B' * max h₁ h₂ :=
      (Nat.pow_lt_pow_iff_right hp.1).mp hpowd_lt
    have hB'_bound : B' < max cR1 cR2 * T := by
      have : max R1 R2 = max cR1 cR2 * T := by
        dsimp [R1, R2]
        rcases le_total cR1 cR2 with h | h
        · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_right T h)]
        · rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_right T h)]
      omega
    have hsum_le : d * (padicValInt p (γ₁ ^ b₁' - γ₂ ^ b₂') + padicVal p g) ≤
        d * ((valExp p (cJ * cL) + 1) * T ^ 2) := by
      have h1 : B' * max h₁ h₂ ≤ max cR1 cR2 * max h₁ h₂ * T := by
        have h1a := Nat.mul_le_mul_right (max h₁ h₂) (Nat.le_of_lt hB'_bound)
        calc B' * max h₁ h₂ ≤ max cR1 cR2 * T * max h₁ h₂ := h1a
          _ = max cR1 cR2 * max h₁ h₂ * T := by ring
      have h2 : d * padicVal p g ≤ d * T := Nat.mul_le_mul_left d (Nat.le_of_lt hvg_lt_T)
      have h3m : (max cR1 cR2 * max h₁ h₂ + d) * T ≤
          d * (valExp p (cJ * cL) + 1) * t₀ * T := Nat.mul_le_mul_right T hsmall
      have h4m : d * (valExp p (cJ * cL) + 1) * t₀ * T ≤
          d * ((valExp p (cJ * cL) + 1) * T ^ 2) := by
        have ht : t₀ * T ≤ T ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right T hT_ge_t0
        have hm := Nat.mul_le_mul_left (d * (valExp p (cJ * cL) + 1)) ht
        calc d * (valExp p (cJ * cL) + 1) * t₀ * T
            = d * (valExp p (cJ * cL) + 1) * (t₀ * T) := by ring
          _ ≤ d * (valExp p (cJ * cL) + 1) * T ^ 2 := hm
          _ = d * ((valExp p (cJ * cL) + 1) * T ^ 2) := by ring
      calc d * (padicValInt p (γ₁ ^ b₁' - γ₂ ^ b₂') + padicVal p g)
          = d * padicValInt p (γ₁ ^ b₁' - γ₂ ^ b₂') + d * padicVal p g := by ring
        _ ≤ max cR1 cR2 * max h₁ h₂ * T + d * T := Nat.add_le_add ((Nat.le_of_lt hdv_lt).trans h1) h2
        _ = (max cR1 cR2 * max h₁ h₂ + d) * T := by ring
        _ ≤ d * (valExp p (cJ * cL) + 1) * t₀ * T := h3m
        _ ≤ d * ((valExp p (cJ * cL) + 1) * T ^ 2) := h4m
    rw [hlte]
    exact Nat.le_of_mul_le_mul_left hsum_le hd

/-! ### Section 4.2: General Principal Units, General Bases, and All Odd Primes `p ≥ 5` -/

private lemma fermat_pow_pred_dvd {p : ℕ} (hp : IsPrime p) {a : ℤ} (ha : ¬ (p ∣ a.natAbs)) :
    (p : ℤ) ∣ a ^ (p - 1) - 1 := by
  have : Fact (Nat.Prime p) := ⟨isPrime_to_natPrime hp⟩
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h0
    have hd : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0
    exact ha (Int.ofNat_dvd_left.mp hd)
  have h1 : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
  have h0 : ((a ^ (p - 1) - 1 : ℤ) : ZMod p) = 0 := by
    push_cast
    exact sub_eq_zero.mpr h1
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0

private lemma padicValInt_le_pow_lift {p g₁ g₂ m₁ m₂ b₁ b₂ : ℕ} {α₁ α₂ : ℤ}
    (hp : IsPrime p) (hα₁ : 1 ≤ α₁) (hα₂ : 1 ≤ α₂)
    (hg : 1 ≤ g₁ * m₁) (heq_g : g₁ * m₁ = g₂ * m₂) :
    padicValInt p (α₁ ^ b₁ - α₂ ^ b₂) ≤
      padicValInt p ((α₁ ^ g₁) ^ (m₁ * b₁) - (α₂ ^ g₂) ^ (m₂ * b₂)) := by
  by_cases h0 : α₁ ^ b₁ - α₂ ^ b₂ = 0
  · rw [h0, padicValInt_zero]; exact Nat.zero_le _
  set g := g₁ * m₁
  have hne : α₁ ^ b₁ ≠ α₂ ^ b₂ := sub_ne_zero.mp h0
  have hne_g : (α₁ ^ b₁) ^ g ≠ (α₂ ^ b₂) ^ g := by
    intro heq
    have hnn₁ : (0 : ℤ) ≤ α₁ ^ b₁ := pow_nonneg (by omega) _
    have hnn₂ : (0 : ℤ) ≤ α₂ ^ b₂ := pow_nonneg (by omega) _
    rcases lt_trichotomy (α₁ ^ b₁) (α₂ ^ b₂) with hlt | he | hgt
    · exact (pow_lt_pow_left₀ hlt hnn₁ (by omega : g ≠ 0)).ne heq
    · exact hne he
    · exact (pow_lt_pow_left₀ hgt hnn₂ (by omega : g ≠ 0)).ne heq.symm
  have hrew : (α₁ ^ g₁) ^ (m₁ * b₁) - (α₂ ^ g₂) ^ (m₂ * b₂) =
      (α₁ ^ b₁) ^ g - (α₂ ^ b₂) ^ g := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    have h1 : g₁ * (m₁ * b₁) = b₁ * g := by dsimp [g]; ring
    have h2 : g₂ * (m₂ * b₂) = b₂ * g := by rw [heq_g]; ring
    rw [h1, h2]
  rw [hrew]
  have hdvd : (p : ℤ) ^ padicValInt p (α₁ ^ b₁ - α₂ ^ b₂) ∣ (α₁ ^ b₁) ^ g - (α₂ ^ b₂) ^ g :=
    dvd_trans (pow_padicValInt_dvd hp.1 _) (sub_dvd_pow_sub_pow (α₁ ^ b₁) (α₂ ^ b₂) g)
  exact (padicValInt_dvd_iff hp.1 (sub_ne_zero.mpr hne_g)).mp hdvd

private lemma natLog_mul_le {p m B : ℕ} (hp : 2 ≤ p) (hm : m < p) :
    Nat.log p (m * B) ≤ Nat.log p B + 1 := by
  by_cases hB : B = 0
  · simp [hB]
  by_cases hm0 : m = 0
  · simp [hm0]
  have hlt : m * B < p ^ (Nat.log p B + 2) := by
    have h1 : B < p ^ (Nat.log p B + 1) := Nat.lt_pow_succ_log_self hp B
    have hp0 : 0 < p := by omega
    calc m * B ≤ m * p ^ (Nat.log p B + 1) := Nat.mul_le_mul_left m h1.le
      _ < p * p ^ (Nat.log p B + 1) := Nat.mul_lt_mul_of_pos_right hm (pow_pos hp0 _)
      _ = p ^ (Nat.log p B + 2) := (pow_succ' p (Nat.log p B + 1)).symm
  have hlt_log := Nat.log_lt_of_lt_pow (Nat.mul_ne_zero hm0 hB) hlt
  omega

private lemma quad_aux_pow_five (L : ℕ) :
    24 * (2 * L + 9) ≤ 5 ^ (L + 4) ∧
    (2 * L + 9) ^ 2 + 2 * (2 * L + 9) + 1 ≤ 5 ^ (L + 6) := by
  induction L with
  | zero => decide
  | succ k ih =>
    constructor
    · have h1 : 24 * (2 * (k + 1) + 9) ≤ 5 * (24 * (2 * k + 9)) := by omega
      calc 24 * (2 * (k + 1) + 9) ≤ 5 * (24 * (2 * k + 9)) := h1
        _ ≤ 5 * 5 ^ (k + 4) := Nat.mul_le_mul_left 5 ih.1
        _ = 5 ^ (k + 1 + 4) := by rw [← pow_succ']
    · have h1 : (2 * (k + 1) + 9) ^ 2 + 2 * (2 * (k + 1) + 9) + 1 ≤
          5 * ((2 * k + 9) ^ 2 + 2 * (2 * k + 9) + 1) := by nlinarith only
      calc (2 * (k + 1) + 9) ^ 2 + 2 * (2 * (k + 1) + 9) + 1
          ≤ 5 * ((2 * k + 9) ^ 2 + 2 * (2 * k + 9) + 1) := h1
        _ ≤ 5 * 5 ^ (k + 6) := Nat.mul_le_mul_left 5 ih.2
        _ = 5 ^ (k + 1 + 6) := by rw [← pow_succ']

/-- **Theorem 4.2 (`padic_baker_principal_units_general`):** Unconditional effective `p`-adic
Baker bound for ARBITRARY principal units `γ₁, γ₂ ≥ 2` (`γ₁ ≡ γ₂ ≡ 1 (mod p)`) with height bound
`γ₁, γ₂ ≤ p^H` (`H ≥ 1`) at EVERY prime `p ≥ 5` and ALL `b₁, b₂ ≥ 1`. -/
theorem padic_baker_principal_units_general
    {p H : ℕ} {γ₁ γ₂ : ℤ}
    (hp : IsPrime p) (h5 : 5 ≤ p)
    (hγ₁ : 2 ≤ γ₁) (hγ₂ : 2 ≤ γ₂)
    (hγ₁_mod : (p : ℤ) ∣ γ₁ - 1) (hγ₂_mod : (p : ℤ) ∣ γ₂ - 1)
    (hH_pos : 1 ≤ H)
    (hh₁ : γ₁.natAbs ≤ p ^ H) (hh₂ : γ₂.natAbs ≤ p ^ H)
    (b₁ b₂ : ℕ) (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) :
    padicValInt p (γ₁ ^ b₁ - γ₂ ^ b₂) ≤
      (valExp p (576 * H ^ 2) + 1) *
        (max (Nat.log p (max b₁ b₂) + 1) (8 * Nat.log p H + 36)) ^ 2 := by
  have h3 : 3 ≤ p := by omega
  set L := Nat.log p H
  set m₀ := 2 * L + 9
  set t₀ := 4 * m₀
  have ht0_eq : t₀ = 8 * L + 36 := by dsimp [t₀, m₀]; ring
  have hdiv : t₀ / 4 = m₀ := by dsimp [t₀]; omega
  have hH_lt : H < p ^ (L + 1) := Nat.lt_pow_succ_log_self hp.1 H
  have haux := quad_aux_pow_five L
  have hb_base : (24 * H + 4 + 24 * H) * 4 * (t₀ / 4 + 1) ≤ p ^ (t₀ / 4) := by
    rw [hdiv]
    have hSR : 24 * H + 4 + 24 * H ≤ 52 * H := by omega
    have hm1 : 52 * 4 * (m₀ + 1) ≤ 25 * (24 * (2 * L + 9)) := by dsimp [m₀]; omega
    have hL6 : 25 * (24 * (2 * L + 9)) ≤ 5 ^ (L + 6) := by
      have h25 : 25 = 5 ^ 2 := by decide
      calc 25 * (24 * (2 * L + 9)) ≤ 5 ^ 2 * 5 ^ (L + 4) := Nat.mul_le_mul_left 25 haux.1
        _ = 5 ^ (L + 6) := by rw [← pow_add]; congr 1; omega
    have hpow5 : 5 ^ (L + 6) ≤ p ^ (L + 6) := Nat.pow_le_pow_left h5 _
    have hpow_split : p ^ (L + 1) * p ^ (L + 6) ≤ p ^ m₀ := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by dsimp [m₀]; omega)
    calc (24 * H + 4 + 24 * H) * 4 * (m₀ + 1)
        ≤ 52 * H * 4 * (m₀ + 1) := by
          have := Nat.mul_le_mul_right (4 * (m₀ + 1)) hSR
          linarith only [this]
      _ = H * (52 * 4 * (m₀ + 1)) := by ring
      _ ≤ p ^ (L + 1) * p ^ (L + 6) := Nat.mul_le_mul hH_lt.le ((hm1.trans hL6).trans hpow5)
      _ ≤ p ^ m₀ := hpow_split
  have ha_base : (144 * H * H) * 4 * t₀ * t₀ ≤ p ^ t₀ := by
    have h1 : H * H ≤ p ^ (2 * L + 2) := by
      calc H * H ≤ p ^ (L + 1) * p ^ (L + 1) := Nat.mul_le_mul hH_lt.le hH_lt.le
        _ = p ^ (2 * L + 2) := by rw [← pow_add]; congr 1; omega
    have h2 : 576 * t₀ * t₀ ≤ p ^ (L + 13) := by
      have htsq : t₀ * t₀ ≤ 25 * (2 * L + 9) ^ 2 := by dsimp [t₀, m₀]; nlinarith only
      have hc : 576 * 25 ≤ 5 ^ 7 := by decide
      have hq : (2 * L + 9) ^ 2 ≤ 5 ^ (L + 6) := by linarith only [haux.2]
      calc 576 * t₀ * t₀ = 576 * (t₀ * t₀) := by ring
        _ ≤ 576 * (25 * (2 * L + 9) ^ 2) := Nat.mul_le_mul_left 576 htsq
        _ = (576 * 25) * (2 * L + 9) ^ 2 := by ring
        _ ≤ 5 ^ 7 * 5 ^ (L + 6) := Nat.mul_le_mul hc hq
        _ = 5 ^ (L + 13) := by rw [← pow_add]; congr 1; omega
        _ ≤ p ^ (L + 13) := Nat.pow_le_pow_left h5 _
    have h3p : p ^ (2 * L + 2) * p ^ (L + 13) ≤ p ^ t₀ := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by dsimp [t₀, m₀]; omega)
    calc (144 * H * H) * 4 * t₀ * t₀ = (H * H) * (576 * t₀ * t₀) := by ring
      _ ≤ p ^ (2 * L + 2) * p ^ (L + 13) := Nat.mul_le_mul h1 h2
      _ ≤ p ^ t₀ := h3p
  have hpoly :
      2 * (p - 1) * 4 * 1 + (p - 2) * 4 * 1 * (144 * H * H) +
        ((p - 1) * 1 * (4 + 1) * (144 * H * H) +
          (p - 1) * 4 * ((24 * H + 4) * H + 24 * H * H) * 4) * t₀ ≤
        (p - 2) * 4 * 1 * (144 * H * H) * 4 * t₀ := by
    have hp4 : 3 * (p - 1) ≤ 4 * (p - 2) := by omega
    have hHH : 1 ≤ H * H := Nat.mul_pos hH_pos hH_pos
    have hHle : H ≤ H * H := Nat.le_mul_of_pos_right H hH_pos
    have ht36 : 36 ≤ t₀ := by dsimp [t₀, m₀]; omega
    have hLHS_t2 : (p - 1) * 1 * (4 + 1) * (144 * H * H) +
        (p - 1) * 4 * ((24 * H + 4) * H + 24 * H * H) * 4 ≤
        1552 * (p - 1) * (H * H) := by
      have := Nat.mul_le_mul_left (64 * (p - 1)) hHle
      linarith only [this]
    have hRHS_t2 : 1728 * (p - 1) * (H * H) ≤ (p - 2) * 4 * 1 * (144 * H * H) * 4 := by
      have := Nat.mul_le_mul_right (576 * (H * H)) hp4
      linarith only [this]
    have hLHS_t1 : 2 * (p - 1) * 4 * 1 + (p - 2) * 4 * 1 * (144 * H * H) ≤
        584 * (p - 1) * (H * H) := by
      have hpa : p - 2 ≤ p - 1 := by omega
      have h1a := Nat.mul_le_mul_right (576 * (H * H)) hpa
      have h1b := Nat.mul_le_mul_left (8 * (p - 1)) hHH
      linarith only [h1a, h1b]
    have hgap : 584 * (p - 1) * (H * H) ≤ 176 * (p - 1) * (H * H) * t₀ := by
      have : 584 ≤ 176 * t₀ := by omega
      have := Nat.mul_le_mul_left ((p - 1) * (H * H)) this
      linarith only [this]
    have h1 := Nat.mul_le_mul_right t₀ hLHS_t2
    have h2 := Nat.mul_le_mul_right t₀ hRHS_t2
    linarith only [hLHS_t1, hgap, h1, h2]
  have hsmall : max (24 * H) (24 * H) * max H H + 1 ≤
      1 * (valExp p (144 * H * H * 4) + 1) * t₀ := by
    have hve : 432 * (H * H) ≤ valExp p (144 * H * H * 4) := by
      have h1 := valExp_mul_ge h3 (144 * H * H * 4)
      have hp4 : 3 * (p - 1) ≤ 4 * (p - 2) := by omega
      have h2 : 3 * (p - 1) * (144 * H * H) ≤ (p - 2) * (144 * H * H * 4) := by
        have := Nat.mul_le_mul_right (144 * H * H) hp4
        linarith only [this]
      have h3m : (p - 1) * (432 * (H * H)) ≤ (p - 1) * valExp p (144 * H * H * 4) := by
        linarith only [h1, h2]
      exact Nat.le_of_mul_le_mul_left h3m (by omega)
    have ht1 : 1 ≤ t₀ := by dsimp [t₀, m₀]; omega
    simp only [max_self, one_mul]
    have h432 : 24 * H * H + 1 ≤ (432 * (H * H) + 1) * t₀ := by
      have h1 : 24 * H * H + 1 ≤ 432 * (H * H) + 1 := by nlinarith only
      have h2 := Nat.mul_le_mul_left (432 * (H * H) + 1) ht1
      linarith only [h1, h2]
    have hmul := Nat.mul_le_mul_right t₀ (Nat.add_le_add_right hve 1)
    exact h432.trans hmul
  have hmain := padic_baker_of_admissible_profile (d := 1) (h₁ := H) (h₂ := H)
    (cL := 4) (cJ := 144 * H * H) (cR1 := 24 * H) (cR2 := 24 * H) (q_b := 4) (t₀ := t₀)
    hp h5 hγ₁ hγ₂ hγ₁_mod hγ₂_mod (by decide) (by decide) (by nlinarith only [hH_pos])
    (by decide) (by dsimp [t₀, m₀]; omega) (by ring_nf; exact le_rfl)
    (by simpa using hh₁) (by simpa using hh₂) hb_base ha_base hpoly hsmall b₁ b₂ hb₁ hb₂
  simpa only [ht0_eq, show 144 * H * H * 4 = 576 * H ^ 2 by ring] using hmain

/-- **Theorem 4.3 (`padic_baker_general_bases`):** Unconditional effective `p`-adic linear-form
bound for ARBITRARY integer bases `α₁, α₂ ≥ 2` coprime to ANY odd prime `p ≥ 5` and ALL `b₁, b₂ ≥ 1`:
via Fermat's Little Theorem `α_i^(p-1) ≡ 1 (mod p)` and `H = (p - 1) * (Nat.log p (max α₁ α₂) + 1)`. -/
theorem padic_baker_general_bases
    {p : ℕ} {α₁ α₂ : ℤ}
    (hp : IsPrime p) (h5 : 5 ≤ p)
    (hα₁ : 2 ≤ α₁) (hα₂ : 2 ≤ α₂)
    (hp₁ : ¬ (p ∣ α₁.natAbs)) (hp₂ : ¬ (p ∣ α₂.natAbs))
    (b₁ b₂ : ℕ) (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) :
    let H := (p - 1) * (Nat.log p (max α₁.natAbs α₂.natAbs) + 1)
    padicValInt p (α₁ ^ b₁ - α₂ ^ b₂) ≤
      (valExp p (576 * H ^ 2) + 1) *
        (max (Nat.log p (max b₁ b₂) + 1) (8 * Nat.log p H + 36)) ^ 2 := by
  intro H
  have hlift := padicValInt_le_pow_lift (α₁ := α₁) (α₂ := α₂) (g₁ := p - 1) (g₂ := p - 1)
    (m₁ := 1) (m₂ := 1) (b₁ := b₁) (b₂ := b₂) hp (by omega) (by omega) (by omega) rfl
  simp only [one_mul] at hlift
  have hγ₁ : 2 ≤ α₁ ^ (p - 1) := by
    calc (2 : ℤ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ α₁ ^ 1 := pow_le_pow_left₀ (by decide) hα₁ 1
      _ ≤ α₁ ^ (p - 1) := pow_le_pow_right₀ (by omega) (by omega)
  have hγ₂ : 2 ≤ α₂ ^ (p - 1) := by
    calc (2 : ℤ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ α₂ ^ 1 := pow_le_pow_left₀ (by decide) hα₂ 1
      _ ≤ α₂ ^ (p - 1) := pow_le_pow_right₀ (by omega) (by omega)
  have hγ₁_mod : (p : ℤ) ∣ α₁ ^ (p - 1) - 1 := fermat_pow_pred_dvd hp hp₁
  have hγ₂_mod : (p : ℤ) ∣ α₂ ^ (p - 1) - 1 := fermat_pow_pred_dvd hp hp₂
  have hH_pos : 1 ≤ H := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have hlt_max : max α₁.natAbs α₂.natAbs < p ^ (Nat.log p (max α₁.natAbs α₂.natAbs) + 1) :=
    Nat.lt_pow_succ_log_self hp.1 _
  have hh₁ : (α₁ ^ (p - 1)).natAbs ≤ p ^ H := by
    rw [Int.natAbs_pow]
    calc α₁.natAbs ^ (p - 1)
        ≤ (p ^ (Nat.log p (max α₁.natAbs α₂.natAbs) + 1)) ^ (p - 1) :=
          Nat.pow_le_pow_left ((le_max_left _ _).trans hlt_max.le) _
      _ = p ^ H := by rw [← pow_mul, mul_comm]
  have hh₂ : (α₂ ^ (p - 1)).natAbs ≤ p ^ H := by
    rw [Int.natAbs_pow]
    calc α₂.natAbs ^ (p - 1)
        ≤ (p ^ (Nat.log p (max α₁.natAbs α₂.natAbs) + 1)) ^ (p - 1) :=
          Nat.pow_le_pow_left ((le_max_right _ _).trans hlt_max.le) _
      _ = p ^ H := by rw [← pow_mul, mul_comm]
  exact hlift.trans (padic_baker_principal_units_general hp h5 hγ₁ hγ₂ hγ₁_mod hγ₂_mod
    hH_pos hh₁ hh₂ b₁ b₂ hb₁ hb₂)

/-- **Theorem 4.4 (`padic_baker_two_three_all_primes`):** Universal unconditional effective `p`-adic
Baker bound on `v_p(2^S - 3^K)` for EVERY odd prime `p ≥ 5` and ALL `S, K ≥ 1`:
`padicValInt p ((2 : ℤ)^S - (3 : ℤ)^K) ≤ (192 * (p - 2) * (p - 1) + 1) * (max (Nat.log p (max S K) + 1) 24)^2`. -/
theorem padic_baker_two_three_all_primes {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p)
    (S K : ℕ) (hS : 1 ≤ S) (hK : 1 ≤ K) :
    padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K) ≤
      (192 * (p - 2) * (p - 1) + 1) * (max (Nat.log p (max S K) + 1) 24) ^ 2 := by
  have h3 : 3 ≤ p := by omega
  have hlift := padicValInt_le_pow_lift (g₁ := p - 1) (g₂ := p - 1) (m₁ := 1) (m₂ := 1)
    (b₁ := S) (b₂ := K) hp (by decide : (1 : ℤ) ≤ 2) (by decide : (1 : ℤ) ≤ 3) (by omega) rfl
  simp only [one_mul] at hlift
  have hp2 : ¬ (p ∣ (2 : ℤ).natAbs) := by
    intro hd; have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
  have hp3 : ¬ (p ∣ (3 : ℤ).natAbs) := by
    intro hd; have := Nat.le_of_dvd (by decide : 0 < 3) hd; omega
  have hγ₁ : (2 : ℤ) ≤ (2 : ℤ) ^ (p - 1) := by
    calc (2 : ℤ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (p - 1) := pow_le_pow_right₀ (by decide) (by omega)
  have hγ₂ : (2 : ℤ) ≤ (3 : ℤ) ^ (p - 1) := by
    calc (2 : ℤ) ≤ 3 := by decide
      _ = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ (p - 1) := pow_le_pow_right₀ (by decide) (by omega)
  have hγ₁_mod : (p : ℤ) ∣ (2 : ℤ) ^ (p - 1) - 1 := fermat_pow_pred_dvd hp hp2
  have hγ₂_mod : (p : ℤ) ∣ (3 : ℤ) ^ (p - 1) - 1 := fermat_pow_pred_dvd hp hp3
  have hh₁ : ((2 : ℤ) ^ (p - 1)).natAbs ^ 4 ≤ p ^ (2 * (p - 1)) := by
    rw [Int.natAbs_pow, ← pow_mul, mul_comm (p - 1) 4, pow_mul]
    have h16 : (2 : ℤ).natAbs ^ 4 ≤ p ^ 2 := by
      calc (2 : ℤ).natAbs ^ 4 = 16 := by decide
        _ ≤ 5 ^ 2 := by decide
        _ ≤ p ^ 2 := Nat.pow_le_pow_left h5 2
    calc ((2 : ℤ).natAbs ^ 4) ^ (p - 1) ≤ (p ^ 2) ^ (p - 1) := Nat.pow_le_pow_left h16 (p - 1)
      _ = p ^ (2 * (p - 1)) := (pow_mul p 2 (p - 1)).symm
  have hh₂ : ((3 : ℤ) ^ (p - 1)).natAbs ^ 4 ≤ p ^ (3 * (p - 1)) := by
    rw [Int.natAbs_pow, ← pow_mul, mul_comm (p - 1) 4, pow_mul]
    have h81 : (3 : ℤ).natAbs ^ 4 ≤ p ^ 3 := by
      calc (3 : ℤ).natAbs ^ 4 = 81 := by decide
        _ ≤ 5 ^ 3 := by decide
        _ ≤ p ^ 3 := Nat.pow_le_pow_left h5 3
    calc ((3 : ℤ).natAbs ^ 4) ^ (p - 1) ≤ (p ^ 3) ^ (p - 1) := Nat.pow_le_pow_left h81 (p - 1)
      _ = p ^ (3 * (p - 1)) := (pow_mul p 3 (p - 1)).symm
  have hb_base : (16 * (p - 1) + 4 + 12 * (p - 1)) * 4 * (24 / 4 + 1) ≤ p ^ (24 / 4) := by
    have h1 : (16 * (p - 1) + 4 + 12 * (p - 1)) * 4 * (24 / 4 + 1) ≤ 784 * p := by omega
    have h2 : 784 ≤ p ^ 5 := by
      calc 784 ≤ 5 ^ 5 := by decide
        _ ≤ p ^ 5 := Nat.pow_le_pow_left h5 5
    have h3m : 784 * p ≤ p ^ 6 := by
      calc 784 * p ≤ p ^ 5 * p := Nat.mul_le_mul_right p h2
        _ = p ^ 6 := (pow_succ p 5).symm
    exact h1.trans h3m
  have ha_base : (48 * (p - 1) ^ 2) * 4 * 24 * 24 ≤ p ^ 24 := by
    have h1 : (48 * (p - 1) ^ 2) * 4 * 24 * 24 ≤ 110592 * p ^ 2 := by
      have hp1 : (p - 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (Nat.sub_le p 1) 2
      linarith only [hp1]
    have h2 : 110592 ≤ p ^ 22 := by
      calc 110592 ≤ 5 ^ 8 := by decide
        _ ≤ 5 ^ 22 := Nat.pow_le_pow_right (by decide) (by decide)
        _ ≤ p ^ 22 := Nat.pow_le_pow_left h5 22
    calc (48 * (p - 1) ^ 2) * 4 * 24 * 24 ≤ 110592 * p ^ 2 := h1
      _ ≤ p ^ 22 * p ^ 2 := Nat.mul_le_mul_right (p ^ 2) h2
      _ = p ^ 24 := (pow_add p 22 2).symm
  have hpoly :
      2 * (p - 1) * 4 * 4 + (p - 2) * 4 * 4 * (48 * (p - 1) ^ 2) +
        ((p - 1) * 4 * (4 + 1) * (48 * (p - 1) ^ 2) +
          (p - 1) * 4 * ((16 * (p - 1) + 4) * (2 * (p - 1)) + 12 * (p - 1) * (3 * (p - 1))) * 4) * 24 ≤
        (p - 2) * 4 * 4 * (48 * (p - 1) ^ 2) * 4 * 24 := by
    set q := p - 1
    have hq4 : 4 ≤ q := by omega
    have hq3 : 3 * q ≤ 4 * (p - 2) := by omega
    have hpa : p - 2 ≤ q := by omega
    have hq3_pos : 1 ≤ q ^ 2 := by nlinarith only [hq4]
    -- All terms scale as q^3!
    have h8 : 8 ≤ 2 * q := by omega
    have hLHS_t2 : q * 4 * (4 + 1) * (48 * q ^ 2) +
        q * 4 * ((16 * q + 4) * (2 * q) + 12 * q * (3 * q)) * 4 ≤ 2080 * q ^ 3 := by
      have h1 : 128 * q ^ 2 ≤ 32 * q ^ 3 := by nlinarith only [hq4]
      linarith only [h1]
    have hRHS_t2 : 2304 * q ^ 3 ≤ (p - 2) * 4 * 4 * (48 * q ^ 2) * 4 := by
      have := Nat.mul_le_mul_right (768 * q ^ 2) hq3
      linarith only [this]
    have hLHS_t1 : 2 * q * 4 * 4 + (p - 2) * 4 * 4 * (48 * q ^ 2) ≤ 776 * q ^ 3 := by
      have hq2 : 4 ≤ q ^ 2 := by nlinarith only [hq4]
      have h1 : 32 * q ≤ 8 * q ^ 3 := by nlinarith only [hq2]
      have h2 := Nat.mul_le_mul_right (768 * q ^ 2) hpa
      linarith only [h1, h2]
    linarith only [hLHS_t2, hRHS_t2, hLHS_t1]
  have hve_exact : valExp p (48 * (p - 1) ^ 2 * 4) = 192 * (p - 2) * (p - 1) := by
    unfold valExp
    have hpos : 0 < p - 1 := by omega
    have hrew : (p - 2) * (48 * (p - 1) ^ 2 * 4) + (p - 2) =
        (p - 2) + (192 * (p - 2) * (p - 1)) * (p - 1) := by ring
    rw [hrew, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega : p - 2 < p - 1), zero_add]
  have hsmall : max (16 * (p - 1)) (12 * (p - 1)) * max (2 * (p - 1)) (3 * (p - 1)) + 4 ≤
      4 * (valExp p (48 * (p - 1) ^ 2 * 4) + 1) * 24 := by
    rw [hve_exact]
    have h1 : max (16 * (p - 1)) (12 * (p - 1)) = 16 * (p - 1) := max_eq_left (by omega)
    have h2 : max (2 * (p - 1)) (3 * (p - 1)) = 3 * (p - 1) := max_eq_right (by omega)
    rw [h1, h2]
    have hq4 : 4 ≤ p - 1 := by omega
    have hq3 : 3 * (p - 1) ≤ 4 * (p - 2) := by omega
    nlinarith only [hq4, hq3]
  have hmain := padic_baker_of_admissible_profile
    (d := 4) (h₁ := 2 * (p - 1)) (h₂ := 3 * (p - 1))
    (cL := 4) (cJ := 48 * (p - 1) ^ 2) (cR1 := 16 * (p - 1)) (cR2 := 12 * (p - 1))
    (q_b := 4) (t₀ := 24)
    hp h5 hγ₁ hγ₂ hγ₁_mod hγ₂_mod (by decide) (by decide)
    (by
      calc 2 ≤ 48 * 4 ^ 2 := by decide
        _ ≤ 48 * (p - 1) ^ 2 := Nat.mul_le_mul_left 48 (Nat.pow_le_pow_left (by omega) 2))
    (by decide) (by decide) (by ring_nf; exact le_rfl)
    hh₁ hh₂ hb_base ha_base hpoly hsmall S K hS hK
  rw [hve_exact] at hmain
  exact hlift.trans hmain

/-- **Theorem 4.5 (`padic_baker_two_three_real_log`):** Clean `Real.log` form of the universal
`p`-adic Baker bound for EVERY odd prime `p ≥ 5` and ALL `S, K ≥ 1`:
`(padicValInt p ((2 : ℤ)^S - (3 : ℤ)^K) : ℝ) ≤ 193 * (p - 1)^2 * (max (Real.log (max S K) / Real.log p + 1) 24)^2`. -/
theorem padic_baker_two_three_real_log {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p)
    (S K : ℕ) (hS : 1 ≤ S) (hK : 1 ≤ K) :
    (padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K) : ℝ) ≤
      193 * ((p - 1 : ℕ) : ℝ) ^ 2 *
        (max (Real.log (max S K : ℕ) / Real.log p + 1) 24) ^ 2 := by
  have hnat := padic_baker_two_three_all_primes hp h5 S K hS hK
  have hcast : (padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K) : ℝ) ≤
      ((192 * (p - 2) * (p - 1) + 1 : ℕ) : ℝ) *
        ((max (Nat.log p (max S K) + 1) 24 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hnat
  have hcoef : ((192 * (p - 2) * (p - 1) + 1 : ℕ) : ℝ) ≤ 193 * ((p - 1 : ℕ) : ℝ) ^ 2 := by
    have hnat_c : 192 * (p - 2) * (p - 1) + 1 ≤ 193 * (p - 1) ^ 2 := by
      have hp1 : 4 ≤ p - 1 := by omega
      have hp2 : p - 2 ≤ p - 1 := by omega
      nlinarith only [hp1, hp2]
    exact_mod_cast hnat_c
  have hlogp_pos : (0 : ℝ) < Real.log p :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hB_pos : 0 < max S K := lt_of_lt_of_le (by omega : 0 < S) (le_max_left S K)
  have hlog_le : (Nat.log p (max S K) : ℝ) ≤ Real.log (max S K : ℕ) / Real.log p := by
    rw [le_div_iff₀ hlogp_pos]
    have hpow : (p : ℝ) ^ (Nat.log p (max S K)) ≤ ((max S K : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self p (Nat.ne_of_gt hB_pos)
    have hrl := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at hrl
  have hmax_le : ((max (Nat.log p (max S K) + 1) 24 : ℕ) : ℝ) ≤
      max (Real.log (max S K : ℕ) / Real.log p + 1) 24 := by
    rw [Nat.cast_max]
    apply max_le_max _ (by norm_num)
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [hlog_le]
  have hsq_le : ((max (Nat.log p (max S K) + 1) 24 : ℕ) : ℝ) ^ 2 ≤
      (max (Real.log (max S K : ℕ) / Real.log p + 1) 24) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hmax_le 2
  exact hcast.trans (mul_le_mul hcoef hsq_le (sq_nonneg _) (by positivity))

/-! ### Section 4.3: Super-Tight Order-Aware Bounds for `p ∈ {5, 7, 11, 13, 17, 19, 23}` & Crossovers -/

/-- Helper specializing `padic_baker_of_admissible_profile` to `2^S - 3^K` using exact orders `(g₁, g₂)`. -/
private lemma padic_baker_two_three_of_orders
    {p g₁ g₂ m₁ m₂ d h₁ h₂ cL cJ cR1 cR2 q_b t₀ : ℕ}
    (hp : IsPrime p) (h5 : 5 ≤ p)
    (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (heq_g : g₁ * m₁ = g₂ * m₂)
    (hm₁_lt : m₁ < p) (hm₂_lt : m₂ < p)
    (h2_mod : (p : ℤ) ∣ (2 : ℤ) ^ g₁ - 1) (h3_mod : (p : ℤ) ∣ (3 : ℤ) ^ g₂ - 1)
    (hd : 1 ≤ d) (hcL : 1 ≤ cL) (hcJ : 2 ≤ cJ) (hqb : 1 ≤ q_b)
    (ht0_ge : q_b ≤ t₀) (hgrid : cJ * cL ≤ cR1 * cR2)
    (hh₁ : 2 ^ (g₁ * d) ≤ p ^ h₁) (hh₂ : 3 ^ (g₂ * d) ≤ p ^ h₂)
    (hb_base : (cR1 + cL + cR2) * q_b * (t₀ / q_b + 1) ≤ p ^ (t₀ / q_b))
    (ha_base : cJ * cL * t₀ * t₀ ≤ p ^ t₀)
    (hpoly :
      2 * (p - 1) * q_b * d + (p - 2) * q_b * d * cJ +
        ((p - 1) * d * (q_b + 1) * cJ +
          (p - 1) * q_b * ((cR1 + cL) * h₁ + cR2 * h₂) * cL) * t₀ ≤
        (p - 2) * q_b * d * cJ * cL * t₀)
    (hsmall : max cR1 cR2 * max h₁ h₂ + d ≤ d * (valExp p (cJ * cL) + 1) * t₀)
    (S K : ℕ) (hS : 1 ≤ S) (hK : 1 ≤ K) :
    padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K) ≤
      (valExp p (cJ * cL) + 1) * (max (Nat.log p (max S K) + 2) t₀) ^ 2 := by
  have hlift := padicValInt_le_pow_lift (α₁ := (2 : ℤ)) (α₂ := (3 : ℤ))
    (g₁ := g₁) (g₂ := g₂) (m₁ := m₁) (m₂ := m₂)
    (b₁ := S) (b₂ := K) hp (by decide) (by decide) (Nat.mul_pos hg₁ hm₁) heq_g
  have hγ₁ : (2 : ℤ) ≤ (2 : ℤ) ^ g₁ := by
    calc (2 : ℤ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ g₁ := pow_le_pow_right₀ (by decide) hg₁
  have hγ₂ : (2 : ℤ) ≤ (3 : ℤ) ^ g₂ := by
    calc (2 : ℤ) ≤ 3 := by decide
      _ = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ g₂ := pow_le_pow_right₀ (by decide) hg₂
  have hh₁' : ((2 : ℤ) ^ g₁).natAbs ^ d ≤ p ^ h₁ := by
    rwa [Int.natAbs_pow, ← pow_mul]
  have hh₂' : ((3 : ℤ) ^ g₂).natAbs ^ d ≤ p ^ h₂ := by
    rwa [Int.natAbs_pow, ← pow_mul]
  have hmain := padic_baker_of_admissible_profile
    hp h5 hγ₁ hγ₂ h2_mod h3_mod hd hcL hcJ hqb ht0_ge hgrid hh₁' hh₂'
    hb_base ha_base hpoly hsmall (m₁ * S) (m₂ * K) (Nat.mul_pos hm₁ hS) (Nat.mul_pos hm₂ hK)
  have hlog_le : Nat.log p (max (m₁ * S) (m₂ * K)) + 1 ≤ Nat.log p (max S K) + 2 := by
    have hmax_m : max (m₁ * S) (m₂ * K) ≤ max m₁ m₂ * max S K :=
      max_le (Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _))
        (Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _))
    have h1 := Nat.log_mono_right (b := p) hmax_m
    have h2 := natLog_mul_le (p := p) (m := max m₁ m₂) (B := max S K) hp.1 (max_lt hm₁_lt hm₂_lt)
    omega
  have hsq : (max (Nat.log p (max (m₁ * S) (m₂ * K)) + 1) t₀) ^ 2 ≤
      (max (Nat.log p (max S K) + 2) t₀) ^ 2 :=
    Nat.pow_le_pow_left (max_le_max hlog_le le_rfl) 2
  exact hlift.trans (hmain.trans (Nat.mul_le_mul_left _ hsq))

private lemma isPrime_of_decide {p : ℕ} (hp : Nat.Prime p) : IsPrime p :=
  isPrime_of_natPrime hp

private lemma isPrime_5 : IsPrime 5 := isPrime_of_decide (by norm_num)
private lemma isPrime_7 : IsPrime 7 := isPrime_of_decide (by norm_num)
private lemma isPrime_11 : IsPrime 11 := isPrime_of_decide (by norm_num)
private lemma isPrime_13 : IsPrime 13 := isPrime_of_decide (by norm_num)
private lemma isPrime_17 : IsPrime 17 := isPrime_of_decide (by norm_num)
private lemma isPrime_19 : IsPrime 19 := isPrime_of_decide (by norm_num)
private lemma isPrime_23 : IsPrime 23 := isPrime_of_decide (by norm_num)

/-- **Theorem 4.6 (`padic_baker_two_three_specialized_primes`):** Super-tight order-aware
unconditional `p`-adic Baker bounds on `v_p(2^S - 3^K)` for ALL 7 small odd primes
`p ∈ {5, 7, 11, 13, 17, 19, 23}` (including all three stubborn T19 mod-24 classes `5, 13, 23`)! -/
theorem padic_baker_two_three_specialized_primes (S K : ℕ) (hS : 1 ≤ S) (hK : 1 ≤ K) :
    padicValInt 5 ((2 : ℤ) ^ S - (3 : ℤ) ^ K) ≤ 1455 * (max (Nat.log 5 (max S K) + 2) 20) ^ 2 ∧
    padicValInt 7 ((2 : ℤ) ^ S - (3 : ℤ) ^ K) ≤ 806 * (max (Nat.log 7 (max S K) + 2) 16) ^ 2 ∧
    padicValInt 11 ((2 : ℤ) ^ S - (3 : ℤ) ^ K) ≤ 1152 * (max (Nat.log 11 (max S K) + 2) 12) ^ 2 ∧
    padicValInt 13 ((2 : ℤ) ^ S - (3 : ℤ) ^ K) ≤ 755 * (max (Nat.log 13 (max S K) + 2) 12) ^ 2 ∧
    padicValInt 17 ((2 : ℤ) ^ S - (3 : ℤ) ^ K) ≤ 1934 * (max (Nat.log 17 (max S K) + 2) 12) ^ 2 ∧
    padicValInt 19 ((2 : ℤ) ^ S - (3 : ℤ) ^ K) ≤ 4351 * (max (Nat.log 19 (max S K) + 2) 12) ^ 2 ∧
    padicValInt 23 ((2 : ℤ) ^ S - (3 : ℤ) ^ K) ≤ 1430 * (max (Nat.log 23 (max S K) + 2) 12) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- p = 5: g=(4,4), m=(1,1), h=(7,11)/4, L=3t, J=646t, R=(56t,35t), q=4, t0=20, cV=1455
    have h := padic_baker_two_three_of_orders
      (p := 5) (g₁ := 4) (g₂ := 4) (m₁ := 1) (m₂ := 1) (d := 4) (h₁ := 7) (h₂ := 11)
      (cL := 3) (cJ := 646) (cR1 := 56) (cR2 := 35) (q_b := 4) (t₀ := 20)
      isPrime_5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) S K hS hK
    have hv : valExp 5 (646 * 3) + 1 = 1455 := by decide
    rwa [hv] at h
  · -- p = 7: g=(3,6), m=(2,1), h=(11,34)/10, L=3t, J=322t, R=(55t,18t), q=4, t0=16, cV=806
    have h := padic_baker_two_three_of_orders
      (p := 7) (g₁ := 3) (g₂ := 6) (m₁ := 2) (m₂ := 1) (d := 10) (h₁ := 11) (h₂ := 34)
      (cL := 3) (cJ := 322) (cR1 := 55) (cR2 := 18) (q_b := 4) (t₀ := 16)
      isPrime_7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) S K hS hK
    have hv : valExp 7 (322 * 3) + 1 = 806 := by decide
    rwa [hv] at h
  · -- p = 11: g=(10,5), m=(1,2), h=(29,23)/10, L=3t, J=426t, R=(32t,40t), q=4, t0=12, cV=1152
    have h := padic_baker_two_three_of_orders
      (p := 11) (g₁ := 10) (g₂ := 5) (m₁ := 1) (m₂ := 2) (d := 10) (h₁ := 29) (h₂ := 23)
      (cL := 3) (cJ := 426) (cR1 := 32) (cR2 := 40) (q_b := 4) (t₀ := 12)
      isPrime_11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) S K hS hK
    have hv : valExp 11 (426 * 3) + 1 = 1152 := by decide
    rwa [hv] at h
  · -- p = 13: g=(12,3), m=(1,4), h=(33,13)/10, L=3t, J=274t, R=(18t,46t), q=4, t0=12, cV=755
    have h := padic_baker_two_three_of_orders
      (p := 13) (g₁ := 12) (g₂ := 3) (m₁ := 1) (m₂ := 4) (d := 10) (h₁ := 33) (h₂ := 13)
      (cL := 3) (cJ := 274) (cR1 := 18) (cR2 := 46) (q_b := 4) (t₀ := 12)
      isPrime_13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) S K hS hK
    have hv : valExp 13 (274 * 3) + 1 = 755 := by decide
    rwa [hv] at h
  · -- p = 17: g=(8,16), m=(2,1), h=(8,25)/4, L=3t, J=687t, R=(81t,26t), q=4, t0=12, cV=1934
    have h := padic_baker_two_three_of_orders
      (p := 17) (g₁ := 8) (g₂ := 16) (m₁ := 2) (m₂ := 1) (d := 4) (h₁ := 8) (h₂ := 25)
      (cL := 3) (cJ := 687) (cR1 := 81) (cR2 := 26) (q_b := 4) (t₀ := 12)
      isPrime_17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) S K hS hK
    have hv : valExp 17 (687 * 3) + 1 = 1934 := by decide
    rwa [hv] at h
  · -- p = 19: g=(18,18), m=(1,1), h=(17,27)/4, L=3t, J=1535t, R=(86t,54t), q=4, t0=12, cV=4351
    have h := padic_baker_two_three_of_orders
      (p := 19) (g₁ := 18) (g₂ := 18) (m₁ := 1) (m₂ := 1) (d := 4) (h₁ := 17) (h₂ := 27)
      (cL := 3) (cJ := 1535) (cR1 := 86) (cR2 := 54) (q_b := 4) (t₀ := 12)
      isPrime_19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) S K hS hK
    have hv : valExp 19 (1535 * 3) + 1 = 4351 := by decide
    rwa [hv] at h
  · -- p = 23: g=(11,11), m=(1,1), h=(20,31)/8, L=3t, J=499t, R=(49t,31t), q=4, t0=12, cV=1430
    have h := padic_baker_two_three_of_orders
      (p := 23) (g₁ := 11) (g₂ := 11) (m₁ := 1) (m₂ := 1) (d := 8) (h₁ := 20) (h₂ := 31)
      (cL := 3) (cJ := 499) (cR1 := 49) (cR2 := 31) (q_b := 4) (t₀ := 12)
      isPrime_23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) S K hS hK
    have hv : valExp 23 (499 * 3) + 1 = 1430 := by decide
    rwa [hv] at h

/-! ## Section 5: Unconditional Collatz Prime-Power Exclusion, `P`-Smooth Finiteness, `Collatz.iter` Bridge, & Honest Red-Team Control / Wall -/

/-- Pure-`ℕ` polylogarithmic-vs-linear separation helper for `K` (with `Nat.log p (2 * K) + 2`). -/
private lemma quad_natLog_lt_linear {p A B r a t₀ m₁ K₀ : ℕ}
    (hp : 5 ≤ p) (hr : p ≤ 3 ^ r) (hm₁ : t₀ ≤ m₁) (hm₁_ge : 2 ≤ m₁) (hK₀_pos : 1 ≤ K₀)
    (hbase1 : A * m₁ ^ 2 + B * (r * m₁ + 1) < a * K₀)
    (hbase2 : 2 * (A * (m₁ + 1) ^ 2 + B * (r * (m₁ + 1) + 1)) < a * p ^ (m₁ - 1)) :
    ∀ K : ℕ, K₀ ≤ K →
      A * (max (Nat.log p (2 * K) + 2) t₀) ^ 2 + B * (Nat.log 3 K + 1) < a * K := by
  intro K hK
  have hK_pos : 0 < K := lt_of_lt_of_le (by omega) hK
  set m := Nat.log p (2 * K) + 2
  have hlog3 : Nat.log 3 K ≤ r * m := by
    have h1 : K < 3 ^ (r * (Nat.log p (2 * K) + 1)) := by
      have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < p) (2 * K)
      calc K < 2 * K := by omega
        _ < p ^ (Nat.log p (2 * K) + 1) := hlt
        _ ≤ (3 ^ r) ^ (Nat.log p (2 * K) + 1) := Nat.pow_le_pow_left hr _
        _ = 3 ^ (r * (Nat.log p (2 * K) + 1)) := (pow_mul _ _ _).symm
    have hlt3 := Nat.log_lt_of_lt_pow (Nat.ne_of_gt hK_pos) h1
    have : r * (Nat.log p (2 * K) + 1) ≤ r * m := Nat.mul_le_mul_left r (by dsimp [m]; omega)
    omega
  by_cases hm : m ≤ m₁
  · have hmax : max m t₀ ≤ m₁ := max_le hm hm₁
    have h1 : A * (max m t₀) ^ 2 ≤ A * m₁ ^ 2 :=
      Nat.mul_le_mul_left A (Nat.pow_le_pow_left hmax 2)
    have h2 : B * (Nat.log 3 K + 1) ≤ B * (r * m₁ + 1) :=
      Nat.mul_le_mul_left B (Nat.add_le_add_right (hlog3.trans (Nat.mul_le_mul_left r hm)) 1)
    have h3 : a * K₀ ≤ a * K := Nat.mul_le_mul_left a hK
    omega
  · have hm_ge : m₁ + 1 ≤ m := by omega
    have hmax : max m t₀ = m := max_eq_left (by omega)
    rw [hmax]
    have hind : ∀ k : ℕ, m₁ + 1 ≤ k → 2 * (A * k ^ 2 + B * (r * k + 1)) < a * p ^ (k - 2) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        have hsub : m₁ + 1 - 2 = m₁ - 1 := by omega
        rw [hsub]
        exact hbase2
      | succ k hk ih =>
        have hk3 : 3 ≤ k := by omega
        have hsq : (k + 1) ^ 2 ≤ 3 * k ^ 2 := by nlinarith only [hk3]
        have hlin : r * (k + 1) + 1 ≤ 3 * (r * k + 1) := by nlinarith only [hk3]
        have hstep : 2 * (A * (k + 1) ^ 2 + B * (r * (k + 1) + 1)) ≤
            3 * (2 * (A * k ^ 2 + B * (r * k + 1))) := by
          have h1 := Nat.mul_le_mul_left A hsq
          have h2 := Nat.mul_le_mul_left B hlin
          linarith only [h1, h2]
        have hpow_step : 3 * (a * p ^ (k - 2)) ≤ a * p ^ (k + 1 - 2) := by
          have hsub : k + 1 - 2 = (k - 2) + 1 := by omega
          rw [hsub, pow_succ]
          have h3p : 3 ≤ p := by omega
          have := Nat.mul_le_mul_left (a * p ^ (k - 2)) h3p
          linarith only [this]
        exact lt_of_le_of_lt hstep ((Nat.mul_lt_mul_of_pos_left ih (by decide)).trans_le hpow_step)
    have hm_bound := hind m hm_ge
    have hpm : p ^ (m - 2) ≤ 2 * K := by
      have hsub : m - 2 = Nat.log p (2 * K) := by dsimp [m]; omega
      rw [hsub]
      exact Nat.pow_log_le_self p (by omega)
    have hlog3_le : B * (Nat.log 3 K + 1) ≤ B * (r * m + 1) :=
      Nat.mul_le_mul_left B (Nat.add_le_add_right hlog3 1)
    have ha2 : a * p ^ (m - 2) ≤ 2 * (a * K) := by
      have := Nat.mul_le_mul_left a hpm
      linarith only [this]
    omega

/-- Pure-`ℕ` polylogarithmic-vs-linear separation helper for `S` (with `Nat.log p S + 2`). -/
private lemma quad_natLog_S_lt_linear {p A B r a t₀ m₁ S₀ : ℕ}
    (hp : 5 ≤ p) (hr : p ≤ 3 ^ r) (hm₁ : t₀ ≤ m₁) (hm₁_ge : 2 ≤ m₁) (hS₀_pos : 1 ≤ S₀)
    (hbase1 : A * m₁ ^ 2 + B * (r * m₁ + 1) < a * S₀)
    (hbase2 : A * (m₁ + 1) ^ 2 + B * (r * (m₁ + 1) + 1) < a * p ^ (m₁ - 1)) :
    ∀ S : ℕ, S₀ ≤ S →
      A * (max (Nat.log p S + 2) t₀) ^ 2 + B * (Nat.log 3 S + 1) < a * S := by
  intro S hS
  have hS_pos : 0 < S := lt_of_lt_of_le (by omega) hS
  set m := Nat.log p S + 2
  have hlog3 : Nat.log 3 S ≤ r * m := by
    have h1 : S < 3 ^ (r * (Nat.log p S + 1)) := by
      have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < p) S
      calc S < p ^ (Nat.log p S + 1) := hlt
        _ ≤ (3 ^ r) ^ (Nat.log p S + 1) := Nat.pow_le_pow_left hr _
        _ = 3 ^ (r * (Nat.log p S + 1)) := (pow_mul _ _ _).symm
    have hlt3 := Nat.log_lt_of_lt_pow (Nat.ne_of_gt hS_pos) h1
    have : r * (Nat.log p S + 1) ≤ r * m := Nat.mul_le_mul_left r (by dsimp [m]; omega)
    omega
  by_cases hm : m ≤ m₁
  · have hmax : max m t₀ ≤ m₁ := max_le hm hm₁
    have h1 : A * (max m t₀) ^ 2 ≤ A * m₁ ^ 2 :=
      Nat.mul_le_mul_left A (Nat.pow_le_pow_left hmax 2)
    have h2 : B * (Nat.log 3 S + 1) ≤ B * (r * m₁ + 1) :=
      Nat.mul_le_mul_left B (Nat.add_le_add_right (hlog3.trans (Nat.mul_le_mul_left r hm)) 1)
    have h3 : a * S₀ ≤ a * S := Nat.mul_le_mul_left a hS
    omega
  · have hm_ge : m₁ + 1 ≤ m := by omega
    have hmax : max m t₀ = m := max_eq_left (by omega)
    rw [hmax]
    have hind : ∀ k : ℕ, m₁ + 1 ≤ k → A * k ^ 2 + B * (r * k + 1) < a * p ^ (k - 2) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        have hsub : m₁ + 1 - 2 = m₁ - 1 := by omega
        rw [hsub]
        exact hbase2
      | succ k hk ih =>
        have hk3 : 3 ≤ k := by omega
        have hsq : (k + 1) ^ 2 ≤ 3 * k ^ 2 := by nlinarith only [hk3]
        have hlin : r * (k + 1) + 1 ≤ 3 * (r * k + 1) := by nlinarith only [hk3]
        have hstep : A * (k + 1) ^ 2 + B * (r * (k + 1) + 1) ≤
            3 * (A * k ^ 2 + B * (r * k + 1)) := by
          have h1 := Nat.mul_le_mul_left A hsq
          have h2 := Nat.mul_le_mul_left B hlin
          linarith only [h1, h2]
        have hpow_step : 3 * (a * p ^ (k - 2)) ≤ a * p ^ (k + 1 - 2) := by
          have hsub : k + 1 - 2 = (k - 2) + 1 := by omega
          rw [hsub, pow_succ]
          have h3p : 3 ≤ p := by omega
          have := Nat.mul_le_mul_left (a * p ^ (k - 2)) h3p
          linarith only [this]
        exact lt_of_le_of_lt hstep ((Nat.mul_lt_mul_of_pos_left ih (by decide)).trans_le hpow_step)
    have hm_bound := hind m hm_ge
    have hpm : p ^ (m - 2) ≤ S := by
      have hsub : m - 2 = Nat.log p S := by dsimp [m]; omega
      rw [hsub]
      exact Nat.pow_log_le_self p (Nat.ne_of_gt hS_pos)
    have hlog3_le : B * (Nat.log 3 S + 1) ≤ B * (r * m + 1) :=
      Nat.mul_le_mul_left B (Nat.add_le_add_right hlog3 1)
    have ha_le : a * p ^ (m - 2) ≤ a * S := Nat.mul_le_mul_left a hpm
    omega

/-- **Theorem 4.7 (`padic_baker_beats_trivial_bound`):** Explicit numeric verification that T20's
`O((log K)^2)` bound strictly beats the trivial Archimedean valuation bound `v_p(2^S - 3^K) ≤
K * log_p 3` (in exact `ℕ` form `p^(T20_bound) < 3^K`) for ALL 7 primes `p ∈ {5, 7, 11, 13, 17, 19, 23}`
above concrete crossovers `K₀(p) ≤ 1.7 × 10^6`! -/
theorem padic_baker_beats_trivial_bound (K : ℕ) :
    (873370 ≤ K → 5 ^ (1455 * (max (Nat.log 5 (2 * K) + 2) 20) ^ 2) < 3 ^ K) ∧
    (367117 ≤ K → 7 ^ (806 * (max (Nat.log 7 (2 * K) + 2) 16) ^ 2) < 3 ^ K) ∧
    (365287 ≤ K → 11 ^ (1152 * (max (Nat.log 11 (2 * K) + 2) 12) ^ 2) < 3 ^ K) ∧
    (257308 ≤ K → 13 ^ (755 * (max (Nat.log 13 (2 * K) + 2) 12) ^ 2) < 3 ^ K) ∧
    (724423 ≤ K → 17 ^ (1934 * (max (Nat.log 17 (2 * K) + 2) 12) ^ 2) < 3 ^ K) ∧
    (1692002 ≤ K → 19 ^ (4351 * (max (Nat.log 19 (2 * K) + 2) 12) ^ 2) < 3 ^ K) ∧
    (588676 ≤ K → 23 ^ (1430 * (max (Nat.log 23 (2 * K) + 2) 12) ^ 2) < 3 ^ K) := by
  have hpow_imp : ∀ (p cV t₀ a b r K₀ : ℕ),
      5 ≤ p → p ≤ 3 ^ r → 1 ≤ a → p ^ a ≤ 3 ^ b → 2 ≤ t₀ → 1 ≤ K₀ →
      (b * cV) * t₀ ^ 2 < a * K₀ →
      2 * ((b * cV) * (t₀ + 1) ^ 2) < a * p ^ (t₀ - 1) →
      K₀ ≤ K → p ^ (cV * (max (Nat.log p (2 * K) + 2) t₀) ^ 2) < 3 ^ K := by
    intro p cV t₀ a b r K₀ hp hr ha hab ht₀ hK₀ h1 h2 hK
    have hlin := quad_natLog_lt_linear (p := p) (A := b * cV) (B := 0) (r := r) (a := a)
      (t₀ := t₀) (m₁ := t₀) (K₀ := K₀) hp hr le_rfl ht₀ hK₀ (by simpa using h1) (by simpa using h2) K hK
    simp only [zero_mul, add_zero] at hlin
    set e := cV * (max (Nat.log p (2 * K) + 2) t₀) ^ 2
    have hpow_lt : (p ^ e) ^ a < (3 ^ K) ^ a := by
      calc (p ^ e) ^ a = (p ^ a) ^ e := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (3 ^ b) ^ e := Nat.pow_le_pow_left hab e
        _ = 3 ^ (b * e) := (pow_mul 3 b e).symm
        _ < 3 ^ (K * a) := Nat.pow_lt_pow_right (by decide) (by dsimp [e]; linarith only [hlin])
        _ = (3 ^ K) ^ a := pow_mul 3 K a
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (Nat.pow_le_pow_left hge a) hpow_lt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hpow_imp 5 1455 20 2 3 2 873370 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by norm_num) (by norm_num)
  · exact hpow_imp 7 806 16 9 16 2 367117 (by decide) (by decide) (by decide) (by norm_num)
      (by decide) (by decide) (by norm_num) (by norm_num)
  · exact hpow_imp 11 1152 12 5 11 3 365287 (by decide) (by decide) (by decide) (by norm_num)
      (by decide) (by decide) (by norm_num) (by norm_num)
  · exact hpow_imp 13 755 12 11 26 3 257308 (by decide) (by decide) (by decide) (by norm_num)
      (by decide) (by decide) (by norm_num) (by norm_num)
  · exact hpow_imp 17 1934 12 5 13 3 724423 (by decide) (by decide) (by decide) (by norm_num)
      (by decide) (by decide) (by norm_num) (by norm_num)
  · exact hpow_imp 19 4351 12 10 27 3 1692002 (by decide) (by decide) (by decide) (by norm_num)
      (by decide) (by decide) (by norm_num) (by norm_num)
  · exact hpow_imp 23 1430 12 7 20 3 588676 (by decide) (by decide) (by decide) (by norm_num)
      (by decide) (by decide) (by norm_num) (by norm_num)

/-- **Theorem 5.1 (`collatz_den_archimedean_lower_bound`):** Pure natural-number Archimedean lower
bounds on every positive Collatz denominator `2^S - 3^K` (from T13 `two_log_power_bound_nine_of_two_le`):
1. `2 ≤ K ∧ 3^K < 2^S → 3^K ≤ K^9 * (2^S - 3^K)`.
2. `1 ≤ K ∧ 4 ≤ S ∧ 3^K < 2^S → 3^S ≤ S^18 * (2^S - 3^K)^2` (uniform across BOTH `S ≤ 2*K` and `S > 2*K`!).
3. `3^K < 2^S → 3 * K < 2 * S` (and `K < S`). -/
theorem collatz_den_archimedean_lower_bound (S K : ℕ) (hlt : 3 ^ K < 2 ^ S) :
    (2 ≤ K → 3 ^ K ≤ K ^ 9 * (2 ^ S - 3 ^ K)) ∧
    (1 ≤ K → 4 ≤ S → 3 ^ S ≤ S ^ 18 * (2 ^ S - 3 ^ K) ^ 2) ∧
    (1 ≤ K → 3 * K < 2 * S ∧ K < S) := by
  have h1 : 2 ≤ K → 3 ^ K ≤ K ^ 9 * (2 ^ S - 3 ^ K) := by
    intro hK2
    have hr : (3 : ℝ) ^ K < (2 : ℝ) ^ S := by exact_mod_cast hlt
    have hratio : (1 : ℝ) < (2 : ℝ) ^ S / (3 : ℝ) ^ K := (one_lt_div (by positivity)).mpr hr
    have hlog : Real.log ((2 : ℝ) ^ S / (3 : ℝ) ^ K) = (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hgap_pos : 0 < (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
      rw [← hlog]; exact Real.log_pos hratio
    have ht13 := two_log_power_bound_nine_of_two_le S K hK2
    rw [abs_of_pos hgap_pos, ← hlog] at ht13
    have hlog_le := Real.log_le_sub_one_of_pos (zero_lt_one.trans hratio)
    have hineq : 1 / (K : ℝ) ^ 9 ≤ (2 : ℝ) ^ S / (3 : ℝ) ^ K - 1 := ht13.trans hlog_le
    have hK9_pos : (0 : ℝ) < (K : ℝ) ^ 9 := by positivity
    have h3K_pos : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
    have hmul : (3 : ℝ) ^ K ≤ (K : ℝ) ^ 9 * ((2 : ℝ) ^ S - (3 : ℝ) ^ K) := by
      have hstep := mul_le_mul_of_nonneg_left hineq (mul_nonneg hK9_pos.le h3K_pos.le)
      have hL : (K : ℝ) ^ 9 * (3 : ℝ) ^ K * (1 / (K : ℝ) ^ 9) = (3 : ℝ) ^ K := by
        field_simp [hK9_pos.ne']
      have hR : (K : ℝ) ^ 9 * (3 : ℝ) ^ K * ((2 : ℝ) ^ S / (3 : ℝ) ^ K - 1) =
          (K : ℝ) ^ 9 * ((2 : ℝ) ^ S - (3 : ℝ) ^ K) := by
        field_simp [h3K_pos.ne']
      linarith only [hstep, hL, hR]
    have hcast : ((3 ^ K : ℕ) : ℝ) ≤ ((K ^ 9 * (2 ^ S - 3 ^ K) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hlt.le, Nat.cast_pow, Nat.cast_pow]
      simpa using hmul
    exact_mod_cast hcast
  have h3 : 1 ≤ K → 3 * K < 2 * S ∧ K < S := by
    intro hK1
    have h23 : 2 ^ (3 * K) < 2 ^ (2 * S) := by
      calc 2 ^ (3 * K) = (2 ^ 3) ^ K := by rw [← pow_mul]
        _ < (3 ^ 2) ^ K := Nat.pow_lt_pow_left (by decide) (by omega)
        _ = (3 ^ K) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ S) ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
        _ = 2 ^ (2 * S) := by rw [← pow_mul, mul_comm]
    have h32 : 3 * K < 2 * S := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h23
    exact ⟨h32, by omega⟩
  refine ⟨h1, ?_, h3⟩
  intro hK1 hS4
  by_cases hS2K : S ≤ 2 * K
  · have hK2 : 2 ≤ K := by omega
    have hKltS : K < S := (h3 hK1).2
    have hbase := h1 hK2
    calc 3 ^ S ≤ 3 ^ (2 * K) := Nat.pow_le_pow_right (by decide) hS2K
      _ = (3 ^ K) ^ 2 := by rw [← pow_mul, mul_comm]
      _ ≤ (K ^ 9 * (2 ^ S - 3 ^ K)) ^ 2 := Nat.pow_le_pow_left hbase 2
      _ = K ^ 18 * (2 ^ S - 3 ^ K) ^ 2 := by ring
      _ ≤ S ^ 18 * (2 ^ S - 3 ^ K) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hKltS.le 18)
  · have h2KS : 2 * K ≤ S - 1 := by omega
    have h3K_lt : 3 ^ K < 2 ^ (S - 1) := by
      calc 3 ^ K < 4 ^ K := Nat.pow_lt_pow_left (by decide) (by omega)
        _ = 2 ^ (2 * K) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
        _ ≤ 2 ^ (S - 1) := Nat.pow_le_pow_right (by decide) h2KS
    have h2S_eq : 2 ^ S = 2 ^ (S - 1) + 2 ^ (S - 1) := by
      have hS1 : S = (S - 1) + 1 := by omega
      conv_lhs => rw [hS1, pow_succ]
      ring
    have hD_gt : 2 ^ (S - 1) < 2 ^ S - 3 ^ K := by omega
    have h4S : 4 ^ (S - 1) ≤ (2 ^ S - 3 ^ K) ^ 2 := by
      have : 4 ^ (S - 1) = (2 ^ (S - 1)) ^ 2 := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_mul, mul_comm]
      rw [this]
      exact Nat.pow_le_pow_left hD_gt.le 2
    have h4le : 4 ≤ S ^ 18 := by
      calc 4 ≤ 4 ^ 18 := by decide
        _ ≤ S ^ 18 := Nat.pow_le_pow_left hS4 18
    calc 3 ^ S ≤ 4 ^ S := Nat.pow_le_pow_left (by decide) S
      _ = 4 * 4 ^ (S - 1) := by
          have hS1 : S = (S - 1) + 1 := by omega
          conv_lhs => rw [hS1, pow_succ, mul_comm]
      _ ≤ S ^ 18 * (2 ^ S - 3 ^ K) ^ 2 := Nat.mul_le_mul h4le h4S

/-- A positive natural number `n` is `P`-smooth if it equals the product of its prime-power factors
over `P`. -/
def IsSmoothOver (P : Finset ℕ) (n : ℕ) : Prop :=
  0 < n ∧ n = ∏ p ∈ P, p ^ padicVal p n

private lemma padicVal_nat_eq_int (p S K : ℕ) (hlt : 3 ^ K < 2 ^ S) :
    padicVal p (2 ^ S - 3 ^ K) = padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K) := by
  have hcast : ((2 ^ S - 3 ^ K : ℕ) : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ K := by
    rw [Nat.cast_sub hlt.le, Nat.cast_pow, Nat.cast_pow]
    norm_num
  rw [← hcast, padicValInt_natCast]

private lemma prime_pow_exclusion_of_profile
    {p cV t₀ a b r K₀ S₀ : ℕ}
    (hp : IsPrime p) (h5 : 5 ≤ p) (hr : p ≤ 3 ^ r) (ha : 1 ≤ a) (hab : p ^ a ≤ 3 ^ b)
    (ht0 : 2 ≤ t₀) (hK0 : 2 ≤ K₀) (hS0 : 4 ≤ S₀)
    (hvp : ∀ S K : ℕ, 1 ≤ S → 1 ≤ K →
      padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K) ≤ cV * (max (Nat.log p (max S K) + 2) t₀) ^ 2)
    (hK1 : (b * cV) * t₀ ^ 2 + (9 * a) * (r * t₀ + 1) < a * K₀)
    (hK2 : 2 * ((b * cV) * (t₀ + 1) ^ 2 + (9 * a) * (r * (t₀ + 1) + 1)) < a * p ^ (t₀ - 1))
    (hS1 : (2 * b * cV) * t₀ ^ 2 + (18 * a) * (r * t₀ + 1) < a * S₀)
    (hS2 : (2 * b * cV) * (t₀ + 1) ^ 2 + (18 * a) * (r * (t₀ + 1) + 1) < a * p ^ (t₀ - 1))
    (S K e : ℕ) (hK : 1 ≤ K) (hlt : 3 ^ K < 2 ^ S) :
    (S ≤ 2 * K → K₀ ≤ K → 2 ^ S - 3 ^ K ≠ p ^ e) ∧
    (S₀ ≤ S → 2 ^ S - 3 ^ K ≠ p ^ e) := by
  have hS1_pos : 1 ≤ S := by have := (collatz_den_archimedean_lower_bound S K hlt).2.2 hK; omega
  have hKltS : K < S := ((collatz_den_archimedean_lower_bound S K hlt).2.2 hK).2
  have hmax_SK : max S K = S := max_eq_left hKltS.le
  constructor
  · intro hS2K hKK0 heq
    have he_eq : e = padicVal p (2 ^ S - 3 ^ K) := by rw [heq, padicVal_self_pow hp.1]
    have he_le : e ≤ cV * (max (Nat.log p (2 * K) + 2) t₀) ^ 2 := by
      rw [he_eq, padicVal_nat_eq_int p S K hlt]
      have h1 := hvp S K hS1_pos hK
      rw [hmax_SK] at h1
      have hlog : Nat.log p S ≤ Nat.log p (2 * K) := Nat.log_mono_right hS2K
      exact h1.trans (Nat.mul_le_mul_left cV (Nat.pow_le_pow_left (max_le_max (by omega) le_rfl) 2))
    have harch := (collatz_den_archimedean_lower_bound S K hlt).1 (le_trans hK0 hKK0)
    rw [heq] at harch
    have h3_le : 3 ^ (a * K) < 3 ^ ((b * cV) * (max (Nat.log p (2 * K) + 2) t₀) ^ 2 +
        (9 * a) * (Nat.log 3 K + 1)) := by
      have hK_lt : K < 3 ^ (Nat.log 3 K + 1) := Nat.lt_pow_succ_log_self (by decide) K
      have hpow_a : (3 ^ K) ^ a ≤ (K ^ 9 * p ^ e) ^ a := Nat.pow_le_pow_left harch a
      have hK9a : (K ^ 9) ^ a < 3 ^ ((9 * a) * (Nat.log 3 K + 1)) := by
        have hpos9a : 0 < 9 * a := by omega
        rw [← pow_mul]
        calc K ^ (9 * a) < (3 ^ (Nat.log 3 K + 1)) ^ (9 * a) :=
              Nat.pow_lt_pow_left hK_lt (Nat.ne_of_gt hpos9a)
          _ = 3 ^ ((9 * a) * (Nat.log 3 K + 1)) := by rw [← pow_mul, mul_comm]
      have hpea : (p ^ e) ^ a ≤ 3 ^ ((b * cV) * (max (Nat.log p (2 * K) + 2) t₀) ^ 2) := by
        rw [← pow_mul, mul_comm e a, pow_mul]
        calc (p ^ a) ^ e ≤ (3 ^ b) ^ e := Nat.pow_le_pow_left hab e
          _ = 3 ^ (b * e) := (pow_mul 3 b e).symm
          _ ≤ 3 ^ ((b * cV) * (max (Nat.log p (2 * K) + 2) t₀) ^ 2) :=
              Nat.pow_le_pow_right (by decide) (by
                have := Nat.mul_le_mul_left b he_le
                linarith only [this])
      have hpea_pos : 0 < (p ^ e) ^ a := pow_pos (pow_pos (by omega) e) a
      calc 3 ^ (a * K) = (3 ^ K) ^ a := by rw [← pow_mul, mul_comm]
        _ ≤ (K ^ 9) ^ a * (p ^ e) ^ a := by rwa [mul_pow] at hpow_a
        _ < 3 ^ ((9 * a) * (Nat.log 3 K + 1)) * 3 ^ ((b * cV) * (max (Nat.log p (2 * K) + 2) t₀) ^ 2) :=
            lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hK9a hpea_pos) (Nat.mul_le_mul_left _ hpea)
        _ = 3 ^ ((b * cV) * (max (Nat.log p (2 * K) + 2) t₀) ^ 2 + (9 * a) * (Nat.log 3 K + 1)) := by
            rw [← pow_add, add_comm]
    have hexp_lt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp h3_le
    have hcontra := quad_natLog_lt_linear h5 hr le_rfl ht0 (by omega) hK1 hK2 K hKK0
    omega
  · intro hSS0 heq
    have he_eq : e = padicVal p (2 ^ S - 3 ^ K) := by rw [heq, padicVal_self_pow hp.1]
    have he_le : e ≤ cV * (max (Nat.log p S + 2) t₀) ^ 2 := by
      rw [he_eq, padicVal_nat_eq_int p S K hlt]
      simpa only [hmax_SK] using hvp S K hS1_pos hK
    have harch := (collatz_den_archimedean_lower_bound S K hlt).2.1 hK (le_trans hS0 hSS0)
    rw [heq] at harch
    have h3_le : 3 ^ (a * S) < 3 ^ ((2 * b * cV) * (max (Nat.log p S + 2) t₀) ^ 2 +
        (18 * a) * (Nat.log 3 S + 1)) := by
      have hS_lt : S < 3 ^ (Nat.log 3 S + 1) := Nat.lt_pow_succ_log_self (by decide) S
      have hpow_a : (3 ^ S) ^ a ≤ (S ^ 18 * (p ^ e) ^ 2) ^ a := Nat.pow_le_pow_left harch a
      have hS18a : (S ^ 18) ^ a < 3 ^ ((18 * a) * (Nat.log 3 S + 1)) := by
        have hpos18a : 0 < 18 * a := by omega
        rw [← pow_mul]
        calc S ^ (18 * a) < (3 ^ (Nat.log 3 S + 1)) ^ (18 * a) :=
              Nat.pow_lt_pow_left hS_lt (Nat.ne_of_gt hpos18a)
          _ = 3 ^ ((18 * a) * (Nat.log 3 S + 1)) := by rw [← pow_mul, mul_comm]
      have hpe2a : ((p ^ e) ^ 2) ^ a ≤ 3 ^ ((2 * b * cV) * (max (Nat.log p S + 2) t₀) ^ 2) := by
        rw [← pow_mul, ← pow_mul, show e * (2 * a) = a * (2 * e) by ring, pow_mul]
        calc (p ^ a) ^ (2 * e) ≤ (3 ^ b) ^ (2 * e) := Nat.pow_le_pow_left hab _
          _ = 3 ^ (b * (2 * e)) := (pow_mul 3 b (2 * e)).symm
          _ ≤ 3 ^ ((2 * b * cV) * (max (Nat.log p S + 2) t₀) ^ 2) :=
              Nat.pow_le_pow_right (by decide) (by
                have := Nat.mul_le_mul_left (2 * b) he_le
                linarith only [this])
      have hpe_pos : 0 < ((p ^ e) ^ 2) ^ a := pow_pos (pow_pos (pow_pos (by omega) e) 2) a
      calc 3 ^ (a * S) = (3 ^ S) ^ a := by rw [← pow_mul, mul_comm]
        _ ≤ (S ^ 18) ^ a * ((p ^ e) ^ 2) ^ a := by rwa [mul_pow] at hpow_a
        _ < 3 ^ ((18 * a) * (Nat.log 3 S + 1)) * 3 ^ ((2 * b * cV) * (max (Nat.log p S + 2) t₀) ^ 2) :=
            lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hS18a hpe_pos) (Nat.mul_le_mul_left _ hpe2a)
        _ = 3 ^ ((2 * b * cV) * (max (Nat.log p S + 2) t₀) ^ 2 + (18 * a) * (Nat.log 3 S + 1)) := by
            rw [← pow_add, add_comm]
    have hexp_lt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp h3_le
    have hcontra := quad_natLog_S_lt_linear h5 hr le_rfl ht0 (by omega) hS1 hS2 S hSS0
    omega

/-- **Theorem 5.2 (`collatz_den_not_prime_pow_specialized`):** Sharp unconditional prime-power
denominator exclusion for ALL 7 primes `p ∈ {5, 7, 11, 13, 17, 19, 23}` — conquering ALL THREE
stubborn T19 mod-24 classes `{5, 13, 23}` (`p = 5, 13, 23`) above explicit concrete heights! -/
theorem collatz_den_not_prime_pow_specialized (S K e : ℕ) (hK : 1 ≤ K) (hlt : 3 ^ K < 2 ^ S) :
    ((S ≤ 2 * K → 873370 ≤ K → 2 ^ S - 3 ^ K ≠ 5 ^ e) ∧ (1746739 ≤ S → 2 ^ S - 3 ^ K ≠ 5 ^ e)) ∧
    ((S ≤ 2 * K → 367117 ≤ K → 2 ^ S - 3 ^ K ≠ 7 ^ e) ∧ (734234 ≤ S → 2 ^ S - 3 ^ K ≠ 7 ^ e)) ∧
    ((S ≤ 2 * K → 365287 ≤ K → 2 ^ S - 3 ^ K ≠ 11 ^ e) ∧ (730574 ≤ S → 2 ^ S - 3 ^ K ≠ 11 ^ e)) ∧
    ((S ≤ 2 * K → 257308 ≤ K → 2 ^ S - 3 ^ K ≠ 13 ^ e) ∧ (514616 ≤ S → 2 ^ S - 3 ^ K ≠ 13 ^ e)) ∧
    ((S ≤ 2 * K → 724423 ≤ K → 2 ^ S - 3 ^ K ≠ 17 ^ e) ∧ (1448846 ≤ S → 2 ^ S - 3 ^ K ≠ 17 ^ e)) ∧
    ((S ≤ 2 * K → 1692002 ≤ K → 2 ^ S - 3 ^ K ≠ 19 ^ e) ∧ (3384004 ≤ S → 2 ^ S - 3 ^ K ≠ 19 ^ e)) ∧
    ((S ≤ 2 * K → 588676 ≤ K → 2 ^ S - 3 ^ K ≠ 23 ^ e) ∧ (1177352 ≤ S → 2 ^ S - 3 ^ K ≠ 23 ^ e)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact prime_pow_exclusion_of_profile (a := 2) (b := 3) (r := 2)
      isPrime_5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun S K hS hK => (padic_baker_two_three_specialized_primes S K hS hK).1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) S K e hK hlt
  · exact prime_pow_exclusion_of_profile (a := 9) (b := 16) (r := 2)
      isPrime_7 (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
      (fun S K hS hK => (padic_baker_two_three_specialized_primes S K hS hK).2.1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) S K e hK hlt
  · exact prime_pow_exclusion_of_profile (a := 5) (b := 11) (r := 3)
      isPrime_11 (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
      (fun S K hS hK => (padic_baker_two_three_specialized_primes S K hS hK).2.2.1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) S K e hK hlt
  · exact prime_pow_exclusion_of_profile (a := 11) (b := 26) (r := 3)
      isPrime_13 (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
      (fun S K hS hK => (padic_baker_two_three_specialized_primes S K hS hK).2.2.2.1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) S K e hK hlt
  · exact prime_pow_exclusion_of_profile (a := 5) (b := 13) (r := 3)
      isPrime_17 (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
      (fun S K hS hK => (padic_baker_two_three_specialized_primes S K hS hK).2.2.2.2.1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) S K e hK hlt
  · exact prime_pow_exclusion_of_profile (a := 10) (b := 27) (r := 3)
      isPrime_19 (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
      (fun S K hS hK => (padic_baker_two_three_specialized_primes S K hS hK).2.2.2.2.2.1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) S K e hK hlt
  · exact prime_pow_exclusion_of_profile (a := 7) (b := 20) (r := 3)
      isPrime_23 (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
      (fun S K hS hK => (padic_baker_two_three_specialized_primes S K hS hK).2.2.2.2.2.2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) S K e hK hlt

/-- Explicit effective `P`-smoothness cutoff `smoothCutoff P` for ANY finite set `P` of primes `≥ 5`. -/
def smoothWeight (P : Finset ℕ) : ℕ :=
  ∑ p ∈ P, 2 * (Nat.log 3 p + 1) * (192 * (p - 2) * (p - 1) + 1)

def smoothCutoff (P : Finset ℕ) : ℕ :=
  let A := smoothWeight P
  let m₁ := max 24 (2 * Nat.log 5 (A + 20) + 8)
  max 4 (A * m₁ ^ 2 + 18 * (2 * m₁ + 1) + 1)

private lemma natLog_mono_base_five {p S : ℕ} (h5 : 5 ≤ p) :
    Nat.log p S ≤ Nat.log 5 S := by
  by_cases hS : S = 0
  · simp [hS]
  apply Nat.le_log_of_pow_le (by decide : 1 < 5)
  calc 5 ^ Nat.log p S ≤ p ^ Nat.log p S := Nat.pow_le_pow_left h5 _
    _ ≤ S := Nat.pow_log_le_self p hS

/-- **Theorem 5.3 (`collatz_den_not_smooth_large`):** Effective unconditional `P`-smooth finiteness
theorem for `2^S - 3^K` over ANY finite set `P` of odd primes `≥ 5`:
for ALL `S, K ≥ 1` with `3^K < 2^S` and `smoothCutoff P ≤ S` (hence also for `smoothCutoff P ≤ K`),
`2^S - 3^K` is NOT `P`-smooth! -/
theorem collatz_den_not_smooth_large (P : Finset ℕ)
    (hP : ∀ p ∈ P, IsPrime p ∧ 5 ≤ p)
    (S K : ℕ) (hK : 1 ≤ K) (hlt : 3 ^ K < 2 ^ S) (hS : smoothCutoff P ≤ S) :
    ¬ IsSmoothOver P (2 ^ S - 3 ^ K) := by
  intro ⟨_, hprod⟩
  set A := smoothWeight P
  set L := Nat.log 5 (A + 20)
  set m₁ := max 24 (2 * L + 8)
  have hS4 : 4 ≤ S := le_trans (le_max_left _ _) hS
  have hS1 : 1 ≤ S := by omega
  have hKltS : K < S := ((collatz_den_archimedean_lower_bound S K hlt).2.2 hK).2
  have hmax_SK : max S K = S := max_eq_left hKltS.le
  -- Upper bound (2^S - 3^K)^2 ≤ 3 ^ (A * (max (Nat.log 5 S + 2) 24)^2)
  have hD2_le : (2 ^ S - 3 ^ K) ^ 2 ≤ 3 ^ (A * (max (Nat.log 5 S + 2) 24) ^ 2) := by
    rw [hprod, ← Finset.prod_pow]
    have hterm : ∀ p ∈ P,
        (p ^ padicVal p (2 ^ S - 3 ^ K)) ^ 2 ≤
          3 ^ (2 * (Nat.log 3 p + 1) * (192 * (p - 2) * (p - 1) + 1) *
            (max (Nat.log 5 S + 2) 24) ^ 2) := by
      intro p hp_mem
      obtain ⟨hp, h5⟩ := hP p hp_mem
      have hbp : p ≤ 3 ^ (Nat.log 3 p + 1) := (Nat.lt_pow_succ_log_self (by decide) p).le
      have hvp := padic_baker_two_three_all_primes hp h5 S K hS1 hK
      rw [hmax_SK] at hvp
      rw [padicVal_nat_eq_int p S K hlt]
      have hlog5 : Nat.log p S + 1 ≤ Nat.log 5 S + 2 := by
        have := natLog_mono_base_five (S := S) h5; omega
      have hve_le : padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K) ≤
          (192 * (p - 2) * (p - 1) + 1) * (max (Nat.log 5 S + 2) 24) ^ 2 :=
        hvp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (max_le_max hlog5 le_rfl) 2))
      rw [← pow_mul]
      calc p ^ (padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K) * 2)
          ≤ (3 ^ (Nat.log 3 p + 1)) ^ (padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K) * 2) :=
            Nat.pow_le_pow_left hbp _
        _ = 3 ^ ((Nat.log 3 p + 1) * (padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K) * 2)) :=
            (pow_mul _ _ _).symm
        _ ≤ 3 ^ (2 * (Nat.log 3 p + 1) * (192 * (p - 2) * (p - 1) + 1) *
              (max (Nat.log 5 S + 2) 24) ^ 2) := by
            apply Nat.pow_le_pow_right (by decide)
            have := Nat.mul_le_mul_left (2 * (Nat.log 3 p + 1)) hve_le
            linarith only [this]
    calc ∏ p ∈ P, (p ^ padicVal p (2 ^ S - 3 ^ K)) ^ 2
        ≤ ∏ p ∈ P, 3 ^ (2 * (Nat.log 3 p + 1) * (192 * (p - 2) * (p - 1) + 1) *
            (max (Nat.log 5 S + 2) 24) ^ 2) :=
          Finset.prod_le_prod hterm
      _ = 3 ^ (∑ p ∈ P, 2 * (Nat.log 3 p + 1) * (192 * (p - 2) * (p - 1) + 1) *
            (max (Nat.log 5 S + 2) 24) ^ 2) :=
          Finset.prod_pow_eq_pow_sum _ _ _
      _ = 3 ^ (A * (max (Nat.log 5 S + 2) 24) ^ 2) := by
          rw [← Finset.sum_mul]; rfl
  -- Combine with unified Archimedean bound 3^S ≤ S^18 * (2^S - 3^K)^2
  have harch := (collatz_den_archimedean_lower_bound S K hlt).2.1 hK hS4
  have hS_lt : S < 3 ^ (Nat.log 3 S + 1) := Nat.lt_pow_succ_log_self (by decide) S
  have h3S_lt : 3 ^ S < 3 ^ (A * (max (Nat.log 5 S + 2) 24) ^ 2 + 18 * (Nat.log 3 S + 1)) := by
    have hS18 : S ^ 18 < 3 ^ (18 * (Nat.log 3 S + 1)) := by
      calc S ^ 18 < (3 ^ (Nat.log 3 S + 1)) ^ 18 := Nat.pow_lt_pow_left hS_lt (by decide)
        _ = 3 ^ (18 * (Nat.log 3 S + 1)) := by rw [← pow_mul, mul_comm]
    have hD2_pos : 0 < (2 ^ S - 3 ^ K) ^ 2 := pow_pos (Nat.sub_pos_of_lt hlt) 2
    calc 3 ^ S ≤ S ^ 18 * (2 ^ S - 3 ^ K) ^ 2 := harch
      _ < 3 ^ (18 * (Nat.log 3 S + 1)) * 3 ^ (A * (max (Nat.log 5 S + 2) 24) ^ 2) :=
          lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hS18 hD2_pos) (Nat.mul_le_mul_left _ hD2_le)
      _ = 3 ^ (A * (max (Nat.log 5 S + 2) 24) ^ 2 + 18 * (Nat.log 3 S + 1)) := by
          rw [← pow_add, add_comm]
  have hexp_lt : S < A * (max (Nat.log 5 S + 2) 24) ^ 2 + 18 * (Nat.log 3 S + 1) :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp h3S_lt
  -- Contradict via quad_natLog_S_lt_linear!
  have hbase1 : A * m₁ ^ 2 + 18 * (2 * m₁ + 1) < 1 * smoothCutoff P := by
    have hdef : smoothCutoff P = max 4 (A * m₁ ^ 2 + 18 * (2 * m₁ + 1) + 1) := rfl
    rw [hdef]
    have : A * m₁ ^ 2 + 18 * (2 * m₁ + 1) + 1 ≤
        max 4 (A * m₁ ^ 2 + 18 * (2 * m₁ + 1) + 1) := le_max_right _ _
    omega
  have hbase2 : A * (m₁ + 1) ^ 2 + 18 * (2 * (m₁ + 1) + 1) < 1 * 5 ^ (m₁ - 1) := by
    rw [one_mul]
    have hA_lt : A + 20 < 5 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) (A + 20)
    by_cases hL : 2 * L + 8 ≤ 24
    · have hm24 : m₁ = 24 := max_eq_left hL
      rw [hm24]
      have hA_le : A < 5 ^ 9 := by
        have hL8 : L ≤ 8 := by omega
        exact lt_of_lt_of_le (by omega : A < A + 20)
          (hA_lt.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      have hnum : 5 ^ 9 * 25 ^ 2 + 18 * 51 < 5 ^ 23 := by norm_num
      change A * 25 ^ 2 + 18 * 51 < 5 ^ 23
      nlinarith only [hA_le, hnum]
    · have hm_eq : m₁ = 2 * L + 8 := max_eq_right (by omega)
      rw [hm_eq]
      have hq := (quad_aux_pow_five L).2
      have hLHS : A * (2 * L + 8 + 1) ^ 2 + 18 * (2 * (2 * L + 8 + 1) + 1) ≤
          (A + 20) * ((2 * L + 9) ^ 2 + 2 * (2 * L + 9) + 1) := by
        have h1 : 18 * (2 * (2 * L + 9) + 1) ≤ 20 * (2 * (2 * L + 9) + 1) := by omega
        nlinarith only [h1]
      have hRHS : 5 ^ (L + 1) * 5 ^ (L + 6) = 5 ^ (2 * L + 8 - 1) := by
        rw [← pow_add]; congr 1; omega
      have hpos_q : 0 < (2 * L + 9) ^ 2 + 2 * (2 * L + 9) + 1 := by omega
      calc A * (2 * L + 8 + 1) ^ 2 + 18 * (2 * (2 * L + 8 + 1) + 1)
          ≤ (A + 20) * ((2 * L + 9) ^ 2 + 2 * (2 * L + 9) + 1) := hLHS
        _ < 5 ^ (L + 1) * 5 ^ (L + 6) :=
            lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hA_lt hpos_q) (Nat.mul_le_mul_left _ hq)
        _ = 5 ^ (2 * L + 8 - 1) := hRHS
  have hcontra := quad_natLog_S_lt_linear (p := 5) (A := A) (B := 18) (r := 2) (a := 1)
    (t₀ := 24) (m₁ := m₁) (S₀ := smoothCutoff P)
    (by decide) (by decide) (le_max_left _ _) (le_trans (by decide) (le_max_left _ _))
    (by dsimp [smoothCutoff]; omega) hbase1 hbase2 S hS
  omega

/-- **Theorem 5.4 (`collatz_den_not_prime_pow_large_all_primes`):** Unconditional prime-power
denominator exclusion for EVERY odd prime `p ≥ 5`: `2^S - 3^K ≠ p^e` for all `S ≥ smoothCutoff {p}`
(and hence also for all `K ≥ smoothCutoff {p}`). -/
theorem collatz_den_not_prime_pow_large_all_primes {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p)
    (S K e : ℕ) (hK : 1 ≤ K) (hlt : 3 ^ K < 2 ^ S) (hS : smoothCutoff {p} ≤ S) :
    2 ^ S - 3 ^ K ≠ p ^ e := by
  intro heq
  apply collatz_den_not_smooth_large {p} (by intro q hq; simp at hq; subst hq; exact ⟨hp, h5⟩)
    S K hK hlt hS
  refine ⟨Nat.sub_pos_of_lt hlt, ?_⟩
  rw [Finset.prod_singleton, heq, padicVal_self_pow hp.1]

/-- Helper for sharp concrete `P`-smoothness exclusions using the 7 specialized bounds. -/
private lemma smooth_exclusion_concrete {P : Finset ℕ} {A S₀ : ℕ}
    (hS0 : 4 ≤ S₀)
    (hD2 : ∀ S K : ℕ, 1 ≤ K → 3 ^ K < 2 ^ S → IsSmoothOver P (2 ^ S - 3 ^ K) →
      ((2 ^ S - 3 ^ K) ^ 2) ^ 10 ≤ 3 ^ (A * (max (Nat.log 5 S + 2) 20) ^ 2))
    (h1 : A * 20 ^ 2 + 180 * (2 * 20 + 1) < 10 * S₀)
    (h2 : A * 21 ^ 2 + 180 * (2 * 21 + 1) < 10 * 5 ^ 19)
    (S K : ℕ) (hK : 1 ≤ K) (hlt : 3 ^ K < 2 ^ S) (hS : S₀ ≤ S) :
    ¬ IsSmoothOver P (2 ^ S - 3 ^ K) := by
  intro hsm
  have harch := (collatz_den_archimedean_lower_bound S K hlt).2.1 hK (le_trans hS0 hS)
  have hpow10 : (3 ^ S) ^ 10 ≤ (S ^ 18 * (2 ^ S - 3 ^ K) ^ 2) ^ 10 := Nat.pow_le_pow_left harch 10
  have hS_lt : S < 3 ^ (Nat.log 3 S + 1) := Nat.lt_pow_succ_log_self (by decide) S
  have hS180 : (S ^ 18) ^ 10 < 3 ^ (180 * (Nat.log 3 S + 1)) := by
    rw [← pow_mul]
    calc S ^ 180 < (3 ^ (Nat.log 3 S + 1)) ^ 180 := Nat.pow_lt_pow_left hS_lt (by decide)
      _ = 3 ^ (180 * (Nat.log 3 S + 1)) := by rw [← pow_mul, mul_comm]
  have hD2_10 := hD2 S K hK hlt hsm
  have hpos : 0 < ((2 ^ S - 3 ^ K) ^ 2) ^ 10 := pow_pos (pow_pos (Nat.sub_pos_of_lt hlt) 2) 10
  have h3_lt : 3 ^ (10 * S) < 3 ^ (A * (max (Nat.log 5 S + 2) 20) ^ 2 + 180 * (Nat.log 3 S + 1)) := by
    calc 3 ^ (10 * S) = (3 ^ S) ^ 10 := by rw [← pow_mul, mul_comm]
      _ ≤ (S ^ 18) ^ 10 * ((2 ^ S - 3 ^ K) ^ 2) ^ 10 := by rwa [mul_pow] at hpow10
      _ < 3 ^ (180 * (Nat.log 3 S + 1)) * 3 ^ (A * (max (Nat.log 5 S + 2) 20) ^ 2) :=
          lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hS180 hpos) (Nat.mul_le_mul_left _ hD2_10)
      _ = 3 ^ (A * (max (Nat.log 5 S + 2) 20) ^ 2 + 180 * (Nat.log 3 S + 1)) := by
          rw [← pow_add, add_comm]
  have hexp_lt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp h3_lt
  have hcontra := quad_natLog_S_lt_linear (p := 5) (A := A) (B := 180) (r := 2) (a := 10)
    (t₀ := 20) (m₁ := 20) (S₀ := S₀) (by decide) (by decide) le_rfl (by decide) (by omega) h1 h2 S hS
  omega

private lemma factor_pow20_le {p b10 cV t₀ S K : ℕ}
    (h5 : 5 ≤ p) (ht0 : t₀ ≤ 20) (hp10 : p ^ 10 ≤ 3 ^ b10)
    (hlt : 3 ^ K < 2 ^ S)
    (hvp : padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K) ≤ cV * (max (Nat.log p S + 2) t₀) ^ 2) :
    ((p ^ padicVal p (2 ^ S - 3 ^ K)) ^ 2) ^ 10 ≤
      3 ^ (2 * b10 * cV * (max (Nat.log 5 S + 2) 20) ^ 2) := by
  rw [padicVal_nat_eq_int p S K hlt, ← pow_mul, ← pow_mul,
    show padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K) * (2 * 10) =
      10 * (2 * padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K)) by ring, pow_mul]
  have hlog : Nat.log p S + 2 ≤ Nat.log 5 S + 2 :=
    Nat.add_le_add_right (natLog_mono_base_five h5) 2
  have hv2 : padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K) ≤
      cV * (max (Nat.log 5 S + 2) 20) ^ 2 :=
    hvp.trans (Nat.mul_le_mul_left cV (Nat.pow_le_pow_left (max_le_max hlog ht0) 2))
  calc (p ^ 10) ^ (2 * padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K))
      ≤ (3 ^ b10) ^ (2 * padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K)) := Nat.pow_le_pow_left hp10 _
    _ = 3 ^ (b10 * (2 * padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K))) := (pow_mul _ _ _).symm
    _ ≤ 3 ^ (2 * b10 * cV * (max (Nat.log 5 S + 2) 20) ^ 2) := by
        apply Nat.pow_le_pow_right (by decide)
        have := Nat.mul_le_mul_left (2 * b10) hv2
        linarith only [this]

/-- **Theorem 5.5 (`collatz_den_not_smooth_concrete_sets`):** Concrete effective `P`-smooth
denominator exclusions for:
1. `P = {5, 7}` (`S ≥ 2,907,379`),
2. `P = {5, 13, 23}` — ALL THREE stubborn T19 mod-24 classes combined (`S ≥ 6,513,939`),
3. `P = {5, 7, 11, 13}` (`S ≥ 6,384,499`),
4. `P = {5, 7, 11, 13, 17, 19, 23}` — ALL odd primes ≤ 23 (`S ≥ 23,122,979`)! -/
theorem collatz_den_not_smooth_concrete_sets (S K : ℕ) (hK : 1 ≤ K) (hlt : 3 ^ K < 2 ^ S) :
    (2907379 ≤ S → ¬ IsSmoothOver ({5, 7} : Finset ℕ) (2 ^ S - 3 ^ K)) ∧
    (6513939 ≤ S → ¬ IsSmoothOver ({5, 13, 23} : Finset ℕ) (2 ^ S - 3 ^ K)) ∧
    (6384499 ≤ S → ¬ IsSmoothOver ({5, 7, 11, 13} : Finset ℕ) (2 ^ S - 3 ^ K)) ∧
    (23122979 ≤ S → ¬ IsSmoothOver ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ) (2 ^ S - 3 ^ K)) := by
  have hf_all : ∀ S K : ℕ, 1 ≤ K → 3 ^ K < 2 ^ S →
      let T2 := (max (Nat.log 5 S + 2) 20) ^ 2
      ((5 ^ padicVal 5 (2 ^ S - 3 ^ K)) ^ 2) ^ 10 ≤ 3 ^ (43650 * T2) ∧
      ((7 ^ padicVal 7 (2 ^ S - 3 ^ K)) ^ 2) ^ 10 ≤ 3 ^ (29016 * T2) ∧
      ((11 ^ padicVal 11 (2 ^ S - 3 ^ K)) ^ 2) ^ 10 ≤ 3 ^ (50688 * T2) ∧
      ((13 ^ padicVal 13 (2 ^ S - 3 ^ K)) ^ 2) ^ 10 ≤ 3 ^ (36240 * T2) ∧
      ((17 ^ padicVal 17 (2 ^ S - 3 ^ K)) ^ 2) ^ 10 ≤ 3 ^ (100568 * T2) ∧
      ((19 ^ padicVal 19 (2 ^ S - 3 ^ K)) ^ 2) ^ 10 ≤ 3 ^ (234954 * T2) ∧
      ((23 ^ padicVal 23 (2 ^ S - 3 ^ K)) ^ 2) ^ 10 ≤ 3 ^ (82940 * T2) := by
    intro S K hK hlt
    have hKltS : K < S := ((collatz_den_archimedean_lower_bound S K hlt).2.2 hK).2
    have hS1 : 1 ≤ S := by omega
    have hmax : max S K = S := max_eq_left hKltS.le
    have hsp := padic_baker_two_three_specialized_primes S K hS1 hK
    rw [hmax] at hsp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact factor_pow20_le (p := 5) (b10 := 15) (cV := 1455) (t₀ := 20) (by decide) (by decide)
        (by norm_num) hlt hsp.1
    · exact factor_pow20_le (p := 7) (b10 := 18) (cV := 806) (t₀ := 16) (by decide) (by decide)
        (by norm_num) hlt hsp.2.1
    · exact factor_pow20_le (p := 11) (b10 := 22) (cV := 1152) (t₀ := 12) (by decide) (by decide)
        (by norm_num) hlt hsp.2.2.1
    · exact factor_pow20_le (p := 13) (b10 := 24) (cV := 755) (t₀ := 12) (by decide) (by decide)
        (by norm_num) hlt hsp.2.2.2.1
    · exact factor_pow20_le (p := 17) (b10 := 26) (cV := 1934) (t₀ := 12) (by decide) (by decide)
        (by norm_num) hlt hsp.2.2.2.2.1
    · exact factor_pow20_le (p := 19) (b10 := 27) (cV := 4351) (t₀ := 12) (by decide) (by decide)
        (by norm_num) hlt hsp.2.2.2.2.2.1
    · exact factor_pow20_le (p := 23) (b10 := 29) (cV := 1430) (t₀ := 12) (by decide) (by decide)
        (by norm_num) hlt hsp.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- {5, 7}: A = 43650 + 29016 = 72666
    intro hS
    refine smooth_exclusion_concrete (A := 72666) (S₀ := 2907379) (by decide) ?_ (by norm_num) (by norm_num) S K hK hlt hS
    intro S K hK hlt ⟨_, hprod⟩
    have hf := hf_all S K hK hlt
    rw [hprod]
    simp only [Finset.prod_insert, Finset.mem_singleton, Finset.prod_singleton,
      show (5 : ℕ) ≠ 7 by decide, not_false_eq_true, mul_pow]
    calc ((5 ^ padicVal 5 (2 ^ S - 3 ^ K)) ^ 2) ^ 10 * ((7 ^ padicVal 7 (2 ^ S - 3 ^ K)) ^ 2) ^ 10
        ≤ 3 ^ (43650 * (max (Nat.log 5 S + 2) 20) ^ 2) * 3 ^ (29016 * (max (Nat.log 5 S + 2) 20) ^ 2) :=
          Nat.mul_le_mul hf.1 hf.2.1
      _ = 3 ^ (72666 * (max (Nat.log 5 S + 2) 20) ^ 2) := by rw [← pow_add]; congr 1; ring
  · -- {5, 13, 23}: A = 43650 + 36240 + 82940 = 162830
    intro hS
    refine smooth_exclusion_concrete (A := 162830) (S₀ := 6513939) (by decide) ?_ (by norm_num) (by norm_num) S K hK hlt hS
    intro S K hK hlt ⟨_, hprod⟩
    have hf := hf_all S K hK hlt
    rw [hprod]
    have hmem1 : (5 : ℕ) ∉ ({13, 23} : Finset ℕ) := by decide
    have hmem2 : (13 : ℕ) ∉ ({23} : Finset ℕ) := by decide
    rw [Finset.prod_insert hmem1, Finset.prod_insert hmem2, Finset.prod_singleton,
      mul_pow, mul_pow, mul_pow, mul_pow]
    calc ((5 ^ padicVal 5 (2 ^ S - 3 ^ K)) ^ 2) ^ 10 *
          (((13 ^ padicVal 13 (2 ^ S - 3 ^ K)) ^ 2) ^ 10 *
            ((23 ^ padicVal 23 (2 ^ S - 3 ^ K)) ^ 2) ^ 10)
        ≤ 3 ^ (43650 * (max (Nat.log 5 S + 2) 20) ^ 2) *
          (3 ^ (36240 * (max (Nat.log 5 S + 2) 20) ^ 2) *
            3 ^ (82940 * (max (Nat.log 5 S + 2) 20) ^ 2)) :=
          Nat.mul_le_mul hf.1 (Nat.mul_le_mul hf.2.2.2.1 hf.2.2.2.2.2.2)
      _ = 3 ^ (162830 * (max (Nat.log 5 S + 2) 20) ^ 2) := by rw [← pow_add, ← pow_add]; congr 1; ring
  · -- {5, 7, 11, 13}: A = 43650 + 29016 + 50688 + 36240 = 159594
    intro hS
    refine smooth_exclusion_concrete (A := 159594) (S₀ := 6384499) (by decide) ?_ (by norm_num) (by norm_num) S K hK hlt hS
    intro S K hK hlt ⟨_, hprod⟩
    have hf := hf_all S K hK hlt
    rw [hprod]
    have hm1 : (5 : ℕ) ∉ ({7, 11, 13} : Finset ℕ) := by decide
    have hm2 : (7 : ℕ) ∉ ({11, 13} : Finset ℕ) := by decide
    have hm3 : (11 : ℕ) ∉ ({13} : Finset ℕ) := by decide
    rw [Finset.prod_insert hm1, Finset.prod_insert hm2, Finset.prod_insert hm3, Finset.prod_singleton,
      mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
    calc ((5 ^ padicVal 5 (2 ^ S - 3 ^ K)) ^ 2) ^ 10 *
          (((7 ^ padicVal 7 (2 ^ S - 3 ^ K)) ^ 2) ^ 10 *
            (((11 ^ padicVal 11 (2 ^ S - 3 ^ K)) ^ 2) ^ 10 *
              ((13 ^ padicVal 13 (2 ^ S - 3 ^ K)) ^ 2) ^ 10))
        ≤ 3 ^ (43650 * (max (Nat.log 5 S + 2) 20) ^ 2) *
          (3 ^ (29016 * (max (Nat.log 5 S + 2) 20) ^ 2) *
            (3 ^ (50688 * (max (Nat.log 5 S + 2) 20) ^ 2) *
              3 ^ (36240 * (max (Nat.log 5 S + 2) 20) ^ 2))) :=
          Nat.mul_le_mul hf.1 (Nat.mul_le_mul hf.2.1 (Nat.mul_le_mul hf.2.2.1 hf.2.2.2.1))
      _ = 3 ^ (159594 * (max (Nat.log 5 S + 2) 20) ^ 2) := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
  · -- {5, 7, 11, 13, 17, 19, 23}: A = 578056
    intro hS
    refine smooth_exclusion_concrete (A := 578056) (S₀ := 23122979) (by decide) ?_ (by norm_num) (by norm_num) S K hK hlt hS
    intro S K hK hlt ⟨_, hprod⟩
    have hf := hf_all S K hK hlt
    rw [hprod]
    have hm1 : (5 : ℕ) ∉ ({7, 11, 13, 17, 19, 23} : Finset ℕ) := by decide
    have hm2 : (7 : ℕ) ∉ ({11, 13, 17, 19, 23} : Finset ℕ) := by decide
    have hm3 : (11 : ℕ) ∉ ({13, 17, 19, 23} : Finset ℕ) := by decide
    have hm4 : (13 : ℕ) ∉ ({17, 19, 23} : Finset ℕ) := by decide
    have hm5 : (17 : ℕ) ∉ ({19, 23} : Finset ℕ) := by decide
    have hm6 : (19 : ℕ) ∉ ({23} : Finset ℕ) := by decide
    rw [Finset.prod_insert hm1, Finset.prod_insert hm2, Finset.prod_insert hm3,
      Finset.prod_insert hm4, Finset.prod_insert hm5, Finset.prod_insert hm6, Finset.prod_singleton,
      mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
      mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
    calc ((5 ^ padicVal 5 (2 ^ S - 3 ^ K)) ^ 2) ^ 10 *
          (((7 ^ padicVal 7 (2 ^ S - 3 ^ K)) ^ 2) ^ 10 *
            (((11 ^ padicVal 11 (2 ^ S - 3 ^ K)) ^ 2) ^ 10 *
              (((13 ^ padicVal 13 (2 ^ S - 3 ^ K)) ^ 2) ^ 10 *
                (((17 ^ padicVal 17 (2 ^ S - 3 ^ K)) ^ 2) ^ 10 *
                  (((19 ^ padicVal 19 (2 ^ S - 3 ^ K)) ^ 2) ^ 10 *
                    ((23 ^ padicVal 23 (2 ^ S - 3 ^ K)) ^ 2) ^ 10)))))
        ≤ 3 ^ (43650 * (max (Nat.log 5 S + 2) 20) ^ 2) *
          (3 ^ (29016 * (max (Nat.log 5 S + 2) 20) ^ 2) *
            (3 ^ (50688 * (max (Nat.log 5 S + 2) 20) ^ 2) *
              (3 ^ (36240 * (max (Nat.log 5 S + 2) 20) ^ 2) *
                (3 ^ (100568 * (max (Nat.log 5 S + 2) 20) ^ 2) *
                  (3 ^ (234954 * (max (Nat.log 5 S + 2) 20) ^ 2) *
                    3 ^ (82940 * (max (Nat.log 5 S + 2) 20) ^ 2)))))) :=
          Nat.mul_le_mul hf.1 (Nat.mul_le_mul hf.2.1 (Nat.mul_le_mul hf.2.2.1
            (Nat.mul_le_mul hf.2.2.2.1 (Nat.mul_le_mul hf.2.2.2.2.1
              (Nat.mul_le_mul hf.2.2.2.2.2.1 hf.2.2.2.2.2.2)))))
      _ = 3 ^ (578056 * (max (Nat.log 5 S + 2) 20) ^ 2) := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring

/-- **Theorem 5.6 (`collatz_iter_nontrivial_cycle_padic_and_smooth_exclusions`):** Direct bridge on
frozen `Collatz.iter`, combining T19's mod-24 classification with T20's `p`-adic Baker & `P`-smooth
finiteness theorems: every nontrivial odd periodic point (`n > 1`, `n % 2 = 1`,
`∃ t ≥ 1, Collatz.iter t n = n`) admits a Böhm–Sontacchi equation `(2^S - 3^K) * n = bohmNum K d`
whose denominator `D = 2^S - 3^K` satisfies:
1. T20's `O((log S)^2)` `p`-adic valuation bound for EVERY odd prime `p ≥ 5`;
2. T19's exact square / even-power / `5/8` mod-24 prime-power exclusions (`p % 24 ∉ {5, 13, 23}`);
3. T20's unconditional prime-power exclusion for EVERY prime `p ≥ 5` when `S ≥ smoothCutoff {p}`
   (and sharply for the stubborn T19 primes `p = 5, 13, 23` at `S ≥ 1746739, 514616, 1177352`);
4. T20's effective `P`-smoothness exclusion for ANY finite set `P` of odd primes `≥ 5` when
   `S ≥ smoothCutoff P` (and `{5, 13, 23}`-smoothness excluded for `S ≥ 6,513,939`)! -/
theorem collatz_iter_nontrivial_cycle_padic_and_smooth_exclusions
    (n : ℕ) (hn_odd : n % 2 = 1) (hn_gt : 1 < n)
    (hcyc : ∃ t : ℕ, 1 ≤ t ∧ Collatz.iter t n = n) :
    ∃ (S K : ℕ) (d : ℕ → ℕ),
      1 ≤ S ∧ 1 ≤ K ∧ 3 ^ K < 2 ^ S ∧
      (2 ^ S - 3 ^ K) * n = bohmNum K d ∧
      (∀ p : ℕ, IsPrime p → 5 ≤ p →
        padicVal p (2 ^ S - 3 ^ K) ≤
          (192 * (p - 2) * (p - 1) + 1) * (max (Nat.log p S + 1) 24) ^ 2) ∧
      (∀ p e : ℕ, IsPrime p → 1 ≤ e →
        p % 24 ≠ 5 → p % 24 ≠ 13 → p % 24 ≠ 23 → 2 ^ S - 3 ^ K ≠ p ^ e) ∧
      (∀ p e : ℕ, IsPrime p → 5 ≤ p → smoothCutoff {p} ≤ S → 2 ^ S - 3 ^ K ≠ p ^ e) ∧
      (∀ e : ℕ, (1746739 ≤ S → 2 ^ S - 3 ^ K ≠ 5 ^ e) ∧
        (514616 ≤ S → 2 ^ S - 3 ^ K ≠ 13 ^ e) ∧
        (1177352 ≤ S → 2 ^ S - 3 ^ K ≠ 23 ^ e)) ∧
      (∀ P : Finset ℕ, (∀ p ∈ P, IsPrime p ∧ 5 ≤ p) →
        smoothCutoff P ≤ S → ¬ IsSmoothOver P (2 ^ S - 3 ^ K)) ∧
      (6513939 ≤ S → ¬ IsSmoothOver ({5, 13, 23} : Finset ℕ) (2 ^ S - 3 ^ K)) := by
  obtain ⟨S, K, d, hS, hK, hpow, hdioph, _, _, h58⟩ :=
    collatz_iter_nontrivial_cycle_den_restrictions n hn_odd hn_gt hcyc
  have hKltS : K < S := ((collatz_den_archimedean_lower_bound S K hpow).2.2 hK).2
  have hmax_SK : max S K = S := max_eq_left hKltS.le
  refine ⟨S, K, d, hS, hK, hpow, hdioph, ?_, h58, ?_, ?_, ?_, ?_⟩
  · intro p hp h5
    rw [padicVal_nat_eq_int p S K hpow]
    simpa only [hmax_SK] using padic_baker_two_three_all_primes hp h5 S K hS hK
  · intro p e hp h5 hcut
    exact collatz_den_not_prime_pow_large_all_primes hp h5 S K e hK hpow hcut
  · intro e
    have hsp := collatz_den_not_prime_pow_specialized S K e hK hpow
    exact ⟨hsp.1.2, hsp.2.2.2.1.2, hsp.2.2.2.2.2.2.2⟩
  · intro P hP hcut
    exact collatz_den_not_smooth_large P hP S K hK hpow hcut
  · exact (collatz_den_not_smooth_concrete_sets S K hK hpow).2.1

/-! ### Section 5.2: Honest Red-Team Control Check (`3n + 1` vs `3n - 1`) and `t20_wall` -/

/-- One step of the `3n - 1` map (the standard sign-flip red-team control for Collatz). -/
def stepMinus (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n - 1

/-- `k`-fold iteration of the `3n - 1` map. -/
def iterMinus : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => iterMinus k (stepMinus n)

/-- **Theorem 5.7 (`t20_sign_blindness_control`):** Honest red-team control check!
1. Exact sign symmetry: `padicValInt p ((3 : ℤ)^K - (2 : ℤ)^S) = padicValInt p ((2 : ℤ)^S - (3 : ℤ)^K)`,
   so T20's `p`-adic Baker bound holds **identically** for `3n - 1` cycle denominators `3^K - 2^S`
   as for `3n + 1` denominators `2^S - 3^K`.
2. Yet `3n - 1` genuinely possesses nontrivial odd cycles: `n = 5` (period `5`, `3^2 - 2^3 = 1`)
   and `n = 17` (period `18`, `K = 7, S = 11`, with prime denominator `3^7 - 2^11 = 139`).
Hence `p`-adic Baker bounds on `v_p(2^S - 3^K)` are sign-blind and CANNOT by themselves exclude
nontrivial cycles of `3n + 1` without additional arithmetic input! -/
theorem t20_sign_blindness_control :
    (∀ p S K : ℕ, IsPrime p → 5 ≤ p → 1 ≤ S → 1 ≤ K →
      padicValInt p ((3 : ℤ) ^ K - (2 : ℤ) ^ S) = padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K) ∧
      padicValInt p ((3 : ℤ) ^ K - (2 : ℤ) ^ S) ≤
        (192 * (p - 2) * (p - 1) + 1) * (max (Nat.log p (max S K) + 1) 24) ^ 2) ∧
    (iterMinus 5 5 = 5 ∧ 3 ^ 2 - 2 ^ 3 = 1) ∧
    (iterMinus 18 17 = 17 ∧ 3 ^ 7 - 2 ^ 11 = 139 ∧ IsPrime 139) := by
  refine ⟨?_, ⟨by decide, by decide⟩, ⟨by decide, by decide, isPrime_of_decide (by norm_num)⟩⟩
  intro p S K hp h5 hS hK
  have hsym : padicValInt p ((3 : ℤ) ^ K - (2 : ℤ) ^ S) =
      padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K) := by
    rw [show (3 : ℤ) ^ K - (2 : ℤ) ^ S = -((2 : ℤ) ^ S - (3 : ℤ) ^ K) by ring, padicValInt_neg]
  exact ⟨hsym, hsym ▸ padic_baker_two_three_all_primes hp h5 S K hS hK⟩

/-- **Theorem 5.8 (`t20_wall_unbounded_prime_factor_growth`):** Exact characterization of what T20
DOES and DOES NOT achieve:
1. **What T20 proves (unbounded largest prime factor):** For EVERY bound `B : ℕ`, let `P_B` be the
   finite set of all primes `p ∈ [5, B]`. Then for every `S ≥ smoothCutoff P_B` (`1 ≤ K`, `3^K < 2^S`),
   `2^S - 3^K` CANNOT be `P_B`-smooth, so `2^S - 3^K` MUST have a prime divisor strictly larger than `B`!
2. **The honest `t20_wall`:** Because `v_p(2^S - 3^K)` is bounded only individually for each fixed
   prime `p`, T20 rules out bounded-prime-support (`P`-smooth) denominators, NOT composite
   denominators whose prime factorization spreads across many distinct large primes `p > B`
   (nor single large prime denominators like `3^7 - 2^11 = 139` in `3n - 1` or `2^5 - 3^2 = 23`). -/
theorem t20_wall_unbounded_prime_factor_growth (B : ℕ) :
    let P_B : Finset ℕ := (Finset.range (B + 1)).filter (fun p => Nat.Prime p ∧ 5 ≤ p)
    ∀ S K : ℕ, 1 ≤ K → 3 ^ K < 2 ^ S → smoothCutoff P_B ≤ S →
      ∃ q : ℕ, Nat.Prime q ∧ B < q ∧ q ∣ (2 ^ S - 3 ^ K) := by
  intro P_B S K hK hlt hS
  have hP_B : ∀ p ∈ P_B, IsPrime p ∧ 5 ≤ p := by
    intro p hp
    have hmem := (Finset.mem_filter.mp hp).2
    exact ⟨isPrime_of_natPrime hmem.1, hmem.2⟩
  have hnot_sm := collatz_den_not_smooth_large P_B hP_B S K hK hlt hS
  -- Suppose every prime factor q of D = 2^S - 3^K satisfies q ≤ B; then D is P_B-smooth!
  by_contra hall
  push Not at hall
  apply hnot_sm
  set D := 2 ^ S - 3 ^ K
  have hD_pos : 0 < D := Nat.sub_pos_of_lt hlt
  refine ⟨hD_pos, ?_⟩
  -- Every prime factor q of D satisfies q ≠ 2, q ≠ 3, hence 5 ≤ q, and q ≤ B, so q ∈ P_B!
  have h2_ndvd : ¬ (2 ∣ D) := by
    have hodd : D % 2 = 1 := by
      have hS1 : 1 ≤ S := by have := (collatz_den_archimedean_lower_bound S K hlt).2.2 hK; omega
      have h2e : 2 ^ S % 2 = 0 := by
        have : S = (S - 1) + 1 := by omega
        rw [this, pow_succ]; omega
      have h3o : 3 ^ K % 2 = 1 := by
        rw [Nat.pow_mod]
        norm_num
      have hadd : D + 3 ^ K = 2 ^ S := Nat.sub_add_cancel hlt.le
      omega
    omega
  have h3_ndvd : ¬ (3 ∣ D) := by
    intro h3D
    have h3K : 3 ∣ 3 ^ K := dvd_pow_self 3 (by omega)
    have hadd : D + 3 ^ K = 2 ^ S := Nat.sub_add_cancel hlt.le
    have h3_2S : 3 ∣ 2 ^ S := by rw [← hadd]; exact Nat.dvd_add h3D h3K
    have hcop : Nat.Coprime 3 (2 ^ S) := (by decide : Nat.Coprime 3 2).pow_right S
    have h1 := Nat.dvd_gcd (dvd_refl 3) h3_2S
    rw [hcop.gcd_eq_one] at h1
    exact (by decide : ¬ (3 ∣ 1)) h1
  -- Elementary strong-induction reconstruction D = ∏ p ∈ P_B, p ^ padicVal p D
  have hprod_smooth : ∀ m : ℕ, 0 < m → (∀ q : ℕ, Nat.Prime q → q ∣ m → q ∈ P_B) →
      m = ∏ p ∈ P_B, p ^ padicVal p m := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm_pos hm_pf
      by_cases hm1 : m = 1
      · subst hm1
        simp [padicVal_one]
      · set q := m.minFac
        have hqp : Nat.Prime q := Nat.minFac_prime hm1
        have hq_dvd : q ∣ m := Nat.minFac_dvd m
        have hq_mem : q ∈ P_B := hm_pf q hqp hq_dvd
        obtain ⟨u, hu_eq, hqu⟩ := padicVal_factor hqp.two_le hm_pos
        have hv_pos : 1 ≤ padicVal q m := (padicVal_dvd_iff hqp.two_le hm_pos).mp (by simpa using hq_dvd)
        have hu_pos : 0 < u := by
          rcases eq_or_lt_of_le (Nat.zero_le u) with rfl | hpos
          · simp at hu_eq; omega
          · exact hpos
        have hq_pow_gt : 1 < q ^ padicVal q m := by
          calc 1 < q := hqp.one_lt
            _ = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ padicVal q m := Nat.pow_le_pow_right hqp.pos hv_pos
        have hu_lt : u < m := by
          calc u = 1 * u := (one_mul u).symm
            _ < q ^ padicVal q m * u := Nat.mul_lt_mul_of_pos_right hq_pow_gt hu_pos
            _ = m := hu_eq.symm
        have hu_pf : ∀ r : ℕ, Nat.Prime r → r ∣ u → r ∈ P_B :=
          fun r hr hru => hm_pf r hr (hu_eq ▸ dvd_mul_of_dvd_right hru _)
        have hih := ih u hu_lt hu_pos hu_pf
        have hv_other : ∀ p ∈ P_B, p ≠ q → padicVal p m = padicVal p u := by
          intro p hp_mem hpq
          have hpp : Nat.Prime p := (Finset.mem_filter.mp hp_mem).2.1
          rw [hu_eq, padicVal_mul (isPrime_of_natPrime hpp) (pow_pos hqp.pos _) hu_pos,
            padicVal_pow (isPrime_of_natPrime hpp)]
          have hndvd : ¬ (p ∣ q) := fun hd => hpq ((hqp.eq_one_or_self_of_dvd p hd).resolve_left hpp.ne_one)
          have hvpq : padicVal p q = 0 := (padicVal_eq_iff hpp.two_le hqp.pos).2
            ⟨by simp, by simpa only [zero_add, pow_one] using hndvd⟩
          rw [hvpq, mul_zero, zero_add]
        have hv_qu : padicVal q u = 0 := (padicVal_eq_iff hqp.two_le hu_pos).2
          ⟨by simp, by simpa only [zero_add, pow_one] using hqu⟩
        rw [← Finset.mul_prod_erase P_B _ hq_mem]
        have hprod_eq : ∏ p ∈ P_B.erase q, p ^ padicVal p m = ∏ p ∈ P_B.erase q, p ^ padicVal p u := by
          apply Finset.prod_congr rfl
          intro p hp_er
          have hmem := Finset.mem_erase.mp hp_er
          rw [hv_other p hmem.2 hmem.1]
        rw [hprod_eq]
        have hu_split : u = q ^ padicVal q u * ∏ p ∈ P_B.erase q, p ^ padicVal p u := by
          rw [Finset.mul_prod_erase P_B (fun p => p ^ padicVal p u) hq_mem]
          exact hih
        rw [hv_qu, pow_zero, one_mul] at hu_split
        rw [← hu_split]
        exact hu_eq
  apply hprod_smooth D hD_pos
  intro q hqp hqd
  have hq_le_B : q ≤ B := by
    by_contra hgt
    exact hall q hqp (by omega) hqd
  have hq_ne2 : q ≠ 2 := fun h => h2_ndvd (h ▸ hqd)
  have hq_ne3 : q ≠ 3 := fun h => h3_ndvd (h ▸ hqd)
  have hq2 : 2 ≤ q := hqp.two_le
  have hq_ne4 : q ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hqp)
  have hq5 : 5 ≤ q := by omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hqp, hq5⟩

end Collatz.Theory.PadicBakerAndInterpolation

/-! ## Axiom Audit (Every Public Theorem) -/

#print axioms Collatz.Theory.PadicBakerAndInterpolation.det_pLocalDvd
#print axioms Collatz.Theory.PadicBakerAndInterpolation.mul_padicVal_factorial_le
#print axioms Collatz.Theory.PadicBakerAndInterpolation.one_add_mul_pow_prime_pow_dvd
#print axioms Collatz.Theory.PadicBakerAndInterpolation.exists_common_base_mod_pow
#print axioms Collatz.Theory.PadicBakerAndInterpolation.padic_exp_poly_det_dvd
#print axioms Collatz.Theory.PadicBakerAndInterpolation.twoLog_rect_grid_minor
#print axioms Collatz.Theory.PadicBakerAndInterpolation.padic_grid_leibniz_upper
#print axioms Collatz.Theory.PadicBakerAndInterpolation.padic_two_log_grid_contradiction
#print axioms Collatz.Theory.PadicBakerAndInterpolation.padic_baker_of_admissible_profile
#print axioms Collatz.Theory.PadicBakerAndInterpolation.padic_baker_principal_units_general
#print axioms Collatz.Theory.PadicBakerAndInterpolation.padic_baker_general_bases
#print axioms Collatz.Theory.PadicBakerAndInterpolation.padic_baker_two_three_all_primes
#print axioms Collatz.Theory.PadicBakerAndInterpolation.padic_baker_two_three_real_log
#print axioms Collatz.Theory.PadicBakerAndInterpolation.padic_baker_two_three_specialized_primes
#print axioms Collatz.Theory.PadicBakerAndInterpolation.padic_baker_beats_trivial_bound
#print axioms Collatz.Theory.PadicBakerAndInterpolation.collatz_den_archimedean_lower_bound
#print axioms Collatz.Theory.PadicBakerAndInterpolation.collatz_den_not_prime_pow_specialized
#print axioms Collatz.Theory.PadicBakerAndInterpolation.collatz_den_not_smooth_large
#print axioms Collatz.Theory.PadicBakerAndInterpolation.collatz_den_not_prime_pow_large_all_primes
#print axioms Collatz.Theory.PadicBakerAndInterpolation.collatz_den_not_smooth_concrete_sets
#print axioms Collatz.Theory.PadicBakerAndInterpolation.collatz_iter_nontrivial_cycle_padic_and_smooth_exclusions
#print axioms Collatz.Theory.PadicBakerAndInterpolation.t20_sign_blindness_control
#print axioms Collatz.Theory.PadicBakerAndInterpolation.t20_wall_unbounded_prime_factor_growth


