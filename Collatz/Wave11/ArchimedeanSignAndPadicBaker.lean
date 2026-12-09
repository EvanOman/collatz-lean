import Mathlib
import Collatz.Statement
import Collatz.Theory.SmoothPartsAndSUnits
import Collatz.Wave10.TwoAdicConjugacyAndTransfer

/-!
# Wave 11A — Archimedean Sign-Breaking, ABC / Mahler-(3/2) Reductions, and p-adic Valuation Coupling

This module formalizes three sign-sensitive, denominator-1 Diophantine pillars inside the
narrow corridor surviving the Wave 1–10 barriers:

1. **Pillar 1A (ABC Conjecture → Collatz):**
   Standard quantitative `ABCHypothesis ε C` applied to `(3^K, |2^S - 3^K|, max(2^S, 3^K))`,
   proof that the cycle-equation triple `(3^K x, C(a), 2^S x)` reduces primitively to
   `(3^K, 2^S - 3^K, 2^S)` (yielding no extra ABC leverage from `C(a)` alone), prime-power
   obstructions, **effective finiteness of 1-circuit cycles even for `ε = 1`**, **effective
   finiteness of `m`-circuit cycles for every fixed `m ≥ 1`** (via Hercher chaining + Simons–de Weger),
   and ABC-implied two-circuit smooth-part separation.

2. **Pillar 1B (Mahler's `3/2`-Problem & Ideal Waring → Collatz):**
   Exact 1-circuit fractional-part trapping `1 - {(3/2)^K} = ⌊(3/2)^K⌋ / (2^K a)` proving
   unconditionally that `IdealWaring K` forces any 1-circuit `3n+1` cycle to be trivial (`x = 1`),
   contrasted with an explicit `3n-1` countermodel (`K = 2, x = 5`, `{(3/2)^2} = 1/4`) that
   satisfies `IdealWaring 2` while cycling. Also formalizes Mahler `Z`-numbers and dual
   `Z`-numbers, proving their exact `+1`/`-1` ceiling/floor recursions, the no-consecutive-odd
   obstruction, and exact affine/base-`(2/3)` expansions.

3. **Pillar 2 (Unconditional Small-Denominator Classification `|2^S - 3^K| ≤ 23`):**
   Uses the kernel-verified exponent-48 Padé/Baker bound `two_three_power_gap_nat_refined` and
   Størmer/Catalan `consecutive_two_three_powers_iff` to classify ALL `(K, S)` with `1 ≤ K ≤ S`
   and `|2^S - 3^K| ≤ 23` on both signs, proving unconditionally that every positive integer cycle
   with `2^S - 3^K ≤ 23` is trivial (`n ∈ {1, 2}`), whereas negative integer cycles with
   `3^K - 2^S ≤ 23` realize `{-1}` and `{-5, -7, -10}` (with `-17` verified at `D = 139`).

4. **Pillar 3 (`p`-adic Valuation Coupling Extending T10):**
   Couples `v_p(2^S - 3^K)` with `v_p(num S w)` via LTE (`padicVal_collatz_denominator`),
   proves the exact cyclic rotation identity and `p`-adic rotation invariance, proves the exact
   block-concatenation 0th and 1st moment obstructions modulo `p^a` and `p^(2a)` (driving the
   LTE tower `p ∣ m`), proves the exact `m`-circuit `fallSum` telescoping identity and 1-circuit
   multiplicative-order coupling (`ord_{p^e}(2) ∣ L` and `ord_{p^e}(2/3) ∣ K`), and proves the
   general `ord_p(2/3)` periodic grouping identity (with the exact `p = 5` alternating-sum law).
-/

namespace Collatz.Wave11.ArchimedeanSignAndPadicBaker

open scoped BigOperators
open Finset
open Collatz.Theory
open Collatz.Theory.SmoothPartsAndSUnits
open Collatz.Wave10.TwoAdic

/-! ## Section 1: Radical and Quantitative ABC Conjecture (Pillar 1A) -/

/-- The radical (product of distinct prime factors) of a natural number. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

theorem rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem rad_one : rad 1 = 1 := by simp [rad]

theorem rad_dvd_self {n : ℕ} : rad n ∣ n := by
  unfold rad
  exact Nat.prod_primeFactors_dvd n

theorem rad_le_self {n : ℕ} (hn : 0 < n) : rad n ≤ n :=
  Nat.le_of_dvd hn rad_dvd_self

theorem rad_dvd_of_dvd {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) : rad a ∣ rad b := by
  unfold rad
  exact Finset.prod_dvd_prod_of_subset _ _ id (Nat.primeFactors_mono hab hb)

theorem rad_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) : rad a ≤ rad b :=
  Nat.le_of_dvd (rad_pos b) (rad_dvd_of_dvd hb hab)

theorem rad_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : rad (a * b) ≤ rad a * rad b := by
  unfold rad
  rw [Nat.primeFactors_mul ha hb]
  have hle : ∏ p ∈ a.primeFactors ∪ b.primeFactors, p ≤
      (∏ p ∈ a.primeFactors ∪ b.primeFactors, p) * ∏ p ∈ a.primeFactors ∩ b.primeFactors, p :=
    Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)
  rwa [Finset.prod_union_inter] at hle

theorem rad_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a.Coprime b) :
    rad (a * b) = rad a * rad b := by
  unfold rad
  rw [Nat.primeFactors_mul ha hb]
  exact Finset.prod_union (Nat.Coprime.disjoint_primeFactors h)

theorem rad_pow_of_pos (a : ℕ) {k : ℕ} (hk : 0 < k) : rad (a ^ k) = rad a := by
  unfold rad
  rw [Nat.primeFactors_pow a hk.ne']

theorem rad_prime {p : ℕ} (hp : p.Prime) : rad p = p := by
  unfold rad
  rw [hp.primeFactors, Finset.prod_singleton]

theorem rad_two_pow_mul_three_pow {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    rad (2 ^ a * 3 ^ b) = 6 := by
  have hcop : (2 ^ a).Coprime (3 ^ b) :=
    (by decide : Nat.Coprime 2 3).pow a b
  rw [rad_mul_of_coprime (by positivity) (by positivity) hcop,
    rad_pow_of_pos 2 ha, rad_pow_of_pos 3 hb,
    rad_prime Nat.prime_two, rad_prime Nat.prime_three]

private theorem two_not_dvd_pow_sub_pos {S K : ℕ} (hS : 0 < S) (hgt : 3 ^ K < 2 ^ S) :
    ¬ 2 ∣ 2 ^ S - 3 ^ K := by
  intro hd
  have h2s : 2 ∣ 2 ^ S := dvd_pow_self 2 hS.ne'
  have h3 : 2 ∣ 3 ^ K := by
    have hadd : 2 ^ S - 3 ^ K + 3 ^ K = 2 ^ S := Nat.sub_add_cancel hgt.le
    rw [← hadd] at h2s
    exact (Nat.dvd_add_right hd).mp h2s
  exact (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h3)

private theorem three_not_dvd_pow_sub_pos {S K : ℕ} (hK : 0 < K) (hgt : 3 ^ K < 2 ^ S) :
    ¬ 3 ∣ 2 ^ S - 3 ^ K := by
  intro hd
  have h3k : 3 ∣ 3 ^ K := dvd_pow_self 3 hK.ne'
  have h2 : 3 ∣ 2 ^ S := by
    have hadd : 2 ^ S - 3 ^ K + 3 ^ K = 2 ^ S := Nat.sub_add_cancel hgt.le
    exact hadd ▸ Nat.dvd_add hd h3k
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h2)

private theorem two_not_dvd_pow_sub_neg {S K : ℕ} (hS : 0 < S) (hgt : 2 ^ S < 3 ^ K) :
    ¬ 2 ∣ 3 ^ K - 2 ^ S := by
  intro hd
  have h2s : 2 ∣ 2 ^ S := dvd_pow_self 2 hS.ne'
  have h3 : 2 ∣ 3 ^ K := by
    have hadd : 3 ^ K - 2 ^ S + 2 ^ S = 3 ^ K := Nat.sub_add_cancel hgt.le
    exact hadd ▸ Nat.dvd_add hd h2s
  exact (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h3)

private theorem three_not_dvd_pow_sub_neg {S K : ℕ} (hK : 0 < K) (hgt : 2 ^ S < 3 ^ K) :
    ¬ 3 ∣ 3 ^ K - 2 ^ S := by
  intro hd
  have h3k : 3 ∣ 3 ^ K := dvd_pow_self 3 hK.ne'
  have h2 : 3 ∣ 2 ^ S := by
    have hadd : 3 ^ K - 2 ^ S + 2 ^ S = 3 ^ K := Nat.sub_add_cancel hgt.le
    rw [← hadd] at h3k
    exact (Nat.dvd_add_right hd).mp h3k
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h2)

private theorem coprime_three_pow_sub_pos {S K : ℕ} (hgt : 3 ^ K < 2 ^ S) :
    (3 ^ K).Coprime (2 ^ S - 3 ^ K) := by
  have hcop : (3 ^ K).Coprime (2 ^ S) := (by decide : Nat.Coprime 3 2).pow K S
  refine Nat.coprime_of_dvd fun p hp h3 hd => ?_
  have h2 : p ∣ 2 ^ S := by
    have hadd : 2 ^ S - 3 ^ K + 3 ^ K = 2 ^ S := Nat.sub_add_cancel hgt.le
    exact hadd ▸ Nat.dvd_add hd h3
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd h3 h2)

private theorem coprime_two_pow_sub_neg {S K : ℕ} (hgt : 2 ^ S < 3 ^ K) :
    (2 ^ S).Coprime (3 ^ K - 2 ^ S) := by
  have hcop : (2 ^ S).Coprime (3 ^ K) := (by decide : Nat.Coprime 2 3).pow S K
  refine Nat.coprime_of_dvd fun p hp h2 hd => ?_
  have h3 : p ∣ 3 ^ K := by
    have hadd : 3 ^ K - 2 ^ S + 2 ^ S = 3 ^ K := Nat.sub_add_cancel hgt.le
    exact hadd ▸ Nat.dvd_add hd h2
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd h2 h3)

/-- Exact radical of the positive Collatz ABC triple `(3^K, 2^S - 3^K, 2^S)`. -/
theorem rad_collatz_triple_pos {S K : ℕ} (hS : 0 < S) (hK : 0 < K) (hgt : 3 ^ K < 2 ^ S) :
    rad (3 ^ K * (2 ^ S - 3 ^ K) * 2 ^ S) = 6 * rad (2 ^ S - 3 ^ K) := by
  have hsub : 2 ^ S - 3 ^ K ≠ 0 := by omega
  have h2 : (2 ^ S).Coprime (2 ^ S - 3 ^ K) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (two_not_dvd_pow_sub_pos hS hgt)).pow_left S
  have h3 : (3 ^ K).Coprime (2 ^ S - 3 ^ K) :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr (three_not_dvd_pow_sub_pos hK hgt)).pow_left K
  have h6 : (2 ^ S * 3 ^ K).Coprime (2 ^ S - 3 ^ K) := h2.mul_left h3
  rw [show 3 ^ K * (2 ^ S - 3 ^ K) * 2 ^ S = (2 ^ S * 3 ^ K) * (2 ^ S - 3 ^ K) by ring,
    rad_mul_of_coprime (by positivity) hsub h6, rad_two_pow_mul_three_pow hS hK]

/-- Exact radical of the negative Collatz ABC triple `(2^S, 3^K - 2^S, 3^K)`. -/
theorem rad_collatz_triple_neg {S K : ℕ} (hS : 0 < S) (hK : 0 < K) (hgt : 2 ^ S < 3 ^ K) :
    rad (2 ^ S * (3 ^ K - 2 ^ S) * 3 ^ K) = 6 * rad (3 ^ K - 2 ^ S) := by
  have hsub : 3 ^ K - 2 ^ S ≠ 0 := by omega
  have h2 : (2 ^ S).Coprime (3 ^ K - 2 ^ S) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (two_not_dvd_pow_sub_neg hS hgt)).pow_left S
  have h3 : (3 ^ K).Coprime (3 ^ K - 2 ^ S) :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr (three_not_dvd_pow_sub_neg hK hgt)).pow_left K
  have h6 : (2 ^ S * 3 ^ K).Coprime (3 ^ K - 2 ^ S) := h2.mul_left h3
  rw [show 2 ^ S * (3 ^ K - 2 ^ S) * 3 ^ K = (2 ^ S * 3 ^ K) * (3 ^ K - 2 ^ S) by ring,
    rad_mul_of_coprime (by positivity) hsub h6, rad_two_pow_mul_three_pow hS hK]

/-- Quantitative ABC hypothesis: for all coprime positive `a, b` with `a + b = c`,
`c ≤ C · rad(a · b · c)^(1 + ε)`. -/
def ABCHypothesis (ε C : ℝ) : Prop :=
  0 < ε ∧ 0 < C ∧
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ C * (rad (a * b * c) : ℝ) ^ (1 + ε)

/-- Direct ABC bound on the positive Collatz denominator `2^S - 3^K`. -/
theorem abc_collatz_denom_pos {ε C : ℝ} (habc : ABCHypothesis ε C) {S K : ℕ}
    (hS : 0 < S) (hK : 0 < K) (hgt : 3 ^ K < 2 ^ S) :
    (2 : ℝ) ^ S ≤ C * (6 * (rad (2 ^ S - 3 ^ K) : ℝ)) ^ (1 + ε) := by
  have h := habc.2.2 (3 ^ K) (2 ^ S - 3 ^ K) (2 ^ S) (by positivity) (by omega)
    (coprime_three_pow_sub_pos hgt) (Nat.add_sub_of_le hgt.le)
  rw [rad_collatz_triple_pos hS hK hgt] at h
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul] using h

/-- Direct ABC bound on the negative Collatz denominator `3^K - 2^S`. -/
theorem abc_collatz_denom_neg {ε C : ℝ} (habc : ABCHypothesis ε C) {S K : ℕ}
    (hS : 0 < S) (hK : 0 < K) (hgt : 2 ^ S < 3 ^ K) :
    (3 : ℝ) ^ K ≤ C * (6 * (rad (3 ^ K - 2 ^ S) : ℝ)) ^ (1 + ε) := by
  have h := habc.2.2 (2 ^ S) (3 ^ K - 2 ^ S) (3 ^ K) (by positivity) (by omega)
    (coprime_two_pow_sub_neg hgt) (Nat.add_sub_of_le hgt.le)
  rw [rad_collatz_triple_neg hS hK hgt] at h
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul] using h

/-- Gap consequence of ABC: `2^S ≤ C · (6 (2^S - 3^K))^(1 + ε)`. -/
theorem abc_collatz_gap_pos {ε C : ℝ} (habc : ABCHypothesis ε C) {S K : ℕ}
    (hS : 0 < S) (hK : 0 < K) (hgt : 3 ^ K < 2 ^ S) :
    (2 : ℝ) ^ S ≤ C * (6 * ((2 ^ S - 3 ^ K : ℕ) : ℝ)) ^ (1 + ε) := by
  have h := abc_collatz_denom_pos habc hS hK hgt
  have hrad : (rad (2 ^ S - 3 ^ K) : ℝ) ≤ ((2 ^ S - 3 ^ K : ℕ) : ℝ) := by
    exact_mod_cast rad_le_self (by omega)
  refine h.trans ?_
  gcongr
  · exact habc.2.1.le
  · linarith [habc.1]

/-- Prime-power denominator obstruction under ABC: if `2^S - 3^K = p^e` (`e ≥ 1`), then
`2^S ≤ C · (6 p)^(1 + ε)`, which forces `S` bounded whenever `e ≥ 2` and `ε < 1`. -/
theorem abc_prime_pow_denom_bound {ε C : ℝ} (habc : ABCHypothesis ε C) {S K p e : ℕ}
    (hS : 0 < S) (hK : 0 < K) (hp : p.Prime) (he : 1 ≤ e) (hgt : 3 ^ K < 2 ^ S)
    (hd : 2 ^ S - 3 ^ K = p ^ e) :
    (2 : ℝ) ^ S ≤ C * (6 * (p : ℝ)) ^ (1 + ε) := by
  have h := abc_collatz_denom_pos habc hS hK hgt
  rw [hd, rad_pow_of_pos p he, rad_prime hp] at h
  exact h

/-- If `2^S - 3^K = p^e` with `e ≥ 2` and `ε < 1`, ABC bounds `2^((1 - ε) S / 2)` by a constant. -/
theorem abc_square_prime_pow_denom_bound {ε C : ℝ} (habc : ABCHypothesis ε C) {S K p e : ℕ}
    (hS : 0 < S) (hK : 0 < K) (hp : p.Prime) (he : 2 ≤ e) (hgt : 3 ^ K < 2 ^ S)
    (hd : 2 ^ S - 3 ^ K = p ^ e) :
    (2 : ℝ) ^ (((1 - ε) / 2) * (S : ℝ)) ≤ C * (6 : ℝ) ^ (1 + ε) := by
  have h := abc_prime_pow_denom_bound habc hS hK hp (by omega) hgt hd
  have hp2 : (p : ℝ) ^ 2 ≤ (2 : ℝ) ^ S := by
    have hnat : p ^ 2 ≤ 2 ^ S := calc
      p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
      _ = 2 ^ S - 3 ^ K := hd.symm
      _ ≤ 2 ^ S := Nat.sub_le _ _
    exact_mod_cast hnat
  have hp_le : (p : ℝ) ≤ (2 : ℝ) ^ ((S : ℝ) / 2) := by
    have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have h1 : (p : ℝ) = ((p : ℝ) ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
      norm_num
    rw [h1]
    calc ((p : ℝ) ^ 2) ^ (1 / 2 : ℝ)
        ≤ ((2 : ℝ) ^ S) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hp2 (by norm_num)
      _ = (2 : ℝ) ^ ((S : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
  have h1e : 0 ≤ 1 + ε := by linarith [habc.1]
  have hbound : (2 : ℝ) ^ (S : ℝ) ≤ C * (6 : ℝ) ^ (1 + ε) * (2 : ℝ) ^ (((1 + ε) / 2) * (S : ℝ)) := by
    calc (2 : ℝ) ^ (S : ℝ)
        = (2 : ℝ) ^ S := Real.rpow_natCast 2 S
      _ ≤ C * (6 * (p : ℝ)) ^ (1 + ε) := h
      _ = C * ((6 : ℝ) ^ (1 + ε) * (p : ℝ) ^ (1 + ε)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]
      _ ≤ C * ((6 : ℝ) ^ (1 + ε) * ((2 : ℝ) ^ ((S : ℝ) / 2)) ^ (1 + ε)) := by
          gcongr
          exact habc.2.1.le
      _ = C * (6 : ℝ) ^ (1 + ε) * (2 : ℝ) ^ (((1 + ε) / 2) * (S : ℝ)) := by
          rw [← Real.rpow_mul (by norm_num)]; ring_nf
  have hmul : (2 : ℝ) ^ (((1 - ε) / 2) * (S : ℝ)) * (2 : ℝ) ^ (((1 + ε) / 2) * (S : ℝ)) =
      (2 : ℝ) ^ (S : ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (((1 + ε) / 2) * (S : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  exact le_of_mul_le_mul_right (hmul.symm ▸ hbound) hpos2

/-- **Collapse of direct ABC on the cycle equation:** for any integer cycle `(2^S - 3^K) * x = C`,
the triple `(3^K * x, C, 2^S * x)` has GCD equal to `x`, so dividing out the GCD recovers
identically `(3^K, 2^S - 3^K, 2^S)`. Thus applying ABC directly to `3^K x + C = 2^S x` yields
zero extra information beyond `(3^K, 2^S - 3^K, 2^S)`. -/
theorem cycle_equation_primitive_triple {S K x C : ℕ} (hx : 0 < x) (hgt : 3 ^ K < 2 ^ S)
    (heq : (2 ^ S - 3 ^ K) * x = C) :
    Nat.gcd (3 ^ K * x) C = x ∧
    (3 ^ K * x) / x = 3 ^ K ∧
    C / x = 2 ^ S - 3 ^ K ∧
    (2 ^ S * x) / x = 2 ^ S := by
  have hcop : (3 ^ K).Coprime (2 ^ S - 3 ^ K) := coprime_three_pow_sub_pos hgt
  refine ⟨?_, Nat.mul_div_cancel _ hx, ?_, Nat.mul_div_cancel _ hx⟩
  · rw [← heq, Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
  · rw [← heq, Nat.mul_div_cancel _ hx]

private lemma exists_pow_gt_real {B r : ℝ} (hr : 1 < r) :
    ∃ N : ℕ, B < r ^ N := by
  have hd : 0 < r - 1 := sub_pos.mpr hr
  obtain ⟨N, hN⟩ := exists_nat_gt (B / (r - 1))
  refine ⟨N, ?_⟩
  have hbern : 1 + (N : ℝ) * (r - 1) ≤ r ^ N := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ r - 1 by linarith) N
    rwa [add_sub_cancel] at this
  have hBN : B < (N : ℝ) * (r - 1) := (div_lt_iff₀ hd).mp hN
  linarith

/-- Upper bound on the denominator of a 1-circuit Collatz cycle: `2^K (2^(K+L) - 3^K) ≤ 2 · 3^K`. -/
theorem one_circuit_denom_upper {c : Circuit} {x : ℕ} (hc : c.Fits x x) :
    2 ^ c.rise * (2 ^ (c.rise + c.fall) - 3 ^ c.rise) ≤ 2 * 3 ^ c.rise := by
  have haff := hc.affine
  obtain ⟨a, hr, _, hx, _, _⟩ := hc
  have ha : 0 < a := by cases a with | zero => simp at hx | succ => omega
  have hsub : (2 ^ (c.rise + c.fall) - 3 ^ c.rise) * x = 3 ^ c.rise - 2 ^ c.rise := by
    rw [Nat.sub_mul]; omega
  have h2x : 2 ^ c.rise ≤ 2 * x := by
    have h2r : 2 ≤ 2 ^ c.rise := Nat.pow_le_pow_right (by decide : 0 < 2) hr
    have hxa : 2 ^ c.rise ≤ x + 1 := hx ▸ Nat.le_mul_of_pos_right _ ha
    omega
  calc 2 ^ c.rise * (2 ^ (c.rise + c.fall) - 3 ^ c.rise)
      ≤ (2 * x) * (2 ^ (c.rise + c.fall) - 3 ^ c.rise) := Nat.mul_le_mul_right _ h2x
    _ = 2 * ((2 ^ (c.rise + c.fall) - 3 ^ c.rise) * x) := by ring
    _ = 2 * (3 ^ c.rise - 2 ^ c.rise) := by rw [hsub]
    _ ≤ 2 * 3 ^ c.rise := Nat.mul_le_mul_left 2 (Nat.sub_le _ _)

/-- **ABC exponential bound on 1-circuit cycles:** even for `ε = 1` (`4/3 > 1`), ABC bounds
`(2^(1+ε) / 3^ε)^K ≤ C · 12^(1+ε)`. -/
theorem abc_one_circuit_exp_bound {ε C : ℝ} (habc : ABCHypothesis ε C) {c : Circuit} {x : ℕ}
    (hc : c.Fits x x) :
    ((2 : ℝ) ^ (1 + ε) / (3 : ℝ) ^ ε) ^ c.rise ≤ C * (12 : ℝ) ^ (1 + ε) := by
  have haff := hc.affine
  have hnat := one_circuit_denom_upper hc
  obtain ⟨a, hr, hf, hx, _, _⟩ := hc
  have hgt : 3 ^ c.rise < 2 ^ (c.rise + c.fall) := by
    have h32 : 2 ^ c.rise < 3 ^ c.rise := Nat.pow_lt_pow_left (by decide : 2 < 3) hr.ne'
    have hxpos : 0 < x := by
      have ha : 0 < a := by cases a with | zero => simp at hx | succ => omega
      have h2r : 2 ≤ 2 ^ c.rise := Nat.pow_le_pow_right (by decide : 0 < 2) hr
      have : 2 ^ c.rise ≤ x + 1 := hx ▸ Nat.le_mul_of_pos_right _ ha
      omega
    exact Nat.lt_of_mul_lt_mul_right (a := x) (by omega)
  have hgap := abc_collatz_gap_pos habc (by omega : 0 < c.rise + c.fall) hr hgt
  have hup : ((2 ^ (c.rise + c.fall) - 3 ^ c.rise : ℕ) : ℝ) ≤
      2 * (3 : ℝ) ^ c.rise / (2 : ℝ) ^ c.rise := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ c.rise)]
    have hcast : ((2 ^ c.rise * (2 ^ (c.rise + c.fall) - 3 ^ c.rise) : ℕ) : ℝ) ≤
        ((2 * 3 ^ c.rise : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith
  have h3lt : (3 : ℝ) ^ c.rise ≤ (2 : ℝ) ^ (c.rise + c.fall) := by exact_mod_cast hgt.le
  have h1e : 0 ≤ 1 + ε := by linarith [habc.1]
  have hmain : (3 : ℝ) ^ c.rise ≤
      C * (12 : ℝ) ^ (1 + ε) * ((3 : ℝ) / 2) ^ ((1 + ε) * (c.rise : ℝ)) := by
    calc (3 : ℝ) ^ c.rise
        ≤ (2 : ℝ) ^ (c.rise + c.fall) := h3lt
      _ ≤ C * (6 * ((2 ^ (c.rise + c.fall) - 3 ^ c.rise : ℕ) : ℝ)) ^ (1 + ε) := hgap
      _ ≤ C * (6 * (2 * (3 : ℝ) ^ c.rise / (2 : ℝ) ^ c.rise)) ^ (1 + ε) := by
          gcongr; exact habc.2.1.le
      _ = C * (12 * ((3 : ℝ) / 2) ^ c.rise) ^ (1 + ε) := by
          congr 2; rw [div_pow]; ring
      _ = C * ((12 : ℝ) ^ (1 + ε) * (((3 : ℝ) / 2) ^ c.rise) ^ (1 + ε)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]
      _ = C * (12 : ℝ) ^ (1 + ε) * ((3 : ℝ) / 2) ^ ((1 + ε) * (c.rise : ℝ)) := by
          rw [← Real.rpow_natCast ((3 : ℝ) / 2), ← Real.rpow_mul (by norm_num), mul_comm (c.rise : ℝ),
            mul_assoc]
  have hpow_eq : ((2 : ℝ) ^ (1 + ε) / (3 : ℝ) ^ ε) ^ c.rise *
      ((3 : ℝ) / 2) ^ ((1 + ε) * (c.rise : ℝ)) = (3 : ℝ) ^ c.rise := by
    rw [div_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 + ε)), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((3 : ℝ) ^ ε), ← Real.rpow_mul (by norm_num),
      Real.div_rpow (by norm_num) (by norm_num),
      div_mul_div_comm, mul_comm ((2 : ℝ) ^ ((1 + ε) * (c.rise : ℝ))),
      mul_div_mul_right _ _ (Real.rpow_pos_of_pos (by norm_num) _).ne',
      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 3)]
    have hexp : (1 + ε) * (c.rise : ℝ) - ε * (c.rise : ℝ) = (c.rise : ℝ) := by ring
    rw [hexp, Real.rpow_natCast]
  have hpos : (0 : ℝ) < ((3 : ℝ) / 2) ^ ((1 + ε) * (c.rise : ℝ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  exact le_of_mul_le_mul_right (hpow_eq.symm ▸ hmain) hpos

/-- **ABC implies effective finiteness of 1-circuit Collatz cycles** for every `ε` with
`3^ε < 2^(1 + ε)` (i.e. `ε < log 2 / log (3/2) ≈ 1.7095`, in particular `ε = 1` suffices). -/
theorem abc_one_circuit_finite {ε C : ℝ} (habc : ABCHypothesis ε C)
    (hε : (3 : ℝ) ^ ε < (2 : ℝ) ^ (1 + ε)) :
    ∃ Kmax : ℕ, ∀ {c : Circuit} {x : ℕ}, c.Fits x x → c.rise ≤ Kmax := by
  let r : ℝ := (2 : ℝ) ^ (1 + ε) / (3 : ℝ) ^ ε
  have hr : 1 < r := (one_lt_div (Real.rpow_pos_of_pos (by norm_num) _)).mpr hε
  obtain ⟨Kmax, hKmax⟩ := exists_pow_gt_real (B := C * (12 : ℝ) ^ (1 + ε) + 1) hr
  refine ⟨Kmax, fun {c x} hc => ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 := abc_one_circuit_exp_bound habc hc
  have h2 : r ^ Kmax ≤ r ^ c.rise := pow_le_pow_right₀ hr.le hlt.le
  linarith

private lemma nat_pow_sub_le_two_mul {N m : ℕ} (hm : 0 < m) (hN : 2 * m ≤ N) :
    ((N + 1 : ℕ) : ℝ) ^ m - (N : ℝ) ^ m ≤ 2 * (m : ℝ) * (N : ℝ) ^ (m - 1) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hdiv : ((N + 1 : ℕ) : ℝ) ^ m / (N : ℝ) ^ m ≤ 1 + 2 * (m : ℝ) / (N : ℝ) := by
    rw [← div_pow, Nat.cast_add, Nat.cast_one, add_div, div_self hNpos.ne']
    have hx : (1 : ℝ) / N ≤ 1 / (2 * m) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast hN
    -- Bernoulli/geometric upper bound: (1 + 1/N)^m ≤ 1 + 2m/N when N ≥ 2m
    have hstep : ∀ k ≤ m, (1 + (1 : ℝ) / N) ^ k ≤ 1 + 2 * (k : ℝ) / N := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have ih' := ih (by omega)
        have hkm : (2 * (k : ℝ)) / N ≤ 1 := by
          rw [div_le_one hNpos]
          have : 2 * k ≤ N := by omega
          exact_mod_cast this
        calc (1 + (1 : ℝ) / N) ^ (k + 1)
            = (1 + (1 : ℝ) / N) ^ k * (1 + (1 : ℝ) / N) := pow_succ _ _
          _ ≤ (1 + 2 * (k : ℝ) / N) * (1 + (1 : ℝ) / N) :=
              mul_le_mul_of_nonneg_right ih' (by positivity)
          _ = 1 + 2 * ((k : ℝ) + 1) / N + (2 * (k : ℝ) / N - 1) * (1 / N) := by ring
          _ ≤ 1 + 2 * ((k : ℝ) + 1) / N := by
              have : (2 * (k : ℝ) / N - 1) * (1 / N) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
              linarith
          _ = 1 + 2 * ((k + 1 : ℕ) : ℝ) / N := by push_cast; ring
    exact hstep m le_rfl
  have hmul := (div_le_iff₀ (pow_pos hNpos m)).mp hdiv
  have hpow : (N : ℝ) ^ m = (N : ℝ) * (N : ℝ) ^ (m - 1) := by
    cases m with
    | zero => omega
    | succ m' => simp [pow_succ']
  have hrhs : (1 + 2 * (m : ℝ) / N) * (N : ℝ) ^ m = (N : ℝ) ^ m + 2 * (m : ℝ) * (N : ℝ) ^ (m - 1) := by
    rw [add_mul, one_mul, hpow]
    field_simp
  linarith

/-- **ABC `m`-circuit trade-off:** for any `m`-circuit cycle with minimum valley `N ≥ 2m`,
`N^(1 + ε) ≤ C · (12 m)^(1 + ε) · (2^S)^ε`. -/
theorem abc_m_circuit_tradeoff {ε C : ℝ} (habc : ABCHypothesis ε C) {x N : ℕ} {cs : List Circuit}
    (hp : CircuitPath x cs x) (hne : cs ≠ []) (hN : 0 < N) (hN2 : 2 * cs.length ≤ N)
    (floor : ∀ v ∈ circuitValleys x cs, N ≤ v) :
    (N : ℝ) ^ (1 + ε) ≤ C * (12 * (cs.length : ℝ)) ^ (1 + ε) * ((2 : ℝ) ^ circuitSteps cs) ^ ε := by
  have hm : 0 < cs.length := List.length_pos_of_ne_nil hne
  have hcb := hp.count_bounds
  have hK : 0 < circuitOdds cs := by omega
  have hS : 0 < circuitSteps cs := by omega
  have hel := hp.eliahou_bounds hne hN floor
  have hgt : 3 ^ circuitOdds cs < 2 ^ circuitSteps cs := hel.1
  have hrat := hp.circuit_ratio_bound hne hN floor
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hdiff_le : ((2 ^ circuitSteps cs - 3 ^ circuitOdds cs : ℕ) : ℝ) ≤
      2 * (cs.length : ℝ) * (2 : ℝ) ^ circuitSteps cs / (N : ℝ) := by
    have h1 : ((2 ^ circuitSteps cs - 3 ^ circuitOdds cs : ℕ) : ℝ) * (N : ℝ) ^ cs.length ≤
        (3 : ℝ) ^ circuitOdds cs * (((N + 1 : ℕ) : ℝ) ^ cs.length - (N : ℝ) ^ cs.length) := by
      have hcast : ((2 ^ circuitSteps cs * N ^ cs.length : ℕ) : ℝ) <
          ((3 ^ circuitOdds cs * (N + 1) ^ cs.length : ℕ) : ℝ) := by exact_mod_cast hrat
      push_cast at hcast
      rw [Nat.cast_sub hgt.le]
      push_cast
      linarith
    have h2 := nat_pow_sub_le_two_mul hm hN2
    have h3 : (3 : ℝ) ^ circuitOdds cs ≤ (2 : ℝ) ^ circuitSteps cs := by exact_mod_cast hgt.le
    have hpow : (N : ℝ) ^ cs.length = (N : ℝ) * (N : ℝ) ^ (cs.length - 1) := by
      cases hlen : cs.length with
      | zero => omega
      | succ m' => simp [pow_succ']
    have hcomb : ((2 ^ circuitSteps cs - 3 ^ circuitOdds cs : ℕ) : ℝ) * (N : ℝ) *
        (N : ℝ) ^ (cs.length - 1) ≤
        2 * (cs.length : ℝ) * (2 : ℝ) ^ circuitSteps cs * (N : ℝ) ^ (cs.length - 1) := by
      calc ((2 ^ circuitSteps cs - 3 ^ circuitOdds cs : ℕ) : ℝ) * (N : ℝ) * (N : ℝ) ^ (cs.length - 1)
          = ((2 ^ circuitSteps cs - 3 ^ circuitOdds cs : ℕ) : ℝ) * (N : ℝ) ^ cs.length := by
              rw [hpow]; ring
        _ ≤ (3 : ℝ) ^ circuitOdds cs * (((N + 1 : ℕ) : ℝ) ^ cs.length - (N : ℝ) ^ cs.length) := h1
        _ ≤ (2 : ℝ) ^ circuitSteps cs * (2 * (cs.length : ℝ) * (N : ℝ) ^ (cs.length - 1)) :=
            mul_le_mul h3 h2 (by
              have : (N : ℝ) ^ cs.length ≤ ((N + 1 : ℕ) : ℝ) ^ cs.length := by
                gcongr; exact_mod_cast Nat.le_succ N
              linarith) (by positivity)
        _ = 2 * (cs.length : ℝ) * (2 : ℝ) ^ circuitSteps cs * (N : ℝ) ^ (cs.length - 1) := by ring
    have hcancel := le_of_mul_le_mul_right hcomb (pow_pos hNpos _)
    exact (le_div_iff₀ hNpos).mpr hcancel
  have hgap := abc_collatz_gap_pos habc hS hK hgt
  have h1e : 0 ≤ 1 + ε := by linarith [habc.1]
  have h2Spos : (0 : ℝ) < (2 : ℝ) ^ circuitSteps cs := by positivity
  have hmain : (2 : ℝ) ^ circuitSteps cs ≤
      C * (12 * (cs.length : ℝ)) ^ (1 + ε) * ((2 : ℝ) ^ circuitSteps cs) ^ (1 + ε) /
        (N : ℝ) ^ (1 + ε) := by
    calc (2 : ℝ) ^ circuitSteps cs
        ≤ C * (6 * ((2 ^ circuitSteps cs - 3 ^ circuitOdds cs : ℕ) : ℝ)) ^ (1 + ε) := hgap
      _ ≤ C * (6 * (2 * (cs.length : ℝ) * (2 : ℝ) ^ circuitSteps cs / (N : ℝ))) ^ (1 + ε) := by
          gcongr; exact habc.2.1.le
      _ = C * (((12 * (cs.length : ℝ)) * (2 : ℝ) ^ circuitSteps cs) / (N : ℝ)) ^ (1 + ε) := by
          congr 2; ring
      _ = C * ((((12 * (cs.length : ℝ)) * (2 : ℝ) ^ circuitSteps cs) ^ (1 + ε)) /
            (N : ℝ) ^ (1 + ε)) := by
          rw [Real.div_rpow (by positivity) hNpos.le]
      _ = C * (12 * (cs.length : ℝ)) ^ (1 + ε) * ((2 : ℝ) ^ circuitSteps cs) ^ (1 + ε) /
            (N : ℝ) ^ (1 + ε) := by
          rw [Real.mul_rpow (by positivity) h2Spos.le]; ring
  have hmul := (le_div_iff₀ (Real.rpow_pos_of_pos hNpos _)).mp hmain
  have hsplit : ((2 : ℝ) ^ circuitSteps cs) ^ (1 + ε) =
      (2 : ℝ) ^ circuitSteps cs * ((2 : ℝ) ^ circuitSteps cs) ^ ε := by
    rw [Real.rpow_add h2Spos, Real.rpow_one]
  rw [hsplit] at hmul
  have hrearr : (N : ℝ) ^ (1 + ε) * (2 : ℝ) ^ circuitSteps cs ≤
      (C * (12 * (cs.length : ℝ)) ^ (1 + ε) * ((2 : ℝ) ^ circuitSteps cs) ^ ε) *
        (2 : ℝ) ^ circuitSteps cs := by
    linarith
  exact le_of_mul_le_mul_right hrearr h2Spos

private lemma circuitChainWeight_two_one (m : ℕ) : circuitChainWeight 2 1 m = 2 ^ m - 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [circuitChainWeight, one_pow, ih]
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ']
    omega

/-- **ABC implies effective finiteness of `m`-circuit Collatz cycles for EVERY fixed `m ≥ 1`:**
for any `ε > 0` satisfying `ε * (2^(m+1) - 3) < 1`, `ABCHypothesis ε C` yields an explicit
upper bound `Kmax` on `circuitOdds cs` for every `m`-circuit cycle started at its least valley. -/
theorem abc_m_circuit_finite {ε C : ℝ} (habc : ABCHypothesis ε C) {m : ℕ} (hm : 0 < m)
    (hε : ε * ((2 ^ (m + 1) - 3 : ℕ) : ℝ) < 1) :
    ∃ Kmax : ℕ, ∀ {x : ℕ} {cs : List Circuit},
      CircuitPath x cs x → cs.length = m → 0 < x →
      (∀ v ∈ circuitValleys x cs, x ≤ v) → circuitOdds cs ≤ Kmax := by
  let W : ℕ := 2 ^ m - 1
  have hWpos : 0 < W := by
    have : 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    dsimp [W]; omega
  have hW_real : (0 : ℝ) < W := by exact_mod_cast hWpos
  have hexp_pos : 0 < (1 + ε) / (W : ℝ) - 2 * ε := by
    rw [sub_pos, lt_div_iff₀ hW_real]
    have h2W : (2 ^ (m + 1) - 3 : ℕ) = 2 * W - 1 := by
      dsimp [W]
      have : 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
      rw [pow_succ']; omega
    have hcast : ((2 ^ (m + 1) - 3 : ℕ) : ℝ) = 2 * (W : ℝ) - 1 := by
      rw [h2W, Nat.cast_sub (by omega : 1 ≤ 2 * W)]; push_cast; ring
    rw [hcast] at hε
    linarith
  let r : ℝ := (2 : ℝ) ^ ((1 + ε) / (W : ℝ) - 2 * ε)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hexp_pos
  let B : ℝ := (2 : ℝ) ^ (1 + ε) * C * (12 * (m : ℝ)) ^ (1 + ε)
  have hBpos : 0 < B := by
    have hC := habc.2.1
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    dsimp [B]; positivity
  obtain ⟨K1, hK1⟩ := exists_pow_gt_real (B := B + 1) hr
  -- Also handle the small-valley branch x < 2m via Hercher's rise_chain_bound
  let K2 : ℕ := W * (Nat.log 2 (2 * m) + 1)
  refine ⟨max K1 K2, fun {x cs} hp hlen hx floor => ?_⟩
  have hne : cs ≠ [] := List.ne_nil_of_length_pos (hlen ▸ hm)
  have hherch := hp.rise_chain_bound (p := 2) (q := 1) (by decide) (by decide)
  rw [one_pow, mul_one, hlen, circuitChainWeight_two_one] at hherch
  -- hherch : 2 ^ circuitOdds cs ≤ (x + 1) ^ W
  by_cases hsmall : x < 2 * m
  · have hbound : 2 ^ circuitOdds cs ≤ 2 ^ K2 := by
      have hx1 : x + 1 ≤ 2 * m := by omega
      have hlog : 2 * m < 2 ^ (Nat.log 2 (2 * m) + 1) :=
        Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * m)
      calc 2 ^ circuitOdds cs
          ≤ (x + 1) ^ W := hherch
        _ ≤ (2 ^ (Nat.log 2 (2 * m) + 1)) ^ W := Nat.pow_le_pow_left (hx1.trans hlog.le) W
        _ = 2 ^ K2 := by rw [← pow_mul]; dsimp [K2]; ring_nf
    have hK_le : circuitOdds cs ≤ K2 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hbound
    exact hK_le.trans (le_max_right K1 K2)
  · push Not at hsmall
    have htr := abc_m_circuit_tradeoff habc hp hne hx (hlen ▸ hsmall) floor
    rw [hlen] at htr
    have hel := hp.eliahou_bounds hne (by decide : 0 < 1) (fun v hv => by
      have := floor v hv; omega)
    have h2S_le : (2 : ℝ) ^ circuitSteps cs ≤ (4 : ℝ) ^ circuitOdds cs := by
      have hnat : 2 ^ circuitSteps cs ≤ 4 ^ circuitOdds cs := by simpa using hel.2
      exact_mod_cast hnat
    have h2x_ge : (2 : ℝ) ^ ((circuitOdds cs : ℝ) / (W : ℝ)) ≤ 2 * (x : ℝ) := by
      have h1 : (2 : ℝ) ^ circuitOdds cs ≤ (2 * (x : ℝ)) ^ W := by
        have hnat : 2 ^ circuitOdds cs ≤ (2 * x) ^ W :=
          hherch.trans (Nat.pow_le_pow_left (by omega) W)
        exact_mod_cast hnat
      have h2x_pos : (0 : ℝ) < 2 * (x : ℝ) := by positivity
      calc (2 : ℝ) ^ ((circuitOdds cs : ℝ) / (W : ℝ))
          = ((2 : ℝ) ^ circuitOdds cs) ^ (1 / (W : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
        _ ≤ ((2 * (x : ℝ)) ^ W) ^ (1 / (W : ℝ)) :=
              Real.rpow_le_rpow (by positivity) h1 (by positivity)
        _ = 2 * (x : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul h2x_pos.le, one_div,
                mul_inv_cancel₀ hW_real.ne', Real.rpow_one]
    have h1e : 0 ≤ 1 + ε := by linarith [habc.1]
    have hK_bound : r ^ circuitOdds cs ≤ B := by
      have hLHS : (2 : ℝ) ^ (((1 + ε) / (W : ℝ)) * (circuitOdds cs : ℝ)) ≤
          (2 : ℝ) ^ (1 + ε) * (x : ℝ) ^ (1 + ε) := by
        calc (2 : ℝ) ^ (((1 + ε) / (W : ℝ)) * (circuitOdds cs : ℝ))
            = ((2 : ℝ) ^ ((circuitOdds cs : ℝ) / (W : ℝ))) ^ (1 + ε) := by
                rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
          _ ≤ (2 * (x : ℝ)) ^ (1 + ε) := Real.rpow_le_rpow (by positivity) h2x_ge h1e
          _ = (2 : ℝ) ^ (1 + ε) * (x : ℝ) ^ (1 + ε) := Real.mul_rpow (by norm_num) (by positivity)
      have hRHS : (2 : ℝ) ^ (1 + ε) * (x : ℝ) ^ (1 + ε) ≤
          B * (2 : ℝ) ^ (2 * ε * (circuitOdds cs : ℝ)) := by
        have h4 : ((2 : ℝ) ^ circuitSteps cs) ^ ε ≤ (2 : ℝ) ^ (2 * ε * (circuitOdds cs : ℝ)) := by
          calc ((2 : ℝ) ^ circuitSteps cs) ^ ε
              ≤ ((4 : ℝ) ^ circuitOdds cs) ^ ε :=
                Real.rpow_le_rpow (by positivity) h2S_le habc.1.le
            _ = (2 : ℝ) ^ (2 * ε * (circuitOdds cs : ℝ)) := by
                rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, ← Real.rpow_natCast,
                  ← Real.rpow_mul (by norm_num)]
                push_cast; congr 1; ring
        calc (2 : ℝ) ^ (1 + ε) * (x : ℝ) ^ (1 + ε)
            ≤ (2 : ℝ) ^ (1 + ε) * (C * (12 * (m : ℝ)) ^ (1 + ε) * ((2 : ℝ) ^ circuitSteps cs) ^ ε) :=
              mul_le_mul_of_nonneg_left htr (by positivity)
          _ = B * ((2 : ℝ) ^ circuitSteps cs) ^ ε := by dsimp [B]; ring
          _ ≤ B * (2 : ℝ) ^ (2 * ε * (circuitOdds cs : ℝ)) :=
              mul_le_mul_of_nonneg_left h4 hBpos.le
      have hcomb := hLHS.trans hRHS
      have hsplit : r ^ circuitOdds cs * (2 : ℝ) ^ (2 * ε * (circuitOdds cs : ℝ)) =
          (2 : ℝ) ^ (((1 + ε) / (W : ℝ)) * (circuitOdds cs : ℝ)) := by
        dsimp [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; ring
      exact le_of_mul_le_mul_right (hsplit.symm ▸ hcomb) (Real.rpow_pos_of_pos (by norm_num) _)
    by_contra hlt
    push Not at hlt
    have hK1_lt : K1 < circuitOdds cs := lt_of_le_of_lt (le_max_left K1 K2) hlt
    have hmono : r ^ K1 ≤ r ^ circuitOdds cs := pow_le_pow_right₀ hr.le hK1_lt.le
    linarith

/-- **ABC implies two-circuit smooth-part separation:** for any two-circuit carry equation
`3^r · d + (2^l - 1) = 2^(l + r') · e` (`l, d, e > 0`), ABC yields
`2^(l + r') · e ≤ C · (6 · d · (2^l - 1) · e)^(1 + ε)` with zero GCD loss. -/
theorem abc_two_circuit_cofactor_bound {ε C : ℝ} (habc : ABCHypothesis ε C) {r l r' d e : ℕ}
    (hl : 0 < l) (hd : 0 < d) (he : 0 < e)
    (heq : 3 ^ r * d + (2 ^ l - 1) = 2 ^ (l + r') * e) :
    ((2 ^ (l + r') * e : ℕ) : ℝ) ≤
      C * (6 * (d : ℝ) * ((2 ^ l - 1 : ℕ) : ℝ) * (e : ℝ)) ^ (1 + ε) := by
  let g := Nat.gcd (3 ^ r * d) (2 ^ l - 1)
  have h2l_gt : 1 < 2 ^ l := one_lt_pow₀ (by decide : 1 < 2) hl.ne'
  have hbpos : 0 < 2 ^ l - 1 := by omega
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ hbpos
  have hg_a : g ∣ 3 ^ r * d := Nat.gcd_dvd_left _ _
  have hg_b : g ∣ 2 ^ l - 1 := Nat.gcd_dvd_right _ _
  have hg_c : g ∣ 2 ^ (l + r') * e := heq ▸ Nat.dvd_add hg_a hg_b
  have hodd_b : ¬ 2 ∣ 2 ^ l - 1 := by
    have h2 : 2 ∣ 2 ^ l := dvd_pow_self 2 hl.ne'
    omega
  have hg_odd : Nat.Coprime g 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 => hodd_b (h2.trans hg_b)).symm
  have hg_e : g ∣ e := (hg_odd.pow_right (l + r')).dvd_of_dvd_mul_left hg_c
  let a := (3 ^ r * d) / g
  let b := (2 ^ l - 1) / g
  let e1 := e / g
  let c' := 2 ^ (l + r') * e1
  have ha_pos : 0 < a := Nat.div_pos (Nat.le_of_dvd (by positivity) hg_a) hgpos
  have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hbpos hg_b) hgpos
  have he1_pos : 0 < e1 := Nat.div_pos (Nat.le_of_dvd he hg_e) hgpos
  have hcop : a.Coprime b := Nat.coprime_div_gcd_div_gcd hgpos
  have hsum : a + b = c' := by
    apply Nat.mul_left_cancel hgpos
    rw [Nat.mul_add, Nat.mul_div_cancel' hg_a, Nat.mul_div_cancel' hg_b, heq]
    dsimp [c', e1]
    rw [Nat.mul_left_comm, Nat.mul_div_cancel' hg_e]
  have habc_app := habc.2.2 a b c' ha_pos hb_pos hcop hsum
  have hrad_le : rad (a * b * c') ≤ 6 * d * (2 ^ l - 1) * e1 := by
    have hdvd : a * b * c' ∣ (2 ^ (l + r') * 3 ^ r) * (d * (2 ^ l - 1) * e1) := by
      have ha_d : a ∣ 3 ^ r * d := Nat.div_dvd_of_dvd hg_a
      have hb_d : b ∣ 2 ^ l - 1 := Nat.div_dvd_of_dvd hg_b
      have h1 := Nat.mul_dvd_mul (Nat.mul_dvd_mul ha_d hb_d) (dvd_refl c')
      simpa only [c', show (3 ^ r * d) * (2 ^ l - 1) * (2 ^ (l + r') * e1) =
        (2 ^ (l + r') * 3 ^ r) * (d * (2 ^ l - 1) * e1) by ring] using h1
    have hr1 := rad_le_of_dvd (by positivity) hdvd
    have hr2 := rad_mul_le (a := 2 ^ (l + r') * 3 ^ r) (b := d * (2 ^ l - 1) * e1)
      (by positivity) (by positivity)
    have hr3 : rad (2 ^ (l + r') * 3 ^ r) ≤ 6 := by
      by_cases hr0 : r = 0
      · subst hr0
        rw [pow_zero, mul_one, rad_pow_of_pos 2 (by omega), rad_prime Nat.prime_two]; decide
      · rw [rad_two_pow_mul_three_pow (by omega) (Nat.pos_of_ne_zero hr0)]
    have hr4 := rad_le_self (show 0 < d * (2 ^ l - 1) * e1 by positivity)
    calc rad (a * b * c')
        ≤ rad ((2 ^ (l + r') * 3 ^ r) * (d * (2 ^ l - 1) * e1)) := hr1
      _ ≤ rad (2 ^ (l + r') * 3 ^ r) * rad (d * (2 ^ l - 1) * e1) := hr2
      _ ≤ 6 * (d * (2 ^ l - 1) * e1) := Nat.mul_le_mul hr3 hr4
      _ = 6 * d * (2 ^ l - 1) * e1 := by ring
  have h1e : 0 ≤ 1 + ε := by linarith [habc.1]
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hgpos
  have hg_pow : (g : ℝ) ≤ (g : ℝ) ^ (1 + ε) := by
    calc (g : ℝ) = (g : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (g : ℝ) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hg1 (by linarith [habc.1])
  have he_eq : (e : ℝ) = (g : ℝ) * (e1 : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hg_e).symm
  have hc_eq : ((2 ^ (l + r') * e : ℕ) : ℝ) = (g : ℝ) * (c' : ℝ) := by
    dsimp [c']; push_cast; rw [he_eq]; ring
  have hCpos : 0 < C := habc.2.1
  rw [hc_eq]
  calc (g : ℝ) * (c' : ℝ)
      ≤ (g : ℝ) * (C * (rad (a * b * c') : ℝ) ^ (1 + ε)) :=
        mul_le_mul_of_nonneg_left habc_app (by positivity)
    _ ≤ (g : ℝ) ^ (1 + ε) * (C * ((6 * d * (2 ^ l - 1) * e1 : ℕ) : ℝ) ^ (1 + ε)) := by
        have hrc : (rad (a * b * c') : ℝ) ≤ ((6 * d * (2 ^ l - 1) * e1 : ℕ) : ℝ) := by
          exact_mod_cast hrad_le
        refine mul_le_mul hg_pow ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hrc h1e) hCpos.le
    _ = C * ((g : ℝ) * ((6 * d * (2 ^ l - 1) * e1 : ℕ) : ℝ)) ^ (1 + ε) := by
        rw [Real.mul_rpow (Nat.cast_nonneg g) (Nat.cast_nonneg _)]; ring
    _ = C * (6 * (d : ℝ) * ((2 ^ l - 1 : ℕ) : ℝ) * (e : ℝ)) ^ (1 + ε) := by
        congr 2; push_cast; rw [he_eq]; ring

/-! ## Section 2: Mahler's `(3/2)`-Problem, Ideal Waring, and Sign Asymmetry (Pillar 1B) -/

/-- The Ideal Waring condition at exponent `K`: `(3^K mod 2^K) + ⌊(3/2)^K⌋ ≤ 2^K`.
Conjectured for all `K ≥ 1`, verified to `K ≤ 4.716 × 10^8`, and proved for large `K` by Mahler. -/
def IdealWaring (K : ℕ) : Prop :=
  3 ^ K % 2 ^ K + 3 ^ K / 2 ^ K ≤ 2 ^ K

private lemma one_circuit_cofactor_eq {c : Circuit} {x a : ℕ}
    (hx : x + 1 = 2 ^ c.rise * a) (hy : 2 ^ c.fall * x + 1 = 3 ^ c.rise * a) :
    (2 ^ (c.rise + c.fall) - 3 ^ c.rise) * a = 2 ^ c.fall - 1 := by
  have h1 : 2 ^ (c.rise + c.fall) * a = 2 ^ c.fall * x + 2 ^ c.fall := by
    rw [pow_add, mul_comm (2 ^ c.rise), mul_assoc, ← hx, Nat.mul_add_one]
  have h2 : 3 ^ c.rise * a = 2 ^ c.fall * x + 1 := hy.symm
  have h3 : 1 ≤ 2 ^ c.fall := Nat.one_le_pow _ _ (by decide)
  rw [Nat.sub_mul]
  omega

/-- For every 1-circuit Collatz cycle `c.Fits x x`, the integer part `⌊(3/2)^K⌋` equals `2^L - 1`. -/
theorem one_circuit_floor_eq {c : Circuit} {x : ℕ} (hc : c.Fits x x) :
    3 ^ c.rise / 2 ^ c.rise = 2 ^ c.fall - 1 := by
  obtain ⟨a, hr, hf, hx, hy, _⟩ := hc
  have ha : 0 < a := by cases a with | zero => simp at hx | succ => omega
  have hceq := one_circuit_cofactor_eq hx hy
  have hpos_2f : 1 ≤ 2 ^ c.fall := Nat.one_le_pow _ _ (by decide)
  have hlt_top : 3 ^ c.rise < 2 ^ c.rise * 2 ^ c.fall := by
    rw [← pow_add]
    have : 0 < (2 ^ (c.rise + c.fall) - 3 ^ c.rise) * a := by
      rw [hceq]
      have : 2 ≤ 2 ^ c.fall := Nat.pow_le_pow_right (by decide : 0 < 2) hf
      omega
    have : 0 < 2 ^ (c.rise + c.fall) - 3 ^ c.rise := Nat.pos_of_mul_pos_right this
    omega
  -- We also need 2^K * (2^L - 1) ≤ 3^K, i.e., 2^(K+L) - 3^K ≤ 2^K, i.e., (2^L - 1)/a ≤ 2^K.
  have hle_bot : 2 ^ c.rise * (2 ^ c.fall - 1) ≤ 3 ^ c.rise := by
    have hd_le : 2 ^ (c.rise + c.fall) - 3 ^ c.rise ≤ 2 ^ c.fall - 1 := by
      have : (2 ^ (c.rise + c.fall) - 3 ^ c.rise) * 1 ≤ (2 ^ (c.rise + c.fall) - 3 ^ c.rise) * a :=
        Nat.mul_le_mul_left _ ha
      omega
    have h2L_le_2K : 2 ^ c.fall - 1 ≤ 2 ^ c.rise := by
      by_cases hK3 : 3 ≤ c.rise
      · -- 2^L ≤ 2 * (3/2)^K ≤ 2^K since 2 * 3^K ≤ 4^K for K ≥ 3
        have h43 : 2 * 3 ^ c.rise ≤ 4 ^ c.rise := by
          generalize c.rise = K at hK3
          induction K, hK3 using Nat.le_induction with
          | base => decide
          | succ n _ ih =>
            rw [pow_succ, pow_succ]
            omega
        have h2L_bound : 2 ^ c.fall * (2 ^ c.rise - 1) < 3 ^ c.rise := by
          have h1 : 2 ^ c.fall * x < 3 ^ c.rise * a := by omega
          have h2 : (2 ^ c.rise - 1) * a ≤ x := by
            have h2k : 1 ≤ 2 ^ c.rise := Nat.one_le_pow _ _ (by decide)
            rw [Nat.sub_mul, one_mul]
            omega
          have h3 : 2 ^ c.fall * ((2 ^ c.rise - 1) * a) < 3 ^ c.rise * a :=
            (Nat.mul_le_mul_left _ h2).trans_lt h1
          exact Nat.lt_of_mul_lt_mul_right (a := a) (by linarith)
        have h2k_half : 2 ^ c.rise ≤ 2 * (2 ^ c.rise - 1) := by
          have : 2 ≤ 2 ^ c.rise := Nat.pow_le_pow_right (by decide : 0 < 2) hr
          omega
        have hsq : 2 ^ c.fall * 2 ^ c.rise ≤ 4 ^ c.rise := by
          calc 2 ^ c.fall * 2 ^ c.rise
              ≤ 2 ^ c.fall * (2 * (2 ^ c.rise - 1)) := Nat.mul_le_mul_left _ h2k_half
            _ = 2 * (2 ^ c.fall * (2 ^ c.rise - 1)) := by ring
            _ ≤ 2 * 3 ^ c.rise := Nat.mul_le_mul_left 2 h2L_bound.le
            _ ≤ 4 ^ c.rise := h43
        have h4eq : (4 : ℕ) ^ c.rise = 2 ^ c.rise * 2 ^ c.rise := by
          rw [← mul_pow]; rfl
        rw [h4eq] at hsq
        have h2L : 2 ^ c.fall ≤ 2 ^ c.rise :=
          Nat.le_of_mul_le_mul_right hsq (by positivity)
        omega
      · interval_cases hK : c.rise
        · have h2L_small : c.fall ≤ 1 := by
            by_contra hbig
            have h2f : 4 ≤ 2 ^ c.fall := by
              have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ c.fall by omega)
              simpa using h
            have hpow1 : 2 ^ (1 + c.fall) = 2 * 2 ^ c.fall := by rw [pow_add, pow_one]
            rw [hpow1, pow_one] at hceq
            have hmul : (2 * 2 ^ c.fall - 3) * 1 ≤ (2 * 2 ^ c.fall - 3) * a :=
              Nat.mul_le_mul_left _ ha
            omega
          have hL1 : c.fall = 1 := by omega
          simp [hL1]
        · have h2L_small : c.fall ≤ 1 := by
            by_contra hbig
            have h2f : 4 ≤ 2 ^ c.fall := by
              have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ c.fall by omega)
              simpa using h
            have hpow2 : 2 ^ (2 + c.fall) = 4 * 2 ^ c.fall := by rw [pow_add]; ring
            have h3_2 : (3 : ℕ) ^ 2 = 9 := rfl
            rw [hpow2, h3_2] at hceq
            have hmul : (4 * 2 ^ c.fall - 9) * 1 ≤ (4 * 2 ^ c.fall - 9) * a :=
              Nat.mul_le_mul_left _ ha
            omega
          have hL1 : c.fall = 1 := by omega
          simp [hL1]
    have hmul_sub : 2 ^ c.rise * (2 ^ c.fall - 1) = 2 ^ (c.rise + c.fall) - 2 ^ c.rise := by
      rw [Nat.mul_sub, mul_one, pow_add]
    have hlt_pow : 3 ^ c.rise < 2 ^ (c.rise + c.fall) := by rwa [pow_add]
    have hle_pow : 2 ^ c.rise ≤ 2 ^ (c.rise + c.fall) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  have hdiv_ge : 2 ^ c.fall - 1 ≤ 3 ^ c.rise / 2 ^ c.rise :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; exact hle_bot)
  have hdiv_lt : 3 ^ c.rise / 2 ^ c.rise < 2 ^ c.fall :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [mul_comm]; exact hlt_top)
  omega

/-- Exact Waring-gap identity for any 1-circuit Collatz cycle:
`(2^K - (3^K mod 2^K)) · a = ⌊(3/2)^K⌋` with odd `a = (x + 1) / 2^K`. -/
theorem one_circuit_waring_identity {c : Circuit} {x : ℕ} (hc : c.Fits x x) :
    ∃ a : ℕ, 0 < a ∧ a % 2 = 1 ∧ x + 1 = 2 ^ c.rise * a ∧
      (2 ^ c.rise - 3 ^ c.rise % 2 ^ c.rise) * a = 3 ^ c.rise / 2 ^ c.rise := by
  have hfl := one_circuit_floor_eq hc
  obtain ⟨a, hodd, hx, _, _, _, _⟩ := hc.boundaries
  obtain ⟨a', _, _, hx', hy', _⟩ := hc
  have ha_eq : a = a' := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ c.rise) (hx.symm.trans hx')
  subst ha_eq
  have ha_pos : 0 < a := by omega
  have hceq := one_circuit_cofactor_eq hx' hy'
  have hdm := Nat.div_add_mod (3 ^ c.rise) (2 ^ c.rise)
  have hmod_lt : 3 ^ c.rise % 2 ^ c.rise < 2 ^ c.rise := Nat.mod_lt _ (by positivity)
  have hdiff_eq : 2 ^ (c.rise + c.fall) - 3 ^ c.rise = 2 ^ c.rise - 3 ^ c.rise % 2 ^ c.rise := by
    have h1 : 2 ^ c.rise * (2 ^ c.fall - 1) + 3 ^ c.rise % 2 ^ c.rise = 3 ^ c.rise := by
      rw [← hfl]; exact hdm
    have h2 : 2 ^ c.rise * (2 ^ c.fall - 1) + 2 ^ c.rise = 2 ^ (c.rise + c.fall) := by
      have : 1 ≤ 2 ^ c.fall := Nat.one_le_pow _ _ (by decide)
      rw [← Nat.mul_add_one, Nat.sub_add_cancel this, pow_add]
    omega
  refine ⟨a, ha_pos, hodd, hx', ?_⟩
  rw [← hdiff_eq, hceq, hfl]

/-- Real fractional-part trapping of `(3/2)^K` in a 1-circuit Collatz cycle:
`1 - {(3/2)^K} = (2^L - 1) / (x + 1)`. -/
theorem one_circuit_real_fract_trap {c : Circuit} {x : ℕ} (hc : c.Fits x x) :
    1 - Int.fract ((3 / 2 : ℝ) ^ c.rise) = ((2 ^ c.fall - 1 : ℕ) : ℝ) / ((x + 1 : ℕ) : ℝ) := by
  obtain ⟨a, ha_pos, _, hx, hw⟩ := one_circuit_waring_identity hc
  have hfl := one_circuit_floor_eq hc
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ c.rise := by positivity
  have hdm := Nat.div_add_mod (3 ^ c.rise) (2 ^ c.rise)
  have hmod_lt : 3 ^ c.rise % 2 ^ c.rise < 2 ^ c.rise := Nat.mod_lt _ (by positivity)
  have hsplit : (3 / 2 : ℝ) ^ c.rise =
      ((3 ^ c.rise / 2 ^ c.rise : ℕ) : ℝ) + ((3 ^ c.rise % 2 ^ c.rise : ℕ) : ℝ) / (2 : ℝ) ^ c.rise := by
    have hcast : ((2 ^ c.rise * (3 ^ c.rise / 2 ^ c.rise) + 3 ^ c.rise % 2 ^ c.rise : ℕ) : ℝ) =
        ((3 ^ c.rise : ℕ) : ℝ) := by exact_mod_cast hdm
    push_cast at hcast
    rw [div_pow]
    field_simp [h2pos.ne']
    linarith
  have hfr : Int.fract ((3 / 2 : ℝ) ^ c.rise) =
      ((3 ^ c.rise % 2 ^ c.rise : ℕ) : ℝ) / (2 : ℝ) ^ c.rise := by
    rw [hsplit, Int.fract_natCast_add, Int.fract_eq_self.mpr]
    constructor
    · positivity
    · exact (div_lt_one h2pos).mpr (by exact_mod_cast hmod_lt)
  rw [hfr, ← hfl, hx]
  have hsub : 1 - ((3 ^ c.rise % 2 ^ c.rise : ℕ) : ℝ) / (2 : ℝ) ^ c.rise =
      ((2 ^ c.rise - 3 ^ c.rise % 2 ^ c.rise : ℕ) : ℝ) / (2 : ℝ) ^ c.rise := by
    rw [Nat.cast_sub hmod_lt.le, Nat.cast_pow, Nat.cast_ofNat, sub_div, div_self h2pos.ne']
  rw [hsub]
  have hwa : ((2 ^ c.rise - 3 ^ c.rise % 2 ^ c.rise : ℕ) : ℝ) * (a : ℝ) =
      ((3 ^ c.rise / 2 ^ c.rise : ℕ) : ℝ) := by exact_mod_cast hw
  have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast ha_pos.ne'
  push_cast
  rw [div_eq_div_iff h2pos.ne' (mul_ne_zero h2pos.ne' ha_ne)]
  linarith [congrArg ((2 : ℝ) ^ c.rise * ·) hwa]

/-- A 1-circuit Collatz cycle with cofactor `a = 1` (`x + 1 = 2^K`) MUST be the trivial cycle
`1 → 4 → 2 → 1` (`K = 1, L = 1, x = 1`). Proved unconditionally via Størmer/Catalan + mod-3. -/
theorem one_circuit_trivial_of_cofactor_one {c : Circuit} {x : ℕ} (hc : c.Fits x x)
    (hx : x + 1 = 2 ^ c.rise) : c = ⟨1, 1⟩ ∧ x = 1 := by
  obtain ⟨a, hr, hf, hx', hy', _⟩ := hc
  have ha1 : a = 1 := by
    have hmul : 2 ^ c.rise * a = 2 ^ c.rise * 1 := by rw [mul_one, ← hx', hx]
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ c.rise) hmul
  subst ha1
  have hceq := one_circuit_cofactor_eq hx' hy'
  simp only [mul_one] at hceq
  -- hceq : 2 ^ (c.rise + c.fall) - 3 ^ c.rise = 2 ^ c.fall - 1
  -- Equivalently: 2 ^ c.fall * (2 ^ c.rise - 1) = 3 ^ c.rise - 1
  have hfac : 2 ^ c.fall * (2 ^ c.rise - 1) = 3 ^ c.rise - 1 := by
    have h1 : 1 ≤ 2 ^ c.rise := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 2 ^ c.fall := Nat.one_le_pow _ _ (by decide)
    have h3 : 1 ≤ 3 ^ c.rise := Nat.one_le_pow _ _ (by decide)
    have hgt : 3 ^ c.rise ≤ 2 ^ (c.rise + c.fall) := by
      have : 0 < 2 ^ c.fall - 1 := by
        have : 2 ≤ 2 ^ c.fall := Nat.pow_le_pow_right (by decide : 0 < 2) hf
        omega
      omega
    rw [Nat.mul_sub, mul_one, ← pow_add, add_comm c.fall c.rise]
    omega
  -- If c.rise is even, 3 ∣ 2^K - 1 ∣ 3^K - 1, impossible!
  have hodd_K : c.rise % 2 = 1 := by
    by_contra heven
    have h2K : 3 ∣ 2 ^ c.rise - 1 := by
      have he : c.rise = 2 * (c.rise / 2) := by omega
      have hmod : 2 ^ c.rise % 3 = 1 := by
        rw [he, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide, Nat.pow_mod]
        simp
      have : 1 ≤ 2 ^ c.rise := Nat.one_le_pow _ _ (by decide)
      omega
    have h3div : 3 ∣ 3 ^ c.rise - 1 := hfac ▸ dvd_mul_of_dvd_right h2K _
    have h3pow : 3 ∣ 3 ^ c.rise := dvd_pow_self 3 hr.ne'
    have h1 : 1 ≤ 3 ^ c.rise := Nat.one_le_pow _ _ (by decide)
    omega
  -- Since c.rise is odd, 3^K % 4 = 3, so v_2(3^K - 1) = 1, forcing c.fall = 1
  have hL1 : c.fall = 1 := by
    have hmod4 : 3 ^ c.rise % 4 = 3 := by
      have ho : c.rise = 2 * (c.rise / 2) + 1 := by omega
      rw [ho, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod (3 ^ 2)]
      simp
    have hnot4 : ¬ 4 ∣ 3 ^ c.rise - 1 := by
      have : 1 ≤ 3 ^ c.rise := Nat.one_le_pow _ _ (by decide)
      omega
    by_contra hne
    have hf2 : 2 ≤ c.fall := by omega
    have h4 : 4 ∣ 2 ^ c.fall := show 2 ^ 2 ∣ 2 ^ c.fall from pow_dvd_pow 2 hf2
    exact hnot4 (hfac ▸ dvd_mul_of_dvd_left h4 _)
  -- Now 2^(K+1) - 3^K = 1, so by Størmer/Catalan (consecutive_two_three_powers_iff), K = 1
  rw [hL1] at hceq
  have hcat : 3 ^ c.rise + 1 = 2 ^ (c.rise + 1) := by
    have : 3 ^ c.rise ≤ 2 ^ (c.rise + 1) := by
      have : 2 ^ 1 - 1 = 1 := rfl
      omega
    omega
  have hmem := (consecutive_two_three_powers_iff (c.rise + 1) c.rise).mp (Or.inr hcat)
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  have hK1 : c.rise = 1 := by omega
  have hx1 : x = 1 := by rw [hK1] at hx; omega
  cases c with
  | mk r f =>
    dsimp only at hK1 hL1
    subst hK1; subst hL1
    exact ⟨rfl, hx1⟩

/-- **Ideal Waring eliminates all nontrivial 1-circuit Collatz cycles (Archimedean sign-breaking):**
If `IdealWaring c.rise` holds for a 1-circuit cycle `c.Fits x x`, then `c = ⟨1, 1⟩` and `x = 1`. -/
theorem one_circuit_cycle_trivial_of_idealWaring {c : Circuit} {x : ℕ}
    (hc : c.Fits x x) (hw : IdealWaring c.rise) : c = ⟨1, 1⟩ ∧ x = 1 := by
  obtain ⟨a, ha_pos, _, hx, hid⟩ := one_circuit_waring_identity hc
  have hmod_lt : 3 ^ c.rise % 2 ^ c.rise < 2 ^ c.rise := Nat.mod_lt _ (by positivity)
  have hfl_pos : 0 < 3 ^ c.rise / 2 ^ c.rise := by
    rw [one_circuit_floor_eq hc]
    obtain ⟨_, _, hf, _, _, _⟩ := hc
    have : 2 ≤ 2 ^ c.fall := Nat.pow_le_pow_right (by decide : 0 < 2) hf
    omega
  -- IdealWaring says: 3^K / 2^K ≤ 2^K - 3^K % 2^K.
  -- Since (2^K - 3^K % 2^K) * a = 3^K / 2^K > 0, this forces a = 1!
  have ha1 : a = 1 := by
    have hle : (2 ^ c.rise - 3 ^ c.rise % 2 ^ c.rise) * a ≤ 2 ^ c.rise - 3 ^ c.rise % 2 ^ c.rise := by
      rw [hid]
      unfold IdealWaring at hw
      omega
    have hpos : 0 < 2 ^ c.rise - 3 ^ c.rise % 2 ^ c.rise := by omega
    have : a ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ a := by omega
      have := Nat.mul_le_mul_left (2 ^ c.rise - 3 ^ c.rise % 2 ^ c.rise) h2
      omega
    omega
  rw [ha1, mul_one] at hx
  exact one_circuit_trivial_of_cofactor_one hc hx

/-- **Sign-asymmetry countermodel (`3n - 1` vs `3n + 1` under Ideal Waring):**
The negative 1-circuit cycle `5 → 7 → 10 → 5` (`K = 2, L = 1`) has `3^2 - 2^3 = 1` and traps
`{(3/2)^2} = 1/4` at the LOWER boundary (completely compatible with `IdealWaring 2`), whereas
positive `3n + 1` 1-circuit cycles trap `{(3/2)^K}` at the UPPER boundary violating Ideal Waring. -/
theorem neg_one_circuit_compatible_with_idealWaring :
    IdealWaring 2 ∧ 3 ^ 2 - 2 ^ (2 + 1) = 1 ∧ (3 ^ 2 - 2 ^ 3) * 5 = 3 ^ 2 - 2 ^ 2 ∧
    Int.fract ((3 / 2 : ℝ) ^ 2) = 1 / 4 := by
  refine ⟨by unfold IdealWaring; decide, by decide, by decide, ?_⟩
  rw [show (3 / 2 : ℝ) ^ 2 = (2 : ℕ) + (1 / 4 : ℝ) by norm_num, Int.fract_natCast_add,
    Int.fract_eq_self.mpr (by norm_num)]

/-- A Mahler `Z`-number: `ξ > 0` whose `(3/2)^k`-orbit stays in `[0, 1/2)` modulo 1. -/
def IsMahlerZNumber (ξ : ℝ) : Prop :=
  0 < ξ ∧ ∀ k : ℕ, Int.fract ((3 / 2 : ℝ) ^ k * ξ) < 1 / 2

/-- A dual Mahler `Z`-number: `ξ > 0` whose `(3/2)^k`-orbit stays in `[1/2, 1)` modulo 1. -/
def IsDualMahlerZNumber (ξ : ℝ) : Prop :=
  0 < ξ ∧ ∀ k : ℕ, 1 / 2 ≤ Int.fract ((3 / 2 : ℝ) ^ k * ξ)

/-- The integer floor sequence `g_k = ⌊(3/2)^k ξ⌋` of a positive real number. -/
noncomputable def mahlerFloor (ξ : ℝ) (k : ℕ) : ℕ :=
  Int.toNat ⌊(3 / 2 : ℝ) ^ k * ξ⌋

/-- The integer ceiling sequence `h_k = ⌊(3/2)^k ξ⌋ + 1` (used for dual `Z`-numbers). -/
noncomputable def mahlerCeil (ξ : ℝ) (k : ℕ) : ℕ :=
  mahlerFloor ξ k + 1

private lemma mahlerFloor_decomp {ξ : ℝ} (hξ : 0 < ξ) (k : ℕ) :
    (3 / 2 : ℝ) ^ k * ξ = (mahlerFloor ξ k : ℝ) + Int.fract ((3 / 2 : ℝ) ^ k * ξ) := by
  have hnn : 0 ≤ (3 / 2 : ℝ) ^ k * ξ := by positivity
  have hfl : (0 : ℤ) ≤ ⌊(3 / 2 : ℝ) ^ k * ξ⌋ := Int.floor_nonneg.mpr hnn
  have hcast : ((mahlerFloor ξ k : ℕ) : ℝ) = (⌊(3 / 2 : ℝ) ^ k * ξ⌋ : ℝ) := by
    unfold mahlerFloor
    exact_mod_cast Int.toNat_of_nonneg hfl
  rw [hcast, Int.fract]
  ring

/-- **Exact Mahler `Z`-number step law (exact `+1` Collatz ceiling recursion):**
For any `Z`-number `ξ`, `g_k = ⌊(3/2)^k ξ⌋` obeys `2 g_{k+1} = 3 g_k + (g_k mod 2)`,
`θ_{k+1} = (3/2) θ_k - (g_k mod 2)/2`, with `g_k` even `↔ θ_k < 1/3`. -/
theorem mahlerZNumber_step_law {ξ : ℝ} (hZ : IsMahlerZNumber ξ) (k : ℕ) :
    let g := mahlerFloor ξ
    let θ := fun j => Int.fract ((3 / 2 : ℝ) ^ j * ξ)
    2 * g (k + 1) = 3 * g k + g k % 2 ∧
    θ (k + 1) = (3 / 2 : ℝ) * θ k - ((g k % 2 : ℕ) : ℝ) / 2 ∧
    (g k % 2 = 0 → θ k < 1 / 3) ∧
    (g k % 2 = 1 → 1 / 3 ≤ θ k) := by
  dsimp only
  have h1 := mahlerFloor_decomp hZ.1 k
  have h2 := mahlerFloor_decomp hZ.1 (k + 1)
  have hθk_nn : 0 ≤ Int.fract ((3 / 2 : ℝ) ^ k * ξ) := Int.fract_nonneg _
  have hθk_lt : Int.fract ((3 / 2 : ℝ) ^ k * ξ) < 1 / 2 := hZ.2 k
  have hθk1_nn : 0 ≤ Int.fract ((3 / 2 : ℝ) ^ (k + 1) * ξ) := Int.fract_nonneg _
  have hθk1_lt : Int.fract ((3 / 2 : ℝ) ^ (k + 1) * ξ) < 1 / 2 := hZ.2 (k + 1)
  have hstep : (mahlerFloor ξ (k + 1) : ℝ) + Int.fract ((3 / 2 : ℝ) ^ (k + 1) * ξ) =
      (3 / 2 : ℝ) * (mahlerFloor ξ k : ℝ) + (3 / 2 : ℝ) * Int.fract ((3 / 2 : ℝ) ^ k * ξ) := by
    have hpow : (3 / 2 : ℝ) ^ (k + 1) * ξ = (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ k * ξ) := by
      rw [pow_succ', mul_assoc]
    linarith [h1, h2, hpow]
  rcases Nat.mod_two_eq_zero_or_one (mahlerFloor ξ k) with heven | hodd
  · obtain ⟨q, hq⟩ : ∃ q, mahlerFloor ξ k = 2 * q := ⟨mahlerFloor ξ k / 2, by omega⟩
    have hq_cast : (mahlerFloor ξ k : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hq
    rw [hq_cast] at hstep
    have hdiff : ((mahlerFloor ξ (k + 1) : ℤ) - (3 * q : ℤ) : ℝ) =
        (3 / 2 : ℝ) * Int.fract ((3 / 2 : ℝ) ^ k * ξ) - Int.fract ((3 / 2 : ℝ) ^ (k + 1) * ξ) := by
      push_cast; linarith
    have hint_zero : (mahlerFloor ξ (k + 1) : ℤ) - (3 * q : ℤ) = 0 := by
      have hlo : (-1 : ℝ) < ((mahlerFloor ξ (k + 1) : ℤ) - (3 * q : ℤ) : ℝ) := by linarith
      have hhi : ((mahlerFloor ξ (k + 1) : ℤ) - (3 * q : ℤ) : ℝ) < 1 := by linarith
      have hlo' : (-1 : ℤ) < (mahlerFloor ξ (k + 1) : ℤ) - (3 * q : ℤ) := by exact_mod_cast hlo
      have hhi' : (mahlerFloor ξ (k + 1) : ℤ) - (3 * q : ℤ) < 1 := by exact_mod_cast hhi
      omega
    have hg_eq : mahlerFloor ξ (k + 1) = 3 * q := by omega
    have hθ_eq : Int.fract ((3 / 2 : ℝ) ^ (k + 1) * ξ) =
        (3 / 2 : ℝ) * Int.fract ((3 / 2 : ℝ) ^ k * ξ) := by
      have : ((mahlerFloor ξ (k + 1) : ℤ) - (3 * q : ℤ) : ℝ) = 0 := by exact_mod_cast hint_zero
      linarith
    refine ⟨by omega, ?_, fun _ => by linarith, fun h => by omega⟩
    rw [heven, Nat.cast_zero, zero_div, sub_zero]; exact hθ_eq
  · obtain ⟨q, hq⟩ : ∃ q, mahlerFloor ξ k = 2 * q + 1 := ⟨mahlerFloor ξ k / 2, by omega⟩
    have hq_cast : (mahlerFloor ξ k : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hq
    rw [hq_cast] at hstep
    have hdiff : ((mahlerFloor ξ (k + 1) : ℤ) - (3 * q + 2 : ℤ) : ℝ) =
        (3 / 2 : ℝ) * Int.fract ((3 / 2 : ℝ) ^ k * ξ) - 1 / 2 -
          Int.fract ((3 / 2 : ℝ) ^ (k + 1) * ξ) := by
      push_cast; linarith
    have hint_zero : (mahlerFloor ξ (k + 1) : ℤ) - (3 * q + 2 : ℤ) = 0 := by
      have hlo : (-1 : ℝ) < ((mahlerFloor ξ (k + 1) : ℤ) - (3 * q + 2 : ℤ) : ℝ) := by linarith
      have hhi : ((mahlerFloor ξ (k + 1) : ℤ) - (3 * q + 2 : ℤ) : ℝ) < 1 := by linarith
      have hlo' : (-1 : ℤ) < (mahlerFloor ξ (k + 1) : ℤ) - (3 * q + 2 : ℤ) := by exact_mod_cast hlo
      have hhi' : (mahlerFloor ξ (k + 1) : ℤ) - (3 * q + 2 : ℤ) < 1 := by exact_mod_cast hhi
      omega
    have hg_eq : mahlerFloor ξ (k + 1) = 3 * q + 2 := by omega
    have hθ_eq : Int.fract ((3 / 2 : ℝ) ^ (k + 1) * ξ) =
        (3 / 2 : ℝ) * Int.fract ((3 / 2 : ℝ) ^ k * ξ) - 1 / 2 := by
      have : ((mahlerFloor ξ (k + 1) : ℤ) - (3 * q + 2 : ℤ) : ℝ) = 0 := by exact_mod_cast hint_zero
      linarith
    refine ⟨by omega, ?_, fun h => by omega, fun _ => by linarith⟩
    rw [hodd, Nat.cast_one]; exact hθ_eq

/-- **No two consecutive odd steps in any Mahler `Z`-number:**
if `g_k = ⌊(3/2)^k ξ⌋` is odd, then `θ_{k+1} < 1/4 < 1/3`, forcing `g_{k+1}` to be even. -/
theorem mahlerZNumber_no_consecutive_odd {ξ : ℝ} (hZ : IsMahlerZNumber ξ) (k : ℕ)
    (hodd : mahlerFloor ξ k % 2 = 1) : mahlerFloor ξ (k + 1) % 2 = 0 := by
  have hk := mahlerZNumber_step_law hZ k
  have hk1 := mahlerZNumber_step_law hZ (k + 1)
  have hθ_lt : Int.fract ((3 / 2 : ℝ) ^ k * ξ) < 1 / 2 := hZ.2 k
  have hθ1_lt : Int.fract ((3 / 2 : ℝ) ^ (k + 1) * ξ) < 1 / 4 := by
    have heq := hk.2.1
    rw [hodd, Nat.cast_one] at heq
    linarith
  rcases Nat.mod_two_eq_zero_or_one (mahlerFloor ξ (k + 1)) with h0 | h1
  · exact h0
  · exfalso
    have hge := hk1.2.2.2 h1
    linarith

/-- Exact affine identity for a Mahler `Z`-number floor sequence:
`2^N g_N = 3^N g_0 + ∑_{j < N} 3^{N-1-j} 2^j (g_j mod 2)`. -/
theorem mahlerZNumber_affine_identity {ξ : ℝ} (hZ : IsMahlerZNumber ξ) (N : ℕ) :
    2 ^ N * mahlerFloor ξ N = 3 ^ N * mahlerFloor ξ 0 +
      ∑ j ∈ Finset.range N, 3 ^ (N - 1 - j) * 2 ^ j * (mahlerFloor ξ j % 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hstep := (mahlerZNumber_step_law hZ N).1
    rw [pow_succ, mul_assoc, hstep, Nat.mul_add, ← mul_assoc, mul_comm (2 ^ N) 3, mul_assoc, ih,
      Nat.mul_add, ← mul_assoc, ← pow_succ', Finset.sum_range_succ, Finset.mul_sum]
    have hsum : ∑ j ∈ Finset.range N, 3 * (3 ^ (N - 1 - j) * 2 ^ j * (mahlerFloor ξ j % 2)) =
        ∑ j ∈ Finset.range N, 3 ^ (N - j) * 2 ^ j * (mahlerFloor ξ j % 2) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjN : j < N := Finset.mem_range.mp hj
      have hexp : N - j = (N - 1 - j) + 1 := by omega
      rw [hexp, pow_succ']; ring
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    rw [hsum, add_assoc]

/-- Exact base-`(2/3)` fractional-part expansion for a Mahler `Z`-number:
`{ξ} = ∑_{j < N} ((g_j mod 2)/3) (2/3)^j + (2/3)^N {(3/2)^N ξ}`. -/
theorem mahlerZNumber_fract_expansion {ξ : ℝ} (hZ : IsMahlerZNumber ξ) (N : ℕ) :
    Int.fract ξ =
      (∑ j ∈ Finset.range N, ((mahlerFloor ξ j % 2 : ℕ) : ℝ) / 3 * (2 / 3 : ℝ) ^ j) +
      (2 / 3 : ℝ) ^ N * Int.fract ((3 / 2 : ℝ) ^ N * ξ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hstep := (mahlerZNumber_step_law hZ N).2.1
    have hsolve : Int.fract ((3 / 2 : ℝ) ^ N * ξ) =
        ((mahlerFloor ξ N % 2 : ℕ) : ℝ) / 3 +
        (2 / 3 : ℝ) * Int.fract ((3 / 2 : ℝ) ^ (N + 1) * ξ) := by
      linarith
    rw [ih, hsolve, Finset.sum_range_succ, pow_succ]
    ring

/-- **Dual Mahler `Z`-number step law (exact `-1` floor recursion):**
For `ξ` with `{(3/2)^k ξ} ∈ [1/2, 1)` for all `k`, `h_k = ⌊(3/2)^k ξ⌋ + 1` obeys
`2 h_{k+1} = 3 h_k - (h_k mod 2)`. -/
theorem dualMahlerZNumber_step_law {ξ : ℝ} (hD : IsDualMahlerZNumber ξ) (k : ℕ) :
    2 * mahlerCeil ξ (k + 1) = 3 * mahlerCeil ξ k - mahlerCeil ξ k % 2 := by
  have h1 := mahlerFloor_decomp hD.1 k
  have h2 := mahlerFloor_decomp hD.1 (k + 1)
  let η : ℕ → ℝ := fun j => 1 - Int.fract ((3 / 2 : ℝ) ^ j * ξ)
  have hηk_pos : 0 < η k := by dsimp [η]; linarith [Int.fract_lt_one ((3 / 2 : ℝ) ^ k * ξ)]
  have hηk_le : η k ≤ 1 / 2 := by dsimp [η]; linarith [hD.2 k]
  have hηk1_pos : 0 < η (k + 1) := by dsimp [η]; linarith [Int.fract_lt_one ((3 / 2 : ℝ) ^ (k + 1) * ξ)]
  have hηk1_le : η (k + 1) ≤ 1 / 2 := by dsimp [η]; linarith [hD.2 (k + 1)]
  have hstep : (mahlerCeil ξ (k + 1) : ℝ) - η (k + 1) =
      (3 / 2 : ℝ) * (mahlerCeil ξ k : ℝ) - (3 / 2 : ℝ) * η k := by
    have hc1 : (mahlerCeil ξ k : ℝ) - η k = (3 / 2 : ℝ) ^ k * ξ := by
      dsimp [mahlerCeil, η]; push_cast; linarith
    have hc2 : (mahlerCeil ξ (k + 1) : ℝ) - η (k + 1) = (3 / 2 : ℝ) ^ (k + 1) * ξ := by
      dsimp [mahlerCeil, η]; push_cast; linarith
    rw [hc2, pow_succ', mul_assoc, ← hc1]; ring
  rcases Nat.mod_two_eq_zero_or_one (mahlerCeil ξ k) with heven | hodd
  · obtain ⟨q, hq⟩ : ∃ q, mahlerCeil ξ k = 2 * q := ⟨mahlerCeil ξ k / 2, by omega⟩
    have hq_cast : (mahlerCeil ξ k : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hq
    rw [hq_cast] at hstep
    have hdiff : ((mahlerCeil ξ (k + 1) : ℤ) - (3 * q : ℤ) : ℝ) =
        η (k + 1) - (3 / 2 : ℝ) * η k := by
      push_cast; linarith
    have hlo : (-1 : ℝ) < ((mahlerCeil ξ (k + 1) : ℤ) - (3 * q : ℤ) : ℝ) := by linarith
    have hhi : ((mahlerCeil ξ (k + 1) : ℤ) - (3 * q : ℤ) : ℝ) < 1 := by linarith
    have hlo' : (-1 : ℤ) < (mahlerCeil ξ (k + 1) : ℤ) - (3 * q : ℤ) := by exact_mod_cast hlo
    have hhi' : (mahlerCeil ξ (k + 1) : ℤ) - (3 * q : ℤ) < 1 := by exact_mod_cast hhi
    omega
  · obtain ⟨q, hq⟩ : ∃ q, mahlerCeil ξ k = 2 * q + 1 := ⟨mahlerCeil ξ k / 2, by omega⟩
    have hq_cast : (mahlerCeil ξ k : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hq
    rw [hq_cast] at hstep
    have hdiff : ((mahlerCeil ξ (k + 1) : ℤ) - (3 * q + 1 : ℤ) : ℝ) =
        η (k + 1) + 1 / 2 - (3 / 2 : ℝ) * η k := by
      push_cast; linarith
    have hlo : (-1 : ℝ) < ((mahlerCeil ξ (k + 1) : ℤ) - (3 * q + 1 : ℤ) : ℝ) := by linarith
    have hhi : ((mahlerCeil ξ (k + 1) : ℤ) - (3 * q + 1 : ℤ) : ℝ) < 1 := by linarith
    have hlo' : (-1 : ℤ) < (mahlerCeil ξ (k + 1) : ℤ) - (3 * q + 1 : ℤ) := by exact_mod_cast hlo
    have hhi' : (mahlerCeil ξ (k + 1) : ℤ) - (3 * q + 1 : ℤ) < 1 := by exact_mod_cast hhi
    omega

/-! ## Section 3: Unconditional Small-Denominator Classification `|2^S - 3^K| ≤ 23` (Pillar 2) -/

private lemma four_mul_add_one_le {a b : ℕ} (h : a ≤ b) (hb : 1 ≤ b) : 4 * a + 1 ≤ 5 * b := by
  omega

private lemma two_pow_chain (a b c d : ℕ) (h : a * b ≤ c * d) : (2 ^ a) ^ b ≤ (2 ^ c) ^ d := by
  rw [← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) h

private lemma three_pow_chain (a b c : ℕ) (h : a * b ≤ c) : (3 ^ a) ^ b ≤ 3 ^ c := by
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) h

private lemma three_pow_gt_poly_255_base : (4 * 255 ^ 48 + 1) * 23 < 3 ^ 255 := by
  have h1 : 255 ^ 48 ≤ (2 ^ 8) ^ 48 := Nat.pow_le_pow_left (by norm_num) 48
  have hpos : 1 ≤ (2 ^ 8) ^ 48 := Nat.one_le_pow 48 (2 ^ 8) (by decide)
  have h2a : 4 * 255 ^ 48 + 1 ≤ 5 * (2 ^ 8) ^ 48 := four_mul_add_one_le h1 hpos
  have h2b : 5 * 23 < 2 ^ 8 := by norm_num
  have h2 : (4 * 255 ^ 48 + 1) * 23 < (2 ^ 8) ^ 49 := by
    calc (4 * 255 ^ 48 + 1) * 23
        ≤ (5 * (2 ^ 8) ^ 48) * 23 := Nat.mul_le_mul_right 23 h2a
      _ = (5 * 23) * (2 ^ 8) ^ 48 := by rw [Nat.mul_right_comm]
      _ < 2 ^ 8 * (2 ^ 8) ^ 48 := Nat.mul_lt_mul_of_pos_right h2b hpos
      _ = (2 ^ 8) ^ 49 := (pow_succ' (2 ^ 8) 48).symm
  have h3 : (2 ^ 8) ^ 49 ≤ (2 ^ 19) ^ 21 := two_pow_chain 8 49 19 21 (by decide)
  have h4 : (2 ^ 19) ^ 21 ≤ (3 ^ 12) ^ 21 := Nat.pow_le_pow_left (by norm_num) 21
  have h5 : (3 ^ 12) ^ 21 ≤ 3 ^ 255 := three_pow_chain 12 21 255 (by decide)
  exact lt_of_lt_of_le h2 (h3.trans (h4.trans h5))

private lemma pow48_step {n : ℕ} (hn : 255 ≤ n) : (n + 1) ^ 48 ≤ 3 * n ^ 48 := by
  have h1 : 255 * (n + 1) ≤ 256 * n := by omega
  have h6 : 255 ^ 6 * (n + 1) ^ 6 ≤ 256 ^ 6 * n ^ 6 := by
    simpa only [mul_pow] using Nat.pow_le_pow_left h1 6
  have h6c : 10 * 256 ^ 6 ≤ 11 * 255 ^ 6 := by norm_num
  have h6n : 10 * (n + 1) ^ 6 ≤ 11 * n ^ 6 := by
    have hm : 255 ^ 6 * (10 * (n + 1) ^ 6) ≤ 255 ^ 6 * (11 * n ^ 6) :=
      calc 255 ^ 6 * (10 * (n + 1) ^ 6)
          = 10 * (255 ^ 6 * (n + 1) ^ 6) := Nat.mul_left_comm _ _ _
        _ ≤ 10 * (256 ^ 6 * n ^ 6) := Nat.mul_le_mul_left 10 h6
        _ = (10 * 256 ^ 6) * n ^ 6 := (Nat.mul_assoc _ _ _).symm
        _ ≤ (11 * 255 ^ 6) * n ^ 6 := Nat.mul_le_mul_right _ h6c
        _ = 255 ^ 6 * (11 * n ^ 6) := by rw [Nat.mul_assoc, Nat.mul_left_comm]
    exact Nat.le_of_mul_le_mul_left hm (Nat.pow_pos (by norm_num))
  have h48 : 10 ^ 8 * (n + 1) ^ 48 ≤ 11 ^ 8 * n ^ 48 := by
    have h := Nat.pow_le_pow_left h6n 8
    simpa only [mul_pow, ← pow_mul] using h
  have h8c : 11 ^ 8 ≤ 3 * 10 ^ 8 := by norm_num
  have hfinal : 10 ^ 8 * (n + 1) ^ 48 ≤ 10 ^ 8 * (3 * n ^ 48) :=
    calc 10 ^ 8 * (n + 1) ^ 48
        ≤ 11 ^ 8 * n ^ 48 := h48
      _ ≤ (3 * 10 ^ 8) * n ^ 48 := Nat.mul_le_mul_right _ h8c
      _ = 10 ^ 8 * (3 * n ^ 48) := by rw [Nat.mul_assoc, Nat.mul_left_comm]
  exact Nat.le_of_mul_le_mul_left hfinal (Nat.pow_pos (by norm_num))

private lemma poly_step_of_pow48 {a b c : ℕ} (hpow : a ≤ 3 * b) (hc : (4 * b + 1) * 23 < c) :
    (4 * a + 1) * 23 < 3 * c := by omega

private lemma three_pow_gt_poly_255 {K : ℕ} (hK : 255 ≤ K) :
    (4 * K ^ 48 + 1) * 23 < 3 ^ K := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
  induction d with
  | zero =>
    rw [Nat.add_zero]
    exact three_pow_gt_poly_255_base
  | succ d ih =>
    have hstep := pow48_step (Nat.le_add_right 255 d)
    rw [show 255 + (d + 1) = (255 + d) + 1 by omega, pow_succ' 3]
    exact poly_step_of_pow48 hstep (ih (Nat.le_add_right 255 d))

/-- Unconditional exponent ceiling for all small Collatz denominators `|2^S - 3^K| ≤ 23`:
`K ≤ 254`, derived directly from the kernel-verified Padé/Baker theorem
`two_three_power_gap_nat_refined`. -/
theorem small_denom_exponent_bound {K S : ℕ} (hK : 0 < K)
    (hD : ((2 : ℤ) ^ S - 3 ^ K).natAbs ≤ 23) : K ≤ 254 := by
  by_contra hbig
  push Not at hbig
  have hgap := two_three_power_gap_nat_refined S K hK
  have h3le : 3 ^ K ≤ (4 * K ^ 48 + 1) * 23 :=
    (le_max_right (2 ^ S) (3 ^ K)).trans (hgap.trans (Nat.mul_le_mul_left _ hD))
  have hlt := three_pow_gt_poly_255 hbig
  omega

/-- Unit-denominator asymmetry between positive (`3n + 1`) and negative (`3n - 1`) cycles:
`2^S - 3^K = 1` has ONLY `(K, S) = (1, 2)`, whereas `3^K - 2^S = 1` has TWO solutions
`(1, 1)` and `(2, 3)` (producing the free cycles `{-1}` and `{-5, -7, -10}`). -/
theorem unit_denom_asymmetry (K S : ℕ) (hK : 0 < K) :
    ((3 ^ K < 2 ^ S ∧ 2 ^ S - 3 ^ K = 1) ↔ (K, S) = (1, 2)) ∧
    ((2 ^ S < 3 ^ K ∧ 3 ^ K - 2 ^ S = 1) ↔ (K, S) = (1, 1) ∨ (K, S) = (2, 3)) := by
  constructor
  · constructor
    · rintro ⟨hgt, heq⟩
      have h := (consecutive_two_three_powers_iff S K).mp (Or.inr (by omega))
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · norm_num at hgt
      · rfl
      · norm_num at hgt
    · rintro h
      cases h
      decide
  · constructor
    · rintro ⟨hgt, heq⟩
      have h := (consecutive_two_three_powers_iff S K).mp (Or.inl (by omega))
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · exact Or.inl rfl
      · norm_num at hgt
      · exact Or.inr rfl
    · rintro (h | h) <;> cases h <;> decide

private def checkStepDiff : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | rem + 1, p3, p2 =>
    if (p3 - p2 > 23) && (2 * p2 - p3 > 23) then
      let p3' := 3 * p3
      let p2' := if 4 * p2 ≤ p3' then 4 * p2 else 2 * p2
      checkStepDiff rem p3' p2'
    else false

set_option maxRecDepth 4096 in
private lemma checkStepDiff_start : checkStepDiff 249 729 512 = true := by
  decide +kernel

private lemma checkStepDiff_sound : ∀ rem K s : ℕ,
    2 ^ s ≤ 3 ^ K → 3 ^ K < 2 ^ (s + 1) →
    checkStepDiff rem (3 ^ K) (2 ^ s) = true →
    ∀ j < rem, ∃ t : ℕ, 2 ^ t ≤ 3 ^ (K + j) ∧ 3 ^ (K + j) < 2 ^ (t + 1) ∧
      23 < 3 ^ (K + j) - 2 ^ t ∧ 23 < 2 ^ (t + 1) - 3 ^ (K + j)
  | 0, _, _, _, _, _, _, hj => by omega
  | rem + 1, K, s, hlo, hhi, hchk, j, hj => by
    simp only [checkStepDiff] at hchk
    split at hchk
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      cases j with
      | zero =>
        refine ⟨s, by simpa using hlo, by simpa using hhi, ?_, ?_⟩
        · simpa using hcond.1
        · simpa [pow_succ'] using hcond.2
      | succ j' =>
        have h3eq : 3 * 3 ^ K = 3 ^ (K + 1) := by rw [pow_succ']
        have hlo1 : 3 * 2 ^ s ≤ 3 ^ (K + 1) := by rw [← h3eq]; omega
        have hhi1 : 3 ^ (K + 1) < 6 * 2 ^ s := by
          rw [← h3eq]
          have : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ']
          omega
        by_cases h4 : 4 * 2 ^ s ≤ 3 * 3 ^ K
        · simp only [h4, ↓reduceIte] at hchk
          have h2eq : 4 * 2 ^ s = 2 ^ (s + 2) := by rw [pow_add]; ring
          rw [h3eq, h2eq] at hchk
          have hlo' : 2 ^ (s + 2) ≤ 3 ^ (K + 1) := by rw [← h2eq, ← h3eq]; exact h4
          have hhi' : 3 ^ (K + 1) < 2 ^ (s + 2 + 1) := by
            have : 2 ^ (s + 2 + 1) = 8 * 2 ^ s := by rw [pow_add]; ring
            omega
          have ih := checkStepDiff_sound rem (K + 1) (s + 2) hlo' hhi' hchk j' (by omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 j'] using ih
        · simp only [h4, ↓reduceIte] at hchk
          have h2eq : 2 * 2 ^ s = 2 ^ (s + 1) := by rw [pow_succ']
          rw [h3eq, h2eq] at hchk
          have hlo' : 2 ^ (s + 1) ≤ 3 ^ (K + 1) := by rw [← h2eq]; omega
          have hhi' : 3 ^ (K + 1) < 2 ^ (s + 1 + 1) := by
            have : 2 ^ (s + 1 + 1) = 4 * 2 ^ s := by rw [pow_add]; ring
            omega
          have ih := checkStepDiff_sound rem (K + 1) (s + 1) hlo' hhi' hchk j' (by omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 j'] using ih
    · contradiction

private lemma natAbs_sub_pow_pos {S K : ℕ} (h : 3 ^ K ≤ 2 ^ S) :
    ((2 : ℤ) ^ S - 3 ^ K).natAbs = 2 ^ S - 3 ^ K := by
  rw [show (2 : ℤ) ^ S = ((2 ^ S : ℕ) : ℤ) by norm_cast,
    show (3 : ℤ) ^ K = ((3 ^ K : ℕ) : ℤ) by norm_cast,
    ← Int.natCast_sub h, Int.natAbs_natCast]

private lemma natAbs_sub_pow_neg {S K : ℕ} (h : 2 ^ S ≤ 3 ^ K) :
    ((2 : ℤ) ^ S - 3 ^ K).natAbs = 3 ^ K - 2 ^ S := by
  rw [← Int.natAbs_neg, neg_sub,
    show (2 : ℤ) ^ S = ((2 ^ S : ℕ) : ℤ) by norm_cast,
    show (3 : ℤ) ^ K = ((3 ^ K : ℕ) : ℤ) by norm_cast,
    ← Int.natCast_sub h, Int.natAbs_natCast]

private lemma no_small_diff_ge_six {K S : ℕ} (hK6 : 6 ≤ K) (hK254 : K ≤ 254) :
    23 < ((2 : ℤ) ^ S - 3 ^ K).natAbs := by
  have h := checkStepDiff_sound 249 6 9 (by decide) (by decide) checkStepDiff_start (K - 6) (by omega)
  rw [show 6 + (K - 6) = K by omega] at h
  obtain ⟨t, hlo, hhi, h1, h2⟩ := h
  rcases le_or_gt S t with hle | hgt
  · have hpow : 2 ^ S ≤ 2 ^ t := Nat.pow_le_pow_right (by decide : 0 < 2) hle
    rw [natAbs_sub_pow_neg (hpow.trans hlo)]
    omega
  · have hpow : 2 ^ (t + 1) ≤ 2 ^ S := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    rw [natAbs_sub_pow_pos (hhi.le.trans hpow)]
    omega

/-- **Complete unconditional classification of ALL positive small-denominator pairs (`|2^S - 3^K| ≤ 23`):**
For `1 ≤ K ≤ S` with `3^K < 2^S` and `2^S - 3^K ≤ 23`, `(K, S)` is one of exactly 7 pairs:
`(1, 2)` (`D=1`), `(1, 3)` (`D=5`), `(3, 5)` (`D=5`), `(2, 4)` (`D=7`), `(1, 4)` (`D=13`),
`(5, 8)` (`D=13`), `(2, 5)` (`D=23`). -/
theorem small_denom_pos_classification (K S : ℕ) (hK : 1 ≤ K) (hKS : K ≤ S) :
    (3 ^ K < 2 ^ S ∧ 2 ^ S - 3 ^ K ≤ 23) ↔
      (K, S) ∈ ({(1, 2), (1, 3), (3, 5), (2, 4), (1, 4), (5, 8), (2, 5)} : Finset (ℕ × ℕ)) := by
  constructor
  · rintro ⟨hgt, hle⟩
    have habs : ((2 : ℤ) ^ S - 3 ^ K).natAbs ≤ 23 := by
      rw [natAbs_sub_pow_pos hgt.le]; exact hle
    have hK254 := small_denom_exponent_bound hK habs
    have hK5 : K ≤ 5 := by
      by_contra h6
      have := no_small_diff_ge_six (S := S) (by omega) hK254
      omega
    have hS8 : S ≤ 8 := by
      by_contra h9
      have h2 : 2 ^ 9 ≤ 2 ^ S := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have h3 : 3 ^ K ≤ 3 ^ 5 := Nat.pow_le_pow_right (by decide : 0 < 3) hK5
      omega
    interval_cases K <;> interval_cases S <;> norm_num at *
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩) <;> decide

/-- **Complete unconditional classification of ALL negative small-denominator pairs (`3^K - 2^S ≤ 23`):**
For `1 ≤ K ≤ S` with `2^S < 3^K` and `3^K - 2^S ≤ 23`, `(K, S)` is one of exactly 6 pairs:
`(1, 1)` (`D=1`), `(2, 3)` (`D=1`), `(2, 2)` (`D=5`), `(3, 4)` (`D=11`), `(4, 6)` (`D=17`),
`(3, 3)` (`D=19`). -/
theorem small_denom_neg_classification (K S : ℕ) (hK : 1 ≤ K) (hKS : K ≤ S) :
    (2 ^ S < 3 ^ K ∧ 3 ^ K - 2 ^ S ≤ 23) ↔
      (K, S) ∈ ({(1, 1), (2, 3), (2, 2), (3, 4), (4, 6), (3, 3)} : Finset (ℕ × ℕ)) := by
  constructor
  · rintro ⟨hgt, hle⟩
    have habs : ((2 : ℤ) ^ S - 3 ^ K).natAbs ≤ 23 := by
      rw [natAbs_sub_pow_neg hgt.le]; exact hle
    have hK254 := small_denom_exponent_bound hK habs
    have hK5 : K ≤ 5 := by
      by_contra h6
      have := no_small_diff_ge_six (S := S) (by omega) hK254
      omega
    have hS7 : S ≤ 7 := by
      by_contra h8
      have h2 : 2 ^ 8 ≤ 2 ^ S := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have h3 : 3 ^ K ≤ 3 ^ 5 := Nat.pow_le_pow_right (by decide : 0 < 3) hK5
      omega
    interval_cases K <;> interval_cases S <;> norm_num at *
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

private lemma popc_le_len (S w : ℕ) : popc S w ≤ S := by
  induction S generalizing w with
  | zero => simp [popc]
  | succ S ih =>
    simp only [popc]
    have := ih (w / 2)
    omega

private lemma num_eq_zero_of_popc_zero {S w : ℕ} (h : popc S w = 0) : num S w = 0 := by
  induction S generalizing w with
  | zero => simp [num]
  | succ S ih =>
    simp only [popc] at h
    have hw0 : w % 2 = 0 := by omega
    have hp0 : popc S (w / 2) = 0 := by omega
    simp [num, hw0, ih hp0]

private def forallLt (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && forallLt f n

private lemma forallLt_sound {f : ℕ → Bool} : ∀ {n : ℕ}, forallLt f n = true → ∀ w < n, f w = true
  | 0, _, _, hw => by omega
  | n + 1, h, w, hw => by
    simp only [forallLt, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hw) with hlt | rfl
    · exact forallLt_sound h.2 w hlt
    · exact h.1

private def checkPosSmallPair (K S : ℕ) : Bool :=
  let D := 2 ^ S - 3 ^ K
  forallLt (fun w =>
    if popc S w == K && num S w % D == 0 then
      let n := num S w / D
      n == 1 || n == 2
    else true) (2 ^ S)

private def checkNegSmallPair (K S : ℕ) : Bool :=
  let D := 3 ^ K - 2 ^ S
  forallLt (fun w =>
    if popc S w == K && num S w % D == 0 then
      let n := num S w / D
      n == 1 || n == 5 || n == 7 || n == 10
    else true) (2 ^ S)

set_option maxRecDepth 8192 in
private lemma checkPosSmallPairs_ok :
    ([(1, 2), (1, 3), (3, 5), (2, 4), (1, 4), (5, 8), (2, 5)] : List (ℕ × ℕ)).all
      (fun p => checkPosSmallPair p.1 p.2) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private lemma checkNegSmallPairs_ok :
    ([(1, 1), (2, 3), (2, 2), (3, 4), (4, 6), (3, 3)] : List (ℕ × ℕ)).all
      (fun p => checkNegSmallPair p.1 p.2) = true := by
  decide +kernel

/-- **Unconditional exclusion of nontrivial positive integer cycles with denominator `≤ 23`:**
Every positive solution `(2^S - 3^K) * n = num S w` with `2^S - 3^K ≤ 23` is trivial (`n ∈ {1, 2}`). -/
theorem pos_cycle_eq_trivial_of_denom_le_23 {S w n : ℕ} (hw : w < 2 ^ S) (hn : 0 < n)
    (hgt : 3 ^ popc S w < 2 ^ S) (hD : 2 ^ S - 3 ^ popc S w ≤ 23)
    (heq : (2 ^ S - 3 ^ popc S w) * n = num S w) : n = 1 ∨ n = 2 := by
  have hK : 1 ≤ popc S w := by
    by_contra h0
    have hp0 : popc S w = 0 := by omega
    have hnum0 := num_eq_zero_of_popc_zero hp0
    rw [hnum0] at heq
    have : 0 < (2 ^ S - 3 ^ popc S w) * n := Nat.mul_pos (by omega) hn
    omega
  have hKS : popc S w ≤ S := popc_le_len S w
  have hpair := (small_denom_pos_classification (popc S w) S hK hKS).mp ⟨hgt, hD⟩
  have hchk : checkPosSmallPair (popc S w) S = true := by
    have hall := List.all_eq_true.mp checkPosSmallPairs_ok
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpair
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hall (1, 2) (by simp)
    · rw [h1, h2]; exact hall (1, 3) (by simp)
    · rw [h1, h2]; exact hall (3, 5) (by simp)
    · rw [h1, h2]; exact hall (2, 4) (by simp)
    · rw [h1, h2]; exact hall (1, 4) (by simp)
    · rw [h1, h2]; exact hall (5, 8) (by simp)
    · rw [h1, h2]; exact hall (2, 5) (by simp)
  have hw_chk := forallLt_sound hchk w hw
  have hDpos : 0 < 2 ^ S - 3 ^ popc S w := by omega
  have hmod : num S w % (2 ^ S - 3 ^ popc S w) = 0 := by
    rw [← heq, Nat.mul_mod_right]
  have hdiv : num S w / (2 ^ S - 3 ^ popc S w) = n := by
    rw [← heq, Nat.mul_div_cancel_left _ hDpos]
  simp only [beq_self_eq_true, hmod, Bool.and_self, ↓reduceIte, hdiv, Bool.or_eq_true,
    beq_iff_eq] at hw_chk
  exact hw_chk

/-- **Unconditional classification of negative integer cycles with denominator `≤ 23`:**
Every solution `(3^K - 2^S) * n = num S w` with `3^K - 2^S ≤ 23` satisfies `n ∈ {1, 5, 7, 10}`
(the known `3n - 1` cycles `{-1}` and `{-5, -7, -10}` and their algebraic repeats). -/
theorem neg_cycle_classification_of_denom_le_23 {S w n : ℕ} (hS : 0 < S) (hw : w < 2 ^ S)
    (hgt : 2 ^ S < 3 ^ popc S w) (hD : 3 ^ popc S w - 2 ^ S ≤ 23)
    (heq : (3 ^ popc S w - 2 ^ S) * n = num S w) :
    n ∈ ({1, 5, 7, 10} : Finset ℕ) := by
  have hK : 1 ≤ popc S w := by
    by_contra h0
    have hp0 : popc S w = 0 := by omega
    rw [hp0, pow_zero] at hgt
    have : 2 ≤ 2 ^ S := Nat.pow_le_pow_right (by decide : 0 < 2) hS
    omega
  have hKS : popc S w ≤ S := popc_le_len S w
  have hpair := (small_denom_neg_classification (popc S w) S hK hKS).mp ⟨hgt, hD⟩
  have hchk : checkNegSmallPair (popc S w) S = true := by
    have hall := List.all_eq_true.mp checkNegSmallPairs_ok
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpair
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hall (1, 1) (by simp)
    · rw [h1, h2]; exact hall (2, 3) (by simp)
    · rw [h1, h2]; exact hall (2, 2) (by simp)
    · rw [h1, h2]; exact hall (3, 4) (by simp)
    · rw [h1, h2]; exact hall (4, 6) (by simp)
    · rw [h1, h2]; exact hall (3, 3) (by simp)
  have hw_chk := forallLt_sound hchk w hw
  have hDpos : 0 < 3 ^ popc S w - 2 ^ S := by omega
  have hmod : num S w % (3 ^ popc S w - 2 ^ S) = 0 := by
    rw [← heq, Nat.mul_mod_right]
  have hdiv : num S w / (3 ^ popc S w - 2 ^ S) = n := by
    rw [← heq, Nat.mul_div_cancel_left _ hDpos]
  simp only [beq_self_eq_true, hmod, Bool.and_self, ↓reduceIte, hdiv, Bool.or_eq_true,
    beq_iff_eq] at hw_chk
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Explicit sporadic negative cycle witness `-17` at `(K, S) = (7, 11)`, `D = 3^7 - 2^11 = 139`. -/
theorem neg_sporadic_cycle_139 :
    3 ^ 7 - 2 ^ 11 = 139 ∧ popc 11 239 = 7 ∧ num 11 239 = 139 * 17 := by
  decide

/-! ## Section 4: `p`-adic Valuation Coupling Extending T10 (Pillar 3) -/

/-- Fundamental `p`-adic valuation coupling: in any integer cycle (positive or negative),
every odd prime `p` dividing `2^S - 3^K` satisfies `v_p(2^S - 3^K) ≤ v_p(num S w)`. -/
theorem cycle_padicVal_coupling {S w p : ℕ} {m : ℤ} (hp : 2 ≤ p) (hnum : 0 < num S w)
    (heq : ((2 : ℤ) ^ S - 3 ^ popc S w) * m = (num S w : ℤ)) :
    Collatz.Theory.padicValInt p ((2 : ℤ) ^ S - 3 ^ popc S w) ≤ padicVal p (num S w) := by
  have hdvd : (p : ℤ) ^ Collatz.Theory.padicValInt p ((2 : ℤ) ^ S - 3 ^ popc S w) ∣ (num S w : ℤ) :=
    (pow_padicValInt_dvd hp _).trans ⟨m, heq.symm⟩
  have hnat : p ^ Collatz.Theory.padicValInt p ((2 : ℤ) ^ S - 3 ^ popc S w) ∣ num S w :=
    Int.ofNat_dvd.mp (by simpa only [Int.natCast_pow] using hdvd)
  exact (padicVal_dvd_iff hp hnum).mp hnat

/-- LTE valuation coupling combining `padicVal_collatz_denominator` with an integer cycle:
writing `g = gcd K S`, if odd prime `p` divides the primitive difference `2^(S/g) - 3^(K/g)`,
then `v_p(2^(S/g) - 3^(K/g)) + v_p(g) ≤ v_p(num S w)`. -/
theorem cycle_lte_valuation_coupling {S w p : ℕ} {m : ℤ} (hp : IsPrime p) (h3 : 3 ≤ p)
    (hnum : 0 < num S w)
    (hd : (p : ℤ) ∣ (2 : ℤ) ^ (S / Nat.gcd (popc S w) S) - 3 ^ (popc S w / Nat.gcd (popc S w) S))
    (heq : ((2 : ℤ) ^ S - 3 ^ popc S w) * m = (num S w : ℤ)) :
    Collatz.Theory.padicValInt p ((2 : ℤ) ^ (S / Nat.gcd (popc S w) S) - 3 ^ (popc S w / Nat.gcd (popc S w) S)) +
      padicVal p (Nat.gcd (popc S w) S) ≤ padicVal p (num S w) := by
  rw [← padicVal_collatz_denominator hp h3 hd]
  exact cycle_padicVal_coupling hp.1 hnum heq

/-- Left cyclic rotation of a length-`S` binary word `w` by 1 step. -/
def rotWord (S w : ℕ) : ℕ := w / 2 + (w % 2) * 2 ^ (S - 1)

theorem popc_add_mul_two_pow (S₁ S₂ w₁ w₂ : ℕ) (hw₁ : w₁ < 2 ^ S₁) :
    popc (S₁ + S₂) (w₁ + 2 ^ S₁ * w₂) = popc S₁ w₁ + popc S₂ w₂ := by
  induction S₁ generalizing w₁ with
  | zero =>
    have hw0 : w₁ = 0 := by simpa using hw₁
    simp [hw0, popc]
  | succ S₁ ih =>
    have hw1' : w₁ / 2 < 2 ^ S₁ := by rw [pow_succ] at hw₁; omega
    have hsplit : w₁ + 2 ^ (S₁ + 1) * w₂ = w₁ + 2 * (2 ^ S₁ * w₂) := by rw [pow_succ']; ring
    have hmod : (w₁ + 2 ^ (S₁ + 1) * w₂) % 2 = w₁ % 2 := by rw [hsplit]; omega
    have hdiv : (w₁ + 2 ^ (S₁ + 1) * w₂) / 2 = w₁ / 2 + 2 ^ S₁ * w₂ := by rw [hsplit]; omega
    rw [show S₁ + 1 + S₂ = (S₁ + S₂) + 1 by omega]
    simp only [popc, hmod, hdiv, ih _ hw1']
    omega

theorem num_add_mul_two_pow (S₁ S₂ w₁ w₂ : ℕ) (hw₁ : w₁ < 2 ^ S₁) :
    num (S₁ + S₂) (w₁ + 2 ^ S₁ * w₂) = 3 ^ popc S₂ w₂ * num S₁ w₁ + 2 ^ S₁ * num S₂ w₂ := by
  induction S₁ generalizing w₁ with
  | zero =>
    have hw0 : w₁ = 0 := by simpa using hw₁
    simp [hw0, num]
  | succ S₁ ih =>
    have hw1' : w₁ / 2 < 2 ^ S₁ := by rw [pow_succ] at hw₁; omega
    have hsplit : w₁ + 2 ^ (S₁ + 1) * w₂ = w₁ + 2 * (2 ^ S₁ * w₂) := by rw [pow_succ']; ring
    have hmod : (w₁ + 2 ^ (S₁ + 1) * w₂) % 2 = w₁ % 2 := by rw [hsplit]; omega
    have hdiv : (w₁ + 2 ^ (S₁ + 1) * w₂) / 2 = w₁ / 2 + 2 ^ S₁ * w₂ := by rw [hsplit]; omega
    rw [show S₁ + 1 + S₂ = (S₁ + S₂) + 1 by omega]
    simp only [num, hmod, hdiv, popc_add_mul_two_pow S₁ S₂ _ _ hw1', ih _ hw1']
    rw [pow_add, pow_succ 2 S₁]
    ring

theorem popc_rotWord {S w : ℕ} (hS : 0 < S) (hw : w < 2 ^ S) :
    popc S (rotWord S w) = popc S w := by
  obtain ⟨S', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hS.ne'
  have hw2 : w / 2 < 2 ^ S' := by rw [pow_succ] at hw; omega
  unfold rotWord
  rw [Nat.succ_sub_one, mul_comm (w % 2), popc_add_mul_two_pow S' 1 (w / 2) (w % 2) hw2]
  simp only [popc]
  have h1 : (w % 2) % 2 = w % 2 := by omega
  rw [h1, add_zero, add_comm]

/-- **Exact cyclic rotation identity:**
`2 · num(S, rot(w)) = 3^(w mod 2) · num(S, w) + (w mod 2) · (2^S - 3^K)`. -/
theorem num_rotWord_exact {S w : ℕ} (hS : 0 < S) (hw : w < 2 ^ S) :
    (2 : ℤ) * (num S (rotWord S w) : ℤ) =
      (3 : ℤ) ^ (w % 2) * (num S w : ℤ) + (w % 2 : ℕ) * ((2 : ℤ) ^ S - 3 ^ popc S w) := by
  obtain ⟨S', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hS.ne'
  have hw2 : w / 2 < 2 ^ S' := by rw [pow_succ] at hw; omega
  unfold rotWord
  rw [Nat.succ_sub_one, mul_comm (w % 2), num_add_mul_two_pow S' 1 (w / 2) (w % 2) hw2]
  simp only [popc, num]
  rcases Nat.mod_two_eq_zero_or_one w with h0 | h1
  · simp [h0]
  · simp only [h1, Nat.one_mod, Nat.add_zero, pow_one, mul_one, pow_zero, mul_zero,
      Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, one_mul]
    rw [pow_succ 2 S', pow_add (3 : ℤ) 1 (popc S' (w / 2)), pow_one]
    ring

/-- **`p`-adic rotation invariance:** for any prime `p ≥ 5` with `p^e ∣ 2^S - 3^K`,
divisibility `p^e ∣ num S w` is invariant under cyclic rotation of the parity word `w`. -/
theorem dvd_num_rotWord_iff {S w p e : ℕ} (hS : 0 < S) (hw : w < 2 ^ S) (hp : p.Prime)
    (hp5 : 5 ≤ p) (hd : (p : ℤ) ^ e ∣ (2 : ℤ) ^ S - 3 ^ popc S w) :
    p ^ e ∣ num S (rotWord S w) ↔ p ^ e ∣ num S w := by
  have hrot := num_rotWord_exact hS hw
  have hnot2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hnot3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
  have hcop2 : IsCoprime ((p : ℤ) ^ e) (2 : ℤ) :=
    ((hp.coprime_iff_not_dvd.mpr hnot2).pow_left e).isCoprime
  have hcop3 : IsCoprime ((p : ℤ) ^ e) ((3 : ℤ) ^ (w % 2)) :=
    ((hp.coprime_iff_not_dvd.mpr hnot3).pow e (w % 2)).isCoprime
  constructor
  · intro h
    have hz : (p : ℤ) ^ e ∣ (2 : ℤ) * (num S (rotWord S w) : ℤ) :=
      dvd_mul_of_dvd_right (by exact_mod_cast h) 2
    rw [hrot] at hz
    have hterm : (p : ℤ) ^ e ∣ (w % 2 : ℕ) * ((2 : ℤ) ^ S - 3 ^ popc S w) :=
      dvd_mul_of_dvd_right hd _
    have h3 : (p : ℤ) ^ e ∣ (3 : ℤ) ^ (w % 2) * (num S w : ℤ) := (dvd_add_left hterm).mp hz
    have hfinal : (p : ℤ) ^ e ∣ (num S w : ℤ) := hcop3.dvd_of_dvd_mul_left h3
    exact Int.ofNat_dvd.mp (by simpa only [Int.natCast_pow] using hfinal)
  · intro h
    have h1 : (p : ℤ) ^ e ∣ (3 : ℤ) ^ (w % 2) * (num S w : ℤ) :=
      dvd_mul_of_dvd_right (by exact_mod_cast h) _
    have h2 : (p : ℤ) ^ e ∣ (w % 2 : ℕ) * ((2 : ℤ) ^ S - 3 ^ popc S w) :=
      dvd_mul_of_dvd_right hd _
    have hsum : (p : ℤ) ^ e ∣ (2 : ℤ) * (num S (rotWord S w) : ℤ) := hrot ▸ dvd_add h1 h2
    have hfinal : (p : ℤ) ^ e ∣ (num S (rotWord S w) : ℤ) := hcop2.dvd_of_dvd_mul_left hsum
    exact Int.ofNat_dvd.mp (by simpa only [Int.natCast_pow] using hfinal)

/-- Concatenate a list of length-`S₀` binary block words into one word of length `ws.length * S₀`. -/
def blockWord (S₀ : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: ws => w + 2 ^ S₀ * blockWord S₀ ws

theorem blockWord_lt (S₀ : ℕ) : ∀ ws : List ℕ, (∀ w ∈ ws, w < 2 ^ S₀) →
    blockWord S₀ ws < 2 ^ (ws.length * S₀)
  | [], _ => by simp [blockWord]
  | w :: ws, h => by
    simp only [blockWord, List.length_cons, Nat.succ_mul, add_comm (ws.length * S₀) S₀, pow_add]
    have hw : w < 2 ^ S₀ := h w (by simp)
    have hrest : blockWord S₀ ws < 2 ^ (ws.length * S₀) :=
      blockWord_lt S₀ ws (fun u hu => h u (by simp [hu]))
    have hle : blockWord S₀ ws + 1 ≤ 2 ^ (ws.length * S₀) := hrest
    calc w + 2 ^ S₀ * blockWord S₀ ws
        < 2 ^ S₀ + 2 ^ S₀ * blockWord S₀ ws := Nat.add_lt_add_right hw _
      _ = 2 ^ S₀ * (blockWord S₀ ws + 1) := by ring
      _ ≤ 2 ^ S₀ * 2 ^ (ws.length * S₀) := Nat.mul_le_mul_left _ hle

theorem popc_blockWord_equal_weight (S₀ K₀ : ℕ) : ∀ ws : List ℕ,
    (∀ w ∈ ws, w < 2 ^ S₀ ∧ popc S₀ w = K₀) →
    popc (ws.length * S₀) (blockWord S₀ ws) = ws.length * K₀
  | [], _ => by simp [blockWord, popc]
  | w :: ws, h => by
    have hw := h w (by simp)
    have hrest := popc_blockWord_equal_weight S₀ K₀ ws (fun u hu => h u (by simp [hu]))
    simp only [blockWord, List.length_cons, Nat.succ_mul, add_comm (ws.length * S₀) S₀]
    rw [popc_add_mul_two_pow S₀ (ws.length * S₀) w (blockWord S₀ ws) hw.1, hw.2, hrest]
    ring

/-- Exact closed form of `num` for `m` concatenated equal-weight blocks of length `S₀` and weight `K₀`. -/
theorem num_blockWord_equal_weight (S₀ K₀ : ℕ) : ∀ ws : List ℕ,
    (∀ w ∈ ws, w < 2 ^ S₀ ∧ popc S₀ w = K₀) →
    (num (ws.length * S₀) (blockWord S₀ ws) : ℤ) =
      ∑ i ∈ Finset.range ws.length,
        (3 : ℤ) ^ ((ws.length - 1 - i) * K₀) * (2 : ℤ) ^ (i * S₀) *
          (num S₀ (ws.getD i 0) : ℤ)
  | [], _ => by simp [blockWord, num]
  | w :: ws, h => by
    have hw := h w (by simp)
    have hrest_pop := popc_blockWord_equal_weight S₀ K₀ ws (fun u hu => h u (by simp [hu]))
    have hrest_num := num_blockWord_equal_weight S₀ K₀ ws (fun u hu => h u (by simp [hu]))
    simp only [blockWord, List.length_cons, Nat.succ_mul, add_comm (ws.length * S₀) S₀]
    rw [num_add_mul_two_pow S₀ (ws.length * S₀) w (blockWord S₀ ws) hw.1, hrest_pop]
    push_cast
    rw [hrest_num, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.sub_zero, zero_mul, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < ws.length := Finset.mem_range.mp hi
    have hexp1 : ws.length - (i + 1) = ws.length - 1 - i := by omega
    rw [hexp1, Nat.succ_mul, pow_add]
    ring

private lemma pow_add_mod_sq (x Δ : ℤ) (i : ℕ) :
    ∃ q : ℤ, (x + Δ) ^ i = x ^ i + (i : ℤ) * x ^ (i - 1) * Δ + Δ ^ 2 * q := by
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨q, hq⟩ := ih
    cases i with
    | zero => exact ⟨0, by simp⟩
    | succ i' =>
      refine ⟨(x + Δ) * q + ((i' + 1 : ℕ) : ℤ) * x ^ i', ?_⟩
      rw [pow_succ, hq]
      simp only [Nat.add_sub_cancel]
      push_cast
      rw [pow_succ x i']
      ring

/-- **Exact `p`-adic 0th-moment & 1st-moment LTE obstruction for equal-weight block words:**
When `p^a ∣ Δ = 2^S₀ - 3^K₀`, any `m`-block word `w = w_0 ‖ ... ‖ w_{m-1}` of equal block
weights `K₀` satisfies BOTH:
1. Modulo `p^a` (0th block moment): `C(w) ≡ 3^((m-1)K₀) · ∑ C(w_i) (mod p^a)`;
2. Modulo `p^(2a)` (coupled 0th + 1st moment, controlling the LTE lift `p^(a+1) ∣ 2^(mS₀) - 3^(mK₀)`
   when `p ∣ m`): `3^K₀ · C(w) ≡ 3^(mK₀) · ∑ C(w_i) + 3^((m-1)K₀) · Δ · ∑ i · C(w_i) (mod p^(2a))`. -/
theorem blockWord_lte_moment_congr {S₀ K₀ p a : ℕ} {ws : List ℕ}
    (hws : ∀ w ∈ ws, w < 2 ^ S₀ ∧ popc S₀ w = K₀)
    (hd : (p : ℤ) ^ a ∣ (2 : ℤ) ^ S₀ - 3 ^ K₀) :
    let m := ws.length
    let Δ : ℤ := (2 : ℤ) ^ S₀ - 3 ^ K₀
    let M0 : ℤ := ∑ i ∈ Finset.range m, (num S₀ (ws.getD i 0) : ℤ)
    let M1 : ℤ := ∑ i ∈ Finset.range m, (i : ℤ) * (num S₀ (ws.getD i 0) : ℤ)
    ((p : ℤ) ^ a ∣ (num (m * S₀) (blockWord S₀ ws) : ℤ) - (3 : ℤ) ^ ((m - 1) * K₀) * M0) ∧
    ((p : ℤ) ^ (2 * a) ∣
      (3 : ℤ) ^ K₀ * (num (m * S₀) (blockWord S₀ ws) : ℤ) -
        ((3 : ℤ) ^ (m * K₀) * M0 + (3 : ℤ) ^ ((m - 1) * K₀) * Δ * M1)) := by
  dsimp only
  set m := ws.length
  set Δ : ℤ := (2 : ℤ) ^ S₀ - 3 ^ K₀
  have h2eq : (2 : ℤ) ^ S₀ = (3 : ℤ) ^ K₀ + Δ := by dsimp [Δ]; ring
  have hnum := num_blockWord_equal_weight S₀ K₀ ws hws
  have hsq : (p : ℤ) ^ (2 * a) ∣ Δ ^ 2 := by
    rw [show 2 * a = a + a by omega, pow_add, sq]
    exact mul_dvd_mul hd hd
  constructor
  · rw [hnum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i hi => ?_
    have him : i < m := Finset.mem_range.mp hi
    obtain ⟨q, hq⟩ := pow_add_mod_sq ((3 : ℤ) ^ K₀) Δ i
    have hpow2 : (2 : ℤ) ^ (i * S₀) = ((3 : ℤ) ^ K₀ + Δ) ^ i := by
      rw [mul_comm, pow_mul, h2eq]
    rw [hpow2, hq]
    have hcomb : (3 : ℤ) ^ ((m - 1 - i) * K₀) * ((3 : ℤ) ^ K₀) ^ i = (3 : ℤ) ^ ((m - 1) * K₀) := by
      rw [← pow_mul, ← pow_add, mul_comm K₀ i, ← add_mul, show m - 1 - i + i = m - 1 by omega]
    have hdiff : (3 : ℤ) ^ ((m - 1 - i) * K₀) *
          (((3 : ℤ) ^ K₀) ^ i + (i : ℤ) * ((3 : ℤ) ^ K₀) ^ (i - 1) * Δ + Δ ^ 2 * q) *
          (num S₀ (ws.getD i 0) : ℤ) -
        (3 : ℤ) ^ ((m - 1) * K₀) * (num S₀ (ws.getD i 0) : ℤ) =
        Δ * ((3 : ℤ) ^ ((m - 1 - i) * K₀) *
          ((i : ℤ) * ((3 : ℤ) ^ K₀) ^ (i - 1) + Δ * q) * (num S₀ (ws.getD i 0) : ℤ)) := by
      calc _ = ((3 : ℤ) ^ ((m - 1 - i) * K₀) * ((3 : ℤ) ^ K₀) ^ i - (3 : ℤ) ^ ((m - 1) * K₀)) *
              (num S₀ (ws.getD i 0) : ℤ) +
            Δ * ((3 : ℤ) ^ ((m - 1 - i) * K₀) *
              ((i : ℤ) * ((3 : ℤ) ^ K₀) ^ (i - 1) + Δ * q) * (num S₀ (ws.getD i 0) : ℤ)) := by ring
        _ = _ := by rw [hcomb, sub_self, zero_mul, zero_add]
    rw [hdiff]
    exact dvd_mul_of_dvd_left hd _
  · rw [hnum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i hi => ?_
    have him : i < m := Finset.mem_range.mp hi
    obtain ⟨q, hq⟩ := pow_add_mod_sq ((3 : ℤ) ^ K₀) Δ i
    have hpow2 : (2 : ℤ) ^ (i * S₀) = ((3 : ℤ) ^ K₀ + Δ) ^ i := by
      rw [mul_comm, pow_mul, h2eq]
    rw [hpow2, hq]
    have hcomb0 : (3 : ℤ) ^ K₀ * (3 : ℤ) ^ ((m - 1 - i) * K₀) * ((3 : ℤ) ^ K₀) ^ i =
        (3 : ℤ) ^ (m * K₀) := by
      rw [← pow_mul, ← pow_add, ← pow_add, mul_comm K₀ i]
      congr 1
      have : K₀ + (m - 1 - i) * K₀ + i * K₀ = (1 + (m - 1 - i) + i) * K₀ := by ring
      rw [this, show 1 + (m - 1 - i) + i = m by omega]
    have hcomb1 : (i : ℤ) * ((3 : ℤ) ^ K₀ * (3 : ℤ) ^ ((m - 1 - i) * K₀) * ((3 : ℤ) ^ K₀) ^ (i - 1)) =
        (i : ℤ) * (3 : ℤ) ^ ((m - 1) * K₀) := by
      cases i with
      | zero => simp
      | succ i' =>
        congr 1
        rw [Nat.add_sub_cancel, ← pow_mul, ← pow_add, ← pow_add, mul_comm K₀ i']
        congr 1
        have : K₀ + (m - 1 - (i' + 1)) * K₀ + i' * K₀ = (1 + (m - 1 - (i' + 1)) + i') * K₀ := by ring
        rw [this, show 1 + (m - 1 - (i' + 1)) + i' = m - 1 by omega]
    have hdiff : (3 : ℤ) ^ K₀ * ((3 : ℤ) ^ ((m - 1 - i) * K₀) *
          (((3 : ℤ) ^ K₀) ^ i + (i : ℤ) * ((3 : ℤ) ^ K₀) ^ (i - 1) * Δ + Δ ^ 2 * q) *
          (num S₀ (ws.getD i 0) : ℤ)) -
        ((3 : ℤ) ^ (m * K₀) * (num S₀ (ws.getD i 0) : ℤ) +
          (3 : ℤ) ^ ((m - 1) * K₀) * Δ * ((i : ℤ) * (num S₀ (ws.getD i 0) : ℤ))) =
        Δ ^ 2 * ((3 : ℤ) ^ K₀ * (3 : ℤ) ^ ((m - 1 - i) * K₀) * q * (num S₀ (ws.getD i 0) : ℤ)) := by
      calc _ = ((3 : ℤ) ^ K₀ * (3 : ℤ) ^ ((m - 1 - i) * K₀) * ((3 : ℤ) ^ K₀) ^ i -
              (3 : ℤ) ^ (m * K₀)) * (num S₀ (ws.getD i 0) : ℤ) +
            ((i : ℤ) * ((3 : ℤ) ^ K₀ * (3 : ℤ) ^ ((m - 1 - i) * K₀) * ((3 : ℤ) ^ K₀) ^ (i - 1)) -
              (i : ℤ) * (3 : ℤ) ^ ((m - 1) * K₀)) * Δ * (num S₀ (ws.getD i 0) : ℤ) +
            Δ ^ 2 * ((3 : ℤ) ^ K₀ * (3 : ℤ) ^ ((m - 1 - i) * K₀) * q *
              (num S₀ (ws.getD i 0) : ℤ)) := by ring
        _ = _ := by rw [hcomb0, hcomb1, sub_self, sub_self]; ring
    rw [hdiff]
    exact dvd_mul_of_dvd_left hsq _

/-- **Exact repeat-word identity:** for an `m`-fold repeated word `u^m`,
`(2^S₀ - 3^K₀) · num(m S₀, u^m) = (2^(m S₀) - 3^(m K₀)) · num(S₀, u)`.
Explains why algebraic factors like `1753 = 2^10 + 3^6` at `(K=12, S=20)` annihilate all
half-periodic words `u ‖ u`. -/
theorem num_repeat_exact {S₀ u m : ℕ} (hu : u < 2 ^ S₀) :
    ((2 : ℤ) ^ S₀ - 3 ^ popc S₀ u) * (num (m * S₀) (blockWord S₀ (List.replicate m u)) : ℤ) =
      ((2 : ℤ) ^ (m * S₀) - 3 ^ (m * popc S₀ u)) * (num S₀ u : ℤ) := by
  induction m with
  | zero => simp [blockWord, num]
  | succ m ih =>
    have hws : ∀ w ∈ List.replicate m u, w < 2 ^ S₀ ∧ popc S₀ w = popc S₀ u := fun w hw => by
      rw [List.mem_replicate] at hw
      exact ⟨hw.2 ▸ hu, hw.2 ▸ rfl⟩
    have hpop := popc_blockWord_equal_weight S₀ (popc S₀ u) (List.replicate m u) hws
    rw [List.length_replicate] at hpop
    simp only [List.replicate_succ, blockWord, Nat.succ_mul, add_comm (m * S₀) S₀]
    rw [num_add_mul_two_pow S₀ (m * S₀) u (blockWord S₀ (List.replicate m u)) hu, hpop]
    push_cast
    rw [mul_add, mul_left_comm _ ((2 : ℤ) ^ S₀), ih, pow_add, pow_add]
    ring

/-- The `m`-circuit fall-sum: `∑_{i=0}^{m-1} 3^(R_{i+1}) · 2^(P_i + r_i) · (2^{f_i} - 1)`. -/
def circuitFallSum : List Circuit → ℕ
  | [] => 0
  | c :: cs => 3 ^ circuitOdds cs * 2 ^ c.rise * (2 ^ c.fall - 1) +
      2 ^ (c.rise + c.fall) * circuitFallSum cs

/-- **Exact `m`-circuit telescoping identity:**
`circuitOffset(cs) + (2^S - 3^K) = circuitFallSum(cs)`. -/
theorem circuitOffset_add_denom_eq_fallSum (cs : List Circuit) :
    (circuitOffset cs : ℤ) + ((2 : ℤ) ^ circuitSteps cs - 3 ^ circuitOdds cs) =
      (circuitFallSum cs : ℤ) := by
  induction cs with
  | nil => simp [circuitOffset, circuitSteps, circuitOdds, circuitFallSum]
  | cons c cs ih =>
    have hsteps : circuitSteps (c :: cs) = (c.rise + c.fall) + circuitSteps cs := rfl
    have hodds : circuitOdds (c :: cs) = c.rise + circuitOdds cs := rfl
    rw [hsteps, hodds]
    simp only [circuitOffset, circuitFallSum]
    have h23 : 2 ^ c.rise ≤ 3 ^ c.rise := Nat.pow_le_pow_left (by decide : 2 ≤ 3) c.rise
    have h1f : 1 ≤ 2 ^ c.fall := Nat.one_le_pow _ _ (by decide)
    push_cast [Nat.cast_sub h23, Nat.cast_sub h1f]
    rw [pow_add (2 : ℤ) (c.rise + c.fall), pow_add (3 : ℤ) c.rise, pow_add (2 : ℤ) c.rise]
    linear_combination (2 : ℤ) ^ c.rise * (2 : ℤ) ^ c.fall * ih

/-- For any closed `m`-circuit Collatz cycle `CircuitPath x cs x`,
`(2^S - 3^K) · (x + 1) = circuitFallSum(cs)`. -/
theorem circuit_cycle_fallSum_eq {x : ℕ} {cs : List Circuit} (hp : CircuitPath x cs x) :
    ((2 : ℤ) ^ circuitSteps cs - 3 ^ circuitOdds cs) * ((x + 1 : ℕ) : ℤ) =
      (circuitFallSum cs : ℤ) := by
  have haff := hp.affine
  have hfun : ((2 : ℤ) ^ circuitSteps cs - 3 ^ circuitOdds cs) * (x : ℤ) =
      (circuitOffset cs : ℤ) := by
    have hcast : ((2 ^ circuitSteps cs * x : ℕ) : ℤ) =
        ((3 ^ circuitOdds cs * x + circuitOffset cs : ℕ) : ℤ) := by exact_mod_cast haff
    push_cast at hcast
    linarith
  have htel := circuitOffset_add_denom_eq_fallSum cs
  push_cast
  linarith

/-- **1-circuit multiplicative-order coupling (`p`-adic):**
In any 1-circuit cycle `c.Fits x x`, every odd prime power `p^e ∣ 2^(K+L) - 3^K` (`p ≥ 5`)
simultaneously divides BOTH `2^L - 1` (forcing `ord_{p^e}(2) ∣ L`) AND `3^K - 2^K`
(forcing `ord_{p^e}(2/3) ∣ K`). -/
theorem one_circuit_order_coupling {c : Circuit} {x p e : ℕ} (hc : c.Fits x x)
    (hd : p ^ e ∣ 2 ^ (c.rise + c.fall) - 3 ^ c.rise) :
    p ^ e ∣ 2 ^ c.fall - 1 ∧ p ^ e ∣ 3 ^ c.rise - 2 ^ c.rise := by
  have haff := hc.affine
  obtain ⟨a, _, _, hx, hy, _⟩ := hc
  have hceq := one_circuit_cofactor_eq hx hy
  have hL : p ^ e ∣ 2 ^ c.fall - 1 := hceq ▸ dvd_mul_of_dvd_left hd a
  have hsub : (2 ^ (c.rise + c.fall) - 3 ^ c.rise) * x = 3 ^ c.rise - 2 ^ c.rise := by
    rw [Nat.sub_mul]; omega
  have hK : p ^ e ∣ 3 ^ c.rise - 2 ^ c.rise := hsub ▸ dvd_mul_of_dvd_left hd x
  exact ⟨hL, hK⟩

/-- Cycle numerator directly from an explicit list of `K` odd-step positions `a : ℕ → ℕ`. -/
def posNum (K : ℕ) (a : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range K, 3 ^ (K - 1 - j) * 2 ^ (a j)

/-- **General `ord_{p^e}(2/3)` periodic grouping theorem:**
For any modulus `M` coprime to `6` and any period `d ≥ 1` of `2/3` modulo `M`
(i.e. `(2 : ZMod M)^d = (3 : ZMod M)^d`, in particular `d = orderOf ((2 : ZMod M) * 3⁻¹)`),
grouping the odd-step sum `C(a) = ∑_{j < K} 3^(K-1-j) 2^(a_j)` by `j mod d` yields
`C(a) ≡ 3^(K-1) · ∑_{r < d} (2/3)^r · (∑_{j < K, j ≡ r mod d} 2^(a_j - j)) (mod M)`. -/
theorem posNum_zmod_periodic_grouping {M K d : ℕ} (hM : 0 < M) (hd : 0 < d) (hK : 0 < K)
    (hcop3 : Nat.Coprime 3 M) (hper : (2 : ZMod M) ^ d = (3 : ZMod M) ^ d)
    (a : ℕ → ℕ) (ha : ∀ j < K, j ≤ a j) :
    (posNum K a : ZMod M) =
      (3 : ZMod M) ^ (K - 1) *
        ∑ r ∈ Finset.range d,
          ((2 : ZMod M) * (3 : ZMod M)⁻¹) ^ r *
            ∑ j ∈ (Finset.range K).filter (fun j => j % d = r),
              (2 : ZMod M) ^ (a j - j) := by
  have : NeZero M := ⟨hM.ne'⟩
  have h3u : IsUnit (3 : ZMod M) := (ZMod.isUnit_iff_coprime 3 M).mpr hcop3
  have h3inv : (3 : ZMod M) * (3 : ZMod M)⁻¹ = 1 := ZMod.mul_inv_of_unit 3 h3u
  have hratio_per : ((2 : ZMod M) * (3 : ZMod M)⁻¹) ^ d = 1 := by
    rw [mul_pow, hper, ← mul_pow, h3inv, one_pow]
  have hratio_mod : ∀ j : ℕ, ((2 : ZMod M) * (3 : ZMod M)⁻¹) ^ j =
      ((2 : ZMod M) * (3 : ZMod M)⁻¹) ^ (j % d) := fun j => by
    conv_lhs => rw [← Nat.div_add_mod j d, pow_add, pow_mul, hratio_per, one_pow, one_mul]
  have hterm : ∀ j ∈ Finset.range K,
      ((3 ^ (K - 1 - j) * 2 ^ (a j) : ℕ) : ZMod M) =
        (3 : ZMod M) ^ (K - 1) * (((2 : ZMod M) * (3 : ZMod M)⁻¹) ^ (j % d) *
          (2 : ZMod M) ^ (a j - j)) := by
    intro j hj
    have hjK : j < K := Finset.mem_range.mp hj
    have hja : j ≤ a j := ha j hjK
    rw [← hratio_mod j]
    push_cast
    rw [mul_pow]
    have h2split : (2 : ZMod M) ^ a j = (2 : ZMod M) ^ j * (2 : ZMod M) ^ (a j - j) := by
      rw [← pow_add, Nat.add_sub_cancel' hja]
    have h3split : (3 : ZMod M) ^ (K - 1) * ((3 : ZMod M)⁻¹) ^ j =
        (3 : ZMod M) ^ (K - 1 - j) := by
      have hk : K - 1 = (K - 1 - j) + j := by omega
      conv_lhs => rw [hk]
      rw [pow_add, mul_assoc, ← mul_pow, h3inv, one_pow, mul_one]
    rw [h2split, ← h3split]
    ring
  unfold posNum
  rw [Nat.cast_sum]
  calc ∑ j ∈ Finset.range K, ((3 ^ (K - 1 - j) * 2 ^ a j : ℕ) : ZMod M)
      = ∑ j ∈ Finset.range K,
          (3 : ZMod M) ^ (K - 1) * (((2 : ZMod M) * (3 : ZMod M)⁻¹) ^ (j % d) *
            (2 : ZMod M) ^ (a j - j)) := Finset.sum_congr rfl hterm
    _ = (3 : ZMod M) ^ (K - 1) * ∑ j ∈ Finset.range K,
          ((2 : ZMod M) * (3 : ZMod M)⁻¹) ^ (j % d) * (2 : ZMod M) ^ (a j - j) := by
        rw [Finset.mul_sum]
    _ = (3 : ZMod M) ^ (K - 1) *
          ∑ r ∈ Finset.range d,
            ∑ j ∈ (Finset.range K).filter (fun j => j % d = r),
              ((2 : ZMod M) * (3 : ZMod M)⁻¹) ^ (j % d) * (2 : ZMod M) ^ (a j - j) := by
        congr 1
        symm
        exact Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_range.mpr (Nat.mod_lt j hd)) _
    _ = (3 : ZMod M) ^ (K - 1) *
          ∑ r ∈ Finset.range d,
            ((2 : ZMod M) * (3 : ZMod M)⁻¹) ^ r *
              ∑ j ∈ (Finset.range K).filter (fun j => j % d = r),
                (2 : ZMod M) ^ (a j - j) := by
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [(Finset.mem_filter.mp hj).2]

/-- **Exact `p = 5` alternating-sum law (`ord_5(2/3) = 2`):**
Since `2/3 ≡ -1 (mod 5)`, `5 ∣ posNum K a` if and only if the even-index and odd-index sums of
`2^(a_j - j)` are congruent modulo `5`. -/
theorem five_dvd_posNum_iff_alternating {K : ℕ} (hK : 0 < K) (a : ℕ → ℕ) (ha : ∀ j < K, j ≤ a j) :
    5 ∣ posNum K a ↔
      (∑ j ∈ (Finset.range K).filter (fun j => j % 2 = 0), (2 : ZMod 5) ^ (a j - j)) =
      (∑ j ∈ (Finset.range K).filter (fun j => j % 2 = 1), (2 : ZMod 5) ^ (a j - j)) := by
  have hg := posNum_zmod_periodic_grouping (M := 5) (K := K) (d := 2) (by decide) (by decide) hK
    (by decide) (by decide) a ha
  have h3inv : (3 : ZMod 5) * (3 : ZMod 5)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit 3 ((ZMod.isUnit_iff_coprime 3 5).mpr (by decide))
  have h23 : (2 : ZMod 5) * (3 : ZMod 5)⁻¹ = -1 := by
    have h5 : (3 : ZMod 5) * (-1) = 2 := by decide
    have hmul : (3 : ZMod 5) * ((2 : ZMod 5) * (3 : ZMod 5)⁻¹) = (3 : ZMod 5) * (-1) := by
      rw [h5]; linear_combination 2 * h3inv
    exact ((ZMod.isUnit_iff_coprime 3 5).mpr (by decide)).mul_left_cancel hmul
  rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_mul, pow_one, h23,
    neg_one_mul, ← sub_eq_add_neg] at hg
  rw [← ZMod.natCast_eq_zero_iff, hg]
  have h3u : IsUnit ((3 : ZMod 5) ^ (K - 1)) :=
    ((ZMod.isUnit_iff_coprime 3 5).mpr (by decide)).pow (K - 1)
  rw [h3u.mul_right_eq_zero]
  exact sub_eq_zero

end Collatz.Wave11.ArchimedeanSignAndPadicBaker

/-! ## Axiom audit (all public theorems and lemmas) -/

#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.rad_pos
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.rad_one
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.rad_dvd_self
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.rad_le_self
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.rad_dvd_of_dvd
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.rad_le_of_dvd
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.rad_mul_le
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.rad_mul_of_coprime
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.rad_pow_of_pos
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.rad_prime
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.rad_two_pow_mul_three_pow
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.rad_collatz_triple_pos
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.rad_collatz_triple_neg
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.abc_collatz_denom_pos
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.abc_collatz_denom_neg
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.abc_collatz_gap_pos
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.abc_prime_pow_denom_bound
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.abc_square_prime_pow_denom_bound
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.cycle_equation_primitive_triple
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.one_circuit_denom_upper
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.abc_one_circuit_exp_bound
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.abc_one_circuit_finite
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.abc_m_circuit_tradeoff
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.abc_m_circuit_finite
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.abc_two_circuit_cofactor_bound
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.one_circuit_floor_eq
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.one_circuit_waring_identity
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.one_circuit_real_fract_trap
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.one_circuit_trivial_of_cofactor_one
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.one_circuit_cycle_trivial_of_idealWaring
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.neg_one_circuit_compatible_with_idealWaring
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.mahlerZNumber_step_law
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.mahlerZNumber_no_consecutive_odd
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.mahlerZNumber_affine_identity
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.mahlerZNumber_fract_expansion
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.dualMahlerZNumber_step_law
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.small_denom_exponent_bound
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.unit_denom_asymmetry
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.small_denom_pos_classification
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.small_denom_neg_classification
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.pos_cycle_eq_trivial_of_denom_le_23
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.neg_cycle_classification_of_denom_le_23
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.neg_sporadic_cycle_139
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.cycle_padicVal_coupling
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.cycle_lte_valuation_coupling
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.popc_add_mul_two_pow
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.num_add_mul_two_pow
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.popc_rotWord
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.num_rotWord_exact
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.dvd_num_rotWord_iff
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.blockWord_lt
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.popc_blockWord_equal_weight
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.num_blockWord_equal_weight
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.blockWord_lte_moment_congr
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.num_repeat_exact
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.circuitOffset_add_denom_eq_fallSum
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.circuit_cycle_fallSum_eq
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.one_circuit_order_coupling
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.posNum_zmod_periodic_grouping
#print axioms Collatz.Wave11.ArchimedeanSignAndPadicBaker.five_dvd_posNum_iff_alternating
