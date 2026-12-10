import Collatz.Statement
import Collatz.Theory.ValuationsAndOrders
import Collatz.Wave19.TwoAdicConjugacyAndBohmSontacchi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Theory T19 — Exact `p`-Adic Logarithm & Linear-Form Valuation Theory on `1 + p ℤ` (`p ≥ 5`) + Unconditional Zero-Floor/Zero-Baker Classification of Square & Prime-Power Collatz Denominators

This module develops two completely elementary, kernel-verified pillars using strictly targeted
already-built imports (zero monolithic `import Mathlib`, zero `ℚ_p` completion bloat, zero
floating-point arithmetic, zero `sorry` / `admit` / `native_decide` / custom `axiom`):

## Pillar 1 — Exact `p`-Adic Logarithm & Linear-Form Valuation Theory on `1 + p ℤ`
Pure exact `p`-local rational (`ℤ_{(p)} ⊂ ℚ`) and `ℤ / p^N ℤ` arithmetic:
- **`padicLogTrunc` & `padicLogMod`:** For an odd prime `p ≥ 3`, precision `N ≥ 1`, and `u : ℤ`,
  `padicLogTrunc p N u = ∑_{j=0}^{2N-1} (-1)^j (p u)^{j+1} / (j + 1) ∈ ℤ_{(p)} ⊂ ℚ`, with exact
  integer residue `padicLogMod p N u : ℤ` modulo `p^N` via Bezout inversion.
- **`padic_log_mul_modEq`:** Exact homomorphism mod `p^N` via an elementary closed-form finite
  binomial identity (zero polynomials, zero formal power series):
  `log_p((1 + p u)(1 + p v)) ≡ log_p(1 + p u) + log_p(1 + p v) (mod p^N)`.
- **`padic_log_pow_modEq`:** Exact power law `log_p((1 + p u)^k) ≡ k · log_p(1 + p u) (mod p^N)`.
- **`padic_log_valuation_isometry`:** Exact valuation isometry `v_p(log_p(1 + p u)) = 1 + v_p(u)`
  for every odd prime `p ≥ 3` and every `u ≠ 0` (and on `padicLogMod p N u` whenever `p^N ∤ p u`).
- **`padic_val_two_pow_sub_three_pow_linear_form` & `padic_val_shifted_linear_form`:**
  For every prime `p ≥ 5` with `2^r = 1 + p u`, `3^s = 1 + p v` (`r, s ≥ 1`), every `q₁, q₂ : ℕ`
  with `2^(q₁ r) ≠ 3^(q₂ s)`, and every precision `N > v_p(2^(q₁ r) - 3^(q₂ s))`:
  `v_p(2^(q₁ r) - 3^(q₂ s)) = v_p(q₁ · log_p(2^r) - q₂ · log_p(3^s))`
  (plus the general shifted coset version `2^(a₀ + q₁ r) - 3^(b₀ + q₂ s)`).
- **`padic_hensel_lift_criterion` & `padic_hensel_concrete_witnesses`:**
  Exact Hensel-lift lattice equivalence `p^e ∣ (2^(q₁ r) - 3^(q₂ s)) ↔ q₁ log_p(2^r) ≡ q₂ log_p(3^s) (mod p^e)`
  (with non-Wieferich reduction to a linear congruence mod `p^(e - e₀)` of density `p^{-(e - e₀)}`),
  plus fast kernel-verified valuations for Collatz convergents:
  `v_5(2^24727 - 3^15601) = 2`, `v_5(2^630138897 - 3^397573379) = 1`, and `v_7(2^149 - 3^94) = 3`.

## Pillar 2 — Complete Elementary Zero-Floor/Zero-Baker Classification of Square & Prime-Power Collatz Denominators
Directly anchored to frozen `Collatz.iter` via `bohm_sontacchi_equivalence` and
`catalan_two_pow_sub_three_pow_eq_one` (zero `RawFloor`, zero Baker):
- **`collatz_den_mod_eight_classes`:** For all `K ≥ 1, S ≥ 3` with `3^K < 2^S`,
  `(2^S - 3^K) % 8 = 5` (if `K` odd) or `7` (if `K` even).
- **`collatz_den_never_perfect_square`:** `2^S - 3^K = m^2 ↔ (K = 1 ∧ S = 2 ∧ m = 1)`.
- **`collatz_den_prime_pow_classification_mod_24`:** For every prime `p` and `K, S, e ≥ 1` with
  `3^K < 2^S` and `2^S - 3^K = p^e`: `e` MUST be odd, `p ∉ {2, 3}`, `p % 8 ∉ {1, 3}`, and if
  `p % 24 = 7` then uniquely `(K, S, p, e) = (2, 4, 7, 1)`.
- **`no_nontrivial_cycle_den_seven` & `no_nontrivial_cycle_square_or_five_eighths_prime_pow_den`:**
  Directly on frozen `Collatz.iter`, no nontrivial odd cycle (`n > 1`) can EVER have denominator
  `2^S - 3^K = m^2` (any square), `2^S - 3^K = p^e` with even `e`, or `2^S - 3^K = p^e` for `p ∈ {2, 3}`
  or ANY of the **5 / 8 (`62.5%`)** prime residue classes `p % 24 ∈ {1, 7, 11, 17, 19}` (including `p = 7`).
- **`surviving_mod_24_boundary_witnesses`:** Sharp boundary certification showing all 3 surviving
  classes `{5, 13, 23} mod 24` genuinely realize `2^S - 3^K = p^e` (including odd higher power
  `2^7 - 3^1 = 5^3`) and primitive `3n + d` cycles for `d ∈ {5, 13, 23}`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace Collatz.Theory.PadicLinearFormsAndPrimePowerDens

open Collatz
open Collatz.Theory
open Collatz.Wave19.TwoAdicConjugacyAndBohmSontacchi

/-! ## Section 1: Exact `p`-Local Rational Arithmetic (`ℤ_{(p)} ⊂ ℚ`) and Reduction Modulo `p^N` -/

/-- A rational number `q : ℚ` is `p`-local (`q ∈ ℤ_{(p)}`) if `p` does not divide its reduced
denominator `q.den`. -/
def IsPLocal (p : ℕ) (q : ℚ) : Prop :=
  ¬ (p ∣ q.den)

/-- The `p`-adic valuation of a `p`-local rational `q : ℚ` (with finite convention `0` at `q = 0`). -/
def padicValPLocal (p : ℕ) (q : ℚ) : ℕ :=
  padicValInt p q.num

/-- Congruence modulo `p^N` on `p`-local rationals: `x - y ∈ p^N · ℤ_{(p)}`. -/
def PLocalModEq (p N : ℕ) (x y : ℚ) : Prop :=
  IsPLocal p (x - y) ∧ (p : ℤ) ^ N ∣ (x - y).num

/-- Exact integer representative of a `p`-local rational `q` modulo `p^N`, computed via Bezout
inversion of `q.den` modulo `p^N`. -/
def ratModPow (p N : ℕ) (q : ℚ) : ℤ :=
  (q.num * (bezoutCoeffs q.den (p ^ N)).1) % ((p : ℤ) ^ N)

private lemma isPrime_two_le {p : ℕ} (hp : IsPrime p) : 2 ≤ p := hp.1

private lemma isPrime_pos {p : ℕ} (hp : IsPrime p) : 0 < p := by
  have := hp.1; omega

private lemma isPrime_pow_coprime {p b k : ℕ} (hp : IsPrime p) (hb : ¬ (p ∣ b)) :
    Nat.Coprime (p ^ k) b :=
  (hp.coprime_of_not_dvd hb).pow_left k

private lemma int_dvd_mul_cancel_right {p k : ℕ} {a b : ℤ}
    (hp : IsPrime p) (hb : ¬ (p ∣ b.natAbs)) :
    (p : ℤ) ^ k ∣ a * b ↔ (p : ℤ) ^ k ∣ a := by
  constructor
  · intro h
    have hnat : p ^ k ∣ a.natAbs * b.natAbs := by
      have h1 := Int.natAbs_dvd_natAbs.mpr h
      simpa only [Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul] using h1
    have hcop : Nat.Coprime (p ^ k) b.natAbs := isPrime_pow_coprime hp hb
    have hda : p ^ k ∣ a.natAbs := hcop.dvd_of_dvd_mul_right hnat
    have h2 : ((p ^ k : ℕ) : ℤ) ∣ a := Int.ofNat_dvd_left.mpr hda
    simpa only [Nat.cast_pow] using h2
  · intro h
    exact dvd_mul_of_dvd_left h b

/-- Core `p`-locality characterization for any fraction `(a : ℚ) / (b : ℚ)` with `p ∤ |b|`. -/
private lemma rat_div_pLocal_props {p : ℕ} (hp : IsPrime p) (a b : ℤ)
    (hb0 : b ≠ 0) (hb : ¬ (p ∣ b.natAbs)) :
    let q : ℚ := (a : ℚ) / (b : ℚ)
    IsPLocal p q ∧
    (∀ k : ℕ, (p : ℤ) ^ k ∣ q.num ↔ (p : ℤ) ^ k ∣ a) ∧
    padicValPLocal p q = padicValInt p a := by
  intro q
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
  have hloc : IsPLocal p q := fun hpd => hb (dvd_trans hpd hdvd_nat)
  have hden_not : ¬ (p ∣ (q.den : ℤ).natAbs) := by simpa only [IsPLocal, Int.natAbs_natCast] using hloc
  have hdvd_iff : ∀ k : ℕ, (p : ℤ) ^ k ∣ q.num ↔ (p : ℤ) ^ k ∣ a := by
    intro k
    rw [← int_dvd_mul_cancel_right hp hb, hcrossZ, int_dvd_mul_cancel_right hp hden_not]
  refine ⟨hloc, hdvd_iff, ?_⟩
  unfold padicValPLocal
  by_cases ha0 : a = 0
  · subst ha0
    have hq0 : q = 0 := by simp [q]
    simp [hq0]
  · have hqnum0 : q.num ≠ 0 := by
      intro h0
      have hmul0 : a * (q.den : ℤ) = 0 := by rw [← hcrossZ, h0, zero_mul]
      rcases mul_eq_zero.mp hmul0 with h | h
      · exact ha0 h
      · exact q.den_nz (Int.natCast_eq_zero.mp h)
    apply (padicValInt_eq_iff hp.1 hqnum0).2
    constructor
    · exact (hdvd_iff _).mpr (pow_padicValInt_dvd hp.1 a)
    · intro hsucc
      exact not_pow_succ_padicValInt_dvd hp.1 ha0 ((hdvd_iff _).mp hsucc)

private lemma isPLocal_intCast (p : ℕ) (hp : IsPrime p) (z : ℤ) : IsPLocal p (z : ℚ) := by
  unfold IsPLocal
  rw [Rat.den_intCast]
  intro h
  have := Nat.le_of_dvd (by decide) h
  have := hp.1
  omega

private lemma isPLocal_zero (p : ℕ) (hp : IsPrime p) : IsPLocal p 0 := by
  simpa using isPLocal_intCast p hp 0

private lemma isPLocal_neg {p : ℕ} {q : ℚ} (hq : IsPLocal p q) : IsPLocal p (-q) := by
  unfold IsPLocal at hq ⊢
  simpa [Rat.neg_den] using hq

private lemma rat_eq_num_div_den_int (q : ℚ) :
    q = ((q.num : ℤ) : ℚ) / (((q.den : ℕ) : ℤ) : ℚ) := by
  simpa only [Int.cast_natCast] using (Rat.num_div_den q).symm

private lemma isPLocal_add {p : ℕ} (hp : IsPrime p) {x y : ℚ}
    (hx : IsPLocal p x) (hy : IsPLocal p y) : IsPLocal p (x + y) := by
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
    rcases hp.dvd_mul h with h1 | h2
    · exact hx h1
    · exact hy h2
  exact (rat_div_pLocal_props hp _ _ hb0 hb).1

private lemma isPLocal_sub {p : ℕ} (hp : IsPrime p) {x y : ℚ}
    (hx : IsPLocal p x) (hy : IsPLocal p y) : IsPLocal p (x - y) := by
  rw [sub_eq_add_neg]
  exact isPLocal_add hp hx (isPLocal_neg hy)

private lemma isPLocal_mul {p : ℕ} (hp : IsPrime p) {x y : ℚ}
    (hx : IsPLocal p x) (hy : IsPLocal p y) : IsPLocal p (x * y) := by
  have hxden : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hyden : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  have hEq : x * y = (((x.num * y.num : ℤ)) : ℚ) /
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
    rcases hp.dvd_mul h with h1 | h2
    · exact hx h1
    · exact hy h2
  exact (rat_div_pLocal_props hp _ _ hb0 hb).1

private lemma isPLocal_sum {p : ℕ} (hp : IsPrime p) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPLocal p (f i)) : IsPLocal p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isPLocal_zero p hp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPLocal_add hp (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma pLocal_dvd_add {p k : ℕ} (hp : IsPrime p) {x y : ℚ}
    (hx : IsPLocal p x) (hy : IsPLocal p y)
    (hdx : (p : ℤ) ^ k ∣ x.num) (hdy : (p : ℤ) ^ k ∣ y.num) :
    IsPLocal p (x + y) ∧ (p : ℤ) ^ k ∣ (x + y).num := by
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
    rcases hp.dvd_mul h with h1 | h2
    · exact hx h1
    · exact hy h2
  have hprops := rat_div_pLocal_props hp (x.num * (y.den : ℤ) + y.num * (x.den : ℤ))
    ((x.den : ℤ) * (y.den : ℤ)) hb0 hb
  refine ⟨hprops.1, (hprops.2.1 k).mpr ?_⟩
  exact Int.dvd_add (dvd_mul_of_dvd_left hdx _) (dvd_mul_of_dvd_left hdy _)

private lemma pLocal_dvd_sum {p k : ℕ} (hp : IsPrime p) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPLocal p (f i) ∧ (p : ℤ) ^ k ∣ (f i).num) :
    IsPLocal p (∑ i ∈ s, f i) ∧ (p : ℤ) ^ k ∣ (∑ i ∈ s, f i).num := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨isPLocal_zero p hp, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact pLocal_dvd_add hp h1.1 h2.1 h1.2 h2.2

private lemma pLocal_dvd_mul {p k : ℕ} (hp : IsPrime p) {x y : ℚ}
    (hx : IsPLocal p x) (hy : IsPLocal p y) (hdx : (p : ℤ) ^ k ∣ x.num) :
    IsPLocal p (x * y) ∧ (p : ℤ) ^ k ∣ (x * y).num := by
  have hxden : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hyden : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  have hEq : x * y = (((x.num * y.num : ℤ)) : ℚ) /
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
    rcases hp.dvd_mul h with h1 | h2
    · exact hx h1
    · exact hy h2
  have hprops := rat_div_pLocal_props hp (x.num * y.num) ((x.den : ℤ) * (y.den : ℤ)) hb0 hb
  exact ⟨hprops.1, (hprops.2.1 k).mpr (dvd_mul_of_dvd_left hdx _)⟩

private lemma pLocalModEq_refl {p N : ℕ} (hp : IsPrime p) (x : ℚ) : PLocalModEq p N x x := by
  unfold PLocalModEq
  simp [isPLocal_zero p hp]

private lemma pLocalModEq_symm {p N : ℕ} {x y : ℚ} (h : PLocalModEq p N x y) :
    PLocalModEq p N y x := by
  unfold PLocalModEq at h ⊢
  have hneg : y - x = -(x - y) := by ring
  rw [hneg]
  refine ⟨isPLocal_neg h.1, ?_⟩
  rw [Rat.neg_num]
  exact dvd_neg.mpr h.2

private lemma pLocalModEq_trans {p N : ℕ} (hp : IsPrime p) {x y z : ℚ}
    (h1 : PLocalModEq p N x y) (h2 : PLocalModEq p N y z) : PLocalModEq p N x z := by
  unfold PLocalModEq at h1 h2 ⊢
  have hsum : x - z = (x - y) + (y - z) := by ring
  rw [hsum]
  exact pLocal_dvd_add hp h1.1 h2.1 h1.2 h2.2

private lemma pLocalModEq_add {p N : ℕ} (hp : IsPrime p) {x₁ y₁ x₂ y₂ : ℚ}
    (h1 : PLocalModEq p N x₁ y₁) (h2 : PLocalModEq p N x₂ y₂) :
    PLocalModEq p N (x₁ + x₂) (y₁ + y₂) := by
  unfold PLocalModEq at h1 h2 ⊢
  have hsum : (x₁ + x₂) - (y₁ + y₂) = (x₁ - y₁) + (x₂ - y₂) := by ring
  rw [hsum]
  exact pLocal_dvd_add hp h1.1 h2.1 h1.2 h2.2

private lemma pLocalModEq_sub {p N : ℕ} (hp : IsPrime p) {x₁ y₁ x₂ y₂ : ℚ}
    (h1 : PLocalModEq p N x₁ y₁) (h2 : PLocalModEq p N x₂ y₂) :
    PLocalModEq p N (x₁ - x₂) (y₁ - y₂) := by
  unfold PLocalModEq at h1 h2 ⊢
  have hsum : (x₁ - x₂) - (y₁ - y₂) = (x₁ - y₁) + (-(x₂ - y₂)) := by ring
  rw [hsum]
  exact pLocal_dvd_add hp h1.1 (isPLocal_neg h2.1) h1.2 (by rw [Rat.neg_num]; exact dvd_neg.mpr h2.2)

private lemma pLocalModEq_mul_int {p N : ℕ} (hp : IsPrime p) (c : ℤ) {x y : ℚ}
    (h : PLocalModEq p N x y) :
    PLocalModEq p N ((c : ℚ) * x) ((c : ℚ) * y) := by
  unfold PLocalModEq at h ⊢
  have hfac : (c : ℚ) * x - (c : ℚ) * y = (x - y) * (c : ℚ) := by ring
  rw [hfac]
  exact pLocal_dvd_mul hp h.1 (isPLocal_intCast p hp c) h.2

private lemma pLocalModEq_mono {p M N : ℕ} (hMN : M ≤ N) {x y : ℚ}
    (h : PLocalModEq p N x y) : PLocalModEq p M x y := by
  refine ⟨h.1, dvd_trans (pow_dvd_pow (p : ℤ) hMN) h.2⟩

private lemma pLocalModEq_intCast_iff {p N : ℕ} (hp : IsPrime p) (a b : ℤ) :
    PLocalModEq p N (a : ℚ) (b : ℚ) ↔ (p : ℤ) ^ N ∣ (a - b) := by
  unfold PLocalModEq
  have hsub : (a : ℚ) - (b : ℚ) = ((a - b : ℤ) : ℚ) := by push_cast; ring
  rw [hsub, Rat.num_intCast]
  exact ⟨fun h => h.2, fun h => ⟨isPLocal_intCast p hp (a - b), h⟩⟩

private lemma pLocalModEq_ratModPow {p N : ℕ} (hp : IsPrime p) {q : ℚ} (hq : IsPLocal p q) :
    PLocalModEq p N q (ratModPow p N q : ℚ) := by
  have hcop : q.den.gcd (p ^ N) = 1 := (isPrime_pow_coprime hp hq).symm
  have hbez := bezout_spec q.den (p ^ N)
  rw [hcop] at hbez
  -- (q.den : ℤ) * c₁ + (p^N : ℤ) * c₂ = 1
  set c₁ := (bezoutCoeffs q.den (p ^ N)).1
  set c₂ := (bezoutCoeffs q.den (p ^ N)).2
  set r := ratModPow p N q
  have hmod_dvd : (p : ℤ) ^ N ∣ q.num * c₁ - r := by
    have hrem : (q.num * c₁) % ((p : ℤ) ^ N) = r := rfl
    have hdiv := Int.emod_add_mul_ediv (q.num * c₁) ((p : ℤ) ^ N)
    refine ⟨(q.num * c₁) / ((p : ℤ) ^ N), ?_⟩
    rw [hrem] at hdiv
    linarith
  have hnum_dvd : (p : ℤ) ^ N ∣ (q.num - r * (q.den : ℤ)) := by
    have hbez' : c₁ * (q.den : ℤ) + c₂ * ((p : ℤ) ^ N) = 1 := by
      simpa only [Nat.cast_pow, Nat.cast_one] using hbez
    have hid : q.num - r * (q.den : ℤ) =
        (q.num * c₁ - r) * (q.den : ℤ) + (p : ℤ) ^ N * (q.num * c₂) := by
      calc q.num - r * (q.den : ℤ)
          = q.num * (c₁ * (q.den : ℤ) + c₂ * (p : ℤ) ^ N) - r * (q.den : ℤ) := by rw [hbez', mul_one]
        _ = (q.num * c₁ - r) * (q.den : ℤ) + (p : ℤ) ^ N * (q.num * c₂) := by ring
    rw [hid]
    exact Int.dvd_add (dvd_mul_of_dvd_left hmod_dvd _) (dvd_mul_right _ _)
  have hqden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hEq : q - (r : ℚ) = ((q.num - r * (q.den : ℤ) : ℤ) : ℚ) / (((q.den : ℤ)) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    push_cast
    field_simp [hqden0]
  unfold PLocalModEq
  rw [hEq]
  have hb0 : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr q.den_nz
  have hb : ¬ (p ∣ (q.den : ℤ).natAbs) := by simpa only [IsPLocal, Int.natAbs_natCast] using hq
  have hprops := rat_div_pLocal_props hp (q.num - r * (q.den : ℤ)) (q.den : ℤ) hb0 hb
  exact ⟨hprops.1, (hprops.2.1 N).mpr hnum_dvd⟩

private lemma pLocalModEq_iff_ratModPow {p N : ℕ} (hp : IsPrime p) {x y : ℚ}
    (hx : IsPLocal p x) (hy : IsPLocal p y) :
    PLocalModEq p N x y ↔ (p : ℤ) ^ N ∣ (ratModPow p N x - ratModPow p N y) := by
  rw [← pLocalModEq_intCast_iff hp]
  constructor
  · intro h
    exact pLocalModEq_trans hp (pLocalModEq_symm (pLocalModEq_ratModPow hp hx))
      (pLocalModEq_trans hp h (pLocalModEq_ratModPow hp hy))
  · intro h
    exact pLocalModEq_trans hp (pLocalModEq_ratModPow hp hx)
      (pLocalModEq_trans hp h (pLocalModEq_symm (pLocalModEq_ratModPow hp hy)))

private lemma rat_num_ne_zero_iff {q : ℚ} : q.num ≠ 0 ↔ q ≠ 0 := by
  constructor
  · intro h hq; subst hq; exact h rfl
  · intro hq h0
    apply hq
    rw [← Rat.num_div_den q, h0]
    simp

private lemma padicValPLocal_eq_of_modEq {p N : ℕ} (hp : IsPrime p) {x y : ℚ}
    (hx : IsPLocal p x) (hy : IsPLocal p y) (hmod : PLocalModEq p N x y)
    (hx0 : x ≠ 0) (hlt : padicValPLocal p x < N) :
    y ≠ 0 ∧ padicValPLocal p y = padicValPLocal p x := by
  have hnum_x0 : x.num ≠ 0 := rat_num_ne_zero_iff.mpr hx0
  have hxd : (x.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr x.den_nz
  have hyd : (y.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr y.den_nz
  -- Express x - y with common denominator x.den * y.den
  have hEq : x - y = (((x.num * (y.den : ℤ) - y.num * (x.den : ℤ)) : ℤ) : ℚ) /
      ((((x.den : ℤ) * (y.den : ℤ)) : ℤ) : ℚ) := by
    have hxQ : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hyQ : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    field_simp [hxQ, hyQ]
  have hb0 : (x.den : ℤ) * (y.den : ℤ) ≠ 0 := mul_ne_zero hxd hyd
  have hb : ¬ (p ∣ ((x.den : ℤ) * (y.den : ℤ)).natAbs) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    intro h
    rcases hp.dvd_mul h with h1 | h2
    · exact hx h1
    · exact hy h2
  have hprops := rat_div_pLocal_props hp (x.num * (y.den : ℤ) - y.num * (x.den : ℤ))
    ((x.den : ℤ) * (y.den : ℤ)) hb0 hb
  have hdvd_diff : (p : ℤ) ^ N ∣ (x.num * (y.den : ℤ) - y.num * (x.den : ℤ)) := by
    have h2 := hmod.2
    rw [hEq] at h2
    exact (hprops.2.1 N).mp h2
  have hxd_not : ¬ (p ∣ (x.den : ℤ).natAbs) := by simpa only [IsPLocal, Int.natAbs_natCast] using hx
  have hyd_not : ¬ (p ∣ (y.den : ℤ).natAbs) := by simpa only [IsPLocal, Int.natAbs_natCast] using hy
  have hvx_mul : padicValInt p (x.num * (y.den : ℤ)) = padicValPLocal p x := by
    have hvyd : padicValInt p (y.den : ℤ) = 0 := by
      apply (padicValInt_eq_iff hp.1 hyd).2
      refine ⟨by simp, ?_⟩
      simpa only [zero_add, pow_one, Int.ofNat_dvd_left] using hyd_not
    rw [padicValInt_mul hp hnum_x0 hyd, hvyd, Nat.add_zero]
    rfl
  have hy_num_ne : y.num ≠ 0 := by
    intro hy0
    rw [hy0, zero_mul, sub_zero] at hdvd_diff
    have hdvd_x : (p : ℤ) ^ N ∣ x.num := (int_dvd_mul_cancel_right hp hyd_not).mp hdvd_diff
    have hle : N ≤ padicValInt p x.num := (padicValInt_dvd_iff hp.1 hnum_x0).mp hdvd_x
    unfold padicValPLocal at hlt
    omega
  refine ⟨rat_num_ne_zero_iff.mp hy_num_ne, ?_⟩
  have hvy_mul : padicValInt p (y.num * (x.den : ℤ)) = padicValPLocal p y := by
    have hvxd : padicValInt p (x.den : ℤ) = 0 := by
      apply (padicValInt_eq_iff hp.1 hxd).2
      refine ⟨by simp, ?_⟩
      simpa only [zero_add, pow_one, Int.ofNat_dvd_left] using hxd_not
    rw [padicValInt_mul hp hy_num_ne hxd, hvxd, Nat.add_zero]
    rfl
  have hxy_eq : y.num * (x.den : ℤ) =
      x.num * (y.den : ℤ) + -(x.num * (y.den : ℤ) - y.num * (x.den : ℤ)) := by ring
  rw [← hvy_mul, hxy_eq]
  by_cases hdiff0 : x.num * (y.den : ℤ) - y.num * (x.den : ℤ) = 0
  · rw [hdiff0, neg_zero, add_zero, hvx_mul]
  · have hndiff : -(x.num * (y.den : ℤ) - y.num * (x.den : ℤ)) ≠ 0 := neg_ne_zero.mpr hdiff0
    have hvdiff_ge : N ≤ padicValInt p (-(x.num * (y.den : ℤ) - y.num * (x.den : ℤ))) := by
      rw [padicValInt_neg]
      exact (padicValInt_dvd_iff hp.1 hdiff0).mp hdvd_diff
    have hneq : padicValInt p (x.num * (y.den : ℤ)) ≠
        padicValInt p (-(x.num * (y.den : ℤ) - y.num * (x.den : ℤ))) := by omega
    rw [padicValInt_add_eq_min hp.1 (mul_ne_zero hnum_x0 hyd) hndiff hneq, hvx_mul]
    exact Nat.min_eq_left (by omega)

private lemma pLocal_div_nat_val {p : ℕ} (hp : IsPrime p) (a : ℤ) (b : ℕ) (hb : 0 < b)
    (hle : padicVal p b ≤ padicValInt p a) :
    let q : ℚ := (a : ℚ) / (b : ℚ)
    IsPLocal p q ∧
    (∀ k : ℕ, (p : ℤ) ^ k ∣ q.num ↔ (p : ℤ) ^ (k + padicVal p b) ∣ a) ∧
    (a ≠ 0 → q ≠ 0 ∧ padicValPLocal p q = padicValInt p a - padicVal p b) := by
  intro q
  obtain ⟨d, hbd, hpd⟩ := padicVal_factor hp.1 hb
  have hd0 : d ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hbd; omega
  have hpv_dvd_a : (p : ℤ) ^ padicVal p b ∣ a := by
    by_cases ha0 : a = 0
    · simp [ha0]
    · exact (padicValInt_dvd_iff hp.1 ha0).mpr hle
  obtain ⟨a', ha'⟩ := hpv_dvd_a
  have hpvQ : ((p : ℚ) ^ padicVal p b) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := hp.1; omega))
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  have hq_eq : q = (a' : ℚ) / (((d : ℤ)) : ℚ) := by
    change (a : ℚ) / (b : ℚ) = (a' : ℚ) / (((d : ℤ)) : ℚ)
    have haQ : (a : ℚ) = (p : ℚ) ^ padicVal p b * (a' : ℚ) := by exact_mod_cast ha'
    have hbQ : (b : ℚ) = (p : ℚ) ^ padicVal p b * (d : ℚ) := by exact_mod_cast hbd
    rw [haQ, hbQ]
    push_cast
    field_simp [hpvQ, hdQ]
  have hdZ0 : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd0
  have hd_not : ¬ (p ∣ (d : ℤ).natAbs) := by simpa only [Int.natAbs_natCast] using hpd
  have hprops := rat_div_pLocal_props hp a' (d : ℤ) hdZ0 hd_not
  rw [← hq_eq] at hprops
  refine ⟨hprops.1, ?_, ?_⟩
  · intro k
    rw [hprops.2.1 k]
    have hpow0 : (p : ℤ) ^ padicVal p b ≠ 0 :=
      pow_ne_zero _ (Int.natCast_ne_zero.mpr (by have := hp.1; omega))
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [ha', hc, pow_add]
      ring
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have hmul : (p : ℤ) ^ padicVal p b * a' = (p : ℤ) ^ padicVal p b * ((p : ℤ) ^ k * c) := by
        rw [← ha', hc, pow_add]; ring
      exact mul_left_cancel₀ hpow0 hmul
  · intro ha0
    have ha'0 : a' ≠ 0 := by
      intro h0; rw [h0, mul_zero] at ha'; exact ha0 ha'
    have hq0 : q ≠ 0 := by
      rw [hq_eq]
      exact div_ne_zero (Int.cast_ne_zero.mpr ha'0) (Int.cast_ne_zero.mpr hdZ0)
    refine ⟨hq0, ?_⟩
    rw [hprops.2.2]
    have hpow0 : (p : ℤ) ^ padicVal p b ≠ 0 :=
      pow_ne_zero _ (Int.natCast_ne_zero.mpr (by have := hp.1; omega))
    have hvpow : padicValInt p ((p : ℤ) ^ padicVal p b) = padicVal p b := by
      rw [padicValInt_pow hp, padicValInt_natCast, padicVal_self hp.1, mul_one]
    have hva : padicValInt p a = padicVal p b + padicValInt p a' := by
      rw [ha', padicValInt_mul hp hpow0 ha'0, hvpow]
    omega

/-! ## Section 2: Truncated `p`-Adic Logarithm `padicLogTrunc` and Exact Homomorphism & Isometry Laws -/

/-- Exact truncated `p`-adic logarithm `log_p(1 + p u)` in `ℤ_{(p)} ⊂ ℚ`, summing `2 * N` terms
so that every omitted tail term and every homomorphism defect has `p`-adic valuation `≥ N`. -/
def padicLogTrunc (p N : ℕ) (u : ℤ) : ℚ :=
  ∑ j ∈ Finset.range (2 * N),
    ((-1 : ℚ) ^ j) * (((p : ℚ) * (u : ℚ)) ^ (j + 1)) / ((j + 1 : ℕ) : ℚ)

/-- Exact integer residue of `padicLogTrunc p N u` modulo `p^N`. -/
def padicLogMod (p N : ℕ) (u : ℤ) : ℤ :=
  ratModPow p N (padicLogTrunc p N u)

/-- Exact unit-power coordinate: `(1 + p u)^k = 1 + p · powUnit p u k`. -/
def powUnit (p : ℕ) (u : ℤ) (k : ℕ) : ℤ :=
  ((1 + (p : ℤ) * u) ^ k - 1) / (p : ℤ)

private lemma dvd_one_add_mul_pow_sub_one (p : ℕ) (u : ℤ) (k : ℕ) :
    (p : ℤ) ∣ (1 + (p : ℤ) * u) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hid : (1 + (p : ℤ) * u) ^ (k + 1) - 1 =
        ((1 + (p : ℤ) * u) ^ k - 1) * (1 + (p : ℤ) * u) + (p : ℤ) * u := by ring
    rw [hid]
    exact Int.dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_right _ _)

theorem one_add_mul_powUnit {p : ℕ} (_hp : 1 ≤ p) (u : ℤ) (k : ℕ) :
    1 + (p : ℤ) * powUnit p u k = (1 + (p : ℤ) * u) ^ k := by
  unfold powUnit
  have hdvd := dvd_one_add_mul_pow_sub_one p u k
  have hmul := Int.mul_ediv_cancel' hdvd
  omega

private lemma powUnit_zero (p : ℕ) (u : ℤ) : powUnit p u 0 = 0 := by
  simp [powUnit]

private lemma powUnit_succ {p : ℕ} (hp : 1 ≤ p) (u : ℤ) (k : ℕ) :
    powUnit p u (k + 1) = powUnit p u k + u + (p : ℤ) * powUnit p u k * u := by
  have hp0 : (p : ℤ) ≠ 0 := by omega
  have h1 := one_add_mul_powUnit hp u (k + 1)
  have h2 := one_add_mul_powUnit hp u k
  have h3 : (1 + (p : ℤ) * u) ^ (k + 1) = (1 + (p : ℤ) * u) ^ k * (1 + (p : ℤ) * u) := by ring
  rw [← h1, ← h2] at h3
  have h4 : (p : ℤ) * powUnit p u (k + 1) =
      (p : ℤ) * (powUnit p u k + u + (p : ℤ) * powUnit p u k * u) := by linarith
  exact mul_left_cancel₀ hp0 h4

private lemma three_pow_ge_two_mul_add_one (k : ℕ) : 2 * k + 1 ≤ 3 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

/-- Fundamental odd-prime valuation bound: for `p ≥ 3` and `j ≥ 1`, `2 * v_p(j) + 1 ≤ j`. -/
private lemma two_mul_padicVal_add_one_le {p j : ℕ} (hp : 3 ≤ p) (hj : 1 ≤ j) :
    2 * padicVal p j + 1 ≤ j := by
  have h1 := three_pow_ge_two_mul_add_one (padicVal p j)
  have h2 : 3 ^ padicVal p j ≤ p ^ padicVal p j := Nat.pow_le_pow_left hp _
  have h3 : p ^ padicVal p j ≤ j := Nat.le_of_dvd (by omega) (pow_padicVal_dvd (by omega) j)
  omega

private lemma padicVal_succ_le {p j : ℕ} (hp : 3 ≤ p) (hj : 1 ≤ j) :
    padicVal p j + 1 ≤ j := by
  have := two_mul_padicVal_add_one_le hp hj
  omega

private lemma padicVal_add_two_le {p j : ℕ} (hp : 3 ≤ p) (hj : 2 ≤ j) :
    padicVal p j + 2 ≤ j := by
  have h1 := two_mul_padicVal_add_one_le hp (by omega : 1 ≤ j)
  by_cases hv : padicVal p j = 0
  · omega
  · omega

/-- **Pillar 1.1a (`padic_log_isPLocal`):** For every odd prime `p ≥ 3`, precision `N ≥ 1`, and
integer `u : ℤ`, `padicLogTrunc p N u` lies in `p · ℤ_{(p)}` (denominator coprime to `p` and
numerator divisible by `p`). -/
theorem padic_log_isPLocal {p N : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (u : ℤ) :
    IsPLocal p (padicLogTrunc p N u) ∧ (p : ℤ) ∣ (padicLogTrunc p N u).num := by
  have hres := pLocal_dvd_sum (k := 1) hp (Finset.range (2 * N))
    (fun j => ((-1 : ℚ) ^ j) * (((p : ℚ) * (u : ℚ)) ^ (j + 1)) / ((j + 1 : ℕ) : ℚ))
  have hterm : ∀ j ∈ Finset.range (2 * N),
      IsPLocal p (((-1 : ℚ) ^ j) * (((p : ℚ) * (u : ℚ)) ^ (j + 1)) / ((j + 1 : ℕ) : ℚ)) ∧
      (p : ℤ) ^ 1 ∣ (((-1 : ℚ) ^ j) * (((p : ℚ) * (u : ℚ)) ^ (j + 1)) / ((j + 1 : ℕ) : ℚ)).num := by
    intro j _
    set a : ℤ := (-1 : ℤ) ^ j * ((p : ℤ) * u) ^ (j + 1)
    have hEq : ((-1 : ℚ) ^ j) * (((p : ℚ) * (u : ℚ)) ^ (j + 1)) / ((j + 1 : ℕ) : ℚ) =
        (a : ℚ) / ((j + 1 : ℕ) : ℚ) := by
      simp [a]
    rw [hEq]
    have hv_le : padicVal p (j + 1) + 1 ≤ j + 1 := padicVal_succ_le h3 (by omega)
    have ha_dvd : (p : ℤ) ^ (1 + padicVal p (j + 1)) ∣ a := by
      have hpow : (p : ℤ) ^ (j + 1) ∣ a := by
        refine ⟨(-1 : ℤ) ^ j * u ^ (j + 1), ?_⟩
        dsimp [a]
        rw [mul_pow]
        ring
      exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hpow
    by_cases ha0 : a = 0
    · rw [ha0]
      simp [isPLocal_zero p hp]
    · have hle_a : padicVal p (j + 1) ≤ padicValInt p a := by
        have h1 : 1 + padicVal p (j + 1) ≤ padicValInt p a :=
          (padicValInt_dvd_iff hp.1 ha0).mp ha_dvd
        omega
      have hdiv := pLocal_div_nat_val hp a (j + 1) (by omega) hle_a
      exact ⟨hdiv.1, (hdiv.2.1 1).mpr ha_dvd⟩
  have hsum := hres hterm
  simpa only [padicLogTrunc, pow_one] using hsum

private lemma geom_sub_pow_int (a b : ℤ) (j : ℕ) :
    (a - b) * ∑ t ∈ Finset.range (j + 1), a ^ t * b ^ (j - t) = a ^ (j + 1) - b ^ (j + 1) := by
  induction j with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hshift : ∑ x ∈ Finset.range (m + 1), a ^ x * b ^ (m + 1 - x) =
        b * ∑ x ∈ Finset.range (m + 1), a ^ x * b ^ (m - x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      have hxm : x ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      have hsub_eq : m + 1 - x = (m - x) + 1 := by omega
      rw [hsub_eq, pow_succ]
      ring
    rw [hshift]
    have h1 : (a - b) * (b * ∑ x ∈ Finset.range (m + 1), a ^ x * b ^ (m - x)) =
        b * ((a - b) * ∑ x ∈ Finset.range (m + 1), a ^ x * b ^ (m - x)) := by ring
    rw [h1, ih, Nat.sub_self, pow_zero, mul_one]
    ring

/-- **Pillar 1.1b (`padic_log_congr_modEq`):** Congruence stability of `padicLogTrunc` and
`padicLogMod`: if `1 + p a ≡ 1 + p b [ZMOD p^N]`, then `log_p(1 + p a) ≡ log_p(1 + p b) [mod p^N]`. -/
theorem padic_log_congr_modEq {p N : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) {a b : ℤ}
    (hcongr : (p : ℤ) ^ N ∣ (p : ℤ) * (a - b)) :
    PLocalModEq p N (padicLogTrunc p N a) (padicLogTrunc p N b) ∧
    padicLogMod p N a ≡ padicLogMod p N b [ZMOD (p : ℤ) ^ N] := by
  have hsub : padicLogTrunc p N a - padicLogTrunc p N b =
      ∑ j ∈ Finset.range (2 * N),
        (((-1 : ℤ) ^ j * (((p : ℤ) * a) ^ (j + 1) - ((p : ℤ) * b) ^ (j + 1)) : ℤ) : ℚ) /
        ((j + 1 : ℕ) : ℚ) := by
    unfold padicLogTrunc
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  have hterm : ∀ j ∈ Finset.range (2 * N),
      IsPLocal p ((((-1 : ℤ) ^ j * (((p : ℤ) * a) ^ (j + 1) - ((p : ℤ) * b) ^ (j + 1)) : ℤ) : ℚ) /
        ((j + 1 : ℕ) : ℚ)) ∧
      (p : ℤ) ^ N ∣ ((((-1 : ℤ) ^ j * (((p : ℤ) * a) ^ (j + 1) - ((p : ℤ) * b) ^ (j + 1)) : ℤ) : ℚ) /
        ((j + 1 : ℕ) : ℚ)).num := by
    intro j _
    set numZ : ℤ := (-1 : ℤ) ^ j * (((p : ℤ) * a) ^ (j + 1) - ((p : ℤ) * b) ^ (j + 1))
    -- Factor ((p*a)^(j+1) - (p*b)^(j+1)) = (p*(a-b)) * p^j * (...)
    have hfac : ((p : ℤ) * a) ^ (j + 1) - ((p : ℤ) * b) ^ (j + 1) =
        ((p : ℤ) * (a - b)) * ((p : ℤ) ^ j * (∑ t ∈ Finset.range (j + 1), a ^ t * b ^ (j - t))) := by
      calc ((p : ℤ) * a) ^ (j + 1) - ((p : ℤ) * b) ^ (j + 1)
          = (p : ℤ) ^ (j + 1) * (a ^ (j + 1) - b ^ (j + 1)) := by rw [mul_pow, mul_pow]; ring
        _ = (p : ℤ) ^ (j + 1) * ((a - b) * ∑ t ∈ Finset.range (j + 1), a ^ t * b ^ (j - t)) := by
            rw [geom_sub_pow_int]
        _ = ((p : ℤ) * (a - b)) * ((p : ℤ) ^ j * ∑ t ∈ Finset.range (j + 1), a ^ t * b ^ (j - t)) := by
            rw [pow_succ]; ring
    have hdvd_Np : (p : ℤ) ^ (N + j) ∣ numZ := by
      rcases hcongr with ⟨c, hc⟩
      refine ⟨(-1 : ℤ) ^ j * c * ∑ t ∈ Finset.range (j + 1), a ^ t * b ^ (j - t), ?_⟩
      dsimp [numZ]
      rw [hfac, hc, pow_add]
      ring
    have hv_le : padicVal p (j + 1) ≤ j := by
      have := padicVal_succ_le h3 (by omega : 1 ≤ j + 1)
      omega
    have hdvd_need : (p : ℤ) ^ (N + padicVal p (j + 1)) ∣ numZ :=
      dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hdvd_Np
    by_cases h0 : numZ = 0
    · rw [h0]
      simp [isPLocal_zero p hp]
    · have hle_num : padicVal p (j + 1) ≤ padicValInt p numZ := by
        have h1 : N + padicVal p (j + 1) ≤ padicValInt p numZ :=
          (padicValInt_dvd_iff hp.1 h0).mp hdvd_need
        omega
      have hdiv := pLocal_div_nat_val hp numZ (j + 1) (by omega) hle_num
      exact ⟨hdiv.1, (hdiv.2.1 N).mpr hdvd_need⟩
  have hpl : PLocalModEq p N (padicLogTrunc p N a) (padicLogTrunc p N b) := by
    unfold PLocalModEq
    rw [hsub]
    exact pLocal_dvd_sum hp (Finset.range (2 * N)) _ hterm
  refine ⟨hpl, ?_⟩
  have hdvd : (p : ℤ) ^ N ∣ (padicLogMod p N a - padicLogMod p N b) :=
    (pLocalModEq_iff_ratModPow hp (padic_log_isPLocal (N := N) hp h3 a).1
      (padic_log_isPLocal (N := N) hp h3 b).1).mp hpl
  rw [Int.modEq_iff_dvd]
  obtain ⟨c, hc⟩ := hdvd
  exact ⟨-c, by linarith⟩

/-! ### Closed-form elementary binomial identity for `P_M(X + Y + X Y) - P_M(X) - P_M(Y)` -/

/-- Exact coefficient identity (zero polynomials, zero derivatives!):
for `1 ≤ k ≤ M` and any `Y : ℚ`,
`∑_{j=k}^M (-1)^{j-1} C(j-1, k-1) Y^{j-k} (1 + Y)^k - (-1)^{k-1}
  = ∑_{i=0}^{k-1} (-1)^{k + M - i} C(M, i) Y^{M - i} (1 + Y)^i`. -/
private lemma log_trunc_coeff_identity (Y : ℚ) (k M : ℕ) (hk : 1 ≤ k) (hkM : k ≤ M) :
    (∑ j ∈ Finset.Icc k M,
        ((-1 : ℚ) ^ (j - 1)) * (Nat.choose (j - 1) (k - 1) : ℚ) * Y ^ (j - k) * (1 + Y) ^ k)
      - (-1 : ℚ) ^ (k - 1)
    = ∑ i ∈ Finset.range k,
        ((-1 : ℚ) ^ (k + M - i)) * (Nat.choose M i : ℚ) * Y ^ (M - i) * (1 + Y) ^ i := by
  -- Induct on d = M - k
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkM
  induction d with
  | zero =>
    simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero,
      Nat.choose_self, Nat.cast_one, mul_one]
    -- Need (-1)^(k-1) * (1+Y)^k - (-1)^(k-1) = ∑_{i<k} (-1)^(2k-i) C(k,i) Y^(k-i) (1+Y)^i
    have hbin : (1 : ℚ) = ((1 + Y) + (-Y)) ^ k := by ring
    rw [add_pow] at hbin
    rw [Finset.sum_range_succ] at hbin
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one] at hbin
    have hdiff : (1 + Y) ^ k - 1 =
        - ∑ i ∈ Finset.range k, (1 + Y) ^ i * (-Y) ^ (k - i) * (Nat.choose k i : ℚ) := by
      linarith
    calc (-1 : ℚ) ^ (k - 1) * (1 + Y) ^ k - (-1 : ℚ) ^ (k - 1)
        = (-1 : ℚ) ^ (k - 1) * ((1 + Y) ^ k - 1) := by ring
      _ = (-1 : ℚ) ^ (k - 1) *
            (- ∑ i ∈ Finset.range k, (1 + Y) ^ i * (-Y) ^ (k - i) * (Nat.choose k i : ℚ)) := by
          rw [hdiff]
      _ = ∑ i ∈ Finset.range k,
            ((-1 : ℚ) ^ (k + k - i)) * (Nat.choose k i : ℚ) * Y ^ (k - i) * (1 + Y) ^ i := by
          rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          have hik : i < k := Finset.mem_range.mp hi
          have hnegpow : (-Y) ^ (k - i) = (-1 : ℚ) ^ (k - i) * Y ^ (k - i) := by
            rw [neg_eq_neg_one_mul, mul_pow]
          rw [hnegpow]
          have hsign : -((-1 : ℚ) ^ (k - 1) * (-1 : ℚ) ^ (k - i)) = (-1 : ℚ) ^ (k + k - i) := by
            have hexp : (k - 1) + (k - i) + 1 = k + k - i := by omega
            calc -((-1 : ℚ) ^ (k - 1) * (-1 : ℚ) ^ (k - i))
                = (-1 : ℚ) ^ (k - 1) * (-1 : ℚ) ^ (k - i) * (-1 : ℚ) := by ring
              _ = (-1 : ℚ) ^ ((k - 1) + (k - i) + 1) := by rw [pow_add, pow_add, pow_one]
              _ = (-1 : ℚ) ^ (k + k - i) := by rw [hexp]
          calc -((-1 : ℚ) ^ (k - 1) * ((1 + Y) ^ i * ((-1 : ℚ) ^ (k - i) * Y ^ (k - i)) * (Nat.choose k i : ℚ)))
              = (-((-1 : ℚ) ^ (k - 1) * (-1 : ℚ) ^ (k - i))) * ((Nat.choose k i : ℚ) * Y ^ (k - i) * (1 + Y) ^ i) := by ring
            _ = (-1 : ℚ) ^ (k + k - i) * (Nat.choose k i : ℚ) * Y ^ (k - i) * (1 + Y) ^ i := by
                rw [hsign]; ring
  | succ d ih =>
    set m := k + d with hm_def
    have hIcc : Finset.Icc k (m + 1) = insert (m + 1) (Finset.Icc k m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc k m := by
      simp only [Finset.mem_Icc]
      omega
    have hkm : k ≤ m := by omega
    rw [show k + (d + 1) = m + 1 by omega, hIcc, Finset.sum_insert hnotmem]
    have hsub_ih : (∑ j ∈ Finset.Icc k m,
        (-1 : ℚ) ^ (j - 1) * (Nat.choose (j - 1) (k - 1) : ℚ) * Y ^ (j - k) * (1 + Y) ^ k) =
        (∑ i ∈ Finset.range k,
          (-1 : ℚ) ^ (k + m - i) * (Nat.choose m i : ℚ) * Y ^ (m - i) * (1 + Y) ^ i) +
        (-1 : ℚ) ^ (k - 1) := by
      linarith [ih hkm]
    rw [hsub_ih]
    -- Simplify LHS to single new term + old RHS
    -- Split RHS using Pascal's rule C(m+1, i)
    -- Let f(i) = (-1)^(k+m-i) * C(m, i) * Y^(m-i) * (1+Y)^i
    let f : ℕ → ℚ := fun i =>
      (-1 : ℚ) ^ (k + m - i) * (Nat.choose m i : ℚ) * Y ^ (m - i) * (1 + Y) ^ i
    -- Prove ∑_{i<k} term(m+1, i) = ∑_{i<k} f(i) + (-1)^m * C(m, k-1) * Y^(m+1-k) * (1+Y)^k
    have hstep : (∑ i ∈ Finset.range k,
        (-1 : ℚ) ^ (k + (m + 1) - i) * (Nat.choose (m + 1) i : ℚ) * Y ^ (m + 1 - i) * (1 + Y) ^ i) =
        (∑ i ∈ Finset.range k, f i) +
        (-1 : ℚ) ^ m * (Nat.choose m (k - 1) : ℚ) * Y ^ (m + 1 - k) * (1 + Y) ^ k := by
      -- Express each term for i < k using Pascal's identity
      have hterm_split : ∀ i ∈ Finset.range k,
          (-1 : ℚ) ^ (k + (m + 1) - i) * (Nat.choose (m + 1) i : ℚ) * Y ^ (m + 1 - i) * (1 + Y) ^ i =
          (-Y) * f i + (if i = 0 then 0 else (1 + Y) * f (i - 1)) := by
        intro i hi
        have hik : i < k := Finset.mem_range.mp hi
        have him : i ≤ m := by omega
        by_cases hi0 : i = 0
        · subst hi0
          simp only [↓reduceIte, add_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
            pow_zero, mul_one, f]
          have hpow1 : (-1 : ℚ) ^ (k + (m + 1)) = -((-1 : ℚ) ^ (k + m)) := by
            rw [show k + (m + 1) = (k + m) + 1 by omega, pow_succ]; ring
          have hpowY : Y ^ (m + 1) = Y * Y ^ m := by rw [pow_succ]; ring
          rw [hpow1, hpowY]
          ring
        · simp only [hi0, ↓reduceIte, f]
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
          simp only [Nat.choose_succ_succ, Nat.cast_add]
          have he1 : k + (m + 1) - (j + 1) = k + m - j := by omega
          have he2 : k + (m + 1) - (j + 1) = (k + m - (j + 1)) + 1 := by omega
          have hy1 : m + 1 - (j + 1) = m - j := by omega
          have hy2 : m + 1 - (j + 1) = (m - (j + 1)) + 1 := by omega
          have hp1 : (-1 : ℚ) ^ (k + (m + 1) - (j + 1)) = -((-1 : ℚ) ^ (k + m - (j + 1))) := by
            rw [he2, pow_succ]; ring
          have hp2 : (-1 : ℚ) ^ (k + (m + 1) - (j + 1)) = (-1 : ℚ) ^ (k + m - j) := by rw [he1]
          have hY1 : Y ^ (m + 1 - (j + 1)) = Y * Y ^ (m - (j + 1)) := by rw [hy2, pow_succ]; ring
          have hY2 : Y ^ (m + 1 - (j + 1)) = Y ^ (m - j) := by rw [hy1]
          have h1Y : (1 + Y) ^ (j + 1) = (1 + Y) * (1 + Y) ^ j := by rw [pow_succ]; ring
          calc (-1 : ℚ) ^ (k + (m + 1) - (j + 1)) * ((Nat.choose m j : ℚ) + (Nat.choose m (j + 1) : ℚ)) *
                Y ^ (m + 1 - (j + 1)) * (1 + Y) ^ (j + 1)
              = (-1 : ℚ) ^ (k + (m + 1) - (j + 1)) * (Nat.choose m (j + 1) : ℚ) *
                  Y ^ (m + 1 - (j + 1)) * (1 + Y) ^ (j + 1) +
                (-1 : ℚ) ^ (k + (m + 1) - (j + 1)) * (Nat.choose m j : ℚ) *
                  Y ^ (m + 1 - (j + 1)) * (1 + Y) ^ (j + 1) := by ring
            _ = (-Y) * ((-1 : ℚ) ^ (k + m - (j + 1)) * (Nat.choose m (j + 1) : ℚ) *
                  Y ^ (m - (j + 1)) * (1 + Y) ^ (j + 1)) +
                (1 + Y) * ((-1 : ℚ) ^ (k + m - j) * (Nat.choose m j : ℚ) *
                  Y ^ (m - j) * (1 + Y) ^ j) := by
                rw [hp1, hY1]
                -- Note: rewrite second summand separately
                have hsec : (-1 : ℚ) ^ (k + (m + 1) - (j + 1)) * (Nat.choose m j : ℚ) *
                    Y ^ (m + 1 - (j + 1)) * (1 + Y) ^ (j + 1) =
                    (1 + Y) * ((-1 : ℚ) ^ (k + m - j) * (Nat.choose m j : ℚ) *
                      Y ^ (m - j) * (1 + Y) ^ j) := by
                  rw [hp2, hY2, h1Y]; ring
                rw [← hp1, ← hY1, hsec, hp1, hY1]
                ring
      rw [Finset.sum_congr rfl hterm_split, Finset.sum_add_distrib, ← Finset.mul_sum]
      -- Evaluate the shifted sum ∑_{i<k} (if i=0 then 0 else (1+Y)*f(i-1))
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hshift_sum : (∑ i ∈ Finset.range (k' + 1), if i = 0 then (0 : ℚ) else (1 + Y) * f (i - 1)) =
          (1 + Y) * ∑ i ∈ Finset.range k', f i := by
        rw [Finset.sum_range_succ']
        simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel, Finset.mul_sum]
      rw [hshift_sum, Finset.sum_range_succ (f := f) k']
      have hfk' : (-Y - 1) * f k' =
          (-1 : ℚ) ^ m * (Nat.choose m k' : ℚ) * Y ^ (m + 1 - (k' + 1)) * (1 + Y) ^ (k' + 1) := by
        dsimp [f]
        have he : k' + 1 + m - k' = m + 1 := by omega
        have hy : m + 1 - (k' + 1) = m - k' := by omega
        rw [he, hy, pow_succ, pow_succ (1 + Y) k']
        ring
      calc (-Y) * ((∑ i ∈ Finset.range k', f i) + f k') + (1 + Y) * ∑ i ∈ Finset.range k', f i
          = ((∑ i ∈ Finset.range k', f i) + f k') + (-Y - 1) * f k' := by ring
        _ = (∑ i ∈ Finset.range k', f i) + f k' +
            (-1 : ℚ) ^ m * (Nat.choose m k' : ℚ) * Y ^ (m + 1 - (k' + 1)) * (1 + Y) ^ (k' + 1) := by
            rw [hfk']
    rw [hstep]
    simp only [Nat.add_sub_cancel]
    ring

/-- **Exact closed-form identity for the truncated logarithm defect** `P_M(X + Y + X Y) - P_M(X) - P_M(Y)`
valid in `ℚ` for ALL `M : ℕ` and ALL `X, Y : ℚ`. -/
private lemma log_trunc_add_law_identity (M : ℕ) (X Y : ℚ) :
    (∑ j ∈ Finset.range M, ((-1 : ℚ) ^ j) * ((X + Y + X * Y) ^ (j + 1)) / ((j + 1 : ℕ) : ℚ))
      - (∑ j ∈ Finset.range M, ((-1 : ℚ) ^ j) * (X ^ (j + 1)) / ((j + 1 : ℕ) : ℚ))
      - (∑ j ∈ Finset.range M, ((-1 : ℚ) ^ j) * (Y ^ (j + 1)) / ((j + 1 : ℕ) : ℚ))
    = ∑ k ∈ Finset.range M,
        (X ^ (k + 1) / ((k + 1 : ℕ) : ℚ)) *
        (∑ i ∈ Finset.range (k + 1),
          ((-1 : ℚ) ^ (k + 1 + M - i)) * (Nat.choose M i : ℚ) * Y ^ (M - i) * (1 + Y) ^ i) := by
  -- Expand (X + Y + X * Y)^(j + 1) = (Y + (1 + Y) * X)^(j + 1) via binomial theorem
  have hexpand : ∀ j ∈ Finset.range M,
      ((-1 : ℚ) ^ j) * ((X + Y + X * Y) ^ (j + 1)) / ((j + 1 : ℕ) : ℚ) =
      ((-1 : ℚ) ^ j) * (Y ^ (j + 1)) / ((j + 1 : ℕ) : ℚ) +
      ∑ k ∈ Finset.range (j + 1),
        ((-1 : ℚ) ^ j) * (Nat.choose (j + 1) (k + 1) : ℚ) *
          Y ^ (j - k) * (1 + Y) ^ (k + 1) * X ^ (k + 1) / ((j + 1 : ℕ) : ℚ) := by
    intro j _
    have hxy : X + Y + X * Y = ((1 + Y) * X) + Y := by ring
    rw [hxy, add_pow, Finset.sum_range_succ']
    simp only [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Nat.succ_sub_succ_eq_sub]
    rw [mul_add, add_div, add_comm]
    congr 1
    rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_pow, ← div_eq_mul_inv]
    ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib]
  -- Cancel the Y-only sum
  have hcancel : ∀ a b c : ℚ, (c + a) - b - c = a - b := fun a b c => by ring
  rw [hcancel]
  -- Swap sums: ∑_{j=0}^{M-1} ∑_{k=0}^j f(j, k) = ∑_{k=0}^{M-1} ∑_{j=k}^{M-1} f(j, k)
  let g : ℕ → ℕ → ℚ := fun j k =>
    ((-1 : ℚ) ^ j) * (Nat.choose (j + 1) (k + 1) : ℚ) *
      Y ^ (j - k) * (1 + Y) ^ (k + 1) * X ^ (k + 1) / ((j + 1 : ℕ) : ℚ)
  have hswap : (∑ j ∈ Finset.range M, ∑ k ∈ Finset.range (j + 1), g j k) =
      ∑ k ∈ Finset.range M, ∑ j ∈ Finset.Ico k M, g j k := by
    have h1 : ∀ j ∈ Finset.range M,
        (∑ k ∈ Finset.range (j + 1), g j k) =
        ∑ k ∈ Finset.range M, if k ≤ j then g j k else 0 := by
      intro j hj
      have hjM : j < M := Finset.mem_range.mp hj
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext k
      simp only [Finset.mem_range, Finset.mem_filter]
      omega
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    have hkM : k < M := Finset.mem_range.mp hk
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
    omega
  change (∑ j ∈ Finset.range M, ∑ k ∈ Finset.range (j + 1), g j k) -
      (∑ k ∈ Finset.range M, ((-1 : ℚ) ^ k) * (X ^ (k + 1)) / ((k + 1 : ℕ) : ℚ)) = _
  rw [hswap, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hkM : k < M := Finset.mem_range.mp hk
  have hk1_ne : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- Use absorption: (k + 1) * C(j + 1, k + 1) = (j + 1) * C(j, k)
  have habsorb : ∀ j ∈ Finset.Ico k M,
      g j k = (X ^ (k + 1) / ((k + 1 : ℕ) : ℚ)) *
        (((-1 : ℚ) ^ j) * (Nat.choose j k : ℚ) * Y ^ (j - k) * (1 + Y) ^ (k + 1)) := by
    intro j _
    dsimp [g]
    have hj1_ne : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hch : ((j + 1 : ℕ) : ℚ) * (Nat.choose j k : ℚ) =
        ((k + 1 : ℕ) : ℚ) * (Nat.choose (j + 1) (k + 1) : ℚ) := by
      have hnat : (j + 1) * Nat.choose j k = (k + 1) * Nat.choose (j + 1) (k + 1) := by
        rw [mul_comm (k + 1), ← Nat.add_one_mul_choose_eq j k]
      exact_mod_cast hnat
    field_simp [hk1_ne, hj1_ne]
    calc (Nat.choose (j + 1) (k + 1) : ℚ) * Y ^ (j - k) * (1 + Y) ^ (k + 1) * X ^ (k + 1) * ((k + 1 : ℕ) : ℚ)
        = (((k + 1 : ℕ) : ℚ) * (Nat.choose (j + 1) (k + 1) : ℚ)) * (Y ^ (j - k) * (1 + Y) ^ (k + 1) * X ^ (k + 1)) := by ring
      _ = (((j + 1 : ℕ) : ℚ) * (Nat.choose j k : ℚ)) * (Y ^ (j - k) * (1 + Y) ^ (k + 1) * X ^ (k + 1)) := by rw [← hch]
      _ = Y ^ (j - k) * (1 + Y) ^ (k + 1) * X ^ (k + 1) * ((j + 1 : ℕ) : ℚ) * (Nat.choose j k : ℚ) := by ring
  rw [Finset.sum_congr rfl habsorb, ← Finset.mul_sum]
  have hreindex : (∑ j ∈ Finset.Ico k M,
      (-1 : ℚ) ^ j * (Nat.choose j k : ℚ) * Y ^ (j - k) * (1 + Y) ^ (k + 1)) =
      ∑ j ∈ Finset.Icc (k + 1) M,
        (-1 : ℚ) ^ (j - 1) * (Nat.choose (j - 1) ((k + 1) - 1) : ℚ) *
          Y ^ (j - (k + 1)) * (1 + Y) ^ (k + 1) := by
    apply Finset.sum_bij (fun j _ => j + 1)
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      simp only [Finset.mem_Icc]
      omega
    · intro a₁ _ a₂ _ h; omega
    · intro b hb
      simp only [Finset.mem_Icc] at hb
      exact ⟨b - 1, by simp only [Finset.mem_Ico]; omega, by omega⟩
    · intro j _
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
  have hcoef := log_trunc_coeff_identity Y (k + 1) M (by omega) (by omega)
  have hXterm : (-1 : ℚ) ^ k * X ^ (k + 1) / ((k + 1 : ℕ) : ℚ) =
      (X ^ (k + 1) / ((k + 1 : ℕ) : ℚ)) * (-1 : ℚ) ^ ((k + 1) - 1) := by
    simp only [Nat.add_sub_cancel]
    ring
  rw [hreindex, hXterm, ← mul_sub, hcoef]

/-- **Pillar 1.1c (`padic_log_mul_modEq`):** Exact `p`-adic logarithm homomorphism modulo `p^N`
on `1 + p ℤ` for every odd prime `p ≥ 3` and every precision `N ≥ 1`:
`log_p((1 + p u)(1 + p v)) ≡ log_p(1 + p u) + log_p(1 + p v) (mod p^N)`. -/
theorem padic_log_mul_modEq {p N : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (u v : ℤ) :
    PLocalModEq p N
      (padicLogTrunc p N (u + v + (p : ℤ) * u * v))
      (padicLogTrunc p N u + padicLogTrunc p N v) ∧
    padicLogMod p N (u + v + (p : ℤ) * u * v) ≡
      padicLogMod p N u + padicLogMod p N v [ZMOD (p : ℤ) ^ N] := by
  set M := 2 * N
  set X : ℚ := (p : ℚ) * (u : ℚ)
  set Y : ℚ := (p : ℚ) * (v : ℚ)
  have hXY : ((p : ℚ) * ((u + v + (p : ℤ) * u * v : ℤ) : ℚ)) = X + Y + X * Y := by
    dsimp [X, Y]
    push_cast
    ring
  have hdiff : padicLogTrunc p N (u + v + (p : ℤ) * u * v) -
      (padicLogTrunc p N u + padicLogTrunc p N v) =
      ∑ k ∈ Finset.range M,
        (X ^ (k + 1) / ((k + 1 : ℕ) : ℚ)) *
        (∑ i ∈ Finset.range (k + 1),
          ((-1 : ℚ) ^ (k + 1 + M - i)) * (Nat.choose M i : ℚ) * Y ^ (M - i) * (1 + Y) ^ i) := by
    have h1 : padicLogTrunc p N (u + v + (p : ℤ) * u * v) -
        (padicLogTrunc p N u + padicLogTrunc p N v) =
        padicLogTrunc p N (u + v + (p : ℤ) * u * v) - padicLogTrunc p N u - padicLogTrunc p N v := by
      ring
    rw [h1]
    unfold padicLogTrunc
    have hcongr : (∑ j ∈ Finset.range (2 * N),
        (-1 : ℚ) ^ j * ((p : ℚ) * ((u + v + (p : ℤ) * u * v : ℤ) : ℚ)) ^ (j + 1) / ((j + 1 : ℕ) : ℚ)) =
        ∑ j ∈ Finset.range M, (-1 : ℚ) ^ j * (X + Y + X * Y) ^ (j + 1) / ((j + 1 : ℕ) : ℚ) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hXY]
    rw [hcongr]
    exact log_trunc_add_law_identity M X Y
  have hpl : PLocalModEq p N
      (padicLogTrunc p N (u + v + (p : ℤ) * u * v))
      (padicLogTrunc p N u + padicLogTrunc p N v) := by
    unfold PLocalModEq
    rw [hdiff]
    apply pLocal_dvd_sum hp (Finset.range M)
    intro k hk
    have hkM : k < M := Finset.mem_range.mp hk
    -- Pull the inner sum into a single fraction over (k + 1)
    have hinner : (X ^ (k + 1) / ((k + 1 : ℕ) : ℚ)) *
        (∑ i ∈ Finset.range (k + 1),
          ((-1 : ℚ) ^ (k + 1 + M - i)) * (Nat.choose M i : ℚ) * Y ^ (M - i) * (1 + Y) ^ i) =
        ∑ i ∈ Finset.range (k + 1),
          (((((p : ℤ) * u) ^ (k + 1) * (-1 : ℤ) ^ (k + 1 + M - i) * (Nat.choose M i : ℤ) *
            ((p : ℤ) * v) ^ (M - i) * (1 + (p : ℤ) * v) ^ i : ℤ)) : ℚ) / ((k + 1 : ℕ) : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [X, Y]
      push_cast
      ring
    rw [hinner]
    apply pLocal_dvd_sum hp (Finset.range (k + 1))
    intro i hi
    have hik : i < k + 1 := Finset.mem_range.mp hi
    set numZ : ℤ := ((p : ℤ) * u) ^ (k + 1) * (-1 : ℤ) ^ (k + 1 + M - i) *
      (Nat.choose M i : ℤ) * ((p : ℤ) * v) ^ (M - i) * (1 + (p : ℤ) * v) ^ i
    -- Valuation bound: p^((k+1) + (M-i)) | numZ, and (k+1) + (M-i) >= M + 1 >= N + v_p(k+1)
    have hpow_dvd : (p : ℤ) ^ ((k + 1) + (M - i)) ∣ numZ := by
      refine ⟨u ^ (k + 1) * (-1 : ℤ) ^ (k + 1 + M - i) * (Nat.choose M i : ℤ) *
        v ^ (M - i) * (1 + (p : ℤ) * v) ^ i, ?_⟩
      dsimp [numZ]
      rw [mul_pow, mul_pow, pow_add]
      ring
    have hv_k : 2 * padicVal p (k + 1) + 1 ≤ k + 1 := two_mul_padicVal_add_one_le h3 (by omega)
    have hexp_ge : N + padicVal p (k + 1) ≤ (k + 1) + (M - i) := by omega
    have hdvd_need : (p : ℤ) ^ (N + padicVal p (k + 1)) ∣ numZ :=
      dvd_trans (pow_dvd_pow (p : ℤ) hexp_ge) hpow_dvd
    by_cases h0 : numZ = 0
    · rw [h0]
      simp [isPLocal_zero p hp]
    · have hle_num : padicVal p (k + 1) ≤ padicValInt p numZ := by
        have h1 : N + padicVal p (k + 1) ≤ padicValInt p numZ :=
          (padicValInt_dvd_iff hp.1 h0).mp hdvd_need
        omega
      have hdiv := pLocal_div_nat_val hp numZ (k + 1) (by omega) hle_num
      exact ⟨hdiv.1, (hdiv.2.1 N).mpr hdvd_need⟩
  refine ⟨hpl, ?_⟩
  have hloc_w := (padic_log_isPLocal (N := N) hp h3 (u + v + (p : ℤ) * u * v)).1
  have hloc_u := (padic_log_isPLocal (N := N) hp h3 u).1
  have hloc_v := (padic_log_isPLocal (N := N) hp h3 v).1
  have h1 := pLocalModEq_trans hp (pLocalModEq_symm (pLocalModEq_ratModPow (N := N) hp hloc_w)) hpl
  have h2 := pLocalModEq_add hp (pLocalModEq_ratModPow (N := N) hp hloc_u) (pLocalModEq_ratModPow (N := N) hp hloc_v)
  have h3' : PLocalModEq p N (padicLogMod p N (u + v + (p : ℤ) * u * v) : ℚ)
      ((padicLogMod p N u : ℚ) + (padicLogMod p N v : ℚ)) := pLocalModEq_trans hp h1 h2
  have hcast : (padicLogMod p N u : ℚ) + (padicLogMod p N v : ℚ) =
      ((padicLogMod p N u + padicLogMod p N v : ℤ) : ℚ) := by push_cast; ring
  rw [hcast] at h3'
  have hdvd : (p : ℤ) ^ N ∣ (padicLogMod p N (u + v + (p : ℤ) * u * v) -
      (padicLogMod p N u + padicLogMod p N v)) := (pLocalModEq_intCast_iff hp _ _).mp h3'
  rw [Int.modEq_iff_dvd]
  obtain ⟨c, hc⟩ := hdvd
  exact ⟨-c, by linarith⟩

/-- **Pillar 1.1d (`padic_log_pow_modEq`):** Exact power law modulo `p^N`:
`log_p((1 + p u)^k) ≡ k · log_p(1 + p u) (mod p^N)` for every `k : ℕ`. -/
theorem padic_log_pow_modEq {p N : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (u : ℤ) (k : ℕ) :
    PLocalModEq p N (padicLogTrunc p N (powUnit p u k)) ((k : ℚ) * padicLogTrunc p N u) ∧
    padicLogMod p N (powUnit p u k) ≡ (k : ℤ) * padicLogMod p N u [ZMOD (p : ℤ) ^ N] := by
  have hpl : PLocalModEq p N (padicLogTrunc p N (powUnit p u k))
      ((k : ℚ) * padicLogTrunc p N u) := by
    induction k with
    | zero =>
      simp only [powUnit_zero, Nat.cast_zero, zero_mul]
      have h0 : padicLogTrunc p N 0 = 0 := by simp [padicLogTrunc]
      rw [h0]
      exact pLocalModEq_refl hp 0
    | succ k ih =>
      rw [powUnit_succ (by omega)]
      have hmul := (padic_log_mul_modEq (N := N) hp h3 (powUnit p u k) u).1
      have hadd := pLocalModEq_add hp ih (pLocalModEq_refl hp (padicLogTrunc p N u))
      have htot := pLocalModEq_trans hp hmul hadd
      have hring : (k : ℚ) * padicLogTrunc p N u + padicLogTrunc p N u =
          ((k + 1 : ℕ) : ℚ) * padicLogTrunc p N u := by push_cast; ring
      rwa [hring] at htot
  refine ⟨hpl, ?_⟩
  have hloc_pk := (padic_log_isPLocal (N := N) hp h3 (powUnit p u k)).1
  have hloc_u := (padic_log_isPLocal (N := N) hp h3 u).1
  have h1 := pLocalModEq_trans hp (pLocalModEq_symm (pLocalModEq_ratModPow (N := N) hp hloc_pk)) hpl
  have h2 := pLocalModEq_mul_int hp (k : ℤ) (pLocalModEq_ratModPow (N := N) hp hloc_u)
  have h2' : PLocalModEq p N (((k : ℕ) : ℚ) * padicLogTrunc p N u)
      (((k : ℕ) : ℚ) * (padicLogMod p N u : ℚ)) := by
    unfold padicLogMod
    simpa only [Int.cast_natCast] using h2
  have h3' : PLocalModEq p N (padicLogMod p N (powUnit p u k) : ℚ)
      (((k : ℕ) : ℚ) * (padicLogMod p N u : ℚ)) :=
    pLocalModEq_trans hp h1 h2'
  have hcast : ((k : ℕ) : ℚ) * (padicLogMod p N u : ℚ) =
      (((k : ℤ) * padicLogMod p N u : ℤ) : ℚ) := by push_cast; ring
  rw [hcast] at h3'
  have hdvd : (p : ℤ) ^ N ∣ (padicLogMod p N (powUnit p u k) - (k : ℤ) * padicLogMod p N u) :=
    (pLocalModEq_intCast_iff hp _ _).mp h3'
  rw [Int.modEq_iff_dvd]
  obtain ⟨c, hc⟩ := hdvd
  exact ⟨-c, by linarith⟩

/-- **Pillar 1.1e (`padic_log_valuation_isometry`):** Exact valuation isometry on `1 + p ℤ`:
for every odd prime `p ≥ 3`, precision `N ≥ 1`, and nonzero `u : ℤ`,
`v_p(padicLogTrunc p N u) = 1 + v_p(u)`, and whenever `p^N ∤ p u`,
`v_p(padicLogMod p N u) = 1 + v_p(u)`. -/
theorem padic_log_valuation_isometry {p N : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (hN : 1 ≤ N)
    {u : ℤ} (hu : u ≠ 0) :
    (padicLogTrunc p N u ≠ 0 ∧ padicValPLocal p (padicLogTrunc p N u) = 1 + padicValInt p u) ∧
    (¬ ((p : ℤ) ^ N ∣ (p : ℤ) * u) →
      padicLogMod p N u ≠ 0 ∧ padicValInt p (padicLogMod p N u) = 1 + padicValInt p u) := by
  have hp0 : (p : ℤ) ≠ 0 := by have := hp.1; omega
  have hpu0 : (p : ℤ) * u ≠ 0 := mul_ne_zero hp0 hu
  have hvpu : padicValInt p ((p : ℤ) * u) = 1 + padicValInt p u := by
    rw [padicValInt_mul hp hp0 hu, padicValInt_natCast, padicVal_self hp.1]
  set e := 1 + padicValInt p u
  -- Split padicLogTrunc = (p * u) + tail, where every tail term (j >= 1) has v_p >= e + 1!
  have hsplit : padicLogTrunc p N u = (((p : ℤ) * u : ℤ) : ℚ) +
      ∑ j ∈ Finset.range (2 * N - 1),
        ((-1 : ℚ) ^ (j + 1)) * (((p : ℚ) * (u : ℚ)) ^ (j + 2)) / ((j + 2 : ℕ) : ℚ) := by
    unfold padicLogTrunc
    have h2N : 2 * N = (2 * N - 1) + 1 := by omega
    conv_lhs => rw [h2N, Finset.sum_range_succ']
    simp only [pow_zero, zero_add, pow_one, Nat.cast_one, div_one, one_mul]
    rw [add_comm, Int.cast_mul, Int.cast_natCast]
  set tail := ∑ j ∈ Finset.range (2 * N - 1),
      ((-1 : ℚ) ^ (j + 1)) * (((p : ℚ) * (u : ℚ)) ^ (j + 2)) / ((j + 2 : ℕ) : ℚ)
  have htail : IsPLocal p tail ∧ (p : ℤ) ^ (e + 1) ∣ tail.num := by
    apply pLocal_dvd_sum hp (Finset.range (2 * N - 1))
    intro j _
    set numZ : ℤ := (-1 : ℤ) ^ (j + 1) * ((p : ℤ) * u) ^ (j + 2)
    have hEq : ((-1 : ℚ) ^ (j + 1)) * (((p : ℚ) * (u : ℚ)) ^ (j + 2)) / ((j + 2 : ℕ) : ℚ) =
        (numZ : ℚ) / ((j + 2 : ℕ) : ℚ) := by
      simp [numZ]
    rw [hEq]
    have hnum_ne : numZ ≠ 0 := mul_ne_zero (pow_ne_zero _ (by omega)) (pow_ne_zero _ hpu0)
    have hv_num : padicValInt p numZ = (j + 2) * e := by
      have hv_sign : padicValInt p ((-1 : ℤ) ^ (j + 1)) = 0 := by
        rw [padicValInt_pow hp]
        have : padicValInt p (-1 : ℤ) = 0 := by
          rw [padicValInt_neg]; exact padicVal_one p
        rw [this, mul_zero]
      rw [padicValInt_mul hp (pow_ne_zero _ (by omega)) (pow_ne_zero _ hpu0),
        hv_sign, zero_add, padicValInt_pow hp, hvpu]
    have hv_den : padicVal p (j + 2) + 2 ≤ j + 2 := padicVal_add_two_le h3 (by omega)
    have hge : (e + 1) + padicVal p (j + 2) ≤ (j + 2) * e := by
      have he1 : 1 ≤ e := by omega
      nlinarith
    have hdvd_need : (p : ℤ) ^ ((e + 1) + padicVal p (j + 2)) ∣ numZ :=
      (padicValInt_dvd_iff hp.1 hnum_ne).mpr (by omega)
    have hdiv := pLocal_div_nat_val hp numZ (j + 2) (by omega) (by omega)
    exact ⟨hdiv.1, (hdiv.2.1 (e + 1)).mpr hdvd_need⟩
  -- Hence PLocalModEq p (e + 1) ((p * u : ℤ) : ℚ) (padicLogTrunc p N u)
  have hmod_e : PLocalModEq p (e + 1) (((p : ℤ) * u : ℤ) : ℚ) (padicLogTrunc p N u) := by
    unfold PLocalModEq
    have hsub : (((p : ℤ) * u : ℤ) : ℚ) - padicLogTrunc p N u = -tail := by
      rw [hsplit]; ring
    rw [hsub]
    refine ⟨isPLocal_neg htail.1, ?_⟩
    rw [Rat.neg_num]
    exact dvd_neg.mpr htail.2
  have hpuQ0 : (((p : ℤ) * u : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hpu0
  have hv_puQ : padicValPLocal p (((p : ℤ) * u : ℤ) : ℚ) = e := by
    unfold padicValPLocal
    rw [Rat.num_intCast, hvpu]
  have hiso := padicValPLocal_eq_of_modEq hp
    (isPLocal_intCast p hp ((p : ℤ) * u)) (padic_log_isPLocal hp h3 u).1
    hmod_e hpuQ0 (by rw [hv_puQ]; omega)
  rw [hv_puQ] at hiso
  refine ⟨hiso, ?_⟩
  intro hndvd
  have he_lt_N : e < N := by
    by_contra hge
    have hle : N ≤ padicValInt p ((p : ℤ) * u) := by omega
    exact hndvd ((padicValInt_dvd_iff hp.1 hpu0).mpr hle)
  have hmod_r := pLocalModEq_ratModPow (N := N) hp (padic_log_isPLocal (N := N) hp h3 u).1
  have hiso_r := padicValPLocal_eq_of_modEq hp
    (padic_log_isPLocal (N := N) hp h3 u).1 (isPLocal_intCast p hp (padicLogMod p N u))
    hmod_r hiso.1 (by rw [hiso.2]; omega)
  refine ⟨Int.cast_ne_zero.mp hiso_r.1, ?_⟩
  have hval_r : padicValPLocal p (padicLogMod p N u : ℚ) = padicValInt p (padicLogMod p N u) := by
    unfold padicValPLocal
    rw [Rat.num_intCast]
  rw [← hval_r, hiso_r.2, hiso.2]

/-! ## Section 3: Exact `p`-Adic Linear-Form Valuation Law & Hensel-Lift Lattice Criterion -/

/-- Clean `N ≥ 1` version of the shifted `p`-adic log congruence lemma. -/
private lemma padic_log_shift_modEq_pos {p N : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (hN : 1 ≤ N)
    {r s a₀ b₀ : ℕ} {u v w₀ : ℤ}
    (h2r : (2 : ℤ) ^ r = 1 + (p : ℤ) * u)
    (h3s : (3 : ℤ) ^ s = 1 + (p : ℤ) * v)
    (h3_not_dvd : ¬ (p ∣ 3))
    (hgamma : (p : ℤ) ^ N ∣ (1 + (p : ℤ) * w₀) * (3 : ℤ) ^ b₀ - (2 : ℤ) ^ a₀)
    (q₁ q₂ : ℕ) :
    ∃ (W B' : ℤ),
      ¬ (p ∣ B'.natAbs) ∧
      (p : ℤ) ^ N ∣ ((3 : ℤ) ^ (b₀ + q₂ * s) * B' - 1) ∧
      (p : ℤ) * W = ((2 : ℤ) ^ (a₀ + q₁ * r) - (3 : ℤ) ^ (b₀ + q₂ * s)) * B' +
        ((3 : ℤ) ^ (b₀ + q₂ * s) * B' - 1) ∧
      PLocalModEq p N (padicLogTrunc p N W)
        (padicLogTrunc p N w₀ + (q₁ : ℚ) * padicLogTrunc p N u - (q₂ : ℚ) * padicLogTrunc p N v) := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hpZ0 : (p : ℤ) ≠ 0 := by have := hp.1; omega
  set A : ℤ := (2 : ℤ) ^ (a₀ + q₁ * r)
  set B : ℤ := (3 : ℤ) ^ (b₀ + q₂ * s)
  set U := powUnit p u q₁
  set V := powUnit p v q₂
  have h1U : 1 + (p : ℤ) * U = (2 : ℤ) ^ (q₁ * r) := by
    rw [one_add_mul_powUnit hp1 u q₁, ← h2r, ← pow_mul, mul_comm]
  have h1V : 1 + (p : ℤ) * V = (3 : ℤ) ^ (q₂ * s) := by
    rw [one_add_mul_powUnit hp1 v q₂, ← h3s, ← pow_mul, mul_comm]
  -- Invert B = 3^(b₀ + q₂*s) mod p^N
  have hB_not : ¬ (p ∣ (3 ^ (b₀ + q₂ * s))) := by
    intro h
    have hcop : Nat.Coprime p (3 ^ (b₀ + q₂ * s)) := (hp.coprime_of_not_dvd h3_not_dvd).pow_right _
    have := hcop.eq_one_of_dvd h
    have := hp.1
    omega
  have hcopB : (3 ^ (b₀ + q₂ * s)).gcd (p ^ N) = 1 := (isPrime_pow_coprime hp hB_not).symm
  have hbezB := bezout_spec (3 ^ (b₀ + q₂ * s)) (p ^ N)
  rw [hcopB] at hbezB
  set B' : ℤ := (bezoutCoeffs (3 ^ (b₀ + q₂ * s)) (p ^ N)).1
  set cB : ℤ := (bezoutCoeffs (3 ^ (b₀ + q₂ * s)) (p ^ N)).2
  have hBB' : (p : ℤ) ^ N ∣ B * B' - 1 := by
    refine ⟨-cB, ?_⟩
    have hbez' : B' * B + cB * (p : ℤ) ^ N = 1 := by
      simpa only [B, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hbezB
    linarith
  have hp_dvd_pN : (p : ℤ) ∣ (p : ℤ) ^ N := by
    simpa only [pow_one] using pow_dvd_pow (p : ℤ) hN
  have hB'_not : ¬ (p ∣ B'.natAbs) := by
    intro h
    have hpB' : (p : ℤ) ∣ B' := Int.ofNat_dvd_left.mpr h
    have h1 : (p : ℤ) ∣ B * B' := dvd_mul_of_dvd_right hpB' B
    have hp_dvd_BB' : (p : ℤ) ∣ B * B' - 1 := dvd_trans hp_dvd_pN hBB'
    have hp1_dvd : (p : ℤ) ∣ 1 := by
      have : (1 : ℤ) = B * B' - (B * B' - 1) := by ring
      rw [this]
      exact Int.dvd_sub h1 hp_dvd_BB'
    have := Int.le_of_dvd (by decide) hp1_dvd
    have := hp.1
    omega
  -- Invert (1 + p*V) = 3^(q₂*s) mod p^N
  have hV_not : ¬ (p ∣ (3 ^ (q₂ * s))) := by
    intro h
    have hcop : Nat.Coprime p (3 ^ (q₂ * s)) := (hp.coprime_of_not_dvd h3_not_dvd).pow_right _
    have := hcop.eq_one_of_dvd h
    have := hp.1
    omega
  have hcopV : (3 ^ (q₂ * s)).gcd (p ^ N) = 1 := (isPrime_pow_coprime hp hV_not).symm
  have hbezV := bezout_spec (3 ^ (q₂ * s)) (p ^ N)
  rw [hcopV] at hbezV
  set Vinv : ℤ := (bezoutCoeffs (3 ^ (q₂ * s)) (p ^ N)).1
  set cV : ℤ := (bezoutCoeffs (3 ^ (q₂ * s)) (p ^ N)).2
  have hVVinv : (p : ℤ) ^ N ∣ (1 + (p : ℤ) * V) * Vinv - 1 := by
    refine ⟨-cV, ?_⟩
    have hbez' : Vinv * (3 : ℤ) ^ (q₂ * s) + cV * (p : ℤ) ^ N = 1 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hbezV
    rw [h1V]
    linarith
  have hp_dvd_Vinv : (p : ℤ) ∣ Vinv - 1 := by
    have h1 : (p : ℤ) ∣ (1 + (p : ℤ) * V) * Vinv - 1 := dvd_trans hp_dvd_pN hVVinv
    have h2 : Vinv - 1 = ((1 + (p : ℤ) * V) * Vinv - 1) - (p : ℤ) * (V * Vinv) := by ring
    rw [h2]
    exact Int.dvd_sub h1 (dvd_mul_right _ _)
  obtain ⟨V', hV'⟩ := hp_dvd_Vinv
  have h1V' : 1 + (p : ℤ) * V' = Vinv := by linarith
  -- Now show p | (A * B' - 1)
  have hAB'_congr : (p : ℤ) ^ N ∣ A * B' - (1 + (p : ℤ) * w₀) * (1 + (p : ℤ) * U) * (1 + (p : ℤ) * V') := by
    -- Multiply by (1 + p*V) and B, or check directly:
    -- A * B' - (1+p*w0)*(1+p*U)*Vinv
    -- Note: (1+p*w0)*3^b0 ≡ 2^a0 mod p^N, so (1+p*w0)*(1+p*U)*3^b0 ≡ A mod p^N
    -- Multiply by B' and use B = 3^b0 * (1+p*V):
    -- A*B' - (1+p*w0)*(1+p*U)*Vinv
    --   = (A - (1+p*w0)*(1+p*U)*3^b0)*B' + (1+p*w0)*(1+p*U)*(3^b0*B' - Vinv)
    -- And (3^b0*B' - Vinv) * (1+p*V) = B*B' - (1+p*V)*Vinv = (B*B' - 1) - ((1+p*V)*Vinv - 1) ≡ 0 mod p^N!
    have h3bV : (3 : ℤ) ^ b₀ * (1 + (p : ℤ) * V) = B := by
      rw [h1V]; dsimp [B]; rw [pow_add]
    have h1 : (p : ℤ) ^ N ∣ (A - (1 + (p : ℤ) * w₀) * (1 + (p : ℤ) * U) * (3 : ℤ) ^ b₀) := by
      have hid : A - (1 + (p : ℤ) * w₀) * (1 + (p : ℤ) * U) * (3 : ℤ) ^ b₀ =
          -((1 + (p : ℤ) * w₀) * (3 : ℤ) ^ b₀ - (2 : ℤ) ^ a₀) * (2 : ℤ) ^ (q₁ * r) := by
        rw [h1U]; dsimp [A]; rw [pow_add]; ring
      rw [hid]
      exact dvd_mul_of_dvd_left (dvd_neg.mpr hgamma) _
    have h2 : (p : ℤ) ^ N ∣ ((3 : ℤ) ^ b₀ * B' - Vinv) * (1 + (p : ℤ) * V) := by
      have hid : ((3 : ℤ) ^ b₀ * B' - Vinv) * (1 + (p : ℤ) * V) =
          (B * B' - 1) - ((1 + (p : ℤ) * V) * Vinv - 1) := by
        calc ((3 : ℤ) ^ b₀ * B' - Vinv) * (1 + (p : ℤ) * V)
            = ((3 : ℤ) ^ b₀ * (1 + (p : ℤ) * V)) * B' - (1 + (p : ℤ) * V) * Vinv := by ring
          _ = B * B' - (1 + (p : ℤ) * V) * Vinv := by rw [h3bV]
          _ = (B * B' - 1) - ((1 + (p : ℤ) * V) * Vinv - 1) := by ring
      rw [hid]
      exact Int.dvd_sub hBB' hVVinv
    have h1V_not : ¬ (p ∣ (1 + (p : ℤ) * V).natAbs) := by
      rw [h1V]
      have hnat : ((3 : ℤ) ^ (q₂ * s)).natAbs = 3 ^ (q₂ * s) := by
        rw [Int.natAbs_pow]; rfl
      rw [hnat]
      exact hV_not
    have h2' : (p : ℤ) ^ N ∣ ((3 : ℤ) ^ b₀ * B' - Vinv) :=
      (int_dvd_mul_cancel_right hp h1V_not).mp h2
    have htot : A * B' - (1 + (p : ℤ) * w₀) * (1 + (p : ℤ) * U) * (1 + (p : ℤ) * V') =
        (A - (1 + (p : ℤ) * w₀) * (1 + (p : ℤ) * U) * (3 : ℤ) ^ b₀) * B' +
        (1 + (p : ℤ) * w₀) * (1 + (p : ℤ) * U) * ((3 : ℤ) ^ b₀ * B' - Vinv) := by
      rw [h1V']; ring
    rw [htot]
    exact Int.dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2' _)
  -- Hence p | A * B' - 1
  have hp_dvd_AB' : (p : ℤ) ∣ A * B' - 1 := by
    have h1 : (p : ℤ) ∣ A * B' - (1 + (p : ℤ) * w₀) * (1 + (p : ℤ) * U) * (1 + (p : ℤ) * V') :=
      dvd_trans hp_dvd_pN hAB'_congr
    have h2 : (p : ℤ) ∣ (1 + (p : ℤ) * w₀) * (1 + (p : ℤ) * U) * (1 + (p : ℤ) * V') - 1 := by
      refine ⟨w₀ + U + V' + (p : ℤ) * (w₀ * U + w₀ * V' + U * V') + (p : ℤ) ^ 2 * (w₀ * U * V'), ?_⟩
      ring
    have h3' : A * B' - 1 =
        (A * B' - (1 + (p : ℤ) * w₀) * (1 + (p : ℤ) * U) * (1 + (p : ℤ) * V')) +
        ((1 + (p : ℤ) * w₀) * (1 + (p : ℤ) * U) * (1 + (p : ℤ) * V') - 1) := by ring
    rw [h3']
    exact Int.dvd_add h1 h2
  obtain ⟨W, hW⟩ := hp_dvd_AB'
  refine ⟨W, B', hB'_not, hBB', ?_, ?_⟩
  · -- p * W = (A - B) * B' + (B * B' - 1)
    dsimp [A, B] at hW ⊢
    linarith
  · -- Compute padicLogTrunc p N W mod p^N
    set Z₁ := w₀ + U + (p : ℤ) * w₀ * U
    set Z₂ := Z₁ + V' + (p : ℤ) * Z₁ * V'
    have h1Z₂ : 1 + (p : ℤ) * Z₂ = (1 + (p : ℤ) * w₀) * (1 + (p : ℤ) * U) * (1 + (p : ℤ) * V') := by
      dsimp [Z₂, Z₁]; ring
    have hWZ₂ : (p : ℤ) ^ N ∣ (p : ℤ) * (W - Z₂) := by
      have hid : (p : ℤ) * (W - Z₂) =
          A * B' - (1 + (p : ℤ) * w₀) * (1 + (p : ℤ) * U) * (1 + (p : ℤ) * V') := by
        linarith [hW, h1Z₂]
      rw [hid]
      exact hAB'_congr
    have hlog_WZ₂ := (padic_log_congr_modEq (N := N) hp h3 hWZ₂).1
    have hlog_Z₂ := (padic_log_mul_modEq (N := N) hp h3 Z₁ V').1
    have hlog_Z₁ := (padic_log_mul_modEq (N := N) hp h3 w₀ U).1
    -- Also log(V) + log(V') ≡ 0 mod p^N
    have hVV'_0 : (p : ℤ) ^ N ∣ (p : ℤ) * ((V + V' + (p : ℤ) * V * V') - 0) := by
      have hid : (p : ℤ) * ((V + V' + (p : ℤ) * V * V') - 0) = (1 + (p : ℤ) * V) * Vinv - 1 := by
        rw [← h1V']; ring
      rw [hid]
      exact hVVinv
    have hlog_VV' : PLocalModEq p N (padicLogTrunc p N V + padicLogTrunc p N V') 0 := by
      have h0 : padicLogTrunc p N 0 = 0 := by simp [padicLogTrunc]
      have h1 := (padic_log_mul_modEq (N := N) hp h3 V V').1
      have h2 := (padic_log_congr_modEq (N := N) hp h3 hVV'_0).1
      rw [h0] at h2
      exact pLocalModEq_trans hp (pLocalModEq_symm h1) h2
    have hlog_V' : PLocalModEq p N (padicLogTrunc p N V') (-padicLogTrunc p N V) := by
      have hsub := pLocalModEq_sub hp hlog_VV' (pLocalModEq_refl hp (padicLogTrunc p N V))
      have hL : padicLogTrunc p N V + padicLogTrunc p N V' - padicLogTrunc p N V =
          padicLogTrunc p N V' := by ring
      have hR : (0 : ℚ) - padicLogTrunc p N V = -padicLogTrunc p N V := by ring
      rwa [hL, hR] at hsub
    have hlog_U := (padic_log_pow_modEq (N := N) hp h3 u q₁).1
    have hlog_V := (padic_log_pow_modEq (N := N) hp h3 v q₂).1
    have hlog_negV : PLocalModEq p N (-padicLogTrunc p N V) (-((q₂ : ℚ) * padicLogTrunc p N v)) := by
      have hsub := pLocalModEq_sub hp (pLocalModEq_refl hp 0) hlog_V
      simpa only [zero_sub] using hsub
    have hlog_V'_fin := pLocalModEq_trans hp hlog_V' hlog_negV
    have hlog_Z₁_fin := pLocalModEq_trans hp hlog_Z₁
      (pLocalModEq_add hp (pLocalModEq_refl hp (padicLogTrunc p N w₀)) hlog_U)
    have hlog_Z₂_fin := pLocalModEq_trans hp hlog_Z₂ (pLocalModEq_add hp hlog_Z₁_fin hlog_V'_fin)
    have hfinal := pLocalModEq_trans hp hlog_WZ₂ hlog_Z₂_fin
    have hring : padicLogTrunc p N w₀ + (q₁ : ℚ) * padicLogTrunc p N u +
        -((q₂ : ℚ) * padicLogTrunc p N v) =
        padicLogTrunc p N w₀ + (q₁ : ℚ) * padicLogTrunc p N u -
        (q₂ : ℚ) * padicLogTrunc p N v := by ring
    rwa [hring] at hfinal

private lemma prime_ge_five_not_dvd_three {p : ℕ} (h5 : 5 ≤ p) : ¬ (p ∣ 3) := by
  intro h
  have := Nat.le_of_dvd (by decide : 0 < 3) h
  omega

/-- **Pillar 1.2a (`padic_val_shifted_linear_form`):** General shifted exact `p`-adic linear-form
valuation law for EVERY prime `p ≥ 5`: whenever `(1 + p w₀) · 3^{b₀} ≡ 2^{a₀} (mod p^N)` and
`N > v_p(2^{a₀ + q₁ r} - 3^{b₀ + q₂ s})`,
`v_p(2^{a₀ + q₁ r} - 3^{b₀ + q₂ s}) = v_p(log_p(1 + p w₀) + q₁ log_p(2^r) - q₂ log_p(3^s))`. -/
theorem padic_val_shifted_linear_form {p N r s a₀ b₀ : ℕ} {u v w₀ : ℤ}
    (hp : IsPrime p) (h5 : 5 ≤ p)
    (h2r : (2 : ℤ) ^ r = 1 + (p : ℤ) * u)
    (h3s : (3 : ℤ) ^ s = 1 + (p : ℤ) * v)
    (hgamma : (p : ℤ) ^ N ∣ (1 + (p : ℤ) * w₀) * (3 : ℤ) ^ b₀ - (2 : ℤ) ^ a₀)
    (q₁ q₂ : ℕ)
    (hne : (2 : ℤ) ^ (a₀ + q₁ * r) ≠ (3 : ℤ) ^ (b₀ + q₂ * s))
    (hN : padicValInt p ((2 : ℤ) ^ (a₀ + q₁ * r) - (3 : ℤ) ^ (b₀ + q₂ * s)) < N) :
    padicValInt p ((2 : ℤ) ^ (a₀ + q₁ * r) - (3 : ℤ) ^ (b₀ + q₂ * s)) =
      padicValPLocal p (padicLogTrunc p N w₀ + (q₁ : ℚ) * padicLogTrunc p N u -
        (q₂ : ℚ) * padicLogTrunc p N v) ∧
    padicValInt p ((2 : ℤ) ^ (a₀ + q₁ * r) - (3 : ℤ) ^ (b₀ + q₂ * s)) =
      padicValInt p (padicLogMod p N w₀ + (q₁ : ℤ) * padicLogMod p N u -
        (q₂ : ℤ) * padicLogMod p N v) := by
  have h3 : 3 ≤ p := by omega
  have hN1 : 1 ≤ N := by omega
  have h3_ndvd := prime_ge_five_not_dvd_three h5
  obtain ⟨W, B', hB'_not, hBB', hpW, hlogW⟩ :=
    padic_log_shift_modEq_pos hp h3 hN1 h2r h3s h3_ndvd hgamma q₁ q₂
  set D : ℤ := (2 : ℤ) ^ (a₀ + q₁ * r) - (3 : ℤ) ^ (b₀ + q₂ * s)
  have hD0 : D ≠ 0 := sub_ne_zero.mpr hne
  have hB'0 : B' ≠ 0 := by intro h0; rw [h0] at hB'_not; exact hB'_not (dvd_zero p)
  have hvB' : padicValInt p B' = 0 := by
    apply (padicValInt_eq_iff hp.1 hB'0).2
    refine ⟨by simp, ?_⟩
    simpa only [zero_add, pow_one, Int.ofNat_dvd_left] using hB'_not
  have hvDB' : padicValInt p (D * B') = padicValInt p D := by
    rw [padicValInt_mul hp hD0 hB'0, hvB', Nat.add_zero]
  have hvpW : padicValInt p ((p : ℤ) * W) = padicValInt p D := by
    rw [hpW]
    by_cases hrem : (3 : ℤ) ^ (b₀ + q₂ * s) * B' - 1 = 0
    · rw [hrem, add_zero, hvDB']
    · have hvrem : N ≤ padicValInt p ((3 : ℤ) ^ (b₀ + q₂ * s) * B' - 1) :=
        (padicValInt_dvd_iff hp.1 hrem).mp hBB'
      have hneq : padicValInt p (D * B') ≠ padicValInt p ((3 : ℤ) ^ (b₀ + q₂ * s) * B' - 1) := by
        omega
      rw [padicValInt_add_eq_min hp.1 (mul_ne_zero hD0 hB'0) hrem hneq, hvDB']
      exact Nat.min_eq_left (by omega)
  have hW0 : W ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hpW
    have hD_dvd : (p : ℤ) ^ N ∣ D * B' := by
      have : D * B' = -((3 : ℤ) ^ (b₀ + q₂ * s) * B' - 1) := by linarith
      rw [this]
      exact dvd_neg.mpr hBB'
    have hD_dvd' : (p : ℤ) ^ N ∣ D := (int_dvd_mul_cancel_right hp hB'_not).mp hD_dvd
    have hle : N ≤ padicValInt p D := (padicValInt_dvd_iff hp.1 hD0).mp hD_dvd'
    omega
  have hiso := (padic_log_valuation_isometry hp h3 hN1 hW0).1
  have hpZ0 : (p : ℤ) ≠ 0 := by omega
  have hv_logW : padicValPLocal p (padicLogTrunc p N W) = padicValInt p D := by
    rw [hiso.2, ← hvpW, padicValInt_mul hp hpZ0 hW0, padicValInt_natCast, padicVal_self hp.1]
  set linQ : ℚ := padicLogTrunc p N w₀ + (q₁ : ℚ) * padicLogTrunc p N u -
    (q₂ : ℚ) * padicLogTrunc p N v
  have hloc_linQ : IsPLocal p linQ :=
    isPLocal_sub hp
      (isPLocal_add hp (padic_log_isPLocal hp h3 w₀).1
        (isPLocal_mul hp (isPLocal_intCast p hp (q₁ : ℤ)) (padic_log_isPLocal hp h3 u).1))
      (isPLocal_mul hp (isPLocal_intCast p hp (q₂ : ℤ)) (padic_log_isPLocal hp h3 v).1)
  have heqQ := padicValPLocal_eq_of_modEq hp (padic_log_isPLocal hp h3 W).1 hloc_linQ
    hlogW hiso.1 (by rw [hv_logW]; exact hN)
  refine ⟨by rw [heqQ.2, hv_logW], ?_⟩
  -- Integer mod-p^N linear form
  set linZ : ℤ := padicLogMod p N w₀ + (q₁ : ℤ) * padicLogMod p N u -
    (q₂ : ℤ) * padicLogMod p N v
  have hmod_lin : PLocalModEq p N linQ (linZ : ℚ) := by
    have h0 := pLocalModEq_ratModPow (N := N) hp (padic_log_isPLocal (N := N) hp h3 w₀).1
    have h1 := pLocalModEq_mul_int hp (q₁ : ℤ) (pLocalModEq_ratModPow (N := N) hp (padic_log_isPLocal (N := N) hp h3 u).1)
    have h2 := pLocalModEq_mul_int hp (q₂ : ℤ) (pLocalModEq_ratModPow (N := N) hp (padic_log_isPLocal (N := N) hp h3 v).1)
    have htot := pLocalModEq_sub hp (pLocalModEq_add hp h0 h1) h2
    have hL : padicLogTrunc p N w₀ + ((q₁ : ℤ) : ℚ) * padicLogTrunc p N u -
        ((q₂ : ℤ) : ℚ) * padicLogTrunc p N v = linQ := by
      dsimp [linQ]; push_cast; ring
    have hR : (ratModPow p N (padicLogTrunc p N w₀) : ℚ) +
        ((q₁ : ℤ) : ℚ) * (ratModPow p N (padicLogTrunc p N u) : ℚ) -
        ((q₂ : ℤ) : ℚ) * (ratModPow p N (padicLogTrunc p N v) : ℚ) = (linZ : ℚ) := by
      dsimp [linZ, padicLogMod]; push_cast; ring
    rwa [hL, hR] at htot
  have heqZ := padicValPLocal_eq_of_modEq hp hloc_linQ (isPLocal_intCast p hp linZ)
    hmod_lin heqQ.1 (by rw [heqQ.2, hv_logW]; exact hN)
  have hvalZ : padicValPLocal p (linZ : ℚ) = padicValInt p linZ := by
    unfold padicValPLocal; rw [Rat.num_intCast]
  rw [← hvalZ, heqZ.2, heqQ.2, hv_logW]

/-- **Pillar 1.2b (`padic_val_two_pow_sub_three_pow_linear_form`):** Exact `p`-adic linear-form
valuation law for EVERY prime `p ≥ 5` with `2^r = 1 + p u`, `3^s = 1 + p v` (`r, s ≥ 1`),
EVERY `q₁, q₂ : ℕ` (`2^(q₁ r) ≠ 3^(q₂ s)`), and EVERY `N > v_p(2^(q₁ r) - 3^(q₂ s))`:
`v_p(2^(q₁ r) - 3^(q₂ s)) = v_p(q₁ · log_p(2^r) - q₂ · log_p(3^s))`. -/
theorem padic_val_two_pow_sub_three_pow_linear_form {p N r s : ℕ} {u v : ℤ}
    (hp : IsPrime p) (h5 : 5 ≤ p)
    (h2r : (2 : ℤ) ^ r = 1 + (p : ℤ) * u)
    (h3s : (3 : ℤ) ^ s = 1 + (p : ℤ) * v)
    (q₁ q₂ : ℕ)
    (hne : (2 : ℤ) ^ (q₁ * r) ≠ (3 : ℤ) ^ (q₂ * s))
    (hN : padicValInt p ((2 : ℤ) ^ (q₁ * r) - (3 : ℤ) ^ (q₂ * s)) < N) :
    padicValInt p ((2 : ℤ) ^ (q₁ * r) - (3 : ℤ) ^ (q₂ * s)) =
      padicValPLocal p ((q₁ : ℚ) * padicLogTrunc p N u - (q₂ : ℚ) * padicLogTrunc p N v) ∧
    padicValInt p ((2 : ℤ) ^ (q₁ * r) - (3 : ℤ) ^ (q₂ * s)) =
      padicValInt p ((q₁ : ℤ) * padicLogMod p N u - (q₂ : ℤ) * padicLogMod p N v) := by
  have h0 : padicLogTrunc p N 0 = 0 := by simp [padicLogTrunc]
  have h0m : padicLogMod p N 0 = 0 := by
    unfold padicLogMod ratModPow
    rw [h0]
    simp
  have hsh := padic_val_shifted_linear_form (a₀ := 0) (b₀ := 0) (w₀ := 0) hp h5 h2r h3s
    (by simp) q₁ q₂ (by simpa using hne) (by simpa using hN)
  simpa only [zero_add, h0, h0m] using hsh

/-- **Pillar 1.2c (`padic_hensel_lift_criterion_shifted`):** Exact shifted Hensel-lift lattice
criterion for EVERY prime `p ≥ 5`, exponent `e ≥ 1`, and precision `N ≥ e`:
`p^e ∣ (2^{a₀ + q₁ r} - 3^{b₀ + q₂ s})` iff
`log_p(1 + p w₀) + q₁ · log_p(2^r) ≡ q₂ · log_p(3^s) (mod p^e)`. -/
theorem padic_hensel_lift_criterion_shifted {p N e r s a₀ b₀ : ℕ} {u v w₀ : ℤ}
    (hp : IsPrime p) (h5 : 5 ≤ p) (he : 1 ≤ e) (heN : e ≤ N)
    (h2r : (2 : ℤ) ^ r = 1 + (p : ℤ) * u)
    (h3s : (3 : ℤ) ^ s = 1 + (p : ℤ) * v)
    (hgamma : (p : ℤ) ^ N ∣ (1 + (p : ℤ) * w₀) * (3 : ℤ) ^ b₀ - (2 : ℤ) ^ a₀)
    (q₁ q₂ : ℕ) :
    ((p : ℤ) ^ e ∣ (2 : ℤ) ^ (a₀ + q₁ * r) - (3 : ℤ) ^ (b₀ + q₂ * s) ↔
      PLocalModEq p e
        (padicLogTrunc p N w₀ + (q₁ : ℚ) * padicLogTrunc p N u)
        ((q₂ : ℚ) * padicLogTrunc p N v)) ∧
    ((p : ℤ) ^ e ∣ (2 : ℤ) ^ (a₀ + q₁ * r) - (3 : ℤ) ^ (b₀ + q₂ * s) ↔
      (p : ℤ) ^ e ∣ (padicLogMod p N w₀ + (q₁ : ℤ) * padicLogMod p N u -
        (q₂ : ℤ) * padicLogMod p N v)) := by
  have h3 : 3 ≤ p := by omega
  have hN1 : 1 ≤ N := by omega
  have h3_ndvd := prime_ge_five_not_dvd_three h5
  obtain ⟨W, B', hB'_not, hBB', hpW, hlogW⟩ :=
    padic_log_shift_modEq_pos hp h3 hN1 h2r h3s h3_ndvd hgamma q₁ q₂
  set D : ℤ := (2 : ℤ) ^ (a₀ + q₁ * r) - (3 : ℤ) ^ (b₀ + q₂ * s)
  have hBB'_e : (p : ℤ) ^ e ∣ (3 : ℤ) ^ (b₀ + q₂ * s) * B' - 1 :=
    dvd_trans (pow_dvd_pow (p : ℤ) heN) hBB'
  -- Step 1: p^e | D ↔ p^e | p * W
  have hstep1 : (p : ℤ) ^ e ∣ D ↔ (p : ℤ) ^ e ∣ (p : ℤ) * W := by
    rw [hpW, ← int_dvd_mul_cancel_right hp hB'_not]
    constructor
    · intro h; exact Int.dvd_add h hBB'_e
    · intro h
      have : D * B' = (D * B' + ((3 : ℤ) ^ (b₀ + q₂ * s) * B' - 1)) -
          ((3 : ℤ) ^ (b₀ + q₂ * s) * B' - 1) := by ring
      rw [this]
      exact Int.dvd_sub h hBB'_e
  -- Step 2: p^e | p * W ↔ PLocalModEq p e (padicLogTrunc p N W) 0
  have hstep2 : (p : ℤ) ^ e ∣ (p : ℤ) * W ↔ PLocalModEq p e (padicLogTrunc p N W) 0 := by
    by_cases hW0 : W = 0
    · subst hW0
      have h0 : padicLogTrunc p N 0 = 0 := by simp [padicLogTrunc]
      simp [h0, pLocalModEq_refl hp 0]
    · have hpZ0 : (p : ℤ) ≠ 0 := by omega
      have hpW0 : (p : ℤ) * W ≠ 0 := mul_ne_zero hpZ0 hW0
      have hiso := (padic_log_valuation_isometry hp h3 hN1 hW0).1
      have hv_eq : padicValInt p ((p : ℤ) * W) = padicValInt p (padicLogTrunc p N W).num := by
        rw [padicValInt_mul hp hpZ0 hW0, padicValInt_natCast, padicVal_self hp.1]
        exact hiso.2.symm
      rw [padicValInt_dvd_iff hp.1 hpW0, hv_eq,
        ← padicValInt_dvd_iff hp.1 (rat_num_ne_zero_iff.mpr hiso.1)]
      unfold PLocalModEq
      simp only [sub_zero]
      exact ⟨fun h => ⟨(padic_log_isPLocal hp h3 W).1, h⟩, fun h => h.2⟩
  -- Step 3: PLocalModEq p e (padicLogTrunc p N W) 0 ↔ PLocalModEq p e (w0 + q1*u) (q2*v)
  have hlogW_e := pLocalModEq_mono heN hlogW
  have hstep3 : PLocalModEq p e (padicLogTrunc p N W) 0 ↔
      PLocalModEq p e
        (padicLogTrunc p N w₀ + (q₁ : ℚ) * padicLogTrunc p N u)
        ((q₂ : ℚ) * padicLogTrunc p N v) := by
    have hdiff0 : PLocalModEq p e
        (padicLogTrunc p N w₀ + (q₁ : ℚ) * padicLogTrunc p N u - (q₂ : ℚ) * padicLogTrunc p N v) 0 ↔
        PLocalModEq p e
          (padicLogTrunc p N w₀ + (q₁ : ℚ) * padicLogTrunc p N u)
          ((q₂ : ℚ) * padicLogTrunc p N v) := by
      unfold PLocalModEq; simp only [sub_zero]
    rw [← hdiff0]
    exact ⟨fun h => pLocalModEq_trans hp (pLocalModEq_symm hlogW_e) h,
      fun h => pLocalModEq_trans hp hlogW_e h⟩
  have hmain : (p : ℤ) ^ e ∣ D ↔
      PLocalModEq p e
        (padicLogTrunc p N w₀ + (q₁ : ℚ) * padicLogTrunc p N u)
        ((q₂ : ℚ) * padicLogTrunc p N v) :=
    hstep1.trans (hstep2.trans hstep3)
  refine ⟨hmain, ?_⟩
  rw [hmain]
  -- Reduce to padicLogMod
  set linQ : ℚ := padicLogTrunc p N w₀ + (q₁ : ℚ) * padicLogTrunc p N u -
    (q₂ : ℚ) * padicLogTrunc p N v
  set linZ : ℤ := padicLogMod p N w₀ + (q₁ : ℤ) * padicLogMod p N u -
    (q₂ : ℤ) * padicLogMod p N v
  have hmod_lin : PLocalModEq p e linQ (linZ : ℚ) := by
    have h0 := pLocalModEq_mono heN (pLocalModEq_ratModPow (N := N) hp (padic_log_isPLocal (N := N) hp h3 w₀).1)
    have h1 := pLocalModEq_mul_int hp (q₁ : ℤ)
      (pLocalModEq_mono heN (pLocalModEq_ratModPow (N := N) hp (padic_log_isPLocal (N := N) hp h3 u).1))
    have h2 := pLocalModEq_mul_int hp (q₂ : ℤ)
      (pLocalModEq_mono heN (pLocalModEq_ratModPow (N := N) hp (padic_log_isPLocal (N := N) hp h3 v).1))
    have htot := pLocalModEq_sub hp (pLocalModEq_add hp h0 h1) h2
    have hL : padicLogTrunc p N w₀ + ((q₁ : ℤ) : ℚ) * padicLogTrunc p N u -
        ((q₂ : ℤ) : ℚ) * padicLogTrunc p N v = linQ := by
      dsimp [linQ]; push_cast; ring
    have hR : (ratModPow p N (padicLogTrunc p N w₀) : ℚ) +
        ((q₁ : ℤ) : ℚ) * (ratModPow p N (padicLogTrunc p N u) : ℚ) -
        ((q₂ : ℤ) : ℚ) * (ratModPow p N (padicLogTrunc p N v) : ℚ) = (linZ : ℚ) := by
      dsimp [linZ, padicLogMod]; push_cast; ring
    rwa [hL, hR] at htot
  have hdiff0 : PLocalModEq p e
      (padicLogTrunc p N w₀ + (q₁ : ℚ) * padicLogTrunc p N u)
      ((q₂ : ℚ) * padicLogTrunc p N v) ↔ PLocalModEq p e linQ 0 := by
    unfold PLocalModEq; dsimp [linQ]; simp only [sub_zero]
  rw [hdiff0]
  have hzeroZ : PLocalModEq p e (linZ : ℚ) 0 ↔ (p : ℤ) ^ e ∣ linZ := by
    simpa only [Int.cast_zero, sub_zero] using pLocalModEq_intCast_iff (N := e) hp linZ 0
  rw [← hzeroZ]
  exact ⟨fun h => pLocalModEq_trans hp (pLocalModEq_symm hmod_lin) h,
    fun h => pLocalModEq_trans hp hmod_lin h⟩

/-- **Pillar 1.2d (`padic_hensel_lift_criterion`):** Unshifted Hensel-lift lattice criterion and
non-Wieferich linear-congruence reduction:
1. `p^e ∣ (2^{q₁ r} - 3^{q₂ s})` iff `q₁ · log_p(2^r) ≡ q₂ · log_p(3^s) (mod p^e)`.
2. When `e₀ = v_p(2^r - 1)` satisfies `e₀ ≤ e`, `p^{e₀} ∣ log_p(2^r)` with quotient
   `c₂ = padicLogMod p N u / p^{e₀}` coprime to `p`, so `p^e ∣ (2^{q₁ r} - 3^{q₂ s})` reduces
   (whenever `p^{e₀} ∣ q₂ · log_p(3^s)`) to a UNIQUE linear congruence on `q₁ mod p^{e - e₀}`
   (density `p^{-(e - e₀)}`). -/
theorem padic_hensel_lift_criterion {p N e r s : ℕ} {u v : ℤ}
    (hp : IsPrime p) (h5 : 5 ≤ p) (he : 1 ≤ e) (heN : e ≤ N)
    (h2r : (2 : ℤ) ^ r = 1 + (p : ℤ) * u)
    (h3s : (3 : ℤ) ^ s = 1 + (p : ℤ) * v)
    (q₁ q₂ : ℕ) :
    ((p : ℤ) ^ e ∣ (2 : ℤ) ^ (q₁ * r) - (3 : ℤ) ^ (q₂ * s) ↔
      PLocalModEq p e ((q₁ : ℚ) * padicLogTrunc p N u) ((q₂ : ℚ) * padicLogTrunc p N v)) ∧
    ((p : ℤ) ^ e ∣ (2 : ℤ) ^ (q₁ * r) - (3 : ℤ) ^ (q₂ * s) ↔
      (p : ℤ) ^ e ∣ ((q₁ : ℤ) * padicLogMod p N u - (q₂ : ℤ) * padicLogMod p N v)) := by
  have h0 : padicLogTrunc p N 0 = 0 := by simp [padicLogTrunc]
  have h0m : padicLogMod p N 0 = 0 := by
    unfold padicLogMod ratModPow
    rw [h0]
    simp
  have hsh := padic_hensel_lift_criterion_shifted (a₀ := 0) (b₀ := 0) (w₀ := 0)
    hp h5 he heN h2r h3s (by simp) q₁ q₂
  simpa only [zero_add, h0, h0m] using hsh

/-- **Pillar 1.2e (`padic_hensel_nonwieferich_congruence`):** Non-Wieferich reduction:
when `e₀ = v_p(2^r - 1) < N` (`1 ≤ e₀ ≤ e ≤ N`) and `u ≠ 0`, `padicLogMod p N u = p^{e₀} * c₂`
with `p ∤ c₂`, so for every `q₂` with `p^{e₀} ∣ q₂ · padicLogMod p N v`, `p^e ∣ 2^{q₁ r} - 3^{q₂ s}`
holds iff `q₁` satisfies a single invertible linear congruence modulo `p^{e - e₀}`! -/
theorem padic_hensel_nonwieferich_congruence {p N e r s : ℕ} {u v : ℤ}
    (hp : IsPrime p) (h5 : 5 ≤ p) (hr : 1 ≤ r) (heN : e ≤ N)
    (h2r : (2 : ℤ) ^ r = 1 + (p : ℤ) * u)
    (h3s : (3 : ℤ) ^ s = 1 + (p : ℤ) * v)
    (he₀_le : padicValInt p ((2 : ℤ) ^ r - 1) ≤ e)
    (he₀_lt : padicValInt p ((2 : ℤ) ^ r - 1) < N) :
    let e₀ := padicValInt p ((2 : ℤ) ^ r - 1)
    ∃ c₂ : ℤ, ¬ (p ∣ c₂.natAbs) ∧ padicLogMod p N u = (p : ℤ) ^ e₀ * c₂ ∧
      ∀ q₁ q₂ : ℕ, ∀ rhs : ℤ,
        (q₂ : ℤ) * padicLogMod p N v = (p : ℤ) ^ e₀ * rhs →
        ((p : ℤ) ^ e ∣ (2 : ℤ) ^ (q₁ * r) - (3 : ℤ) ^ (q₂ * s) ↔
          (p : ℤ) ^ (e - e₀) ∣ ((q₁ : ℤ) * c₂ - rhs)) := by
  intro e₀
  have h3 : 3 ≤ p := by omega
  have hpu : (p : ℤ) * u = (2 : ℤ) ^ r - 1 := by linarith
  have h2r_gt : (1 : ℤ) < (2 : ℤ) ^ r := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
    have : (2 : ℤ) ≤ (2 : ℤ) ^ r := by exact_mod_cast this
    omega
  have hpu0 : (p : ℤ) * u ≠ 0 := by omega
  have hu0 : u ≠ 0 := by intro h; rw [h, mul_zero] at hpu0; exact hpu0 rfl
  have hpZ0 : (p : ℤ) ≠ 0 := by omega
  have he₀_eq : e₀ = 1 + padicValInt p u := by
    dsimp [e₀]
    rw [← hpu, padicValInt_mul hp hpZ0 hu0, padicValInt_natCast, padicVal_self hp.1]
  have he₀_pos : 1 ≤ e₀ := by omega
  have he1 : 1 ≤ e := by omega
  have hN1 : 1 ≤ N := by omega
  have hndvd : ¬ ((p : ℤ) ^ N ∣ (p : ℤ) * u) := by
    intro hd
    have hle : N ≤ padicValInt p ((p : ℤ) * u) := (padicValInt_dvd_iff hp.1 hpu0).mp hd
    rw [hpu] at hle
    omega
  have hiso := (padic_log_valuation_isometry hp h3 hN1 hu0).2 hndvd
  have hv_mod : padicValInt p (padicLogMod p N u) = e₀ := by omega
  have hdvd_e₀ : (p : ℤ) ^ e₀ ∣ padicLogMod p N u := by
    rw [← hv_mod]
    exact pow_padicValInt_dvd hp.1 _
  obtain ⟨c₂, hc₂⟩ := hdvd_e₀
  have hc₂_not : ¬ (p ∣ c₂.natAbs) := by
    intro hd
    have hpc₂ : (p : ℤ) ∣ c₂ := Int.ofNat_dvd_left.mpr hd
    obtain ⟨c', hc'⟩ := hpc₂
    have hsucc : (p : ℤ) ^ (e₀ + 1) ∣ padicLogMod p N u := by
      refine ⟨c', ?_⟩
      rw [hc₂, hc', pow_succ]
      ring
    rw [← hv_mod] at hsucc
    exact not_pow_succ_padicValInt_dvd hp.1 hiso.1 hsucc
  refine ⟨c₂, hc₂_not, hc₂, ?_⟩
  intro q₁ q₂ rhs hrhs
  rw [(padic_hensel_lift_criterion hp h5 he1 heN h2r h3s q₁ q₂).2]
  rw [hc₂, hrhs]
  have hfac : (q₁ : ℤ) * ((p : ℤ) ^ e₀ * c₂) - (p : ℤ) ^ e₀ * rhs =
      (p : ℤ) ^ e₀ * ((q₁ : ℤ) * c₂ - rhs) := by ring
  have he_split : (p : ℤ) ^ e = (p : ℤ) ^ e₀ * (p : ℤ) ^ (e - e₀) := by
    rw [← pow_add, Nat.add_sub_of_le he₀_le]
  rw [hfac, he_split]
  have hpe0 : (p : ℤ) ^ e₀ ≠ 0 := pow_ne_zero _ hpZ0
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have : (p : ℤ) ^ e₀ * ((q₁ : ℤ) * c₂ - rhs) = (p : ℤ) ^ e₀ * ((p : ℤ) ^ (e - e₀) * k) := by
      linarith
    exact mul_left_cancel₀ hpe0 this
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk]
    ring

/-! ### Concrete Kernel-Verified Collatz Convergent Witnesses via Hensel Lifting -/

private lemma isPrime_five : IsPrime 5 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have h1 := Nat.le_of_dvd (by decide : 0 < 5) hd
  have h2 := Nat.pos_of_dvd_of_pos hd (by decide : 0 < 5)
  interval_cases d <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; revert hd; decide)

private lemma isPrime_seven : IsPrime 7 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have h1 := Nat.le_of_dvd (by decide : 0 < 7) hd
  have h2 := Nat.pos_of_dvd_of_pos hd (by decide : 0 < 7)
  interval_cases d <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; revert hd; decide)

private lemma isPrime_thirteen : IsPrime 13 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have h1 := Nat.le_of_dvd (by decide : 0 < 13) hd
  have h2 := Nat.pos_of_dvd_of_pos hd (by decide : 0 < 13)
  interval_cases d <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; revert hd; decide)

private lemma isPrime_twentythree : IsPrime 23 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have h1 := Nat.le_of_dvd (by decide : 0 < 23) hd
  have h2 := Nat.pos_of_dvd_of_pos hd (by decide : 0 < 23)
  interval_cases d <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; revert hd; decide)

/-- Helper: verify `PLocalModEq p N q (c : ℚ)` from an explicit exact fraction equality `q = a / b`. -/
private lemma pLocalModEq_of_rat_div {p N : ℕ} (hp : IsPrime p) {q : ℚ} {a b c : ℤ}
    (hq : q = (a : ℚ) / (b : ℚ)) (hb0 : b ≠ 0) (hb : ¬ (p ∣ b.natAbs))
    (hdvd : (p : ℤ) ^ N ∣ a - c * b) :
    PLocalModEq p N q (c : ℚ) := by
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb0
  have hsub : q - (c : ℚ) = ((a - c * b : ℤ) : ℚ) / (b : ℚ) := by
    rw [hq]
    push_cast
    field_simp [hbQ]
  unfold PLocalModEq
  rw [hsub]
  have hprops := rat_div_pLocal_props hp (a - c * b) b hb0 hb
  exact ⟨hprops.1, (hprops.2.1 N).mpr hdvd⟩

/-- Helper: combine `PLocalModEq p N` for `(w₀, u, v)` into a single `p^e ∣ (2^S - 3^K)` check. -/
private lemma hensel_shifted_check {p N e r s a₀ b₀ q₁ q₂ : ℕ} {u v w₀ L₀ L₂ L₃ : ℤ}
    (hp : IsPrime p) (h5 : 5 ≤ p) (he : 1 ≤ e) (heN : e ≤ N)
    (h2r : (2 : ℤ) ^ r = 1 + (p : ℤ) * u)
    (h3s : (3 : ℤ) ^ s = 1 + (p : ℤ) * v)
    (hgamma : (p : ℤ) ^ N ∣ (1 + (p : ℤ) * w₀) * (3 : ℤ) ^ b₀ - (2 : ℤ) ^ a₀)
    (hL₀ : PLocalModEq p N (padicLogTrunc p N w₀) (L₀ : ℚ))
    (hL₂ : PLocalModEq p N (padicLogTrunc p N u) (L₂ : ℚ))
    (hL₃ : PLocalModEq p N (padicLogTrunc p N v) (L₃ : ℚ)) :
    (p : ℤ) ^ e ∣ (2 : ℤ) ^ (a₀ + q₁ * r) - (3 : ℤ) ^ (b₀ + q₂ * s) ↔
      (p : ℤ) ^ e ∣ (L₀ + (q₁ : ℤ) * L₂ - (q₂ : ℤ) * L₃) := by
  rw [(padic_hensel_lift_criterion_shifted hp h5 he heN h2r h3s hgamma q₁ q₂).1]
  have hL₀e := pLocalModEq_mono heN hL₀
  have hL₂e := pLocalModEq_mul_int hp (q₁ : ℤ) (pLocalModEq_mono heN hL₂)
  have hL₃e := pLocalModEq_mul_int hp (q₂ : ℤ) (pLocalModEq_mono heN hL₃)
  have hleft : PLocalModEq p e
      (padicLogTrunc p N w₀ + (q₁ : ℚ) * padicLogTrunc p N u)
      ((L₀ + (q₁ : ℤ) * L₂ : ℤ) : ℚ) := by
    have h := pLocalModEq_add hp hL₀e hL₂e
    have h1 : padicLogTrunc p N w₀ + ((q₁ : ℤ) : ℚ) * padicLogTrunc p N u =
        padicLogTrunc p N w₀ + (q₁ : ℚ) * padicLogTrunc p N u := by push_cast; ring
    have h2 : (L₀ : ℚ) + ((q₁ : ℤ) : ℚ) * (L₂ : ℚ) = ((L₀ + (q₁ : ℤ) * L₂ : ℤ) : ℚ) := by
      push_cast; ring
    rwa [h1, h2] at h
  have hright : PLocalModEq p e
      ((q₂ : ℚ) * padicLogTrunc p N v)
      (((q₂ : ℤ) * L₃ : ℤ) : ℚ) := by
    have h1 : ((q₂ : ℤ) : ℚ) * padicLogTrunc p N v = (q₂ : ℚ) * padicLogTrunc p N v := by
      push_cast; ring
    have h2 : ((q₂ : ℤ) : ℚ) * (L₃ : ℚ) = (((q₂ : ℤ) * L₃ : ℤ) : ℚ) := by push_cast; ring
    rwa [h1, h2] at hL₃e
  rw [← pLocalModEq_intCast_iff hp]
  constructor
  · intro h
    exact pLocalModEq_trans hp (pLocalModEq_symm hleft) (pLocalModEq_trans hp h hright)
  · intro h
    exact pLocalModEq_trans hp hleft (pLocalModEq_trans hp h (pLocalModEq_symm hright))

/-- **Pillar 1.2f (`padic_hensel_concrete_witnesses`):** Exact kernel-verified `p`-adic valuations
on major Collatz convergents — including the 190-million-digit difference
`2^630138897 - 3^397573379` — certified directly in milliseconds via `padic_hensel_lift_criterion_shifted`:
- `5^2 ∣ 2^24727 - 3^15601` and `¬ (5^3 ∣ 2^24727 - 3^15601)` (exact `v_5 = 2`),
- `5 ∣ 2^630138897 - 3^397573379` and `¬ (5^2 ∣ 2^630138897 - 3^397573379)` (exact `v_5 = 1`),
- `7^3 ∣ 2^149 - 3^94` and `¬ (7^4 ∣ 2^149 - 3^94)` (exact `v_7 = 3`). -/
theorem padic_hensel_concrete_witnesses :
    ((5 : ℤ) ^ 2 ∣ (2 : ℤ) ^ 24727 - (3 : ℤ) ^ 15601) ∧
    ¬ ((5 : ℤ) ^ 3 ∣ (2 : ℤ) ^ 24727 - (3 : ℤ) ^ 15601) ∧
    ((5 : ℤ) ∣ (2 : ℤ) ^ 630138897 - (3 : ℤ) ^ 397573379) ∧
    ¬ ((5 : ℤ) ^ 2 ∣ (2 : ℤ) ^ 630138897 - (3 : ℤ) ^ 397573379) ∧
    ((7 : ℤ) ^ 3 ∣ (2 : ℤ) ^ 149 - (3 : ℤ) ^ 94) ∧
    ¬ ((7 : ℤ) ^ 4 ∣ (2 : ℤ) ^ 149 - (3 : ℤ) ^ 94) := by
  -- 1. p = 5, N = 3 log residues: log_5(1 + 5*3) ≡ 90, log_5(1 + 5*16) ≡ 5, log_5(1 + 5*17) ≡ 35 (mod 125)
  have h5_u : PLocalModEq 5 3 (padicLogTrunc 5 3 3) (90 : ℚ) := by
    apply pLocalModEq_of_rat_div isPrime_five (a := -7032765) (b := 4) (c := 90)
    · unfold padicLogTrunc; norm_num [Finset.sum_range_succ]
    · norm_num
    · decide
    · norm_num
  have h5_v : PLocalModEq 5 3 (padicLogTrunc 5 3 16) (5 : ℚ) := by
    apply pLocalModEq_of_rat_div isPrime_five (a := -43045379120) (b := 1) (c := 5)
    · unfold padicLogTrunc; norm_num [Finset.sum_range_succ]
    · norm_num
    · decide
    · norm_num
  have h5_w : PLocalModEq 5 3 (padicLogTrunc 5 3 17) (35 : ℚ) := by
    apply pLocalModEq_of_rat_div isPrime_five (a := -743804291455) (b := 12) (c := 35)
    · unfold padicLogTrunc; norm_num [Finset.sum_range_succ]
    · norm_num
    · decide
    · norm_num
  have hS1 : 24727 = 3 + 6181 * 4 := by norm_num
  have hK1 : 15601 = 1 + 3900 * 4 := by norm_num
  have h24727_2 : (5 : ℤ) ^ 2 ∣ (2 : ℤ) ^ 24727 - (3 : ℤ) ^ 15601 := by
    rw [hS1, hK1]
    have h := hensel_shifted_check (p := 5) (N := 3) (e := 2) (r := 4) (s := 4)
      (a₀ := 3) (b₀ := 1) (q₁ := 6181) (q₂ := 3900) (u := 3) (v := 16) (w₀ := 17)
      (L₀ := 35) (L₂ := 90) (L₃ := 5)
      isPrime_five (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) h5_w h5_u h5_v
    exact h.mpr (by norm_num)
  have h24727_3 : ¬ ((5 : ℤ) ^ 3 ∣ (2 : ℤ) ^ 24727 - (3 : ℤ) ^ 15601) := by
    rw [hS1, hK1]
    have h := hensel_shifted_check (p := 5) (N := 3) (e := 3) (r := 4) (s := 4)
      (a₀ := 3) (b₀ := 1) (q₁ := 6181) (q₂ := 3900) (u := 3) (v := 16) (w₀ := 17)
      (L₀ := 35) (L₂ := 90) (L₃ := 5)
      isPrime_five (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) h5_w h5_u h5_v
    intro hd
    have hd' := h.mp (by simpa only [Nat.cast_ofNat] using hd)
    revert hd'; norm_num
  -- 2. p = 5, N = 2 log residues for (630138897, 397573379) = (1 + 157534724*4, 3 + 99393344*4)
  have h5_u2 : PLocalModEq 5 2 (padicLogTrunc 5 2 3) (15 : ℚ) := by
    apply pLocalModEq_of_rat_div isPrime_five (a := -46515) (b := 4) (c := 15)
    · unfold padicLogTrunc; norm_num [Finset.sum_range_succ]
    · norm_num
    · decide
    · norm_num
  have h5_v2 : PLocalModEq 5 2 (padicLogTrunc 5 2 16) (5 : ℚ) := by
    apply pLocalModEq_of_rat_div isPrime_five (a := -30217360) (b := 3) (c := 5)
    · unfold padicLogTrunc; norm_num [Finset.sum_range_succ]
    · norm_num
    · decide
    · norm_num
  have h5_w0 : PLocalModEq 5 2 (padicLogTrunc 5 2 0) (0 : ℚ) := by
    have h0 : padicLogTrunc 5 2 0 = 0 := by simp [padicLogTrunc]
    rw [h0]; exact pLocalModEq_refl isPrime_five 0
  have hS2 : 630138897 = 1 + 157534724 * 4 := by norm_num
  have hK2 : 397573379 = 3 + 99393344 * 4 := by norm_num
  have h630_1 : (5 : ℤ) ∣ (2 : ℤ) ^ 630138897 - (3 : ℤ) ^ 397573379 := by
    rw [hS2, hK2]
    have h := hensel_shifted_check (p := 5) (N := 2) (e := 1) (r := 4) (s := 4)
      (a₀ := 1) (b₀ := 3) (q₁ := 157534724) (q₂ := 99393344) (u := 3) (v := 16) (w₀ := 0)
      (L₀ := 0) (L₂ := 15) (L₃ := 5)
      isPrime_five (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) h5_w0 h5_u2 h5_v2
    have h1 := h.mpr (by norm_num)
    simpa only [pow_one, Nat.cast_ofNat] using h1
  have h630_2 : ¬ ((5 : ℤ) ^ 2 ∣ (2 : ℤ) ^ 630138897 - (3 : ℤ) ^ 397573379) := by
    rw [hS2, hK2]
    have h := hensel_shifted_check (p := 5) (N := 2) (e := 2) (r := 4) (s := 4)
      (a₀ := 1) (b₀ := 3) (q₁ := 157534724) (q₂ := 99393344) (u := 3) (v := 16) (w₀ := 0)
      (L₀ := 0) (L₂ := 15) (L₃ := 5)
      isPrime_five (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) h5_w0 h5_u2 h5_v2
    intro hd
    have hd' := h.mp (by simpa only [Nat.cast_ofNat] using hd)
    revert hd'; norm_num
  -- 3. p = 7, N = 4 log residues for (149, 94) = (2 + 49*3, 4 + 15*6)
  have h7_u : PLocalModEq 7 4 (padicLogTrunc 7 4 1) (497 : ℚ) := by
    apply pLocalModEq_of_rat_div isPrime_seven (a := -74364157) (b := 120) (c := 497)
    · unfold padicLogTrunc; norm_num [Finset.sum_range_succ]
    · norm_num
    · decide
    · norm_num
  have h7_v : PLocalModEq 7 4 (padicLogTrunc 7 4 104) (532 : ℚ) := by
    apply pLocalModEq_of_rat_div isPrime_seven (a := -49232266259509528802152) (b := 5) (c := 532)
    · unfold padicLogTrunc; norm_num [Finset.sum_range_succ]
    · norm_num
    · decide
    · norm_num
  have h7_w : PLocalModEq 7 4 (padicLogTrunc 7 4 237) (777 : ℚ) := by
    -- Reduce 237 ≡ -106 mod 7^3 = 343 so 7*237 ≡ 7*(-106) mod 7^4 = 2401!
    have hcongr := (padic_log_congr_modEq (p := 7) (N := 4) isPrime_seven (by decide)
      (a := 237) (b := -106) (by norm_num)).1
    have hsmall : PLocalModEq 7 4 (padicLogTrunc 7 4 (-106)) (777 : ℚ) := by
      apply pLocalModEq_of_rat_div isPrime_seven (a := -57514945683157746729652) (b := 5) (c := 777)
      · unfold padicLogTrunc; norm_num [Finset.sum_range_succ]
      · norm_num
      · decide
      · norm_num
    exact pLocalModEq_trans isPrime_seven hcongr hsmall
  have hS3 : 149 = 2 + 49 * 3 := by norm_num
  have hK3 : 94 = 4 + 15 * 6 := by norm_num
  have h149_3 : (7 : ℤ) ^ 3 ∣ (2 : ℤ) ^ 149 - (3 : ℤ) ^ 94 := by
    rw [hS3, hK3]
    have h := hensel_shifted_check (p := 7) (N := 4) (e := 3) (r := 3) (s := 6)
      (a₀ := 2) (b₀ := 4) (q₁ := 49) (q₂ := 15) (u := 1) (v := 104) (w₀ := 237)
      (L₀ := 777) (L₂ := 497) (L₃ := 532)
      isPrime_seven (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) h7_w h7_u h7_v
    exact h.mpr (by norm_num)
  have h149_4 : ¬ ((7 : ℤ) ^ 4 ∣ (2 : ℤ) ^ 149 - (3 : ℤ) ^ 94) := by
    rw [hS3, hK3]
    have h := hensel_shifted_check (p := 7) (N := 4) (e := 4) (r := 3) (s := 6)
      (a₀ := 2) (b₀ := 4) (q₁ := 49) (q₂ := 15) (u := 1) (v := 104) (w₀ := 237)
      (L₀ := 777) (L₂ := 497) (L₃ := 532)
      isPrime_seven (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) h7_w h7_u h7_v
    intro hd
    have hd' := h.mp (by simpa only [Nat.cast_ofNat] using hd)
    revert hd'; norm_num
  exact ⟨h24727_2, h24727_3, h630_1, h630_2, h149_3, h149_4⟩

/-! ## Section 4: Complete Elementary Zero-Floor/Zero-Baker Classification of Square & Prime-Power Collatz Denominators -/

private lemma three_pow_mod_eight_exact (K : ℕ) :
    3 ^ K % 8 = if K % 2 = 0 then 1 else 3 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases h : K % 2 = 0
    · have h1 : (K + 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h1 : (K + 1) % 2 = 0 := by omega
      simp [h, h1]

private lemma two_pow_mod_three_exact (S : ℕ) :
    2 ^ S % 3 = if S % 2 = 0 then 1 else 2 := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases h : S % 2 = 0
    · have h1 : (S + 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h1 : (S + 1) % 2 = 0 := by omega
      simp [h, h1]

private lemma two_pow_mod_eight_eq_zero {S : ℕ} (hS : 3 ≤ S) : 2 ^ S % 8 = 0 := by
  have : S = (S - 3) + 3 := by omega
  rw [this, pow_add]
  norm_num

/-- **Pillar 2.1 (`collatz_den_mod_eight_classes`):**
For ALL `K ≥ 1` and `S ≥ 3` with `3^K < 2^S`:
- `K` odd `→ (2^S - 3^K) % 8 = 5`,
- `K` even `→ (2^S - 3^K) % 8 = 7`,
- in particular `(2^S - 3^K) % 8 ∈ {5, 7}` ALWAYS. -/
theorem collatz_den_mod_eight_classes (K S : ℕ) (hS : 3 ≤ S) (hlt : 3 ^ K < 2 ^ S) :
    (K % 2 = 1 → (2 ^ S - 3 ^ K) % 8 = 5) ∧
    (K % 2 = 0 → (2 ^ S - 3 ^ K) % 8 = 7) ∧
    ((2 ^ S - 3 ^ K) % 8 = 5 ∨ (2 ^ S - 3 ^ K) % 8 = 7) := by
  have h8 : 2 ^ S % 8 = 0 := two_pow_mod_eight_eq_zero hS
  have h3 := three_pow_mod_eight_exact K
  have hadd : (2 ^ S - 3 ^ K) + 3 ^ K = 2 ^ S := Nat.sub_add_cancel (Nat.le_of_lt hlt)
  have hmod : ((2 ^ S - 3 ^ K) + 3 ^ K) % 8 = 0 := by rw [hadd]; exact h8
  have hodd : K % 2 = 1 → (2 ^ S - 3 ^ K) % 8 = 5 := by
    intro hk
    have hk0 : ¬ (K % 2 = 0) := by omega
    simp only [hk0, ↓reduceIte] at h3
    omega
  have heven : K % 2 = 0 → (2 ^ S - 3 ^ K) % 8 = 7 := by
    intro hk
    simp only [hk, ↓reduceIte] at h3
    omega
  refine ⟨hodd, heven, ?_⟩
  by_cases hk : K % 2 = 0
  · exact Or.inr (heven hk)
  · exact Or.inl (hodd (by omega))

private lemma sq_mod_eight_mem (m : ℕ) : m ^ 2 % 8 = 0 ∨ m ^ 2 % 8 = 1 ∨ m ^ 2 % 8 = 4 := by
  have h : m ^ 2 % 8 = (m % 8) ^ 2 % 8 := by
    rw [pow_two, pow_two, Nat.mul_mod]
  rw [h]
  have hm : m % 8 < 8 := Nat.mod_lt m (by decide)
  interval_cases (m % 8) <;> decide

/-- **Pillar 2.2 (`collatz_den_never_perfect_square`):**
For ALL `K ≥ 1, S ≥ 1, m : ℕ` with `3^K < 2^S`:
`2^S - 3^K = m^2 ↔ (K = 1 ∧ S = 2 ∧ m = 1)`. -/
theorem collatz_den_never_perfect_square (K S m : ℕ) (hK : 1 ≤ K) (hS : 1 ≤ S)
    (hlt : 3 ^ K < 2 ^ S) :
    2 ^ S - 3 ^ K = m ^ 2 ↔ (K = 1 ∧ S = 2 ∧ m = 1) := by
  constructor
  · intro heq
    by_cases hS3 : 3 ≤ S
    · have h8 := (collatz_den_mod_eight_classes K S hS3 hlt).2.2
      have hsq := sq_mod_eight_mem m
      rw [heq] at h8
      omega
    · interval_cases S
      · -- S = 1: 3^1 ≤ 3^K < 2^1 = 2, impossible
        have : 3 ^ 1 ≤ 3 ^ K := Nat.pow_le_pow_right (by omega) hK
        omega
      · -- S = 2: 3^K < 4 → K = 1, 2^2 - 3^1 = 1 = m^2 → m = 1
        have hK1 : K = 1 := by
          by_contra hne
          have : 3 ^ 2 ≤ 3 ^ K := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        subst hK1
        have hm1 : m ^ 2 = 1 := by omega
        have hm_eq : m = 1 := by nlinarith
        exact ⟨rfl, rfl, hm_eq⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

private lemma dvd_prime_pow_eq_prime_pow {p e a : ℕ} (hp : IsPrime p) (ha : a ∣ p ^ e) :
    ∃ t ≤ e, a = p ^ t := by
  have ha0 : 0 < a := by
    by_contra h0
    have : a = 0 := by omega
    subst this
    rcases ha with ⟨q, hq⟩
    simp only [zero_mul] at hq
    have : 0 < p ^ e := Nat.pow_pos (isPrime_pos hp)
    omega
  obtain ⟨u, hu, hpu⟩ := padicVal_factor hp.1 ha0
  have hu_dvd : u ∣ p ^ e := dvd_trans ⟨p ^ padicVal p a, by rw [mul_comm]; exact hu⟩ ha
  have hcop : Nat.Coprime u (p ^ e) := (hp.coprime_of_not_dvd hpu).symm.pow_right e
  have hu1 : u = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hu_dvd))
  have ha_eq : a = p ^ padicVal p a := by simpa [hu1] using hu
  have hle : padicVal p a ≤ e :=
    (Nat.pow_dvd_pow_iff_le_right hp.1).mp (ha_eq ▸ ha)
  exact ⟨padicVal p a, hle, ha_eq⟩

private lemma odd_pow_mod_eight {p e : ℕ} (hp_odd : p % 2 = 1) (he_odd : e % 2 = 1) :
    p ^ e % 8 = p % 8 := by
  obtain ⟨t, rfl⟩ : ∃ t, e = 2 * t + 1 := ⟨e / 2, by omega⟩
  clear he_odd
  rw [pow_succ, pow_mul, Nat.mul_mod]
  have hp2 : p ^ 2 % 8 = 1 := by
    have h := sq_mod_eight_mem p
    have hodd2 : p ^ 2 % 2 = 1 := by rw [pow_two, Nat.mul_mod, hp_odd]
    omega
  have hpt : (p ^ 2) ^ t % 8 = 1 := by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, Nat.mul_mod, ih, hp2]
  rw [hpt, one_mul, Nat.mod_mod]

private lemma odd_pow_mod_three {p e : ℕ} (hp3 : ¬ (3 ∣ p)) (he_odd : e % 2 = 1) :
    p ^ e % 3 = p % 3 := by
  obtain ⟨t, rfl⟩ : ∃ t, e = 2 * t + 1 := ⟨e / 2, by omega⟩
  clear he_odd
  rw [pow_succ, pow_mul, Nat.mul_mod]
  have hp2 : p ^ 2 % 3 = 1 := by
    have hpm : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rw [pow_two, Nat.mul_mod]
    rcases hpm with h | h <;> simp [h]
  have hpt : (p ^ 2) ^ t % 3 = 1 := by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, Nat.mul_mod, ih, hp2]
  rw [hpt, one_mul, Nat.mod_mod]

private lemma collatz_den_prime_pow_mod_24_eq_7 {p K S e : ℕ}
    (hp : IsPrime p) (hK : 1 ≤ K) (hS3 : 3 ≤ S) (he : 1 ≤ e)
    (he_odd : e % 2 = 1) (hp_odd : p % 2 = 1) (hp_ndvd3 : ¬ (3 ∣ p))
    (hlt : 3 ^ K < 2 ^ S) (heq : 2 ^ S - 3 ^ K = p ^ e)
    (hp24 : p % 24 = 7) :
    K = 2 ∧ S = 4 ∧ p = 7 ∧ e = 1 := by
  have hp8_7 : p % 8 = 7 := by clear heq hlt hp hp_ndvd3 he_odd he hS3 hK; omega
  have hp3_1 : p % 3 = 1 := by clear heq hlt hp hp_ndvd3 he_odd he hS3 hK; omega
  have hpe8 : p ^ e % 8 = 7 := by rw [odd_pow_mod_eight hp_odd he_odd, hp8_7]
  -- K is even (mod 8)
  have hK_even : K % 2 = 0 := by
    by_contra hKodd
    have h5 := (collatz_den_mod_eight_classes K S hS3 hlt).1 (by clear hp24 hp8_7 hp3_1 hpe8 heq; omega)
    rw [heq, hpe8] at h5
    exact (by decide : 7 ≠ 5) h5
  -- S is even (mod 3)
  have hS_even : S % 2 = 0 := by
    have hpe3 : p ^ e % 3 = 1 := by rw [odd_pow_mod_three hp_ndvd3 he_odd, hp3_1]
    have h3K : 3 ^ K % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (Nat.ne_of_gt hK))
    have hadd : (2 ^ S - 3 ^ K) + 3 ^ K = 2 ^ S := Nat.sub_add_cancel (Nat.le_of_lt hlt)
    have h2S3 : 2 ^ S % 3 = 1 := by
      have : 2 ^ S % 3 = ((2 ^ S - 3 ^ K) + 3 ^ K) % 3 := by rw [hadd]
      rw [this, Nat.add_mod, heq, hpe3, h3K]
    have h2m := two_pow_mod_three_exact S
    by_contra hSodd
    simp [hSodd] at h2m
    rw [h2S3] at h2m
    exact (by decide : 1 ≠ 2) h2m
  clear hp24 hp8_7 hp3_1 hpe8 hp_ndvd3 hp_odd he_odd
  set m := K / 2
  set n := S / 2
  have hK2m : K = 2 * m := by clear heq hlt; omega
  have hS2n : S = 2 * n := by clear heq hlt; omega
  have hm1 : 1 ≤ m := by clear heq hlt; omega
  have hn1 : 1 ≤ n := by clear heq hlt; omega
  have h2sq : (2 ^ n) ^ 2 = 2 ^ S := by rw [← pow_mul, mul_comm, ← hS2n]
  have h3sq : (3 ^ m) ^ 2 = 3 ^ K := by rw [← pow_mul, mul_comm, ← hK2m]
  have hlt_mn : 3 ^ m < 2 ^ n := by
    by_contra hge
    have hle : 2 ^ n ≤ 3 ^ m := Nat.le_of_not_lt hge
    have hsq : (2 ^ n) ^ 2 ≤ (3 ^ m) ^ 2 := Nat.pow_le_pow_left hle 2
    rw [h2sq, h3sq] at hsq
    exact Nat.not_lt_of_ge hsq hlt
  have hfac : (2 ^ n - 3 ^ m) * (2 ^ n + 3 ^ m) = p ^ e := by
    have hle_mn : 3 ^ m ≤ 2 ^ n := Nat.le_of_lt hlt_mn
    have hle_KS : 3 ^ K ≤ 2 ^ S := Nat.le_of_lt hlt
    have hZ : (((2 ^ n - 3 ^ m) * (2 ^ n + 3 ^ m) : ℕ) : ℤ) = ((p ^ e : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub hle_mn, Nat.cast_add]
      have h2Z : ((2 ^ n : ℤ) ^ 2) = ((2 ^ S : ℕ) : ℤ) := by exact_mod_cast h2sq
      have h3Z : ((3 ^ m : ℤ) ^ 2) = ((3 ^ K : ℕ) : ℤ) := by exact_mod_cast h3sq
      have heqZ : ((2 ^ S : ℕ) : ℤ) - ((3 ^ K : ℕ) : ℤ) = ((p ^ e : ℕ) : ℤ) := by
        rw [← Nat.cast_sub hle_KS, heq]
      calc (((2 ^ n : ℕ) : ℤ) - ((3 ^ m : ℕ) : ℤ)) * (((2 ^ n : ℕ) : ℤ) + ((3 ^ m : ℕ) : ℤ))
          = ((2 ^ n : ℤ) ^ 2) - ((3 ^ m : ℤ) ^ 2) := by push_cast; ring
        _ = ((2 ^ S : ℕ) : ℤ) - ((3 ^ K : ℕ) : ℤ) := by rw [h2Z, h3Z]
        _ = ((p ^ e : ℕ) : ℤ) := heqZ
    exact Int.ofNat.inj hZ
  -- Both factors divide p^e, so they are p^a and p^b with a + b = e
  obtain ⟨a, _, ha⟩ := dvd_prime_pow_eq_prime_pow hp ⟨2 ^ n + 3 ^ m, hfac.symm⟩
  obtain ⟨b, _, hb⟩ := dvd_prime_pow_eq_prime_pow hp ⟨2 ^ n - 3 ^ m, by rw [mul_comm]; exact hfac.symm⟩
  have ha0 : a = 0 := by
    by_contra ha_ne
    have hpa : p ∣ 2 ^ n - 3 ^ m := by rw [ha]; exact dvd_pow_self p ha_ne
    have hb_ne : b ≠ 0 := by
      intro hb0
      rw [hb0, pow_zero] at hb
      have h3m1 : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by decide)
      have h2n1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
      clear heq hfac ha hpa; omega
    have hpb : p ∣ 2 ^ n + 3 ^ m := by rw [hb]; exact dvd_pow_self p hb_ne
    have hsum : (2 ^ n - 3 ^ m) + (2 ^ n + 3 ^ m) = 2 ^ (n + 1) := by
      have hle_mn : 3 ^ m ≤ 2 ^ n := Nat.le_of_lt hlt_mn
      rw [pow_succ]
      clear heq hfac ha hb hpa hpb; omega
    have hp_2 : p ∣ 2 ^ (n + 1) := by rw [← hsum]; exact Nat.dvd_add hpa hpb
    have hp_ne2 : p ≠ 2 := by
      intro h2; subst h2
      have h2e : 2 ∣ 2 ^ e := dvd_pow_self 2 (Nat.ne_of_gt he)
      have h8 := (collatz_den_mod_eight_classes K S hS3 hlt).2.2
      rw [heq] at h8
      rcases h2e with ⟨q, hq⟩
      clear hfac ha hb hpa hpb hp_2 hsum h2sq h3sq; omega
    have hcop2 : Nat.Coprime p (2 ^ (n + 1)) :=
      (hp.coprime_of_not_dvd (fun h => by
        have hle := Nat.le_of_dvd (by decide : 0 < 2) h
        have := hp.1
        clear hfac ha hb hpa hpb hp_2 hsum h2sq h3sq heq hlt; omega)).pow_right (n + 1)
    have hpe1 := hcop2.eq_one_of_dvd hp_2
    have := hp.1
    clear hfac ha hb hpa hpb hp_2 hsum h2sq h3sq heq hlt; omega
  have hdiff1 : 2 ^ n - 3 ^ m = 1 := by rw [ha, ha0, pow_zero]
  obtain ⟨hm_eq, hn_eq⟩ := (catalan_two_pow_sub_three_pow_eq_one m n hm1 hn1).mp ⟨hdiff1, hlt_mn⟩
  have hK2 : K = 2 := by rw [hK2m, hm_eq]
  have hS4 : S = 4 := by rw [hS2n, hn_eq]
  have hpe7 : p ^ e = 7 := by rw [← heq, hK2, hS4]; norm_num
  have hp_dvd7 : p ∣ 7 := by rw [← hpe7]; exact dvd_pow_self p (Nat.ne_of_gt he)
  have hp7 : p = 7 := by
    rcases isPrime_seven.2 p hp_dvd7 with h | h
    · have := hp.1; clear heq hlt hfac ha hb; omega
    · exact h
  have he1 : e = 1 := by
    rw [hp7] at hpe7
    by_contra hne
    have h2e : 2 ≤ e := by clear heq hlt hfac ha hb hpe7; omega
    have : 7 ^ 2 ≤ 7 ^ e := Nat.pow_le_pow_right (by decide) h2e
    rw [hpe7] at this
    exact (by decide : ¬ (49 ≤ 7)) this
  exact ⟨hK2, hS4, hp7, he1⟩

/-- **Pillar 2.3 (`collatz_den_prime_pow_classification_mod_24`):**
Complete unconditional zero-floor/zero-Baker classification of prime-power Collatz denominators
`2^S - 3^K = p^e` (`K, S, e ≥ 1`, `3^K < 2^S`, `p` prime):
1. `e` MUST be odd (`e % 2 = 1`) for EVERY prime `p` (even exponents impossible).
2. `p ≠ 2` and `p ≠ 3`.
3. `p % 8 ≠ 1` and `p % 8 ≠ 3` (eliminates `p % 24 ∈ {1, 11, 17, 19}`).
4. If `p % 24 = 7`, then UNIQUELY `(K, S, p, e) = (2, 4, 7, 1)` (`2^4 - 3^2 = 7`)!
5. Hence EVERY prime-power Collatz denominator either is the isolated hit `2^4 - 3^2 = 7` or has
   `p % 24 ∈ {5, 13, 23}` with odd `e` (excluding **5 / 8 = 62.5%** of all primes by Dirichlet density!). -/
theorem collatz_den_prime_pow_classification_mod_24 (p K S e : ℕ)
    (hp : IsPrime p) (hK : 1 ≤ K) (hS : 1 ≤ S) (he : 1 ≤ e)
    (hlt : 3 ^ K < 2 ^ S) (heq : 2 ^ S - 3 ^ K = p ^ e) :
    e % 2 = 1 ∧
    p ≠ 2 ∧ p ≠ 3 ∧
    p % 8 ≠ 1 ∧ p % 8 ≠ 3 ∧
    (p % 24 = 7 → K = 2 ∧ S = 4 ∧ p = 7 ∧ e = 1) ∧
    ((p % 24 = 5 ∨ p % 24 = 13 ∨ p % 24 = 23) ∨ (K = 2 ∧ S = 4 ∧ p = 7 ∧ e = 1)) := by
  have hp2 : 2 ≤ p := hp.1
  have hpe_ge : 2 ≤ p ^ e := by
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  -- S ≥ 3 since S = 1 gives 2 < 3 and S = 2 gives 2^2 - 3^1 = 1 < 2
  have hS3 : 3 ≤ S := by
    by_contra hlt3
    interval_cases S
    · have : 3 ^ 1 ≤ 3 ^ K := Nat.pow_le_pow_right (by decide) hK
      omega
    · have hK1 : K = 1 := by
        by_contra hne
        have : 3 ^ 2 ≤ 3 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      subst hK1
      omega
  -- 1. Even exponent e impossible via collatz_den_never_perfect_square
  have he_odd : e % 2 = 1 := by
    by_contra hnot
    have hev : e = 2 * (e / 2) := by clear heq hlt hpe_ge; omega
    have hsq : 2 ^ S - 3 ^ K = (p ^ (e / 2)) ^ 2 := by
      rw [heq, ← pow_mul, mul_comm, ← hev]
    have huniq := (collatz_den_never_perfect_square K S (p ^ (e / 2)) hK hS hlt).mp hsq
    clear heq hlt hsq hev; omega
  -- 2. p ≠ 2 (since 2^S - 3^K is odd) and p ≠ 3 (since 3 ∤ 2^S - 3^K)
  have h8 := (collatz_den_mod_eight_classes K S hS3 hlt).2.2
  have hp_ne2 : p ≠ 2 := by
    intro h2; subst h2
    have h2e : 2 ∣ 2 ^ e := dvd_pow_self 2 (Nat.ne_of_gt he)
    rw [← heq] at h2e
    rcases h2e with ⟨q, hq⟩
    clear he_odd hpe_ge hlt; omega
  have hp_odd : p % 2 = 1 := by
    by_contra hnot
    have h2p : 2 ∣ p := by clear heq hlt h8 hpe_ge he_odd; omega
    rcases hp.2 2 h2p with h | h
    · exact (by decide : 2 ≠ 1) h
    · exact hp_ne2 h.symm
  have hp_ne3 : p ≠ 3 := by
    intro h3; subst h3
    have h3e : 3 ∣ 3 ^ e := dvd_pow_self 3 (Nat.ne_of_gt he)
    have h3K : 3 ∣ 3 ^ K := dvd_pow_self 3 (Nat.ne_of_gt hK)
    have hadd : (2 ^ S - 3 ^ K) + 3 ^ K = 2 ^ S := Nat.sub_add_cancel (Nat.le_of_lt hlt)
    have h3_2S : 3 ∣ 2 ^ S := by
      rw [← hadd, heq]
      exact Nat.dvd_add h3e h3K
    have h2m := two_pow_mod_three_exact S
    have h0 : 2 ^ S % 3 = 0 := Nat.mod_eq_zero_of_dvd h3_2S
    rw [h0] at h2m
    by_cases hS2 : S % 2 = 0 <;> simp [hS2] at h2m
  have hp_ndvd3 : ¬ (3 ∣ p) := by
    intro h3p
    rcases hp.2 3 h3p with h | h
    · exact (by decide : 3 ≠ 1) h
    · exact hp_ne3 h.symm
  -- 3. p % 8 ∈ {5, 7} since p^e % 8 = p % 8
  have hpe8 : p ^ e % 8 = p % 8 := odd_pow_mod_eight hp_odd he_odd
  rw [heq, hpe8] at h8
  have hp8_ne1 : p % 8 ≠ 1 := by clear heq hlt hpe_ge hpe8 hp_ndvd3 hp_odd he_odd; omega
  have hp8_ne3 : p % 8 ≠ 3 := by clear heq hlt hpe_ge hpe8 hp_ndvd3 hp_odd he_odd; omega
  -- 4. p % 24 = 7 forces (K, S, p, e) = (2, 4, 7, 1) via difference of squares + Catalan!
  have h7 : p % 24 = 7 → K = 2 ∧ S = 4 ∧ p = 7 ∧ e = 1 :=
    collatz_den_prime_pow_mod_24_eq_7 hp hK hS3 he he_odd hp_odd hp_ndvd3 hlt heq
  refine ⟨he_odd, hp_ne2, hp_ne3, hp8_ne1, hp8_ne3, h7, ?_⟩
  -- Every prime p with p % 8 ∈ {5, 7} and 3 ∤ p has p % 24 ∈ {5, 7, 13, 23}
  have hmod24 : p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 13 ∨ p % 24 = 23 := by
    have hp3 : p % 3 ≠ 0 := fun h0 => hp_ndvd3 (Nat.dvd_of_mod_eq_zero h0)
    clear heq hlt hpe_ge hpe8 hp_odd he_odd hp8_ne1 hp8_ne3 h7 hp hp_ndvd3 hK hS he hS3 hp2 hp_ne2 hp_ne3
    omega
  rcases hmod24 with h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (h7 h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr h))

/-- **Pillar 2.4 (`no_nontrivial_cycle_den_seven`):**
Exhaustive classification of the unique `p ≡ 7 (mod 24)` prime-power denominator `2^4 - 3^2 = 7`:
among all 6 strictly increasing index pairs `0 ≤ d 0 < d 1 < 4`, `7 * n = bohmNum 2 d` for odd `n`
holds ONLY at the trivial cycle `(n, d 0, d 1) = (1, 0, 2)` (`w = [true, false, true, false]`).
In particular, ZERO nontrivial odd cycles (`n > 1`) have denominator `7` at `(K, S) = (2, 4)`. -/
theorem no_nontrivial_cycle_den_seven (n : ℕ) (d : ℕ → ℕ)
    (hn_odd : n % 2 = 1)
    (hmono : d 0 < d 1) (hlt1 : d 1 < 4) :
    (7 * n = bohmNum 2 d ↔ (n = 1 ∧ d 0 = 0 ∧ d 1 = 2)) ∧
    (1 < n → 7 * n ≠ bohmNum 2 d) := by
  have hsum : bohmNum 2 d = 3 * 2 ^ d 0 + 2 ^ d 1 := by
    simp [bohmNum, Finset.sum_range_succ]
  have hlt0 : d 0 < 4 := by omega
  have hiff : 7 * n = bohmNum 2 d ↔ (n = 1 ∧ d 0 = 0 ∧ d 1 = 2) := by
    rw [hsum]
    constructor
    · intro heq
      interval_cases h0 : d 0 <;> interval_cases h1 : d 1 <;> omega
    · rintro ⟨rfl, h0, h1⟩
      rw [h0, h1]
      norm_num
  refine ⟨hiff, ?_⟩
  intro hgt heq
  have := hiff.mp heq
  omega

/-- **Pillar 2.5 (`no_nontrivial_cycle_square_or_five_eighths_prime_pow_den`):**
Directly on Böhm–Sontacchi cycle equations AND frozen `Collatz.iter`, NO nontrivial odd cycle
(`n > 1`, `n % 2 = 1`) can EVER have denominator `2^S - 3^K` equal to:
1. ANY perfect square `m^2`,
2. ANY prime power `p^e` with even exponent `e ≥ 2`, OR
3. ANY prime power `p^e` for `p ∈ {2, 3}` or ANY of the **5 / 8 (`62.5%`)** prime residue classes
   `p % 24 ∈ {1, 7, 11, 17, 19}` (including `p = 7`!). -/
theorem no_nontrivial_cycle_square_or_five_eighths_prime_pow_den
    (n S K : ℕ) (d : ℕ → ℕ)
    (hn_odd : n % 2 = 1) (hn_gt : 1 < n)
    (hS : 1 ≤ S) (hK : 1 ≤ K)
    (hmono : ∀ i j, i < j → j < K → d i < d j)
    (hlt : ∀ j < K, d j < S)
    (hpow : 3 ^ K < 2 ^ S)
    (hdioph : (2 ^ S - 3 ^ K) * n = bohmNum K d) :
    (∀ m : ℕ, 2 ^ S - 3 ^ K ≠ m ^ 2) ∧
    (∀ p e : ℕ, IsPrime p → 1 ≤ e → e % 2 = 0 → 2 ^ S - 3 ^ K ≠ p ^ e) ∧
    (∀ p e : ℕ, IsPrime p → 1 ≤ e →
      p % 24 ≠ 5 → p % 24 ≠ 13 → p % 24 ≠ 23 → 2 ^ S - 3 ^ K ≠ p ^ e) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Never a perfect square
    intro m hsq
    obtain ⟨hK1, hS2, hm1⟩ := (collatz_den_never_perfect_square K S m hK hS hpow).mp hsq
    have hden1 : 2 ^ S - 3 ^ K = 1 := by rw [hsq, hm1]; norm_num
    exact no_nontrivial_cycle_denominator_one n S K d hn_odd hn_gt hS hK hlt hden1 hpow hdioph
  · -- Never an even prime power
    intro p e hp he he_even hpe
    have hcl := collatz_den_prime_pow_classification_mod_24 p K S e hp hK hS he hpow hpe
    omega
  · -- Never p^e outside {5, 13, 23} mod 24 (kills 5/8 = 62.5% of all primes + p = 2, 3)
    intro p e hp he hp5 hp13 hp23 hpe
    have hcl := collatz_den_prime_pow_classification_mod_24 p K S e hp hK hS he hpow hpe
    rcases hcl.2.2.2.2.2.2 with (h5 | h13 | h23) | ⟨rfl, rfl, rfl, rfl⟩
    · exact hp5 h5
    · exact hp13 h13
    · exact hp23 h23
    · have h7eq : 7 * n = bohmNum 2 d := by
        have h24 : 2 ^ 4 - 3 ^ 2 = 7 := by norm_num
        rwa [h24] at hdioph
      exact (no_nontrivial_cycle_den_seven n d hn_odd (hmono 0 1 (by omega) (by omega))
        (hlt 1 (by omega))).2 hn_gt h7eq

/-- **Pillar 2.5b (`collatz_iter_nontrivial_cycle_den_restrictions`):**
Direct bridge to frozen `Collatz.iter`: every nontrivial odd periodic point (`n > 1`, `n % 2 = 1`,
`∃ t ≥ 1, Collatz.iter t n = n`) admits a Böhm–Sontacchi realization `(S, K, d)` whose denominator
`2^S - 3^K` is never a square, never an even prime power, and never a prime power `p^e` for any
prime `p` with `p % 24 ∉ {5, 13, 23}` (`5 / 8` of all primes excluded unconditionally!). -/
theorem collatz_iter_nontrivial_cycle_den_restrictions (n : ℕ) (hn_odd : n % 2 = 1) (hn_gt : 1 < n)
    (hcyc : ∃ t : ℕ, 1 ≤ t ∧ Collatz.iter t n = n) :
    ∃ (S K : ℕ) (d : ℕ → ℕ),
      1 ≤ S ∧ 1 ≤ K ∧ 3 ^ K < 2 ^ S ∧
      (2 ^ S - 3 ^ K) * n = bohmNum K d ∧
      (∀ m : ℕ, 2 ^ S - 3 ^ K ≠ m ^ 2) ∧
      (∀ p e : ℕ, IsPrime p → 1 ≤ e → e % 2 = 0 → 2 ^ S - 3 ^ K ≠ p ^ e) ∧
      (∀ p e : ℕ, IsPrime p → 1 ≤ e →
        p % 24 ≠ 5 → p % 24 ≠ 13 → p % 24 ≠ 23 → 2 ^ S - 3 ^ K ≠ p ^ e) := by
  obtain ⟨S, K, d, hS, hK, hmono, hlt, hpow, hdioph⟩ := (bohm_sontacchi_equivalence n hn_odd).mp hcyc
  have hrest := no_nontrivial_cycle_square_or_five_eighths_prime_pow_den
    n S K d hn_odd hn_gt hS hK hmono hlt hpow hdioph
  exact ⟨S, K, d, hS, hK, hpow, hdioph, hrest.1, hrest.2.1, hrest.2.2⟩

/-- Compressed `3n + d` map on `ℕ`: `n / 2` if `n` is even, `(3 * n + d) / 2` if `n` is odd. -/
def TPlusD (d n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + d) / 2

/-- `k`-fold iteration of the compressed `3n + d` map. -/
def TPlusD_iter (d : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => TPlusD_iter d k (TPlusD d n)

/-- **Pillar 2.6 (`surviving_mod_24_boundary_witnesses`):**
Sharpness certification of the surviving `3 / 8` prime classes `{5, 13, 23} mod 24`:
every surviving residue class genuinely realizes prime-power denominators `2^S - 3^K = p^e`
(including an odd higher prime power `2^7 - 3^1 = 5^3`) AND primitive compressed `3n + d` cycles! -/
theorem surviving_mod_24_boundary_witnesses :
    (IsPrime 5 ∧ 5 % 24 = 5 ∧ 2 ^ 3 - 3 ^ 1 = 5 ^ 1 ∧ 2 ^ 7 - 3 ^ 1 = 5 ^ 3 ∧
      TPlusD_iter 5 3 1 = 1 ∧ TPlusD_iter 125 7 1 = 1) ∧
    (IsPrime 13 ∧ 13 % 24 = 13 ∧ 2 ^ 4 - 3 ^ 1 = 13 ^ 1 ∧ 2 ^ 8 - 3 ^ 5 = 13 ^ 1 ∧
      TPlusD_iter 13 4 1 = 1 ∧ TPlusD_iter 13 8 211 = 211) ∧
    (IsPrime 23 ∧ 23 % 24 = 23 ∧ 2 ^ 5 - 3 ^ 2 = 23 ^ 1 ∧
      TPlusD_iter 23 5 5 = 5) := by
  refine ⟨⟨isPrime_five, by decide, by decide, by decide, by decide, by decide⟩,
    ⟨isPrime_thirteen, by decide, by decide, by decide, by decide, by decide⟩,
    ⟨isPrime_twentythree, by decide, by decide, by decide⟩⟩

end Collatz.Theory.PadicLinearFormsAndPrimePowerDens

/-! ## Axiom Audit (Every Public Theorem) -/

#print axioms Collatz.Theory.PadicLinearFormsAndPrimePowerDens.one_add_mul_powUnit
#print axioms Collatz.Theory.PadicLinearFormsAndPrimePowerDens.padic_log_isPLocal
#print axioms Collatz.Theory.PadicLinearFormsAndPrimePowerDens.padic_log_congr_modEq
#print axioms Collatz.Theory.PadicLinearFormsAndPrimePowerDens.padic_log_mul_modEq
#print axioms Collatz.Theory.PadicLinearFormsAndPrimePowerDens.padic_log_pow_modEq
#print axioms Collatz.Theory.PadicLinearFormsAndPrimePowerDens.padic_log_valuation_isometry
#print axioms Collatz.Theory.PadicLinearFormsAndPrimePowerDens.padic_val_shifted_linear_form
#print axioms Collatz.Theory.PadicLinearFormsAndPrimePowerDens.padic_val_two_pow_sub_three_pow_linear_form
#print axioms Collatz.Theory.PadicLinearFormsAndPrimePowerDens.padic_hensel_lift_criterion_shifted
#print axioms Collatz.Theory.PadicLinearFormsAndPrimePowerDens.padic_hensel_lift_criterion
#print axioms Collatz.Theory.PadicLinearFormsAndPrimePowerDens.padic_hensel_nonwieferich_congruence
#print axioms Collatz.Theory.PadicLinearFormsAndPrimePowerDens.padic_hensel_concrete_witnesses
#print axioms Collatz.Theory.PadicLinearFormsAndPrimePowerDens.collatz_den_mod_eight_classes
#print axioms Collatz.Theory.PadicLinearFormsAndPrimePowerDens.collatz_den_never_perfect_square
#print axioms Collatz.Theory.PadicLinearFormsAndPrimePowerDens.collatz_den_prime_pow_classification_mod_24
#print axioms Collatz.Theory.PadicLinearFormsAndPrimePowerDens.no_nontrivial_cycle_den_seven
#print axioms Collatz.Theory.PadicLinearFormsAndPrimePowerDens.no_nontrivial_cycle_square_or_five_eighths_prime_pow_den
#print axioms Collatz.Theory.PadicLinearFormsAndPrimePowerDens.collatz_iter_nontrivial_cycle_den_restrictions
#print axioms Collatz.Theory.PadicLinearFormsAndPrimePowerDens.surviving_mod_24_boundary_witnesses
