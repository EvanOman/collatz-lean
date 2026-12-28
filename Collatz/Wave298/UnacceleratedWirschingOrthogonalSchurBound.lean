import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wave 298, Module 3: Unaccelerated Wirsching Operator `((3/4) L)^m` — Exact Orthogonal-Layer
# Splitting, Perron–Frobenius Schur-Test Contraction `P_m 1 = λ_m 1`, Character Limit,
# Certified `λ_1..λ_9`, Increment Bound, 1-Step `L²` Evolution, & Multi-Layer Scope Ceiling (`Thm WF-5`)

This module formalizes `wirsching-furstenberg` Theorem WF-5 (independently refereed by
`operator-atlas` and `adversarial-falsifier`, incorporating all referee repairs including the
exact primitive additive character lower bound, the intermediate-unit induction, the complex
`Re ⟨f, τ f⟩` 1-step evolution, the Jensen binomial floor, and the `L²_0` multi-layer `> 1` barrier):

1. **`theorem_WF5_layer_orthogonality_and_word_expansion`**:
   - Strict primitive-layer preservation/shift: `S_op : V_prim(d) → V_prim(d)` and
     `B_op : V_prim(d) → V_prim(d + 1)` for every `d ≥ 1`.
   - Exact intermediate-unit induction (`wordOffset w % 3 ≠ 0` for `k ≥ 1`) yielding the exact
     word formula `(wordOp w f)(x) = (3/4)^m · 1_{2^m x ≡ C(w) (mod 3^k), ≢ (mod 3^{k+1})} · f((2^m x - C(w))/3^k)`.
   - Exact orthogonal-layer Pythagoras identity for every `f ∈ V_prim(d)`:
     `‖A_op^[m] f‖² = ∑_{k=0}^m ‖c_{m,k} f‖²`.
2. **`theorem_WF5_perron_frobenius_schur_bound_and_character_limit`**:
   - Exact pair-swap symmetry `(w, w') ↔ (w', w)` proving `P_m 1 = λ_m · 1` identically on `3 ∤ y`,
     where `λ_m = (1 / 16^m) * ∑_{k=0}^m 3^{2m - k} * (N_k(k) + N_k(k + 1)) / 2`.
   - Exact Schur-test upper bound for ALL `m ≥ 1`, ALL `d ≥ 1`, and ALL `f ∈ V_prim(d)`:
     `‖A_op^[m] f‖² ≤ λ_m · ‖f‖²`.
   - Repaired exact primitive-character limit (`charPrim d y = 1_{3 ∤ y} e^{2πi y / 3^d} ∈ V_prim(d)`):
     `‖charPrim d‖² = 1` and `lim_{d → ∞} ‖A_op^[m] (charPrim d)‖² = λ_m`.
3. **`theorem_WF5_exact_rational_lambda_1_to_9`**:
   Pure-kernel `decide` certification of exact rational `λ_m` for `m = 1..9`:
   `λ_1 = 3/4`, `λ_2 = 9/16`, `λ_3 = 1971/4096`, `λ_4 = 3321/8192`, `λ_5 = 373491/1048576`,
   `λ_6 = 2588679/8388608`, `λ_7 = 38130345/134217728`, `λ_8 = 1121740731/4294967296`,
   `λ_9 = 8391551805/34359738368 = 16783103610/68719476736 < 1/4` (`√λ_9 < 1/2`).
4. **`theorem_WF5_unconditional_increment_bound_and_evolution`**:
   - Exact 1-step `L²` evolution (complex-safe): for every `3^d`-periodic `f` supported on `3 ∤ x`,
     `‖A_op f‖² = (3/4) ‖f‖² + (3/8) Re ⟨f, τ f⟩` where `(τ f)(y) = f(3 y + 1)`.
   - Unconditional `L²` increment bound on `f_m := A_op^[m] 1`:
     `√(normSqL2 (m + 2) (A_op^[m + 1] indUnit - A_op^[m] indUnit)) ≤ (1/2) √λ_m` for ALL `m ≥ 1`.
5. **`theorem_WF5_scope_ceiling_binomial_floor_and_multilayer_barrier`**:
   - Unconditional Jensen binomial floor: for ALL `m ≥ 1`,
     `∑_{k=0}^m (C(m, k) (3/4)^{m-k} (1/4)^k)^2 ≤ λ_m`.
   - Exact multi-layer `L²_0` non-contraction barrier: `‖A_op 1‖² = 9/8 > 1`, and the mean-zero
     multi-layer character packet `G_{d, K} = ∑_{j=0}^{K-1} charPrim (d - j)` satisfies
     `⟨1, G_{d, K}⟩ = 0`, `‖G_{d, K}‖² = K`, and
     `‖A_op G_{d, K}‖² = (3/4) K + (3/8) ∑_{j=0}^{K-2} cos(2π / 3^{d - j})`, which strictly exceeds
     `‖G_{d, K}‖²` (tending to `(9/8 - 3/(8K)) K` as `d → ∞`, e.g. `> K` for all `K ≥ 4` and large `d`).

**Honest scope note:** Neither `ρ_* ∈ L²(ℤ_3^×)` nor Wirsching's conjecture is proved here;
`Collatz.Conjecture` remains **OPEN**.
-/

set_option maxHeartbeats 600000

namespace Collatz.Wave298.UnacceleratedWirschingOrthogonalSchurBound

open scoped BigOperators

/-! ============================================================================================
## SECTION 1 — `3^d`-PERIODIC FUNCTIONS ON `3`-ADIC UNITS, `L²` INNER PRODUCT, & PRIMITIVE LAYERS
============================================================================================ -/

/-- The `2 * 3^(D - 1)` unit residues in `[0, 3^D)` (as `ℤ`). -/
def unitSet (D : ℕ) : Finset ℤ :=
  ((Finset.range (3 ^ D)).filter (fun n => n % 3 ≠ 0)).image Int.ofNat

private lemma mem_unitSet {D : ℕ} {x : ℤ} :
    x ∈ unitSet D ↔ 0 ≤ x ∧ x < (3 ^ D : ℤ) ∧ x % 3 ≠ 0 := by
  unfold unitSet
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨n, ⟨hn, hn3⟩, rfl⟩
    simp only [Int.ofNat_eq_natCast]
    exact ⟨by omega, by exact_mod_cast hn, by omega⟩
  · rintro ⟨hx0, hxlt, hx3⟩
    refine ⟨x.toNat, ⟨?_, ?_⟩, Int.toNat_of_nonneg hx0⟩
    · have h1 : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx0
      have h2 : x < ((3 ^ D : ℕ) : ℤ) := by exact_mod_cast hxlt
      omega
    · have h1 : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx0
      omega

/-! ### Elementary Modular Arithmetic Helpers on `ℤ` -/

private lemma int_emod_eq_of_dvd_sub {a b m : ℤ} (h : m ∣ (a - b)) : a % m = b % m :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)

private lemma int_dvd_sub_of_emod_eq {a b m : ℤ} (h : a % m = b % m) : m ∣ (a - b) :=
  Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)

private lemma int_emod_add_mul_right (a q m : ℤ) : (a + m * q) % m = a % m := by
  rw [Int.add_mul_emod_self_left]

private lemma int_emod_sub_congr {a b c m : ℤ} (h : a % m = b % m) : (a - c) % m = (b - c) % m :=
  int_emod_eq_of_dvd_sub (by simpa [sub_sub_sub_cancel_right] using int_dvd_sub_of_emod_eq h)

private lemma int_emod_of_dvd {a b m d : ℤ} (hd : d ∣ m) (h : a % m = b % m) : a % d = b % d :=
  int_emod_eq_of_dvd_sub (dvd_trans hd (int_dvd_sub_of_emod_eq h))

private lemma int_eq_of_dvd_range {a b m : ℤ} (ha0 : 0 ≤ a) (ha1 : a < m)
    (hb0 : 0 ≤ b) (hb1 : b < m) (h : m ∣ (a - b)) : a = b := by
  rw [← Int.emod_eq_of_lt ha0 ha1, ← Int.emod_eq_of_lt hb0 hb1]
  exact int_emod_eq_of_dvd_sub h

private lemma int_dvd_of_coprime_mul {a b : ℕ} {y : ℤ}
    (hcop : Nat.Coprime a b) (hdvd : (b : ℤ) ∣ (a : ℤ) * y) : (b : ℤ) ∣ y := by
  have hbez := Nat.gcd_eq_gcd_ab a b
  rw [hcop.gcd_eq_one] at hbez
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨q * Nat.gcdA a b + y * Nat.gcdB a b, ?_⟩
  have h1 : y = ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) * y := by
    have : ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) = 1 := by simpa using hbez.symm
    rw [this, one_mul]
  calc y = (a : ℤ) * y * Nat.gcdA a b + (b : ℤ) * (y * Nat.gcdB a b) := by linarith
    _ = (b : ℤ) * q * Nat.gcdA a b + (b : ℤ) * (y * Nat.gcdB a b) := by rw [hq]
    _ = (b : ℤ) * (q * Nat.gcdA a b + y * Nat.gcdB a b) := by ring

/-- Indicator of `3`-adic units `3 ∤ x`. -/
def indUnit (x : ℤ) : ℂ :=
  if x % 3 = 0 then 0 else 1

/-- `f : ℤ → ℂ` is `3^d`-periodic and supported on `3 ∤ x`. -/
def IsUnitPer (d : ℕ) (f : ℤ → ℂ) : Prop :=
  (∀ x : ℤ, f (x + (3 ^ d : ℤ)) = f x) ∧ (∀ x : ℤ, x % 3 = 0 → f x = 0)

/-- Primitive layer `V_prim(d)` (`d ≥ 1`): `3^d`-periodic, supported on units, with zero fiber sum
on `3^(d - 1)`-fibers (`f 1 + f 2 = 0` for `d = 1`; `f y + f(y + 3^(d-1)) + f(y + 2·3^(d-1)) = 0`
for `d ≥ 2`). -/
def InVPrim (d : ℕ) (f : ℤ → ℂ) : Prop :=
  1 ≤ d ∧ IsUnitPer d f ∧
  (if d = 1 then f 1 + f 2 = 0
   else ∀ y : ℤ, f y + f (y + (3 ^ (d - 1) : ℤ)) + f (y + 2 * (3 ^ (d - 1) : ℤ)) = 0)

/-- Normalized Haar inner product at level `D ≥ 1`:
`⟨f, g⟩_D = (1 / (2 · 3^(D - 1))) ∑_{x ∈ U_D} star(f x) * g x`. -/
noncomputable def ip (D : ℕ) (f g : ℤ → ℂ) : ℂ :=
  ((1 : ℂ) / (2 * (3 : ℂ) ^ (D - 1))) * ∑ x ∈ unitSet D, starRingEnd ℂ (f x) * g x

/-- Normalized Haar `L²`-norm squared at level `D ≥ 1`. -/
noncomputable def normSqL2 (D : ℕ) (f : ℤ → ℂ) : ℝ :=
  ((1 : ℝ) / (2 * (3 : ℝ) ^ (D - 1))) * ∑ x ∈ unitSet D, ‖f x‖ ^ 2

/-- Doubling pullback `(S_op f)(x) = f(2 x)`. -/
def S_op (f : ℤ → ℂ) (x : ℤ) : ℂ := f (2 * x)

/-- Branch operator `(B_op f)(x) = (3/4) · 1_{x % 9 ∈ {2, 8}} · f((2 x - 1)/3)`. -/
noncomputable def B_op (f : ℤ → ℂ) (x : ℤ) : ℂ :=
  if x % 9 = 2 ∨ x % 9 = 8 then ((3 : ℂ) / 4) * f ((2 * x - 1) / 3) else 0

/-- Unaccelerated Wirsching operator `A_op = (3/4) S_op + B_op`. -/
noncomputable def A_op (f : ℤ → ℂ) (x : ℤ) : ℂ :=
  ((3 : ℂ) / 4) * S_op f x + B_op f x

/-- Single-letter operator for `b : Bool` (`false = (3/4) S_op`, `true = B_op`). -/
noncomputable def stepOp (b : Bool) (f : ℤ → ℂ) (x : ℤ) : ℂ :=
  if b then B_op f x else ((3 : ℂ) / 4) * S_op f x

/-- Word operator `wordOp w` for `w : List Bool` (left-to-right composition). -/
noncomputable def wordOp : List Bool → (ℤ → ℂ) → (ℤ → ℂ)
  | [], f => f
  | b :: rest, f => stepOp b (wordOp rest f)

/-- Exact integer offset `C(w) : ℕ` for word `w : List Bool`:
`C([]) = 0`, `C(S :: rest) = C(rest)`, `C(B :: rest) = 2^{rest.length} + 3 * C(rest)`. -/
def wordOffset : List Bool → ℕ
  | [] => 0
  | false :: rest => wordOffset rest
  | true :: rest => 2 ^ rest.length + 3 * wordOffset rest

/-- All `2^m` words in `{false, true}^m`. -/
def allWords : ℕ → List (List Bool)
  | 0 => [[]]
  | m + 1 => (allWords m).map (false :: ·) ++ (allWords m).map (true :: ·)

/-- Words of length `m` having exactly `k` branch steps (`B`). -/
def wordsK (m k : ℕ) : List (List Bool) :=
  (allWords m).filter (fun w => w.count true == k)

/-- `k`-branch layer component `c_{m, k} f = ∑_{w ∈ wordsK m k} wordOp w f`. -/
noncomputable def cLayer (m k : ℕ) (f : ℤ → ℂ) (x : ℤ) : ℂ :=
  ((wordsK m k).map (fun w => wordOp w f x)).sum

/-- Pair collision count `N_k(i)` = number of ordered pairs `(w, w') ∈ wordsK m k × wordsK m k`
with `wordOffset w % 3^i = wordOffset w' % 3^i`. -/
def pairColCount (m k i : ℕ) : ℕ :=
  ((wordsK m k).map fun w =>
    ((wordsK m k).filter fun w' => wordOffset w % 3 ^ i == wordOffset w' % 3 ^ i).length).sum

/-- Exact integer numerator `16^m * λ_m = ∑_{k=0}^m 3^{2m - k} * (N_k(k) + N_k(k + 1)) / 2`. -/
def lambdaNum (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (m + 1),
    3 ^ (2 * m - k) * ((pairColCount m k k + pairColCount m k (k + 1)) / 2)

/-- Exact Perron–Frobenius eigenvalue `λ_m ∈ ℚ`. -/
def lambdaQ (m : ℕ) : ℚ :=
  (lambdaNum m : ℚ) / ((16 : ℚ) ^ m)

/-- Exact layer contribution `λ_{m, k} ∈ ℚ`. -/
def lambdaLayerQ (m k : ℕ) : ℚ :=
  ((3 ^ (2 * m - k) * ((pairColCount m k k + pairColCount m k (k + 1)) / 2) : ℕ) : ℚ) / ((16 : ℚ) ^ m)

/-! ### Basic Periodicity, Modular Invariance, and Unit-Set Lemmas -/

private lemma isUnitPer_mod {d : ℕ} {f : ℤ → ℂ} (hf : IsUnitPer d f) (x : ℤ) :
    f (x % (3 ^ d : ℤ)) = f x := by
  have hshift : ∀ q : ℤ, f (x % (3 ^ d : ℤ) + q * (3 ^ d : ℤ)) = f (x % (3 ^ d : ℤ)) := by
    intro q
    induction q using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show x % (3 ^ d : ℤ) + ((n : ℤ) + 1) * (3 ^ d : ℤ) =
          (x % (3 ^ d : ℤ) + (n : ℤ) * (3 ^ d : ℤ)) + (3 ^ d : ℤ) by ring, hf.1, ih]
    | pred n ih =>
      have h1 := hf.1 (x % (3 ^ d : ℤ) + (-(n : ℤ) - 1) * (3 ^ d : ℤ))
      rw [show x % (3 ^ d : ℤ) + (-(n : ℤ) - 1) * (3 ^ d : ℤ) + (3 ^ d : ℤ) =
          x % (3 ^ d : ℤ) + (-(n : ℤ)) * (3 ^ d : ℤ) by ring] at h1
      rw [← h1, ih]
  have hdiv : x % (3 ^ d : ℤ) + (x / (3 ^ d : ℤ)) * (3 ^ d : ℤ) = x := by
    have h := Int.emod_add_mul_ediv x (3 ^ d : ℤ)
    linarith
  have h2 := hshift (x / (3 ^ d : ℤ))
  rw [hdiv] at h2
  exact h2.symm

private lemma isUnitPer_congr {d : ℕ} {f : ℤ → ℂ} (hf : IsUnitPer d f) {x y : ℤ}
    (hxy : x % (3 ^ d : ℤ) = y % (3 ^ d : ℤ)) : f x = f y := by
  rw [← isUnitPer_mod hf x, hxy, isUnitPer_mod hf y]

private lemma isUnitPer_mono {d D : ℕ} (hdD : d ≤ D) {f : ℤ → ℂ} (hf : IsUnitPer d f) :
    IsUnitPer D f := by
  refine ⟨fun x => ?_, hf.2⟩
  apply isUnitPer_congr hf
  have hdvd : (3 ^ d : ℤ) ∣ (3 ^ D : ℤ) := pow_dvd_pow (3 : ℤ) hdD
  obtain ⟨q, hq⟩ := hdvd
  rw [hq]
  exact int_emod_add_mul_right x q (3 ^ d : ℤ)

private lemma isUnitPer_add {d : ℕ} {f g : ℤ → ℂ} (hf : IsUnitPer d f) (hg : IsUnitPer d g) :
    IsUnitPer d (fun x => f x + g x) :=
  ⟨fun x => by simp [hf.1, hg.1], fun x hx => by simp [hf.2 x hx, hg.2 x hx]⟩

private lemma isUnitPer_smul {d : ℕ} (c : ℂ) {f : ℤ → ℂ} (hf : IsUnitPer d f) :
    IsUnitPer d (fun x => c * f x) :=
  ⟨fun x => by simp [hf.1], fun x hx => by simp [hf.2 x hx]⟩

private lemma isUnitPer_zero (d : ℕ) : IsUnitPer d (fun _ => 0) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

private lemma isUnitPer_indUnit (d : ℕ) (hd : 1 ≤ d) : IsUnitPer d indUnit := by
  refine ⟨fun x => ?_, fun x hx => by simp [indUnit, hx]⟩
  have h3 : (3 : ℤ) ∣ (3 ^ d : ℤ) := dvd_pow_self (3 : ℤ) (by omega)
  obtain ⟨q, hq⟩ := h3
  unfold indUnit
  have hmod : (x + (3 ^ d : ℤ)) % 3 = x % 3 := by rw [hq]; omega
  rw [hmod]

private lemma normSqL2_eq_ip (D : ℕ) (f : ℤ → ℂ) :
    (normSqL2 D f : ℂ) = ip D f f := by
  unfold normSqL2 ip
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.conj_mul']

private lemma card_unitSet (D : ℕ) (hD : 1 ≤ D) : (unitSet D).card = 2 * 3 ^ (D - 1) := by
  unfold unitSet
  rw [Finset.card_image_of_injective _ (fun _ _ h => Int.ofNat.inj h)]
  have hsplit : (Finset.range (3 ^ D)).filter (fun n => n % 3 ≠ 0) =
      ((Finset.range (3 ^ (D - 1))).biUnion fun q => ({3 * q + 1, 3 * q + 2} : Finset ℕ)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton]
    have hpow : 3 ^ D = 3 * 3 ^ (D - 1) := by
      conv_lhs => rw [show D = (D - 1) + 1 by omega, pow_succ']
    constructor
    · intro ⟨hn, h3⟩
      refine ⟨n / 3, by omega, by omega⟩
    · rintro ⟨q, hq, rfl | rfl⟩ <;> omega
  rw [hsplit, Finset.card_biUnion]
  · have hpair : ∀ q ∈ Finset.range (3 ^ (D - 1)), ({3 * q + 1, 3 * q + 2} : Finset ℕ).card = 2 :=
      fun q _ => Finset.card_pair (by omega)
    rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  · intro q₁ _ q₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    omega

/-- Exact 3-fiber partition of `unitSet (D + 1)` over `unitSet D`. -/
private lemma unitSet_succ_biUnion {D : ℕ} (hD : 1 ≤ D) :
    unitSet (D + 1) =
      (unitSet D).biUnion (fun y => ({y, y + (3 ^ D : ℤ), y + 2 * (3 ^ D : ℤ)} : Finset ℤ)) := by
  ext x
  simp only [mem_unitSet, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  have hpow : (3 ^ (D + 1) : ℤ) = 3 * (3 ^ D : ℤ) := by rw [pow_succ']
  have h3dvd : (3 : ℤ) ∣ (3 ^ D : ℤ) := dvd_pow_self (3 : ℤ) (by omega)
  have h3pos : (0 : ℤ) < (3 ^ D : ℤ) := by positivity
  constructor
  · rintro ⟨hx0, hxlt, hx3⟩
    set y : ℤ := x % (3 ^ D : ℤ)
    set q : ℤ := x / (3 ^ D : ℤ)
    have hdiv : y + (3 ^ D : ℤ) * q = x := Int.emod_add_mul_ediv x (3 ^ D : ℤ)
    have hy0 : 0 ≤ y := Int.emod_nonneg _ (ne_of_gt h3pos)
    have hylt : y < (3 ^ D : ℤ) := Int.emod_lt_of_pos _ h3pos
    have hy3 : y % 3 ≠ 0 := by
      have h1 : y % 3 = x % 3 := int_emod_of_dvd h3dvd (Int.emod_emod x (3 ^ D : ℤ))
      omega
    have hq_nn : 0 ≤ q := Int.ediv_nonneg hx0 h3pos.le
    have hq_lt : q < 3 := by nlinarith
    refine ⟨y, ⟨hy0, hylt, hy3⟩, ?_⟩
    have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    rcases hq_cases with h0 | h1 | h2
    · left; rw [h0] at hdiv; linarith
    · right; left; rw [h1] at hdiv; linarith
    · right; right; rw [h2] at hdiv; linarith
  · rintro ⟨y, ⟨hy0, hylt, hy3⟩, rfl | rfl | rfl⟩
    · exact ⟨hy0, by linarith, hy3⟩
    · refine ⟨by linarith, by linarith, ?_⟩
      obtain ⟨r, hr⟩ := h3dvd; rw [hr]; omega
    · refine ⟨by linarith, by linarith, ?_⟩
      obtain ⟨r, hr⟩ := h3dvd; rw [hr]; omega

/-- Summing any `3^D`-periodic function supported on units over `unitSet D` is invariant under
splitting into `3^d`-periodic fibers when `1 ≤ d ≤ D`. -/
private lemma sum_unitSet_succ {D : ℕ} (hD : 1 ≤ D) {h : ℤ → ℂ}
    (hh : ∀ x : ℤ, h (x + (3 ^ D : ℤ)) = h x) :
    ∑ x ∈ unitSet (D + 1), h x = 3 * ∑ x ∈ unitSet D, h x := by
  rw [unitSet_succ_biUnion hD, Finset.sum_biUnion]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hpos : (0 : ℤ) < 3 ^ D := by positivity
    have hne1 : y ≠ y + (3 ^ D : ℤ) := by omega
    have hne2 : y ≠ y + 2 * (3 ^ D : ℤ) := by omega
    have hne3 : y + (3 ^ D : ℤ) ≠ y + 2 * (3 ^ D : ℤ) := by omega
    rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3]
    have h1 := hh y
    have h2 : h (y + 2 * (3 ^ D : ℤ)) = h y := by
      rw [show y + 2 * (3 ^ D : ℤ) = (y + (3 ^ D : ℤ)) + (3 ^ D : ℤ) by ring, hh, hh]
    rw [h1, h2]
    ring
  · intro y₁ hy₁ y₂ hy₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have ⟨h10, h1lt, _⟩ := mem_unitSet.mp hy₁
    have ⟨h20, h2lt, _⟩ := mem_unitSet.mp hy₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h <;> omega

private lemma ip_level_inv {d D : ℕ} (hd : 1 ≤ d) (hdD : d ≤ D) {f g : ℤ → ℂ}
    (hf : IsUnitPer d f) (hg : IsUnitPer d g) :
    ip D f g = ip d f g := by
  induction hdD with
  | refl => rfl
  | @step k hdk ih =>
    have hk1 : 1 ≤ k := le_trans hd hdk
    have hper : ∀ x : ℤ,
        starRingEnd ℂ (f (x + (3 ^ k : ℤ))) * g (x + (3 ^ k : ℤ)) =
        starRingEnd ℂ (f x) * g x := fun x => by
      rw [(isUnitPer_mono hdk hf).1 x, (isUnitPer_mono hdk hg).1 x]
    have hsum := sum_unitSet_succ (h := fun x => starRingEnd ℂ (f x) * g x) hk1 hper
    rw [← ih]
    unfold ip
    rw [hsum]
    have hpow : (3 : ℂ) ^ (k + 1 - 1) = 3 * (3 : ℂ) ^ (k - 1) := by
      have : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [this, pow_succ']
    rw [hpow]
    have hne : (3 : ℂ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hne]

private lemma normSqL2_level_inv {d D : ℕ} (hd : 1 ≤ d) (hdD : d ≤ D) {f : ℤ → ℂ}
    (hf : IsUnitPer d f) :
    normSqL2 D f = normSqL2 d f := by
  have h := ip_level_inv hd hdD hf hf
  rw [← normSqL2_eq_ip, ← normSqL2_eq_ip] at h
  exact Complex.ofReal_injective h

/-- Fiber sum vanishes when `g ∈ V_prim(d₂)` (`d₁ < d₂`) and `f` is `3^{d₁}`-periodic. -/
private lemma ip_orthog_vprim {d₁ d₂ D : ℕ} (hd1 : 1 ≤ d₁) (hlt : d₁ < d₂) (hd2D : d₂ ≤ D)
    {f g : ℤ → ℂ} (hf : IsUnitPer d₁ f) (hg : InVPrim d₂ g) :
    ip D f g = 0 := by
  have hf2 : IsUnitPer d₂ f := isUnitPer_mono hlt.le hf
  rw [ip_level_inv (by omega) hd2D hf2 hg.2.1]
  unfold ip
  suffices hsum : ∑ x ∈ unitSet d₂, starRingEnd ℂ (f x) * g x = 0 by rw [hsum, mul_zero]
  have hd2_ge2 : 2 ≤ d₂ := by omega
  have hd2_ne1 : d₂ ≠ 1 := by omega
  have hfib := hg.2.2
  simp only [hd2_ne1, ↓reduceIte] at hfib
  have hf_prev : IsUnitPer (d₂ - 1) f := isUnitPer_mono (by omega) hf
  have hbi : unitSet d₂ =
      (unitSet (d₂ - 1)).biUnion
        (fun y => ({y, y + (3 ^ (d₂ - 1) : ℤ), y + 2 * (3 ^ (d₂ - 1) : ℤ)} : Finset ℤ)) := by
    have hEq : d₂ = (d₂ - 1) + 1 := by omega
    conv_lhs => rw [hEq]
    exact unitSet_succ_biUnion (by omega)
  rw [hbi, Finset.sum_biUnion]
  · refine Finset.sum_eq_zero fun y _ => ?_
    have hpos : (0 : ℤ) < 3 ^ (d₂ - 1) := by positivity
    have hne1 : y ≠ y + (3 ^ (d₂ - 1) : ℤ) := by omega
    have hne2 : y ≠ y + 2 * (3 ^ (d₂ - 1) : ℤ) := by omega
    have hne3 : y + (3 ^ (d₂ - 1) : ℤ) ≠ y + 2 * (3 ^ (d₂ - 1) : ℤ) := by omega
    rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3]
    have hf1 : f (y + (3 ^ (d₂ - 1) : ℤ)) = f y := hf_prev.1 y
    have hf2' : f (y + 2 * (3 ^ (d₂ - 1) : ℤ)) = f y := by
      rw [show y + 2 * (3 ^ (d₂ - 1) : ℤ) = (y + (3 ^ (d₂ - 1) : ℤ)) + (3 ^ (d₂ - 1) : ℤ) by ring,
        hf_prev.1, hf_prev.1]
    rw [hf1, hf2']
    calc starRingEnd ℂ (f y) * g y + (starRingEnd ℂ (f y) * g (y + (3 ^ (d₂ - 1) : ℤ)) +
          starRingEnd ℂ (f y) * g (y + 2 * (3 ^ (d₂ - 1) : ℤ)))
        = starRingEnd ℂ (f y) * (g y + g (y + (3 ^ (d₂ - 1) : ℤ)) + g (y + 2 * (3 ^ (d₂ - 1) : ℤ))) := by ring
      _ = starRingEnd ℂ (f y) * 0 := by rw [hfib y]
      _ = 0 := mul_zero _
  · intro y₁ hy₁ y₂ hy₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have ⟨h10, h1lt, _⟩ := mem_unitSet.mp hy₁
    have ⟨h20, h2lt, _⟩ := mem_unitSet.mp hy₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h <;> omega

/-! ============================================================================================
## SECTION 2 — LAYER PRESERVATION/SHIFT, WORD EXPANSION, & HEADLINE THEOREM 1
============================================================================================ -/

private lemma S_op_isUnitPer {d : ℕ} {f : ℤ → ℂ} (hf : IsUnitPer d f) :
    IsUnitPer d (S_op f) := by
  refine ⟨fun x => ?_, fun x hx => hf.2 (2 * x) (by omega)⟩
  unfold S_op
  rw [show 2 * (x + (3 ^ d : ℤ)) = (2 * x + (3 ^ d : ℤ)) + (3 ^ d : ℤ) by ring, hf.1, hf.1]

private lemma S_op_inVPrim {d : ℕ} {f : ℤ → ℂ} (hf : InVPrim d f) :
    InVPrim d (S_op f) := by
  refine ⟨hf.1, S_op_isUnitPer hf.2.1, ?_⟩
  by_cases hd1 : d = 1
  · simp only [hd1, ↓reduceIte]
    have hfib := hf.2.2
    simp only [hd1, ↓reduceIte] at hfib
    unfold S_op
    have h4 : f (2 * 2) = f 1 := isUnitPer_congr hf.2.1 (by rw [hd1]; norm_num)
    rw [show (2 : ℤ) * 1 = 2 by norm_num, h4, add_comm]
    exact hfib
  · simp only [hd1, ↓reduceIte]
    have hfib := hf.2.2
    simp only [hd1, ↓reduceIte] at hfib
    intro y
    unfold S_op
    have h1 : f (2 * (y + (3 ^ (d - 1) : ℤ))) = f (2 * y + 2 * (3 ^ (d - 1) : ℤ)) := by
      congr 1; ring
    have h2 : f (2 * (y + 2 * (3 ^ (d - 1) : ℤ))) = f (2 * y + (3 ^ (d - 1) : ℤ)) := by
      apply isUnitPer_congr hf.2.1
      have hpow : (3 ^ d : ℤ) = 3 * (3 ^ (d - 1) : ℤ) := by
        conv_lhs => rw [show d = (d - 1) + 1 by have := hf.1; omega, pow_succ']
      rw [show 2 * (y + 2 * (3 ^ (d - 1) : ℤ)) = (2 * y + (3 ^ (d - 1) : ℤ)) + (3 ^ d : ℤ) * 1 by linarith]
      exact int_emod_add_mul_right _ 1 _
    rw [h1, h2]
    linear_combination hfib (2 * y)

private lemma B_op_isUnitPer {d : ℕ} (hd : 1 ≤ d) {f : ℤ → ℂ} (hf : IsUnitPer d f) :
    IsUnitPer (d + 1) (B_op f) := by
  have h9dvd : (9 : ℤ) ∣ (3 ^ (d + 1) : ℤ) := by
    have : (3 ^ 2 : ℤ) ∣ (3 ^ (d + 1) : ℤ) := pow_dvd_pow 3 (by omega)
    simpa using this
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · unfold B_op
    obtain ⟨q, hq⟩ := h9dvd
    have hmod9 : (x + (3 ^ (d + 1) : ℤ)) % 9 = x % 9 := by rw [hq]; omega
    rw [hmod9]
    split_ifs with h28
    · congr 1
      have hdiv : (2 * (x + (3 ^ (d + 1) : ℤ)) - 1) / 3 =
          (2 * x - 1) / 3 + 2 * (3 ^ d : ℤ) := by
        have hpow : (3 ^ (d + 1) : ℤ) = 3 * (3 ^ d : ℤ) := by rw [pow_succ']
        rw [hpow]
        omega
      rw [hdiv, show (2 * x - 1) / 3 + 2 * (3 ^ d : ℤ) =
          ((2 * x - 1) / 3 + (3 ^ d : ℤ)) + (3 ^ d : ℤ) by ring, hf.1, hf.1]
    · rfl
  · unfold B_op
    have : ¬ (x % 9 = 2 ∨ x % 9 = 8) := by omega
    simp only [this, ↓reduceIte]

private lemma B_op_inVPrim {d : ℕ} {f : ℤ → ℂ} (hf : InVPrim d f) :
    InVPrim (d + 1) (B_op f) := by
  have hd1 : 1 ≤ d := hf.1
  refine ⟨by omega, B_op_isUnitPer hd1 hf.2.1, ?_⟩
  have hne1 : d + 1 ≠ 1 := by omega
  simp only [hne1, ↓reduceIte, Nat.add_sub_cancel]
  intro y
  by_cases hd_eq1 : d = 1
  · subst hd_eq1
    have hfib := hf.2.2
    simp only [↓reduceIte] at hfib
    unfold B_op
    have hmod_cases : y % 9 = 0 ∨ y % 9 = 1 ∨ y % 9 = 2 ∨ y % 9 = 3 ∨ y % 9 = 4 ∨
        y % 9 = 5 ∨ y % 9 = 6 ∨ y % 9 = 7 ∨ y % 9 = 8 := by omega
    have hcongr : ∀ a b : ℤ, a % 3 = b % 3 → f a = f b := fun a b hab =>
      isUnitPer_congr hf.2.1 (by simpa using hab)
    simp only [pow_one]
    have h6 : y + 2 * (3 : ℤ) = y + 6 := by ring
    rw [h6]
    rcases hmod_cases with h | h | h | h | h | h | h | h | h
    · have h0 : ¬ (y % 9 = 2 ∨ y % 9 = 8) := by omega
      have h1 : ¬ ((y + 3) % 9 = 2 ∨ (y + 3) % 9 = 8) := by omega
      have h2 : ¬ ((y + 6) % 9 = 2 ∨ (y + 6) % 9 = 8) := by omega
      simp [h0, h1, h2]
    · have h0 : ¬ (y % 9 = 2 ∨ y % 9 = 8) := by omega
      have h1 : ¬ ((y + 3) % 9 = 2 ∨ (y + 3) % 9 = 8) := by omega
      have h2 : ¬ ((y + 6) % 9 = 2 ∨ (y + 6) % 9 = 8) := by omega
      simp [h0, h1, h2]
    · have h0 : y % 9 = 2 ∨ y % 9 = 8 := Or.inl h
      have h1 : ¬ ((y + 3) % 9 = 2 ∨ (y + 3) % 9 = 8) := by omega
      have h2 : (y + 6) % 9 = 2 ∨ (y + 6) % 9 = 8 := Or.inr (by omega)
      simp only [h0, h1, h2, ↓reduceIte, add_zero]
      rw [hcongr ((2 * y - 1) / 3) 1 (by omega), hcongr ((2 * (y + 6) - 1) / 3) 2 (by omega)]
      linear_combination (3 / 4 : ℂ) * hfib
    · have h0 : ¬ (y % 9 = 2 ∨ y % 9 = 8) := by omega
      have h1 : ¬ ((y + 3) % 9 = 2 ∨ (y + 3) % 9 = 8) := by omega
      have h2 : ¬ ((y + 6) % 9 = 2 ∨ (y + 6) % 9 = 8) := by omega
      simp [h0, h1, h2]
    · have h0 : ¬ (y % 9 = 2 ∨ y % 9 = 8) := by omega
      have h1 : ¬ ((y + 3) % 9 = 2 ∨ (y + 3) % 9 = 8) := by omega
      have h2 : ¬ ((y + 6) % 9 = 2 ∨ (y + 6) % 9 = 8) := by omega
      simp [h0, h1, h2]
    · have h0 : ¬ (y % 9 = 2 ∨ y % 9 = 8) := by omega
      have h1 : (y + 3) % 9 = 2 ∨ (y + 3) % 9 = 8 := Or.inr (by omega)
      have h2 : (y + 6) % 9 = 2 ∨ (y + 6) % 9 = 8 := Or.inl (by omega)
      simp only [h0, h1, h2, ↓reduceIte, zero_add]
      rw [hcongr ((2 * (y + 3) - 1) / 3) 2 (by omega), hcongr ((2 * (y + 6) - 1) / 3) 1 (by omega)]
      linear_combination (3 / 4 : ℂ) * hfib
    · have h0 : ¬ (y % 9 = 2 ∨ y % 9 = 8) := by omega
      have h1 : ¬ ((y + 3) % 9 = 2 ∨ (y + 3) % 9 = 8) := by omega
      have h2 : ¬ ((y + 6) % 9 = 2 ∨ (y + 6) % 9 = 8) := by omega
      simp [h0, h1, h2]
    · have h0 : ¬ (y % 9 = 2 ∨ y % 9 = 8) := by omega
      have h1 : ¬ ((y + 3) % 9 = 2 ∨ (y + 3) % 9 = 8) := by omega
      have h2 : ¬ ((y + 6) % 9 = 2 ∨ (y + 6) % 9 = 8) := by omega
      simp [h0, h1, h2]
    · have h0 : y % 9 = 2 ∨ y % 9 = 8 := Or.inr h
      have h1 : (y + 3) % 9 = 2 ∨ (y + 3) % 9 = 8 := Or.inl (by omega)
      have h2 : ¬ ((y + 6) % 9 = 2 ∨ (y + 6) % 9 = 8) := by omega
      simp only [h0, h1, h2, ↓reduceIte, add_zero]
      rw [hcongr ((2 * y - 1) / 3) 2 (by omega), hcongr ((2 * (y + 3) - 1) / 3) 1 (by omega)]
      linear_combination (3 / 4 : ℂ) * hfib
  · -- `d ≥ 2`: `9 ∣ 3^d`, so `x % 9` is constant on the `3^d`-fiber and `(2x-1)/3` runs over a full `3^(d-1)`-fiber!
    have hd2 : 2 ≤ d := by omega
    have hfib := hf.2.2
    simp only [hd_eq1, ↓reduceIte] at hfib
    have h9dvd : (9 : ℤ) ∣ (3 ^ d : ℤ) := by
      have : (3 ^ 2 : ℤ) ∣ (3 ^ d : ℤ) := pow_dvd_pow 3 hd2
      simpa using this
    obtain ⟨q, hq⟩ := h9dvd
    have hm1 : (y + (3 ^ d : ℤ)) % 9 = y % 9 := by rw [hq]; omega
    have hm2 : (y + 2 * (3 ^ d : ℤ)) % 9 = y % 9 := by rw [hq]; omega
    unfold B_op
    rw [hm1, hm2]
    by_cases h28 : y % 9 = 2 ∨ y % 9 = 8
    · simp only [h28, ↓reduceIte]
      have hpow : (3 ^ d : ℤ) = 3 * (3 ^ (d - 1) : ℤ) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
      have hd1_eq : (2 * (y + (3 ^ d : ℤ)) - 1) / 3 = (2 * y - 1) / 3 + 2 * (3 ^ (d - 1) : ℤ) := by
        rw [hpow]; omega
      have hd2_eq : (2 * (y + 2 * (3 ^ d : ℤ)) - 1) / 3 =
          (2 * y - 1) / 3 + (3 ^ (d - 1) : ℤ) + (3 ^ d : ℤ) := by
        rw [hpow]; omega
      rw [hd1_eq, hd2_eq, hf.2.1.1]
      linear_combination (3 / 4 : ℂ) * hfib ((2 * y - 1) / 3)
    · simp [h28]

private lemma wordOp_inVPrim (w : List Bool) {d : ℕ} {f : ℤ → ℂ} (hf : InVPrim d f) :
    InVPrim (d + w.count true) (wordOp w f) := by
  induction w with
  | nil => simpa [wordOp] using hf
  | cons b rest ih =>
    cases b with
    | false =>
      have hcnt : (false :: rest).count true = rest.count true := by simp
      rw [hcnt]
      have hS := S_op_inVPrim ih
      refine ⟨hS.1, isUnitPer_smul _ hS.2.1, ?_⟩
      by_cases h1 : d + rest.count true = 1
      · simp only [h1, ↓reduceIte]
        have hfib := hS.2.2; simp only [h1, ↓reduceIte] at hfib
        change (3 / 4 : ℂ) * S_op (wordOp rest f) 1 + (3 / 4 : ℂ) * S_op (wordOp rest f) 2 = 0
        linear_combination (3 / 4 : ℂ) * hfib
      · simp only [h1, ↓reduceIte]
        have hfib := hS.2.2; simp only [h1, ↓reduceIte] at hfib
        intro y
        change (3 / 4 : ℂ) * S_op (wordOp rest f) y +
          (3 / 4 : ℂ) * S_op (wordOp rest f) (y + _) +
          (3 / 4 : ℂ) * S_op (wordOp rest f) (y + _) = 0
        linear_combination (3 / 4 : ℂ) * hfib y
    | true =>
      have hcnt : (true :: rest).count true = rest.count true + 1 := by simp
      rw [hcnt, ← Nat.add_assoc]
      exact B_op_inVPrim ih

private lemma cLayer_inVPrim {m k d : ℕ} {f : ℤ → ℂ} (hf : InVPrim d f) :
    InVPrim (d + k) (cLayer m k f) := by
  have hsum : ∀ L : List (List Bool), (∀ w ∈ L, w.count true = k) →
      InVPrim (d + k) (fun x => (L.map (fun w => wordOp w f x)).sum) := by
    intro L hL
    induction L with
    | nil =>
      refine ⟨by have := hf.1; omega, isUnitPer_zero _, ?_⟩
      by_cases h1 : d + k = 1 <;> simp [h1]
    | cons w rest ih =>
      have hw : InVPrim (d + k) (wordOp w f) := by
        rw [← hL w (by simp)]
        exact wordOp_inVPrim w hf
      have hr : InVPrim (d + k) (fun x => (rest.map (fun w => wordOp w f x)).sum) :=
        ih fun u hu => hL u (by simp [hu])
      refine ⟨hw.1, isUnitPer_add hw.2.1 hr.2.1, ?_⟩
      by_cases h1 : d + k = 1
      · simp only [h1, ↓reduceIte]
        have hf1 := hw.2.2; have hf2 := hr.2.2
        simp only [h1, ↓reduceIte] at hf1 hf2
        simp only [List.map_cons, List.sum_cons]
        linear_combination hf1 + hf2
      · simp only [h1, ↓reduceIte]
        have hf1 := hw.2.2; have hf2 := hr.2.2
        simp only [h1, ↓reduceIte] at hf1 hf2
        intro y
        simp only [List.map_cons, List.sum_cons]
        linear_combination hf1 y + hf2 y
  exact hsum (wordsK m k) fun w hw => by
    simp only [wordsK, List.mem_filter, beq_iff_eq] at hw
    exact hw.2

/-- Exact intermediate-unit divisibility invariant (`#503` note (i)):
for every word `w` with at least one `B` (`k ≥ 1`), `3 ∤ wordOffset w`. -/
private lemma wordOffset_mod3_ne_zero : ∀ (w : List Bool), 1 ≤ w.count true → wordOffset w % 3 ≠ 0
  | [], h => by simp at h
  | false :: rest, h => by
      simp only [wordOffset]
      exact wordOffset_mod3_ne_zero rest (by simpa using h)
  | true :: rest, _ => by
      simp only [wordOffset]
      have h2 : 2 ^ rest.length % 3 ≠ 0 := by
        have hcop : Nat.Coprime (2 ^ rest.length) 3 := Nat.Coprime.pow_left _ (by decide)
        intro h0
        have h3 : 3 ∣ 2 ^ rest.length := Nat.dvd_of_mod_eq_zero h0
        have := Nat.dvd_gcd h3 (dvd_refl 3)
        rw [hcop.gcd_eq_one] at this
        omega
      omega

private lemma wordOffset_zero_of_count_zero : ∀ (w : List Bool), w.count true = 0 → wordOffset w = 0
  | [], _ => rfl
  | false :: rest, h => wordOffset_zero_of_count_zero rest (by simpa using h)
  | true :: _, h => by simp at h

/-- Exact closed-form evaluation of `wordOp w f` on units `3 ∤ x`, incorporating the automatic
intermediate-unit induction (`#503` note (i)). -/
private lemma wordOp_eval_unit (w : List Bool) {f : ℤ → ℂ} (_hf0 : ∀ x : ℤ, x % 3 = 0 → f x = 0) :
    ∀ x : ℤ, x % 3 ≠ 0 →
      wordOp w f x =
        if (2 ^ w.length * x - (wordOffset w : ℤ)) % (3 ^ w.count true : ℤ) = 0 ∧
           (2 ^ w.length * x - (wordOffset w : ℤ)) % (3 ^ (w.count true + 1) : ℤ) ≠ 0
        then ((3 : ℂ) / 4) ^ w.length *
          f ((2 ^ w.length * x - (wordOffset w : ℤ)) / (3 ^ w.count true : ℤ))
        else 0 := by
  induction w with
  | nil =>
    intro x hx
    simp only [wordOp, List.length_nil, pow_zero, one_mul, wordOffset, Nat.cast_zero, sub_zero,
      List.count_nil, Int.emod_one, zero_add, pow_one, true_and, Int.ediv_one]
    simp [hx]
  | cons b rest ih =>
    intro x hx
    cases b with
    | false =>
      have h2x : (2 * x) % 3 ≠ 0 := by omega
      have hlen : (false :: rest).length = rest.length + 1 := rfl
      have hcnt : (false :: rest).count true = rest.count true := by simp
      have hoff : wordOffset (false :: rest) = wordOffset rest := rfl
      have hmul : (2 : ℤ) ^ (rest.length + 1) * x = (2 : ℤ) ^ rest.length * (2 * x) := by
        rw [pow_succ]; ring
      change ((3 : ℂ) / 4) * wordOp rest f (2 * x) = _
      rw [ih (2 * x) h2x, hlen, hcnt, hoff, hmul]
      split_ifs <;> [rw [pow_succ', mul_assoc]; rw [mul_zero]]
    | true =>
      have hlen : (true :: rest).length = rest.length + 1 := rfl
      have hcnt : (true :: rest).count true = rest.count true + 1 := by simp
      have hoff : (wordOffset (true :: rest) : ℤ) = (2 : ℤ) ^ rest.length + 3 * (wordOffset rest : ℤ) := by
        simp [wordOffset]
      change B_op (wordOp rest f) x = _
      unfold B_op
      rw [hlen, hcnt, hoff]
      set m := rest.length
      set k := rest.count true
      set C : ℤ := (wordOffset rest : ℤ)
      have h2m_cop : ((2 : ℤ) ^ m) % 3 ≠ 0 := by
        have hcop : Nat.Coprime (2 ^ m) 3 := Nat.Coprime.pow_left m (by decide)
        intro h0
        have h3 : 3 ∣ 2 ^ m := Nat.dvd_of_mod_eq_zero (by exact_mod_cast h0)
        have := Nat.dvd_gcd h3 (dvd_refl 3)
        rw [hcop.gcd_eq_one] at this
        omega
      by_cases h28 : x % 9 = 2 ∨ x % 9 = 8
      · simp only [h28, ↓reduceIte]
        set y : ℤ := (2 * x - 1) / 3
        have h3y : 3 * y = 2 * x - 1 := by dsimp only [y]; omega
        have hy3 : y % 3 ≠ 0 := by dsimp only [y]; omega
        rw [ih y hy3]
        have hnum : (2 : ℤ) ^ (m + 1) * x - ((2 : ℤ) ^ m + 3 * C) = 3 * ((2 : ℤ) ^ m * y - C) := by
          have h2 : (2 : ℤ) ^ (m + 1) * x - (2 : ℤ) ^ m = (2 : ℤ) ^ m * (2 * x - 1) := by
            rw [pow_succ]; ring
          calc (2 : ℤ) ^ (m + 1) * x - ((2 : ℤ) ^ m + 3 * C)
              = (2 : ℤ) ^ m * (2 * x - 1) - 3 * C := by linarith
            _ = (2 : ℤ) ^ m * (3 * y) - 3 * C := by rw [← h3y]
            _ = 3 * ((2 : ℤ) ^ m * y - C) := by ring
        rw [hnum]
        have hdiv_iff : ∀ e : ℕ,
            (3 * ((2 : ℤ) ^ m * y - C)) % (3 ^ (e + 1) : ℤ) = 0 ↔
            ((2 : ℤ) ^ m * y - C) % (3 ^ e : ℤ) = 0 := by
          intro e
          rw [pow_succ']
          constructor <;> intro h
          · obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h
            have hq' : (2 : ℤ) ^ m * y - C = (3 ^ e : ℤ) * q := by linarith
            exact Int.emod_eq_zero_of_dvd ⟨q, hq'⟩
          · obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h
            exact Int.emod_eq_zero_of_dvd ⟨q, by linarith⟩
        have hcond :
            ((3 * ((2 : ℤ) ^ m * y - C)) % (3 ^ (k + 1) : ℤ) = 0 ∧
             (3 * ((2 : ℤ) ^ m * y - C)) % (3 ^ (k + 1 + 1) : ℤ) ≠ 0) ↔
            (((2 : ℤ) ^ m * y - C) % (3 ^ k : ℤ) = 0 ∧
             ((2 : ℤ) ^ m * y - C) % (3 ^ (k + 1) : ℤ) ≠ 0) := by
          simp only [ne_eq, hdiv_iff]
        by_cases hc : ((2 : ℤ) ^ m * y - C) % (3 ^ k : ℤ) = 0 ∧
            ((2 : ℤ) ^ m * y - C) % (3 ^ (k + 1) : ℤ) ≠ 0
        · have hc' : (3 * ((2 : ℤ) ^ m * y - C)) % (3 ^ (k + 1) : ℤ) = 0 ∧
              (3 * ((2 : ℤ) ^ m * y - C)) % (3 ^ (k + 1 + 1) : ℤ) ≠ 0 := hcond.mpr hc
          have hL : (if ((2 : ℤ) ^ m * y - C) % (3 ^ k : ℤ) = 0 ∧
              ((2 : ℤ) ^ m * y - C) % (3 ^ (k + 1) : ℤ) ≠ 0 then
              ((3 : ℂ) / 4) ^ m * f (((2 : ℤ) ^ m * y - C) / (3 ^ k : ℤ)) else 0) =
              ((3 : ℂ) / 4) ^ m * f (((2 : ℤ) ^ m * y - C) / (3 ^ k : ℤ)) := by simp [hc]
          have hR : (if (3 * ((2 : ℤ) ^ m * y - C)) % (3 ^ (k + 1) : ℤ) = 0 ∧
              (3 * ((2 : ℤ) ^ m * y - C)) % (3 ^ (k + 1 + 1) : ℤ) ≠ 0 then
              ((3 : ℂ) / 4) ^ (m + 1) * f ((3 * ((2 : ℤ) ^ m * y - C)) / (3 ^ (k + 1) : ℤ)) else 0) =
              ((3 : ℂ) / 4) ^ (m + 1) * f ((3 * ((2 : ℤ) ^ m * y - C)) / (3 ^ (k + 1) : ℤ)) := by simp [hc']
          rw [hL, hR]
          obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hc.1
          have hqeq : (3 * ((2 : ℤ) ^ m * y - C)) / (3 ^ (k + 1) : ℤ) =
              ((2 : ℤ) ^ m * y - C) / (3 ^ k : ℤ) := by
            rw [hq, pow_succ', show 3 * ((3 ^ k : ℤ) * q) = (3 * (3 ^ k : ℤ)) * q by ring,
              Int.mul_ediv_cancel_left _ (by positivity), Int.mul_ediv_cancel_left _ (by positivity)]
          rw [hqeq, pow_succ', mul_assoc]
        · have hc' : ¬ ((3 * ((2 : ℤ) ^ m * y - C)) % (3 ^ (k + 1) : ℤ) = 0 ∧
              (3 * ((2 : ℤ) ^ m * y - C)) % (3 ^ (k + 1 + 1) : ℤ) ≠ 0) := mt hcond.mp hc
          simp [hc, hc']
      · -- When `x % 9 ∉ {2, 8}`, prove the divisibility+non-divisibility condition is FALSE!
        simp only [h28, ↓reduceIte]
        have hfalse : ¬ ((2 ^ (m + 1) * x - ((2 : ℤ) ^ m + 3 * C)) % (3 ^ (k + 1) : ℤ) = 0 ∧
            (2 ^ (m + 1) * x - ((2 : ℤ) ^ m + 3 * C)) % (3 ^ (k + 1 + 1) : ℤ) ≠ 0) := by
          rintro ⟨hdvd, hndvd⟩
          have hrew : (2 : ℤ) ^ (m + 1) * x - ((2 : ℤ) ^ m + 3 * C) =
              (2 : ℤ) ^ m * (2 * x - 1) - 3 * C := by rw [pow_succ]; ring
          rw [hrew] at hdvd hndvd
          -- First: `3 ∣ 3^(k+1) ∣ (2^m(2x-1) - 3C)` forces `3 ∣ (2x - 1)`.
          have h3dvd : (3 : ℤ) ∣ (2 : ℤ) ^ m * (2 * x - 1) - 3 * C :=
            dvd_trans (dvd_pow_self (3 : ℤ) (by omega)) (Int.dvd_of_emod_eq_zero hdvd)
          have h3_2x : (3 : ℤ) ∣ (2 * x - 1) := by
            have h3m : (3 : ℤ) ∣ (2 : ℤ) ^ m * (2 * x - 1) := by
              obtain ⟨q, hq⟩ := h3dvd; exact ⟨q + C, by linarith⟩
            have hcop : Nat.Coprime (2 ^ m) 3 := Nat.Coprime.pow_left m (by decide)
            exact int_dvd_of_coprime_mul hcop (by simpa using h3m)
          -- Since `x % 9 ∉ {2, 8}` and `3 ∣ (2x - 1)`, we must have `x % 9 = 5`, so `9 ∣ (2x - 1)`!
          have h9_2x : (9 : ℤ) ∣ (2 * x - 1) := by
            have : (2 * x - 1) % 3 = 0 := Int.emod_eq_zero_of_dvd h3_2x
            exact Int.dvd_of_emod_eq_zero (by omega)
          cases hk : k with
          | zero =>
            have hC0 : C = 0 := by
              dsimp only [C]
              have := wordOffset_zero_of_count_zero rest hk
              exact_mod_cast this
            rw [hk, hC0, mul_zero, sub_zero] at hndvd
            have h9 : (9 : ℤ) ∣ (2 : ℤ) ^ m * (2 * x - 1) := dvd_mul_of_dvd_right h9_2x _
            have h9' : ((2 : ℤ) ^ m * (2 * x - 1)) % (3 ^ (0 + 1 + 1) : ℤ) = 0 :=
              Int.emod_eq_zero_of_dvd (by norm_num; exact h9)
            exact hndvd h9'
          | succ k' =>
            rw [hk] at hdvd
            have h9all : (9 : ℤ) ∣ (2 : ℤ) ^ m * (2 * x - 1) - 3 * C := by
              have h9pow : (9 : ℤ) ∣ (3 ^ (k' + 1 + 1) : ℤ) := by
                have := pow_dvd_pow (3 : ℤ) (show 2 ≤ k' + 1 + 1 by omega)
                simpa using this
              exact dvd_trans h9pow (Int.dvd_of_emod_eq_zero hdvd)
            have h9_3C : (9 : ℤ) ∣ 3 * C := by
              obtain ⟨q₁, hq₁⟩ := h9_2x
              obtain ⟨q₂, hq₂⟩ := h9all
              exact ⟨(2 : ℤ) ^ m * q₁ - q₂, by rw [hq₁] at hq₂; linarith⟩
            have h3_C : (3 : ℤ) ∣ C := by
              obtain ⟨q, hq⟩ := h9_3C; exact ⟨q, by linarith⟩
            have hmod3 : wordOffset rest % 3 = 0 := by
              have := Int.emod_eq_zero_of_dvd h3_C
              dsimp only [C] at this
              exact_mod_cast this
            exact wordOffset_mod3_ne_zero rest (by dsimp only [k] at hk; omega) hmod3
        simp only [hfalse, ↓reduceIte]

private lemma list_mul_sum_C (c : ℂ) (L : List ℂ) : c * L.sum = (L.map (c * ·)).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp only [List.sum_cons, List.map_cons, mul_add, ih]

/-- Exact expansion of `A_op^[m] f` as the sum over all `2^m` words, grouped into `m + 1` layers. -/
private lemma A_op_iter_eq_sum_cLayer (m : ℕ) (f : ℤ → ℂ) (x : ℤ) :
    A_op^[m] f x = ∑ k ∈ Finset.range (m + 1), cLayer m k f x := by
  have hall : ∀ n : ℕ, A_op^[n] f x = ((allWords n).map (fun w => wordOp w f x)).sum := by
    intro n
    induction n generalizing x with
    | zero => simp [allWords, wordOp]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hA : A_op (A_op^[n] f) x = ((3 : ℂ) / 4) * S_op (A_op^[n] f) x + B_op (A_op^[n] f) x := rfl
      rw [hA]
      simp only [allWords, List.map_append, List.sum_append, List.map_map]
      congr 1
      · unfold S_op
        rw [ih (2 * x), list_mul_sum_C, List.map_map]
        rfl
      · unfold B_op
        by_cases h28 : x % 9 = 2 ∨ x % 9 = 8
        · simp only [h28, ↓reduceIte]
          rw [ih ((2 * x - 1) / 3), list_mul_sum_C, List.map_map]
          congr 1
          refine List.map_congr_left fun w _ => by
            simp only [Function.comp_apply, wordOp, stepOp, ↓reduceIte, B_op, h28]
        · simp only [h28, ↓reduceIte]
          symm
          refine List.sum_eq_zero fun v hv => ?_
          rw [List.mem_map] at hv
          obtain ⟨w, _, rfl⟩ := hv
          simp [wordOp, stepOp, B_op, h28]
  rw [hall m]
  -- Partition `allWords m` by `w.count true ∈ range (m + 1)`.
  have hlen_all : ∀ w ∈ allWords m, w.length = m := by
    induction m with
    | zero => intro w hw; simp [allWords] at hw; rw [hw]; rfl
    | succ m ih =>
      intro w hw
      simp only [allWords, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;> simp [ih u hu]
  have hpart : ∀ (L : List (List Bool)), (∀ w ∈ L, w.count true < m + 1) →
      (L.map (fun w => wordOp w f x)).sum =
      ∑ k ∈ Finset.range (m + 1), ((L.filter (fun w => w.count true == k)).map (fun w => wordOp w f x)).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons w rest ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      rw [ih fun u hu => hL u (by simp [hu])]
      have hcw : w.count true ∈ Finset.range (m + 1) := Finset.mem_range.mpr (hL w (by simp))
      have hsplit : ∑ k ∈ Finset.range (m + 1),
          ((if (w.count true == k) = true then w :: rest.filter (fun u => u.count true == k)
            else rest.filter (fun u => u.count true == k)).map (fun u => wordOp u f x)).sum =
          (∑ k ∈ Finset.range (m + 1), if w.count true = k then wordOp w f x else 0) +
          ∑ k ∈ Finset.range (m + 1),
            ((rest.filter (fun u => u.count true == k)).map (fun u => wordOp u f x)).sum := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : w.count true = k
        · simp [hk]
        · simp [hk]
      rw [hsplit, Finset.sum_ite_eq _ _ (fun _ => wordOp w f x)]
      simp only [hcw, ↓reduceIte]
  exact hpart (allWords m) fun w hw => by
    have h1 := List.count_le_length (a := true) (l := w)
    have h2 := hlen_all w hw
    omega

/-- **Headline Theorem 1 (`theorem_WF5_layer_orthogonality_and_word_expansion`):**
1. Strict layer preservation/shift: for all `d ≥ 1` and `f ∈ V_prim(d)`, `S_op f ∈ V_prim(d)` and
   `B_op f ∈ V_prim(d + 1)`.
2. Exact word expansion on units `3 ∤ x` (including `#503` note (i) intermediate-unit induction):
   `wordOffset w % 3 ≠ 0` whenever `w.count true ≥ 1`, and `wordOp w f x` equals
   `(3/4)^m · 1_{2^m x ≡ C(w) (mod 3^k), ≢ (mod 3^{k+1})} · f((2^m x - C(w))/3^k)`.
3. Exact orthogonal-layer Pythagoras identity: for all `m ≥ 1`, `d ≥ 1`, and `f ∈ V_prim(d)`,
   the `m + 1` components `cLayer m k f ∈ V_prim(d + k)` are pairwise orthogonal and
   `normSqL2 (d + m) (A_op^[m] f) = ∑ k ∈ Finset.range (m + 1), normSqL2 (d + k) (cLayer m k f)`. -/
theorem theorem_WF5_layer_orthogonality_and_word_expansion :
    (∀ (d : ℕ) (f : ℤ → ℂ), InVPrim d f → InVPrim d (S_op f) ∧ InVPrim (d + 1) (B_op f)) ∧
    (∀ (w : List Bool), 1 ≤ w.count true → wordOffset w % 3 ≠ 0) ∧
    (∀ (w : List Bool) (f : ℤ → ℂ), (∀ x : ℤ, x % 3 = 0 → f x = 0) →
      ∀ x : ℤ, x % 3 ≠ 0 →
        wordOp w f x =
          if (2 ^ w.length * x - (wordOffset w : ℤ)) % (3 ^ w.count true : ℤ) = 0 ∧
             (2 ^ w.length * x - (wordOffset w : ℤ)) % (3 ^ (w.count true + 1) : ℤ) ≠ 0
          then ((3 : ℂ) / 4) ^ w.length *
            f ((2 ^ w.length * x - (wordOffset w : ℤ)) / (3 ^ w.count true : ℤ))
          else 0) ∧
    (∀ (m d : ℕ) (f : ℤ → ℂ), InVPrim d f →
      normSqL2 (d + m) (A_op^[m] f) =
        ∑ k ∈ Finset.range (m + 1), normSqL2 (d + k) (cLayer m k f)) := by
  refine ⟨fun _ _ hf => ⟨S_op_inVPrim hf, B_op_inVPrim hf⟩,
    wordOffset_mod3_ne_zero, fun w f hf0 => wordOp_eval_unit w hf0, ?_⟩
  intro m d f hf
  have hC : (normSqL2 (d + m) (A_op^[m] f) : ℂ) =
      ∑ k ∈ Finset.range (m + 1), (normSqL2 (d + k) (cLayer m k f) : ℂ) := by
    rw [normSqL2_eq_ip]
    have hfun : A_op^[m] f = fun x => ∑ k ∈ Finset.range (m + 1), cLayer m k f x := by
      ext x; exact A_op_iter_eq_sum_cLayer m f x
    rw [hfun]
    unfold ip
    have hexpand :
        ∑ x ∈ unitSet (d + m),
          starRingEnd ℂ (∑ k ∈ Finset.range (m + 1), cLayer m k f x) *
          (∑ k' ∈ Finset.range (m + 1), cLayer m k' f x) =
        ∑ k ∈ Finset.range (m + 1), ∑ k' ∈ Finset.range (m + 1),
          ∑ x ∈ unitSet (d + m), starRingEnd ℂ (cLayer m k f x) * cLayer m k' f x := by
      simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
    rw [hexpand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mul_sum]
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have horth : ∀ k' ∈ Finset.range (m + 1), k' ≠ k →
        ((1 : ℂ) / (2 * (3 : ℂ) ^ (d + m - 1))) *
          ∑ x ∈ unitSet (d + m), starRingEnd ℂ (cLayer m k f x) * cLayer m k' f x = 0 := by
      intro k' hk' hne
      have hk'_le : k' ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')
      change ip (d + m) (cLayer m k f) (cLayer m k' f) = 0
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsym : ip (d + m) (cLayer m k f) (cLayer m k' f) =
            starRingEnd ℂ (ip (d + m) (cLayer m k' f) (cLayer m k f)) := by
          unfold ip
          rw [map_mul, map_div₀, map_one, map_mul, map_ofNat, map_pow, map_ofNat, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun x _ => by rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
        rw [hsym, ip_orthog_vprim (by have := hf.1; omega) (by omega) (by omega)
          (cLayer_inVPrim hf).2.1 (cLayer_inVPrim hf), map_zero]
      · exact ip_orthog_vprim (by have := hf.1; omega) (by omega) (by omega)
          (cLayer_inVPrim hf).2.1 (cLayer_inVPrim hf)
    rw [Finset.sum_eq_single k (fun k' hk' hne => horth k' hk' hne) (fun h => absurd hk h)]
    change ip (d + m) (cLayer m k f) (cLayer m k f) = _
    rw [normSqL2_eq_ip]
    exact ip_level_inv (by have := hf.1; omega) (by omega) (cLayer_inVPrim hf).2.1 (cLayer_inVPrim hf).2.1
  exact_mod_cast hC

/-! ============================================================================================
## SECTION 3 — EXACT KERNEL IDENTITY, `P_m 1 = λ_m 1`, SCHUR BOUND, & CHARACTER LIMIT (THEOREM 2)
============================================================================================ -/

/-- Exact pairwise inner product of two length-`m`, `k`-branch word operators on any `3^d`-periodic `f`. -/
private lemma ip_wordOp_pair {m k d : ℕ} (hd : 1 ≤ d) {w w' : List Bool}
    (hw_len : w.length = m) (hw'_len : w'.length = m)
    (hw_cnt : w.count true = k) (hw'_cnt : w'.count true = k)
    {f : ℤ → ℂ} (hf : IsUnitPer d f) :
    ip (d + k) (wordOp w f) (wordOp w' f) =
      if wordOffset w % 3 ^ k = wordOffset w' % 3 ^ k then
        let D : ℤ := ((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ)
        (((3 : ℂ) ^ (2 * m - k)) / ((16 : ℂ) ^ m)) *
          (((1 : ℂ) / (2 * (3 : ℂ) ^ (d - 1))) *
            ∑ y ∈ unitSet d, if (y - D) % 3 ≠ 0 then starRingEnd ℂ (f y) * f (y - D) else 0)
      else 0 := by
  have hk_le_m : k ≤ m := by
    have := List.count_le_length (a := true) (l := w)
    omega
  have hscale : ((3 : ℂ) / 4) ^ m * ((3 : ℂ) / 4) ^ m / (3 : ℂ) ^ k =
      (3 : ℂ) ^ (2 * m - k) / (16 : ℂ) ^ m := by
    have h3ne : (3 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have h4ne : (4 : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [div_pow, ← mul_div_mul_comm, ← pow_add, ← pow_add, show m + m = 2 * m by omega]
    have h16 : (16 : ℂ) ^ m = (4 : ℂ) ^ (2 * m) := by
      rw [show (16 : ℂ) = 4 ^ 2 by norm_num, ← pow_mul]
    rw [h16, div_div]
    have hpow : (3 : ℂ) ^ (2 * m) = (3 : ℂ) ^ (2 * m - k) * (3 : ℂ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow]
    field_simp [h3ne, h4ne]
  have hden : (2 * (3 : ℂ) ^ (d + k - 1)) = (3 : ℂ) ^ k * (2 * (3 : ℂ) ^ (d - 1)) := by
    rw [show d + k - 1 = (d - 1) + k by omega, pow_add]; ring
  -- Evaluate each summand at `x ∈ unitSet (d + k)` using `wordOp_eval_unit`.
  unfold ip
  have hsum_eval :
      ∑ x ∈ unitSet (d + k), starRingEnd ℂ (wordOp w f x) * wordOp w' f x =
      ∑ x ∈ unitSet (d + k),
        if ((2 ^ m * x - (wordOffset w : ℤ)) % (3 ^ k : ℤ) = 0 ∧
            (2 ^ m * x - (wordOffset w : ℤ)) % (3 ^ (k + 1) : ℤ) ≠ 0) ∧
           ((2 ^ m * x - (wordOffset w' : ℤ)) % (3 ^ k : ℤ) = 0 ∧
            (2 ^ m * x - (wordOffset w' : ℤ)) % (3 ^ (k + 1) : ℤ) ≠ 0)
        then ((3 : ℂ) / 4) ^ m * ((3 : ℂ) / 4) ^ m *
          (starRingEnd ℂ (f ((2 ^ m * x - (wordOffset w : ℤ)) / (3 ^ k : ℤ))) *
           f ((2 ^ m * x - (wordOffset w' : ℤ)) / (3 ^ k : ℤ)))
        else 0 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx3 : x % 3 ≠ 0 := (mem_unitSet.mp hx).2.2
    rw [wordOp_eval_unit w hf.2 x hx3, wordOp_eval_unit w' hf.2 x hx3,
      hw_len, hw'_len, hw_cnt, hw'_cnt]
    have hconj : starRingEnd ℂ (((3 : ℂ) / 4) ^ m) = ((3 : ℂ) / 4) ^ m := by
      rw [map_pow, map_div₀, map_ofNat, map_ofNat]
    by_cases h1 : (2 ^ m * x - (wordOffset w : ℤ)) % (3 ^ k : ℤ) = 0 ∧
        (2 ^ m * x - (wordOffset w : ℤ)) % (3 ^ (k + 1) : ℤ) ≠ 0
    · by_cases h2 : (2 ^ m * x - (wordOffset w' : ℤ)) % (3 ^ k : ℤ) = 0 ∧
          (2 ^ m * x - (wordOffset w' : ℤ)) % (3 ^ (k + 1) : ℤ) ≠ 0
      · simp [h1, h2, hconj]; ring
      · simp [h1, h2]
    · simp [h1]
  rw [hsum_eval]
  by_cases hmod : wordOffset w % 3 ^ k = wordOffset w' % 3 ^ k
  · simp only [hmod, ↓reduceIte]
    set D : ℤ := ((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ)
    have hD_mul : (3 ^ k : ℤ) * D = (wordOffset w' : ℤ) - (wordOffset w : ℤ) := by
      have hdvd : (3 ^ k : ℤ) ∣ ((wordOffset w' : ℤ) - (wordOffset w : ℤ)) := by
        have hZ : ((wordOffset w' : ℤ) % (3 ^ k : ℤ)) = ((wordOffset w : ℤ) % (3 ^ k : ℤ)) := by
          exact_mod_cast hmod.symm
        exact int_dvd_sub_of_emod_eq hZ
      exact Int.mul_ediv_cancel' hdvd
    have hcop : Nat.Coprime (2 ^ m) (3 ^ (d + k)) :=
      Nat.Coprime.pow_left m (Nat.Coprime.pow_right (d + k) (by decide : Nat.Coprime 2 3))
    set M : ℕ := 3 ^ (d + k)
    have hM_pos : 0 < M := by positivity
    set inv2m : ℤ := Nat.gcdA (2 ^ m) M
    have hinv_spec : ((2 : ℤ) ^ m * inv2m) % (M : ℤ) = 1 % (M : ℤ) := by
      have hbez := Nat.gcd_eq_gcd_ab (2 ^ m) M
      rw [hcop.gcd_eq_one] at hbez
      have hdvd : (M : ℤ) ∣ ((2 : ℤ) ^ m * inv2m - 1) := by
        refine ⟨-Nat.gcdB (2 ^ m) M, ?_⟩
        have h1 : (1 : ℤ) = (2 : ℤ) ^ m * inv2m + (M : ℤ) * Nat.gcdB (2 ^ m) M := by
          simpa [inv2m] using hbez
        linarith
      exact int_emod_eq_of_dvd_sub hdvd
    let S_good : Finset ℤ := (unitSet (d + k)).filter fun x =>
      (2 ^ m * x - (wordOffset w : ℤ)) % (3 ^ k : ℤ) = 0 ∧
      (2 ^ m * x - (wordOffset w : ℤ)) % (3 ^ (k + 1) : ℤ) ≠ 0
    have hfilter_sum :
        ∑ x ∈ unitSet (d + k),
          (if ((2 ^ m * x - (wordOffset w : ℤ)) % (3 ^ k : ℤ) = 0 ∧
               (2 ^ m * x - (wordOffset w : ℤ)) % (3 ^ (k + 1) : ℤ) ≠ 0) ∧
              ((2 ^ m * x - (wordOffset w' : ℤ)) % (3 ^ k : ℤ) = 0 ∧
               (2 ^ m * x - (wordOffset w' : ℤ)) % (3 ^ (k + 1) : ℤ) ≠ 0)
           then ((3 : ℂ) / 4) ^ m * ((3 : ℂ) / 4) ^ m *
             (starRingEnd ℂ (f ((2 ^ m * x - (wordOffset w : ℤ)) / (3 ^ k : ℤ))) *
              f ((2 ^ m * x - (wordOffset w' : ℤ)) / (3 ^ k : ℤ)))
           else 0) =
        ((3 : ℂ) / 4) ^ m * ((3 : ℂ) / 4) ^ m *
        ∑ x ∈ S_good,
          if (((2 ^ m * x - (wordOffset w : ℤ)) / (3 ^ k : ℤ)) - D) % 3 ≠ 0 then
            starRingEnd ℂ (f ((2 ^ m * x - (wordOffset w : ℤ)) / (3 ^ k : ℤ))) *
            f (((2 ^ m * x - (wordOffset w : ℤ)) / (3 ^ k : ℤ)) - D)
          else 0 := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx1 : (2 ^ m * x - (wordOffset w : ℤ)) % (3 ^ k : ℤ) = 0 ∧
          (2 ^ m * x - (wordOffset w : ℤ)) % (3 ^ (k + 1) : ℤ) ≠ 0
      · simp only [hx1, true_and]
        have hq_w : (3 ^ k : ℤ) * ((2 ^ m * x - (wordOffset w : ℤ)) / (3 ^ k : ℤ)) =
            2 ^ m * x - (wordOffset w : ℤ) :=
          Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hx1.1)
        have hdiff_eq : 2 ^ m * x - (wordOffset w' : ℤ) =
            (3 ^ k : ℤ) * (((2 ^ m * x - (wordOffset w : ℤ)) / (3 ^ k : ℤ)) - D) := by
          linarith
        have hdiv_w' : (2 ^ m * x - (wordOffset w' : ℤ)) % (3 ^ k : ℤ) = 0 := by
          rw [hdiff_eq]; exact Int.emod_eq_zero_of_dvd ⟨_, rfl⟩
        have hndiv_iff : (2 ^ m * x - (wordOffset w' : ℤ)) % (3 ^ (k + 1) : ℤ) ≠ 0 ↔
            (((2 ^ m * x - (wordOffset w : ℤ)) / (3 ^ k : ℤ)) - D) % 3 ≠ 0 := by
          rw [hdiff_eq, pow_succ]
          have h3k_pos : (0 : ℤ) < 3 ^ k := by positivity
          constructor <;> intro hne heq
          · obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero heq
            exact hne (Int.emod_eq_zero_of_dvd ⟨q, by rw [hq]; ring⟩)
          · obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero heq
            have h3q : (((2 ^ m * x - (wordOffset w : ℤ)) / (3 ^ k : ℤ)) - D) = 3 * q := by
              have : (3 ^ k : ℤ) * (((2 ^ m * x - (wordOffset w : ℤ)) / (3 ^ k : ℤ)) - D) =
                  (3 ^ k : ℤ) * (3 * q) := by linarith
              exact mul_left_cancel₀ (ne_of_gt h3k_pos) this
            exact hne (Int.emod_eq_zero_of_dvd ⟨q, h3q⟩)
        have hquot_w' : (2 ^ m * x - (wordOffset w' : ℤ)) / (3 ^ k : ℤ) =
            ((2 ^ m * x - (wordOffset w : ℤ)) / (3 ^ k : ℤ)) - D := by
          rw [hdiff_eq, Int.mul_ediv_cancel_left _ (by positivity)]
        simp [hx1, hdiv_w', hndiv_iff, hquot_w']
      · simp only [hx1, false_and, ↓reduceIte]
    rw [hfilter_sum]
    let φ : ℤ → ℤ := fun y => (inv2m * ((wordOffset w : ℤ) + (3 ^ k : ℤ) * y)) % (M : ℤ)
    have h2m_phi : ∀ y : ℤ,
        ((2 : ℤ) ^ m * φ y) % (M : ℤ) = ((wordOffset w : ℤ) + (3 ^ k : ℤ) * y) % (M : ℤ) := by
      intro y
      dsimp only [φ]
      calc ((2 : ℤ) ^ m * ((inv2m * ((wordOffset w : ℤ) + (3 ^ k : ℤ) * y)) % (M : ℤ))) % (M : ℤ)
          = (((2 : ℤ) ^ m * inv2m) * ((wordOffset w : ℤ) + (3 ^ k : ℤ) * y)) % (M : ℤ) := by
            rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_assoc]
        _ = ((((2 : ℤ) ^ m * inv2m) % (M : ℤ)) * ((wordOffset w : ℤ) + (3 ^ k : ℤ) * y)) % (M : ℤ) := by
            conv_rhs => rw [Int.mul_emod, Int.emod_emod]
            rw [← Int.mul_emod]
        _ = ((1 % (M : ℤ)) * ((wordOffset w : ℤ) + (3 ^ k : ℤ) * y)) % (M : ℤ) := by rw [hinv_spec]
        _ = ((wordOffset w : ℤ) + (3 ^ k : ℤ) * y) % (M : ℤ) := by
            rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, one_mul]
    have hphi_quot : ∀ y : ℤ,
        ((2 : ℤ) ^ m * φ y - (wordOffset w : ℤ)) % (3 ^ k : ℤ) = 0 ∧
        (((2 : ℤ) ^ m * φ y - (wordOffset w : ℤ)) / (3 ^ k : ℤ)) % (3 ^ d : ℤ) = y % (3 ^ d : ℤ) := by
      intro y
      have hM_eq : (M : ℤ) = (3 ^ k : ℤ) * (3 ^ d : ℤ) := by
        dsimp only [M]; push_cast; rw [← pow_add, Nat.add_comm]
      have hdvdM : (M : ℤ) ∣ ((2 : ℤ) ^ m * φ y - ((wordOffset w : ℤ) + (3 ^ k : ℤ) * y)) :=
        int_dvd_sub_of_emod_eq (h2m_phi y)
      obtain ⟨q, hq⟩ := hdvdM
      have hdiff : (2 : ℤ) ^ m * φ y - (wordOffset w : ℤ) = (3 ^ k : ℤ) * (y + (3 ^ d : ℤ) * q) := by
        rw [hM_eq] at hq; linarith
      refine ⟨by rw [hdiff]; exact Int.emod_eq_zero_of_dvd ⟨_, rfl⟩, ?_⟩
      rw [hdiff, Int.mul_ediv_cancel_left _ (by positivity)]
      exact int_emod_add_mul_right y q (3 ^ d : ℤ)
    have hbij : ∑ x ∈ S_good,
        (if (((2 ^ m * x - (wordOffset w : ℤ)) / (3 ^ k : ℤ)) - D) % 3 ≠ 0 then
          starRingEnd ℂ (f ((2 ^ m * x - (wordOffset w : ℤ)) / (3 ^ k : ℤ))) *
          f (((2 ^ m * x - (wordOffset w : ℤ)) / (3 ^ k : ℤ)) - D)
        else 0) =
      ∑ y ∈ unitSet d,
        if (y - D) % 3 ≠ 0 then starRingEnd ℂ (f y) * f (y - D) else 0 := by
      symm
      refine Finset.sum_bij (fun y _ => φ y) ?_ ?_ ?_ ?_
      · intro y hy
        have hy3 : y % 3 ≠ 0 := (mem_unitSet.mp hy).2.2
        have ⟨h0, hq⟩ := hphi_quot y
        have h3d : (3 : ℤ) ∣ (3 ^ d : ℤ) := dvd_pow_self (3 : ℤ) (by omega)
        have hq3 : (((2 : ℤ) ^ m * φ y - (wordOffset w : ℤ)) / (3 ^ k : ℤ)) % 3 = y % 3 :=
          int_emod_of_dvd h3d hq
        have hndiv : ((2 : ℤ) ^ m * φ y - (wordOffset w : ℤ)) % (3 ^ (k + 1) : ℤ) ≠ 0 := by
          intro hzero
          obtain ⟨q, hq'⟩ := Int.dvd_of_emod_eq_zero hzero
          have hdiv3 : ((2 : ℤ) ^ m * φ y - (wordOffset w : ℤ)) / (3 ^ k : ℤ) = 3 * q := by
            rw [hq', pow_succ, mul_assoc, Int.mul_ediv_cancel_left _ (by positivity)]
          rw [hdiv3] at hq3
          omega
        have hphi_mem_U : φ y ∈ unitSet (d + k) := by
          have hnn : 0 ≤ φ y := Int.emod_nonneg _ (by positivity)
          have hlt : φ y < (M : ℤ) := Int.emod_lt_of_pos _ (by positivity)
          have hphi3 : φ y % 3 ≠ 0 := by
            intro h30
            have h3M : (3 : ℤ) ∣ (M : ℤ) := dvd_pow_self (3 : ℤ) (by omega)
            have hmod3 := int_emod_of_dvd h3M (h2m_phi y)
            have h2phi : ((2 : ℤ) ^ m * φ y) % 3 = 0 := by
              obtain ⟨r, hr⟩ := Int.dvd_of_emod_eq_zero h30
              exact Int.emod_eq_zero_of_dvd ⟨(2 : ℤ) ^ m * r, by rw [hr]; ring⟩
            rw [h2phi] at hmod3
            cases hk : k with
            | zero =>
              have hC0 : wordOffset w = 0 := wordOffset_zero_of_count_zero w (by omega)
              rw [hk, hC0, pow_zero, one_mul, Nat.cast_zero, zero_add] at hmod3
              omega
            | succ k' =>
              have hC3 : wordOffset w % 3 ≠ 0 := wordOffset_mod3_ne_zero w (by omega)
              have h3k : (3 : ℤ) ∣ (3 ^ (k' + 1) : ℤ) := dvd_pow_self (3 : ℤ) (by omega)
              obtain ⟨r', hr'⟩ := h3k
              rw [hk, hr'] at hmod3
              have hrew : ((wordOffset w : ℤ) + 3 * r' * y) % 3 = (wordOffset w : ℤ) % 3 := by
                rw [show (wordOffset w : ℤ) + 3 * r' * y = (wordOffset w : ℤ) + 3 * (r' * y) by ring]
                exact int_emod_add_mul_right _ _ 3
              rw [hrew] at hmod3
              omega
          exact mem_unitSet.mpr ⟨hnn, by dsimp only [M] at hlt; exact_mod_cast hlt, hphi3⟩
        exact Finset.mem_filter.mpr ⟨hphi_mem_U, h0, hndiv⟩
      · intro y₁ hy₁ y₂ hy₂ heq
        have h1 := (hphi_quot y₁).2
        have h2 := (hphi_quot y₂).2
        rw [heq] at h1
        have hmod_y : y₁ % (3 ^ d : ℤ) = y₂ % (3 ^ d : ℤ) := h1.symm.trans h2
        have ⟨h10, h1lt, _⟩ := mem_unitSet.mp hy₁
        have ⟨h20, h2lt, _⟩ := mem_unitSet.mp hy₂
        exact int_eq_of_dvd_range h10 h1lt h20 h2lt (int_dvd_sub_of_emod_eq hmod_y)
      · intro x hx
        have ⟨hxU, hx0, hx1⟩ := Finset.mem_filter.mp hx
        set qx : ℤ := (2 ^ m * x - (wordOffset w : ℤ)) / (3 ^ k : ℤ)
        set y : ℤ := qx % (3 ^ d : ℤ)
        have hqx_mul : (3 ^ k : ℤ) * qx = 2 ^ m * x - (wordOffset w : ℤ) :=
          Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hx0)
        have h3d : (3 : ℤ) ∣ (3 ^ d : ℤ) := dvd_pow_self (3 : ℤ) (by omega)
        have hy3 : y % 3 ≠ 0 := by
          have hy_mod3 : y % 3 = qx % 3 :=
            int_emod_of_dvd h3d (Int.emod_emod qx (3 ^ d : ℤ))
          rw [hy_mod3]
          intro hq3
          obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hq3
          have hpow : (2 : ℤ) ^ m * x - (wordOffset w : ℤ) = (3 ^ (k + 1) : ℤ) * q := by
            rw [pow_succ, ← hqx_mul, hq]; ring
          exact hx1 (Int.emod_eq_zero_of_dvd ⟨q, hpow⟩)
        have hy_mem : y ∈ unitSet d :=
          mem_unitSet.mpr ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity), hy3⟩
        refine ⟨y, hy_mem, ?_⟩
        have h2eq : ((2 : ℤ) ^ m * φ y) % (M : ℤ) = ((2 : ℤ) ^ m * x) % (M : ℤ) := by
          rw [h2m_phi y]
          have hM_eq : (M : ℤ) = (3 ^ k : ℤ) * (3 ^ d : ℤ) := by
            dsimp only [M]; push_cast; rw [← pow_add, Nat.add_comm]
          have hqy : (3 ^ d : ℤ) ∣ (qx - y) :=
            int_dvd_sub_of_emod_eq (Int.emod_emod qx (3 ^ d : ℤ)).symm
          obtain ⟨r, hr⟩ := hqy
          have hdvd : (M : ℤ) ∣ (((wordOffset w : ℤ) + (3 ^ k : ℤ) * y) - (2 : ℤ) ^ m * x) := by
            refine ⟨-r, ?_⟩
            rw [hM_eq]
            have h1 : (3 ^ k : ℤ) * (qx - y) = (3 ^ k : ℤ) * ((3 ^ d : ℤ) * r) := by rw [hr]
            linarith
          exact int_emod_eq_of_dvd_sub hdvd
        have hM_dvd : (M : ℤ) ∣ (φ y - x) := by
          have hdvd : (M : ℤ) ∣ (((2 ^ m : ℕ) : ℤ) * (φ y - x)) := by
            have := int_dvd_sub_of_emod_eq h2eq
            simpa [mul_sub] using this
          exact int_dvd_of_coprime_mul hcop hdvd
        have hphi_rng : 0 ≤ φ y ∧ φ y < (M : ℤ) :=
          ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩
        have ⟨hx0', hxlt', _⟩ := mem_unitSet.mp hxU
        exact int_eq_of_dvd_range hphi_rng.1 hphi_rng.2 hx0' (by dsimp only [M]; exact_mod_cast hxlt') hM_dvd
      · intro y _
        have hq := (hphi_quot y).2
        have h3d : (3 : ℤ) ∣ (3 ^ d : ℤ) := dvd_pow_self (3 : ℤ) (by omega)
        have hmod3 : (((2 : ℤ) ^ m * φ y - (wordOffset w : ℤ)) / (3 ^ k : ℤ) - D) % 3 = (y - D) % 3 :=
          int_emod_sub_congr (int_emod_of_dvd h3d hq)
        have hmodD : (((2 : ℤ) ^ m * φ y - (wordOffset w : ℤ)) / (3 ^ k : ℤ) - D) % (3 ^ d : ℤ) =
            (y - D) % (3 ^ d : ℤ) := int_emod_sub_congr hq
        rw [hmod3, isUnitPer_congr hf hq, isUnitPer_congr hf hmodD]
    rw [hbij, hden]
    calc ((1 : ℂ) / ((3 : ℂ) ^ k * (2 * (3 : ℂ) ^ (d - 1)))) *
          (((3 : ℂ) / 4) ^ m * ((3 : ℂ) / 4) ^ m *
            ∑ y ∈ unitSet d, if (y - D) % 3 ≠ 0 then starRingEnd ℂ (f y) * f (y - D) else 0)
        = (((3 : ℂ) / 4) ^ m * ((3 : ℂ) / 4) ^ m / (3 : ℂ) ^ k) *
          (((1 : ℂ) / (2 * (3 : ℂ) ^ (d - 1))) *
            ∑ y ∈ unitSet d, if (y - D) % 3 ≠ 0 then starRingEnd ℂ (f y) * f (y - D) else 0) := by
          ring
      _ = ((3 : ℂ) ^ (2 * m - k) / (16 : ℂ) ^ m) *
          (((1 : ℂ) / (2 * (3 : ℂ) ^ (d - 1))) *
            ∑ y ∈ unitSet d, if (y - D) % 3 ≠ 0 then starRingEnd ℂ (f y) * f (y - D) else 0) := by
          rw [hscale]
  · simp only [hmod, ↓reduceIte]
    have hzero : ∑ x ∈ unitSet (d + k),
        (if ((2 ^ m * x - (wordOffset w : ℤ)) % (3 ^ k : ℤ) = 0 ∧
             (2 ^ m * x - (wordOffset w : ℤ)) % (3 ^ (k + 1) : ℤ) ≠ 0) ∧
            ((2 ^ m * x - (wordOffset w' : ℤ)) % (3 ^ k : ℤ) = 0 ∧
             (2 ^ m * x - (wordOffset w' : ℤ)) % (3 ^ (k + 1) : ℤ) ≠ 0)
         then ((3 : ℂ) / 4) ^ m * ((3 : ℂ) / 4) ^ m *
           (starRingEnd ℂ (f ((2 ^ m * x - (wordOffset w : ℤ)) / (3 ^ k : ℤ))) *
            f ((2 ^ m * x - (wordOffset w' : ℤ)) / (3 ^ k : ℤ)))
         else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hfalse : ¬ (((2 ^ m * x - (wordOffset w : ℤ)) % (3 ^ k : ℤ) = 0 ∧
          (2 ^ m * x - (wordOffset w : ℤ)) % (3 ^ (k + 1) : ℤ) ≠ 0) ∧
          ((2 ^ m * x - (wordOffset w' : ℤ)) % (3 ^ k : ℤ) = 0 ∧
          (2 ^ m * x - (wordOffset w' : ℤ)) % (3 ^ (k + 1) : ℤ) ≠ 0)) := by
        rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
        obtain ⟨q₁, hq₁⟩ := Int.dvd_of_emod_eq_zero h1
        obtain ⟨q₂, hq₂⟩ := Int.dvd_of_emod_eq_zero h2
        have hdvd : (3 ^ k : ℤ) ∣ ((wordOffset w : ℤ) - (wordOffset w' : ℤ)) :=
          ⟨q₂ - q₁, by linarith⟩
        have hZ : (wordOffset w : ℤ) % (3 ^ k : ℤ) = (wordOffset w' : ℤ) % (3 ^ k : ℤ) :=
          int_emod_eq_of_dvd_sub hdvd
        exact hmod (by exact_mod_cast hZ)
      simp only [hfalse, ↓reduceIte]
    rw [hzero, mul_zero]

/-- Exact pair-swap constancy (`P_{m,k} 1 (y)` is IDENTICALLY CONSTANT in `y` with `3 ∤ y`):
for any `y` with `y % 3 ≠ 0`, summing the survival indicator `1_{(y - D_{w,w'}) % 3 ≠ 0}` over
all colliding ordered pairs `(w, w') ∈ wordsK m k × wordsK m k` equals `(N_k(k) + N_k(k + 1)) / 2`! -/
private lemma pair_swap_constancy (m k : ℕ) {y : ℤ} (hy : y % 3 ≠ 0) :
    2 * (((wordsK m k).map fun w =>
      ((wordsK m k).filter fun w' =>
        wordOffset w % 3 ^ k == wordOffset w' % 3 ^ k &&
        decide ((y - (((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ))) % 3 ≠ 0)).length).sum) =
    pairColCount m k k + pairColCount m k (k + 1) := by
  -- For any colliding pair `(w, w')`, write `D = (C(w') - C(w)) / 3^k`.
  -- Summing the survival indicator over `(w, w')` PLUS `(w', w)` equals `2` when `3 ∣ D` (`C(w) ≡ C(w') mod 3^(k+1)`)
  -- and `1` when `3 ∤ D` (`C(w) ≢ C(w') mod 3^(k+1)`)!
  set L := wordsK m k
  have hdouble : ∀ (f : List Bool → List Bool → ℕ),
      (L.map fun w => (L.map fun w' => f w w').sum).sum =
      (L.map fun w => (L.map fun w' => f w' w).sum).sum := by
    intro f
    have hcomm : ∀ A B : List (List Bool),
        (A.map fun w => (B.map fun w' => f w w').sum).sum =
        (B.map fun w' => (A.map fun w => f w w').sum).sum := by
      intro A
      induction A with
      | nil => intro B; simp
      | cons a as ih =>
        intro B
        simp only [List.map_cons, List.sum_cons, ih B]
        clear ih
        induction B with
        | nil => simp
        | cons b bs ihB =>
          simp only [List.map_cons, List.sum_cons]
          omega
    exact hcomm L L
  have hlen_eq : ∀ (P : List Bool → Bool),
      (L.filter P).length = (L.map fun w => if P w then 1 else 0).sum := by
    intro P
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases hP : P a = true
      · simp [hP, ih]; omega
      · simp [hP, ih]
  let surv : List Bool → List Bool → ℕ := fun w w' =>
    if wordOffset w % 3 ^ k = wordOffset w' % 3 ^ k ∧
       (y - (((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ))) % 3 ≠ 0
    then 1 else 0
  have hLHS : ((L.map fun w =>
      ((L.filter fun w' =>
        wordOffset w % 3 ^ k == wordOffset w' % 3 ^ k &&
        decide ((y - (((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ))) % 3 ≠ 0)).length)).sum) =
      (L.map fun w => (L.map fun w' => surv w w').sum).sum := by
    congr 1; refine List.map_congr_left fun w _ => ?_
    rw [hlen_eq]; congr 1; refine List.map_congr_left fun w' _ => ?_
    simp [surv]
  have hRHS1 : pairColCount m k k =
      (L.map fun w => (L.map fun w' => if wordOffset w % 3 ^ k = wordOffset w' % 3 ^ k then 1 else 0).sum).sum := by
    unfold pairColCount; congr 1; refine List.map_congr_left fun w _ => ?_
    rw [hlen_eq]; congr 1; refine List.map_congr_left fun w' _ => by simp
  have hRHS2 : pairColCount m k (k + 1) =
      (L.map fun w => (L.map fun w' => if wordOffset w % 3 ^ (k + 1) = wordOffset w' % 3 ^ (k + 1) then 1 else 0).sum).sum := by
    unfold pairColCount; congr 1; refine List.map_congr_left fun w _ => ?_
    rw [hlen_eq]; congr 1; refine List.map_congr_left fun w' _ => by simp
  have hadd_sum : ∀ (g₁ g₂ : List Bool → List Bool → ℕ),
      (L.map fun w => (L.map fun w' => g₁ w w').sum).sum +
      (L.map fun w => (L.map fun w' => g₂ w w').sum).sum =
      (L.map fun w => (L.map fun w' => g₁ w w' + g₂ w w').sum).sum := by
    intro g₁ g₂
    have h1 : ∀ A : List (List Bool), ∀ (u v : List Bool → ℕ),
        (A.map u).sum + (A.map v).sum = (A.map fun x => u x + v x).sum := by
      intro A u v
      induction A with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.sum_cons]; omega
    rw [h1 L]
    congr 1; refine List.map_congr_left fun w _ => h1 L _ _
  rw [hLHS, two_mul]
  conv_lhs => arg 2; rw [hdouble surv]
  rw [hadd_sum, hRHS1, hRHS2, hadd_sum]
  congr 1; refine List.map_congr_left fun w _ => ?_
  congr 1; refine List.map_congr_left fun w' _ => ?_
  -- Pointwise identity: `surv w w' + surv w' w = 1_{mod 3^k} + 1_{mod 3^(k+1)}`!
  by_cases hk : wordOffset w % 3 ^ k = wordOffset w' % 3 ^ k
  · have hk' : wordOffset w' % 3 ^ k = wordOffset w % 3 ^ k := hk.symm
    set D : ℤ := ((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ)
    have hD_mul : (3 ^ k : ℤ) * D = (wordOffset w' : ℤ) - (wordOffset w : ℤ) := by
      have hZ : (wordOffset w : ℤ) % (3 ^ k : ℤ) = (wordOffset w' : ℤ) % (3 ^ k : ℤ) := by exact_mod_cast hk
      exact Int.mul_ediv_cancel' (int_dvd_sub_of_emod_eq hZ.symm)
    have hD_neg : ((wordOffset w : ℤ) - (wordOffset w' : ℤ)) / (3 ^ k : ℤ) = -D := by
      have h1 : (wordOffset w : ℤ) - (wordOffset w' : ℤ) = (3 ^ k : ℤ) * (-D) := by linarith
      rw [h1, Int.mul_ediv_cancel_left _ (by positivity)]
    by_cases hk1 : wordOffset w % 3 ^ (k + 1) = wordOffset w' % 3 ^ (k + 1)
    · have hD3 : D % 3 = 0 := by
        have hZ : (wordOffset w : ℤ) % (3 ^ (k + 1) : ℤ) = (wordOffset w' : ℤ) % (3 ^ (k + 1) : ℤ) := by
          exact_mod_cast hk1
        obtain ⟨q, hq⟩ := int_dvd_sub_of_emod_eq hZ.symm
        have h3k_pos : (0 : ℤ) < 3 ^ k := by positivity
        have hD3q : D = 3 * q := by
          have : (3 ^ k : ℤ) * D = (3 ^ k : ℤ) * (3 * q) := by rw [hD_mul, hq, pow_succ]; ring
          exact mul_left_cancel₀ (ne_of_gt h3k_pos) this
        omega
      have ha : (y - D) % 3 ≠ 0 := by omega
      have hb : (y + D) % 3 ≠ 0 := by omega
      dsimp only [surv]
      rw [hD_neg]
      simp only [hk, hk1, ↓reduceIte]
      change (if True ∧ (y - D) % 3 ≠ 0 then 1 else 0) + (if True ∧ (y - -D) % 3 ≠ 0 then 1 else 0) = 1 + 1
      simp [ha, hb]
    · have hD3 : D % 3 ≠ 0 := by
        intro h0
        obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h0
        have hdvd : (3 ^ (k + 1) : ℤ) ∣ ((wordOffset w' : ℤ) - (wordOffset w : ℤ)) :=
          ⟨q, by rw [pow_succ, ← hD_mul, hq]; ring⟩
        have hZ : (wordOffset w : ℤ) % (3 ^ (k + 1) : ℤ) = (wordOffset w' : ℤ) % (3 ^ (k + 1) : ℤ) :=
          (int_emod_eq_of_dvd_sub hdvd).symm
        exact hk1 (by exact_mod_cast hZ)
      have hor : ((y - D) % 3 ≠ 0 ∧ (y + D) % 3 = 0) ∨
          ((y - D) % 3 = 0 ∧ (y + D) % 3 ≠ 0) := by
        have hy_c : y % 3 = 1 ∨ y % 3 = 2 := by omega
        have hD_c : D % 3 = 1 ∨ D % 3 = 2 := by omega
        rcases hy_c with hy_v | hy_v <;> rcases hD_c with hD_v | hD_v <;> omega
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · dsimp only [surv]
        rw [hD_neg]
        simp only [hk, hk1, ↓reduceIte]
        change (if True ∧ (y - D) % 3 ≠ 0 then 1 else 0) + (if True ∧ (y - -D) % 3 ≠ 0 then 1 else 0) = 1 + 0
        simp [h1, h2]
      · dsimp only [surv]
        rw [hD_neg]
        simp only [hk, hk1, ↓reduceIte]
        change (if True ∧ (y - D) % 3 ≠ 0 then 1 else 0) + (if True ∧ (y - -D) % 3 ≠ 0 then 1 else 0) = 1 + 0
        simp [h1, h2]
  · have hk1 : wordOffset w % 3 ^ (k + 1) ≠ wordOffset w' % 3 ^ (k + 1) := by
      intro heq
      have hdiv : 3 ^ k ∣ 3 ^ (k + 1) := pow_dvd_pow 3 (by omega)
      have h1 := Nat.mod_mod_of_dvd (wordOffset w) hdiv
      have h2 := Nat.mod_mod_of_dvd (wordOffset w') hdiv
      rw [heq] at h1
      exact hk (by omega)
    have hk' : wordOffset w' % 3 ^ k ≠ wordOffset w % 3 ^ k := Ne.symm hk
    simp [surv, hk, hk', hk1]

private lemma pairColCount_sum_even (m k : ℕ) :
    2 ∣ (pairColCount m k k + pairColCount m k (k + 1)) := by
  have h := pair_swap_constancy m k (y := 1) (by omega)
  exact ⟨_, h.symm⟩

/-- Exact real layer norm identity: `normSqL2 (d + k) (cLayer m k f)` expressed directly via
the colliding-pair kernel sum! -/
private lemma normSqL2_cLayer_eq_kernel {m k d : ℕ} (hd : 1 ≤ d) {f : ℤ → ℂ} (hf : IsUnitPer d f) :
    normSqL2 (d + k) (cLayer m k f) =
      (((3 : ℝ) ^ (2 * m - k)) / ((16 : ℝ) ^ m)) *
      (((1 : ℝ) / (2 * (3 : ℝ) ^ (d - 1))) *
        ((wordsK m k).map fun w =>
          ((wordsK m k).map fun w' =>
            if wordOffset w % 3 ^ k = wordOffset w' % 3 ^ k then
              let D : ℤ := ((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ)
              ∑ y ∈ unitSet d, if (y - D) % 3 ≠ 0 then (starRingEnd ℂ (f y) * f (y - D)).re else 0
            else 0).sum).sum) := by
  have hlen_w : ∀ w ∈ wordsK m k, w.length = m ∧ w.count true = k := by
    intro w hw
    simp only [wordsK, List.mem_filter, beq_iff_eq] at hw
    have hlen_all : ∀ n, ∀ u ∈ allWords n, u.length = n := by
      intro n; induction n with
      | zero => intro u hu; simp [allWords] at hu; rw [hu]; rfl
      | succ n ih =>
        intro u hu
        simp only [allWords, List.mem_append, List.mem_map] at hu
        rcases hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;> simp [ih v hv]
    exact ⟨hlen_all m w hw.1, hw.2⟩
  -- Compute in `ℂ` and take real part (`(normSqL2 : ℂ).re = normSqL2`).
  have hC : (normSqL2 (d + k) (cLayer m k f) : ℂ) =
      ((wordsK m k).map fun w =>
        ((wordsK m k).map fun w' => ip (d + k) (wordOp w f) (wordOp w' f)).sum).sum := by
    rw [normSqL2_eq_ip]
    unfold ip cLayer
    -- Expand `∑ x, star (∑ w) * (∑ w') = ∑ w, ∑ w', ∑ x, star (w) * (w')`.
    have hswap1 : ∀ (L : List (List Bool)) (g : List Bool → ℤ → ℂ),
        ∑ x ∈ unitSet (d + k), (L.map (fun w => g w x)).sum =
        (L.map fun w => ∑ x ∈ unitSet (d + k), g w x).sum := by
      intro L g
      induction L with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
    have hprod_sum : ∀ x : ℤ,
        starRingEnd ℂ (((wordsK m k).map (fun w => wordOp w f x)).sum) *
        ((wordsK m k).map (fun w' => wordOp w' f x)).sum =
        ((wordsK m k).map fun w =>
          ((wordsK m k).map fun w' => starRingEnd ℂ (wordOp w f x) * wordOp w' f x).sum).sum := by
      intro x
      have h1 : ∀ (A B : List (List Bool)),
          starRingEnd ℂ ((A.map (fun w => wordOp w f x)).sum) *
          (B.map (fun w' => wordOp w' f x)).sum =
          (A.map fun w => (B.map fun w' => starRingEnd ℂ (wordOp w f x) * wordOp w' f x).sum).sum := by
        intro A B
        induction A with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, map_add, add_mul, ih]
          congr 1
          clear ih
          induction B with
          | nil => simp
          | cons b bs ihB => simp only [List.map_cons, List.sum_cons, mul_add, ihB]
      exact h1 _ _
    simp_rw [hprod_sum]
    rw [hswap1]
    have hmul_list : ∀ (c : ℂ) (L : List ℂ), c * L.sum = (L.map (c * ·)).sum := by
      intro c L
      induction L with
      | nil => simp
      | cons a as ih => simp only [List.sum_cons, List.map_cons, mul_add, ih]
    rw [hmul_list, List.map_map]
    congr 1
    refine List.map_congr_left fun w _ => ?_
    simp only [Function.comp_apply]
    rw [hswap1, hmul_list, List.map_map]
    rfl
  have hre := congrArg Complex.re hC
  rw [Complex.ofReal_re] at hre
  rw [hre]
  -- Move `Complex.re` inside `List.sum` and substitute `ip_wordOp_pair`.
  have hre_list : ∀ (L : List ℂ), L.sum.re = (L.map Complex.re).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a as ih => simp only [List.sum_cons, List.map_cons, Complex.add_re, ih]
  rw [hre_list, List.map_map]
  have hmul_listR : ∀ (c : ℝ) (L : List ℝ), c * L.sum = (L.map (c * ·)).sum := by
    intro c L
    induction L with
    | nil => simp
    | cons a as ih => simp only [List.sum_cons, List.map_cons, mul_add, ih]
  rw [hmul_listR, hmul_listR, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun w hw => ?_
  simp only [Function.comp_apply, hre_list, List.map_map, hmul_listR]
  congr 1
  refine List.map_congr_left fun w' hw' => ?_
  simp only [Function.comp_apply]
  have ⟨hwl, hwc⟩ := hlen_w w hw
  have ⟨hw'l, hw'c⟩ := hlen_w w' hw'
  rw [ip_wordOp_pair hd hwl hw'l hwc hw'c hf]
  split_ifs with hmod
  · set c1 : ℝ := (3 : ℝ) ^ (2 * m - k) / (16 : ℝ) ^ m
    set c2 : ℝ := (1 : ℝ) / (2 * (3 : ℝ) ^ (d - 1))
    have hc1 : (((3 : ℂ) ^ (2 * m - k)) / ((16 : ℂ) ^ m)) = (c1 : ℂ) := by
      dsimp only [c1]; push_cast; rfl
    have hc2 : (((1 : ℂ) / (2 * (3 : ℂ) ^ (d - 1)))) = (c2 : ℂ) := by
      dsimp only [c2]; push_cast; rfl
    rw [hc1, hc2, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum]
    have hre_ite : ∀ y ∈ unitSet d,
        (if (y - ((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ)) % 3 ≠ 0 then
          starRingEnd ℂ (f y) * f (y - ((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ))
        else 0).re =
        if (y - ((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ)) % 3 ≠ 0 then
          (starRingEnd ℂ (f y) * f (y - ((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ))).re
        else 0 := fun y _ => by split_ifs <;> simp
    rw [Finset.sum_congr rfl hre_ite]
    ring
  · simp

/-- Exact Schur upper bound per layer: `normSqL2 (d + k) (cLayer m k f) ≤ lambdaLayerQ m k * normSqL2 d f`
for EVERY `3^d`-periodic `f` (`d ≥ 1`, supported on units)! -/
private lemma normSqL2_cLayer_le_schur {m k d : ℕ} (hd : 1 ≤ d) {f : ℤ → ℂ} (hf : IsUnitPer d f) :
    normSqL2 (d + k) (cLayer m k f) ≤ (lambdaLayerQ m k : ℝ) * normSqL2 d f := by
  rw [normSqL2_cLayer_eq_kernel hd hf]
  -- Pointwise AM-GM: `(star u * v).re ≤ (‖u‖^2 + ‖v‖^2) / 2`.
  have hamgm : ∀ (u v : ℂ), (starRingEnd ℂ u * v).re ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
    intro u v
    have h1 : 0 ≤ ‖u - v‖ ^ 2 := sq_nonneg _
    have h2 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (starRingEnd ℂ u * v).re := by
      have hns : Complex.normSq (u - v) =
          Complex.normSq u + Complex.normSq v - 2 * (starRingEnd ℂ u * v).re := by
        simp [Complex.normSq_apply, Complex.mul_re]
        ring
      rwa [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hns
    linarith
  set L := wordsK m k
  have hstep1 :
      ((L.map fun w =>
        (L.map fun w' =>
          if wordOffset w % 3 ^ k = wordOffset w' % 3 ^ k then
            let D : ℤ := ((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ)
            ∑ y ∈ unitSet d, if (y - D) % 3 ≠ 0 then (starRingEnd ℂ (f y) * f (y - D)).re else 0
          else 0).sum).sum) ≤
      (L.map fun w =>
        (L.map fun w' =>
          if wordOffset w % 3 ^ k = wordOffset w' % 3 ^ k then
            let D : ℤ := ((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ)
            ∑ y ∈ unitSet d, if (y - D) % 3 ≠ 0 then (‖f y‖ ^ 2 + ‖f (y - D)‖ ^ 2) / 2 else 0
          else 0).sum).sum := by
    have hlist_le : ∀ {α : Type} (xs : List α) (g₁ g₂ : α → ℝ),
        (∀ x ∈ xs, g₁ x ≤ g₂ x) → (xs.map g₁).sum ≤ (xs.map g₂).sum := by
      intro α xs g₁ g₂ hle
      induction xs with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hle a (by simp)) (ih fun x hx => hle x (by simp [hx]))
    apply hlist_le L
    intro w _
    apply hlist_le L
    intro w' _
    split_ifs with hmod
    · refine Finset.sum_le_sum fun y _ => ?_
      split_ifs
      · exact hamgm _ _
      · exact le_rfl
    · exact le_rfl
  -- Split `(‖f y‖^2 + ‖f (y - D)‖^2) / 2`, and show the second half equals the first half via `z = (y - D) mod 3^d` and `(w, w') ↔ (w', w)`!
  have hshift_eq : ∀ (w w' : List Bool), wordOffset w % 3 ^ k = wordOffset w' % 3 ^ k →
      let D : ℤ := ((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ)
      ∑ y ∈ unitSet d, (if (y - D) % 3 ≠ 0 then ‖f (y - D)‖ ^ 2 else 0) =
      ∑ z ∈ unitSet d, (if (z - (-D)) % 3 ≠ 0 then ‖f z‖ ^ 2 else 0) := by
    intro w w' _ D
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun y _ => (y - D) % (3 ^ d : ℤ)) ?_ ?_ ?_ ?_
    · intro y hy
      have ⟨hyU, hyD⟩ := Finset.mem_filter.mp hy
      have h3d : (3 : ℤ) ∣ (3 ^ d : ℤ) := dvd_pow_self (3 : ℤ) (by omega)
      have hmod3 : ((y - D) % (3 ^ d : ℤ)) % 3 = (y - D) % 3 :=
        int_emod_of_dvd h3d (Int.emod_emod (y - D) (3 ^ d : ℤ))
      have hy3 : y % 3 ≠ 0 := (mem_unitSet.mp hyU).2.2
      have hback3 : (((y - D) % (3 ^ d : ℤ)) - (-D)) % 3 = y % 3 := by
        have h1 := int_emod_sub_congr (c := -D) hmod3
        simpa [sub_neg_eq_add] using h1
      have hmemU : (y - D) % (3 ^ d : ℤ) ∈ unitSet d :=
        mem_unitSet.mpr ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity), by omega⟩
      exact Finset.mem_filter.mpr ⟨hmemU, by omega⟩
    · intro y₁ hy₁ y₂ hy₂ heq
      have ⟨h10, h1lt, _⟩ := mem_unitSet.mp (Finset.mem_filter.mp hy₁).1
      have ⟨h20, h2lt, _⟩ := mem_unitSet.mp (Finset.mem_filter.mp hy₂).1
      have hdvd : (3 ^ d : ℤ) ∣ (y₁ - y₂) := by
        have := int_dvd_sub_of_emod_eq heq
        simpa [sub_sub_sub_cancel_right] using this
      exact int_eq_of_dvd_range h10 h1lt h20 h2lt hdvd
    · intro z hz
      have ⟨hzU, hzD⟩ := Finset.mem_filter.mp hz
      have ⟨hz0, hzlt, hz3⟩ := mem_unitSet.mp hzU
      have h3d : (3 : ℤ) ∣ (3 ^ d : ℤ) := dvd_pow_self (3 : ℤ) (by omega)
      set y : ℤ := (z + D) % (3 ^ d : ℤ)
      have hy_mod3 : y % 3 = (z + D) % 3 :=
        int_emod_of_dvd h3d (Int.emod_emod (z + D) (3 ^ d : ℤ))
      have hy3 : y % 3 ≠ 0 := by rw [hy_mod3]; omega
      have hyD : (y - D) % 3 ≠ 0 := by
        have h1 := int_emod_sub_congr (c := D) hy_mod3
        rw [add_sub_cancel_right] at h1
        exact h1.trans_ne hz3
      have hyU : y ∈ unitSet d :=
        mem_unitSet.mpr ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity), hy3⟩
      refine ⟨y, Finset.mem_filter.mpr ⟨hyU, hyD⟩, ?_⟩
      have hback : (y - D) % (3 ^ d : ℤ) = z % (3 ^ d : ℤ) := by
        have h1 := int_emod_sub_congr (c := D) (Int.emod_emod (z + D) (3 ^ d : ℤ))
        rwa [add_sub_cancel_right] at h1
      rw [hback]
      exact Int.emod_eq_of_lt hz0 hzlt
    · intro y _
      rw [isUnitPer_mod hf (y - D)]
  -- Evaluate the AM-GM upper bound exactly as `((N_k(k) + N_k(k+1)) / 2) * ∑_{y ∈ U_d} ‖f y‖^2`!
  have hsum_exact :
      (L.map fun w =>
        (L.map fun w' =>
          if wordOffset w % 3 ^ k = wordOffset w' % 3 ^ k then
            let D : ℤ := ((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ)
            ∑ y ∈ unitSet d, if (y - D) % 3 ≠ 0 then (‖f y‖ ^ 2 + ‖f (y - D)‖ ^ 2) / 2 else 0
          else 0).sum).sum =
      (((pairColCount m k k + pairColCount m k (k + 1)) / 2 : ℕ) : ℝ) *
        ∑ y ∈ unitSet d, ‖f y‖ ^ 2 := by
    have hsplit_ite : ∀ (w w' : List Bool),
        (if wordOffset w % 3 ^ k = wordOffset w' % 3 ^ k then
          let D : ℤ := ((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ)
          ∑ y ∈ unitSet d, if (y - D) % 3 ≠ 0 then (‖f y‖ ^ 2 + ‖f (y - D)‖ ^ 2) / 2 else 0
        else 0) =
        (1 / 2 : ℝ) * (if wordOffset w % 3 ^ k = wordOffset w' % 3 ^ k then
          let D : ℤ := ((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ)
          ∑ y ∈ unitSet d, if (y - D) % 3 ≠ 0 then ‖f y‖ ^ 2 else 0 else 0) +
        (1 / 2 : ℝ) * (if wordOffset w' % 3 ^ k = wordOffset w % 3 ^ k then
          let D' : ℤ := ((wordOffset w : ℤ) - (wordOffset w' : ℤ)) / (3 ^ k : ℤ)
          ∑ y ∈ unitSet d, if (y - D') % 3 ≠ 0 then ‖f y‖ ^ 2 else 0 else 0) := by
      intro w w'
      by_cases hmod : wordOffset w % 3 ^ k = wordOffset w' % 3 ^ k
      · simp only [hmod, ↓reduceIte]
        set D : ℤ := ((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ)
        have hD_neg : ((wordOffset w : ℤ) - (wordOffset w' : ℤ)) / (3 ^ k : ℤ) = -D := by
          have hZ : (wordOffset w : ℤ) % (3 ^ k : ℤ) = (wordOffset w' : ℤ) % (3 ^ k : ℤ) := by exact_mod_cast hmod
          have hmul : (3 ^ k : ℤ) * D = (wordOffset w' : ℤ) - (wordOffset w : ℤ) :=
            Int.mul_ediv_cancel' (int_dvd_sub_of_emod_eq hZ.symm)
          have h1 : (wordOffset w : ℤ) - (wordOffset w' : ℤ) = (3 ^ k : ℤ) * (-D) := by linarith
          rw [h1, Int.mul_ediv_cancel_left _ (by positivity)]
        rw [hD_neg, ← hshift_eq w w' hmod, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
      · have hmod' : wordOffset w' % 3 ^ k ≠ wordOffset w % 3 ^ k := Ne.symm hmod
        simp [hmod, hmod']
    -- Swap `(w, w') ↔ (w', w)` on the second sum so both halves equal `(1/2) * S₁`!
    have hcomm : ∀ (g : List Bool → List Bool → ℝ),
        (L.map fun w => (L.map fun w' => g w' w).sum).sum =
        (L.map fun w => (L.map fun w' => g w w').sum).sum := by
      intro g
      have h1 : ∀ A B : List (List Bool),
          (A.map fun w => (B.map fun w' => g w' w).sum).sum =
          (B.map fun w' => (A.map fun w => g w' w).sum).sum := by
        intro A
        induction A with
        | nil => intro B; simp
        | cons a as ih =>
          intro B; simp only [List.map_cons, List.sum_cons, ih B]
          clear ih
          induction B with
          | nil => simp
          | cons b bs ihB => simp only [List.map_cons, List.sum_cons]; rw [← ihB]; ring
      exact h1 L L
    have hadd_list : ∀ (A : List (List Bool)) (u v : List Bool → ℝ),
        (A.map fun x => u x + v x).sum = (A.map u).sum + (A.map v).sum := by
      intro A u v
      induction A with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have hmul_list : ∀ (c : ℝ) (A : List (List Bool)) (u : List Bool → ℝ),
        (A.map fun x => c * u x).sum = c * (A.map u).sum := by
      intro c A u
      induction A with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    let g1 : List Bool → List Bool → ℝ := fun w w' =>
      if wordOffset w % 3 ^ k = wordOffset w' % 3 ^ k then
        let D : ℤ := ((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ)
        ∑ y ∈ unitSet d, if (y - D) % 3 ≠ 0 then ‖f y‖ ^ 2 else 0
      else 0
    have hrew :
        (L.map fun w =>
          (L.map fun w' =>
            if wordOffset w % 3 ^ k = wordOffset w' % 3 ^ k then
              let D : ℤ := ((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ)
              ∑ y ∈ unitSet d, if (y - D) % 3 ≠ 0 then (‖f y‖ ^ 2 + ‖f (y - D)‖ ^ 2) / 2 else 0
            else 0).sum).sum =
        (L.map fun w => (L.map fun w' => g1 w w').sum).sum := by
      have h1 : ∀ w ∈ L,
          (L.map fun w' =>
            if wordOffset w % 3 ^ k = wordOffset w' % 3 ^ k then
              let D : ℤ := ((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ)
              ∑ y ∈ unitSet d, if (y - D) % 3 ≠ 0 then (‖f y‖ ^ 2 + ‖f (y - D)‖ ^ 2) / 2 else 0
            else 0).sum =
          (1 / 2 : ℝ) * (L.map fun w' => g1 w w').sum + (1 / 2 : ℝ) * (L.map fun w' => g1 w' w).sum := by
        intro w _
        have hcongr : (L.map fun w' =>
            if wordOffset w % 3 ^ k = wordOffset w' % 3 ^ k then
              let D : ℤ := ((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ)
              ∑ y ∈ unitSet d, if (y - D) % 3 ≠ 0 then (‖f y‖ ^ 2 + ‖f (y - D)‖ ^ 2) / 2 else 0
            else 0) = L.map fun w' => (1 / 2 : ℝ) * g1 w w' + (1 / 2 : ℝ) * g1 w' w :=
          List.map_congr_left fun w' _ => hsplit_ite w w'
        rw [hcongr, hadd_list, hmul_list, hmul_list]
      rw [List.map_congr_left h1, hadd_list, hmul_list, hmul_list, hcomm g1]
      ring
    rw [hrew]
    -- Swap `∑_{y ∈ unitSet d}` outside `(L.map ...).sum` and apply `pair_swap_constancy`!
    have hswap_y : ∀ (A : List (List Bool)) (h : List Bool → ℤ → ℝ),
        (A.map fun w => ∑ y ∈ unitSet d, h w y).sum = ∑ y ∈ unitSet d, (A.map fun w => h w y).sum := by
      intro A h
      induction A with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
    have hg1_sum : ∀ w w', g1 w w' =
        ∑ y ∈ unitSet d,
          (if wordOffset w % 3 ^ k = wordOffset w' % 3 ^ k ∧
              (y - (((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ))) % 3 ≠ 0
           then 1 else 0) * ‖f y‖ ^ 2 := by
      intro w w'
      dsimp only [g1]
      split_ifs with hmod
      · refine Finset.sum_congr rfl fun y _ => by
          by_cases hD : (y - (((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ))) % 3 ≠ 0 <;>
            simp [hmod, hD]
      · symm; refine Finset.sum_eq_zero fun y _ => by simp only [hmod, false_and, ↓reduceIte, zero_mul]
    simp_rw [hg1_sum, hswap_y]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hy3 : y % 3 ≠ 0 := (mem_unitSet.mp hy).2.2
    have hconst := pair_swap_constancy m k hy3
    have hev := pairColCount_sum_even m k
    have hdiv2 : ((L.map fun w =>
        ((L.filter fun w' =>
          wordOffset w % 3 ^ k == wordOffset w' % 3 ^ k &&
          decide ((y - (((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ))) % 3 ≠ 0)).length)).sum) =
        (pairColCount m k k + pairColCount m k (k + 1)) / 2 := by dsimp only [L]; omega
    have hnat_to_R :
        (L.map fun w => (L.map fun w' =>
          (if wordOffset w % 3 ^ k = wordOffset w' % 3 ^ k ∧
              (y - (((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ))) % 3 ≠ 0
           then (1 : ℝ) else 0) * ‖f y‖ ^ 2).sum).sum =
        (((L.map fun w =>
          ((L.filter fun w' =>
            wordOffset w % 3 ^ k == wordOffset w' % 3 ^ k &&
            decide ((y - (((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ))) % 3 ≠ 0)).length)).sum : ℕ) : ℝ) *
        ‖f y‖ ^ 2 := by
      have hfactor : ∀ A : List (List Bool), ∀ (P : List Bool → Prop) [DecidablePred P],
          (A.map fun x => (if P x then (1 : ℝ) else 0) * ‖f y‖ ^ 2).sum =
          (((A.filter fun x => decide (P x)).length : ℕ) : ℝ) * ‖f y‖ ^ 2 := by
        intro A P _
        induction A with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
          by_cases hP : P a
          · simp [hP]; ring
          · simp [hP]
      have houter : ∀ A : List (List Bool), ∀ (u : List Bool → ℕ),
          (A.map fun w => (u w : ℝ) * ‖f y‖ ^ 2).sum = (((A.map u).sum : ℕ) : ℝ) * ‖f y‖ ^ 2 := by
        intro A u
        induction A with
        | nil => simp
        | cons a as ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]; ring
      have hinner : ∀ w ∈ L,
          (L.map fun w' =>
            (if wordOffset w % 3 ^ k = wordOffset w' % 3 ^ k ∧
                (y - (((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ))) % 3 ≠ 0
             then (1 : ℝ) else 0) * ‖f y‖ ^ 2).sum =
          (((L.filter fun w' =>
              wordOffset w % 3 ^ k == wordOffset w' % 3 ^ k &&
              decide ((y - (((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ))) % 3 ≠ 0)).length : ℕ) : ℝ) *
          ‖f y‖ ^ 2 := by
        intro w _
        rw [hfactor L]
        congr 2
      rw [List.map_congr_left hinner, houter]
    rw [hnat_to_R, hdiv2]
  have hnn : 0 ≤ ((3 : ℝ) ^ (2 * m - k) / (16 : ℝ) ^ m) * ((1 : ℝ) / (2 * (3 : ℝ) ^ (d - 1))) := by positivity
  calc ((3 : ℝ) ^ (2 * m - k) / (16 : ℝ) ^ m) * (((1 : ℝ) / (2 * (3 : ℝ) ^ (d - 1))) * _)
      ≤ ((3 : ℝ) ^ (2 * m - k) / (16 : ℝ) ^ m) * (((1 : ℝ) / (2 * (3 : ℝ) ^ (d - 1))) *
          ((((pairColCount m k k + pairColCount m k (k + 1)) / 2 : ℕ) : ℝ) *
            ∑ y ∈ unitSet d, ‖f y‖ ^ 2)) := by
        rw [← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (by rw [← hsum_exact]; exact hstep1) hnn
    _ = (lambdaLayerQ m k : ℝ) * normSqL2 d f := by
        unfold lambdaLayerQ normSqL2
        push_cast
        ring

/-- Primitive additive character `f_d(y) = 1_{3 ∤ y} · exp(2πi y / 3^d)` (`d ≥ 2`). -/
noncomputable def charPrim (d : ℕ) (y : ℤ) : ℂ :=
  if y % 3 = 0 then 0 else Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) / ((3 : ℂ) ^ d))

private lemma charPrim_isUnitPer (d : ℕ) (hd : 1 ≤ d) : IsUnitPer d (charPrim d) := by
  refine ⟨fun x => ?_, fun x hx => by simp [charPrim, hx]⟩
  have h3 : (3 : ℤ) ∣ (3 ^ d : ℤ) := dvd_pow_self (3 : ℤ) (by omega)
  obtain ⟨q, hq⟩ := h3
  have hmod3 : (x + (3 ^ d : ℤ)) % 3 = x % 3 := by rw [hq]; omega
  unfold charPrim
  rw [hmod3]
  split_ifs with hx3
  · rfl
  · have h3ne : (3 : ℂ) ^ d ≠ 0 := pow_ne_zero _ (by norm_num)
    have harg : 2 * Real.pi * Complex.I * ((x + (3 ^ d : ℤ) : ℤ) : ℂ) / (3 : ℂ) ^ d =
        2 * Real.pi * Complex.I * (x : ℂ) / (3 : ℂ) ^ d + 2 * Real.pi * Complex.I := by
      push_cast
      field_simp [h3ne]
    rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma charPrim_inVPrim (d : ℕ) (hd : 2 ≤ d) : InVPrim d (charPrim d) := by
  refine ⟨by omega, charPrim_isUnitPer d (by omega), ?_⟩
  have hne1 : d ≠ 1 := by omega
  simp only [hne1, ↓reduceIte]
  intro y
  have h3 : (3 : ℤ) ∣ (3 ^ (d - 1) : ℤ) := dvd_pow_self (3 : ℤ) (by omega)
  obtain ⟨q, hq⟩ := h3
  have hm1 : (y + (3 ^ (d - 1) : ℤ)) % 3 = y % 3 := by rw [hq]; omega
  have hm2 : (y + 2 * (3 ^ (d - 1) : ℤ)) % 3 = y % 3 := by rw [hq]; omega
  unfold charPrim
  rw [hm1, hm2]
  by_cases hy3 : y % 3 = 0
  · simp [hy3]
  · simp only [hy3, ↓reduceIte]
    set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    have hpow : (3 : ℂ) ^ d = 3 * (3 : ℂ) ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    have h3ne : (3 : ℂ) ^ (d - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have harg1 : 2 * Real.pi * Complex.I * ((y + (3 ^ (d - 1) : ℤ) : ℤ) : ℂ) / (3 : ℂ) ^ d =
        2 * Real.pi * Complex.I * (y : ℂ) / (3 : ℂ) ^ d + 2 * Real.pi * Complex.I / 3 := by
      push_cast; rw [hpow]; field_simp [h3ne]
    have harg2 : 2 * Real.pi * Complex.I * ((y + 2 * (3 ^ (d - 1) : ℤ) : ℤ) : ℂ) / (3 : ℂ) ^ d =
        2 * Real.pi * Complex.I * (y : ℂ) / (3 : ℂ) ^ d + (2 * Real.pi * Complex.I / 3 + 2 * Real.pi * Complex.I / 3) := by
      push_cast; rw [hpow]; field_simp [h3ne]; ring
    rw [harg1, harg2, Complex.exp_add, Complex.exp_add, Complex.exp_add]
    have hω3 : ω ^ 3 = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      have : (3 : ℕ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by push_cast; ring
      rw [this, Complex.exp_two_pi_mul_I]
    have hω_ne1 : ω ≠ 1 := by
      intro h1
      have hre := congrArg Complex.re h1
      dsimp only [ω] at hre
      rw [show (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
      have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
        rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
          Real.cos_pi_sub, Real.cos_pi_div_three]
        norm_num
      linarith
    have hsum_ω : 1 + ω + ω ^ 2 = 0 := by
      have hfac : (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
      rw [hω3, sub_self] at hfac
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne1)
    have hfac2 :
        Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) / (3 : ℂ) ^ d) +
        Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) / (3 : ℂ) ^ d) * ω +
        Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) / (3 : ℂ) ^ d) * (ω * ω) =
        Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) / (3 : ℂ) ^ d) * (1 + ω + ω ^ 2) := by ring
    rw [hfac2, hsum_ω, mul_zero]

private lemma charPrim_norm_unit (d : ℕ) {y : ℤ} (hy : y % 3 ≠ 0) :
    ‖charPrim d y‖ = 1 := by
  unfold charPrim
  simp only [hy, ↓reduceIte]
  rw [show 2 * Real.pi * Complex.I * (y : ℂ) / (3 : ℂ) ^ d =
      ((2 * Real.pi * (y : ℝ) / (3 : ℝ) ^ d : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma normSqL2_charPrim (d : ℕ) (hd : 1 ≤ d) :
    normSqL2 d (charPrim d) = 1 := by
  unfold normSqL2
  have h1 : ∀ y ∈ unitSet d, ‖charPrim d y‖ ^ 2 = 1 := by
    intro y hy
    have hy3 : y % 3 ≠ 0 := (mem_unitSet.mp hy).2.2
    rw [charPrim_norm_unit d hy3, one_pow]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, card_unitSet d hd, nsmul_eq_mul, mul_one]
  push_cast
  have hpos : (0 : ℝ) < 2 * (3 : ℝ) ^ (d - 1) := by positivity
  field_simp [ne_of_gt hpos]

/-- Exact Rayleigh quotient of `cLayer m k` on the primitive character `charPrim d` (`d ≥ 2`). -/
private lemma normSqL2_cLayer_charPrim (m k d : ℕ) (hd : 1 ≤ d) :
    normSqL2 (d + k) (cLayer m k (charPrim d)) =
      (((3 : ℝ) ^ (2 * m - k)) / ((16 : ℝ) ^ m)) *
      (((1 : ℝ) / (2 * (3 : ℝ) ^ (d - 1))) *
        ((wordsK m k).map fun w =>
          ((wordsK m k).map fun w' =>
            if wordOffset w % 3 ^ k = wordOffset w' % 3 ^ k then
              let D : ℤ := ((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ)
              (((unitSet d).filter fun y => (y - D) % 3 ≠ 0).card : ℝ) *
                Real.cos (2 * Real.pi * (D : ℝ) / (3 : ℝ) ^ d)
            else 0).sum).sum) := by
  rw [normSqL2_cLayer_eq_kernel hd (charPrim_isUnitPer d hd)]
  congr 2
  congr 1; refine List.map_congr_left fun w _ => ?_
  congr 1; refine List.map_congr_left fun w' _ => ?_
  split_ifs with hmod
  · set D : ℤ := ((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ)
    rw [← Finset.sum_filter]
    have hval : ∀ y ∈ (unitSet d).filter fun y => (y - D) % 3 ≠ 0,
        (starRingEnd ℂ (charPrim d y) * charPrim d (y - D)).re =
        Real.cos (2 * Real.pi * (D : ℝ) / (3 : ℝ) ^ d) := by
      intro y hy
      have ⟨hyU, hyD⟩ := Finset.mem_filter.mp hy
      have hy3 : y % 3 ≠ 0 := (mem_unitSet.mp hyU).2.2
      unfold charPrim
      simp only [hy3, hyD, ↓reduceIte]
      rw [← Complex.exp_conj]
      have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I * (y : ℂ) / (3 : ℂ) ^ d) =
          -(2 * Real.pi * Complex.I * (y : ℂ) / (3 : ℂ) ^ d) := by
        rw [map_div₀, map_mul, map_mul, map_mul, map_ofNat, Complex.conj_ofReal,
          Complex.conj_I, map_intCast, map_pow, map_ofNat]
        ring
      rw [hconj, ← Complex.exp_add]
      have harg : -(2 * Real.pi * Complex.I * (y : ℂ) / (3 : ℂ) ^ d) +
          2 * Real.pi * Complex.I * ((y - D : ℤ) : ℂ) / (3 : ℂ) ^ d =
          ((-(2 * Real.pi * (D : ℝ) / (3 : ℝ) ^ d) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
  · rfl

/-- Cardinality of `{y ∈ unitSet d | (y - D) % 3 ≠ 0}`: `2 * 3^(d-1)` if `3 ∣ D`, `3^(d-1)` if `3 ∤ D`. -/
private lemma card_unitSet_shift (d : ℕ) (hd : 1 ≤ d) (D : ℤ) :
    (((unitSet d).filter fun y => (y - D) % 3 ≠ 0).card : ℝ) =
      (if D % 3 = 0 then 2 else 1) * (3 : ℝ) ^ (d - 1) := by
  have hcard1 : ((unitSet d).filter fun y => y % 3 = 1).card = 3 ^ (d - 1) := by
    have hbi : (unitSet d).filter (fun y => y % 3 = 1) =
        (Finset.range (3 ^ (d - 1))).image (fun q : ℕ => (3 * (q : ℤ) + 1)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, mem_unitSet]
      have hpow : (3 ^ d : ℤ) = 3 * (3 ^ (d - 1) : ℤ) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
      constructor
      · rintro ⟨⟨hx0, hxlt, _⟩, h1⟩
        refine ⟨(x / 3).toNat, ?_, ?_⟩
        · have h1' : ((x / 3).toNat : ℤ) = x / 3 := Int.toNat_of_nonneg (by omega)
          have h2' : (3 ^ (d - 1) : ℤ) = ((3 ^ (d - 1) : ℕ) : ℤ) := by push_cast; rfl
          omega
        · have h1' : ((x / 3).toNat : ℤ) = x / 3 := Int.toNat_of_nonneg (by omega)
          omega
      · rintro ⟨q, hq, rfl⟩
        have hqZ : (q : ℤ) < (3 ^ (d - 1) : ℤ) := by exact_mod_cast hq
        exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
    rw [hbi, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  have hcard2 : ((unitSet d).filter fun y => y % 3 = 2).card = 3 ^ (d - 1) := by
    have hbi : (unitSet d).filter (fun y => y % 3 = 2) =
        (Finset.range (3 ^ (d - 1))).image (fun q : ℕ => (3 * (q : ℤ) + 2)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, mem_unitSet]
      have hpow : (3 ^ d : ℤ) = 3 * (3 ^ (d - 1) : ℤ) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
      constructor
      · rintro ⟨⟨hx0, hxlt, _⟩, h2⟩
        refine ⟨(x / 3).toNat, ?_, ?_⟩
        · have h1' : ((x / 3).toNat : ℤ) = x / 3 := Int.toNat_of_nonneg (by omega)
          have h2' : (3 ^ (d - 1) : ℤ) = ((3 ^ (d - 1) : ℕ) : ℤ) := by push_cast; rfl
          omega
        · have h1' : ((x / 3).toNat : ℤ) = x / 3 := Int.toNat_of_nonneg (by omega)
          omega
      · rintro ⟨q, hq, rfl⟩
        have hqZ : (q : ℤ) < (3 ^ (d - 1) : ℤ) := by exact_mod_cast hq
        exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
    rw [hbi, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  have hmodD : D % 3 = 0 ∨ D % 3 = 1 ∨ D % 3 = 2 := by omega
  rcases hmodD with h0 | h1 | h2
  · have hfilt : (unitSet d).filter (fun y => (y - D) % 3 ≠ 0) = unitSet d := by
      ext x
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hx
      have hx3 := (mem_unitSet.mp hx).2.2
      omega
    rw [hfilt, card_unitSet d hd]
    simp only [h0, ↓reduceIte]
    push_cast; ring
  · have hfilt : (unitSet d).filter (fun y => (y - D) % 3 ≠ 0) =
        (unitSet d).filter (fun y => y % 3 = 2) := by
      ext x
      simp only [Finset.mem_filter]
      constructor <;> rintro ⟨hx, h⟩ <;> refine ⟨hx, ?_⟩
      · have hx3 := (mem_unitSet.mp hx).2.2; omega
      · omega
    rw [hfilt, hcard2]
    have hne : D % 3 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, one_mul]
    push_cast; rfl
  · have hfilt : (unitSet d).filter (fun y => (y - D) % 3 ≠ 0) =
        (unitSet d).filter (fun y => y % 3 = 1) := by
      ext x
      simp only [Finset.mem_filter]
      constructor <;> rintro ⟨hx, h⟩ <;> refine ⟨hx, ?_⟩
      · have hx3 := (mem_unitSet.mp hx).2.2; omega
      · omega
    rw [hfilt, hcard1]
    have hne : D % 3 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, one_mul]
    push_cast; rfl

private lemma finset_sum_div_R {α : Type*} (s : Finset α) (f : α → ℝ) (c : ℝ) :
    (∑ x ∈ s, f x) / c = ∑ x ∈ s, f x / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

private lemma tendsto_finset_sum_R {α : Type*} (s : Finset α) (f : α → ℕ → ℝ) (L : α → ℝ)
    (h : ∀ x ∈ s, Filter.Tendsto (f x) Filter.atTop (nhds (L x))) :
    Filter.Tendsto (fun n => ∑ x ∈ s, f x n) Filter.atTop (nhds (∑ x ∈ s, L x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    simpa [Finset.sum_insert ha] using h1.add h2

/-- **Headline Theorem 2 (`theorem_WF5_perron_frobenius_schur_bound_and_character_limit`):**
1. **Exact Perron–Frobenius Eigenfunction `P_m 1 = λ_m · 1` (by pair-swap symmetry):**
   For every `m ≥ 1`, every `k ≤ m`, and every `y : ℤ` with `3 ∤ y`, the diagonal kernel sum of
   `c_{m,k}^* c_{m,k} 1` at `y` is independent of `y` and equals `(N_k(k) + N_k(k + 1)) / 2`.
2. **Exact Schur-Test Contraction on `V_prim(d)`:**
   For EVERY `m ≥ 1`, EVERY `d ≥ 1`, and EVERY `f ∈ V_prim(d)`:
   `normSqL2 (d + m) (A_op^[m] f) ≤ (lambdaQ m : ℝ) * normSqL2 d f`.
3. **Repaired Exact Primitive-Character Limit (`referee-447.md`):**
   For EVERY `m ≥ 1` and `d ≥ 2`, `charPrim d ∈ V_prim(d)` has `normSqL2 d (charPrim d) = 1`, and
   `Filter.Tendsto (fun d => normSqL2 (d + m) (A_op^[m] (charPrim d))) Filter.atTop (nhds (lambdaQ m : ℝ))`. -/
theorem theorem_WF5_perron_frobenius_schur_bound_and_character_limit :
    (∀ (m k : ℕ) (y : ℤ), y % 3 ≠ 0 →
      2 * (((wordsK m k).map fun w =>
        ((wordsK m k).filter fun w' =>
          wordOffset w % 3 ^ k == wordOffset w' % 3 ^ k &&
          decide ((y - (((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ))) % 3 ≠ 0)).length).sum) =
      pairColCount m k k + pairColCount m k (k + 1)) ∧
    (∀ (m d : ℕ) (f : ℤ → ℂ), InVPrim d f →
      normSqL2 (d + m) (A_op^[m] f) ≤ (lambdaQ m : ℝ) * normSqL2 d f) ∧
    (∀ (m : ℕ),
      (∀ d : ℕ, 2 ≤ d → InVPrim d (charPrim d) ∧ normSqL2 d (charPrim d) = 1) ∧
      Filter.Tendsto (fun d => normSqL2 (d + m) (A_op^[m] (charPrim d))) Filter.atTop (nhds (lambdaQ m : ℝ))) := by
  have hsum_lam : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), (lambdaLayerQ m k : ℝ) = (lambdaQ m : ℝ) := by
    intro m
    unfold lambdaLayerQ lambdaQ lambdaNum
    push_cast
    rw [← finset_sum_div_R]
  refine ⟨fun m k _ hy => pair_swap_constancy m k hy, ?_, ?_⟩
  · -- Part 2: Schur upper bound via orthogonal splitting + per-layer Schur bound
    intro m d f hf
    rw [theorem_WF5_layer_orthogonality_and_word_expansion.2.2.2 m d f hf]
    calc ∑ k ∈ Finset.range (m + 1), normSqL2 (d + k) (cLayer m k f)
        ≤ ∑ k ∈ Finset.range (m + 1), (lambdaLayerQ m k : ℝ) * normSqL2 d f :=
          Finset.sum_le_sum fun k _ => normSqL2_cLayer_le_schur hf.1 hf.2.1
      _ = (∑ k ∈ Finset.range (m + 1), (lambdaLayerQ m k : ℝ)) * normSqL2 d f :=
          (Finset.sum_mul _ _ _).symm
      _ = (lambdaQ m : ℝ) * normSqL2 d f := by rw [hsum_lam m]
  · -- Part 3: Repaired primitive additive character limit `lim_{d → ∞} = λ_m`
    intro m
    refine ⟨fun d hd => ⟨charPrim_inVPrim d hd, normSqL2_charPrim d (by omega)⟩, ?_⟩
    -- Prove per-layer Tendsto to `lambdaLayerQ m k` and sum over `k ∈ range (m + 1)`.
    have hlayer_lim : ∀ k ∈ Finset.range (m + 1),
        Filter.Tendsto (fun d => normSqL2 (d + k) (cLayer m k (charPrim d)))
          Filter.atTop (nhds (lambdaLayerQ m k : ℝ)) := by
      intro k _
      -- For `d ≥ 1`, simplify `normSqL2 (d + k) (cLayer m k (charPrim d))` using `card_unitSet_shift`.
      let termFn : List Bool → List Bool → ℕ → ℝ := fun w w' d =>
        if wordOffset w % 3 ^ k = wordOffset w' % 3 ^ k then
          let D : ℤ := ((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ)
          ((if D % 3 = 0 then (1 : ℝ) else 1 / 2)) * Real.cos (2 * Real.pi * (D : ℝ) / (3 : ℝ) ^ d)
        else 0
      let termLim : List Bool → List Bool → ℝ := fun w w' =>
        if wordOffset w % 3 ^ k = wordOffset w' % 3 ^ k then
          let D : ℤ := ((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ)
          if D % 3 = 0 then (1 : ℝ) else 1 / 2
        else 0
      have hterm_tend : ∀ w w', Filter.Tendsto (termFn w w') Filter.atTop (nhds (termLim w w')) := by
        intro w w'
        dsimp only [termFn, termLim]
        by_cases hmod : wordOffset w % 3 ^ k = wordOffset w' % 3 ^ k
        · simp only [hmod, ↓reduceIte]
          set D : ℤ := ((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ)
          have hpow_inf : Filter.Tendsto (fun d : ℕ => (3 : ℝ) ^ d) Filter.atTop Filter.atTop :=
            tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
          have hdiv0 : Filter.Tendsto (fun d : ℕ => 2 * Real.pi * (D : ℝ) / (3 : ℝ) ^ d)
              Filter.atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop hpow_inf
          have hcos1 : Filter.Tendsto (fun d : ℕ => Real.cos (2 * Real.pi * (D : ℝ) / (3 : ℝ) ^ d))
              Filter.atTop (nhds 1) := by
            have hc := (Real.continuous_cos.tendsto 0).comp hdiv0
            change Filter.Tendsto (fun d : ℕ => Real.cos (2 * Real.pi * (D : ℝ) / (3 : ℝ) ^ d))
              Filter.atTop (nhds (Real.cos 0)) at hc
            rwa [Real.cos_zero] at hc
          simpa using (tendsto_const_nhds (x := (if D % 3 = 0 then (1 : ℝ) else 1 / 2))).mul hcos1
        · simp only [hmod, ↓reduceIte]
          exact tendsto_const_nhds
      -- Sum `tendsto` over the finite list `wordsK m k × wordsK m k`.
      have hlist_tend : ∀ {α : Type} (xs : List α) (fn : α → ℕ → ℝ) (lim : α → ℝ),
          (∀ x ∈ xs, Filter.Tendsto (fn x) Filter.atTop (nhds (lim x))) →
          Filter.Tendsto (fun d => (xs.map fun x => fn x d).sum) Filter.atTop (nhds ((xs.map lim).sum)) := by
        intro α xs fn lim h
        induction xs with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons]
          exact (h a (by simp)).add (ih fun x hx => h x (by simp [hx]))
      have hdouble_tend :
          Filter.Tendsto
            (fun d => ((wordsK m k).map fun w => ((wordsK m k).map fun w' => termFn w w' d).sum).sum)
            Filter.atTop
            (nhds (((wordsK m k).map fun w => ((wordsK m k).map fun w' => termLim w w').sum).sum)) :=
        hlist_tend (wordsK m k)
          (fun w d => ((wordsK m k).map fun w' => termFn w w' d).sum)
          (fun w => ((wordsK m k).map fun w' => termLim w w').sum)
          fun w _ => hlist_tend (wordsK m k) (termFn w) (termLim w) fun w' _ => hterm_tend w w'
      -- Show the limit sum equals `((N_k(k) + N_k(k + 1)) / 2 : ℝ)`.
      have hlim_val :
          (((wordsK m k).map fun w => ((wordsK m k).map fun w' => termLim w w').sum).sum) =
          (((pairColCount m k k + pairColCount m k (k + 1)) / 2 : ℕ) : ℝ) := by
        have hev := pairColCount_sum_even m k
        suffices h2 : 2 * (((wordsK m k).map fun w => ((wordsK m k).map fun w' => termLim w w').sum).sum) =
            (pairColCount m k k : ℝ) + (pairColCount m k (k + 1) : ℝ) by
          obtain ⟨q, hq⟩ := hev
          have hqR : (pairColCount m k k : ℝ) + (pairColCount m k (k + 1) : ℝ) = 2 * (q : ℝ) := by
            exact_mod_cast hq
          have hdiv : (pairColCount m k k + pairColCount m k (k + 1)) / 2 = q := by omega
          rw [hdiv]; linarith
        have hmul2 : ∀ (L : List (List Bool)) (u : List Bool → ℝ),
            2 * (L.map u).sum = (L.map fun x => 2 * u x).sum := by
          intro L u; induction L with
          | nil => simp
          | cons a as ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]
        have hadd_l : ∀ (L : List (List Bool)) (u v : List Bool → ℝ),
            (L.map fun x => u x + v x).sum = (L.map u).sum + (L.map v).sum := by
          intro L u v; induction L with
          | nil => simp
          | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring
        have hlen_R : ∀ (L : List (List Bool)) (P : List Bool → Bool),
            ((L.filter P).length : ℝ) = (L.map fun x => if P x then (1 : ℝ) else 0).sum := by
          intro L P; induction L with
          | nil => simp
          | cons a as ih =>
            simp only [List.filter_cons, List.map_cons, List.sum_cons]
            by_cases hP : P a = true
            · simp [hP, ih]; ring
            · simp [hP, ih]
        have hsum_nat : ∀ (L : List (List Bool)) (u : List Bool → ℕ),
            (((L.map u).sum : ℕ) : ℝ) = (L.map fun x => (u x : ℝ)).sum := by
          intro L u; induction L with
          | nil => simp
          | cons a as ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
        rw [hmul2]
        have hpt : ∀ w ∈ wordsK m k,
            2 * ((wordsK m k).map fun w' => termLim w w').sum =
            ((wordsK m k).map fun w' =>
              (if wordOffset w % 3 ^ k = wordOffset w' % 3 ^ k then (1 : ℝ) else 0) +
              (if wordOffset w % 3 ^ (k + 1) = wordOffset w' % 3 ^ (k + 1) then (1 : ℝ) else 0)).sum := by
          intro w _
          rw [hmul2]
          congr 1; refine List.map_congr_left fun w' _ => ?_
          dsimp only [termLim]
          by_cases hk : wordOffset w % 3 ^ k = wordOffset w' % 3 ^ k
          · simp only [hk, ↓reduceIte]
            set D : ℤ := ((wordOffset w' : ℤ) - (wordOffset w : ℤ)) / (3 ^ k : ℤ)
            have hD_mul : (3 ^ k : ℤ) * D = (wordOffset w' : ℤ) - (wordOffset w : ℤ) := by
              have hZ : (wordOffset w : ℤ) % (3 ^ k : ℤ) = (wordOffset w' : ℤ) % (3 ^ k : ℤ) := by exact_mod_cast hk
              exact Int.mul_ediv_cancel' (int_dvd_sub_of_emod_eq hZ.symm)
            have hiff : D % 3 = 0 ↔ wordOffset w % 3 ^ (k + 1) = wordOffset w' % 3 ^ (k + 1) := by
              constructor
              · intro h0
                obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h0
                have hdvd : (3 ^ (k + 1) : ℤ) ∣ ((wordOffset w' : ℤ) - (wordOffset w : ℤ)) :=
                  ⟨q, by rw [pow_succ, ← hD_mul, hq]; ring⟩
                have hZ : (wordOffset w : ℤ) % (3 ^ (k + 1) : ℤ) = (wordOffset w' : ℤ) % (3 ^ (k + 1) : ℤ) :=
                  (int_emod_eq_of_dvd_sub hdvd).symm
                exact_mod_cast hZ
              · intro hk1
                have hZ : (wordOffset w : ℤ) % (3 ^ (k + 1) : ℤ) = (wordOffset w' : ℤ) % (3 ^ (k + 1) : ℤ) := by
                  exact_mod_cast hk1
                obtain ⟨q, hq⟩ := int_dvd_sub_of_emod_eq hZ.symm
                have h3k_pos : (0 : ℤ) < 3 ^ k := by positivity
                have hD3q : D = 3 * q := by
                  have : (3 ^ k : ℤ) * D = (3 ^ k : ℤ) * (3 * q) := by rw [hD_mul, hq, pow_succ]; ring
                  exact mul_left_cancel₀ (ne_of_gt h3k_pos) this
                omega
            by_cases hD0 : D % 3 = 0
            · have hk1 := hiff.mp hD0; simp [hD0, hk1]; norm_num
            · have hk1 := mt hiff.mpr hD0; simp [hD0, hk1]
          · have hk1 : wordOffset w % 3 ^ (k + 1) ≠ wordOffset w' % 3 ^ (k + 1) := by
              intro heq
              have hdiv : 3 ^ k ∣ 3 ^ (k + 1) := pow_dvd_pow 3 (by omega)
              have h1 := Nat.mod_mod_of_dvd (wordOffset w) hdiv
              have h2 := Nat.mod_mod_of_dvd (wordOffset w') hdiv
              rw [heq] at h1; exact hk (by omega)
            simp [hk, hk1]
        rw [List.map_congr_left hpt]
        simp_rw [hadd_l]
        unfold pairColCount
        rw [hsum_nat, hsum_nat]
        congr 1 <;> [congr 1; congr 1] <;> refine List.map_congr_left fun w _ => ?_ <;>
          (rw [hlen_R]; congr 1; refine List.map_congr_left fun w' _ => by simp)
      have hscaled : Filter.Tendsto
          (fun d => ((3 : ℝ) ^ (2 * m - k) / (16 : ℝ) ^ m) *
            ((wordsK m k).map fun w => ((wordsK m k).map fun w' => termFn w w' d).sum).sum)
          Filter.atTop (nhds (lambdaLayerQ m k : ℝ)) := by
        have h1 := (tendsto_const_nhds (x := (3 : ℝ) ^ (2 * m - k) / (16 : ℝ) ^ m)).mul hdouble_tend
        rw [hlim_val] at h1
        have hEq : ((3 : ℝ) ^ (2 * m - k) / (16 : ℝ) ^ m) *
            (((pairColCount m k k + pairColCount m k (k + 1)) / 2 : ℕ) : ℝ) = (lambdaLayerQ m k : ℝ) := by
          unfold lambdaLayerQ; push_cast; ring
        rwa [hEq] at h1
      refine hscaled.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with d hd
      rw [normSqL2_cLayer_charPrim m k d hd]
      congr 1
      have hmul_listR : ∀ (c : ℝ) (L : List ℝ), c * L.sum = (L.map (c * ·)).sum := by
        intro c L; induction L with
        | nil => simp
        | cons a as ih => simp only [List.sum_cons, List.map_cons, mul_add, ih]
      rw [hmul_listR, List.map_map]
      congr 1; refine List.map_congr_left fun w _ => ?_
      simp only [Function.comp_apply, hmul_listR, List.map_map]
      congr 1; refine List.map_congr_left fun w' _ => ?_
      simp only [Function.comp_apply, termFn]
      by_cases hmod : wordOffset w % 3 ^ k = wordOffset w' % 3 ^ k
      · simp only [hmod, ↓reduceIte]
        rw [card_unitSet_shift d hd]
        have hpos : (0 : ℝ) < (3 : ℝ) ^ (d - 1) := by positivity
        split_ifs <;> field_simp [ne_of_gt hpos]
      · simp only [hmod, ↓reduceIte, mul_zero]
    -- Combine layer limits via `tendsto_finset_sum` + `theorem_WF5_layer_orthogonality_and_word_expansion`.
    have hsum_tend := tendsto_finset_sum_R (Finset.range (m + 1))
      (fun k d => normSqL2 (d + k) (cLayer m k (charPrim d))) (fun k => (lambdaLayerQ m k : ℝ)) hlayer_lim
    rw [hsum_lam m] at hsum_tend
    refine hsum_tend.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with d hd
    exact (theorem_WF5_layer_orthogonality_and_word_expansion.2.2.2 m d (charPrim d) (charPrim_inVPrim d hd)).symm

/-! ============================================================================================
## SECTION 4 — PURE-KERNEL `decide` CERTIFICATION OF EXACT RATIONAL `λ_1..λ_9` (THEOREM 3)
============================================================================================ -/

private def pairEqNat (xs : List ℕ) : ℕ :=
  (xs.map fun a => (xs.filter fun b => a == b).length).sum

private lemma pairColCount_eq_pairEqNat (m k i : ℕ) :
    pairColCount m k i = pairEqNat ((wordsK m k).map fun w => wordOffset w % 3 ^ i) := by
  unfold pairColCount pairEqNat
  rw [List.map_map]
  congr 1; refine List.map_congr_left fun w _ => ?_
  simp only [Function.comp_apply, List.filter_map, List.length_map]
  rfl

private lemma pairEqNat_eq_sum_range (xs : List ℕ) (N : ℕ) (hxs : ∀ x ∈ xs, x < N) :
    pairEqNat xs = ∑ y ∈ Finset.range N, ((xs.filter (fun x => y == x)).length) ^ 2 := by
  let cnt : ℕ → ℕ := fun r => (xs.filter (fun x => r == x)).length
  have h1 : ∀ (L : List ℕ), (∀ x ∈ L, x < N) →
      (L.map fun a => (xs.filter (fun b => a == b)).length).sum =
      ∑ r ∈ Finset.range N, (L.filter (fun x => r == x)).length * cnt r := by
    intro L hL
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ih (fun x hx => hL x (by simp [hx]))]
      have haB : a ∈ Finset.range N := Finset.mem_range.mpr (hL a (by simp))
      have hsplit : ∑ r ∈ Finset.range N, (if (r == a) = true then a :: as.filter (fun x => r == x)
          else as.filter (fun x => r == x)).length * cnt r =
          (∑ r ∈ Finset.range N, if r = a then cnt r else 0) +
          ∑ r ∈ Finset.range N, (as.filter (fun x => r == x)).length * cnt r := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hra : r = a
        · simp [hra]; ring
        · simp [hra]
      rw [hsplit, Finset.sum_ite_eq' (Finset.range N) a cnt]
      simp only [haB, ↓reduceIte]
      rfl
  unfold pairEqNat
  rw [h1 xs hxs]
  refine Finset.sum_congr rfl fun r _ => by rw [sq]

/-- Direct Pascal-triangle construction of `wordOffset` lists for length-`m`, `k`-branch words. -/
private def offsetsK : ℕ → ℕ → List ℕ
  | 0, 0 => [0]
  | 0, _ + 1 => []
  | m + 1, 0 => offsetsK m 0
  | m + 1, k + 1 => offsetsK m (k + 1) ++ (offsetsK m k).map (fun c => 2 ^ m + 3 * c)

private lemma offsetsK_eq (m k : ℕ) : offsetsK m k = (wordsK m k).map wordOffset := by
  have hlen_all : ∀ n, ∀ u ∈ allWords n, u.length = n := by
    intro n; induction n with
    | zero => intro u hu; simp [allWords] at hu; rw [hu]; rfl
    | succ n ih =>
      intro u hu
      simp only [allWords, List.mem_append, List.mem_map] at hu
      rcases hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;> simp [ih v hv]
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => rfl
  | succ m ih =>
    unfold wordsK
    simp only [allWords, List.filter_append, List.map_append, List.filter_map, List.map_map]
    cases k with
    | zero =>
      have h1 : (allWords m).filter ((fun w => w.count true == 0) ∘ fun x => false :: x) = wordsK m 0 := by
        unfold wordsK; refine List.filter_congr fun w _ => by simp
      have h2 : (allWords m).filter ((fun w => w.count true == 0) ∘ fun x => true :: x) = [] := by
        rw [List.filter_eq_nil_iff]; intro w _; simp
      rw [h1, h2, List.map_nil, List.append_nil]
      simp only [offsetsK, ih 0]
      refine List.map_congr_left fun w _ => rfl
    | succ k =>
      have h1 : (allWords m).filter ((fun w => w.count true == k + 1) ∘ fun x => false :: x) = wordsK m (k + 1) := by
        unfold wordsK; refine List.filter_congr fun w _ => by simp
      have h2 : (allWords m).filter ((fun w => w.count true == k + 1) ∘ fun x => true :: x) = wordsK m k := by
        unfold wordsK; refine List.filter_congr fun w _ => by simp
      rw [h1, h2]
      simp only [offsetsK, ih (k + 1), ih k, List.map_map]
      congr 1
      refine List.map_congr_left fun w hw => ?_
      simp only [wordsK, List.mem_filter] at hw
      simp only [Function.comp_apply, wordOffset, hlen_all m w hw.1]

/-- Balanced binary tree of `ℕ` offsets (depth `≤ m`), keeping kernel recursion depth `O(m)` under
default kernel recursion depth). -/
private inductive NatTree where
  | empty : NatTree
  | leaf : ℕ → NatTree
  | node : NatTree → NatTree → NatTree

private def NatTree.map (f : ℕ → ℕ) : NatTree → NatTree
  | .empty => .empty
  | .leaf x => .leaf (f x)
  | .node l r => .node (l.map f) (r.map f)

private def NatTree.toList : NatTree → List ℕ
  | .empty => []
  | .leaf x => [x]
  | .node l r => l.toList ++ r.toList

private lemma NatTree.toList_map (f : ℕ → ℕ) (tr : NatTree) :
    (tr.map f).toList = tr.toList.map f := by
  induction tr with
  | empty => rfl
  | leaf x => rfl
  | node l r ihl ihr => simp only [NatTree.map, NatTree.toList, List.map_append, ihl, ihr]

private def offsetsTree : ℕ → ℕ → NatTree
  | 0, 0 => .leaf 0
  | 0, _ + 1 => .empty
  | m + 1, 0 => offsetsTree m 0
  | m + 1, k + 1 => .node (offsetsTree m (k + 1)) ((offsetsTree m k).map (fun c => 2 ^ m + 3 * c))

private lemma offsetsTree_toList (m k : ℕ) : (offsetsTree m k).toList = offsetsK m k := by
  induction m generalizing k with
  | zero => cases k <;> rfl
  | succ m ih =>
    cases k with
    | zero => exact ih 0
    | succ k => simp only [offsetsTree, offsetsK, NatTree.toList, NatTree.toList_map, ih]

/-- Fixed-bit-width binary radix trie (depth `b = 16`, covering `3^10 = 59049 < 65536 = 2^16`).
Pure structural recursion of depth `≤ 16`, guaranteeing `O(m + b)` kernel recursion depth for `decide`. -/
private inductive Trie where
  | empty : Trie
  | leaf : ℕ → Trie
  | branch : Trie → Trie → Trie

private def Trie.singleton : ℕ → ℕ → Trie
  | 0, _ => .leaf 1
  | b + 1, x =>
      if x % 2 = 0 then .branch (Trie.singleton b (x / 2)) .empty
      else .branch .empty (Trie.singleton b (x / 2))

private def Trie.merge : Trie → Trie → Trie
  | .empty, t => t
  | t, .empty => t
  | .leaf a, .leaf b => .leaf (a + b)
  | .branch l₁ r₁, .branch l₂ r₂ => .branch (Trie.merge l₁ l₂) (Trie.merge r₁ r₂)
  | t, _ => t

private def Trie.get : ℕ → Trie → ℕ → ℕ
  | _, .empty, _ => 0
  | 0, .leaf c, _ => c
  | b + 1, .branch l r, x => if x % 2 = 0 then Trie.get b l (x / 2) else Trie.get b r (x / 2)
  | _, _, _ => 0

private def Trie.sumSq : ℕ → Trie → ℕ
  | _, .empty => 0
  | 0, .leaf c => c * c
  | b + 1, .branch l r => Trie.sumSq b l + Trie.sumSq b r
  | _, _ => 0

private def Trie.WF : ℕ → Trie → Prop
  | _, .empty => True
  | 0, .leaf _ => True
  | b + 1, .branch l r => Trie.WF b l ∧ Trie.WF b r
  | _, _ => False

private def Trie.ofTree (b : ℕ) : NatTree → Trie
  | .empty => .empty
  | .leaf x => Trie.singleton b x
  | .node l r => Trie.merge (Trie.ofTree b l) (Trie.ofTree b r)

private lemma Trie.wf_singleton (b : ℕ) : ∀ x : ℕ, Trie.WF b (Trie.singleton b x) := by
  induction b with
  | zero => intro _; trivial
  | succ b ih =>
    intro x
    by_cases h : x % 2 = 0 <;> simp [Trie.singleton, Trie.WF, h, ih]

private lemma Trie.wf_merge {b : ℕ} :
    ∀ {t₁ t₂ : Trie}, Trie.WF b t₁ → Trie.WF b t₂ → Trie.WF b (Trie.merge t₁ t₂) := by
  induction b with
  | zero =>
    intro t₁ t₂ h₁ h₂
    cases t₁ <;> cases t₂ <;> simp [Trie.WF, Trie.merge] at h₁ h₂ ⊢
  | succ b ih =>
    intro t₁ t₂ h₁ h₂
    cases t₁ <;> cases t₂ <;> simp [Trie.WF, Trie.merge] at h₁ h₂ ⊢
    · exact h₂
    · exact h₁
    · exact ⟨ih h₁.1 h₂.1, ih h₁.2 h₂.2⟩

private lemma Trie.wf_ofTree (b : ℕ) (tr : NatTree) : Trie.WF b (Trie.ofTree b tr) := by
  induction tr with
  | empty => simp [Trie.ofTree, Trie.WF]
  | leaf x => exact Trie.wf_singleton b x
  | node l r ihl ihr => exact Trie.wf_merge ihl ihr

private lemma Trie.get_singleton (b : ℕ) :
    ∀ x y : ℕ, x < 2 ^ b → y < 2 ^ b →
      Trie.get b (Trie.singleton b x) y = if y = x then 1 else 0 := by
  induction b with
  | zero =>
    intro x y hx hy
    have hxy : y = x := by simp at hx hy; omega
    simp [Trie.singleton, Trie.get, hxy]
  | succ b ih =>
    intro x y hx hy
    have hx' : x / 2 < 2 ^ b := by rw [pow_succ] at hx; omega
    have hy' : y / 2 < 2 ^ b := by rw [pow_succ] at hy; omega
    simp only [Trie.singleton]
    by_cases hx2 : x % 2 = 0 <;> by_cases hy2 : y % 2 = 0
    · simp only [hx2, hy2, ↓reduceIte, Trie.get]
      rw [ih (x / 2) (y / 2) hx' hy']
      by_cases hdiv : y / 2 = x / 2
      · have hxy : y = x := by omega
        simp [hxy]
      · have hxy : y ≠ x := by omega
        simp [hdiv, hxy]
    · simp only [hx2, hy2, ↓reduceIte, Trie.get]
      have hxy : y ≠ x := by omega
      simp [hxy]
    · simp only [hx2, hy2, ↓reduceIte, Trie.get]
      have hxy : y ≠ x := by omega
      simp [hxy]
    · simp only [hx2, hy2, ↓reduceIte, Trie.get]
      rw [ih (x / 2) (y / 2) hx' hy']
      by_cases hdiv : y / 2 = x / 2
      · have hxy : y = x := by omega
        simp [hxy]
      · have hxy : y ≠ x := by omega
        simp [hdiv, hxy]

private lemma Trie.get_merge {b : ℕ} :
    ∀ {t₁ t₂ : Trie}, Trie.WF b t₁ → Trie.WF b t₂ → ∀ y : ℕ,
      Trie.get b (Trie.merge t₁ t₂) y = Trie.get b t₁ y + Trie.get b t₂ y := by
  induction b with
  | zero =>
    intro t₁ t₂ h₁ h₂ y
    cases t₁ <;> cases t₂ <;> simp [Trie.WF, Trie.merge, Trie.get] at h₁ h₂ ⊢
  | succ b ih =>
    intro t₁ t₂ h₁ h₂ y
    cases t₁ <;> cases t₂ <;> simp [Trie.WF, Trie.merge, Trie.get] at h₁ h₂ ⊢
    split_ifs
    · exact ih h₁.1 h₂.1 (y / 2)
    · exact ih h₁.2 h₂.2 (y / 2)

private lemma Trie.get_ofTree (b : ℕ) (tr : NatTree) (htr : ∀ x ∈ tr.toList, x < 2 ^ b)
    (y : ℕ) (hy : y < 2 ^ b) :
    Trie.get b (Trie.ofTree b tr) y = (tr.toList.filter (fun x => y == x)).length := by
  induction tr with
  | empty => simp [Trie.ofTree, Trie.get, NatTree.toList]
  | leaf x =>
    have hx : x < 2 ^ b := htr x (by simp [NatTree.toList])
    simp only [Trie.ofTree, NatTree.toList, List.filter_cons, List.filter_nil]
    rw [Trie.get_singleton b x y hx hy]
    by_cases h : y = x <;> simp [h]
  | node l r ihl ihr =>
    simp only [Trie.ofTree, NatTree.toList, List.filter_append, List.length_append]
    rw [Trie.get_merge (Trie.wf_ofTree b l) (Trie.wf_ofTree b r) y,
      ihl (fun x hx => htr x (by simp [NatTree.toList, hx])),
      ihr (fun x hx => htr x (by simp [NatTree.toList, hx]))]

private lemma Trie.sumSq_eq_sum (b : ℕ) :
    ∀ t : Trie, Trie.WF b t →
      Trie.sumSq b t = ∑ y ∈ Finset.range (2 ^ b), (Trie.get b t y) ^ 2 := by
  induction b with
  | zero =>
    intro t ht
    cases t <;> simp [Trie.WF, Trie.sumSq, Trie.get, sq] at ht ⊢
  | succ b ih =>
    intro t ht
    have hsplit : ∀ f : ℕ → ℕ,
        ∑ y ∈ Finset.range (2 ^ (b + 1)), f y =
        (∑ q ∈ Finset.range (2 ^ b), f (2 * q)) + (∑ q ∈ Finset.range (2 ^ b), f (2 * q + 1)) := by
      intro f
      have hdisj : Disjoint ((Finset.range (2 ^ b)).image (fun q => 2 * q))
          ((Finset.range (2 ^ b)).image (fun q => 2 * q + 1)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_image, Finset.mem_range] at hx1 hx2
        obtain ⟨q₁, _, rfl⟩ := hx1
        obtain ⟨q₂, _, h⟩ := hx2
        omega
      have hunion : Finset.range (2 ^ (b + 1)) =
          ((Finset.range (2 ^ b)).image (fun q => 2 * q)) ∪
          ((Finset.range (2 ^ b)).image (fun q => 2 * q + 1)) := by
        ext y
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
        rw [pow_succ]
        constructor
        · intro hy
          by_cases h2 : y % 2 = 0
          · left; exact ⟨y / 2, by omega, by omega⟩
          · right; exact ⟨y / 2, by omega, by omega⟩
        · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) <;> omega
      rw [hunion, Finset.sum_union hdisj,
        Finset.sum_image (fun _ _ _ _ h => by omega),
        Finset.sum_image (fun _ _ _ _ h => by omega)]
    cases t with
    | empty => simp [Trie.sumSq, Trie.get]
    | leaf _ => simp [Trie.WF] at ht
    | branch l r =>
      simp only [Trie.WF] at ht
      rw [Trie.sumSq, ih l ht.1, ih r ht.2, hsplit]
      congr 1
      · refine Finset.sum_congr rfl fun q _ => ?_
        have h1 : (2 * q) % 2 = 0 := by omega
        have h2 : (2 * q) / 2 = q := by omega
        simp only [Trie.get, h1, h2, ↓reduceIte]
      · refine Finset.sum_congr rfl fun q _ => ?_
        have h1 : (2 * q + 1) % 2 ≠ 0 := by omega
        have h2 : (2 * q + 1) / 2 = q := by omega
        simp only [Trie.get, h1, h2, ↓reduceIte]

private lemma Trie.sumSq_ofTree_mod (m k i : ℕ) (hi : 3 ^ i ≤ 2 ^ 16) :
    Trie.sumSq 16 (Trie.ofTree 16 ((offsetsTree m k).map (· % 3 ^ i))) = pairColCount m k i := by
  have hlt : ∀ x ∈ ((offsetsTree m k).map (· % 3 ^ i)).toList, x < 2 ^ 16 := by
    intro x hx
    rw [NatTree.toList_map, List.mem_map] at hx
    obtain ⟨c, _, rfl⟩ := hx
    exact lt_of_lt_of_le (Nat.mod_lt c (by positivity)) hi
  rw [Trie.sumSq_eq_sum 16 _ (Trie.wf_ofTree 16 _)]
  have hcongr : ∑ y ∈ Finset.range (2 ^ 16),
      (Trie.get 16 (Trie.ofTree 16 ((offsetsTree m k).map (· % 3 ^ i))) y) ^ 2 =
      ∑ y ∈ Finset.range (2 ^ 16),
      ((((offsetsTree m k).map (· % 3 ^ i)).toList.filter (fun x => y == x)).length) ^ 2 :=
    Finset.sum_congr rfl fun y hy => by
      rw [Trie.get_ofTree 16 _ hlt y (Finset.mem_range.mp hy)]
  rw [hcongr, ← pairEqNat_eq_sum_range _ (2 ^ 16) hlt, NatTree.toList_map, offsetsTree_toList,
    offsetsK_eq, List.map_map, pairColCount_eq_pairEqNat]
  rfl

/-- Fast computable `lambdaNum` using balanced `offsetsTree` + 16-bit radix `Trie`
(total kernel recursion depth `≤ 30`, well below the default kernel recursion depth limit). -/
private def fastLambdaNum (m : ℕ) : ℕ :=
  ((List.range (m + 1)).map fun k =>
    let tr := offsetsTree m k
    let n1 := Trie.sumSq 16 (Trie.ofTree 16 (tr.map (· % 3 ^ k)))
    let n2 := Trie.sumSq 16 (Trie.ofTree 16 (tr.map (· % 3 ^ (k + 1))))
    3 ^ (2 * m - k) * ((n1 + n2) / 2)).sum

private lemma lambdaNum_eq_fastLambdaNum (m : ℕ) (hm : m ≤ 9) : lambdaNum m = fastLambdaNum m := by
  unfold lambdaNum fastLambdaNum
  have hrange : ∀ n (g : ℕ → ℕ), ∑ k ∈ Finset.range n, g k = ((List.range n).map g).sum := by
    intro n g
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]
      simp
  rw [hrange]
  congr 1; refine List.map_congr_left fun k hk => ?_
  have hk_le : k ≤ 9 := by have := List.mem_range.mp hk; omega
  have hpow1 : 3 ^ k ≤ 2 ^ 16 := le_trans (Nat.pow_le_pow_right (by omega) hk_le) (by decide)
  have hpow2 : 3 ^ (k + 1) ≤ 2 ^ 16 := le_trans (Nat.pow_le_pow_right (by omega) (show k + 1 ≤ 10 by omega)) (by decide)
  simp only [Trie.sumSq_ofTree_mod m k k hpow1, Trie.sumSq_ofTree_mod m k (k + 1) hpow2]

private theorem fastLambdaNum_1 : fastLambdaNum 1 = 12 := by decide
private theorem fastLambdaNum_2 : fastLambdaNum 2 = 144 := by decide
private theorem fastLambdaNum_3 : fastLambdaNum 3 = 1971 := by decide
private theorem fastLambdaNum_4 : fastLambdaNum 4 = 26568 := by decide
private theorem fastLambdaNum_5 : fastLambdaNum 5 = 373491 := by decide
private theorem fastLambdaNum_6 : fastLambdaNum 6 = 5177358 := by decide
private theorem fastLambdaNum_7 : fastLambdaNum 7 = 76260690 := by decide
private theorem fastLambdaNum_8 : fastLambdaNum 8 = 1121740731 := by decide
private theorem fastLambdaNum_9 : fastLambdaNum 9 = 16783103610 := by decide

/-- **Headline Theorem 3 (`theorem_WF5_exact_rational_lambda_1_to_9`):**
Pure-kernel-`decide` certification of the exact rational Schur norms `λ_1 .. λ_9`:
- `λ_1 = 3 / 4`, `λ_2 = 9 / 16`, `λ_3 = 1971 / 4096`, `λ_4 = 3321 / 8192`,
  `λ_5 = 373491 / 1048576`, `λ_6 = 2588679 / 8388608`, `λ_7 = 38130345 / 134217728`,
  `λ_8 = 1121740731 / 4294967296`, `λ_9 = 8391551805 / 34359738368 = 16783103610 / 68719476736`;
- in particular `λ_9 < 1 / 4`, hence `√λ_9 < 1 / 2`. -/
theorem theorem_WF5_exact_rational_lambda_1_to_9 :
    lambdaQ 1 = 3 / 4 ∧
    lambdaQ 2 = 9 / 16 ∧
    lambdaQ 3 = 1971 / 4096 ∧
    lambdaQ 4 = 3321 / 8192 ∧
    lambdaQ 5 = 373491 / 1048576 ∧
    lambdaQ 6 = 2588679 / 8388608 ∧
    lambdaQ 7 = 38130345 / 134217728 ∧
    lambdaQ 8 = 1121740731 / 4294967296 ∧
    lambdaQ 9 = 8391551805 / 34359738368 ∧
    (lambdaQ 9 : ℝ) < 1 / 4 ∧
    Real.sqrt (lambdaQ 9 : ℝ) < 1 / 2 := by
  have h1 : lambdaQ 1 = 3 / 4 := by unfold lambdaQ; rw [lambdaNum_eq_fastLambdaNum 1 (by omega), fastLambdaNum_1]; norm_num
  have h2 : lambdaQ 2 = 9 / 16 := by unfold lambdaQ; rw [lambdaNum_eq_fastLambdaNum 2 (by omega), fastLambdaNum_2]; norm_num
  have h3 : lambdaQ 3 = 1971 / 4096 := by unfold lambdaQ; rw [lambdaNum_eq_fastLambdaNum 3 (by omega), fastLambdaNum_3]; norm_num
  have h4 : lambdaQ 4 = 3321 / 8192 := by unfold lambdaQ; rw [lambdaNum_eq_fastLambdaNum 4 (by omega), fastLambdaNum_4]; norm_num
  have h5 : lambdaQ 5 = 373491 / 1048576 := by unfold lambdaQ; rw [lambdaNum_eq_fastLambdaNum 5 (by omega), fastLambdaNum_5]; norm_num
  have h6 : lambdaQ 6 = 2588679 / 8388608 := by unfold lambdaQ; rw [lambdaNum_eq_fastLambdaNum 6 (by omega), fastLambdaNum_6]; norm_num
  have h7 : lambdaQ 7 = 38130345 / 134217728 := by unfold lambdaQ; rw [lambdaNum_eq_fastLambdaNum 7 (by omega), fastLambdaNum_7]; norm_num
  have h8 : lambdaQ 8 = 1121740731 / 4294967296 := by unfold lambdaQ; rw [lambdaNum_eq_fastLambdaNum 8 (by omega), fastLambdaNum_8]; norm_num
  have h9 : lambdaQ 9 = 8391551805 / 34359738368 := by unfold lambdaQ; rw [lambdaNum_eq_fastLambdaNum 9 (by omega), fastLambdaNum_9]; norm_num
  have h9lt : (lambdaQ 9 : ℝ) < 1 / 4 := by rw [h9]; norm_num
  have hsq : Real.sqrt (lambdaQ 9 : ℝ) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h9lt, hsq⟩

/-! ============================================================================================
## SECTION 5 — EXACT 1-STEP `L²` EVOLUTION & UNCONDITIONAL INCREMENT BOUND (THEOREM 4)
============================================================================================ -/

/-- Exact 1-step `L²` evolution operator `(τ f)(y) = f(3 y + 1)`. -/
def tauOp (f : ℤ → ℂ) (y : ℤ) : ℂ := f (3 * y + 1)

private lemma normSqL2_S_op {d : ℕ} (hd : 1 ≤ d) {f : ℤ → ℂ} (hf : IsUnitPer d f) :
    normSqL2 d (S_op f) = normSqL2 d f := by
  have h := ip_wordOp_pair (m := 1) (k := 0) hd (w := [false]) (w' := [false]) rfl rfl rfl rfl hf
  have hword : wordOp [false] f = fun x => ((3 : ℂ) / 4) * S_op f x := rfl
  simp only [add_zero, hword, wordOffset, pow_zero, Nat.mod_one, ↓reduceIte, sub_self, Int.zero_ediv,
    sub_zero] at h
  have hU : ∀ y ∈ unitSet d, (if y % 3 ≠ 0 then starRingEnd ℂ (f y) * f y else 0) =
      starRingEnd ℂ (f y) * f y := by
    intro y hy
    have hy3 : y % 3 ≠ 0 := (mem_unitSet.mp hy).2.2
    simp [hy3]
  rw [Finset.sum_congr rfl hU] at h
  have hLHS : ip d (fun x => ((3 : ℂ) / 4) * S_op f x) (fun x => ((3 : ℂ) / 4) * S_op f x) =
      ((9 : ℂ) / 16) * (normSqL2 d (S_op f) : ℂ) := by
    rw [normSqL2_eq_ip]
    unfold ip
    have hsum : ∑ x ∈ unitSet d,
        starRingEnd ℂ (((3 : ℂ) / 4) * S_op f x) * (((3 : ℂ) / 4) * S_op f x) =
        ((9 : ℂ) / 16) * ∑ x ∈ unitSet d, starRingEnd ℂ (S_op f x) * S_op f x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_mul, map_div₀, map_ofNat, map_ofNat]
      ring
    rw [hsum]; ring
  rw [hLHS] at h
  have hRHS : ((3 : ℂ) ^ (2 * 1 - 0) / (16 : ℂ) ^ 1) *
      ((1 : ℂ) / (2 * (3 : ℂ) ^ (d - 1)) * ∑ y ∈ unitSet d, starRingEnd ℂ (f y) * f y) =
      ((9 : ℂ) / 16) * (normSqL2 d f : ℂ) := by
    rw [normSqL2_eq_ip]; unfold ip; norm_num
  rw [hRHS] at h
  have hcancel : (normSqL2 d (S_op f) : ℂ) = (normSqL2 d f : ℂ) :=
    mul_left_cancel₀ (by norm_num : ((9 : ℂ) / 16) ≠ 0) h
  exact Complex.ofReal_injective hcancel

private lemma normSqL2_B_op {d : ℕ} (hd : 1 ≤ d) {f : ℤ → ℂ} (hf : IsUnitPer d f) :
    normSqL2 (d + 1) (B_op f) = (3 / 16 : ℝ) * normSqL2 d f := by
  have h := ip_wordOp_pair (m := 1) (k := 1) hd (w := [true]) (w' := [true]) rfl rfl rfl rfl hf
  have hword : wordOp [true] f = B_op f := rfl
  rw [hword, ← normSqL2_eq_ip] at h
  simp only [wordOffset, List.length_nil, pow_zero, mul_zero, add_zero, pow_one, ↓reduceIte,
    sub_self, Int.zero_ediv, sub_zero] at h
  have hU : ∀ y ∈ unitSet d, (if y % 3 ≠ 0 then starRingEnd ℂ (f y) * f y else 0) =
      starRingEnd ℂ (f y) * f y := by
    intro y hy
    have hy3 : y % 3 ≠ 0 := (mem_unitSet.mp hy).2.2
    simp [hy3]
  rw [Finset.sum_congr rfl hU] at h
  have hRHS : ((3 : ℂ) ^ (2 * 1 - 1) / (16 : ℂ)) *
      ((1 : ℂ) / (2 * (3 : ℂ) ^ (d - 1)) * ∑ y ∈ unitSet d, starRingEnd ℂ (f y) * f y) =
      (((3 / 16 : ℝ) * normSqL2 d f : ℝ) : ℂ) := by
    push_cast; rw [normSqL2_eq_ip]; unfold ip; norm_num
  rw [hRHS] at h
  exact Complex.ofReal_injective h

private lemma ip_S_op_B_op {d : ℕ} (hd : 1 ≤ d) {f : ℤ → ℂ} (hf : IsUnitPer d f) :
    ip (d + 1) (S_op f) (B_op f) = ((1 : ℂ) / 4) * ip d (tauOp f) f := by
  unfold ip
  have hden : (2 * (3 : ℂ) ^ (d + 1 - 1)) = 3 * (2 * (3 : ℂ) ^ (d - 1)) := by
    rw [show d + 1 - 1 = (d - 1) + 1 by omega, pow_succ']; ring
  -- Bijection between `y ∈ unitSet d` and `{x ∈ unitSet (d+1) | x % 9 ∈ {2, 8}}` via `x = ((3y + 1) * inv2) mod 3^(d+1)`.
  set S28 : Finset ℤ := (unitSet (d + 1)).filter fun x => x % 9 = 2 ∨ x % 9 = 8
  have hfilt : ∑ x ∈ unitSet (d + 1), starRingEnd ℂ (S_op f x) * B_op f x =
      ((3 : ℂ) / 4) * ∑ x ∈ S28, starRingEnd ℂ (f (2 * x)) * f ((2 * x - 1) / 3) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold S_op B_op
    split_ifs <;> ring
  rw [hfilt]
  set M : ℕ := 3 ^ (d + 1)
  have hM_odd : M % 2 = 1 := by
    dsimp only [M]
    clear * -
    induction (d + 1) with
    | zero => simp
    | succ k ih => rw [pow_succ]; omega
  let half : ℤ → ℤ := fun n => if n % 2 = 0 then (n / 2) % (M : ℤ) else ((n + (M : ℤ)) / 2) % (M : ℤ)
  have h2half : ∀ n : ℤ, (2 * half n) % (M : ℤ) = n % (M : ℤ) := by
    intro n
    dsimp only [half]
    split_ifs with h0
    · have : 2 * (n / 2) = n := by omega
      calc (2 * ((n / 2) % (M : ℤ))) % (M : ℤ) = (2 * (n / 2)) % (M : ℤ) := by
            rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
        _ = n % (M : ℤ) := by rw [this]
    · have : 2 * ((n + (M : ℤ)) / 2) = n + (M : ℤ) := by omega
      calc (2 * (((n + (M : ℤ)) / 2) % (M : ℤ))) % (M : ℤ) = (2 * ((n + (M : ℤ)) / 2)) % (M : ℤ) := by
            rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
        _ = (n + (M : ℤ)) % (M : ℤ) := by rw [this]
        _ = n % (M : ℤ) := Int.add_emod_right n (M : ℤ)
  have hhalf_rng : ∀ n : ℤ, 0 ≤ half n ∧ half n < (M : ℤ) := fun n => by
    dsimp only [half]; split_ifs <;>
      exact ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩
  have hbij : ∑ x ∈ S28, starRingEnd ℂ (f (2 * x)) * f ((2 * x - 1) / 3) =
      ∑ y ∈ unitSet d, starRingEnd ℂ (tauOp f y) * f y := by
    symm
    refine Finset.sum_bij (fun y _ => half (3 * y + 1)) ?_ ?_ ?_ ?_
    · intro y hy
      have hy3 : y % 3 ≠ 0 := (mem_unitSet.mp hy).2.2
      have h9M : (9 : ℤ) ∣ (M : ℤ) := by
        dsimp only [M]; push_cast
        have := pow_dvd_pow (3 : ℤ) (show 2 ≤ d + 1 by omega)
        simpa using this
      have h2x9 : (2 * half (3 * y + 1)) % 9 = (3 * y + 1) % 9 :=
        int_emod_of_dvd h9M (h2half (3 * y + 1))
      have hx28 : half (3 * y + 1) % 9 = 2 ∨ half (3 * y + 1) % 9 = 8 := by omega
      have hx3 : half (3 * y + 1) % 3 ≠ 0 := by omega
      have ⟨hnn, hlt⟩ := hhalf_rng (3 * y + 1)
      have hxU : half (3 * y + 1) ∈ unitSet (d + 1) :=
        mem_unitSet.mpr ⟨hnn, by dsimp only [M] at hlt; exact_mod_cast hlt, hx3⟩
      exact Finset.mem_filter.mpr ⟨hxU, hx28⟩
    · intro y₁ hy₁ y₂ hy₂ heq
      have h1 := h2half (3 * y₁ + 1)
      have h2 := h2half (3 * y₂ + 1)
      rw [heq] at h1
      have hmodM : (3 * y₁ + 1) % (M : ℤ) = (3 * y₂ + 1) % (M : ℤ) := h1.symm.trans h2
      have hM_eq : (M : ℤ) = 3 * (3 ^ d : ℤ) := by dsimp only [M]; push_cast; rw [pow_succ']
      have ⟨h10, h1lt, _⟩ := mem_unitSet.mp hy₁
      have ⟨h20, h2lt, _⟩ := mem_unitSet.mp hy₂
      have h1lt' : (3 * y₁ + 1) < (M : ℤ) := by rw [hM_eq]; omega
      have h2lt' : (3 * y₂ + 1) < (M : ℤ) := by rw [hM_eq]; omega
      rw [Int.emod_eq_of_lt (by omega) h1lt', Int.emod_eq_of_lt (by omega) h2lt'] at hmodM
      omega
    · intro x hx
      have ⟨hxU, hx28⟩ := Finset.mem_filter.mp hx
      have ⟨hx0, hxlt, _⟩ := mem_unitSet.mp hxU
      have hx_rng : 0 ≤ x ∧ x < (M : ℤ) := ⟨hx0, by dsimp only [M]; exact_mod_cast hxlt⟩
      set y : ℤ := ((2 * x - 1) / 3) % (3 ^ d : ℤ)
      have h3d : (3 : ℤ) ∣ (3 ^ d : ℤ) := dvd_pow_self (3 : ℤ) (by omega)
      have hy3 : y % 3 ≠ 0 := by
        have h1 : y % 3 = ((2 * x - 1) / 3) % 3 :=
          int_emod_of_dvd h3d (Int.emod_emod ((2 * x - 1) / 3) (3 ^ d : ℤ))
        rw [h1]; omega
      have hyU : y ∈ unitSet d :=
        mem_unitSet.mpr ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity), hy3⟩
      refine ⟨y, hyU, ?_⟩
      have hM_eq : (M : ℤ) = 3 * (3 ^ d : ℤ) := by dsimp only [M]; push_cast; rw [pow_succ']
      have h2eq : (2 * half (3 * y + 1)) % (M : ℤ) = (2 * x) % (M : ℤ) := by
        rw [h2half]
        have hq : (3 ^ d : ℤ) ∣ ((2 * x - 1) / 3 - y) :=
          int_dvd_sub_of_emod_eq (Int.emod_emod ((2 * x - 1) / 3) (3 ^ d : ℤ)).symm
        obtain ⟨q, hq⟩ := hq
        have h3mul : 3 * ((2 * x - 1) / 3) = 2 * x - 1 := by omega
        have hdvd : (M : ℤ) ∣ ((3 * y + 1) - 2 * x) := ⟨-q, by rw [hM_eq]; linarith⟩
        exact int_emod_eq_of_dvd_sub hdvd
      have hcop : Nat.Coprime 2 M := Nat.Coprime.pow_right (d + 1) (by decide : Nat.Coprime 2 3)
      have hMdvd : (M : ℤ) ∣ (half (3 * y + 1) - x) := by
        have h1 : (M : ℤ) ∣ ((2 : ℕ) : ℤ) * (half (3 * y + 1) - x) := by
          have := int_dvd_sub_of_emod_eq h2eq
          simpa [mul_sub] using this
        exact int_dvd_of_coprime_mul hcop h1
      have ⟨hnn, hlt⟩ := hhalf_rng (3 * y + 1)
      exact int_eq_of_dvd_range hnn hlt hx_rng.1 hx_rng.2 hMdvd
    · intro y _
      have hM_eq : (M : ℤ) = 3 * (3 ^ d : ℤ) := by dsimp only [M]; push_cast; rw [pow_succ']
      have h2h := h2half (3 * y + 1)
      have h3dM : (3 ^ d : ℤ) ∣ (M : ℤ) := ⟨3, by rw [hM_eq]; ring⟩
      have hmod_d : (2 * half (3 * y + 1)) % (3 ^ d : ℤ) = (3 * y + 1) % (3 ^ d : ℤ) :=
        int_emod_of_dvd h3dM h2h
      have hdiv_d : ((2 * half (3 * y + 1) - 1) / 3) % (3 ^ d : ℤ) = y % (3 ^ d : ℤ) := by
        obtain ⟨q, hq⟩ := int_dvd_sub_of_emod_eq h2h
        have h1 : 2 * half (3 * y + 1) - 1 = 3 * (y + (3 ^ d : ℤ) * q) := by rw [hM_eq] at hq; linarith
        rw [h1, Int.mul_ediv_cancel_left _ (by norm_num)]
        exact int_emod_add_mul_right y q (3 ^ d : ℤ)
      unfold tauOp
      rw [isUnitPer_congr hf hmod_d, isUnitPer_congr hf hdiv_d]
  rw [hbij, hden]
  have hne : (3 : ℂ) ^ (d - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hne]

private lemma normSqL2_A_op_evolution {d : ℕ} (hd : 1 ≤ d) {f : ℤ → ℂ} (hf : IsUnitPer d f) :
    normSqL2 (d + 1) (A_op f) =
      (3 / 4 : ℝ) * normSqL2 d f + (3 / 8 : ℝ) * (ip d f (tauOp f)).re := by
  have hC : (normSqL2 (d + 1) (A_op f) : ℂ) =
      ((9 : ℂ) / 16) * (normSqL2 d f : ℂ) + ((3 : ℂ) / 16) * (normSqL2 d f : ℂ) +
      ((3 : ℂ) / 4) * ip (d + 1) (S_op f) (B_op f) +
      ((3 : ℂ) / 4) * starRingEnd ℂ (ip (d + 1) (S_op f) (B_op f)) := by
    rw [normSqL2_eq_ip]
    have hA : A_op f = fun x => ((3 : ℂ) / 4) * S_op f x + B_op f x := rfl
    rw [hA]
    have hexpand : ip (d + 1) (fun x => ((3 : ℂ) / 4) * S_op f x + B_op f x)
        (fun x => ((3 : ℂ) / 4) * S_op f x + B_op f x) =
        ((9 : ℂ) / 16) * ip (d + 1) (S_op f) (S_op f) +
        ip (d + 1) (B_op f) (B_op f) +
        ((3 : ℂ) / 4) * ip (d + 1) (S_op f) (B_op f) +
        ((3 : ℂ) / 4) * ip (d + 1) (B_op f) (S_op f) := by
      unfold ip
      have hconj34 : starRingEnd ℂ ((3 : ℂ) / 4) = (3 : ℂ) / 4 := by
        rw [map_div₀, map_ofNat, map_ofNat]
      have hsum :
          ∑ x ∈ unitSet (d + 1),
            starRingEnd ℂ (((3 : ℂ) / 4) * S_op f x + B_op f x) *
            (((3 : ℂ) / 4) * S_op f x + B_op f x) =
          ((9 : ℂ) / 16) * ∑ x ∈ unitSet (d + 1), starRingEnd ℂ (S_op f x) * S_op f x +
          ∑ x ∈ unitSet (d + 1), starRingEnd ℂ (B_op f x) * B_op f x +
          ((3 : ℂ) / 4) * ∑ x ∈ unitSet (d + 1), starRingEnd ℂ (S_op f x) * B_op f x +
          ((3 : ℂ) / 4) * ∑ x ∈ unitSet (d + 1), starRingEnd ℂ (B_op f x) * S_op f x := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_add, map_mul, hconj34]; ring
      rw [hsum]; ring
    rw [hexpand]
    have hBS : ip (d + 1) (B_op f) (S_op f) = starRingEnd ℂ (ip (d + 1) (S_op f) (B_op f)) := by
      unfold ip
      rw [map_mul, map_div₀, map_one, map_mul, map_ofNat, map_pow, map_ofNat, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => by
        rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
    rw [hBS, ← normSqL2_eq_ip, ← normSqL2_eq_ip,
      normSqL2_level_inv hd (by omega) (S_op_isUnitPer hf), normSqL2_S_op hd hf, normSqL2_B_op hd hf]
    push_cast; ring
  have hre := congrArg Complex.re hC
  rw [Complex.ofReal_re] at hre
  rw [hre, ip_S_op_B_op hd hf]
  have hsym : ip d (tauOp f) f = starRingEnd ℂ (ip d f (tauOp f)) := by
    unfold ip
    rw [map_mul, map_div₀, map_one, map_mul, map_ofNat, map_pow, map_ofNat, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => by
      rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  rw [hsym]
  have h1 : (((9 : ℂ) / 16) * (normSqL2 d f : ℂ) + ((3 : ℂ) / 16) * (normSqL2 d f : ℂ) +
      ((3 : ℂ) / 4) * (((1 : ℂ) / 4) * starRingEnd ℂ (ip d f (tauOp f))) +
      ((3 : ℂ) / 4) * starRingEnd ℂ (((1 : ℂ) / 4) * starRingEnd ℂ (ip d f (tauOp f)))).re =
      (3 / 4 : ℝ) * normSqL2 d f + (3 / 8 : ℝ) * (ip d f (tauOp f)).re := by
    have hconj14 : starRingEnd ℂ ((1 : ℂ) / 4) = (1 : ℂ) / 4 := by
      rw [map_div₀, map_one, map_ofNat]
    rw [map_mul, hconj14, RingHomCompTriple.comp_apply, RingHom.id_apply]
    have h34 : ((3 : ℂ) / 4) * (((1 : ℂ) / 4) * starRingEnd ℂ (ip d f (tauOp f))) +
        ((3 : ℂ) / 4) * (((1 : ℂ) / 4) * ip d f (tauOp f)) =
        ((3 : ℂ) / 16) * (ip d f (tauOp f) + starRingEnd ℂ (ip d f (tauOp f))) := by ring
    have hadd_re : (ip d f (tauOp f) + starRingEnd ℂ (ip d f (tauOp f))).re = 2 * (ip d f (tauOp f)).re := by
      simp [Complex.conj_re]; ring
    have h916 : ((9 : ℂ) / 16) * (normSqL2 d f : ℂ) + ((3 : ℂ) / 16) * (normSqL2 d f : ℂ) =
        (((3 / 4 : ℝ) * normSqL2 d f : ℝ) : ℂ) := by push_cast; ring
    have h316 : ((3 : ℂ) / 16) = (((3 / 16 : ℝ) : ℂ)) := by push_cast; rfl
    calc (((9 : ℂ) / 16) * (normSqL2 d f : ℂ) + ((3 : ℂ) / 16) * (normSqL2 d f : ℂ) +
          ((3 : ℂ) / 4) * (((1 : ℂ) / 4) * starRingEnd ℂ (ip d f (tauOp f))) +
          ((3 : ℂ) / 4) * (((1 : ℂ) / 4) * ip d f (tauOp f))).re
        = ((((3 / 4 : ℝ) * normSqL2 d f : ℝ) : ℂ) +
          (((3 / 16 : ℝ) : ℂ)) * (ip d f (tauOp f) + starRingEnd ℂ (ip d f (tauOp f)))).re := by
          congr 1; rw [← h916, ← h316, ← h34]; ring
      _ = (3 / 4 : ℝ) * normSqL2 d f + (3 / 16 : ℝ) * (2 * (ip d f (tauOp f)).re) := by
          rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, hadd_re]
      _ = (3 / 4 : ℝ) * normSqL2 d f + (3 / 8 : ℝ) * (ip d f (tauOp f)).re := by ring
  exact h1

/-- Quadratic character `χ₃` on `V_prim(1)`: `χ₃(1) = -1, χ₃(2) = +1, χ₃(0) = 0`. -/
def chi3 (x : ℤ) : ℂ :=
  if x % 3 = 1 then -1 else if x % 3 = 2 then 1 else 0

/-- Depth-2 component `h̃₀ ∈ V_prim(2)` of `A_op 1 - 1`: `+1/4` at `x % 9 ∈ {2, 8}`, `-1/2` at `x % 9 = 5`, `0` else. -/
noncomputable def h0Tilde (x : ℤ) : ℂ :=
  if x % 9 = 2 ∨ x % 9 = 8 then (1 : ℂ) / 4 else if x % 9 = 5 then -((1 : ℂ) / 2) else 0

private lemma A_op_linear_add (f g : ℤ → ℂ) :
    A_op (fun x => f x + g x) = fun x => A_op f x + A_op g x := by
  ext x; unfold A_op S_op B_op; split_ifs <;> ring

private lemma A_op_linear_sub (f g : ℤ → ℂ) :
    A_op (fun x => f x - g x) = fun x => A_op f x - A_op g x := by
  ext x; unfold A_op S_op B_op; split_ifs <;> ring

private lemma A_op_iter_add (m : ℕ) (f g : ℤ → ℂ) :
    A_op^[m] (fun x => f x + g x) = fun x => A_op^[m] f x + A_op^[m] g x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, A_op_linear_add]

private lemma A_op_iter_sub (m : ℕ) (f g : ℤ → ℂ) :
    A_op^[m] (fun x => f x - g x) = fun x => A_op^[m] f x - A_op^[m] g x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, A_op_linear_sub]

/-- `L²` triangle inequality on `unitSet D`. -/
private lemma sqrt_normSqL2_add_le (D : ℕ) (u v : ℤ → ℂ) :
    Real.sqrt (normSqL2 D (fun x => u x + v x)) ≤
      Real.sqrt (normSqL2 D u) + Real.sqrt (normSqL2 D v) := by
  have hc_nn : 0 ≤ (1 : ℝ) / (2 * (3 : ℝ) ^ (D - 1)) := by positivity
  have hu_nn : 0 ≤ normSqL2 D u := by
    unfold normSqL2; exact mul_nonneg hc_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hv_nn : 0 ≤ normSqL2 D v := by
    unfold normSqL2; exact mul_nonneg hc_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have huv_nn : 0 ≤ normSqL2 D (fun x => u x + v x) := by
    unfold normSqL2; exact mul_nonneg hc_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  -- Cauchy-Schwarz: `(∑ ‖u x‖ * ‖v x‖)^2 ≤ (∑ ‖u x‖^2) * (∑ ‖v x‖^2)`.
  have hcs : (∑ x ∈ unitSet D, ‖u x‖ * ‖v x‖) ^ 2 ≤
      (∑ x ∈ unitSet D, ‖u x‖ ^ 2) * (∑ x ∈ unitSet D, ‖v x‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (unitSet D) (fun x => ‖u x‖) (fun x => ‖v x‖)
  have hcs_sqrt : ((1 : ℝ) / (2 * (3 : ℝ) ^ (D - 1))) * ∑ x ∈ unitSet D, ‖u x‖ * ‖v x‖ ≤
      Real.sqrt (normSqL2 D u) * Real.sqrt (normSqL2 D v) := by
    rw [← Real.sqrt_mul hu_nn]
    refine Real.le_sqrt_of_sq_le ?_
    unfold normSqL2
    have h1 : (((1 : ℝ) / (2 * (3 : ℝ) ^ (D - 1))) * ∑ x ∈ unitSet D, ‖u x‖ * ‖v x‖) ^ 2 =
        (((1 : ℝ) / (2 * (3 : ℝ) ^ (D - 1))) ^ 2) * (∑ x ∈ unitSet D, ‖u x‖ * ‖v x‖) ^ 2 := by ring
    have h2 : ((1 : ℝ) / (2 * (3 : ℝ) ^ (D - 1)) * ∑ x ∈ unitSet D, ‖u x‖ ^ 2) *
        ((1 : ℝ) / (2 * (3 : ℝ) ^ (D - 1)) * ∑ x ∈ unitSet D, ‖v x‖ ^ 2) =
        (((1 : ℝ) / (2 * (3 : ℝ) ^ (D - 1))) ^ 2) *
          ((∑ x ∈ unitSet D, ‖u x‖ ^ 2) * (∑ x ∈ unitSet D, ‖v x‖ ^ 2)) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
  have hsq_le : normSqL2 D (fun x => u x + v x) ≤
      (Real.sqrt (normSqL2 D u) + Real.sqrt (normSqL2 D v)) ^ 2 := by
    have htri : ∑ x ∈ unitSet D, ‖u x + v x‖ ^ 2 ≤
        ∑ x ∈ unitSet D, (‖u x‖ ^ 2 + 2 * (‖u x‖ * ‖v x‖) + ‖v x‖ ^ 2) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have h := norm_add_le (u x) (v x)
      nlinarith [norm_nonneg (u x + v x), norm_nonneg (u x), norm_nonneg (v x)]
    have hsum_split : ∑ x ∈ unitSet D, (‖u x‖ ^ 2 + 2 * (‖u x‖ * ‖v x‖) + ‖v x‖ ^ 2) =
        (∑ x ∈ unitSet D, ‖u x‖ ^ 2) + 2 * (∑ x ∈ unitSet D, ‖u x‖ * ‖v x‖) +
        (∑ x ∈ unitSet D, ‖v x‖ ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    have h1 : normSqL2 D (fun x => u x + v x) ≤
        normSqL2 D u + 2 * (((1 : ℝ) / (2 * (3 : ℝ) ^ (D - 1))) * ∑ x ∈ unitSet D, ‖u x‖ * ‖v x‖) +
        normSqL2 D v := by
      unfold normSqL2
      rw [hsum_split] at htri
      have hmul := mul_le_mul_of_nonneg_left htri hc_nn
      linarith
    have h2 : (Real.sqrt (normSqL2 D u) + Real.sqrt (normSqL2 D v)) ^ 2 =
        normSqL2 D u + 2 * (Real.sqrt (normSqL2 D u) * Real.sqrt (normSqL2 D v)) + normSqL2 D v := by
      have hu2 := Real.sq_sqrt hu_nn
      have hv2 := Real.sq_sqrt hv_nn
      nlinarith
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le⟩

/-- **Headline Theorem 4 (`theorem_WF5_unconditional_increment_bound_and_evolution`):**
1. **Exact 1-Step `L²` Evolution (complex-safe, `#503` note (iii)):**
   For EVERY `d ≥ 1` and EVERY `3^d`-periodic `f : ℤ → ℂ` supported on `3 ∤ x`:
   `normSqL2 (d + 1) (A_op f) = (3 / 4) * normSqL2 d f + (3 / 8) * (ip d f (tauOp f)).re`.
2. **Unconditional `L²` Increment Bound on `f_m := A_op^[m] 1`:**
   For EVERY `m ≥ 1`:
   `Real.sqrt (normSqL2 (m + 2) (fun x => A_op^[m + 1] indUnit x - A_op^[m] indUnit x)) ≤ (1 / 2) * Real.sqrt (lambdaQ m : ℝ)`. -/
theorem theorem_WF5_unconditional_increment_bound_and_evolution :
    (∀ (d : ℕ) (f : ℤ → ℂ), 1 ≤ d → IsUnitPer d f →
      normSqL2 (d + 1) (A_op f) = (3 / 4 : ℝ) * normSqL2 d f + (3 / 8 : ℝ) * (ip d f (tauOp f)).re) ∧
    (∀ m : ℕ, 1 ≤ m →
      Real.sqrt (normSqL2 (m + 2) (fun x => A_op^[m + 1] indUnit x - A_op^[m] indUnit x)) ≤
        (1 / 2 : ℝ) * Real.sqrt (lambdaQ m : ℝ)) := by
  refine ⟨fun _ _ hd hf => normSqL2_A_op_evolution hd hf, ?_⟩
  intro m hm
  -- Decompose `h₀ = A_op indUnit - indUnit = ((1/4) • chi3) + h0Tilde`.
  let u1 : ℤ → ℂ := fun x => ((1 : ℂ) / 4) * chi3 x
  have hu1_vp : InVPrim 1 u1 := by
    refine ⟨le_rfl, ⟨fun x => ?_, fun x hx => ?_⟩, ?_⟩
    · dsimp only [u1]; unfold chi3; simp [show (x + 3) % 3 = x % 3 by omega]
    · dsimp only [u1]; unfold chi3; simp [show x % 3 ≠ 1 by omega, show x % 3 ≠ 2 by omega]
    · simp only [↓reduceIte]; dsimp only [u1]; unfold chi3; norm_num
  have hu2_vp : InVPrim 2 h0Tilde := by
    refine ⟨by omega, ⟨fun x => ?_, fun x hx => ?_⟩, ?_⟩
    · unfold h0Tilde; simp
    · unfold h0Tilde; simp [show ¬ (x % 9 = 2 ∨ x % 9 = 8) by omega, show x % 9 ≠ 5 by omega]
    · simp only [show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
      intro y; unfold h0Tilde
      have hcases : y % 9 = 0 ∨ y % 9 = 1 ∨ y % 9 = 2 ∨ y % 9 = 3 ∨ y % 9 = 4 ∨
          y % 9 = 5 ∨ y % 9 = 6 ∨ y % 9 = 7 ∨ y % 9 = 8 := by omega
      rcases hcases with h | h | h | h | h | h | h | h | h <;>
        (have hm1 : (y + 3 ^ (2 - 1)) % 9 = (y + 3) % 9 := by norm_num;
         have hm2 : (y + 2 * 3 ^ (2 - 1)) % 9 = (y + 6) % 9 := by norm_num;
         have hm3 : (y + 3) % 9 = (y % 9 + 3) % 9 := by omega;
         have hm4 : (y + 6) % 9 = (y % 9 + 6) % 9 := by omega;
         rw [hm1, hm2, hm3, hm4, h]; norm_num)
  have hh0_eq : (fun x => A_op indUnit x - indUnit x) = (fun x => u1 x + h0Tilde x) := by
    ext x
    unfold A_op S_op B_op indUnit h0Tilde
    dsimp only [u1]; unfold chi3
    have hcases : x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 3 ∨ x % 9 = 4 ∨
        x % 9 = 5 ∨ x % 9 = 6 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h <;>
      (have hx3 : x % 3 = (x % 9) % 3 := by omega;
       have h2x3 : (2 * x) % 3 = (2 * (x % 9)) % 3 := by omega;
       have hdiv3 : ((2 * x - 1) / 3) % 3 = ((2 * (x % 9) - 1) / 3) % 3 := by omega;
       rw [hx3, h2x3, hdiv3, h]; norm_num)
  have hu1_norm : normSqL2 1 u1 = 1 / 16 := by
    unfold normSqL2 unitSet
    have hset : ((Finset.range (3 ^ 1)).filter (fun n => n % 3 ≠ 0)).image Int.ofNat =
        ({(1 : ℤ), 2} : Finset ℤ) := by decide
    rw [hset, Finset.sum_pair (by norm_num : (1 : ℤ) ≠ 2)]
    dsimp only [u1]; unfold chi3
    norm_num
  have hu2_norm : normSqL2 2 h0Tilde = 1 / 16 := by
    unfold normSqL2 unitSet
    have hset : ((Finset.range (3 ^ 2)).filter (fun n => n % 3 ≠ 0)).image Int.ofNat =
        ({(1 : ℤ), 2, 4, 5, 7, 8} : Finset ℤ) := by decide
    rw [hset]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    unfold h0Tilde
    norm_num
  -- Rewrite `A_op^[m+1] 1 - A_op^[m] 1 = A_op^[m] (A_op 1 - 1) = A_op^[m] u1 + A_op^[m] h0Tilde`.
  have hdiff : (fun x => A_op^[m + 1] indUnit x - A_op^[m] indUnit x) =
      (fun x => A_op^[m] u1 x + A_op^[m] h0Tilde x) := by
    have h1 : (fun x => A_op^[m + 1] indUnit x - A_op^[m] indUnit x) =
        A_op^[m] (fun x => A_op indUnit x - indUnit x) := by
      rw [A_op_iter_sub]
      ext x
      rw [Function.iterate_succ_apply]
    rw [h1, hh0_eq, A_op_iter_add]
  rw [hdiff]
  have htri := sqrt_normSqL2_add_le (m + 2) (A_op^[m] u1) (A_op^[m] h0Tilde)
  -- Lift `A_op^[m] u1` from level `1 + m` to `m + 2`.
  have hu1_per : IsUnitPer (1 + m) (A_op^[m] u1) := by
    have hfun : A_op^[m] u1 = fun x => ∑ k ∈ Finset.range (m + 1), cLayer m k u1 x := by
      ext x; exact A_op_iter_eq_sum_cLayer m u1 x
    rw [hfun]
    have hsum_per : ∀ (s : Finset ℕ), (∀ k ∈ s, k ≤ m) →
        IsUnitPer (1 + m) (fun x => ∑ k ∈ s, cLayer m k u1 x) := by
      intro s hs
      classical
      induction s using Finset.induction_on with
      | empty => simpa using isUnitPer_zero (1 + m)
      | insert a s ha ih =>
        have h1 : IsUnitPer (1 + m) (cLayer m a u1) :=
          isUnitPer_mono (by have := hs a (Finset.mem_insert_self a s); omega) (cLayer_inVPrim hu1_vp).2.1
        have h2 := ih fun k hk => hs k (Finset.mem_insert_of_mem hk)
        have hEq : (fun x => ∑ k ∈ insert a s, cLayer m k u1 x) =
            fun x => cLayer m a u1 x + ∑ k ∈ s, cLayer m k u1 x := by
          ext x; exact Finset.sum_insert ha
        rw [hEq]
        exact isUnitPer_add h1 h2
    exact hsum_per (Finset.range (m + 1)) fun k hk => Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hbd1 : normSqL2 (m + 2) (A_op^[m] u1) ≤ (lambdaQ m : ℝ) * (1 / 16) := by
    rw [normSqL2_level_inv (by omega) (by omega) hu1_per, ← hu1_norm]
    exact theorem_WF5_perron_frobenius_schur_bound_and_character_limit.2.1 m 1 u1 hu1_vp
  have hbd2 : normSqL2 (m + 2) (A_op^[m] h0Tilde) ≤ (lambdaQ m : ℝ) * (1 / 16) := by
    rw [show m + 2 = 2 + m by omega, ← hu2_norm]
    exact theorem_WF5_perron_frobenius_schur_bound_and_character_limit.2.1 m 2 h0Tilde hu2_vp
  have hlam_nn : 0 ≤ (lambdaQ m : ℝ) := by unfold lambdaQ; positivity
  have hsq1 : Real.sqrt (normSqL2 (m + 2) (A_op^[m] u1)) ≤ (1 / 4 : ℝ) * Real.sqrt (lambdaQ m : ℝ) := by
    calc Real.sqrt (normSqL2 (m + 2) (A_op^[m] u1))
        ≤ Real.sqrt ((lambdaQ m : ℝ) * (1 / 16)) := Real.sqrt_le_sqrt hbd1
      _ = Real.sqrt (lambdaQ m : ℝ) * Real.sqrt (1 / 16) := Real.sqrt_mul hlam_nn _
      _ = (1 / 4 : ℝ) * Real.sqrt (lambdaQ m : ℝ) := by
          rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
  have hsq2 : Real.sqrt (normSqL2 (m + 2) (A_op^[m] h0Tilde)) ≤ (1 / 4 : ℝ) * Real.sqrt (lambdaQ m : ℝ) := by
    calc Real.sqrt (normSqL2 (m + 2) (A_op^[m] h0Tilde))
        ≤ Real.sqrt ((lambdaQ m : ℝ) * (1 / 16)) := Real.sqrt_le_sqrt hbd2
      _ = Real.sqrt (lambdaQ m : ℝ) * Real.sqrt (1 / 16) := Real.sqrt_mul hlam_nn _
      _ = (1 / 4 : ℝ) * Real.sqrt (lambdaQ m : ℝ) := by
          rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
  linarith

/-! ============================================================================================
## SECTION 6 — SCOPE CEILING: JENSEN BINOMIAL FLOOR & MULTI-LAYER `L²_0` BARRIER (THEOREM 5)
============================================================================================ -/

/-- Cardinality of `wordsK m k` equals `Nat.choose m k`. -/
private lemma length_wordsK (m k : ℕ) : (wordsK m k).length = Nat.choose m k := by
  unfold wordsK
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp [allWords]
    | succ k => simp [allWords]
  | succ m ih =>
    simp only [allWords, List.filter_append, List.length_append, List.filter_map, List.length_map,
      Function.comp_def]
    have h1 : ((allWords m).filter (fun w => ((false :: w).count true == k))).length =
        ((allWords m).filter (fun w => (w.count true == k))).length := by
      congr 1
    cases k with
    | zero =>
      have h2 : ((allWords m).filter (fun w => ((true :: w).count true == 0))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro w _; simp
      rw [h1, h2, add_zero, ih 0, Nat.choose_zero_right, Nat.choose_zero_right]
    | succ k =>
      have h2 : ((allWords m).filter (fun w => ((true :: w).count true == k + 1))).length =
          ((allWords m).filter (fun w => (w.count true == k))).length := by
        congr 1; refine List.filter_congr fun w _ => by simp
      rw [h1, h2, ih (k + 1), ih k, Nat.choose_succ_succ, add_comm]

/-- Finite bin Cauchy–Schwarz: if every element of `xs : List ℕ` lands in `B : Finset ℕ` (`B.card > 0`),
then `(xs.length : ℝ) ^ 2 ≤ (B.card : ℝ) * (pairEqNat xs : ℝ)`. -/
private lemma sq_length_le_card_mul_pairEqNat (xs : List ℕ) (B : Finset ℕ)
    (hB : ∀ x ∈ xs, x ∈ B) :
    (xs.length : ℝ) ^ 2 ≤ (B.card : ℝ) * (pairEqNat xs : ℝ) := by
  let cnt : ℕ → ℕ := fun r => (xs.filter (fun x => r == x)).length
  have hsum_cnt : ∑ r ∈ B, cnt r = xs.length := by
    have h1 : ∀ (L : List ℕ), (∀ x ∈ L, x ∈ B) →
        ∑ r ∈ B, (L.filter (fun x => r == x)).length = L.length := by
      intro L hL
      induction L with
      | nil => simp
      | cons a as ih =>
        simp only [List.filter_cons, List.length_cons]
        have haB : a ∈ B := hL a (by simp)
        have hsplit : ∑ r ∈ B, (if (r == a) = true then a :: as.filter (fun x => r == x)
            else as.filter (fun x => r == x)).length =
            (∑ r ∈ B, if r = a then 1 else 0) + ∑ r ∈ B, (as.filter (fun x => r == x)).length := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hra : r = a
          · simp [hra]; omega
          · simp [hra]
        rw [hsplit, Finset.sum_ite_eq' B a (fun _ => 1), ih (fun x hx => hL x (by simp [hx]))]
        simp only [haB, ↓reduceIte]
        omega
    exact h1 xs hB
  have hsum_sq : ∑ r ∈ B, (cnt r) ^ 2 = pairEqNat xs := by
    have h1 : ∀ (L : List ℕ), (∀ x ∈ L, x ∈ B) →
        (L.map fun a => (xs.filter (fun b => a == b)).length).sum =
        ∑ r ∈ B, (L.filter (fun x => r == x)).length * cnt r := by
      intro L hL
      induction L with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons, ih (fun x hx => hL x (by simp [hx]))]
        have haB : a ∈ B := hL a (by simp)
        have hsplit : ∑ r ∈ B, (if (r == a) = true then a :: as.filter (fun x => r == x)
            else as.filter (fun x => r == x)).length * cnt r =
            (∑ r ∈ B, if r = a then cnt r else 0) +
            ∑ r ∈ B, (as.filter (fun x => r == x)).length * cnt r := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hra : r = a
          · simp [hra]; ring
          · simp [hra]
        rw [hsplit, Finset.sum_ite_eq' B a cnt]
        simp only [haB, ↓reduceIte]
        rfl
    have h2 := h1 xs hB
    unfold pairEqNat
    rw [h2]
    refine Finset.sum_congr rfl fun r _ => by rw [sq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℝ)) (fun r => (cnt r : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsumR : ∑ r ∈ B, (cnt r : ℝ) = (xs.length : ℝ) := by exact_mod_cast hsum_cnt
  have hsqR : ∑ r ∈ B, (cnt r : ℝ) ^ 2 = (pairEqNat xs : ℝ) := by exact_mod_cast hsum_sq
  rw [hsumR, hsqR] at hcs
  exact hcs

/-- Mean-zero multi-layer character packet `G_{d, K}(y) = ∑_{j=0}^{K-1} charPrim (d - j) y`. -/
noncomputable def multiLayerPacket (d K : ℕ) (y : ℤ) : ℂ :=
  ∑ j ∈ Finset.range K, charPrim (d - j) y

private lemma WF5_jensen_binomial_floor (m : ℕ) (_hm : 1 ≤ m) :
    ∑ k ∈ Finset.range (m + 1),
      ((Nat.choose m k : ℝ) * (3 / 4 : ℝ) ^ (m - k) * (1 / 4 : ℝ) ^ k) ^ 2 ≤
    (lambdaQ m : ℝ) := by
  have hsum_lam : ∑ k ∈ Finset.range (m + 1), (lambdaLayerQ m k : ℝ) = (lambdaQ m : ℝ) := by
    unfold lambdaLayerQ lambdaQ lambdaNum; push_cast; rw [← finset_sum_div_R]
  rw [← hsum_lam]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hev := pairColCount_sum_even m k
  obtain ⟨q, hq⟩ := hev
  have hq_div : (pairColCount m k k + pairColCount m k (k + 1)) / 2 = q := by omega
  have hqR : (((pairColCount m k k + pairColCount m k (k + 1)) / 2 : ℕ) : ℝ) =
      ((pairColCount m k k : ℝ) + (pairColCount m k (k + 1) : ℝ)) / 2 := by
    rw [hq_div]
    have : (pairColCount m k k : ℝ) + (pairColCount m k (k + 1) : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hq
    linarith
  have hlayer_rew : (lambdaLayerQ m k : ℝ) =
      ((3 : ℝ) ^ (2 * m - k) / (16 : ℝ) ^ m) *
        (((pairColCount m k k : ℝ) + (pairColCount m k (k + 1) : ℝ)) / 2) := by
    unfold lambdaLayerQ; push_cast; rw [hqR]; ring
  rw [hlayer_rew]
  have hlhs_rew : ((Nat.choose m k : ℝ) * (3 / 4 : ℝ) ^ (m - k) * (1 / 4 : ℝ) ^ k) ^ 2 =
      ((3 : ℝ) ^ (2 * m - k) / (16 : ℝ) ^ m) * ((Nat.choose m k : ℝ) ^ 2 / (3 : ℝ) ^ k) := by
    have h3ne : (3 : ℝ) ^ k ≠ 0 := by positivity
    have h16 : (16 : ℝ) ^ m = (4 : ℝ) ^ (2 * m) := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul]
    have hpow3 : (3 : ℝ) ^ (2 * m - k) = (3 : ℝ) ^ (2 * (m - k)) * (3 : ℝ) ^ k := by
      rw [← pow_add]; congr 1; omega
    have hpow4 : (4 : ℝ) ^ (2 * m) = (4 : ℝ) ^ (2 * (m - k)) * (4 : ℝ) ^ (2 * k) := by
      rw [← pow_add]; congr 1; omega
    rw [h16, hpow3, hpow4]
    simp only [mul_pow, div_pow, one_pow, ← pow_mul, show (m - k) * 2 = 2 * (m - k) by omega,
      show k * 2 = 2 * k by omega]
    field_simp [h3ne]
  rw [hlhs_rew]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  cases k with
  | zero =>
    have hlen0 : (wordsK m 0).length = 1 := by rw [length_wordsK, Nat.choose_zero_right]
    have hcs0 := sq_length_le_card_mul_pairEqNat ((wordsK m 0).map fun w => wordOffset w % 3 ^ 0)
      ({0} : Finset ℕ) (fun x hx => by
        rw [List.mem_map] at hx; obtain ⟨w, _, rfl⟩ := hx; simp [Nat.mod_one])
    have hcs1 := sq_length_le_card_mul_pairEqNat ((wordsK m 0).map fun w => wordOffset w % 3 ^ 1)
      ({0} : Finset ℕ) (fun x hx => by
        rw [List.mem_map] at hx; obtain ⟨w, hw, rfl⟩ := hx
        simp only [wordsK, List.mem_filter, beq_iff_eq] at hw
        rw [wordOffset_zero_of_count_zero w hw.2]; simp)
    have hp0 : pairColCount m 0 0 = pairEqNat ((wordsK m 0).map fun w => wordOffset w % 3 ^ 0) :=
      pairColCount_eq_pairEqNat m 0 0
    have hp1 : pairColCount m 0 1 = pairEqNat ((wordsK m 0).map fun w => wordOffset w % 3 ^ 1) :=
      pairColCount_eq_pairEqNat m 0 1
    simp only [List.length_map, hlen0, Finset.card_singleton, Nat.cast_one, one_pow, one_mul,
      ← hp0, ← hp1] at hcs0 hcs1
    simp only [Nat.choose_zero_right, Nat.cast_one, one_pow, pow_zero, div_one]
    linarith
  | succ k' =>
    let B1 : Finset ℕ := (Finset.range (3 ^ (k' + 1))).filter (fun n => n % 3 ≠ 0)
    let B2 : Finset ℕ := (Finset.range (3 ^ (k' + 2))).filter (fun n => n % 3 ≠ 0)
    have hB1_card : B1.card = 2 * 3 ^ k' := by
      have h := card_unitSet (k' + 1) (by omega)
      unfold unitSet at h; rw [Finset.card_image_of_injective _ (fun _ _ h => Int.ofNat.inj h)] at h
      simpa [B1] using h
    have hB2_card : B2.card = 2 * 3 ^ (k' + 1) := by
      have h := card_unitSet (k' + 2) (by omega)
      unfold unitSet at h; rw [Finset.card_image_of_injective _ (fun _ _ h => Int.ofNat.inj h)] at h
      simpa [B2] using h
    have hmemB1 : ∀ x ∈ (wordsK m (k' + 1)).map (fun w => wordOffset w % 3 ^ (k' + 1)), x ∈ B1 := by
      intro x hx
      rw [List.mem_map] at hx; obtain ⟨w, hw, rfl⟩ := hx
      simp only [wordsK, List.mem_filter, beq_iff_eq] at hw
      have hw3 : wordOffset w % 3 ≠ 0 := wordOffset_mod3_ne_zero w (by omega)
      have h3d : 3 ∣ 3 ^ (k' + 1) := dvd_pow_self 3 (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), by
        rw [Nat.mod_mod_of_dvd _ h3d]; exact hw3⟩
    have hmemB2 : ∀ x ∈ (wordsK m (k' + 1)).map (fun w => wordOffset w % 3 ^ (k' + 2)), x ∈ B2 := by
      intro x hx
      rw [List.mem_map] at hx; obtain ⟨w, hw, rfl⟩ := hx
      simp only [wordsK, List.mem_filter, beq_iff_eq] at hw
      have hw3 : wordOffset w % 3 ≠ 0 := wordOffset_mod3_ne_zero w (by omega)
      have h3d : 3 ∣ 3 ^ (k' + 2) := dvd_pow_self 3 (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), by
        rw [Nat.mod_mod_of_dvd _ h3d]; exact hw3⟩
    have hcs1 := sq_length_le_card_mul_pairEqNat _ B1 hmemB1
    have hcs2 := sq_length_le_card_mul_pairEqNat _ B2 hmemB2
    have hp1 : pairColCount m (k' + 1) (k' + 1) =
        pairEqNat ((wordsK m (k' + 1)).map fun w => wordOffset w % 3 ^ (k' + 1)) :=
      pairColCount_eq_pairEqNat m (k' + 1) (k' + 1)
    have hp2 : pairColCount m (k' + 1) (k' + 2) =
        pairEqNat ((wordsK m (k' + 1)).map fun w => wordOffset w % 3 ^ (k' + 2)) :=
      pairColCount_eq_pairEqNat m (k' + 1) (k' + 2)
    rw [List.length_map, length_wordsK, hB1_card, ← hp1] at hcs1
    rw [List.length_map, length_wordsK, hB2_card, ← hp2] at hcs2
    push_cast at hcs1 hcs2
    have hN1 : (Nat.choose m (k' + 1) : ℝ) ^ 2 / (2 * (3 : ℝ) ^ k') ≤ (pairColCount m (k' + 1) (k' + 1) : ℝ) :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hN2 : (Nat.choose m (k' + 1) : ℝ) ^ 2 / (2 * (3 : ℝ) ^ (k' + 1)) ≤ (pairColCount m (k' + 1) (k' + 2) : ℝ) :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have h3ne : (3 : ℝ) ^ k' ≠ 0 := by positivity
    have havg : (Nat.choose m (k' + 1) : ℝ) ^ 2 / (3 : ℝ) ^ (k' + 1) =
        ((Nat.choose m (k' + 1) : ℝ) ^ 2 / (2 * (3 : ℝ) ^ k') +
         (Nat.choose m (k' + 1) : ℝ) ^ 2 / (2 * (3 : ℝ) ^ (k' + 1))) / 2 := by
      rw [pow_succ]; field_simp [h3ne]; ring
    linarith

private lemma WF5_normSqL2_A_op_indUnit : normSqL2 2 (A_op indUnit) = 9 / 8 := by
  rw [normSqL2_A_op_evolution (d := 1) le_rfl (isUnitPer_indUnit 1 le_rfl)]
  have hnorm1 : normSqL2 1 indUnit = 1 := by
    unfold normSqL2 unitSet
    have hset : ((Finset.range (3 ^ 1)).filter (fun n => n % 3 ≠ 0)).image Int.ofNat =
        ({(1 : ℤ), 2} : Finset ℤ) := by decide
    rw [hset, Finset.sum_pair (by norm_num : (1 : ℤ) ≠ 2)]
    unfold indUnit; norm_num
  have hip1 : ip 1 indUnit (tauOp indUnit) = 1 := by
    unfold ip unitSet
    have hset : ((Finset.range (3 ^ 1)).filter (fun n => n % 3 ≠ 0)).image Int.ofNat =
        ({(1 : ℤ), 2} : Finset ℤ) := by decide
    rw [hset, Finset.sum_pair (by norm_num : (1 : ℤ) ≠ 2)]
    unfold indUnit tauOp; norm_num
  rw [hnorm1, hip1, Complex.one_re]; norm_num

private lemma ip_conj_symm (D : ℕ) (f g : ℤ → ℂ) :
    ip D f g = starRingEnd ℂ (ip D g f) := by
  unfold ip
  rw [map_mul, map_div₀, map_one, map_mul, map_ofNat, map_pow, map_ofNat, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => by
    rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

private lemma WF5_multiLayerPacket_identities (K d : ℕ) (hK1 : 1 ≤ K) (hdK : K + 2 ≤ d) :
    ip d indUnit (multiLayerPacket d K) = 0 ∧
    normSqL2 d (multiLayerPacket d K) = (K : ℝ) ∧
    normSqL2 (d + 1) (A_op (multiLayerPacket d K)) =
      (3 / 4 : ℝ) * (K : ℝ) +
        (3 / 8 : ℝ) * ∑ j ∈ Finset.range (K - 1), Real.cos (2 * Real.pi / (3 : ℝ) ^ (d - j)) := by
  have hG_per : IsUnitPer d (multiLayerPacket d K) := by
    unfold multiLayerPacket
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjK : j < K := Finset.mem_range.mp hj
      exact (isUnitPer_mono (by omega) (charPrim_isUnitPer (d - j) (by omega))).1 x
    · refine Finset.sum_eq_zero fun j hj => ?_
      have hjK : j < K := Finset.mem_range.mp hj
      exact (charPrim_isUnitPer (d - j) (by omega)).2 x hx
  have hchar_orth : ∀ (r₁ r₂ : ℕ), 2 ≤ r₁ → 2 ≤ r₂ → r₁ ≤ d → r₂ ≤ d → r₁ ≠ r₂ →
      ip d (charPrim r₁) (charPrim r₂) = 0 := by
    intro r₁ r₂ hr1 hr2 hr1d hr2d hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ip_orthog_vprim (by omega) hlt hr2d (charPrim_isUnitPer r₁ (by omega)) (charPrim_inVPrim r₂ hr2)
    · rw [ip_conj_symm,
        ip_orthog_vprim (by omega) hgt hr1d (charPrim_isUnitPer r₂ (by omega)) (charPrim_inVPrim r₁ hr1),
        map_zero]
  have hmean : ip d indUnit (multiLayerPacket d K) = 0 := by
    unfold ip multiLayerPacket
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjK : j < K := Finset.mem_range.mp hj
    rw [← Finset.mul_sum]
    change ip d indUnit (charPrim (d - j)) = 0
    exact ip_orthog_vprim le_rfl (by omega) (by omega) (isUnitPer_indUnit 1 le_rfl) (charPrim_inVPrim (d - j) (by omega))
  have hnormG : normSqL2 d (multiLayerPacket d K) = (K : ℝ) := by
    have hC : (normSqL2 d (multiLayerPacket d K) : ℂ) = (K : ℂ) := by
      rw [normSqL2_eq_ip]
      unfold ip multiLayerPacket
      have hexp : ∑ x ∈ unitSet d,
          starRingEnd ℂ (∑ j ∈ Finset.range K, charPrim (d - j) x) *
          (∑ j' ∈ Finset.range K, charPrim (d - j') x) =
          ∑ j ∈ Finset.range K, ∑ j' ∈ Finset.range K,
            ∑ x ∈ unitSet d, starRingEnd ℂ (charPrim (d - j) x) * charPrim (d - j') x := by
        simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      rw [hexp, Finset.mul_sum]
      have hterm : ∀ j ∈ Finset.range K,
          ((1 : ℂ) / (2 * (3 : ℂ) ^ (d - 1))) *
            ∑ j' ∈ Finset.range K, ∑ x ∈ unitSet d, starRingEnd ℂ (charPrim (d - j) x) * charPrim (d - j') x = 1 := by
        intro j hj
        have hjK : j < K := Finset.mem_range.mp hj
        rw [Finset.mul_sum]
        rw [Finset.sum_eq_single j]
        · change ip d (charPrim (d - j)) (charPrim (d - j)) = 1
          rw [← normSqL2_eq_ip, normSqL2_level_inv (by omega) (by omega) (charPrim_isUnitPer (d - j) (by omega)),
            normSqL2_charPrim (d - j) (by omega), Complex.ofReal_one]
        · intro j' hj' hne
          have hj'K : j' < K := Finset.mem_range.mp hj'
          change ip d (charPrim (d - j)) (charPrim (d - j')) = 0
          exact hchar_orth (d - j) (d - j') (by omega) (by omega) (by omega) (by omega) (by omega)
        · intro h; exact absurd hj h
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact Complex.ofReal_injective hC
  have htau_char : ∀ (r : ℕ), 2 ≤ r → ∀ y : ℤ, y % 3 ≠ 0 →
      tauOp (charPrim r) y =
        Complex.exp (2 * Real.pi * Complex.I / ((3 : ℂ) ^ r)) * charPrim (r - 1) y := by
    intro r hr y hy3
    unfold tauOp charPrim
    have h3y1 : (3 * y + 1) % 3 ≠ 0 := by omega
    simp only [h3y1, hy3, ↓reduceIte]
    rw [← Complex.exp_add]
    congr 1
    have hpow : (3 : ℂ) ^ r = 3 * (3 : ℂ) ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    have h3ne : (3 : ℂ) ^ (r - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast; rw [hpow]; field_simp [h3ne]; ring
  have hip_tau : ip d (multiLayerPacket d K) (tauOp (multiLayerPacket d K)) =
      ∑ j ∈ Finset.range (K - 1), Complex.exp (2 * Real.pi * Complex.I / ((3 : ℂ) ^ (d - j))) := by
    unfold ip multiLayerPacket tauOp
    have hexp :
        ∑ x ∈ unitSet d,
          starRingEnd ℂ (∑ i ∈ Finset.range K, charPrim (d - i) x) *
          (∑ j ∈ Finset.range K, charPrim (d - j) (3 * x + 1)) =
        ∑ j ∈ Finset.range K,
          Complex.exp (2 * Real.pi * Complex.I / ((3 : ℂ) ^ (d - j))) *
          ∑ i ∈ Finset.range K,
            ∑ x ∈ unitSet d, starRingEnd ℂ (charPrim (d - i) x) * charPrim (d - j - 1) x := by
      have hpt : ∀ x ∈ unitSet d,
          starRingEnd ℂ (∑ i ∈ Finset.range K, charPrim (d - i) x) *
          (∑ j ∈ Finset.range K, charPrim (d - j) (3 * x + 1)) =
          ∑ j ∈ Finset.range K,
            Complex.exp (2 * Real.pi * Complex.I / ((3 : ℂ) ^ (d - j))) *
            ∑ i ∈ Finset.range K, starRingEnd ℂ (charPrim (d - i) x) * charPrim (d - j - 1) x := by
        intro x hx
        have hx3 : x % 3 ≠ 0 := (mem_unitSet.mp hx).2.2
        rw [map_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjK : j < K := Finset.mem_range.mp hj
        refine Finset.sum_congr rfl fun i _ => ?_
        have ht := htau_char (d - j) (by omega) x hx3
        unfold tauOp at ht
        rw [ht]; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [hexp, Finset.mul_sum]
    have hsplit : ∀ g : ℕ → ℂ, ∑ j ∈ Finset.range K, g j =
        (∑ j ∈ Finset.range (K - 1), g j) + g (K - 1) := fun g => by
      conv_lhs => rw [show K = (K - 1) + 1 by omega, Finset.sum_range_succ]
    rw [hsplit]
    have hlast0 : ((1 : ℂ) / (2 * (3 : ℂ) ^ (d - 1))) *
        (Complex.exp (2 * Real.pi * Complex.I / (3 : ℂ) ^ (d - (K - 1))) *
          ∑ i ∈ Finset.range K,
            ∑ x ∈ unitSet d, starRingEnd ℂ (charPrim (d - i) x) * charPrim (d - (K - 1) - 1) x) = 0 := by
      rw [← mul_assoc, mul_comm ((1 : ℂ) / (2 * (3 : ℂ) ^ (d - 1))), mul_assoc, Finset.mul_sum]
      have hzero : ∑ i ∈ Finset.range K,
          ((1 : ℂ) / (2 * (3 : ℂ) ^ (d - 1))) *
            ∑ x ∈ unitSet d, starRingEnd ℂ (charPrim (d - i) x) * charPrim (d - (K - 1) - 1) x = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hiK : i < K := Finset.mem_range.mp hi
        change ip d (charPrim (d - i)) (charPrim (d - (K - 1) - 1)) = 0
        exact hchar_orth (d - i) (d - (K - 1) - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [hzero, mul_zero]
    rw [hlast0, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjK : j < K - 1 := Finset.mem_range.mp hj
    rw [← mul_assoc, mul_comm ((1 : ℂ) / (2 * (3 : ℂ) ^ (d - 1))), mul_assoc, Finset.mul_sum]
    have hmatch : ∑ i ∈ Finset.range K,
        ((1 : ℂ) / (2 * (3 : ℂ) ^ (d - 1))) *
          ∑ x ∈ unitSet d, starRingEnd ℂ (charPrim (d - i) x) * charPrim (d - j - 1) x = 1 := by
      rw [Finset.sum_eq_single (j + 1)]
      · change ip d (charPrim (d - (j + 1))) (charPrim (d - j - 1)) = 1
        have heq : d - (j + 1) = d - j - 1 := by omega
        rw [heq, ← normSqL2_eq_ip,
          normSqL2_level_inv (by omega) (by omega) (charPrim_isUnitPer (d - j - 1) (by omega)),
          normSqL2_charPrim (d - j - 1) (by omega), Complex.ofReal_one]
      · intro i hi hne
        have hiK : i < K := Finset.mem_range.mp hi
        change ip d (charPrim (d - i)) (charPrim (d - j - 1)) = 0
        exact hchar_orth (d - i) (d - j - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [hmatch, mul_one]
  have hnormAG : normSqL2 (d + 1) (A_op (multiLayerPacket d K)) =
      (3 / 4 : ℝ) * (K : ℝ) +
        (3 / 8 : ℝ) * ∑ j ∈ Finset.range (K - 1), Real.cos (2 * Real.pi / (3 : ℝ) ^ (d - j)) := by
    rw [normSqL2_A_op_evolution (by omega) hG_per, hnormG, hip_tau, Complex.re_sum]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (2 * Real.pi * Complex.I / (3 : ℂ) ^ (d - j)) =
        ((2 * Real.pi / (3 : ℝ) ^ (d - j) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  exact ⟨hmean, hnormG, hnormAG⟩

/-- **Headline Theorem 5 (`theorem_WF5_scope_ceiling_binomial_floor_and_multilayer_barrier`):**
1. **Unconditional Jensen Binomial Floor (`referee-447.md` & `#503`):**
   For EVERY `m ≥ 1`,
   `∑ k ∈ Finset.range (m + 1), ((Nat.choose m k : ℝ) * (3 / 4) ^ (m - k) * (1 / 4) ^ k) ^ 2 ≤ (lambdaQ m : ℝ)`.
2. **Exact Multi-Layer `L²_0` Non-Contraction Barrier (`m = 1`):**
   - `normSqL2 2 (A_op indUnit) = 9 / 8` (`> 1`);
   - for EVERY `K ≥ 1` and `d ≥ K + 2`, the multi-layer packet `G := multiLayerPacket d K` has:
     - zero mean: `ip d indUnit G = 0`,
     - exact norm: `normSqL2 d G = (K : ℝ)`,
     - exact 1-step energy:
       `normSqL2 (d + 1) (A_op G) = (3 / 4 : ℝ) * (K : ℝ) + (3 / 8 : ℝ) * ∑ j ∈ Finset.range (K - 1), Real.cos (2 * Real.pi / (3 : ℝ) ^ (d - j))`;
   - hence for EVERY `K ≥ 4`, `lim_{d → ∞} normSqL2 (d + 1) (A_op (multiLayerPacket d K)) / normSqL2 d (multiLayerPacket d K) = 9 / 8 - 3 / (8 * K) > 1`
     (in particular, `∃ d, normSqL2 d (multiLayerPacket d K) < normSqL2 (d + 1) (A_op (multiLayerPacket d K))`). -/
theorem theorem_WF5_scope_ceiling_binomial_floor_and_multilayer_barrier :
    (∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.range (m + 1),
        ((Nat.choose m k : ℝ) * (3 / 4 : ℝ) ^ (m - k) * (1 / 4 : ℝ) ^ k) ^ 2 ≤
      (lambdaQ m : ℝ)) ∧
    (normSqL2 2 (A_op indUnit) = 9 / 8) ∧
    (∀ (K d : ℕ), 1 ≤ K → K + 2 ≤ d →
      ip d indUnit (multiLayerPacket d K) = 0 ∧
      normSqL2 d (multiLayerPacket d K) = (K : ℝ) ∧
      normSqL2 (d + 1) (A_op (multiLayerPacket d K)) =
        (3 / 4 : ℝ) * (K : ℝ) +
          (3 / 8 : ℝ) * ∑ j ∈ Finset.range (K - 1), Real.cos (2 * Real.pi / (3 : ℝ) ^ (d - j))) ∧
    (∀ K : ℕ, 4 ≤ K →
      Filter.Tendsto
        (fun d => normSqL2 (d + 1) (A_op (multiLayerPacket d K)) / normSqL2 d (multiLayerPacket d K))
        Filter.atTop (nhds (9 / 8 - 3 / (8 * (K : ℝ)))) ∧
      1 < (9 / 8 : ℝ) - 3 / (8 * (K : ℝ))) := by
  refine ⟨WF5_jensen_binomial_floor, WF5_normSqL2_A_op_indUnit, WF5_multiLayerPacket_identities, ?_⟩
  intro K hK4
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hgt1 : 1 < (9 / 8 : ℝ) - 3 / (8 * (K : ℝ)) := by
    have hK4R : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK4
    have h1 : 3 / (8 * (K : ℝ)) ≤ 3 / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hsum_tend : Filter.Tendsto
      (fun d : ℕ => ∑ j ∈ Finset.range (K - 1), Real.cos (2 * Real.pi / (3 : ℝ) ^ (d - j)))
      Filter.atTop (nhds ((K - 1 : ℕ) : ℝ)) := by
    have h1 : Filter.Tendsto
        (fun d : ℕ => ∑ j ∈ Finset.range (K - 1), Real.cos (2 * Real.pi / (3 : ℝ) ^ (d - j)))
        Filter.atTop (nhds (∑ _j ∈ Finset.range (K - 1), (1 : ℝ))) := by
      refine tendsto_finset_sum_R (Finset.range (K - 1))
        (fun j d => Real.cos (2 * Real.pi / (3 : ℝ) ^ (d - j))) (fun _ => (1 : ℝ)) fun j _ => ?_
      have hsub_inf : Filter.Tendsto (fun d : ℕ => d - j) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b; exact ⟨b + j, fun d hd => by omega⟩
      have hpow_inf : Filter.Tendsto (fun d : ℕ => (3 : ℝ) ^ (d - j)) Filter.atTop Filter.atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp hsub_inf
      have hdiv0 : Filter.Tendsto (fun d : ℕ => 2 * Real.pi / (3 : ℝ) ^ (d - j)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hpow_inf
      have hc := (Real.continuous_cos.tendsto 0).comp hdiv0
      change Filter.Tendsto (fun d : ℕ => Real.cos (2 * Real.pi / (3 : ℝ) ^ (d - j)))
        Filter.atTop (nhds (Real.cos 0)) at hc
      rwa [Real.cos_zero] at hc
    simpa [Finset.sum_const, nsmul_eq_mul, mul_one] using h1
  have hrat_tend : Filter.Tendsto
      (fun d : ℕ => ((3 / 4 : ℝ) * (K : ℝ) +
        (3 / 8 : ℝ) * ∑ j ∈ Finset.range (K - 1), Real.cos (2 * Real.pi / (3 : ℝ) ^ (d - j))) / (K : ℝ))
      Filter.atTop (nhds ((9 / 8 : ℝ) - 3 / (8 * (K : ℝ)))) := by
    have h1 := (((tendsto_const_nhds (x := (3 / 4 : ℝ) * (K : ℝ))).add
      ((tendsto_const_nhds (x := (3 / 8 : ℝ))).mul hsum_tend)).div_const (K : ℝ))
    have hlim_eq : ((3 / 4 : ℝ) * (K : ℝ) + (3 / 8 : ℝ) * ((K - 1 : ℕ) : ℝ)) / (K : ℝ) =
        (9 / 8 : ℝ) - 3 / (8 * (K : ℝ)) := by
      have hsub : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := Nat.cast_sub (by omega)
      rw [hsub]
      field_simp [ne_of_gt hKpos]
      ring
    rwa [hlim_eq] at h1
  refine ⟨hrat_tend.congr' ?_, hgt1⟩
  filter_upwards [Filter.eventually_ge_atTop (K + 2)] with d hd
  have ⟨_, hnormG, hnormAG⟩ := WF5_multiLayerPacket_identities K d (by omega) hd
  rw [hnormG, hnormAG]

end Collatz.Wave298.UnacceleratedWirschingOrthogonalSchurBound

#print axioms Collatz.Wave298.UnacceleratedWirschingOrthogonalSchurBound.theorem_WF5_layer_orthogonality_and_word_expansion
#print axioms Collatz.Wave298.UnacceleratedWirschingOrthogonalSchurBound.theorem_WF5_perron_frobenius_schur_bound_and_character_limit
#print axioms Collatz.Wave298.UnacceleratedWirschingOrthogonalSchurBound.theorem_WF5_exact_rational_lambda_1_to_9
#print axioms Collatz.Wave298.UnacceleratedWirschingOrthogonalSchurBound.theorem_WF5_unconditional_increment_bound_and_evolution
#print axioms Collatz.Wave298.UnacceleratedWirschingOrthogonalSchurBound.theorem_WF5_scope_ceiling_binomial_floor_and_multilayer_barrier
