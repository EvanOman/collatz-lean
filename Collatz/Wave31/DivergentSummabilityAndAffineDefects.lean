import Collatz.Wave29.BenfordPopcountAndCriticalDriftObstructions
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Powerset

/-!
# Wave 31B — Unconditional Refutation of `aperSeq` & All Affine-Spacing Tails, Permanent Closure of `c_∞ = ∞` (`∀ divergent x₀, ∑ 1 / x_K < ∞`), Signed Harmonic 3-Map Separation, & Conditional Full-Conjecture Reduction

This module formalizes four landmark results directly on frozen `Collatz.iter`
(`Collatz/Statement.lean`), with ZERO `RawFloor`, ZERO Baker, and ZERO `c_∞ < ∞` assumptions:

## Pillar 1 — Direct Unconditional Refutation of `aperSeq` (`no_aperSeq_tail`) & `2`-Adic Tschakaloff Irrationality
- **`aperSeq_weighted_diff_recurrence`:** General weighted-difference algebraic identity
  `c * b^m * D (k + 1) m = d * a^(m + k) * (a * D k (m + 2) - D k (m + 1))` for any sequence
  satisfying `c * b^m * V m = d * a^m * V (m + 1) + f`, together with exact non-vanishing and
  `2`-adic valuation `twoValInt (D k m) = 17 * k + 12 * k * m + 12 * k * (k - 1)` for `aperSeq`.
- **`aperSeq_finite_horizon_quad_lower_bound`:** Combines the `2`-adic lower bound
  `|D n 0| ≥ 2^(12 n^2 + 5 n)` with the Archimedean upper bound `|D n 0| ≤ 2^(7 n^2 + 6 n) * q_0`
  to force `q_0 ≥ 2^(5 n^2 - n)` at every finite horizon `n`.
- **`no_aperSeq_tail`:** Unconditional refutation of `aperSeq` at EVERY odd start `x₀` and EVERY
  shift `K₀` on frozen `Collatz.iter`.
- **`aperSeq_two_adic_tschakaloff_irrational`:** Companion `2`-adic Tschakaloff irrationality
  theorem: no rational `A / B` (`B` odd) matches the `aperSeq` recurrence modulo all powers of `2`.

## Pillar 2 — Generalized Affine-Spacing Refutation (`no_affine_spacing_divergent_tail` via `256 > 243`)
- **`no_affine_spacing_divergent_tail`:** For ANY nonempty positive valuation block `p`, ANY
  defect word `e`, ANY `r : ℕ`, and ANY `h ≥ 1`, NO divergent positive odd Syracuse orbit on
  frozen `Collatz.iter` can realize the affine-spacing tail
  `p^r ++ e ++ p^(r + h) ++ e ++ p^(r + 2h) ++ e ++ ...`. Uses the sharp integer inequality
  `a^8 = 2^(8 h S) ≥ 256^(h K) > 243^(h K) = b^5`, which fails for `5n + 1` (`256 < 3125`).

## Pillar 3 — Permanent Unconditional Closure of `c_∞ = ∞` (`divergent_odd_reciprocal_summable` & `divergent_summable_syrTerm`)
- **`divergent_shortcut_reciprocal_tail_bound`:** Via the shortcut parity-vector bijection mod `2^b`
  and dyadic shell counting `A_b - A_{b-1} ≤ 2 ((1 + √3) / √2)^b`, proves summability and explicit
  geometric tail decay `≤ 4 ρ^(L + 1) / (1 - ρ)` (`ρ = (1 + √3) / (2 √2) < 97/100`).
- **`divergent_odd_reciprocal_summable`** & **`divergent_summable_syrTerm`:** Permanently closes
  the `c_∞ = ∞` slow-divergence channel on frozen `Collatz.iter`: EVERY divergent odd orbit has
  `∑ 1 / x_K < ∞` and `c_∞ < ∞` unconditionally.
- **`divergent_unconditional_drift_deficit_and_msb_rigidity`:** Unconditionally activates
  `K log₂ 3 - S_K → +∞`, `2 K - S_K > (2 - log₂ 3) K + B`, and Wave 27B's `O(1)` Sturmian MSB-carry
  window rigidity for every divergent orbit.

## Pillar 4 — Signed Harmonic Functional 3-Map Separation (`F(m)`) & Conditional Full-Conjecture Theorem (`weighted_parity_ineq_implies_conjecture`)
- **`signed_harmonic_valuation_three_map_separation`:** Proves `F(m) ∈ (7/3, 3)`, `F(m) → 3⁻`,
  and strictly `> 50%` reciprocal-height mass at `x_i ≡ 3 (mod 4)` on `3n + 1`, contrasted against
  `F_{3x-1}(m) > 3` and `F_{5x+1}(m) < 5/3`.
- **`weighted_parity_ineq_implies_conjecture`:** Proves `(H : ∃ N₀, ∀ N ≥ N₀, 20 * B_N N ≤ 11 * Z_N N) → Collatz.Conjecture`
  directly on frozen `Collatz/Statement.lean`, plus **`wave31b_honest_wall`** proving the exact
  `3n - 1` (`7^N` fixed-point violation) and `5n + 1` (`13/2 > 4 √2` and `256 < 3125`) contrasts.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave31.DivergentSummabilityAndAffineDefects

open Collatz
open Collatz.Wave18.SeventyFourPinningAndEscapeDecay
open Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes hiding oddCount
open Collatz.Wave22.FunctionFieldCollatzAndCarryBarrier
open Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler
open Collatz.Wave26.GlobalIntegralityAndCarryDivergence
open Collatz.Wave27.SublinearAperiodicDivergenceAndCarryCoupling
open Collatz.Wave28.SturmianMahlerCarryAndMultiDefect
open Collatz.Wave29.BenfordPopcountAndCriticalDriftObstructions
open Filter Topology
open scoped Classical

/-! ## Section 0: Shared Public Definitions & Elementary `2`-Adic / Arithmetic Helpers -/

section SharedDefsAndHelpers

/-- `2`-adic valuation on `ℤ` via `twoVal z.natAbs`. -/
def twoValInt (z : ℤ) : ℕ :=
  twoVal z.natAbs

/-- Weighted difference operator `D_k(m)` associated to parameters `(a, b : ℤ)` and sequence `V`. -/
def weightedDiff (a b : ℤ) (V : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, m => V m
  | k + 1, m => b ^ (k + 1) * weightedDiff a b V k (m + 1) - a ^ k * weightedDiff a b V k m

/-- Exact `2`-adic Tschakaloff denominator `Den_m = ∏_{j < m} (81 * 6561^j)` for `aperSeq`. -/
def aperDen : ℕ → ℤ
  | 0 => 1
  | m + 1 => 81 * (6561 : ℤ) ^ m * aperDen m

/-- Exact `2`-adic Tschakaloff numerator `Num_m` for `aperSeq`. -/
def aperNum : ℕ → ℤ
  | 0 => 0
  | m + 1 => 81 * (6561 : ℤ) ^ m * aperNum m + 5 * (2 : ℤ) ^ (6 * m * m + 11 * m)

/-- Starting odd-step index of the `m`-th block `p^(r + h*m) ++ e` in an affine-spacing tail. -/
def affineBlockPos (K₀ : ℕ) (p e : List ℕ) (r h m : ℕ) : ℕ :=
  K₀ + m * (r * p.length + e.length) + (m * (m - 1) / 2) * (h * p.length)

private theorem two_mul_243_pow14_le_31b : (2 : ℤ) * (243 : ℤ) ^ 14 ≤ (256 : ℤ) ^ 14 := by
  decide

private theorem abs_sub_mul_le_31b {p q x y : ℤ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    |p * x - q * y| ≤ p * |x| + q * |y| := by
  calc |p * x - q * y|
      ≤ |p * x| + |q * y| := abs_sub _ _
    _ = p * |x| + q * |y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq]

private theorem twoVal_of_odd_31b {n : ℕ} (h : n % 2 = 1) : twoVal n = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    unfold twoVal
    have hne : (k + 1) % 2 ≠ 0 := by omega
    simp [hne]

private theorem twoVal_two_mul_31b {n : ℕ} (hn : 0 < n) : twoVal (2 * n) = twoVal n + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
  rw [hm]
  conv_lhs => unfold twoVal
  have hev : (m + 1) % 2 = 0 := by omega
  have hdiv : (m + 1) / 2 = n := by omega
  simp [hev, hdiv]

private theorem twoVal_spec_31b {n : ℕ} (hn : 0 < n) :
    2 ^ twoVal n * (n / 2 ^ twoVal n) = n ∧ (n / 2 ^ twoVal n) % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hev : n % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hm_pos : 0 < m := by omega
      have hsub := ih m (by omega) hm_pos
      rw [twoVal_two_mul_31b hm_pos, pow_succ']
      have hdiv : 2 * m / (2 * 2 ^ twoVal m) = m / 2 ^ twoVal m :=
        Nat.mul_div_mul_left m (2 ^ twoVal m) (by decide)
      rw [hdiv]
      exact ⟨by rw [mul_assoc, hsub.1], hsub.2⟩
    · have hodd : n % 2 = 1 := by omega
      rw [twoVal_of_odd_31b hodd]
      simpa using hodd

private theorem twoVal_two_pow_mul_31b (a : ℕ) {n : ℕ} (hn : 0 < n) :
    twoVal (2 ^ a * n) = a + twoVal n := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_assoc, twoVal_two_mul_31b (by positivity), ih]
    omega

private theorem twoVal_unique_31b {n a y : ℕ} (hy : y % 2 = 1) (h : 2 ^ a * y = n) :
    twoVal n = a := by
  have hy_pos : 0 < y := by omega
  rw [← h, twoVal_two_pow_mul_31b a hy_pos, twoVal_of_odd_31b hy, add_zero]

private theorem twoValInt_spec_31b {z : ℤ} (hz : z ≠ 0) :
    ∃ u : ℤ, u % 2 = 1 ∧ z = (2 : ℤ) ^ twoValInt z * u := by
  have hn : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  have hsp := twoVal_spec_31b hn
  set v := twoVal z.natAbs
  set q := z.natAbs / 2 ^ v
  have hq_odd : q % 2 = 1 := hsp.2
  have hq_eq : 2 ^ v * q = z.natAbs := hsp.1
  have hv_eq : twoValInt z = v := rfl
  rw [hv_eq]
  rcases Int.natAbs_eq z with hpos | hneg
  · refine ⟨(q : ℤ), by omega, ?_⟩
    have : (z : ℤ) = ((2 ^ v * q : ℕ) : ℤ) := by rw [hq_eq, ← hpos]
    push_cast at this
    exact this
  · refine ⟨-(q : ℤ), by omega, ?_⟩
    have : (z : ℤ) = -((2 ^ v * q : ℕ) : ℤ) := by rw [hq_eq]; linarith
    push_cast at this
    linarith

private theorem twoValInt_unique_31b {z u : ℤ} {a : ℕ} (hu : u % 2 = 1)
    (h : z = (2 : ℤ) ^ a * u) : z ≠ 0 ∧ twoValInt z = a := by
  have hu_ne : u ≠ 0 := by omega
  have hz_ne : z ≠ 0 := by rw [h]; exact mul_ne_zero (by positivity) hu_ne
  have hu_nat_odd : u.natAbs % 2 = 1 := by
    have : (u.natAbs : ℤ) % 2 = 1 := by
      rcases Int.natAbs_eq u with hp | hn <;> omega
    omega
  have hnat : 2 ^ a * u.natAbs = z.natAbs := by
    have h1 := congrArg Int.natAbs h
    simp only [Int.natAbs_mul, Int.natAbs_pow] at h1
    simpa using h1.symm
  exact ⟨hz_ne, twoVal_unique_31b hu_nat_odd hnat⟩

private theorem twoValInt_dvd_abs_31b {z : ℤ} (hz : z ≠ 0) :
    (2 : ℤ) ^ twoValInt z ≤ |z| := by
  set vz := twoValInt z
  obtain ⟨u, hu, heq⟩ := twoValInt_spec_31b hz
  have hu1 : (1 : ℤ) ≤ |u| := Int.one_le_abs (by omega)
  have hmul : |z| = (2 : ℤ) ^ vz * |u| := by
    rw [heq, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ vz)]
  rw [hmul]
  nlinarith [show (0 : ℤ) < (2 : ℤ) ^ vz by positivity]

private theorem twoValInt_sub_of_lt_31b {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hlt : twoValInt y < twoValInt x) :
    x - y ≠ 0 ∧ twoValInt (x - y) = twoValInt y := by
  set vx := twoValInt x
  set vy := twoValInt y
  obtain ⟨ux, hux, heqx⟩ := twoValInt_spec_31b hx
  obtain ⟨uy, huy, heqy⟩ := twoValInt_spec_31b hy
  have hd : 1 ≤ vx - vy := by omega
  have hrew : x - y = (2 : ℤ) ^ vy * ((2 : ℤ) ^ (vx - vy) * ux - uy) := by
    calc x - y = (2 : ℤ) ^ vx * ux - (2 : ℤ) ^ vy * uy := by rw [heqx, heqy]
      _ = (2 : ℤ) ^ vy * (2 : ℤ) ^ (vx - vy) * ux - (2 : ℤ) ^ vy * uy := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      _ = (2 : ℤ) ^ vy * ((2 : ℤ) ^ (vx - vy) * ux - uy) := by ring
  have hodd : ((2 : ℤ) ^ (vx - vy) * ux - uy) % 2 = 1 := by
    have h2ev : (2 : ℤ) ^ (vx - vy) % 2 = 0 := by
      rw [show vx - vy = (vx - vy - 1) + 1 by omega, pow_succ]
      omega
    have hmul_ev : ((2 : ℤ) ^ (vx - vy) * ux) % 2 = 0 := by
      rw [Int.mul_emod, h2ev]; simp
    omega
  exact twoValInt_unique_31b hodd hrew

private theorem twoValInt_add_of_lt_31b {x y : ℤ} (hy : y ≠ 0)
    (hdvd : (2 : ℤ) ^ (twoValInt y + 1) ∣ x) :
    x + y ≠ 0 ∧ twoValInt (x + y) = twoValInt y := by
  set vy := twoValInt y
  obtain ⟨k, rfl⟩ := hdvd
  obtain ⟨uy, huy, heqy⟩ := twoValInt_spec_31b hy
  have hrew : (2 : ℤ) ^ (vy + 1) * k + y = (2 : ℤ) ^ vy * (2 * k + uy) := by
    calc (2 : ℤ) ^ (vy + 1) * k + y = (2 : ℤ) ^ (vy + 1) * k + (2 : ℤ) ^ vy * uy := by rw [heqy]
      _ = (2 : ℤ) ^ vy * (2 * k + uy) := by rw [pow_succ]; ring
  have hodd : (2 * k + uy) % 2 = 1 := by omega
  exact twoValInt_unique_31b hodd hrew

private theorem twoValInt_mul_two_pow_31b {z : ℤ} (hz : z ≠ 0) (a : ℕ) :
    (2 : ℤ) ^ a * z ≠ 0 ∧ twoValInt ((2 : ℤ) ^ a * z) = a + twoValInt z := by
  set vz := twoValInt z
  obtain ⟨u, hu, heq⟩ := twoValInt_spec_31b hz
  have hrew : (2 : ℤ) ^ a * z = (2 : ℤ) ^ (a + vz) * u := by
    calc (2 : ℤ) ^ a * z = (2 : ℤ) ^ a * ((2 : ℤ) ^ vz * u) := by rw [heq]
      _ = (2 : ℤ) ^ (a + vz) * u := by rw [← mul_assoc, ← pow_add]
  exact twoValInt_unique_31b hu hrew

private theorem twoValInt_mul_odd_31b {c z : ℤ} (hc : c % 2 = 1) (hz : z ≠ 0) :
    c * z ≠ 0 ∧ twoValInt (c * z) = twoValInt z := by
  set vz := twoValInt z
  obtain ⟨u, hu, heq⟩ := twoValInt_spec_31b hz
  have hrew : c * z = (2 : ℤ) ^ vz * (c * u) := by
    calc c * z = c * ((2 : ℤ) ^ vz * u) := by rw [heq]
      _ = (2 : ℤ) ^ vz * (c * u) := by ring
  have hodd : (c * u) % 2 = 1 := by
    rw [Int.mul_emod, hc, hu]; decide
  exact twoValInt_unique_31b hodd hrew

private theorem odd_pow_int_31b {b : ℤ} (hb : b % 2 = 1) (m : ℕ) : b ^ m % 2 = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Int.mul_emod, ih, hb]; decide

private theorem syr_spec_31b (x : ℕ) :
    2 ^ syrVal x * syr x = 3 * x + 1 ∧ syr x % 2 = 1 :=
  twoVal_spec_31b (Nat.succ_pos (3 * x))

private theorem syrOdd_add_31b (x a b : ℕ) :
    syrOdd x (a + b) = syrOdd (syrOdd x a) b := by
  induction a generalizing x with
  | zero => simp [syrOdd, syrIter, syrCIter]
  | succ a ih => rw [Nat.succ_add]; exact ih (syr x)

private theorem patCarry_spec_31b (p : List ℕ) :
    ∀ x : ℕ, syrValVec x p.length = p →
      2 ^ p.sum * syrOdd x p.length = 3 ^ p.length * x + patCarry p := by
  induction p with
  | nil =>
    intro x _
    simp [patCarry, syrOdd, syrIter, syrCIter]
  | cons a rest ih =>
    intro x hvec
    simp only [List.length_cons, syrValVec, syrCValVec, List.cons.injEq] at hvec
    rcases hvec with ⟨ha, hrest⟩
    have hih := ih (syr x) hrest
    have hstep : 2 ^ a * syr x = 3 * x + 1 := by
      rw [← ha]; exact (syr_spec_31b x).1
    have hiter : syrOdd x (rest.length + 1) = syrOdd (syr x) rest.length := rfl
    rw [List.sum_cons, List.length_cons, pow_add, hiter, mul_assoc, hih, mul_add,
        ← mul_assoc, mul_comm (2 ^ a) (3 ^ rest.length), mul_assoc, hstep, patCarry, pow_succ]
    ring

private theorem tri_succ_31b (j : ℕ) : j * (j - 1) / 2 + j = (j + 1) * j / 2 := by
  have hev : 2 ∣ j * (j - 1) := by
    cases j with
    | zero => simp
    | succ k =>
      simpa [Nat.mul_comm] using Nat.even_mul_succ_self k |>.two_dvd
  have h1 : j * (j - 1) + 2 * j = (j + 1) * j := by
    cases j with
    | zero => simp
    | succ k => simp; ring
  omega

private theorem two_mul_add_mul_pred_31b (k : ℕ) : 2 * k + k * (k - 1) = (k + 1) * k := by
  cases k with
  | zero => simp
  | succ j => simp; ring

private theorem pow_two_gt_self_31b (n : ℕ) : n < 2 ^ n :=
  Nat.lt_two_pow_self

end SharedDefsAndHelpers

/-! ## Section 1: Pillar 1 — Direct Unconditional Refutation of `aperSeq` (`no_aperSeq_tail`) & `2`-Adic Tschakaloff Irrationality -/

section Pillar1AperSeqAndTschakaloff

/-- Core algebraic identity for `weightedDiff` under `c * b^m * V m = d * a^m * V (m + 1) + f`. -/
private theorem weightedDiff_recurrence_gen {a b c d f : ℤ} {V : ℕ → ℤ} {M : ℕ}
    (hrec : ∀ m : ℕ, m < M → c * b ^ m * V m = d * a ^ m * V (m + 1) + f) :
    ∀ k m : ℕ, m + k + 1 < M →
      c * b ^ m * weightedDiff a b V (k + 1) m =
        d * a ^ (m + k) * (a * weightedDiff a b V k (m + 2) - weightedDiff a b V k (m + 1)) := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have h0 := hrec m (by omega)
    have h1 := hrec (m + 1) (by omega)
    simp only [weightedDiff, zero_add, pow_one, pow_zero, one_mul, add_zero]
    have hstep : c * b ^ m * (b * V (m + 1) - V m) =
        c * b ^ (m + 1) * V (m + 1) - c * b ^ m * V m := by
      rw [pow_succ]; ring
    rw [hstep, h1, h0, pow_succ]
    ring
  | succ k ih =>
    intro m hm
    have ih0 := ih m (by omega)
    have ih1 := ih (m + 1) (by omega)
    have hdef : weightedDiff a b V (k + 2) m =
        b ^ (k + 2) * weightedDiff a b V (k + 1) (m + 1) -
          a ^ (k + 1) * weightedDiff a b V (k + 1) m := rfl
    have hD1_1 : weightedDiff a b V (k + 1) (m + 1) =
        b ^ (k + 1) * weightedDiff a b V k (m + 2) - a ^ k * weightedDiff a b V k (m + 1) := rfl
    have hD1_2 : weightedDiff a b V (k + 1) (m + 2) =
        b ^ (k + 1) * weightedDiff a b V k (m + 3) - a ^ k * weightedDiff a b V k (m + 2) := rfl
    have hstep : c * b ^ m * (b ^ (k + 2) * weightedDiff a b V (k + 1) (m + 1) -
          a ^ (k + 1) * weightedDiff a b V (k + 1) m) =
        b ^ (k + 1) * (c * b ^ (m + 1) * weightedDiff a b V (k + 1) (m + 1)) -
          a ^ (k + 1) * (c * b ^ m * weightedDiff a b V (k + 1) m) := by
      rw [pow_succ b m, pow_succ b (k + 1)]; ring
    rw [hdef, hstep, ih1, ih0]
    have hm12 : m + 1 + 2 = m + 3 := by omega
    have hm11 : m + 1 + 1 = m + 2 := by omega
    have hpa1 : a ^ (m + 1 + k) = a ^ (m + k + 1) := by congr 1; omega
    have hpa2 : a ^ (k + 1) * (d * a ^ (m + k) * (a * weightedDiff a b V k (m + 2) - weightedDiff a b V k (m + 1))) =
        d * a ^ (m + k + 1) * (a ^ k * (a * weightedDiff a b V k (m + 2) - weightedDiff a b V k (m + 1))) := by
      rw [show a ^ (k + 1) = a * a ^ k by rw [pow_succ]; ring,
          show a ^ (m + k + 1) = a * a ^ (m + k) by rw [pow_succ]; ring]
      ring
    rw [hm12, hm11, hpa1, hpa2, hD1_2, hD1_1, show m + (k + 1) = m + k + 1 by omega]
    ring

/-- Core exact `2`-adic valuation theorem for `weightedDiff` when `a = 2^α` (`α ≥ 1`),
`d = 2^δ`, `b, c` odd, and `twoValInt (V m) = v` for `m₀ ≤ m ≤ M`. -/
private theorem weightedDiff_twoValInt_gen {α δ v m₀ M : ℕ} {b c f : ℤ} {V : ℕ → ℤ}
    (hα : 1 ≤ α) (hb : b % 2 = 1) (hc : c % 2 = 1)
    (hrec : ∀ m : ℕ, m < M → c * b ^ m * V m = (2 : ℤ) ^ δ * ((2 : ℤ) ^ α) ^ m * V (m + 1) + f)
    (hV : ∀ m : ℕ, m₀ ≤ m → m ≤ M → V m ≠ 0 ∧ twoValInt (V m) = v) :
    ∀ k m : ℕ, m₀ ≤ m → m + 2 * k ≤ M →
      weightedDiff ((2 : ℤ) ^ α) b V k m ≠ 0 ∧
      twoValInt (weightedDiff ((2 : ℤ) ^ α) b V k m) =
        v + k * δ + α * k * m + α * (k * (k - 1)) := by
  set a : ℤ := (2 : ℤ) ^ α
  set d : ℤ := (2 : ℤ) ^ δ
  intro k
  induction k with
  | zero =>
    intro m hm0 hmM
    simpa [weightedDiff] using hV m hm0 (by omega)
  | succ k ih =>
    intro m hm0 hmM
    have h1 := ih (m + 1) (by omega) (by omega)
    have h2 := ih (m + 2) (by omega) (by omega)
    have ha2 : a * weightedDiff a b V k (m + 2) ≠ 0 ∧
        twoValInt (a * weightedDiff a b V k (m + 2)) =
          α + (v + k * δ + α * k * (m + 2) + α * (k * (k - 1))) := by
      have ht := twoValInt_mul_two_pow_31b h2.1 α
      rw [h2.2] at ht
      exact ht
    have hlt : twoValInt (weightedDiff a b V k (m + 1)) <
        twoValInt (a * weightedDiff a b V k (m + 2)) := by
      rw [h1.2, ha2.2]
      have hpos : 0 < α * (k + 1) := Nat.mul_pos hα (Nat.succ_pos k)
      have hdiff : α + (v + k * δ + α * k * (m + 2) + α * (k * (k - 1))) =
          (v + k * δ + α * k * (m + 1) + α * (k * (k - 1))) + α * (k + 1) := by ring
      omega
    have hsub := twoValInt_sub_of_lt_31b ha2.1 h1.1 hlt
    have hsub_val : twoValInt (a * weightedDiff a b V k (m + 2) - weightedDiff a b V k (m + 1)) =
        v + k * δ + α * k * (m + 1) + α * (k * (k - 1)) := by
      rw [hsub.2, h1.2]
    have hrec_k := weightedDiff_recurrence_gen hrec k m (by omega)
    have hrhs_pow : d * a ^ (m + k) = (2 : ℤ) ^ (δ + α * (m + k)) := by
      dsimp only [d, a]
      rw [← pow_mul, ← pow_add]
    have hrhs := twoValInt_mul_two_pow_31b hsub.1 (δ + α * (m + k))
    rw [← hrhs_pow, ← hrec_k] at hrhs
    have hcb_odd : (c * b ^ m) % 2 = 1 := by
      rw [Int.mul_emod, hc, odd_pow_int_31b hb m]; decide
    have hD_ne : weightedDiff a b V (k + 1) m ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hrhs
      exact hrhs.1 rfl
    have hlhs := twoValInt_mul_odd_31b hcb_odd hD_ne
    have hval_eq : twoValInt (weightedDiff a b V (k + 1) m) =
        δ + α * (m + k) + (v + k * δ + α * k * (m + 1) + α * (k * (k - 1))) := by
      rw [← hlhs.2, hrhs.2, hsub_val]
    have harith : δ + α * (m + k) + (v + k * δ + α * k * (m + 1) + α * (k * (k - 1))) =
        v + (k + 1) * δ + α * (k + 1) * m + α * ((k + 1) * k) := by
      have h2k := two_mul_add_mul_pred_31b k
      calc δ + α * (m + k) + (v + k * δ + α * k * (m + 1) + α * (k * (k - 1)))
          = v + (k + 1) * δ + α * (k + 1) * m + α * (2 * k + k * (k - 1)) := by ring
        _ = v + (k + 1) * δ + α * (k + 1) * m + α * ((k + 1) * k) := by rw [h2k]
    refine ⟨hD_ne, ?_⟩
    simpa [Nat.add_sub_cancel] using hval_eq.trans harith

/-- **Pillar 1.1 Flagship — Weighted-Difference Recurrence & Exact `2`-Adic Valuations (`aperSeq_weighted_diff_recurrence`):**
1. General algebraic recurrence: for any `(a, b, c, d, f : ℤ)` and `V : ℕ → ℤ` satisfying
   `c * b^m * V m = d * a^m * V (m + 1) + f` for `m < M`,
   `c * b^m * weightedDiff a b V (k + 1) m = d * a^(m + k) * (a * weightedDiff a b V k (m + 2) - weightedDiff a b V k (m + 1))`.
2. `aperSeq` exact `2`-adic valuation: for any `q_0, ..., q_{2n}` with `q m % 2 = 1` and
   `81 * 6561^m * q m = 131072 * 4096^m * q (m + 1) + 5` (`m < 2n`), every `D k m` with
   `m + 2k ≤ 2n` is nonzero and satisfies `twoValInt (D k m) = 17 * k + 12 * k * m + 12 * k * (k - 1)`. -/
theorem aperSeq_weighted_diff_recurrence :
    (∀ (a b c d f : ℤ) (V : ℕ → ℤ) (M : ℕ),
      (∀ m : ℕ, m < M → c * b ^ m * V m = d * a ^ m * V (m + 1) + f) →
      ∀ k m : ℕ, m + k + 1 < M →
        c * b ^ m * weightedDiff a b V (k + 1) m =
          d * a ^ (m + k) * (a * weightedDiff a b V k (m + 2) - weightedDiff a b V k (m + 1))) ∧
    (∀ (n : ℕ) (q : ℕ → ℕ),
      (∀ m : ℕ, m ≤ 2 * n → q m % 2 = 1) →
      (∀ m : ℕ, m < 2 * n → 81 * 6561 ^ m * q m = 131072 * 4096 ^ m * q (m + 1) + 5) →
      ∀ k m : ℕ, m + 2 * k ≤ 2 * n →
        weightedDiff 4096 6561 (fun j => (q j : ℤ)) k m ≠ 0 ∧
        twoValInt (weightedDiff 4096 6561 (fun j => (q j : ℤ)) k m) =
          17 * k + 12 * k * m + 12 * k * (k - 1)) := by
  refine ⟨fun a b c d f V M hrec => weightedDiff_recurrence_gen hrec, ?_⟩
  intro n q hodd hrec k m hkm
  have hrecZ : ∀ j : ℕ, j < 2 * n →
      (81 : ℤ) * (6561 : ℤ) ^ j * (q j : ℤ) =
        (2 : ℤ) ^ 17 * ((2 : ℤ) ^ 12) ^ j * (q (j + 1) : ℤ) + 5 := by
    intro j hj
    have h := hrec j hj
    have hZ : ((81 * 6561 ^ j * q j : ℕ) : ℤ) =
        ((131072 * 4096 ^ j * q (j + 1) + 5 : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at hZ
    simpa [show (131072 : ℤ) = (2 : ℤ) ^ 17 by norm_num,
           show (4096 : ℤ) = (2 : ℤ) ^ 12 by norm_num] using hZ
  have hV : ∀ j : ℕ, 0 ≤ j → j ≤ 2 * n → (q j : ℤ) ≠ 0 ∧ twoValInt (q j : ℤ) = 0 := by
    intro j _ hj
    have ho := hodd j hj
    exact twoValInt_unique_31b (a := 0) (u := (q j : ℤ)) (by omega) (by simp)
  have hgen := weightedDiff_twoValInt_gen (α := 12) (δ := 17) (v := 0) (m₀ := 0) (M := 2 * n)
    (b := 6561) (c := 81) (f := 5) (V := fun j => (q j : ℤ))
    (by decide) (by decide) (by decide) hrecZ hV k m (Nat.zero_le m) hkm
  have h4096 : ((2 : ℤ) ^ 12) = 4096 := by norm_num
  rw [h4096] at hgen
  refine ⟨hgen.1, ?_⟩
  rw [hgen.2]
  ring

/-- **Pillar 1.2 Flagship — Quadratic Finite-Horizon Lower Bound on `aperSeq` (`aperSeq_finite_horizon_quad_lower_bound`):**
For any `n : ℕ` and odd positive integers `q_0, ..., q_{2n}` satisfying
`81 * 6561^m * q m = 131072 * 4096^m * q (m + 1) + 5` for `m < 2n`:
1. `2^(12 n^2 + 5 n) ≤ |D n 0|`,
2. `|D n 0| ≤ 2^(7 n^2 + 6 n) * q_0`,
3. `2^(5 n^2 - n) ≤ q_0`! -/
theorem aperSeq_finite_horizon_quad_lower_bound (n : ℕ) (q : ℕ → ℕ)
    (hodd : ∀ m : ℕ, m ≤ 2 * n → q m % 2 = 1)
    (hrec : ∀ m : ℕ, m < 2 * n → 81 * 6561 ^ m * q m = 131072 * 4096 ^ m * q (m + 1) + 5) :
    (2 : ℤ) ^ (12 * n * n + 5 * n) ≤ |weightedDiff 4096 6561 (fun j => (q j : ℤ)) n 0| ∧
    |weightedDiff 4096 6561 (fun j => (q j : ℤ)) n 0| ≤ (2 : ℤ) ^ (7 * n * n + 6 * n) * (q 0 : ℤ) ∧
    2 ^ (5 * n * n - n) ≤ q 0 := by
  -- 1. Lower bound from exact 2-adic valuation
  have hval := aperSeq_weighted_diff_recurrence.2 n q hodd hrec n 0 (by omega)
  have hexp_eq : 17 * n + 12 * n * 0 + 12 * n * (n - 1) = 12 * n * n + 5 * n := by
    cases n with
    | zero => simp
    | succ k => simp; ring
  have hlb : (2 : ℤ) ^ (12 * n * n + 5 * n) ≤
      |weightedDiff 4096 6561 (fun j => (q j : ℤ)) n 0| := by
    have hd := twoValInt_dvd_abs_31b hval.1
    rw [hval.2, hexp_eq] at hd
    exact hd
  -- 2. Archimedean upper bound on `q j` for `j ≤ n`
  have hq_step : ∀ m : ℕ, m < 2 * n → q (m + 1) ≤ 2 ^ m * q m := by
    intro m hm
    have h := hrec m hm
    have h6561 : 6561 ^ m ≤ (2 * 4096) ^ m := Nat.pow_le_pow_left (by decide) m
    rw [mul_pow] at h6561
    have h81 : 81 * 6561 ^ m * q m ≤ 131072 * 4096 ^ m * (2 ^ m * q m) := by
      calc 81 * 6561 ^ m * q m
          ≤ 131072 * (2 ^ m * 4096 ^ m) * q m := by
            have h1 : 81 * 6561 ^ m ≤ 131072 * (2 ^ m * 4096 ^ m) :=
              Nat.mul_le_mul (by decide) h6561
            exact Nat.mul_le_mul_right (q m) h1
        _ = 131072 * 4096 ^ m * (2 ^ m * q m) := by ring
    have hmul : 131072 * 4096 ^ m * q (m + 1) ≤ 131072 * 4096 ^ m * (2 ^ m * q m) := by omega
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have hq_le : ∀ j : ℕ, j ≤ n → q j ≤ 2 ^ (j * (j - 1) / 2) * q 0 := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := hq_step j (by omega)
      have h2 := ih (by omega)
      calc q (j + 1)
          ≤ 2 ^ j * q j := h1
        _ ≤ 2 ^ j * (2 ^ (j * (j - 1) / 2) * q 0) := Nat.mul_le_mul_left _ h2
        _ = 2 ^ (j * (j - 1) / 2 + j) * q 0 := by rw [← mul_assoc, ← pow_add, add_comm]
        _ = 2 ^ ((j + 1) * j / 2) * q 0 := by rw [tri_succ_31b]
        _ = 2 ^ ((j + 1) * (j + 1 - 1) / 2) * q 0 := by simp
  have hq_unif : ∀ j : ℕ, j ≤ n → |(q j : ℤ)| ≤ (2 : ℤ) ^ (n * (n - 1) / 2) * (q 0 : ℤ) := by
    intro j hj
    have h1 := hq_le j hj
    have hexp : j * (j - 1) / 2 ≤ n * (n - 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul hj (Nat.sub_le_sub_right hj 1))
    have hpow : 2 ^ (j * (j - 1) / 2) ≤ 2 ^ (n * (n - 1) / 2) :=
      Nat.pow_le_pow_right (by decide) hexp
    have hnat : q j ≤ 2 ^ (n * (n - 1) / 2) * q 0 :=
      le_trans h1 (Nat.mul_le_mul_right (q 0) hpow)
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast hnat
  -- 3. Inductive Archimedean upper bound on `|D k m|` for `k + m ≤ n`
  have hcoeff : ∀ k : ℕ, (6561 : ℤ) ^ (k + 1) + (4096 : ℤ) ^ k ≤ (2 : ℤ) ^ (13 * (k + 1)) := by
    intro k
    have h4096 : (4096 : ℤ) ^ k ≤ (6561 : ℤ) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have h6561 : (6561 : ℤ) ^ k ≤ (8192 : ℤ) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have h8192 : (8192 : ℤ) ^ (k + 1) = (2 : ℤ) ^ (13 * (k + 1)) := by
      rw [show (8192 : ℤ) = (2 : ℤ) ^ 13 by norm_num, ← pow_mul]
    rw [← h8192, pow_succ (8192 : ℤ) k, pow_succ (6561 : ℤ) k]
    nlinarith [show (0 : ℤ) ≤ (6561 : ℤ) ^ k by positivity]
  have hD_le : ∀ k m : ℕ, k + m ≤ n →
      |weightedDiff 4096 6561 (fun j => (q j : ℤ)) k m| ≤
        (2 : ℤ) ^ (13 * (k * (k + 1) / 2)) * ((2 : ℤ) ^ (n * (n - 1) / 2) * (q 0 : ℤ)) := by
    intro k
    induction k with
    | zero =>
      intro m hm
      simpa [weightedDiff] using hq_unif m (by omega)
    | succ k ih =>
      intro m hm
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      set M : ℤ := (2 : ℤ) ^ (n * (n - 1) / 2) * (q 0 : ℤ)
      set B : ℤ := (2 : ℤ) ^ (13 * (k * (k + 1) / 2)) * M
      have hB_nn : 0 ≤ B := by positivity
      have htri : |weightedDiff 4096 6561 (fun j => (q j : ℤ)) (k + 1) m| ≤
          (6561 : ℤ) ^ (k + 1) * |weightedDiff 4096 6561 (fun j => (q j : ℤ)) k (m + 1)| +
          (4096 : ℤ) ^ k * |weightedDiff 4096 6561 (fun j => (q j : ℤ)) k m| :=
        abs_sub_mul_le_31b (by positivity) (by positivity)
      have hmul : (6561 : ℤ) ^ (k + 1) * |weightedDiff 4096 6561 (fun j => (q j : ℤ)) k (m + 1)| +
          (4096 : ℤ) ^ k * |weightedDiff 4096 6561 (fun j => (q j : ℤ)) k m| ≤
          ((6561 : ℤ) ^ (k + 1) + (4096 : ℤ) ^ k) * B := by
        nlinarith [show (0 : ℤ) ≤ (6561 : ℤ) ^ (k + 1) by positivity,
                   show (0 : ℤ) ≤ (4096 : ℤ) ^ k by positivity]
      have htri2 := le_trans htri hmul
      have hc := mul_le_mul_of_nonneg_right (hcoeff k) hB_nn
      have hexp_k : 13 * (k + 1) + 13 * (k * (k + 1) / 2) = 13 * ((k + 1) * (k + 2) / 2) := by
        have ht : k * (k + 1) / 2 + (k + 1) = (k + 1) * (k + 2) / 2 := by
          have h := tri_succ_31b (k + 1)
          simpa [Nat.mul_comm] using h
        omega
      calc |weightedDiff 4096 6561 (fun j => (q j : ℤ)) (k + 1) m|
          ≤ (2 : ℤ) ^ (13 * (k + 1)) * B := le_trans htri2 hc
        _ = (2 : ℤ) ^ (13 * (k + 1) + 13 * (k * (k + 1) / 2)) * M := by
            dsimp only [B]; rw [← mul_assoc, ← pow_add]
        _ = (2 : ℤ) ^ (13 * ((k + 1) * (k + 2) / 2)) * M := by rw [hexp_k]
  have hub_raw := hD_le n 0 (by omega)
  have hexp_ub : 13 * (n * (n + 1) / 2) + n * (n - 1) / 2 = 7 * n * n + 6 * n := by
    have hev1 : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
    have hev2 : 2 ∣ n * (n - 1) := by
      cases n with
      | zero => simp
      | succ k => simpa [Nat.mul_comm] using (Nat.even_mul_succ_self k).two_dvd
    have h1 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.mul_div_cancel' hev1
    have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' hev2
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel] at h2 ⊢
      have hsum : 2 * (13 * ((k + 1) * (k + 1 + 1) / 2) + (k + 1) * k / 2) =
          2 * (7 * (k + 1) * (k + 1) + 6 * (k + 1)) := by
        calc 2 * (13 * ((k + 1) * (k + 1 + 1) / 2) + (k + 1) * k / 2)
            = 13 * (2 * ((k + 1) * (k + 1 + 1) / 2)) + 2 * ((k + 1) * k / 2) := by ring
          _ = 13 * ((k + 1) * (k + 1 + 1)) + (k + 1) * k := by rw [h1, h2]
          _ = 2 * (7 * (k + 1) * (k + 1) + 6 * (k + 1)) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hsum
  have hub : |weightedDiff 4096 6561 (fun j => (q j : ℤ)) n 0| ≤
      (2 : ℤ) ^ (7 * n * n + 6 * n) * (q 0 : ℤ) := by
    calc |weightedDiff 4096 6561 (fun j => (q j : ℤ)) n 0|
        ≤ (2 : ℤ) ^ (13 * (n * (n + 1) / 2)) * ((2 : ℤ) ^ (n * (n - 1) / 2) * (q 0 : ℤ)) := hub_raw
      _ = (2 : ℤ) ^ (13 * (n * (n + 1) / 2) + n * (n - 1) / 2) * (q 0 : ℤ) := by
          rw [← mul_assoc, ← pow_add]
      _ = (2 : ℤ) ^ (7 * n * n + 6 * n) * (q 0 : ℤ) := by rw [hexp_ub]
  -- 4. Combine lower and upper bounds
  have hq0 : 2 ^ (5 * n * n - n) ≤ q 0 := by
    cases n with
    | zero =>
      have ho := hodd 0 (by omega)
      simp; omega
    | succ k =>
      have hcomb : (2 : ℤ) ^ (12 * (k + 1) * (k + 1) + 5 * (k + 1)) ≤
          (2 : ℤ) ^ (7 * (k + 1) * (k + 1) + 6 * (k + 1)) * (q 0 : ℤ) := le_trans hlb hub
      have hge_sub : k + 1 ≤ 5 * (k + 1) * (k + 1) := by nlinarith
      have hexp_add : 12 * (k + 1) * (k + 1) + 5 * (k + 1) =
          (7 * (k + 1) * (k + 1) + 6 * (k + 1)) + (5 * (k + 1) * (k + 1) - (k + 1)) := by
        zify [hge_sub]; ring
      rw [hexp_add, pow_add] at hcomb
      have hpos : (0 : ℤ) < (2 : ℤ) ^ (7 * (k + 1) * (k + 1) + 6 * (k + 1)) := by positivity
      have hZ : (2 : ℤ) ^ (5 * (k + 1) * (k + 1) - (k + 1)) ≤ (q 0 : ℤ) :=
        le_of_mul_le_mul_left hcomb hpos
      exact_mod_cast hZ
  exact ⟨hlb, hub, hq0⟩

/-- **Pillar 1.3 Flagship — Unconditional Refutation of `aperSeq` on Frozen `Collatz.iter` (`no_aperSeq_tail`):**
For EVERY odd `x₀` and EVERY shift `K₀ : ℕ`, the Syracuse orbit of `x₀` CANNOT realize `aperSeq`
starting at step `K₀`. Zero growth assumption, zero `RawFloor`, zero summability, zero Baker! -/
theorem no_aperSeq_tail {x₀ : ℕ} (hx : x₀ % 2 = 1) (K₀ : ℕ) :
    ¬ ∀ k : ℕ, syrVal (syrOdd x₀ (K₀ + k)) = aperSeq k := by
  intro hmatch
  have h29 := (aperSeq_forces_astronomical_start_past_barina hx hmatch).1
  set q : ℕ → ℕ := fun m => (syrOdd x₀ (K₀ + 4 * m * m + 1) + 5) / 2 ^ (12 * m + 5)
  have hodd : ∀ m : ℕ, q m % 2 = 1 := by
    intro m; have := (h29 m).2.2.1; omega
  have hrec : ∀ m : ℕ, 81 * 6561 ^ m * q m = 131072 * 4096 ^ m * q (m + 1) + 5 := by
    intro m
    have h := (h29 m).2.2.2.1
    have h9 : 9 ^ (4 * m + 2) = 81 * 6561 ^ m := by
      rw [pow_add, pow_mul, show 9 ^ 2 = 81 by decide, show 9 ^ 4 = 6561 by decide]; ring
    have h2 : 2 ^ (12 * m + 17) = 131072 * 4096 ^ m := by
      rw [pow_add, pow_mul, show 2 ^ 17 = 131072 by decide, show 2 ^ 12 = 4096 by decide]; ring
    rw [← h9, ← h2]
    exact h
  set n := q 0 + 1
  have hbound := (aperSeq_finite_horizon_quad_lower_bound n q
    (fun m _ => hodd m) (fun m _ => hrec m)).2.2
  have hlt : q 0 < 2 ^ (q 0) := pow_two_gt_self_31b (q 0)
  have hexp_ge : q 0 ≤ 5 * n * n - n := by
    have h1 : q 0 + n ≤ 5 * n * n := by dsimp only [n]; nlinarith
    omega
  have hpow_le : 2 ^ (q 0) ≤ 2 ^ (5 * n * n - n) := Nat.pow_le_pow_right (by decide) hexp_ge
  omega

/-- **Pillar 1.4 Flagship — `2`-Adic Tschakaloff Irrationality of the `aperSeq` Series (`aperSeq_two_adic_tschakaloff_irrational`):**
No rational `A / B` (`A : ℤ`, `B : ℕ` odd) matches the `aperSeq` recurrence modulo all powers of `2`
(`2^(6 m^2 + 11 m) ∣ (aperDen m * A - B * aperNum m)` for all `m`). -/
theorem aperSeq_two_adic_tschakaloff_irrational (A : ℤ) (B : ℕ) (hB : B % 2 = 1) :
    ¬ ∀ m : ℕ, (2 : ℤ) ^ (6 * m * m + 11 * m) ∣ (aperDen m * A - (B : ℤ) * aperNum m) := by
  intro hdvd
  set V : ℕ → ℤ := fun m => (aperDen m * A - (B : ℤ) * aperNum m) / (2 : ℤ) ^ (6 * m * m + 11 * m)
  have hV_spec : ∀ m : ℕ,
      (2 : ℤ) ^ (6 * m * m + 11 * m) * V m = aperDen m * A - (B : ℤ) * aperNum m := by
    intro m
    exact Int.mul_ediv_cancel' (hdvd m)
  have hrec : ∀ m : ℕ,
      (81 : ℤ) * (6561 : ℤ) ^ m * V m =
        (2 : ℤ) ^ 17 * ((2 : ℤ) ^ 12) ^ m * V (m + 1) + 5 * (B : ℤ) := by
    intro m
    have h0 := hV_spec m
    have h1 := hV_spec (m + 1)
    have hexp : 6 * (m + 1) * (m + 1) + 11 * (m + 1) =
        (6 * m * m + 11 * m) + (12 * m + 17) := by ring
    have hmul : (2 : ℤ) ^ (6 * m * m + 11 * m) * ((81 : ℤ) * (6561 : ℤ) ^ m * V m) =
        (2 : ℤ) ^ (6 * m * m + 11 * m) *
          ((2 : ℤ) ^ 17 * ((2 : ℤ) ^ 12) ^ m * V (m + 1) + 5 * (B : ℤ)) := by
      have hL : (2 : ℤ) ^ (6 * m * m + 11 * m) * ((81 : ℤ) * (6561 : ℤ) ^ m * V m) =
          (81 : ℤ) * (6561 : ℤ) ^ m * ((2 : ℤ) ^ (6 * m * m + 11 * m) * V m) := by ring
      rw [hL, h0]
      have hR : (2 : ℤ) ^ (6 * m * m + 11 * m) *
          ((2 : ℤ) ^ 17 * ((2 : ℤ) ^ 12) ^ m * V (m + 1) + 5 * (B : ℤ)) =
          (2 : ℤ) ^ (6 * (m + 1) * (m + 1) + 11 * (m + 1)) * V (m + 1) +
            5 * (B : ℤ) * (2 : ℤ) ^ (6 * m * m + 11 * m) := by
        rw [hexp, pow_add, ← pow_mul, show 12 * m + 17 = 17 + 12 * m by omega, pow_add]
        ring
      rw [hR, h1]
      simp only [aperDen, aperNum]
      ring
    exact mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (6 * m * m + 11 * m) ≠ 0) hmul
  -- Every V m is odd (`twoValInt (V m) = 0`)
  have hV_odd : ∀ m : ℕ, V m ≠ 0 ∧ twoValInt (V m) = 0 := by
    intro m
    have hm := hrec m
    have h5B : (5 * (B : ℤ)) % 2 = 1 := by omega
    have h2ev : ((2 : ℤ) ^ 17 * ((2 : ℤ) ^ 12) ^ m * V (m + 1)) % 2 = 0 := by
      have : (2 : ℤ) ^ 17 * ((2 : ℤ) ^ 12) ^ m * V (m + 1) =
          2 * ((2 : ℤ) ^ 16 * ((2 : ℤ) ^ 12) ^ m * V (m + 1)) := by ring
      rw [this]; omega
    have hLodd : ((81 : ℤ) * (6561 : ℤ) ^ m * V m) % 2 = 1 := by omega
    have hcb : ((81 : ℤ) * (6561 : ℤ) ^ m) % 2 = 1 := by
      rw [Int.mul_emod, odd_pow_int_31b (by decide) m]; decide
    have hVm_odd : V m % 2 = 1 := by
      rw [Int.mul_emod, hcb] at hLodd; omega
    exact twoValInt_unique_31b (a := 0) (u := V m) hVm_odd (by simp)
  -- Archimedean upper bound `|V j| + B ≤ 2^(j*(j+1)/2) * (|V 0| + B)`
  have hV_step : ∀ m : ℕ, |V (m + 1)| + (B : ℤ) ≤ (2 : ℤ) ^ (m + 1) * (|V m| + (B : ℤ)) := by
    intro m
    have hm := hrec m
    have hpos : (0 : ℤ) < (2 : ℤ) ^ 17 * ((2 : ℤ) ^ 12) ^ m := by positivity
    have h4096 : ((2 : ℤ) ^ 12) = 4096 := by norm_num
    have h6561 : (6561 : ℤ) ^ m ≤ ((2 : ℤ) * 4096) ^ m :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) m
    rw [mul_pow] at h6561
    have habs : (2 : ℤ) ^ 17 * ((2 : ℤ) ^ 12) ^ m * |V (m + 1)| ≤
        (81 : ℤ) * (6561 : ℤ) ^ m * |V m| + 5 * (B : ℤ) := by
      have h1 : (2 : ℤ) ^ 17 * ((2 : ℤ) ^ 12) ^ m * V (m + 1) =
          (81 : ℤ) * (6561 : ℤ) ^ m * V m - 5 * (B : ℤ) := by linarith
      calc (2 : ℤ) ^ 17 * ((2 : ℤ) ^ 12) ^ m * |V (m + 1)|
          = |(2 : ℤ) ^ 17 * ((2 : ℤ) ^ 12) ^ m * V (m + 1)| := by
              rw [abs_mul, abs_of_nonneg hpos.le]
        _ = |(81 : ℤ) * (6561 : ℤ) ^ m * V m - 5 * (B : ℤ)| := by rw [h1]
        _ ≤ |(81 : ℤ) * (6561 : ℤ) ^ m * V m| + |5 * (B : ℤ)| := abs_sub _ _
        _ = (81 : ℤ) * (6561 : ℤ) ^ m * |V m| + 5 * (B : ℤ) := by
              rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (81 : ℤ) * (6561 : ℤ) ^ m),
                  abs_of_nonneg (by positivity : (0 : ℤ) ≤ 5 * (B : ℤ))]
    have hbound1 : (81 : ℤ) * (6561 : ℤ) ^ m * |V m| ≤
        (2 : ℤ) ^ 17 * ((2 : ℤ) ^ 12) ^ m * ((2 : ℤ) ^ m * |V m|) := by
      rw [h4096]
      have h1 : (81 : ℤ) * (6561 : ℤ) ^ m ≤ (2 : ℤ) ^ 17 * ((2 : ℤ) ^ m * (4096 : ℤ) ^ m) := by
        nlinarith [show (0 : ℤ) ≤ (6561 : ℤ) ^ m by positivity]
      calc (81 : ℤ) * (6561 : ℤ) ^ m * |V m|
          ≤ (2 : ℤ) ^ 17 * ((2 : ℤ) ^ m * (4096 : ℤ) ^ m) * |V m| :=
            mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = (2 : ℤ) ^ 17 * (4096 : ℤ) ^ m * ((2 : ℤ) ^ m * |V m|) := by ring
    have hbound2 : (5 : ℤ) * (B : ℤ) ≤ (2 : ℤ) ^ 17 * ((2 : ℤ) ^ 12) ^ m * (B : ℤ) := by
      have : (5 : ℤ) ≤ (2 : ℤ) ^ 17 * ((2 : ℤ) ^ 12) ^ m := by
        have h1 : (1 : ℤ) ≤ ((2 : ℤ) ^ 12) ^ m := one_le_pow₀ (by norm_num)
        nlinarith [show (2 : ℤ) ^ 17 = 131072 by norm_num]
      exact mul_le_mul_of_nonneg_right this (Int.natCast_nonneg B)
    have hmul : (2 : ℤ) ^ 17 * ((2 : ℤ) ^ 12) ^ m * |V (m + 1)| ≤
        (2 : ℤ) ^ 17 * ((2 : ℤ) ^ 12) ^ m * ((2 : ℤ) ^ m * |V m| + (B : ℤ)) := by linarith
    have hstep1 : |V (m + 1)| ≤ (2 : ℤ) ^ m * |V m| + (B : ℤ) :=
      le_of_mul_le_mul_left hmul hpos
    have h2le : (2 : ℤ) ≤ (2 : ℤ) ^ (m + 1) := by
      rw [pow_succ']
      have : (1 : ℤ) ≤ (2 : ℤ) ^ m := one_le_pow₀ (by norm_num)
      linarith
    have hpowle : (2 : ℤ) ^ m ≤ (2 : ℤ) ^ (m + 1) := by
      rw [pow_succ']; nlinarith [show (0 : ℤ) ≤ (2 : ℤ) ^ m by positivity]
    nlinarith [abs_nonneg (V m), Int.natCast_nonneg B]
  set M0 : ℤ := |V 0| + (B : ℤ)
  have hM0_pos : 0 < M0 := by
    have : 0 < (B : ℤ) := by omega
    linarith [abs_nonneg (V 0)]
  have hV_le : ∀ j : ℕ, |V j| + (B : ℤ) ≤ (2 : ℤ) ^ (j * (j + 1) / 2) * M0 := by
    intro j
    induction j with
    | zero => simp [M0]
    | succ j ih =>
      have ht : j * (j + 1) / 2 + (j + 1) = (j + 1) * (j + 2) / 2 := by
        have h := tri_succ_31b (j + 1)
        simpa [Nat.mul_comm] using h
      calc |V (j + 1)| + (B : ℤ)
          ≤ (2 : ℤ) ^ (j + 1) * (|V j| + (B : ℤ)) := hV_step j
        _ ≤ (2 : ℤ) ^ (j + 1) * ((2 : ℤ) ^ (j * (j + 1) / 2) * M0) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (2 : ℤ) ^ (j * (j + 1) / 2 + (j + 1)) * M0 := by
            rw [← mul_assoc, ← pow_add, add_comm]
        _ = (2 : ℤ) ^ ((j + 1) * (j + 2) / 2) * M0 := by rw [ht]
  have hcoeff : ∀ k : ℕ, (6561 : ℤ) ^ (k + 1) + (4096 : ℤ) ^ k ≤ (2 : ℤ) ^ (13 * (k + 1)) := by
    intro k
    have h4096 : (4096 : ℤ) ^ k ≤ (6561 : ℤ) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have h6561 : (6561 : ℤ) ^ k ≤ (8192 : ℤ) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have h8192 : (8192 : ℤ) ^ (k + 1) = (2 : ℤ) ^ (13 * (k + 1)) := by
      rw [show (8192 : ℤ) = (2 : ℤ) ^ 13 by norm_num, ← pow_mul]
    rw [← h8192, pow_succ (8192 : ℤ) k, pow_succ (6561 : ℤ) k]
    nlinarith [show (0 : ℤ) ≤ (6561 : ℤ) ^ k by positivity]
  have hD_ub : ∀ n k m : ℕ, k + m ≤ n →
      |weightedDiff 4096 6561 V k m| ≤
        (2 : ℤ) ^ (13 * (k * (k + 1) / 2)) * ((2 : ℤ) ^ (n * (n + 1) / 2) * M0) := by
    intro n k
    induction k with
    | zero =>
      intro m hm
      have h1 := hV_le m
      have hexp : m * (m + 1) / 2 ≤ n * (n + 1) / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
      have hpow : (2 : ℤ) ^ (m * (m + 1) / 2) ≤ (2 : ℤ) ^ (n * (n + 1) / 2) :=
        pow_le_pow_right₀ (by norm_num) hexp
      simp only [weightedDiff, zero_mul, Nat.zero_div, mul_zero, pow_zero, one_mul]
      have hBnn : (0 : ℤ) ≤ (B : ℤ) := Int.natCast_nonneg B
      nlinarith [hM0_pos]
    | succ k ih =>
      intro m hm
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      set Mn : ℤ := (2 : ℤ) ^ (n * (n + 1) / 2) * M0
      set Bk : ℤ := (2 : ℤ) ^ (13 * (k * (k + 1) / 2)) * Mn
      have hBk_nn : 0 ≤ Bk := by positivity
      have htri : |weightedDiff 4096 6561 V (k + 1) m| ≤
          ((6561 : ℤ) ^ (k + 1) + (4096 : ℤ) ^ k) * Bk := by
        have hs : |weightedDiff 4096 6561 V (k + 1) m| ≤
            (6561 : ℤ) ^ (k + 1) * |weightedDiff 4096 6561 V k (m + 1)| +
            (4096 : ℤ) ^ k * |weightedDiff 4096 6561 V k m| :=
          abs_sub_mul_le_31b (by positivity) (by positivity)
        nlinarith [show (0 : ℤ) ≤ (6561 : ℤ) ^ (k + 1) by positivity,
                   show (0 : ℤ) ≤ (4096 : ℤ) ^ k by positivity]
      have hexp_k : 13 * (k + 1) + 13 * (k * (k + 1) / 2) = 13 * ((k + 1) * (k + 2) / 2) := by
        have ht : k * (k + 1) / 2 + (k + 1) = (k + 1) * (k + 2) / 2 := by
          have h := tri_succ_31b (k + 1)
          simpa [Nat.mul_comm] using h
        omega
      calc |weightedDiff 4096 6561 V (k + 1) m|
          ≤ (2 : ℤ) ^ (13 * (k + 1)) * Bk :=
            le_trans htri (mul_le_mul_of_nonneg_right (hcoeff k) hBk_nn)
        _ = (2 : ℤ) ^ (13 * (k + 1) + 13 * (k * (k + 1) / 2)) * Mn := by
            dsimp only [Bk]; rw [← mul_assoc, ← pow_add]
        _ = (2 : ℤ) ^ (13 * ((k + 1) * (k + 2) / 2)) * Mn := by rw [hexp_k]
  set n : ℕ := M0.natAbs + 2
  have hval := weightedDiff_twoValInt_gen (α := 12) (δ := 17) (v := 0) (m₀ := 0) (M := 2 * n)
    (b := 6561) (c := 81) (f := 5 * (B : ℤ)) (V := V)
    (by decide) (by decide) (by decide) (fun m _ => hrec m) (fun m _ _ => hV_odd m)
    n 0 (Nat.zero_le 0) (by omega)
  have h4096 : ((2 : ℤ) ^ 12) = 4096 := by norm_num
  rw [h4096] at hval
  have hlb : (2 : ℤ) ^ (12 * n * n + 5 * n) ≤ |weightedDiff 4096 6561 V n 0| := by
    have hd := twoValInt_dvd_abs_31b hval.1
    rw [hval.2] at hd
    have hexp_l : 0 + n * 17 + 12 * n * 0 + 12 * (n * (n - 1)) = 12 * n * n + 5 * n := by
      cases n with
      | zero => simp
      | succ k => simp; ring
    rwa [hexp_l] at hd
  have hub_raw := hD_ub n n 0 (by omega)
  have hexp_u : 13 * (n * (n + 1) / 2) + n * (n + 1) / 2 = 7 * n * n + 7 * n := by
    have hev : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
    have h1 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.mul_div_cancel' hev
    have h2 : 2 * (13 * (n * (n + 1) / 2) + n * (n + 1) / 2) = 2 * (7 * n * n + 7 * n) := by
      calc 2 * (13 * (n * (n + 1) / 2) + n * (n + 1) / 2)
          = 14 * (2 * (n * (n + 1) / 2)) := by ring
        _ = 14 * (n * (n + 1)) := by rw [h1]
        _ = 2 * (7 * n * n + 7 * n) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2
  have hub : |weightedDiff 4096 6561 V n 0| ≤ (2 : ℤ) ^ (7 * n * n + 7 * n) * M0 := by
    calc |weightedDiff 4096 6561 V n 0|
        ≤ (2 : ℤ) ^ (13 * (n * (n + 1) / 2)) * ((2 : ℤ) ^ (n * (n + 1) / 2) * M0) := hub_raw
      _ = (2 : ℤ) ^ (13 * (n * (n + 1) / 2) + n * (n + 1) / 2) * M0 := by
          rw [← mul_assoc, ← pow_add]
      _ = (2 : ℤ) ^ (7 * n * n + 7 * n) * M0 := by rw [hexp_u]
  have hcomb : (2 : ℤ) ^ (12 * n * n + 5 * n) ≤ (2 : ℤ) ^ (7 * n * n + 7 * n) * M0 :=
    le_trans hlb hub
  have hgap : 12 * n * n + 5 * n = (7 * n * n + 7 * n) + (5 * n * n - 2 * n) := by
    have hsub : 2 * n ≤ 5 * n * n := by
      have : 2 ≤ n := by omega
      nlinarith
    zify [hsub]; ring
  rw [hgap, pow_add] at hcomb
  have hM0_ge : (2 : ℤ) ^ (5 * n * n - 2 * n) ≤ M0 :=
    le_of_mul_le_mul_left hcomb (by positivity)
  have hM0_nat : 2 ^ (5 * n * n - 2 * n) ≤ M0.natAbs := by
    have h1 : (M0 : ℤ) = (M0.natAbs : ℤ) := (Int.natAbs_of_nonneg hM0_pos.le).symm
    rw [h1] at hM0_ge
    exact_mod_cast hM0_ge
  have hexp_big : M0.natAbs ≤ 5 * n * n - 2 * n := by
    have h1 : M0.natAbs + 2 * n ≤ 5 * n * n := by
      have hn2 : 2 ≤ n := by omega
      have hmn : M0.natAbs ≤ n := by omega
      nlinarith
    omega
  have hlt := pow_two_gt_self_31b M0.natAbs
  have hpow : 2 ^ M0.natAbs ≤ 2 ^ (5 * n * n - 2 * n) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hexp_big
  omega

end Pillar1AperSeqAndTschakaloff

/-! ## Section 2: Pillar 2 — Generalized Affine-Spacing Refutation (`no_affine_spacing_divergent_tail` via `256 > 243`) -/

section Pillar2GeneralizedAffineSpacing

/-- Exact `256 > 243` gap for `3n + 1` vs `256 < 3125` failure on `5n + 1` (Test 17). -/
theorem affine_spacing_gap_3n1_vs_5n1 :
    2 ^ 8 > 3 ^ 5 ∧ 2 * 243 ^ 14 < 256 ^ 14 ∧ 2 ^ 8 < 5 ^ 5 := by
  refine ⟨by decide, by decide, by decide⟩

/-- Step relation for `affineBlockPos`. -/
private theorem affineBlockPos_succ (K₀ : ℕ) (p e : List ℕ) (r h m : ℕ) :
    affineBlockPos K₀ p e r h (m + 1) =
      affineBlockPos K₀ p e r h m + (r + h * m) * p.length + e.length := by
  unfold affineBlockPos
  have ht := tri_succ_31b m
  simp only [Nat.add_sub_cancel]
  calc K₀ + (m + 1) * (r * p.length + e.length) + ((m + 1) * m / 2) * (h * p.length)
      = K₀ + (m + 1) * (r * p.length + e.length) + (m * (m - 1) / 2 + m) * (h * p.length) := by
          rw [← ht]
    _ = K₀ + m * (r * p.length + e.length) + m * (m - 1) / 2 * (h * p.length) +
          (r + h * m) * p.length + e.length := by ring

/-- Exact affine invariant across `L` repetitions of a valuation block `p`. -/
private theorem hasBlockRun_affine_inv {x₀ K L : ℕ} {p : List ℕ}
    (hrun : HasBlockRun x₀ K p L) :
    ((2 : ℤ) ^ p.sum) ^ L *
        (((3 : ℤ) ^ p.length - (2 : ℤ) ^ p.sum) * (syrOdd x₀ (K + L * p.length) : ℤ) +
          (patCarry p : ℤ)) =
      ((3 : ℤ) ^ p.length) ^ L *
        (((3 : ℤ) ^ p.length - (2 : ℤ) ^ p.sum) * (syrOdd x₀ K : ℤ) + (patCarry p : ℤ)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hsub : HasBlockRun x₀ K p L := fun j hj => hrun j (by omega)
    have hih := ih hsub
    have hlast : syrValVec (syrOdd x₀ (K + L * p.length)) p.length = p := hrun L (by omega)
    have hpat_nat := patCarry_spec_31b p (syrOdd x₀ (K + L * p.length)) hlast
    have hpat : (2 : ℤ) ^ p.sum * (syrOdd x₀ (K + (L + 1) * p.length) : ℤ) =
        (3 : ℤ) ^ p.length * (syrOdd x₀ (K + L * p.length) : ℤ) + (patCarry p : ℤ) := by
      have hidx : syrOdd (syrOdd x₀ (K + L * p.length)) p.length =
          syrOdd x₀ (K + (L + 1) * p.length) := by
        rw [← syrOdd_add_31b, show K + L * p.length + p.length = K + (L + 1) * p.length by ring]
      rw [hidx] at hpat_nat
      exact_mod_cast hpat_nat
    have hstep : (2 : ℤ) ^ p.sum *
        (((3 : ℤ) ^ p.length - (2 : ℤ) ^ p.sum) * (syrOdd x₀ (K + (L + 1) * p.length) : ℤ) +
          (patCarry p : ℤ)) =
        (3 : ℤ) ^ p.length *
        (((3 : ℤ) ^ p.length - (2 : ℤ) ^ p.sum) * (syrOdd x₀ (K + L * p.length) : ℤ) +
          (patCarry p : ℤ)) := by
      calc (2 : ℤ) ^ p.sum *
            (((3 : ℤ) ^ p.length - (2 : ℤ) ^ p.sum) * (syrOdd x₀ (K + (L + 1) * p.length) : ℤ) +
              (patCarry p : ℤ))
          = ((3 : ℤ) ^ p.length - (2 : ℤ) ^ p.sum) *
              ((2 : ℤ) ^ p.sum * (syrOdd x₀ (K + (L + 1) * p.length) : ℤ)) +
              (2 : ℤ) ^ p.sum * (patCarry p : ℤ) := by ring
        _ = ((3 : ℤ) ^ p.length - (2 : ℤ) ^ p.sum) *
              ((3 : ℤ) ^ p.length * (syrOdd x₀ (K + L * p.length) : ℤ) + (patCarry p : ℤ)) +
              (2 : ℤ) ^ p.sum * (patCarry p : ℤ) := by rw [hpat]
        _ = _ := by ring
    calc ((2 : ℤ) ^ p.sum) ^ (L + 1) *
          (((3 : ℤ) ^ p.length - (2 : ℤ) ^ p.sum) * (syrOdd x₀ (K + (L + 1) * p.length) : ℤ) +
            (patCarry p : ℤ))
        = ((2 : ℤ) ^ p.sum) ^ L *
            ((2 : ℤ) ^ p.sum *
              (((3 : ℤ) ^ p.length - (2 : ℤ) ^ p.sum) * (syrOdd x₀ (K + (L + 1) * p.length) : ℤ) +
                (patCarry p : ℤ))) := by rw [pow_succ]; ring
      _ = (3 : ℤ) ^ p.length *
            (((2 : ℤ) ^ p.sum) ^ L *
              (((3 : ℤ) ^ p.length - (2 : ℤ) ^ p.sum) * (syrOdd x₀ (K + L * p.length) : ℤ) +
                (patCarry p : ℤ))) := by rw [hstep]; ring
      _ = ((3 : ℤ) ^ p.length) ^ (L + 1) *
            (((3 : ℤ) ^ p.length - (2 : ℤ) ^ p.sum) * (syrOdd x₀ K : ℤ) + (patCarry p : ℤ)) := by
          rw [hih, pow_succ]; ring

/-- Coprimality divisibility helper in `ℤ`: if `2^n ∣ odd_c * z`, then `2^n ∣ z`. -/
private theorem two_pow_dvd_of_mul_odd_31b {n : ℕ} {c z : ℤ} (hc : c % 2 = 1)
    (hd : (2 : ℤ) ^ n ∣ c * z) : (2 : ℤ) ^ n ∣ z := by
  by_cases hz : z = 0
  · subst hz; exact dvd_zero _
  · set vz := twoValInt z
    have hcz := twoValInt_mul_odd_31b hc hz
    obtain ⟨u, hu, heq⟩ := twoValInt_spec_31b hz
    obtain ⟨k, hk⟩ := hd
    have hv : n ≤ twoValInt (c * z) := by
      by_contra hlt
      have hlt' : twoValInt (c * z) < n := not_le.mp hlt
      set vcz := twoValInt (c * z)
      obtain ⟨w, hw, hw_eq⟩ := twoValInt_spec_31b hcz.1
      have h1 : (2 : ℤ) ^ vcz * w = (2 : ℤ) ^ n * k := by linarith
      have h2 : w = (2 : ℤ) ^ (n - vcz) * k := by
        have hfac : (2 : ℤ) ^ n = (2 : ℤ) ^ vcz * (2 : ℤ) ^ (n - vcz) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hfac, mul_assoc] at h1
        exact mul_left_cancel₀ (by positivity : (2 : ℤ) ^ vcz ≠ 0) h1
      have hwev : w % 2 = 0 := by
        obtain ⟨d', hd'⟩ : ∃ d', n - vcz = d' + 1 := ⟨n - vcz - 1, by omega⟩
        have h1' : w = 2 * ((2 : ℤ) ^ d' * k) := by
          rw [h2, hd', pow_succ']; ring
        rw [h1']; omega
      omega
    have hvz : n ≤ vz := by rwa [hcz.2] at hv
    refine ⟨(2 : ℤ) ^ (vz - n) * u, ?_⟩
    calc z = (2 : ℤ) ^ vz * u := heq
      _ = (2 : ℤ) ^ n * ((2 : ℤ) ^ (vz - n) * u) := by
            rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hvz]

/-- Asymptotic contradiction for `c * b^m * V m = d * a^m * V (m + 1) + f` when `a < b` and `256 * b^5 ≤ 243 * a^8`. -/
private theorem affine_rec_no_sol_of_lt {a b c d f : ℤ} {V : ℕ → ℤ} {v : ℕ}
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hc_ge1 : 1 ≤ c) (hd_ge1 : 1 ≤ d)
    (hf : f ≠ 0) (hlt : a < b) (hgap256 : (256 : ℤ) * b ^ 5 ≤ (243 : ℤ) * a ^ 8)
    (hrec : ∀ m : ℕ, c * b ^ m * V m = d * a ^ m * V (m + 1) + f)
    (hD_lb : ∀ k m : ℕ, v ≤ m → a ^ (k * m + k * (k - 1)) ≤ |weightedDiff a b V k m|) :
    False := by
  set Kc : ℤ := c + 2
  have hKc_pos : 0 < Kc := by linarith
  set M0 : ℤ := |V 0| + |f|
  have hM0_pos : 0 < M0 := by linarith [abs_pos.mpr hf, abs_nonneg (V 0)]
  have hV_step : ∀ j : ℕ, a ^ j * (|V (j + 1)| + |f|) ≤ Kc * b ^ j * (|V j| + |f|) := by
    intro j
    have h1 : d * a ^ j * V (j + 1) = c * b ^ j * V j - f := by linarith [hrec j]
    have habs : a ^ j * |V (j + 1)| ≤ c * b ^ j * |V j| + |f| := by
      have hda : a ^ j * |V (j + 1)| ≤ d * a ^ j * |V (j + 1)| := by
        have : (0 : ℤ) ≤ a ^ j * |V (j + 1)| := by positivity
        nlinarith
      have heq : d * a ^ j * |V (j + 1)| = |c * b ^ j * V j - f| := by
        rw [← h1, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ d * a ^ j)]
      have htri : |c * b ^ j * V j - f| ≤ c * b ^ j * |V j| + |f| := by
        calc |c * b ^ j * V j - f|
            ≤ |c * b ^ j * V j| + |f| := abs_sub _ _
          _ = c * b ^ j * |V j| + |f| := by
              rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ c * b ^ j)]
      linarith
    have haj_le : a ^ j ≤ b ^ j := pow_le_pow_left₀ ha_pos.le hlt.le j
    have h1_le : (1 : ℤ) ≤ b ^ j := one_le_pow₀ (by linarith)
    have h2b : (a ^ j + 1) * |f| ≤ (2 * b ^ j) * |f| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg f)
    have hkc1 : c * b ^ j * |V j| ≤ Kc * b ^ j * |V j| := by
      have : (0 : ℤ) ≤ b ^ j * |V j| := by positivity
      dsimp only [Kc]; nlinarith
    have hkc2 : 2 * b ^ j * |f| ≤ Kc * b ^ j * |f| := by
      have : (0 : ℤ) ≤ b ^ j * |f| := by positivity
      dsimp only [Kc]; nlinarith
    linarith
  have hV_prod : ∀ J : ℕ,
      a ^ (J * (J - 1) / 2) * (|V J| + |f|) ≤ Kc ^ J * b ^ (J * (J - 1) / 2) * M0 := by
    intro J
    induction J with
    | zero => simp [M0]
    | succ J ih =>
      have ht := tri_succ_31b J
      simp only [Nat.add_sub_cancel]
      rw [← ht, pow_add a, pow_add b, pow_succ Kc J]
      calc a ^ (J * (J - 1) / 2) * a ^ J * (|V (J + 1)| + |f|)
          = a ^ (J * (J - 1) / 2) * (a ^ J * (|V (J + 1)| + |f|)) := by ring
        _ ≤ a ^ (J * (J - 1) / 2) * (Kc * b ^ J * (|V J| + |f|)) :=
            mul_le_mul_of_nonneg_left (hV_step J) (by positivity)
        _ = Kc * b ^ J * (a ^ (J * (J - 1) / 2) * (|V J| + |f|)) := by ring
        _ ≤ Kc * b ^ J * (Kc ^ J * b ^ (J * (J - 1) / 2) * M0) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = Kc ^ J * Kc * (b ^ (J * (J - 1) / 2) * b ^ J) * M0 := by ring
  have hV_unif : ∀ N j : ℕ, j ≤ N →
      a ^ (N * (N - 1) / 2) * |V j| ≤ Kc ^ N * b ^ (N * (N - 1) / 2) * M0 := by
    intro N j hj
    set eN := N * (N - 1) / 2
    set ej := j * (j - 1) / 2
    have hej_le : ej ≤ eN :=
      Nat.div_le_div_right (Nat.mul_le_mul hj (Nat.sub_le_sub_right hj 1))
    have h1 : a ^ ej * |V j| ≤ Kc ^ j * b ^ ej * M0 := by
      have := hV_prod j
      have hfn : (0 : ℤ) ≤ a ^ ej * |f| := by positivity
      linarith
    have hΔ : a ^ (eN - ej) ≤ b ^ (eN - ej) :=
      pow_le_pow_left₀ ha_pos.le hlt.le (eN - ej)
    have hKc_le : Kc ^ j ≤ Kc ^ N := pow_le_pow_right₀ (by dsimp only [Kc]; linarith) hj
    calc a ^ eN * |V j|
        = a ^ (eN - ej) * (a ^ ej * |V j|) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hej_le]
      _ ≤ a ^ (eN - ej) * (Kc ^ j * b ^ ej * M0) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ b ^ (eN - ej) * (Kc ^ j * b ^ ej * M0) :=
          mul_le_mul_of_nonneg_right hΔ (by positivity)
      _ = Kc ^ j * (b ^ eN * M0) := by
          rw [mul_comm (Kc ^ j), mul_assoc, ← mul_assoc (b ^ (eN - ej)),
              ← pow_add, Nat.sub_add_cancel hej_le]; ring
      _ ≤ Kc ^ N * (b ^ eN * M0) :=
          mul_le_mul_of_nonneg_right hKc_le (by positivity)
      _ = Kc ^ N * b ^ eN * M0 := by ring
  have hD_ub : ∀ N k m : ℕ, k + m ≤ N →
      a ^ (N * (N - 1) / 2) * |weightedDiff a b V k m| ≤
        (2 : ℤ) ^ k * b ^ (k * (k + 1) / 2) * (Kc ^ N * b ^ (N * (N - 1) / 2) * M0) := by
    intro N k
    induction k with
    | zero =>
      intro m hm
      simpa [weightedDiff] using hV_unif N m (by omega)
    | succ k ih =>
      intro m hm
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      set MN : ℤ := Kc ^ N * b ^ (N * (N - 1) / 2) * M0
      set Bk : ℤ := (2 : ℤ) ^ k * b ^ (k * (k + 1) / 2) * MN
      have htri : a ^ (N * (N - 1) / 2) * |weightedDiff a b V (k + 1) m| ≤
          (b ^ (k + 1) + a ^ k) * Bk := by
        have hs : |weightedDiff a b V (k + 1) m| ≤
            b ^ (k + 1) * |weightedDiff a b V k (m + 1)| +
            a ^ k * |weightedDiff a b V k m| :=
          abs_sub_mul_le_31b (by positivity) (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℤ) ≤ a ^ (N * (N - 1) / 2))
        have ha1 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℤ) ≤ b ^ (k + 1))
        have ha0 := mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℤ) ≤ a ^ k)
        linarith
      have hba : b ^ (k + 1) + a ^ k ≤ 2 * b ^ (k + 1) := by
        have h1 : a ^ k ≤ b ^ k := pow_le_pow_left₀ ha_pos.le hlt.le k
        have h2 : b ^ k ≤ b ^ (k + 1) := by
          rw [pow_succ]; nlinarith [show (0 : ℤ) ≤ b ^ k by positivity]
        linarith
      have ht : k * (k + 1) / 2 + (k + 1) = (k + 1) * (k + 2) / 2 := by
        have h := tri_succ_31b (k + 1)
        simpa [Nat.mul_comm] using h
      calc a ^ (N * (N - 1) / 2) * |weightedDiff a b V (k + 1) m|
          ≤ (2 * b ^ (k + 1)) * Bk :=
            le_trans htri (mul_le_mul_of_nonneg_right hba (by positivity))
        _ = (2 : ℤ) ^ (k + 1) * b ^ (k * (k + 1) / 2 + (k + 1)) * MN := by
            dsimp only [Bk]; rw [pow_succ (2 : ℤ) k, pow_add b]; ring
        _ = (2 : ℤ) ^ (k + 1) * b ^ ((k + 1) * (k + 2) / 2) * MN := by rw [ht]
  set Clin : ℤ := 4 * a ^ 4 * Kc ^ 4
  have hClin_pos : 0 < Clin := by positivity
  -- Use `obtain` so `s, t, n` are opaque variables (preventing `whnf` unfolding)!
  obtain ⟨s, hs_def⟩ : ∃ s : ℕ, s = v + Clin.natAbs + M0.natAbs + 2 := ⟨_, rfl⟩
  obtain ⟨t, ht_def⟩ : ∃ t : ℕ, t = 14 * s := ⟨_, rfl⟩
  obtain ⟨n, hn_def⟩ : ∃ n : ℕ, n = 2 * t := ⟨_, rfl⟩
  have hn_ge_v : v ≤ n := by omega
  have ht_pos : 1 ≤ t := by omega
  have hlb_n := hD_lb n n hn_ge_v
  have hub_n := hD_ub (2 * n) n n (by omega)
  have hcomb_raw : a ^ (2 * n * (2 * n - 1) / 2 + (n * n + n * (n - 1))) ≤
      (2 : ℤ) ^ n * b ^ (n * (n + 1) / 2 + 2 * n * (2 * n - 1) / 2) * Kc ^ (2 * n) * M0 := by
    calc a ^ (2 * n * (2 * n - 1) / 2 + (n * n + n * (n - 1)))
        = a ^ (2 * n * (2 * n - 1) / 2) * a ^ (n * n + n * (n - 1)) := by rw [pow_add]
      _ ≤ a ^ (2 * n * (2 * n - 1) / 2) * |weightedDiff a b V n n| :=
          mul_le_mul_of_nonneg_left hlb_n (by positivity)
      _ ≤ (2 : ℤ) ^ n * b ^ (n * (n + 1) / 2) *
            (Kc ^ (2 * n) * b ^ (2 * n * (2 * n - 1) / 2) * M0) := hub_n
      _ = (2 : ℤ) ^ n * b ^ (n * (n + 1) / 2 + 2 * n * (2 * n - 1) / 2) * Kc ^ (2 * n) * M0 := by
          rw [pow_add b]; ring
  have hexpL : 2 * n * (2 * n - 1) / 2 + (n * n + n * (n - 1)) = 16 * t * t - 4 * t := by
    have h1 : 2 * n * (2 * n - 1) / 2 = n * (2 * n - 1) := by
      rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    rw [h1, hn_def, show 2 * (2 * t) = 4 * t by ring]
    zify [show 1 ≤ 2 * t by omega, show 1 ≤ 4 * t by omega, show 4 * t ≤ 16 * t * t by nlinarith]
    ring
  have hexpR : n * (n + 1) / 2 + 2 * n * (2 * n - 1) / 2 = 10 * t * t - t := by
    have h1 : 2 * n * (2 * n - 1) / 2 = n * (2 * n - 1) := by
      rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    have h2 : n * (n + 1) / 2 = t * (2 * t + 1) := by
      rw [hn_def, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    rw [h1, h2, hn_def, show 2 * (2 * t) = 4 * t by ring]
    zify [show 1 ≤ 4 * t by omega, show t ≤ 10 * t * t by nlinarith]
    ring
  rw [hexpL, hexpR] at hcomb_raw
  have hcomb_t : (a ^ 8) ^ (2 * t * t) ≤ (b ^ 5) ^ (2 * t * t) * Clin ^ t * M0 := by
    have hL : (a ^ 8) ^ (2 * t * t) = a ^ (4 * t) * a ^ (16 * t * t - 4 * t) := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' (by nlinarith : 4 * t ≤ 16 * t * t)]
      congr 1; ring
    have hR1 : b ^ (10 * t * t - t) ≤ (b ^ 5) ^ (2 * t * t) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by linarith)
        (le_trans (Nat.sub_le _ _) (le_of_eq (by ring)))
    have hClin_eq : a ^ (4 * t) * (2 : ℤ) ^ (2 * t) * Kc ^ (4 * t) = Clin ^ t := by
      dsimp only [Clin]
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num,
          ← pow_mul]
      ring
    calc (a ^ 8) ^ (2 * t * t)
        = a ^ (4 * t) * a ^ (16 * t * t - 4 * t) := hL
      _ ≤ a ^ (4 * t) * ((2 : ℤ) ^ n * b ^ (10 * t * t - t) * Kc ^ (2 * n) * M0) :=
          mul_le_mul_of_nonneg_left hcomb_raw (by positivity)
      _ = b ^ (10 * t * t - t) * (a ^ (4 * t) * (2 : ℤ) ^ (2 * t) * Kc ^ (4 * t)) * M0 := by
          rw [hn_def]; ring
      _ = b ^ (10 * t * t - t) * Clin ^ t * M0 := by rw [hClin_eq]
      _ ≤ (b ^ 5) ^ (2 * t * t) * Clin ^ t * M0 := by
          have := mul_le_mul_of_nonneg_right hR1 (by positivity : (0 : ℤ) ≤ Clin ^ t * M0)
          linarith
  have h256_pow : (256 : ℤ) ^ (2 * t * t) * (b ^ 5) ^ (2 * t * t) ≤
      (243 : ℤ) ^ (2 * t * t) * (a ^ 8) ^ (2 * t * t) := by
    rw [← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hgap256 _
  have h2_gap : (2 : ℤ) ^ (28 * s * s) * (243 : ℤ) ^ (2 * t * t) ≤
      (256 : ℤ) ^ (2 * t * t) := by
    have hexp : 2 * t * t = 14 * (28 * s * s) := by rw [ht_def]; ring
    rw [hexp, pow_mul (243 : ℤ), pow_mul (256 : ℤ), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) two_mul_243_pow14_le_31b _
  have hfinal_mul : (2 : ℤ) ^ (28 * s * s) * (243 : ℤ) ^ (2 * t * t) * (b ^ 5) ^ (2 * t * t) ≤
      (243 : ℤ) ^ (2 * t * t) * ((b ^ 5) ^ (2 * t * t) * Clin ^ t * M0) := by
    calc (2 : ℤ) ^ (28 * s * s) * (243 : ℤ) ^ (2 * t * t) * (b ^ 5) ^ (2 * t * t)
        ≤ (256 : ℤ) ^ (2 * t * t) * (b ^ 5) ^ (2 * t * t) :=
          mul_le_mul_of_nonneg_right h2_gap (by positivity)
      _ ≤ (243 : ℤ) ^ (2 * t * t) * (a ^ 8) ^ (2 * t * t) := h256_pow
      _ ≤ (243 : ℤ) ^ (2 * t * t) * ((b ^ 5) ^ (2 * t * t) * Clin ^ t * M0) :=
          mul_le_mul_of_nonneg_left hcomb_t (by positivity)
  have hpos_cancel : (0 : ℤ) < (243 : ℤ) ^ (2 * t * t) * (b ^ 5) ^ (2 * t * t) := by positivity
  have h2_le : (2 : ℤ) ^ (28 * s * s) ≤ Clin ^ (14 * s) * M0 := by
    have hrew : (243 : ℤ) ^ (2 * t * t) * (b ^ 5) ^ (2 * t * t) * (2 : ℤ) ^ (28 * s * s) ≤
        (243 : ℤ) ^ (2 * t * t) * (b ^ 5) ^ (2 * t * t) * (Clin ^ t * M0) := by linarith
    have := le_of_mul_le_mul_left hrew hpos_cancel
    rwa [ht_def] at this
  have hClin_lt : Clin < (2 : ℤ) ^ s := by
    have h1 : Clin.natAbs < 2 ^ Clin.natAbs := pow_two_gt_self_31b Clin.natAbs
    have h2 : 2 ^ Clin.natAbs ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : (Clin : ℤ) = (Clin.natAbs : ℤ) := (Int.natAbs_of_nonneg hClin_pos.le).symm
    rw [h3]; exact_mod_cast lt_of_lt_of_le h1 h2
  have hM0_lt : M0 < (2 : ℤ) ^ s := by
    have h1 : M0.natAbs < 2 ^ M0.natAbs := pow_two_gt_self_31b M0.natAbs
    have h2 : 2 ^ M0.natAbs ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : (M0 : ℤ) = (M0.natAbs : ℤ) := (Int.natAbs_of_nonneg hM0_pos.le).symm
    rw [h3]; exact_mod_cast lt_of_lt_of_le h1 h2
  have hR_lt : Clin ^ (14 * s) * M0 < (2 : ℤ) ^ (14 * s * s + s) := by
    have h1 : Clin ^ (14 * s) ≤ ((2 : ℤ) ^ s) ^ (14 * s) :=
      pow_le_pow_left₀ hClin_pos.le hClin_lt.le _
    have h2 : ((2 : ℤ) ^ s) ^ (14 * s) * M0 < ((2 : ℤ) ^ s) ^ (14 * s) * (2 : ℤ) ^ s :=
      mul_lt_mul_of_pos_left hM0_lt (by positivity)
    have h3 : ((2 : ℤ) ^ s) ^ (14 * s) * (2 : ℤ) ^ s = (2 : ℤ) ^ (14 * s * s + s) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have h4 : Clin ^ (14 * s) * M0 ≤ ((2 : ℤ) ^ s) ^ (14 * s) * M0 :=
      mul_le_mul_of_nonneg_right h1 hM0_pos.le
    linarith
  have hpow_le : (2 : ℤ) ^ (14 * s * s + s) ≤ (2 : ℤ) ^ (28 * s * s) :=
    pow_le_pow_right₀ (by norm_num) (by
      have hs2 : 2 ≤ s := by omega
      nlinarith)
  linarith

/-- Asymptotic contradiction for `c * b^m * V m = d * a^m * V (m + 1) + f` when `b < a` and `2 ≤ a`. -/
private theorem affine_rec_no_sol_of_gt {a b c d f : ℤ} {V : ℕ → ℤ} {v : ℕ}
    (ha_ge2 : 2 ≤ a) (hb_pos : 0 < b) (hc_pos : 0 < c) (hd_ge1 : 1 ≤ d)
    (hf : f ≠ 0) (hgt : b < a)
    (hrec : ∀ m : ℕ, c * b ^ m * V m = d * a ^ m * V (m + 1) + f)
    (hD_lb : ∀ k m : ℕ, v ≤ m → a ^ (k * (k - 1)) ≤ |weightedDiff a b V k m|) :
    False := by
  have ha_pos : (0 : ℤ) < a := by linarith
  have hbernoulli : ∀ k : ℕ, b ^ k + (k : ℤ) * b ^ (k - 1) ≤ (b + 1) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel] at ih ⊢
        rw [pow_succ (b + 1), pow_succ b (k + 1), pow_succ b k]
        have h1 : (b ^ (k + 1) + ((k + 1 : ℕ) : ℤ) * b ^ k) * (b + 1) ≤ (b + 1) ^ (k + 1) * (b + 1) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
        rw [pow_succ b k] at h1
        push_cast at h1 ⊢
        nlinarith [show (0 : ℤ) ≤ b ^ k by positivity]
  have hdouble : 2 * b ^ b.natAbs ≤ a ^ b.natAbs := by
    have hb_nat : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg hb_pos.le
    have h1 := hbernoulli b.natAbs
    have h2 : (b + 1) ^ b.natAbs ≤ a ^ b.natAbs :=
      pow_le_pow_left₀ (by linarith) (by omega) _
    have h3 : (b.natAbs : ℤ) * b ^ (b.natAbs - 1) = b ^ b.natAbs := by
      rw [hb_nat]
      obtain ⟨d', hd'⟩ : ∃ d', b.natAbs = d' + 1 := ⟨b.natAbs - 1, by omega⟩
      rw [hd', Nat.add_sub_cancel, pow_succ']
    linarith
  obtain ⟨j0, hj0_def⟩ : ∃ j0 : ℕ, j0 = max v (b.natAbs * (c.natAbs + 1)) := ⟨_, rfl⟩
  have hj0_v : v ≤ j0 := by rw [hj0_def]; exact le_max_left _ _
  have hj0_bc : b.natAbs * (c.natAbs + 1) ≤ j0 := by rw [hj0_def]; exact le_max_right _ _
  have hj0_ineq : ∀ j : ℕ, j0 ≤ j → 2 * c * b ^ j ≤ d * a ^ j := by
    intro j hj
    set Bnat := b.natAbs
    set t0 := c.natAbs + 1
    have hpow1 : (2 : ℤ) ^ t0 * b ^ (Bnat * t0) ≤ a ^ (Bnat * t0) := by
      rw [pow_mul b, pow_mul a, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hdouble t0
    have h2c : 2 * c ≤ (2 : ℤ) ^ t0 := by
      have h1 : c.natAbs < 2 ^ c.natAbs := pow_two_gt_self_31b c.natAbs
      have h2 : (c : ℤ) = (c.natAbs : ℤ) := (Int.natAbs_of_nonneg hc_pos.le).symm
      rw [h2, show t0 = c.natAbs + 1 by rfl, pow_succ']
      have h1Z : (c.natAbs : ℤ) < (2 : ℤ) ^ c.natAbs := by exact_mod_cast h1
      linarith
    have hmul1 : 2 * c * b ^ (Bnat * t0) ≤ a ^ (Bnat * t0) := by
      have := mul_le_mul_of_nonneg_right h2c (by positivity : (0 : ℤ) ≤ b ^ (Bnat * t0))
      linarith
    have hle_j : Bnat * t0 ≤ j := le_trans hj0_bc hj
    have htail_le : b ^ (j - Bnat * t0) ≤ a ^ (j - Bnat * t0) :=
      pow_le_pow_left₀ hb_pos.le hgt.le _
    calc 2 * c * b ^ j
        = (2 * c * b ^ (Bnat * t0)) * b ^ (j - Bnat * t0) := by
            rw [mul_assoc (2 * c), ← pow_add, Nat.add_sub_cancel' hle_j]
      _ ≤ a ^ (Bnat * t0) * b ^ (j - Bnat * t0) :=
          mul_le_mul_of_nonneg_right hmul1 (by positivity)
      _ ≤ a ^ (Bnat * t0) * a ^ (j - Bnat * t0) :=
          mul_le_mul_of_nonneg_left htail_le (by positivity)
      _ = a ^ j := by rw [← pow_add, Nat.add_sub_cancel' hle_j]
      _ ≤ d * a ^ j := by nlinarith [show (0 : ℤ) ≤ a ^ j by positivity]
  set Mv : ℤ := max (|V j0|) (2 * |f|)
  have hMv_pos : 0 < Mv := lt_of_lt_of_le (by linarith [abs_pos.mpr hf]) (le_max_right _ _)
  have hV_bdd : ∀ j : ℕ, j0 ≤ j → |V j| ≤ Mv := by
    intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    clear hj
    induction k with
    | zero => exact le_max_left (|V j0|) (2 * |f|)
    | succ k ih =>
      have h1 : d * a ^ (j0 + k) * V (j0 + k + 1) = c * b ^ (j0 + k) * V (j0 + k) - f := by
        linarith [hrec (j0 + k)]
      have hda_pos : (0 : ℤ) < d * a ^ (j0 + k) := by positivity
      have habs : d * a ^ (j0 + k) * |V (j0 + k + 1)| ≤
          c * b ^ (j0 + k) * |V (j0 + k)| + |f| := by
        calc d * a ^ (j0 + k) * |V (j0 + k + 1)|
            = |d * a ^ (j0 + k) * V (j0 + k + 1)| := by
                rw [abs_mul, abs_of_nonneg hda_pos.le]
          _ = |c * b ^ (j0 + k) * V (j0 + k) - f| := by rw [h1]
          _ ≤ |c * b ^ (j0 + k) * V (j0 + k)| + |f| := abs_sub _ _
          _ = c * b ^ (j0 + k) * |V (j0 + k)| + |f| := by
                rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ c * b ^ (j0 + k))]
      have hstep_c := hj0_ineq (j0 + k) (by omega)
      have h2f : 2 * |f| ≤ Mv := le_max_right _ _
      have hda_ge1 : (1 : ℤ) ≤ d * a ^ (j0 + k) := by
        have ha1 : (1 : ℤ) ≤ a ^ (j0 + k) := one_le_pow₀ (by linarith)
        nlinarith
      have h2mul : 2 * (d * a ^ (j0 + k) * |V (j0 + k + 1)|) ≤
          2 * (d * a ^ (j0 + k) * Mv) := by
        have hcb_le : 2 * c * b ^ (j0 + k) * |V (j0 + k)| ≤ d * a ^ (j0 + k) * Mv := by
          calc 2 * c * b ^ (j0 + k) * |V (j0 + k)|
              ≤ (d * a ^ (j0 + k)) * |V (j0 + k)| :=
                mul_le_mul_of_nonneg_right hstep_c (abs_nonneg _)
            _ ≤ (d * a ^ (j0 + k)) * Mv :=
                mul_le_mul_of_nonneg_left ih hda_pos.le
        have hf_le : 2 * |f| ≤ d * a ^ (j0 + k) * Mv := by nlinarith
        linarith
      have hmul : d * a ^ (j0 + k) * |V (j0 + k + 1)| ≤ d * a ^ (j0 + k) * Mv := by linarith
      simpa [Nat.add_assoc] using le_of_mul_le_mul_left hmul hda_pos
  have hD_ub2 : ∀ k m : ℕ, j0 ≤ m →
      |weightedDiff a b V k m| ≤ a ^ (k * (k + 1) / 2 + k) * Mv := by
    intro k
    induction k with
    | zero =>
      intro m hm; simpa [weightedDiff] using hV_bdd m hm
    | succ k ih =>
      intro m hm
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m hm
      set Bk : ℤ := a ^ (k * (k + 1) / 2 + k) * Mv
      have htri : |weightedDiff a b V (k + 1) m| ≤ (b ^ (k + 1) + a ^ k) * Bk := by
        have hs : |weightedDiff a b V (k + 1) m| ≤
            b ^ (k + 1) * |weightedDiff a b V k (m + 1)| +
            a ^ k * |weightedDiff a b V k m| :=
          abs_sub_mul_le_31b (by positivity) (by positivity)
        nlinarith [show (0 : ℤ) ≤ b ^ (k + 1) by positivity,
                   show (0 : ℤ) ≤ a ^ k by positivity]
      have hba : b ^ (k + 1) + a ^ k ≤ a ^ (k + 2) := by
        have h1 : b ^ (k + 1) ≤ a ^ (k + 1) := pow_le_pow_left₀ hb_pos.le hgt.le _
        have h2 : a ^ k ≤ a ^ (k + 1) := by
          rw [pow_succ]; nlinarith [show (0 : ℤ) ≤ a ^ k by positivity]
        rw [pow_succ a (k + 1)]
        nlinarith [show (0 : ℤ) ≤ a ^ (k + 1) by positivity]
      have ht : (k + 2) + (k * (k + 1) / 2 + k) = (k + 1) * (k + 2) / 2 + (k + 1) := by
        have h := tri_succ_31b (k + 1)
        have h' : k * (k + 1) / 2 + (k + 1) = (k + 1) * (k + 2) / 2 := by
          simpa [Nat.mul_comm] using h
        omega
      calc |weightedDiff a b V (k + 1) m|
          ≤ a ^ (k + 2) * Bk := le_trans htri (mul_le_mul_of_nonneg_right hba (by positivity))
        _ = a ^ ((k + 2) + (k * (k + 1) / 2 + k)) * Mv := by
            dsimp only [Bk]; rw [← mul_assoc, ← pow_add]
        _ = a ^ ((k + 1) * (k + 2) / 2 + (k + 1)) * Mv := by rw [ht]
  obtain ⟨u, hu_def⟩ : ∃ u : ℕ, u = Mv.natAbs + 5 := ⟨_, rfl⟩
  obtain ⟨n, hn_def⟩ : ∃ n : ℕ, n = 2 * u := ⟨_, rfl⟩
  have hlb_j0 := hD_lb n j0 hj0_v
  have hub_j0 := hD_ub2 n j0 (le_refl _)
  have hcomb : a ^ (n * (n - 1)) ≤ a ^ (n * (n + 1) / 2 + n) * Mv := le_trans hlb_j0 hub_j0
  have hexp_ge : n * (n + 1) / 2 + n + Mv.natAbs ≤ n * (n - 1) := by
    have hdiv : n * (n + 1) / 2 = u * (2 * u + 1) := by
      rw [hn_def, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    rw [hdiv, hn_def]
    have hm_le : Mv.natAbs ≤ u := by omega
    have hu5 : 5 ≤ u := by omega
    have hgoal : u * (2 * u + 1) + 2 * u + u ≤ 2 * u * (2 * u - 1) := by
      zify [show 1 ≤ 2 * u by omega]
      nlinarith
    omega
  have hgap : a ^ (n * (n + 1) / 2 + n) * a ^ Mv.natAbs ≤ a ^ (n * (n - 1)) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by linarith) hexp_ge
  have hMv_ge : a ^ Mv.natAbs ≤ Mv :=
    le_of_mul_le_mul_left (le_trans hgap hcomb) (by positivity)
  have h2_ge : (2 : ℤ) ^ Mv.natAbs ≤ Mv :=
    le_trans (pow_le_pow_left₀ (by norm_num) ha_ge2 _) hMv_ge
  have hMv_nat : 2 ^ Mv.natAbs ≤ Mv.natAbs := by
    have h1 : (Mv : ℤ) = (Mv.natAbs : ℤ) := (Int.natAbs_of_nonneg hMv_pos.le).symm
    rw [h1] at h2_ge
    exact_mod_cast h2_ge
  have hlt_pow := pow_two_gt_self_31b Mv.natAbs
  omega

/-- **Pillar 2 Flagship — Generalized Affine-Spacing Refutation (`no_affine_spacing_divergent_tail`):**
For EVERY nonempty positive valuation block `p` (`p ≠ []`, `∀ v ∈ p, 1 ≤ v`), EVERY valuation word
`e` (`∀ v ∈ e, 1 ≤ v`), EVERY `r : ℕ`, EVERY `h ≥ 1`, EVERY odd `x₀` with `IsDivergentOrbit x₀`,
and EVERY shift `K₀ : ℕ`, the Syracuse orbit of `x₀` CANNOT realize the affine-spacing tail
`p^r ++ e ++ p^(r + h) ++ e ++ p^(r + 2h) ++ e ++ ...`! -/
theorem no_affine_spacing_divergent_tail {x₀ K₀ r h : ℕ} (hx₀ : x₀ % 2 = 1)
    (hdiv : IsDivergentOrbit x₀) {p e : List ℕ} (hp_ne : p ≠ [])
    (hp_pos : ∀ v ∈ p, 1 ≤ v) (_he_pos : ∀ v ∈ e, 1 ≤ v) (hh : 1 ≤ h) :
    ¬ ∀ m : ℕ,
        HasBlockRun x₀ (affineBlockPos K₀ p e r h m) p (r + h * m) ∧
        syrValVec (syrOdd x₀ (affineBlockPos K₀ p e r h m + (r + h * m) * p.length)) e.length = e := by
  intro htail
  have hKp_pos : 1 ≤ p.length := List.length_pos_of_ne_nil hp_ne
  have hKp_le_Sp : p.length ≤ p.sum := by
    have : ∀ l : List ℕ, (∀ v ∈ l, 1 ≤ v) → l.length ≤ l.sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a rest ih =>
        intro h1
        have ha := h1 a (by simp)
        have hr := ih (fun v hv => h1 v (by simp [hv]))
        simp; omega
    exact this p hp_pos
  have hSp_pos : 1 ≤ p.sum := le_trans hKp_pos hKp_le_Sp
  -- Affine parameters in `ℤ`
  set A : ℤ := (3 : ℤ) ^ p.length
  set B : ℤ := (2 : ℤ) ^ p.sum
  set C : ℤ := (patCarry p : ℤ)
  set J : ℤ := (3 : ℤ) ^ e.length
  set G : ℤ := (2 : ℤ) ^ e.sum
  set F : ℤ := (patCarry e : ℤ)
  set x : ℕ → ℕ := fun m => syrOdd x₀ (affineBlockPos K₀ p e r h m)
  set U : ℕ → ℤ := fun m => (A - B) * (x m : ℤ) + C
  have hB_dvd : ∀ m : ℕ, B ^ (r + h * m) ∣ U m := by
    intro m
    have hinv := hasBlockRun_affine_inv (htail m).1
    have hpow : B ^ (r + h * m) = (2 : ℤ) ^ (p.sum * (r + h * m)) := by
      dsimp only [B]; rw [← pow_mul]
    rw [hpow]
    have hA_odd : (A ^ (r + h * m)) % 2 = 1 :=
      odd_pow_int_31b (odd_pow_int_31b (by decide) p.length) (r + h * m)
    refine two_pow_dvd_of_mul_odd_31b hA_odd ?_
    refine ⟨((A - B) * (syrOdd x₀ (affineBlockPos K₀ p e r h m + (r + h * m) * p.length) : ℤ) + C), ?_⟩
    rw [← hpow]
    exact hinv.symm
  set V : ℕ → ℤ := fun m => U m / B ^ (r + h * m)
  have hV_mul : ∀ m : ℕ, B ^ (r + h * m) * V m = U m := fun m => Int.mul_ediv_cancel' (hB_dvd m)
  set α : ℕ := h * p.sum
  set δ : ℕ := e.sum + (r + h) * p.sum
  set a : ℤ := (2 : ℤ) ^ α
  set b : ℤ := (3 : ℤ) ^ (h * p.length)
  set c : ℤ := (3 : ℤ) ^ (e.length + r * p.length)
  set d : ℤ := (2 : ℤ) ^ δ
  set f : ℤ := (B - A) * F + (J - G) * C
  have hα_pos : 1 ≤ α := Nat.mul_pos hh hSp_pos
  have hδ_pos : 1 ≤ δ := by
    have : 1 ≤ (r + h) * p.sum := Nat.mul_pos (by omega) hSp_pos
    omega
  have hrec : ∀ m : ℕ, c * b ^ m * V m = d * a ^ m * V (m + 1) + f := by
    intro m
    set ym : ℕ := syrOdd x₀ (affineBlockPos K₀ p e r h m + (r + h * m) * p.length)
    have hinv := hasBlockRun_affine_inv (htail m).1
    have hUy : (A - B) * (ym : ℤ) + C = A ^ (r + h * m) * V m := by
      have h1 : B ^ (r + h * m) * ((A - B) * (ym : ℤ) + C) =
          B ^ (r + h * m) * (A ^ (r + h * m) * V m) := by
        calc B ^ (r + h * m) * ((A - B) * (ym : ℤ) + C)
            = A ^ (r + h * m) * U m := hinv
          _ = A ^ (r + h * m) * (B ^ (r + h * m) * V m) := by rw [← hV_mul m]
          _ = B ^ (r + h * m) * (A ^ (r + h * m) * V m) := by ring
      exact mul_left_cancel₀ (by positivity : B ^ (r + h * m) ≠ 0) h1
    have he_nat := patCarry_spec_31b e ym (htail m).2
    have hxm1 : syrOdd ym e.length = x (m + 1) := by
      dsimp only [ym, x]
      rw [← syrOdd_add_31b, ← affineBlockPos_succ]
    rw [hxm1] at he_nat
    have heZ : G * (x (m + 1) : ℤ) = J * (ym : ℤ) + F := by
      dsimp only [G, J, F]
      exact_mod_cast he_nat
    have hGU : G * U (m + 1) = J * ((A - B) * (ym : ℤ) + C) - f := by
      dsimp only [U, f]
      calc G * ((A - B) * (x (m + 1) : ℤ) + C)
          = (A - B) * (G * (x (m + 1) : ℤ)) + G * C := by ring
        _ = (A - B) * (J * (ym : ℤ) + F) + G * C := by rw [heZ]
        _ = _ := by ring
    rw [← hV_mul (m + 1), hUy] at hGU
    have hcb : c * b ^ m = J * A ^ (r + h * m) := by
      dsimp only [c, b, J, A]
      rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
      congr 1; ring
    have hda : d * a ^ m = G * B ^ (r + h * (m + 1)) := by
      dsimp only [d, a, G, B]
      rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
      congr 1; ring
    rw [hcb, hda]
    linarith
  have hb_odd : b % 2 = 1 := odd_pow_int_31b (by decide) (h * p.length)
  have hc_odd : c % 2 = 1 := odd_pow_int_31b (by decide) (e.length + r * p.length)
  by_cases hf : f = 0
  · have hrec0 : ∀ m : ℕ, c * b ^ m * V m = d * a ^ m * V (m + 1) := by
      intro m; simpa [hf] using hrec m
    have hiter : ∀ j : ℕ, d ^ j * a ^ (j * (j - 1) / 2) * V j =
        c ^ j * b ^ (j * (j - 1) / 2) * V 0 := by
      intro j
      induction j with
      | zero => simp
      | succ j ihj =>
        calc d ^ (j + 1) * a ^ ((j + 1) * j / 2) * V (j + 1)
            = d ^ j * a ^ (j * (j - 1) / 2) * (d * a ^ j * V (j + 1)) := by
                rw [← tri_succ_31b j, pow_succ d j, pow_add a]; ring
          _ = d ^ j * a ^ (j * (j - 1) / 2) * (c * b ^ j * V j) := by rw [← hrec0 j]
          _ = c * b ^ j * (d ^ j * a ^ (j * (j - 1) / 2) * V j) := by ring
          _ = c * b ^ j * (c ^ j * b ^ (j * (j - 1) / 2) * V 0) := by rw [ihj]
          _ = c ^ (j + 1) * b ^ ((j + 1) * j / 2) * V 0 := by
                rw [← tri_succ_31b j, pow_succ c j, pow_add b]; ring
    have hpow_dvd : ∀ m : ℕ, (2 : ℤ) ^ m ∣ V 0 := by
      intro m
      have hd_dvd : (2 : ℤ) ^ m ∣ d ^ m := by
        dsimp only [d]
        rw [← pow_mul]
        exact pow_dvd_pow (2 : ℤ) (by nlinarith [hδ_pos])
      have hprod : (2 : ℤ) ^ m ∣ c ^ m * b ^ (m * (m - 1) / 2) * V 0 := by
        rw [← hiter m]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd_dvd _) _
      have hcb_odd : (c ^ m * b ^ (m * (m - 1) / 2)) % 2 = 1 := by
        rw [Int.mul_emod, odd_pow_int_31b hc_odd m, odd_pow_int_31b hb_odd _]; decide
      exact two_pow_dvd_of_mul_odd_31b hcb_odd hprod
    have hV0 : V 0 = 0 := by
      by_contra hne
      set v0 := twoValInt (V 0)
      obtain ⟨u, hu, heq⟩ := twoValInt_spec_31b hne
      obtain ⟨k, hk⟩ := hpow_dvd (v0 + 1)
      have h1 : (2 : ℤ) ^ v0 * u = (2 : ℤ) ^ v0 * (2 * k) := by
        calc (2 : ℤ) ^ v0 * u = V 0 := heq.symm
          _ = (2 : ℤ) ^ (v0 + 1) * k := hk
          _ = (2 : ℤ) ^ v0 * (2 * k) := by rw [pow_succ]; ring
      have hu2 : u = 2 * k := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ v0 ≠ 0) h1
      omega
    have hVm : ∀ m : ℕ, V m = 0 := by
      intro m
      induction m with
      | zero => exact hV0
      | succ m ih =>
        have hm := hrec0 m
        rw [ih, mul_zero] at hm
        have hpos : d * a ^ m ≠ 0 := by positivity
        exact (mul_eq_zero.mp hm.symm).resolve_left hpos
    have hAB_ne : A - B ≠ 0 := by
      have hA_odd : A % 2 = 1 := odd_pow_int_31b (by decide) p.length
      have hB_ev : B % 2 = 0 := by
        dsimp only [B]
        rw [show p.sum = (p.sum - 1) + 1 by omega, pow_succ]; omega
      omega
    have hx_const : ∀ m : ℕ, x m = x 0 := by
      intro m
      have hu0 : U 0 = 0 := by rw [← hV_mul 0, hVm 0, mul_zero]
      have hum : U m = 0 := by rw [← hV_mul m, hVm m, mul_zero]
      have hdiff : (A - B) * ((x m : ℤ) - (x 0 : ℤ)) = 0 := by
        dsimp only [U] at hu0 hum; linarith
      have heqZ : (x m : ℤ) = (x 0 : ℤ) := by
        have := (mul_eq_zero.mp hdiff).resolve_left hAB_ne; linarith
      exact_mod_cast heqZ
    obtain ⟨K₁, hK₁⟩ := (divergent_syrIter_tendsto_atTop.2.1 x₀ hx₀ hdiv).1 (x 0)
    have hpos_ge : ∀ m : ℕ, m ≤ affineBlockPos K₀ p e r h (m + 1) := by
      intro m
      induction m with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        rw [affineBlockPos_succ]
        have hstep : 1 ≤ (r + h * (m + 1)) * p.length :=
          Nat.mul_pos (by nlinarith [hh]) hKp_pos
        omega
    have hgt : x 0 < x (K₁ + 1) := hK₁ (affineBlockPos K₀ p e r h (K₁ + 1)) (hpos_ge K₁)
    have heq := hx_const (K₁ + 1)
    omega
  · set v : ℕ := twoValInt f
    have hV_val : ∀ m : ℕ, v ≤ m → V m ≠ 0 ∧ twoValInt (V m) = v := by
      intro m hm
      have hdvd_term : (2 : ℤ) ^ (v + 1) ∣ d * a ^ m * V (m + 1) := by
        have hpow : d * a ^ m = (2 : ℤ) ^ (δ + α * m) := by
          dsimp only [d, a]; rw [← pow_mul, ← pow_add]
        rw [hpow]
        have hexp : v + 1 ≤ δ + α * m := by nlinarith [hδ_pos, hα_pos]
        exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) hexp) _
      have hadd := twoValInt_add_of_lt_31b hf hdvd_term
      rw [← hrec m] at hadd
      have hcb_odd : (c * b ^ m) % 2 = 1 := by
        rw [Int.mul_emod, hc_odd, odd_pow_int_31b hb_odd m]; decide
      have hVm_ne : V m ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hadd; exact hadd.1 rfl
      have hmul := twoValInt_mul_odd_31b hcb_odd hVm_ne
      exact ⟨hVm_ne, by rw [← hmul.2, hadd.2]⟩
    have hD_lb : ∀ k m : ℕ, v ≤ m →
        a ^ (k * m + k * (k - 1)) ≤ |weightedDiff a b V k m| := by
      intro k m hm
      have hv := weightedDiff_twoValInt_gen (α := α) (δ := δ) (v := v) (m₀ := v)
        (M := m + 2 * k) (b := b) (c := c) (f := f) (V := V)
        hα_pos hb_odd hc_odd (fun j _ => hrec j) (fun j hj _ => hV_val j hj) k m hm (le_refl _)
      have hd := twoValInt_dvd_abs_31b hv.1
      rw [hv.2] at hd
      have hpow_a : a ^ (k * m + k * (k - 1)) = (2 : ℤ) ^ (α * (k * m + k * (k - 1))) := by
        dsimp only [a]; rw [← pow_mul]
      rw [hpow_a]
      have hle : α * (k * m + k * (k - 1)) ≤ v + k * δ + α * k * m + α * (k * (k - 1)) := by
        rw [mul_add, ← mul_assoc]; omega
      exact le_trans (pow_le_pow_right₀ (by norm_num) hle) hd
    have hab_ne : a ≠ b := by
      have ha_ev : a % 2 = 0 := by
        dsimp only [a]; rw [show α = (α - 1) + 1 by omega, pow_succ]; omega
      omega
    have ha_ge2 : (2 : ℤ) ≤ a := by
      dsimp only [a]
      exact le_trans (by norm_num : (2 : ℤ) ≤ (2 : ℤ) ^ 1) (pow_le_pow_right₀ (by norm_num) hα_pos)
    have hc_ge1 : (1 : ℤ) ≤ c := by dsimp only [c]; exact one_le_pow₀ (by norm_num)
    have hd_ge1 : (1 : ℤ) ≤ d := by dsimp only [d]; exact one_le_pow₀ (by norm_num)
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · have hgap256 : (256 : ℤ) * b ^ 5 ≤ (243 : ℤ) * a ^ 8 := by
        have h1 : (256 : ℤ) ^ (h * p.length) ≤ a ^ 8 := by
          dsimp only [a, α]
          rw [← pow_mul, show (256 : ℤ) = (2 : ℤ) ^ 8 by norm_num, ← pow_mul]
          exact pow_le_pow_right₀ (by norm_num) (by nlinarith [hKp_le_Sp])
        have h2 : b ^ 5 = (243 : ℤ) ^ (h * p.length) := by
          dsimp only [b]
          rw [← pow_mul, show (243 : ℤ) = (3 : ℤ) ^ 5 by norm_num, ← pow_mul]
          congr 1; ring
        have hhk : 1 ≤ h * p.length := Nat.mul_pos hh hKp_pos
        have hpow_ge : (256 : ℤ) * (243 : ℤ) ^ (h * p.length) ≤
            (243 : ℤ) * (256 : ℤ) ^ (h * p.length) := by
          obtain ⟨d', hd'⟩ : ∃ d', h * p.length = d' + 1 := ⟨h * p.length - 1, by omega⟩
          rw [hd', pow_succ, pow_succ]
          have hmono : (243 : ℤ) ^ d' ≤ (256 : ℤ) ^ d' :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) _
          nlinarith
        rw [h2]
        nlinarith
      exact affine_rec_no_sol_of_lt (by linarith) (by positivity) hc_ge1 hd_ge1 hf hlt hgap256
        hrec hD_lb
    · exact affine_rec_no_sol_of_gt ha_ge2 (by positivity) (by linarith) hd_ge1 hf hgt hrec
        (fun k m hm => le_trans (pow_le_pow_right₀ (by linarith) (by omega)) (hD_lb k m hm))

end Pillar2GeneralizedAffineSpacing

/-! ## Section 3: Pillar 3 — Permanent Unconditional Closure of `c_∞ = ∞` (`divergent_odd_reciprocal_summable` & `divergent_summable_syrTerm`) -/

section Pillar3UnconditionalSummability

/-- Shortcut Collatz map `T(n) = n / 2` (even) or `(3 n + 1) / 2` (odd). -/
def shortcut (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `k`-fold iteration of the shortcut Collatz map `T`. -/
def shortcutIter : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => shortcutIter k (shortcut n)

/-- Number of odd shortcut steps among `0 ≤ i < N` starting from `x`. -/
def shortcutOddCount (N x : ℕ) : ℕ :=
  ((Finset.range N).filter (fun i => shortcutIter i x % 2 = 1)).card

/-- Geometric decay ratio `ρ = (1 + √3) / (2 √2) < 97 / 100 < 1` governing dyadic shortcut shells. -/
noncomputable def shortcutRho : ℝ :=
  (1 + Real.sqrt 3) / (2 * Real.sqrt 2)

private theorem shortcut_pos {n : ℕ} (hn : 0 < n) : 0 < shortcut n := by
  unfold shortcut
  split_ifs <;> omega

private theorem shortcutIter_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < shortcutIter k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih => exact ih (shortcut_pos hn)

private theorem shortcutIter_add (a b n : ℕ) :
    shortcutIter (a + b) n = shortcutIter b (shortcutIter a n) := by
  induction a generalizing n with
  | zero => simp [shortcutIter]
  | succ a ih => rw [Nat.succ_add]; exact ih (shortcut n)

private theorem shortcutIter_succ_right (k n : ℕ) :
    shortcutIter (k + 1) n = shortcut (shortcutIter k n) := by
  simpa [shortcutIter] using shortcutIter_add k 1 n

private theorem shortcut_eq_collatz_iter (n : ℕ) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ 2 ∧ shortcut n = Collatz.iter t n := by
  by_cases hev : n % 2 = 0
  · refine ⟨1, by omega, by omega, ?_⟩
    simp [shortcut, Collatz.iter, Collatz.step, hev]
  · refine ⟨2, by omega, by omega, ?_⟩
    have hstep1 : Collatz.step n = 3 * n + 1 := by unfold Collatz.step; simp [hev]
    have h3ev : (3 * n + 1) % 2 = 0 := by omega
    have hstep2 : Collatz.step (3 * n + 1) = (3 * n + 1) / 2 := by unfold Collatz.step; simp [h3ev]
    show shortcut n = Collatz.step (Collatz.step n)
    rw [hstep1, hstep2]
    unfold shortcut; simp [hev]

private theorem shortcutIter_eq_collatz_iter (k n : ℕ) :
    ∃ t : ℕ, k ≤ t ∧ t ≤ 2 * k ∧ shortcutIter k n = Collatz.iter t n := by
  induction k generalizing n with
  | zero => exact ⟨0, by omega, by omega, rfl⟩
  | succ k ih =>
    obtain ⟨t1, ht1a, ht1b, heq1⟩ := shortcut_eq_collatz_iter n
    obtain ⟨t2, ht2a, ht2b, heq2⟩ := ih (shortcut n)
    refine ⟨t1 + t2, by omega, by omega, ?_⟩
    change shortcutIter k (shortcut n) = Collatz.iter (t1 + t2) n
    have hadd : ∀ a b m : ℕ, Collatz.iter (a + b) m = Collatz.iter b (Collatz.iter a m) := by
      intro a
      induction a with
      | zero => intro b m; simp [Collatz.iter]
      | succ a iha => intro b m; rw [Nat.succ_add]; exact iha b (Collatz.step m)
    rw [hadd, ← heq1, heq2]

private theorem shortcutIter_halve (a y : ℕ) :
    shortcutIter a (2 ^ a * y) = y := by
  induction a with
  | zero => simp [shortcutIter]
  | succ a ih =>
    have hstep : shortcut (2 ^ (a + 1) * y) = 2 ^ a * y := by
      unfold shortcut
      have hev : (2 ^ (a + 1) * y) % 2 = 0 := by
        rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
      simp only [hev, ↓reduceIte]
      rw [pow_succ', mul_assoc, Nat.mul_div_right _ (by decide)]
    show shortcutIter a (shortcut (2 ^ (a + 1) * y)) = y
    rw [hstep]
    exact ih

private theorem shortcutIter_syrVal_eq_syr {x : ℕ} (hx : x % 2 = 1) :
    shortcutIter (syrVal x) x = syr x := by
  have hsp := syr_spec_31b x
  have hv_pos : 1 ≤ syrVal x := by
    have hev : (3 * x + 1) % 2 = 0 := by omega
    obtain ⟨m, hm⟩ : ∃ m, 3 * x + 1 = 2 * m := ⟨(3 * x + 1) / 2, by omega⟩
    have hm_pos : 0 < m := by omega
    change 1 ≤ twoVal (3 * x + 1)
    rw [hm, twoVal_two_mul_31b hm_pos]; omega
  obtain ⟨a, ha⟩ : ∃ a, syrVal x = a + 1 := ⟨syrVal x - 1, by omega⟩
  have hstep0 : shortcut x = 2 ^ a * syr x := by
    unfold shortcut
    have hne : x % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    have hmul : 3 * x + 1 = 2 * (2 ^ a * syr x) := by
      rw [← hsp.1, ha, pow_succ', mul_assoc]
    rw [hmul, Nat.mul_div_right _ (by decide)]
  rw [ha, show a + 1 = 1 + a by omega, shortcutIter_add]
  change shortcutIter a (shortcut x) = syr x
  rw [hstep0]
  exact shortcutIter_halve a (syr x)

private theorem shortcutIter_syrValSum_eq_syrOdd {x₀ : ℕ} (hx₀ : x₀ % 2 = 1) (K : ℕ) :
    shortcutIter (syrValSum x₀ K) x₀ = syrOdd x₀ K := by
  induction K generalizing x₀ with
  | zero => simp [syrValSum, syrCValSum, shortcutIter, syrOdd, syrIter, syrCIter]
  | succ K ih =>
    change shortcutIter (syrVal x₀ + syrValSum (syr x₀) K) x₀ = syrOdd (syr x₀) K
    rw [shortcutIter_add, shortcutIter_syrVal_eq_syr hx₀]
    exact ih (syr_spec_31b x₀).2

private theorem syrValSum_succ_31b (x₀ k : ℕ) :
    syrValSum x₀ (k + 1) = syrValSum x₀ k + syrVal (syrOdd x₀ k) := by
  induction k generalizing x₀ with
  | zero => simp [syrValSum, syrCValSum, syrOdd, syrIter, syrCIter]
  | succ k ih =>
    change syrVal x₀ + syrValSum (syr x₀) (k + 1) =
      syrVal x₀ + syrValSum (syr x₀) k + syrVal (syrOdd (syr x₀) k)
    rw [ih (syr x₀)]; omega

private theorem syrValSum_strictMono_31b {x₀ : ℕ} (hx₀ : x₀ % 2 = 1) :
    StrictMono (syrValSum x₀) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have hodd : syrOdd x₀ k % 2 = 1 := by
    induction k generalizing x₀ with
    | zero => exact hx₀
    | succ k ih => exact ih (syr_spec_31b x₀).2
  have hv_pos : 1 ≤ syrVal (syrOdd x₀ k) := by
    have hev : (3 * syrOdd x₀ k + 1) % 2 = 0 := by omega
    obtain ⟨m, hm⟩ : ∃ m, 3 * syrOdd x₀ k + 1 = 2 * m := ⟨(3 * syrOdd x₀ k + 1) / 2, by omega⟩
    change 1 ≤ twoVal (3 * syrOdd x₀ k + 1)
    rw [hm, twoVal_two_mul_31b (by omega)]; omega
  have hsucc := syrValSum_succ_31b x₀ k
  omega

private theorem shortcutIter_injective_of_divergent {x₀ : ℕ} (hx₀ : x₀ % 2 = 1)
    (hdiv : IsDivergentOrbit x₀) :
    Function.Injective (fun k : ℕ => shortcutIter k x₀) := by
  intro k₁ k₂ heq
  dsimp only at heq
  by_contra hne
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this heq.symm (Ne.symm hne) (by omega)
  set P := k₂ - k₁
  have hP : 0 < P := by omega
  have hper : ∀ k : ℕ, k₁ ≤ k → shortcutIter (k + P) x₀ = shortcutIter k x₀ := by
    intro k hk
    have h1 : shortcutIter (k + P) x₀ = shortcutIter (k - k₁) (shortcutIter k₂ x₀) := by
      rw [show k + P = k₂ + (k - k₁) by omega, shortcutIter_add]
    have h2 : shortcutIter k x₀ = shortcutIter (k - k₁) (shortcutIter k₁ x₀) := by
      conv_lhs => rw [show k = k₁ + (k - k₁) by omega]
      rw [shortcutIter_add]
    rw [h1, ← heq, ← h2]
  have hred : ∀ k : ℕ, ∃ j < k₂, shortcutIter k x₀ = shortcutIter j x₀ := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases h : k < k₂
      · exact ⟨k, h, rfl⟩
      · obtain ⟨j, hj, hjeq⟩ := ih (k - P) (by omega)
        refine ⟨j, hj, ?_⟩
        rw [← hjeq, ← hper (k - P) (by omega), Nat.sub_add_cancel (by omega)]
  set M := (Finset.range k₂).sup (fun j => shortcutIter j x₀)
  obtain ⟨K, hK⟩ := (divergent_syrIter_tendsto_atTop.1 x₀ hx₀).mp hdiv M
  rw [← shortcutIter_syrValSum_eq_syrOdd hx₀ K] at hK
  obtain ⟨j, hj, hjeq⟩ := hred (syrValSum x₀ K)
  have hle : shortcutIter j x₀ ≤ M :=
    Finset.le_sup (f := fun j => shortcutIter j x₀) (Finset.mem_range.mpr hj)
  omega

/-- For any injective `f : ℕ → ℕ`, `f` escapes to `+∞` (`∀ B, ∃ K₀, ∀ k ≥ K₀, B < f k`). -/
private theorem escape_of_injective_nat {f : ℕ → ℕ} (hinj : Function.Injective f) (B : ℕ) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → B < f k := by
  -- For each `y ≤ B`, either `∃ k, f k = y` (pick `k`) or `0`; take `K₀ = 1 + sup`.
  set pre : ℕ → ℕ := fun y => if h : ∃ k, f k = y then Classical.choose h else 0
  set K₀ : ℕ := (Finset.range (B + 1)).sup pre + 1
  refine ⟨K₀, fun k hk => ?_⟩
  by_contra hle
  have hmem : f k ∈ Finset.range (B + 1) := Finset.mem_range.mpr (by omega)
  have hex : ∃ j, f j = f k := ⟨k, rfl⟩
  have hch : f (Classical.choose hex) = f k := Classical.choose_spec hex
  have hkeq : Classical.choose hex = k := hinj hch
  have hpre : pre (f k) = k := by
    simp only [pre, hex, ↓reduceDIte, hkeq]
  have hsup : pre (f k) ≤ (Finset.range (B + 1)).sup pre :=
    Finset.le_sup (f := pre) hmem
  omega

/-- Exact shortcut odd-count step relation. -/
private theorem shortcutOddCount_succ (N x : ℕ) :
    shortcutOddCount (N + 1) x =
      shortcutOddCount N x + (if shortcutIter N x % 2 = 1 then 1 else 0) := by
  unfold shortcutOddCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

private theorem shortcutOddCount_succ_left (N x : ℕ) :
    shortcutOddCount (N + 1) x =
      (if x % 2 = 1 then 1 else 0) + shortcutOddCount N (shortcut x) := by
  unfold shortcutOddCount
  have hsplit : (Finset.range (N + 1)).filter (fun i => shortcutIter i x % 2 = 1) =
      ((Finset.range 1).filter (fun i => shortcutIter i x % 2 = 1)) ∪
        (((Finset.range N).filter (fun j => shortcutIter j (shortcut x) % 2 = 1)).image Nat.succ) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
    cases i with
    | zero =>
      simp only [Nat.succ_ne_zero, and_false, exists_false, or_false]
      exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
    | succ j =>
      simp only [Nat.lt_one_iff, Nat.succ_ne_zero, false_and, false_or, Nat.succ_inj, exists_eq_right]
      exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
  have hdisj : Disjoint ((Finset.range 1).filter (fun i => shortcutIter i x % 2 = 1))
      (((Finset.range N).filter (fun j => shortcutIter j (shortcut x) % 2 = 1)).image Nat.succ) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hi1 hi2
    rcases hi2 with ⟨j, _, rfl⟩; omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Nat.succ_injective]
  have hcard0 : ((Finset.range 1).filter (fun i => shortcutIter i x % 2 = 1)).card =
      if x % 2 = 1 then 1 else 0 := by
    split_ifs with h
    · have : (Finset.range 1).filter (fun i => shortcutIter i x % 2 = 1) = {0} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · intro hi; omega
        · rintro rfl; exact ⟨by omega, h⟩
      rw [this, Finset.card_singleton]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi
      have : i = 0 := by simp at hi; omega
      subst this; exact h
  rw [hcard0]

private theorem shortcutOddCount_le (N x : ℕ) : shortcutOddCount N x ≤ N := by
  unfold shortcutOddCount
  exact le_trans (Finset.card_filter_le _ _) (by simp)

/-- Exact affine bound on `shortcutIter b x`: `∃ C < 2^b * 3^j, 2^b * shortcutIter b x = 3^j * x + C`. -/
private theorem shortcutIter_affine_bound (b x : ℕ) :
    ∃ C : ℕ, C < 2 ^ b * 3 ^ shortcutOddCount b x ∧
      2 ^ b * shortcutIter b x = 3 ^ shortcutOddCount b x * x + C := by
  induction b with
  | zero =>
    refine ⟨0, by simp [shortcutOddCount], by simp [shortcutIter, shortcutOddCount]⟩
  | succ b ih =>
    rcases ih with ⟨C, hClt, hCeq⟩
    rw [shortcutIter_succ_right, shortcutOddCount_succ]
    set y := shortcutIter b x
    set j := shortcutOddCount b x
    by_cases hy : y % 2 = 1
    · simp only [hy, ↓reduceIte]
      have hsy : 2 * shortcut y = 3 * y + 1 := by
        unfold shortcut; have hne : y % 2 ≠ 0 := by omega
        simp only [hne, ↓reduceIte]; omega
      refine ⟨3 * C + 2 ^ b, ?_, ?_⟩
      · have h1 : 3 * C + 2 ^ b < 3 * (2 ^ b * 3 ^ j) + 2 ^ b := by omega
        have h2 : 3 * (2 ^ b * 3 ^ j) + 2 ^ b ≤ 2 ^ (b + 1) * 3 ^ (j + 1) := by
          rw [pow_succ 2 b, pow_succ 3 j]
          have hpos : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by decide)
          nlinarith [show 0 < 2 ^ b by positivity]
        omega
      · calc 2 ^ (b + 1) * shortcut y = 2 ^ b * (2 * shortcut y) := by rw [pow_succ]; ring
          _ = 2 ^ b * (3 * y + 1) := by rw [hsy]
          _ = 3 * (2 ^ b * y) + 2 ^ b := by ring
          _ = 3 * (3 ^ j * x + C) + 2 ^ b := by rw [hCeq]
          _ = 3 ^ (j + 1) * x + (3 * C + 2 ^ b) := by rw [pow_succ]; ring
    · simp only [hy, ↓reduceIte, add_zero]
      have hsy : 2 * shortcut y = y := by
        unfold shortcut; have hev : y % 2 = 0 := by omega
        simp only [hev, ↓reduceIte]; omega
      refine ⟨C, ?_, ?_⟩
      · have h2 : 2 ^ b * 3 ^ j ≤ 2 ^ (b + 1) * 3 ^ j := by
          rw [pow_succ]; nlinarith [show 0 < 2 ^ b * 3 ^ j by positivity]
        omega
      · calc 2 ^ (b + 1) * shortcut y = 2 ^ b * (2 * shortcut y) := by rw [pow_succ]; ring
          _ = 2 ^ b * y := by rw [hsy]
          _ = 3 ^ j * x + C := hCeq

/-- Consequence: if `x < 2^b`, then `shortcutIter b x < 2 * 3^(shortcutOddCount b x)`. -/
private theorem shortcutIter_lt_two_mul_three_pow {b x : ℕ} (hx : x < 2 ^ b) :
    shortcutIter b x < 2 * 3 ^ shortcutOddCount b x := by
  obtain ⟨C, hClt, hCeq⟩ := shortcutIter_affine_bound b x
  have h1 : 2 ^ b * shortcutIter b x < 2 ^ b * (2 * 3 ^ shortcutOddCount b x) := by
    have hmul : 3 ^ shortcutOddCount b x * x < 3 ^ shortcutOddCount b x * 2 ^ b :=
      Nat.mul_lt_mul_of_pos_left hx (by positivity)
    linarith
  exact Nat.lt_of_mul_lt_mul_left h1

/-- Parity-vector injectivity mod `2^b`: matching `b` shortcut parities forces `x ≡ y (mod 2^b)`. -/
private theorem shortcut_parVec_inj_mod (b : ℕ) :
    ∀ x y : ℕ, (∀ i < b, shortcutIter i x % 2 = shortcutIter i y % 2) →
      x % 2 ^ b = y % 2 ^ b := by
  induction b with
  | zero => intro x y _; simp [Nat.mod_one]
  | succ b ih =>
    intro x y hpar
    have h0 : x % 2 = y % 2 := hpar 0 (Nat.succ_pos b)
    have hsub : shortcut x % 2 ^ b = shortcut y % 2 ^ b :=
      ih (shortcut x) (shortcut y) (fun i hi => hpar (i + 1) (by omega))
    have hdvd_sub : (2 : ℤ) ^ b ∣ ((shortcut x : ℤ) - (shortcut y : ℤ)) := by
      have h1 : (shortcut x : ℤ) % (2 : ℤ) ^ b = (shortcut y : ℤ) % (2 : ℤ) ^ b := by
        exact_mod_cast hsub
      exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1)
    have hdvd_xy : (2 : ℤ) ^ (b + 1) ∣ ((x : ℤ) - (y : ℤ)) := by
      by_cases hx : x % 2 = 0
      · have hy : y % 2 = 0 := by omega
        have hsx : 2 * (shortcut x : ℤ) = (x : ℤ) := by
          unfold shortcut; simp only [hx, ↓reduceIte]; omega
        have hsy : 2 * (shortcut y : ℤ) = (y : ℤ) := by
          unfold shortcut; simp only [hy, ↓reduceIte]; omega
        obtain ⟨k, hk⟩ := hdvd_sub
        refine ⟨k, ?_⟩
        rw [pow_succ']; linarith
      · have hx1 : x % 2 = 1 := by omega
        have hy1 : y % 2 = 1 := by omega
        have hsx : 2 * (shortcut x : ℤ) = 3 * (x : ℤ) + 1 := by
          unfold shortcut; simp only [hx, ↓reduceIte]; omega
        have hsy : 2 * (shortcut y : ℤ) = 3 * (y : ℤ) + 1 := by
          unfold shortcut; simp only [show y % 2 ≠ 0 by omega, ↓reduceIte]; omega
        have hdvd3 : (2 : ℤ) ^ (b + 1) ∣ 3 * ((x : ℤ) - (y : ℤ)) := by
          obtain ⟨k, hk⟩ := hdvd_sub
          refine ⟨k, ?_⟩
          rw [pow_succ']; linarith
        exact two_pow_dvd_of_mul_odd_31b (by decide) hdvd3
    have hmodZ : (x : ℤ) % (2 : ℤ) ^ (b + 1) = (y : ℤ) % (2 : ℤ) ^ (b + 1) :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd_xy)
    exact_mod_cast hmodZ

/-- Periodicity mod `2^b`: if `x % 2^b = y % 2^b`, then `∀ i < b, shortcutIter i x % 2 = shortcutIter i y % 2`
and `shortcutIter b (x + 2^b) = shortcutIter b x + 3^(shortcutOddCount b x)`. -/
private theorem shortcut_mod_congr (b : ℕ) :
    ∀ x y : ℕ, x % 2 ^ b = y % 2 ^ b →
      (∀ i < b, shortcutIter i x % 2 = shortcutIter i y % 2) ∧
      shortcutOddCount b x = shortcutOddCount b y := by
  induction b with
  | zero =>
    intro x y _
    exact ⟨fun i hi => by omega, by simp [shortcutOddCount]⟩
  | succ b ih =>
    intro x y hmod
    have hdvd : (2 : ℤ) ^ (b + 1) ∣ ((x : ℤ) - (y : ℤ)) := by
      have h1 : (x : ℤ) % (2 : ℤ) ^ (b + 1) = (y : ℤ) % (2 : ℤ) ^ (b + 1) := by exact_mod_cast hmod
      exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1)
    have h0 : x % 2 = y % 2 := by
      have h2 : (2 : ℤ) ∣ ((x : ℤ) - (y : ℤ)) :=
        dvd_trans (by rw [pow_succ]; exact dvd_mul_left _ _) hdvd
      omega
    have hsub_mod : shortcut x % 2 ^ b = shortcut y % 2 ^ b := by
      obtain ⟨k, hk⟩ := hdvd
      have hsdvd : (2 : ℤ) ^ b ∣ ((shortcut x : ℤ) - (shortcut y : ℤ)) := by
        by_cases hx : x % 2 = 0
        · have hy : y % 2 = 0 := by omega
          have hsx : 2 * (shortcut x : ℤ) = (x : ℤ) := by unfold shortcut; simp only [hx, ↓reduceIte]; omega
          have hsy : 2 * (shortcut y : ℤ) = (y : ℤ) := by unfold shortcut; simp only [hy, ↓reduceIte]; omega
          refine ⟨k, ?_⟩
          rw [pow_succ'] at hk; linarith
        · have hsx : 2 * (shortcut x : ℤ) = 3 * (x : ℤ) + 1 := by
            unfold shortcut; simp only [hx, ↓reduceIte]; omega
          have hsy : 2 * (shortcut y : ℤ) = 3 * (y : ℤ) + 1 := by
            unfold shortcut; simp only [show y % 2 ≠ 0 by omega, ↓reduceIte]; omega
          refine ⟨3 * k, ?_⟩
          rw [pow_succ'] at hk; linarith
      have hmodZ : (shortcut x : ℤ) % (2 : ℤ) ^ b = (shortcut y : ℤ) % (2 : ℤ) ^ b :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hsdvd)
      exact_mod_cast hmodZ
    have hih := ih (shortcut x) (shortcut y) hsub_mod
    refine ⟨fun i hi => ?_, ?_⟩
    · cases i with
      | zero => exact h0
      | succ i => exact hih.1 i (by omega)
    · rw [shortcutOddCount_succ_left, shortcutOddCount_succ_left, h0, hih.2]

/-- Exact binomial count of `x < 2^b` with `shortcutOddCount b x = j`: EQUALS `Nat.choose b j`! -/
private theorem card_range_shortcutOddCount_eq (b j : ℕ) (hj : j ≤ b) :
    ((Finset.range (2 ^ b)).filter (fun x => shortcutOddCount b x = j)).card = Nat.choose b j := by
  have hle : ∀ k : ℕ, ((Finset.range (2 ^ b)).filter (fun x => shortcutOddCount b x = k)).card ≤
      Nat.choose b k := by
    intro k
    set parSet : ℕ → Finset (Fin b) :=
      fun x => Finset.univ.filter (fun i : Fin b => shortcutIter i.1 x % 2 = 1)
    have hcard_par : ∀ x : ℕ, (parSet x).card = shortcutOddCount b x := by
      intro x
      dsimp only [parSet, shortcutOddCount]
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
        exact ⟨i.2, hi⟩
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_range] at hm
        exact ⟨⟨m, hm.1⟩, by simp [hm.2], rfl⟩
    have hmaps : Set.MapsTo parSet
        ((Finset.range (2 ^ b)).filter (fun x => shortcutOddCount b x = k) : Set ℕ)
        ((Finset.univ : Finset (Fin b)).powersetCard k : Set (Finset (Fin b))) := by
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hx ⊢
      exact ⟨Finset.subset_univ _, by rw [hcard_par x, hx.2]⟩
    have hinj : Set.InjOn parSet
        ((Finset.range (2 ^ b)).filter (fun x => shortcutOddCount b x = k) : Set ℕ) := by
      intro x hx y hy heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx hy
      have hpar : ∀ i < b, shortcutIter i x % 2 = shortcutIter i y % 2 := by
        intro i hi
        have hmem : (⟨i, hi⟩ : Fin b) ∈ parSet x ↔ (⟨i, hi⟩ : Fin b) ∈ parSet y := by rw [heq]
        simp only [parSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        have hx01 := Nat.mod_two_eq_zero_or_one (shortcutIter i x)
        have hy01 := Nat.mod_two_eq_zero_or_one (shortcutIter i y)
        omega
      have hmod := shortcut_parVec_inj_mod b x y hpar
      rwa [Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at hmod
    have hcard := Finset.card_le_card_of_injOn parSet hmaps hinj
    simpa [Finset.card_powersetCard] using hcard
  have hsum_eq : ∑ k ∈ Finset.range (b + 1),
      ((Finset.range (2 ^ b)).filter (fun x => shortcutOddCount b x = k)).card =
      ∑ k ∈ Finset.range (b + 1), Nat.choose b k := by
    have hL : ∑ k ∈ Finset.range (b + 1),
        ((Finset.range (2 ^ b)).filter (fun x => shortcutOddCount b x = k)).card = 2 ^ b := by
      have hpart := Finset.card_eq_sum_card_fiberwise
        (s := Finset.range (2 ^ b)) (t := Finset.range (b + 1)) (f := shortcutOddCount b)
        (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (shortcutOddCount_le b x)))
      simpa using hpart.symm
    have hR : ∑ k ∈ Finset.range (b + 1), Nat.choose b k = 2 ^ b := Nat.sum_range_choose b
    rw [hL, hR]
  have hall := (Finset.sum_eq_sum_iff_of_le (fun k _ => hle k)).mp hsum_eq
  exact hall j (Finset.mem_range.mpr (by omega))

/-- Elementary bound `shortcutRho < 97 / 100 < 1` and `0 < shortcutRho`. -/
private theorem shortcutRho_bounds :
    0 < shortcutRho ∧ shortcutRho < 97 / 100 ∧ shortcutRho < 1 := by
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hpos : 0 < shortcutRho := by unfold shortcutRho; positivity
  have hlt97 : shortcutRho < 97 / 100 := by
    unfold shortcutRho
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hstep1 : 20000 * Real.sqrt 3 < 35272 := by
      have hsq : (20000 * Real.sqrt 3) ^ 2 < (35272 : ℝ) ^ 2 := by
        calc (20000 * Real.sqrt 3) ^ 2 = 400000000 * Real.sqrt 3 ^ 2 := by ring
          _ = 400000000 * 3 := by rw [hsq3]
          _ < (35272 : ℝ) ^ 2 := by norm_num
      nlinarith
    have hstep2 : (100 * (1 + Real.sqrt 3)) ^ 2 < (97 * (2 * Real.sqrt 2)) ^ 2 := by
      calc (100 * (1 + Real.sqrt 3)) ^ 2
          = 10000 + 20000 * Real.sqrt 3 + 10000 * Real.sqrt 3 ^ 2 := by ring
        _ = 40000 + 20000 * Real.sqrt 3 := by rw [hsq3]; ring
        _ < 40000 + 35272 := by linarith
        _ = 37636 * 2 := by norm_num
        _ = 37636 * Real.sqrt 2 ^ 2 := by rw [hsq2]
        _ = (97 * (2 * Real.sqrt 2)) ^ 2 := by ring
    nlinarith
  exact ⟨hpos, hlt97, by linarith⟩

/-- Elementary geometric-sum upper bound `∑_{r < M} ρ^r ≤ 1 / (1 - ρ)` for `0 ≤ ρ < 1`. -/
private theorem geom_sum_le_inv_one_sub {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (M : ℕ) :
    ∑ r ∈ Finset.range M, ρ ^ r ≤ 1 / (1 - ρ) := by
  have hmul : (∑ r ∈ Finset.range M, ρ ^ r) * (1 - ρ) = 1 - ρ ^ M := by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
  have hpos : 0 < 1 - ρ := by linarith
  have hpow : 0 ≤ ρ ^ M := pow_nonneg h0 M
  rw [le_div_iff₀ hpos, hmul]
  linarith

/-- **Pillar 3.1 Flagship — Unconditional Dyadic Shortcut Reciprocal Tail Bound (`divergent_shortcut_reciprocal_tail_bound`):**
For EVERY odd `x₀` with `IsDivergentOrbit x₀`:
1. `0 < shortcutRho ∧ shortcutRho < 97 / 100 ∧ shortcutRho < 1`,
2. `Summable (fun k : ℕ => (1 : ℝ) / (shortcutIter k x₀ : ℝ))`,
3. For EVERY `L : ℕ`, the dyadic tail satisfies
   `∑' k : ℕ, (if 2 ^ L ≤ shortcutIter k x₀ then (1 : ℝ) / (shortcutIter k x₀ : ℝ) else 0) ≤ 4 * shortcutRho ^ (L + 1) / (1 - shortcutRho)`! -/
theorem divergent_shortcut_reciprocal_tail_bound {x₀ : ℕ} (hx₀ : x₀ % 2 = 1)
    (hdiv : IsDivergentOrbit x₀) :
    (0 < shortcutRho ∧ shortcutRho < 97 / 100 ∧ shortcutRho < 1) ∧
    Summable (fun k : ℕ => (1 : ℝ) / (shortcutIter k x₀ : ℝ)) ∧
    ∀ L : ℕ,
      ∑' k : ℕ, (if 2 ^ L ≤ shortcutIter k x₀ then (1 : ℝ) / (shortcutIter k x₀ : ℝ) else 0) ≤
        4 * shortcutRho ^ (L + 1) / (1 - shortcutRho) := by
  have hrho := shortcutRho_bounds
  have hinj : Function.Injective (fun k : ℕ => shortcutIter k x₀) :=
    shortcutIter_injective_of_divergent hx₀ hdiv
  have hx0_pos : 0 < x₀ := by omega
  -- For each `b : ℕ`, construct the finite set `O b = {k | shortcutIter k x₀ < 2^b}`
  have hO_exists : ∀ b : ℕ, ∃ S : Finset ℕ, ∀ k : ℕ, k ∈ S ↔ shortcutIter k x₀ < 2 ^ b := by
    intro b
    obtain ⟨K₀, hK₀⟩ := escape_of_injective_nat hinj (2 ^ b)
    refine ⟨(Finset.range K₀).filter (fun k => shortcutIter k x₀ < 2 ^ b), fun k => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · intro hlt
      refine ⟨?_, hlt⟩
      by_contra hge
      have := hK₀ k (by omega)
      omega
  choose O hO using hO_exists
  -- Core shell cardinality bound: for every `b ≥ 1`, `(O b \ O (b - 1)).card ≤ 2 * ((1 + √3) / √2)^b`
  have hshell_card : ∀ b : ℕ, 1 ≤ b →
      ((O b \ O (b - 1)).card : ℝ) ≤ 2 * ((1 + Real.sqrt 3) / Real.sqrt 2) ^ b := by
    intro b hb
    have hsub : O (b - 1) ⊆ O b := by
      intro k hk
      rw [hO] at hk ⊢
      exact lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) (by omega))
    -- Partition `O b` into `U = {k ∈ O b | k + b ∈ O (b - 1)}` and `V = {k ∈ O b | k + b ∉ O (b - 1)}`
    set U := (O b).filter (fun k => k + b ∈ O (b - 1))
    set V := (O b).filter (fun k => k + b ∉ O (b - 1))
    have hU_le : U.card ≤ (O (b - 1)).card := by
      refine Finset.card_le_card_of_injOn (fun k => k + b) ?_ ?_
      · intro k hk
        simp only [Finset.mem_coe, U, Finset.mem_filter] at hk
        exact hk.2
      · intro k₁ _ k₂ _ heq; dsimp only at heq; omega
    have hUV : (O b).card = U.card + V.card := by
      have hunion : U ∪ V = O b := by
        ext k; simp only [U, V, Finset.mem_union, Finset.mem_filter]
        tauto
      have hdisj : Disjoint U V := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [U, V, Finset.mem_filter] at hk1 hk2
        exact hk2.2 hk1.2
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hsdiff : (O b \ O (b - 1)).card ≤ V.card := by
      rw [Finset.card_sdiff_of_subset hsub]
      omega
    -- Map `V` injectively via `k ↦ shortcutIter k x₀` into `{x < 2^b | 2^b < 4 * 3^(shortcutOddCount b x)}`
    set W := (Finset.range (2 ^ b)).filter (fun x => 2 ^ b < 4 * 3 ^ shortcutOddCount b x)
    have hV_le_W : V.card ≤ W.card := by
      refine Finset.card_le_card_of_injOn (fun k => shortcutIter k x₀) ?_ ?_
      · intro k hk
        simp only [Finset.mem_coe, V, W, Finset.mem_filter, Finset.mem_range] at hk ⊢
        have hlt_b : shortcutIter k x₀ < 2 ^ b := (hO b k).mp hk.1
        have hge_b1 : 2 ^ (b - 1) ≤ shortcutIter (k + b) x₀ := by
          have := mt (hO (b - 1) (k + b)).mpr hk.2
          omega
        rw [shortcutIter_add] at hge_b1
        have hlt_3 := shortcutIter_lt_two_mul_three_pow hlt_b
        have h2pow : 2 ^ b = 2 * 2 ^ (b - 1) := by
          obtain ⟨d, hd⟩ : ∃ d, b = d + 1 := ⟨b - 1, by omega⟩
          rw [hd, Nat.add_sub_cancel, pow_succ']
        refine ⟨hlt_b, by omega⟩
      · intro k₁ _ k₂ _ heq; exact hinj heq
    -- Partition `W` by `j = shortcutOddCount b x` and bound via `√(4 * 3^j / 2^b) = 2 * (√3)^j / (√2)^b`
    have hW_le : (W.card : ℝ) ≤ 2 * ((1 + Real.sqrt 3) / Real.sqrt 2) ^ b := by
      have hpart := Finset.card_eq_sum_card_fiberwise
        (s := W) (t := Finset.range (b + 1)) (f := shortcutOddCount b)
        (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (shortcutOddCount_le b x)))
      have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hs3_nn : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
      have hterm : ∀ j ∈ Finset.range (b + 1),
          ((W.filter (fun x => shortcutOddCount b x = j)).card : ℝ) ≤
            (Nat.choose b j : ℝ) * (2 * (Real.sqrt 3) ^ j / (Real.sqrt 2) ^ b) := by
        intro j hj
        have hj_le : j ≤ b := by simp only [Finset.mem_range] at hj; omega
        by_cases hcond : 2 ^ b < 4 * 3 ^ j
        · have hsub_f : W.filter (fun x => shortcutOddCount b x = j) ⊆
              (Finset.range (2 ^ b)).filter (fun x => shortcutOddCount b x = j) := by
            intro x hx
            simp only [W, Finset.mem_filter] at hx ⊢
            exact ⟨hx.1.1, hx.2⟩
          have hcard_le : (W.filter (fun x => shortcutOddCount b x = j)).card ≤ Nat.choose b j := by
            rw [← card_range_shortcutOddCount_eq b j hj_le]
            exact Finset.card_le_card hsub_f
          have hratio : (1 : ℝ) ≤ 2 * (Real.sqrt 3) ^ j / (Real.sqrt 2) ^ b := by
            rw [le_div_iff₀ (by positivity), one_mul]
            have hcondR : (2 : ℝ) ^ b ≤ 4 * (3 : ℝ) ^ j := by exact_mod_cast hcond.le
            have hsqL : ((Real.sqrt 2) ^ b) ^ 2 = (2 : ℝ) ^ b := by
              rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
            have hsqR : (2 * (Real.sqrt 3) ^ j) ^ 2 = 4 * (3 : ℝ) ^ j := by
              rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
            nlinarith [show (0 : ℝ) ≤ (Real.sqrt 2) ^ b by positivity,
                       show (0 : ℝ) ≤ 2 * (Real.sqrt 3) ^ j by positivity]
          have hcardR : ((W.filter (fun x => shortcutOddCount b x = j)).card : ℝ) ≤
              (Nat.choose b j : ℝ) := by exact_mod_cast hcard_le
          nlinarith [show (0 : ℝ) ≤ (Nat.choose b j : ℝ) by positivity]
        · have hemp : W.filter (fun x => shortcutOddCount b x = j) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro x hx hxj
            simp only [W, Finset.mem_filter] at hx
            rw [hxj] at hx
            exact hcond hx.2
          rw [hemp, Finset.card_empty, Nat.cast_zero]
          positivity
      have hbin : ∑ j ∈ Finset.range (b + 1), (Nat.choose b j : ℝ) * (Real.sqrt 3) ^ j =
          (1 + Real.sqrt 3) ^ b := by
        have h := add_pow (Real.sqrt 3) (1 : ℝ) b
        rw [add_comm] at h
        rw [h]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [one_pow, mul_one, mul_comm]
      calc (W.card : ℝ)
          = ∑ j ∈ Finset.range (b + 1), ((W.filter (fun x => shortcutOddCount b x = j)).card : ℝ) := by
              exact_mod_cast hpart
        _ ≤ ∑ j ∈ Finset.range (b + 1), (Nat.choose b j : ℝ) * (2 * (Real.sqrt 3) ^ j / (Real.sqrt 2) ^ b) :=
            Finset.sum_le_sum hterm
        _ = (2 / (Real.sqrt 2) ^ b) * ∑ j ∈ Finset.range (b + 1), (Nat.choose b j : ℝ) * (Real.sqrt 3) ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = (2 / (Real.sqrt 2) ^ b) * (1 + Real.sqrt 3) ^ b := by rw [hbin]
        _ = 2 * ((1 + Real.sqrt 3) / Real.sqrt 2) ^ b := by rw [div_pow]; ring
    have hcard_le : ((O b \ O (b - 1)).card : ℝ) ≤ (W.card : ℝ) := by
      exact_mod_cast le_trans hsdiff hV_le_W
    exact le_trans hcard_le hW_le
  -- Dyadic shell reciprocal sum: for `b ≥ 1`, `∑_{k ∈ O b \ O (b - 1)} 1 / T^k(x₀) ≤ 4 * ρ^b`
  have hshell_sum : ∀ b : ℕ, 1 ≤ b →
      ∑ k ∈ O b \ O (b - 1), (1 : ℝ) / (shortcutIter k x₀ : ℝ) ≤ 4 * shortcutRho ^ b := by
    intro b hb
    have hterm : ∀ k ∈ O b \ O (b - 1),
        (1 : ℝ) / (shortcutIter k x₀ : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ (b - 1) := by
      intro k hk
      rw [Finset.mem_sdiff] at hk
      have hge : 2 ^ (b - 1) ≤ shortcutIter k x₀ := by
        have := mt (hO (b - 1) k).mpr hk.2; omega
      have hgeR : (2 : ℝ) ^ (b - 1) ≤ (shortcutIter k x₀ : ℝ) := by exact_mod_cast hge
      exact one_div_le_one_div_of_le (by positivity) hgeR
    have hsum1 : ∑ k ∈ O b \ O (b - 1), (1 : ℝ) / (shortcutIter k x₀ : ℝ) ≤
        ((O b \ O (b - 1)).card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (b - 1)) := by
      simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
    have h2b : (2 : ℝ) ^ b = 2 * (2 : ℝ) ^ (b - 1) := by
      obtain ⟨d, hd⟩ : ∃ d, b = d + 1 := ⟨b - 1, by omega⟩
      rw [hd, Nat.add_sub_cancel, pow_succ']
    have hrho_pow : ((1 + Real.sqrt 3) / Real.sqrt 2) ^ b / (2 : ℝ) ^ b = shortcutRho ^ b := by
      unfold shortcutRho
      rw [← div_pow]
      congr 1; ring
    calc ∑ k ∈ O b \ O (b - 1), (1 : ℝ) / (shortcutIter k x₀ : ℝ)
        ≤ ((O b \ O (b - 1)).card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (b - 1)) := hsum1
      _ ≤ (2 * ((1 + Real.sqrt 3) / Real.sqrt 2) ^ b) * ((1 : ℝ) / (2 : ℝ) ^ (b - 1)) :=
          mul_le_mul_of_nonneg_right (hshell_card b hb) (by positivity)
      _ = 4 * (((1 + Real.sqrt 3) / Real.sqrt 2) ^ b / (2 : ℝ) ^ b) := by
          rw [h2b]; field_simp; ring
      _ = 4 * shortcutRho ^ b := by rw [hrho_pow]
  -- Finite-set tail bound for ANY `L : ℕ` and ANY `F : Finset ℕ`!
  have hfin_tail : ∀ L : ℕ, ∀ F : Finset ℕ,
      ∑ k ∈ F, (if 2 ^ L ≤ shortcutIter k x₀ then (1 : ℝ) / (shortcutIter k x₀ : ℝ) else 0) ≤
        4 * shortcutRho ^ (L + 1) / (1 - shortcutRho) := by
    intro L F
    set F' := F.filter (fun k => 2 ^ L ≤ shortcutIter k x₀)
    have hF_eq : ∑ k ∈ F, (if 2 ^ L ≤ shortcutIter k x₀ then (1 : ℝ) / (shortcutIter k x₀ : ℝ) else 0) =
        ∑ k ∈ F', (1 : ℝ) / (shortcutIter k x₀ : ℝ) := by
      rw [Finset.sum_filter]
    rw [hF_eq]
    -- Pick `N ≥ L + 1` so `∀ k ∈ F', shortcutIter k x₀ < 2 ^ N`
    set M := F'.sup (fun k => shortcutIter k x₀)
    set N := max (L + 1) (M + 1)
    have hF'_sub : F' ⊆ (Finset.Icc (L + 1) N).biUnion (fun b => O b \ O (b - 1)) := by
      intro k hk
      have hkL : 2 ^ L ≤ shortcutIter k x₀ := (Finset.mem_filter.mp hk).2
      have hkM : shortcutIter k x₀ ≤ M := Finset.le_sup (f := fun k => shortcutIter k x₀) hk
      have hkN : shortcutIter k x₀ < 2 ^ N :=
        lt_of_le_of_lt hkM (lt_of_lt_of_le (pow_two_gt_self_31b M)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      set b := Nat.log 2 (shortcutIter k x₀) + 1
      have hpos_k : 0 < shortcutIter k x₀ := shortcutIter_pos hx0_pos k
      have hb_lo : 2 ^ (b - 1) ≤ shortcutIter k x₀ := by
        simpa [b] using Nat.pow_log_le_self 2 (by omega : shortcutIter k x₀ ≠ 0)
      have hb_hi : shortcutIter k x₀ < 2 ^ b := Nat.lt_pow_succ_log_self (by decide) _
      have hb_ge : L + 1 ≤ b := by
        have : L ≤ Nat.log 2 (shortcutIter k x₀) := Nat.le_log_of_pow_le (by decide) hkL
        omega
      have hb_le : b ≤ N := by
        have : Nat.log 2 (shortcutIter k x₀) < N := Nat.log_lt_of_lt_pow (by omega) hkN
        omega
      rw [Finset.mem_biUnion]
      refine ⟨b, Finset.mem_Icc.mpr ⟨hb_ge, hb_le⟩, Finset.mem_sdiff.mpr ⟨(hO b k).mpr hb_hi, ?_⟩⟩
      intro hmem
      have := (hO (b - 1) k).mp hmem
      omega
    have h1 : ∑ k ∈ F', (1 : ℝ) / (shortcutIter k x₀ : ℝ) ≤
        ∑ k ∈ (Finset.Icc (L + 1) N).biUnion (fun b => O b \ O (b - 1)),
          (1 : ℝ) / (shortcutIter k x₀ : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hF'_sub (fun _ _ _ => by positivity)
    have h2 : ∑ k ∈ (Finset.Icc (L + 1) N).biUnion (fun b => O b \ O (b - 1)),
          (1 : ℝ) / (shortcutIter k x₀ : ℝ) ≤
        ∑ b ∈ Finset.Icc (L + 1) N, ∑ k ∈ O b \ O (b - 1), (1 : ℝ) / (shortcutIter k x₀ : ℝ) := by
      have hbi : ∀ s : Finset ℕ,
          ∑ k ∈ s.biUnion (fun b => O b \ O (b - 1)), (1 : ℝ) / (shortcutIter k x₀ : ℝ) ≤
            ∑ b ∈ s, ∑ k ∈ O b \ O (b - 1), (1 : ℝ) / (shortcutIter k x₀ : ℝ) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have hu := Finset.sum_union_inter (s₁ := O a \ O (a - 1))
            (s₂ := s.biUnion (fun b => O b \ O (b - 1)))
            (f := fun k => (1 : ℝ) / (shortcutIter k x₀ : ℝ))
          have hinter : 0 ≤ ∑ k ∈ (O a \ O (a - 1)) ∩ s.biUnion (fun b => O b \ O (b - 1)),
              (1 : ℝ) / (shortcutIter k x₀ : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
          linarith
      exact hbi (Finset.Icc (L + 1) N)
    have h3 : ∑ b ∈ Finset.Icc (L + 1) N, ∑ k ∈ O b \ O (b - 1), (1 : ℝ) / (shortcutIter k x₀ : ℝ) ≤
        ∑ b ∈ Finset.Icc (L + 1) N, 4 * shortcutRho ^ b :=
      Finset.sum_le_sum fun b hb => hshell_sum b (by simp only [Finset.mem_Icc] at hb; omega)
    have h4 : ∑ b ∈ Finset.Icc (L + 1) N, 4 * shortcutRho ^ b ≤
        4 * shortcutRho ^ (L + 1) / (1 - shortcutRho) := by
      have hshift : ∑ b ∈ Finset.Icc (L + 1) N, 4 * shortcutRho ^ b =
          4 * shortcutRho ^ (L + 1) * ∑ r ∈ Finset.range (N + 1 - (L + 1)), shortcutRho ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun b _ => b - (L + 1)) ?_ ?_ ?_ ?_
        · intro b hb; simp only [Finset.mem_Icc, Finset.mem_range] at hb ⊢; omega
        · intro b₁ hb₁ b₂ hb₂ heq; simp only [Finset.mem_Icc] at hb₁ hb₂; omega
        · intro r hr
          simp only [Finset.mem_range] at hr
          refine ⟨L + 1 + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro b hb
          simp only [Finset.mem_Icc] at hb
          rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hb.1]
      rw [hshift]
      have hg := geom_sum_le_inv_one_sub hrho.1.le hrho.2.2 (N + 1 - (L + 1))
      have hcoeff_nn : 0 ≤ 4 * shortcutRho ^ (L + 1) := mul_nonneg (by norm_num) (pow_nonneg hrho.1.le _)
      calc 4 * shortcutRho ^ (L + 1) * ∑ r ∈ Finset.range (N + 1 - (L + 1)), shortcutRho ^ r
          ≤ 4 * shortcutRho ^ (L + 1) * (1 / (1 - shortcutRho)) :=
            mul_le_mul_of_nonneg_left hg hcoeff_nn
        _ = 4 * shortcutRho ^ (L + 1) / (1 - shortcutRho) := by ring
    exact le_trans h1 (le_trans h2 (le_trans h3 h4))
  -- Summability of `1 / shortcutIter k x₀` (set `L = 0`, where `2^0 = 1 ≤ shortcutIter k x₀` ALWAYS!)
  have hsum_full : Summable (fun k : ℕ => (1 : ℝ) / (shortcutIter k x₀ : ℝ)) := by
    refine summable_of_sum_le (c := 4 * shortcutRho ^ 1 / (1 - shortcutRho))
      (fun _ => by positivity) (fun F => ?_)
    have h0 := hfin_tail 0 F
    have heq : ∀ k : ℕ,
        (if 2 ^ 0 ≤ shortcutIter k x₀ then (1 : ℝ) / (shortcutIter k x₀ : ℝ) else 0) =
          (1 : ℝ) / (shortcutIter k x₀ : ℝ) := by
      intro k
      have hp : 1 ≤ shortcutIter k x₀ := shortcutIter_pos hx0_pos k
      simp [hp]
    rw [← Finset.sum_congr rfl (fun k _ => heq k)]
    exact h0
  -- Tail `tsum` bound for every `L : ℕ`
  have htail_tsum : ∀ L : ℕ,
      ∑' k : ℕ, (if 2 ^ L ≤ shortcutIter k x₀ then (1 : ℝ) / (shortcutIter k x₀ : ℝ) else 0) ≤
        4 * shortcutRho ^ (L + 1) / (1 - shortcutRho) := by
    intro L
    refine Real.tsum_le_of_sum_le (fun k => by split_ifs <;> positivity) (hfin_tail L)
  exact ⟨hrho, hsum_full, htail_tsum⟩

/-- **Pillar 3.2 Flagship — Permanent Unconditional Closure of `c_∞ = ∞` (`divergent_odd_reciprocal_summable`):**
For EVERY odd `x₀` with `IsDivergentOrbit x₀`, `∑ 1 / syrOdd x₀ K < ∞` unconditionally! -/
theorem divergent_odd_reciprocal_summable {x₀ : ℕ} (hx₀ : x₀ % 2 = 1)
    (hdiv : IsDivergentOrbit x₀) :
    Summable (fun K : ℕ => (1 : ℝ) / (syrOdd x₀ K : ℝ)) := by
  have hfull := (divergent_shortcut_reciprocal_tail_bound hx₀ hdiv).2.1
  have hcomp : (fun K : ℕ => (1 : ℝ) / (syrOdd x₀ K : ℝ)) =
      (fun k : ℕ => (1 : ℝ) / (shortcutIter k x₀ : ℝ)) ∘ syrValSum x₀ := by
    funext K
    simp [shortcutIter_syrValSum_eq_syrOdd hx₀ K]
  rw [hcomp]
  exact hfull.comp_injective (syrValSum_strictMono_31b hx₀).injective

/-- **Pillar 3.3 Flagship — Automatic `c_∞ < ∞` for Every Divergent Orbit (`divergent_summable_syrTerm`):**
For EVERY odd `x₀` with `IsDivergentOrbit x₀`, `Summable (syrTerm x₀)` holds unconditionally
and `syrScaled x₀ → syrCInfty x₀`! -/
theorem divergent_summable_syrTerm {x₀ : ℕ} (hx₀ : x₀ % 2 = 1)
    (hdiv : IsDivergentOrbit x₀) :
    Summable (syrTerm x₀) ∧
    Tendsto (syrScaled x₀) atTop (nhds (syrCInfty x₀)) ∧
    (x₀ : ℝ) < syrCInfty x₀ := by
  have hrec := divergent_odd_reciprocal_summable hx₀ hdiv
  have hiff := divergent_c_infty_exists_iff hx₀
  have hsum : Summable (syrTerm x₀) := hiff.2.2.1.mpr hrec
  have hlim := hiff.2.2.2 hsum
  exact ⟨hsum, hlim.1, hlim.2.1⟩

/-- **Pillar 3.4 Flagship — Unconditional Drift Deficit & Uniform `O(1)` Sturmian MSB-Carry Rigidity (`divergent_unconditional_drift_deficit_and_msb_rigidity`):**
For EVERY odd `x₀` with `IsDivergentOrbit x₀` (ZERO `c_∞ < ∞` hypothesis!):
1. `E_K = K * log₂ 3 - S_K → +∞`,
2. `∀ B : ℝ, ∀ᶠ K in atTop, 2 * K - S_K > (2 - log₂ 3) * K + B`,
3. Wave 27B's uniform `O(1)` Sturmian MSB-carry window rigidity holds unconditionally! -/
theorem divergent_unconditional_drift_deficit_and_msb_rigidity {x₀ : ℕ} (hx₀ : x₀ % 2 = 1)
    (hdiv : IsDivergentOrbit x₀) :
    Tendsto (fun K : ℕ => (K : ℝ) * (Real.log 3 / Real.log 2) - (syrValSum x₀ K : ℝ)) atTop atTop ∧
    (∀ B : ℝ, ∀ᶠ (K : ℕ) in atTop,
      (2 * (K : ℝ) - (syrValSum x₀ K : ℝ)) > (2 - Real.log 3 / Real.log 2) * (K : ℝ) + B) ∧
    (let W₀ : ℝ := Real.log (syrCInfty x₀) / Real.log 2 - (bitLen x₀ : ℝ) + 2
     ∀ K L : ℕ,
       |((syrMsbCount x₀ (K + L) : ℝ) - (syrMsbCount x₀ K : ℝ)) -
           (L : ℝ) * (Real.log 3 / Real.log 2 - 1)| < W₀) := by
  have hsum := (divergent_summable_syrTerm hx₀ hdiv).1
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlim := (divergent_c_infty_exists_iff hx₀).2.2.2 hsum
  have hE_tendsto : Tendsto (fun K : ℕ => (K : ℝ) * (Real.log 3 / Real.log 2) - (syrValSum x₀ K : ℝ))
      atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    set M : ℕ := Nat.ceil (syrCInfty x₀ * Real.exp (max B 0 * Real.log 2)) + 1
    obtain ⟨K₀, hK₀⟩ := (divergent_syrIter_tendsto_atTop.2.1 x₀ hx₀ hdiv).1 M
    refine Filter.eventually_atTop.mpr ⟨K₀, fun K hK => ?_⟩
    have hxK_gt : M < syrOdd x₀ K := hK₀ K hK
    have hxK_pos : (0 : ℝ) < (syrOdd x₀ K : ℝ) := by exact_mod_cast (by omega : 0 < syrOdd x₀ K)
    have hsc_lt : syrScaled x₀ K < syrCInfty x₀ := hlim.2.2 K
    have hsc_pos : 0 < syrScaled x₀ K := by
      have hge := (syr_scaled_product_eq_sum hx₀ K).2.2.2.2.2
      have hx0 : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast (by omega : 0 < x₀)
      linarith
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ syrValSum x₀ K := by positivity
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
    have hlog_id : Real.log (syrOdd x₀ K : ℝ) / Real.log 2 =
        (K : ℝ) * (Real.log 3 / Real.log 2) - (syrValSum x₀ K : ℝ) +
          Real.log (syrScaled x₀ K) / Real.log 2 := by
      have hsc : syrScaled x₀ K = (2 : ℝ) ^ (syrValSum x₀ K) / (3 : ℝ) ^ K * (syrOdd x₀ K : ℝ) := rfl
      have hlog_sc : Real.log (syrScaled x₀ K) =
          (syrValSum x₀ K : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 + Real.log (syrOdd x₀ K : ℝ) := by
        rw [hsc, Real.log_mul (div_pos h2pos h3pos).ne' hxK_pos.ne', Real.log_div h2pos.ne' h3pos.ne',
            Real.log_pow, Real.log_pow]
      field_simp [hlog2_pos.ne']; linarith
    have hlog_sc_lt : Real.log (syrScaled x₀ K) < Real.log (syrCInfty x₀) :=
      Real.log_lt_log hsc_pos hsc_lt
    have hM_le : syrCInfty x₀ * Real.exp (max B 0 * Real.log 2) ≤ (M : ℝ) := by
      dsimp only [M]; push_cast; linarith [Nat.le_ceil (syrCInfty x₀ * Real.exp (max B 0 * Real.log 2))]
    have hxK_ge : syrCInfty x₀ * Real.exp (max B 0 * Real.log 2) < (syrOdd x₀ K : ℝ) := by
      have hMR : (M : ℝ) < (syrOdd x₀ K : ℝ) := by exact_mod_cast hxK_gt
      linarith
    have hc_pos : 0 < syrCInfty x₀ := lt_trans hsc_pos hsc_lt
    have hlog_xK : Real.log (syrCInfty x₀) + max B 0 * Real.log 2 < Real.log (syrOdd x₀ K : ℝ) := by
      have hl := Real.log_lt_log (by positivity) hxK_ge
      rw [Real.log_mul hc_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
      exact hl
    have hdiv_lt : Real.log (syrCInfty x₀) / Real.log 2 + max B 0 <
        Real.log (syrOdd x₀ K : ℝ) / Real.log 2 := by
      have := div_lt_div_of_pos_right hlog_xK hlog2_pos
      rw [add_div, mul_div_cancel_right₀ _ hlog2_pos.ne'] at this
      exact this
    have hsc_div : Real.log (syrScaled x₀ K) / Real.log 2 < Real.log (syrCInfty x₀) / Real.log 2 :=
      div_lt_div_of_pos_right hlog_sc_lt hlog2_pos
    have hB_le : B ≤ max B 0 := le_max_left B 0
    linarith
  have h2K : ∀ B : ℝ, ∀ᶠ (K : ℕ) in atTop,
      (2 * (K : ℝ) - (syrValSum x₀ K : ℝ)) > (2 - Real.log 3 / Real.log 2) * (K : ℝ) + B := by
    intro B
    filter_upwards [Filter.tendsto_atTop.mp hE_tendsto (B + 1)] with K hK
    linarith
  have hmsb := (divergent_msb_carry_window_rigidity hx₀ hsum).2.2
  exact ⟨hE_tendsto, h2K, fun K L => (hmsb K L).1⟩

end Pillar3UnconditionalSummability

/-! ## Section 4: Pillar 4 — Signed Harmonic Functional 3-Map Separation (`F(m)`) & Conditional Full-Conjecture Theorem (`weighted_parity_ineq_implies_conjecture`) -/

section Pillar4SignedHarmonicAndTheoremD

/-- Signed harmonic valuation functional `F(m) = m * ∑' i, (3 - 2^(a_i)) / x_i` on `3n + 1`. -/
noncomputable def signedHarmonicF (m : ℕ) : ℝ :=
  (m : ℝ) * ∑' i : ℕ, ((3 : ℝ) - (2 : ℝ) ^ syrVal (syrOdd m i)) / (syrOdd m i : ℝ)

/-- Signed harmonic valuation functional on `3n - 1`. -/
noncomputable def signedHarmonicFMinus (m : ℕ) : ℝ :=
  (m : ℝ) * ∑' i : ℕ, ((3 : ℝ) - (2 : ℝ) ^ syrMinusVal (syrMinusIter i m)) / (syrMinusIter i m : ℝ)

/-- Signed harmonic valuation functional on `5n + 1`. -/
noncomputable def signedHarmonicF5 (m : ℕ) : ℝ :=
  (m : ℝ) * ∑' i : ℕ, ((3 : ℝ) - (2 : ℝ) ^ syr5Val (syr5Iter i m)) / (syr5Iter i m : ℝ)

/-- Theorem D odd-step count `r_N(x)` in `N` shortcut Collatz steps. -/
def r_N (N x : ℕ) : ℕ := shortcutOddCount N x

/-- Theorem D exponential parity weight `w_N(x) = 7^(r_N x) * 4^(N - r_N x)`. -/
def w_N (N x : ℕ) : ℕ := 7 ^ r_N N x * 4 ^ (N - r_N N x)

/-- Theorem D harmonic partition sum `Z_N = ∑_{x=1}^{2^N} w_N(x) / x`. -/
noncomputable def Z_N (N : ℕ) : ℝ :=
  ∑ x ∈ Finset.Icc 1 (2 ^ N), (w_N N x : ℝ) / (x : ℝ)

/-- Theorem D odd-endpoint harmonic sum `B_N = ∑_{x=1..2^N, T^N(x) odd} w_N(x) / x`. -/
noncomputable def B_N (N : ℕ) : ℝ :=
  ∑ x ∈ (Finset.Icc 1 (2 ^ N)).filter (fun x => shortcutIter N x % 2 = 1), (w_N N x : ℝ) / (x : ℝ)

/-- Shortcut `3n - 1` map `T_-(n) = n / 2` (even) or `(3 n - 1) / 2` (odd). -/
def shortcutMinus (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n - 1) / 2

/-- `k`-fold iteration of the shortcut `3n - 1` map. -/
def shortcutMinusIter : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => shortcutMinusIter k (shortcutMinus n)

/-- Odd-step count for `3n - 1` shortcut map. -/
def r_N_minus (N x : ℕ) : ℕ :=
  ((Finset.range N).filter (fun i => shortcutMinusIter i x % 2 = 1)).card

/-- Theorem D weight for `3n - 1`. -/
def w_N_minus (N x : ℕ) : ℕ := 7 ^ r_N_minus N x * 4 ^ (N - r_N_minus N x)

/-- Theorem D partition sum `Z_N^{(-)}` for `3n - 1`. -/
noncomputable def Z_N_minus (N : ℕ) : ℝ :=
  ∑ x ∈ Finset.Icc 1 (2 ^ N), (w_N_minus N x : ℝ) / (x : ℝ)

/-- Theorem D odd-endpoint sum `B_N^{(-)}` for `3n - 1`. -/
noncomputable def B_N_minus (N : ℕ) : ℝ :=
  ∑ x ∈ (Finset.Icc 1 (2 ^ N)).filter (fun x => shortcutMinusIter N x % 2 = 1),
    (w_N_minus N x : ℝ) / (x : ℝ)

/-- Exact step identity for `3n + 1`: `(3 - 2^a) / x = 3 * (1 / x - 1 / y) - 1 / (x * y)`. -/
private theorem signed_step_id_3n1 {x y a : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hstep : 2 ^ a * y = 3 * x + 1) :
    ((3 : ℝ) - (2 : ℝ) ^ a) / (x : ℝ) =
      3 * ((1 : ℝ) / (x : ℝ) - (1 : ℝ) / (y : ℝ)) - 1 / ((x : ℝ) * (y : ℝ)) := by
  have hxR : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  have hyR : (y : ℝ) ≠ 0 := by exact_mod_cast hy.ne'
  have hstepR : (2 : ℝ) ^ a * (y : ℝ) = 3 * (x : ℝ) + 1 := by exact_mod_cast hstep
  field_simp [hxR, hyR]
  linarith

/-- Exact step identity for `3n - 1`: `(3 - 2^a) / x = 3 * (1 / x - 1 / y) + 1 / (x * y)`. -/
private theorem signed_step_id_3nm1 {x y a : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hstep : 2 ^ a * y = 3 * x - 1) :
    ((3 : ℝ) - (2 : ℝ) ^ a) / (x : ℝ) =
      3 * ((1 : ℝ) / (x : ℝ) - (1 : ℝ) / (y : ℝ)) + 1 / ((x : ℝ) * (y : ℝ)) := by
  have hxR : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  have hyR : (y : ℝ) ≠ 0 := by exact_mod_cast hy.ne'
  have hstepR : (2 : ℝ) ^ a * (y : ℝ) = 3 * (x : ℝ) - 1 := by
    have h1 : 2 ^ a * y + 1 = 3 * x := by omega
    have h1R : (2 : ℝ) ^ a * (y : ℝ) + 1 = 3 * (x : ℝ) := by exact_mod_cast h1
    linarith
  field_simp [hxR, hyR]
  linarith

/-- Exact step identity for `5n + 1`: `3 * (3 - 2^a) / x = 5 * (1 / x - 1 / y) - 2 * (2^a - 2) / x - 1 / (x * y)`. -/
private theorem signed_step_id_5n1 {x y a : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hstep : 2 ^ a * y = 5 * x + 1) :
    3 * (((3 : ℝ) - (2 : ℝ) ^ a) / (x : ℝ)) =
      5 * ((1 : ℝ) / (x : ℝ) - (1 : ℝ) / (y : ℝ)) -
        2 * (((2 : ℝ) ^ a - 2) / (x : ℝ)) - 1 / ((x : ℝ) * (y : ℝ)) := by
  have hxR : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  have hyR : (y : ℝ) ≠ 0 := by exact_mod_cast hy.ne'
  have hstepR : (2 : ℝ) ^ a * (y : ℝ) = 5 * (x : ℝ) + 1 := by exact_mod_cast hstep
  field_simp [hxR, hyR]
  linarith

/-- Telescoping finite sum `∑_{i < N} (f i - f (i + 1)) = f 0 - f N`. -/
private theorem sum_range_sub_succ_31b (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, (f i - f (i + 1)) = f 0 - f N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

/-- If `x : ℕ → ℕ` tends to `+∞`, then `1 / (x N : ℝ) → 0`. -/
private theorem tendsto_inv_nat_zero_of_atTop {x : ℕ → ℕ} (ht : Tendsto x atTop atTop) :
    Tendsto (fun N : ℕ => (1 : ℝ) / (x N : ℝ)) atTop (nhds 0) := by
  have hR : Tendsto (fun N : ℕ => (x N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ht
  exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hR

/-- **Pillar 4A Flagship — Signed Harmonic Valuation 3-Map Separation (`signed_harmonic_valuation_three_map_separation`):**
1. **`3n + 1` divergent future minimum (`m ≥ 5`, `m` odd, `IsDivergentOrbit m`, `∀ i, m ≤ syrOdd m i`):**
   - `signedHarmonicF m = 3 - m * ∑' i, 1 / (x_i * x_{i + 1})`,
   - `7 / 3 < signedHarmonicF m ∧ signedHarmonicF m < 3`,
   - `3 - signedHarmonicF m < m / (2 * (m - 1))`,
   - Uniform `F(m) → 3⁻`: `3 - signedHarmonicF m ≤ 4 * shortcutRho ^ (Nat.log 2 m + 1) / (1 - shortcutRho)`,
   - Strictly `> 50%` reciprocal-height mass at `x_i ≡ 3 (mod 4)`:
     `(1 / 2) * (∑' i, 1 / x_i) < ∑' i, (if x_i % 4 = 3 then 1 / x_i else 0)`;
2. **`3n - 1` opposite sign (`F_{3x-1}(m) > 3`):**
   - Step identity `(3 - 2^a)/x = 3*(1/x - 1/y) + 1/(x*y)`,
   - For every odd `m` with `syrMinusIter · m → ∞` and summable reciprocals: `3 < signedHarmonicFMinus m`;
3. **`5n + 1` opposite sign (`F_{5x+1}(m) < 5 / 3`):**
   - Step identity `3*(3 - 2^a)/x = 5*(1/x - 1/y) - 2*(2^a - 2)/x - 1/(x*y)`,
   - For every odd `m` with `syr5Iter · m → ∞` and summable reciprocals: `signedHarmonicF5 m < 5 / 3`! -/
theorem signed_harmonic_valuation_three_map_separation :
    (∀ m : ℕ, m % 2 = 1 → 5 ≤ m → IsDivergentOrbit m → (∀ i : ℕ, m ≤ syrOdd m i) →
      signedHarmonicF m =
        3 - (m : ℝ) * ∑' i : ℕ, (1 : ℝ) / ((syrOdd m i : ℝ) * (syrOdd m (i + 1) : ℝ)) ∧
      7 / 3 < signedHarmonicF m ∧ signedHarmonicF m < 3 ∧
      3 - signedHarmonicF m < (m : ℝ) / (2 * ((m : ℝ) - 1)) ∧
      3 - signedHarmonicF m ≤ 4 * shortcutRho ^ (Nat.log 2 m + 1) / (1 - shortcutRho) ∧
      (1 / 2 : ℝ) * (∑' i : ℕ, (1 : ℝ) / (syrOdd m i : ℝ)) <
        ∑' i : ℕ, (if syrOdd m i % 4 = 3 then (1 : ℝ) / (syrOdd m i : ℝ) else 0)) ∧
    ((∀ x y a : ℕ, 0 < x → 0 < y → 2 ^ a * y = 3 * x - 1 →
        ((3 : ℝ) - (2 : ℝ) ^ a) / (x : ℝ) =
          3 * ((1 : ℝ) / (x : ℝ) - (1 : ℝ) / (y : ℝ)) + 1 / ((x : ℝ) * (y : ℝ))) ∧
      ∀ m : ℕ, m % 2 = 1 →
        Tendsto (fun i : ℕ => syrMinusIter i m) atTop atTop →
        Summable (fun i : ℕ => (1 : ℝ) / (syrMinusIter i m : ℝ)) →
        3 < signedHarmonicFMinus m) ∧
    ((∀ x y a : ℕ, 0 < x → 0 < y → 2 ^ a * y = 5 * x + 1 →
        3 * (((3 : ℝ) - (2 : ℝ) ^ a) / (x : ℝ)) =
          5 * ((1 : ℝ) / (x : ℝ) - (1 : ℝ) / (y : ℝ)) -
            2 * (((2 : ℝ) ^ a - 2) / (x : ℝ)) - 1 / ((x : ℝ) * (y : ℝ))) ∧
      ∀ m : ℕ, m % 2 = 1 →
        Tendsto (fun i : ℕ => syr5Iter i m) atTop atTop →
        Summable (fun i : ℕ => (1 : ℝ) / (syr5Iter i m : ℝ)) →
        signedHarmonicF5 m < 5 / 3) := by
  -- Part 1: `3n + 1`
  have hpart1 : ∀ m : ℕ, m % 2 = 1 → 5 ≤ m → IsDivergentOrbit m → (∀ i : ℕ, m ≤ syrOdd m i) →
      signedHarmonicF m =
        3 - (m : ℝ) * ∑' i : ℕ, (1 : ℝ) / ((syrOdd m i : ℝ) * (syrOdd m (i + 1) : ℝ)) ∧
      7 / 3 < signedHarmonicF m ∧ signedHarmonicF m < 3 ∧
      3 - signedHarmonicF m < (m : ℝ) / (2 * ((m : ℝ) - 1)) ∧
      3 - signedHarmonicF m ≤ 4 * shortcutRho ^ (Nat.log 2 m + 1) / (1 - shortcutRho) ∧
      (1 / 2 : ℝ) * (∑' i : ℕ, (1 : ℝ) / (syrOdd m i : ℝ)) <
        ∑' i : ℕ, (if syrOdd m i % 4 = 3 then (1 : ℝ) / (syrOdd m i : ℝ) else 0) := by
    intro m hm hm5 hdiv hmin
    set x : ℕ → ℕ := fun i => syrOdd m i
    set a : ℕ → ℕ := fun i => syrVal (x i)
    have hx_odd : ∀ i : ℕ, x i % 2 = 1 := by
      intro i
      induction i with
      | zero => exact hm
      | succ i ih =>
        have : x (i + 1) = syr (x i) := by
          dsimp only [x]; simpa [syrOdd, syrIter, syrCIter] using syrOdd_add_31b m i 1
        rw [this]; exact (syr_spec_31b (x i)).2
    have hx_pos : ∀ i : ℕ, 0 < x i := fun i => by have := hx_odd i; omega
    have hx_succ : ∀ i : ℕ, x (i + 1) = syr (x i) := fun i => by
      dsimp only [x]; simpa [syrOdd, syrIter, syrCIter] using syrOdd_add_31b m i 1
    have hstep : ∀ i : ℕ, 2 ^ a i * x (i + 1) = 3 * x i + 1 := fun i => by
      rw [hx_succ i]; exact (syr_spec_31b (x i)).1
    have hsum_inv : Summable (fun i : ℕ => (1 : ℝ) / (x i : ℝ)) :=
      divergent_odd_reciprocal_summable hm hdiv
    have hsum_inv_succ : Summable (fun i : ℕ => (1 : ℝ) / (x (i + 1) : ℝ)) :=
      hsum_inv.comp_injective Nat.succ_injective
    have hsum_prod : Summable (fun i : ℕ => (1 : ℝ) / ((x i : ℝ) * (x (i + 1) : ℝ))) := by
      refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) hsum_inv
      have h1 : (1 : ℝ) ≤ (x (i + 1) : ℝ) := by exact_mod_cast hx_pos (i + 1)
      have hxR : (0 : ℝ) < (x i : ℝ) := by exact_mod_cast hx_pos i
      exact one_div_le_one_div_of_le hxR (by nlinarith)
    have hsum_2a : Summable (fun i : ℕ => (2 : ℝ) ^ a i / (x i : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) (hsum_inv_succ.mul_left 4)
      have hst : (2 : ℝ) ^ a i * (x (i + 1) : ℝ) = 3 * (x i : ℝ) + 1 := by exact_mod_cast hstep i
      have hxR : (0 : ℝ) < (x i : ℝ) := by exact_mod_cast hx_pos i
      have hyR : (0 : ℝ) < (x (i + 1) : ℝ) := by exact_mod_cast hx_pos (i + 1)
      have hx1 : (1 : ℝ) ≤ (x i : ℝ) := by exact_mod_cast hx_pos i
      rw [div_le_iff₀ hxR]
      have hmul : (2 : ℝ) ^ a i * (x (i + 1) : ℝ) ≤ 4 * (x i : ℝ) := by linarith
      have : 4 * (1 / (x (i + 1) : ℝ)) * (x i : ℝ) = (4 * (x i : ℝ)) / (x (i + 1) : ℝ) := by ring
      rw [this, le_div_iff₀ hyR]
      exact hmul
    have hsum_g : Summable (fun i : ℕ => ((3 : ℝ) - (2 : ℝ) ^ a i) / (x i : ℝ)) := by
      have hsub : (fun i : ℕ => ((3 : ℝ) - (2 : ℝ) ^ a i) / (x i : ℝ)) =
          fun i => 3 * ((1 : ℝ) / (x i : ℝ)) - (2 : ℝ) ^ a i / (x i : ℝ) := by
        funext i; ring
      rw [hsub]
      exact (hsum_inv.mul_left 3).sub hsum_2a
    -- Exact formula for `signedHarmonicF m` via partial-sum telescoping
    have htsum_eq : ∑' i : ℕ, ((3 : ℝ) - (2 : ℝ) ^ a i) / (x i : ℝ) =
        3 / (m : ℝ) - ∑' i : ℕ, (1 : ℝ) / ((x i : ℝ) * (x (i + 1) : ℝ)) := by
      have ht1 : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, ((3 : ℝ) - (2 : ℝ) ^ a i) / (x i : ℝ))
          atTop (nhds (∑' i : ℕ, ((3 : ℝ) - (2 : ℝ) ^ a i) / (x i : ℝ))) :=
        hsum_g.hasSum.tendsto_sum_nat
      have hpart_eq : ∀ N : ℕ,
          ∑ i ∈ Finset.range N, ((3 : ℝ) - (2 : ℝ) ^ a i) / (x i : ℝ) =
            3 / (m : ℝ) - 3 * ((1 : ℝ) / (x N : ℝ)) -
              ∑ i ∈ Finset.range N, (1 : ℝ) / ((x i : ℝ) * (x (i + 1) : ℝ)) := by
        intro N
        have hrew : ∀ i ∈ Finset.range N, ((3 : ℝ) - (2 : ℝ) ^ a i) / (x i : ℝ) =
            3 * ((1 : ℝ) / (x i : ℝ) - (1 : ℝ) / (x (i + 1) : ℝ)) -
              (1 : ℝ) / ((x i : ℝ) * (x (i + 1) : ℝ)) := fun i _ =>
          signed_step_id_3n1 (hx_pos i) (hx_pos (i + 1)) (hstep i)
        rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.mul_sum,
            sum_range_sub_succ_31b (fun i => (1 : ℝ) / (x i : ℝ)) N]
        have hx0 : x 0 = m := rfl
        rw [hx0]; ring
      have ht_inv0 : Tendsto (fun N : ℕ => (1 : ℝ) / (x N : ℝ)) atTop (nhds 0) :=
        tendsto_inv_nat_zero_of_atTop (divergent_syrIter_tendsto_atTop.2.1 m hm hdiv).2
      have ht_rhs : Tendsto (fun N : ℕ =>
            3 / (m : ℝ) - 3 * ((1 : ℝ) / (x N : ℝ)) -
              ∑ i ∈ Finset.range N, (1 : ℝ) / ((x i : ℝ) * (x (i + 1) : ℝ)))
          atTop (nhds (3 / (m : ℝ) - 3 * 0 - ∑' i : ℕ, (1 : ℝ) / ((x i : ℝ) * (x (i + 1) : ℝ)))) :=
        ((tendsto_const_nhds.sub (ht_inv0.const_mul 3)).sub hsum_prod.hasSum.tendsto_sum_nat)
      have ht2 : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, ((3 : ℝ) - (2 : ℝ) ^ a i) / (x i : ℝ))
          atTop (nhds (3 / (m : ℝ) - ∑' i : ℕ, (1 : ℝ) / ((x i : ℝ) * (x (i + 1) : ℝ)))) := by
        simpa [hpart_eq] using ht_rhs
      exact tendsto_nhds_unique ht1 ht2
    have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hF_eq : signedHarmonicF m =
        3 - (m : ℝ) * ∑' i : ℕ, (1 : ℝ) / ((x i : ℝ) * (x (i + 1) : ℝ)) := by
      unfold signedHarmonicF
      change (m : ℝ) * ∑' i : ℕ, ((3 : ℝ) - (2 : ℝ) ^ a i) / (x i : ℝ) = _
      rw [htsum_eq, mul_sub, mul_div_cancel₀ _ hmR_pos.ne']
    -- Strict upper bound `signedHarmonicF m < 3`
    have hprod_pos : 0 < ∑' i : ℕ, (1 : ℝ) / ((x i : ℝ) * (x (i + 1) : ℝ)) := by
      have h0 : 0 < (1 : ℝ) / ((x 0 : ℝ) * (x 1 : ℝ)) := by
        have h1 : (0 : ℝ) < (x 0 : ℝ) := by exact_mod_cast hx_pos 0
        have h2 : (0 : ℝ) < (x 1 : ℝ) := by exact_mod_cast hx_pos 1
        positivity
      have hle : (1 : ℝ) / ((x 0 : ℝ) * (x 1 : ℝ)) ≤
          ∑' i : ℕ, (1 : ℝ) / ((x i : ℝ) * (x (i + 1) : ℝ)) :=
        hsum_prod.le_tsum 0 (fun _ _ => by positivity)
      linarith
    have hF_lt3 : signedHarmonicF m < 3 := by nlinarith
    -- Tight bound `∑' i, 1/(x_i * x_{i+1}) < 1 / (2 * (m - 1))` via distinct odd integers `≥ m`!
    have hx_inj : Function.Injective x := by
      have hsc_inj := shortcutIter_injective_of_divergent hm hdiv
      have hsv_inj := (syrValSum_strictMono_31b hm).injective
      intro i j hij
      have h1 : shortcutIter (syrValSum m i) m = shortcutIter (syrValSum m j) m := by
        rw [shortcutIter_syrValSum_eq_syrOdd hm i, shortcutIter_syrValSum_eq_syrOdd hm j]
        exact hij
      exact hsv_inj (hsc_inj h1)
    have hprod_bound : ∑' i : ℕ, (1 : ℝ) / ((x i : ℝ) * (x (i + 1) : ℝ)) ≤
        1 / (2 * ((m : ℝ) - 1)) - 1 / (2 * (m : ℝ) ^ 2) := by
      refine Real.tsum_le_of_sum_range_le (fun _ => by positivity) fun N => ?_
      -- AM-GM: `1 / (x i * x (i + 1)) ≤ (1 / 2) * (1 / (x i)^2 + 1 / (x (i + 1))^2)`
      have ham : ∀ i : ℕ, (1 : ℝ) / ((x i : ℝ) * (x (i + 1) : ℝ)) ≤
          (1 / 2 : ℝ) * ((1 : ℝ) / (x i : ℝ) ^ 2 + (1 : ℝ) / (x (i + 1) : ℝ) ^ 2) := by
        intro i
        have hsq : 0 ≤ ((1 : ℝ) / (x i : ℝ) - (1 : ℝ) / (x (i + 1) : ℝ)) ^ 2 := sq_nonneg _
        have h1 : (1 : ℝ) / ((x i : ℝ) * (x (i + 1) : ℝ)) =
            ((1 : ℝ) / (x i : ℝ)) * ((1 : ℝ) / (x (i + 1) : ℝ)) := by ring
        have h2 : (1 : ℝ) / (x i : ℝ) ^ 2 = ((1 : ℝ) / (x i : ℝ)) ^ 2 := by ring
        have h3 : (1 : ℝ) / (x (i + 1) : ℝ) ^ 2 = ((1 : ℝ) / (x (i + 1) : ℝ)) ^ 2 := by ring
        rw [h1, h2, h3]; nlinarith
      have hsum_am : ∑ i ∈ Finset.range N, (1 : ℝ) / ((x i : ℝ) * (x (i + 1) : ℝ)) ≤
          (∑ i ∈ Finset.range (N + 1), (1 : ℝ) / (x i : ℝ) ^ 2) - (1 / 2 : ℝ) / (m : ℝ) ^ 2 := by
        have h1 : ∑ i ∈ Finset.range N, (1 : ℝ) / ((x i : ℝ) * (x (i + 1) : ℝ)) ≤
            (1 / 2 : ℝ) * (∑ i ∈ Finset.range N, (1 : ℝ) / (x i : ℝ) ^ 2 +
              ∑ i ∈ Finset.range N, (1 : ℝ) / (x (i + 1) : ℝ) ^ 2) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ => ham i
        have hshift : ∑ i ∈ Finset.range N, (1 : ℝ) / (x (i + 1) : ℝ) ^ 2 =
            (∑ i ∈ Finset.range (N + 1), (1 : ℝ) / (x i : ℝ) ^ 2) - (1 : ℝ) / (x 0 : ℝ) ^ 2 := by
          rw [Finset.sum_range_succ']; ring
        have hsubN : ∑ i ∈ Finset.range N, (1 : ℝ) / (x i : ℝ) ^ 2 ≤
            ∑ i ∈ Finset.range (N + 1), (1 : ℝ) / (x i : ℝ) ^ 2 := by
          rw [Finset.sum_range_succ]; linarith [show (0 : ℝ) ≤ (1 : ℝ) / (x N : ℝ) ^ 2 by positivity]
        have hx0 : x 0 = m := rfl
        rw [hshift, hx0] at h1
        have h12 : (1 / 2 : ℝ) * ((1 : ℝ) / (m : ℝ) ^ 2) = (1 / 2 : ℝ) / (m : ℝ) ^ 2 := by ring
        linarith
      -- Bound `∑_{i < N + 1} 1 / (x i)^2` by telescoping over `m + 2k`
      set Kmax := (Finset.range (N + 1)).sup (fun i => (x i - m) / 2)
      have hmap_sub : (Finset.range (N + 1)).image (fun i => (x i - m) / 2) ⊆
          Finset.range (Kmax + 1) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (x i - m) / 2) hi))
      have hinj_k : Set.InjOn (fun i => (x i - m) / 2) (Finset.range (N + 1) : Set ℕ) := by
        intro i _ j _ heq
        dsimp only at heq
        have hi_ge : m ≤ x i := hmin i
        have hj_ge : m ≤ x j := hmin j
        have hi_odd := hx_odd i
        have hj_odd := hx_odd j
        have hxeq : x i = x j := by omega
        exact hx_inj hxeq
      have hsq_sum_eq : ∑ i ∈ Finset.range (N + 1), (1 : ℝ) / (x i : ℝ) ^ 2 =
          ∑ k ∈ (Finset.range (N + 1)).image (fun i => (x i - m) / 2),
            (1 : ℝ) / ((m + 2 * k : ℕ) : ℝ) ^ 2 := by
        rw [Finset.sum_image hinj_k]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi_ge : m ≤ x i := hmin i
        have hi_odd := hx_odd i
        have hx_eq : m + 2 * ((x i - m) / 2) = x i := by omega
        rw [hx_eq]
      have hsq_le_tele : ∑ k ∈ Finset.range (Kmax + 1), (1 : ℝ) / ((m + 2 * k : ℕ) : ℝ) ^ 2 ≤
          1 / (2 * ((m : ℝ) - 1)) := by
        have hterm_k : ∀ k : ℕ, (1 : ℝ) / ((m + 2 * k : ℕ) : ℝ) ^ 2 ≤
            (1 / 2 : ℝ) * ((1 : ℝ) / ((m + 2 * k : ℕ) - 1 : ℝ) -
              (1 : ℝ) / ((m + 2 * k : ℕ) + 1 : ℝ)) := by
          intro k
          have hm1 : (1 : ℝ) < ((m + 2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < m + 2 * k)
          have hpos1 : (0 : ℝ) < ((m + 2 * k : ℕ) : ℝ) - 1 := by linarith
          have hpos2 : (0 : ℝ) < ((m + 2 * k : ℕ) : ℝ) + 1 := by linarith
          have hsub : (1 / 2 : ℝ) * ((1 : ℝ) / (((m + 2 * k : ℕ) : ℝ) - 1) -
                (1 : ℝ) / (((m + 2 * k : ℕ) : ℝ) + 1)) =
              1 / ((((m + 2 * k : ℕ) : ℝ) - 1) * (((m + 2 * k : ℕ) : ℝ) + 1)) := by
            field_simp [hpos1.ne', hpos2.ne']; ring
          rw [hsub]
          refine one_div_le_one_div_of_le (by positivity) ?_
          nlinarith
        have htele : ∑ k ∈ Finset.range (Kmax + 1),
            ((1 : ℝ) / (((m + 2 * k : ℕ) : ℝ) - 1) - (1 : ℝ) / (((m + 2 * k : ℕ) : ℝ) + 1)) =
            (1 : ℝ) / ((m : ℝ) - 1) - (1 : ℝ) / (((m + 2 * (Kmax + 1) : ℕ) : ℝ) - 1) := by
          have hcongr : ∀ k ∈ Finset.range (Kmax + 1),
              (1 : ℝ) / (((m + 2 * k : ℕ) : ℝ) - 1) - (1 : ℝ) / (((m + 2 * k : ℕ) : ℝ) + 1) =
              (1 : ℝ) / (((m + 2 * k : ℕ) : ℝ) - 1) -
                (1 : ℝ) / (((m + 2 * (k + 1) : ℕ) : ℝ) - 1) := by
            intro k _; congr 2; push_cast; ring
          rw [Finset.sum_congr rfl hcongr]
          simpa using sum_range_sub_succ_31b (fun k => (1 : ℝ) / (((m + 2 * k : ℕ) : ℝ) - 1)) (Kmax + 1)
        calc ∑ k ∈ Finset.range (Kmax + 1), (1 : ℝ) / ((m + 2 * k : ℕ) : ℝ) ^ 2
            ≤ ∑ k ∈ Finset.range (Kmax + 1), (1 / 2 : ℝ) *
                ((1 : ℝ) / (((m + 2 * k : ℕ) : ℝ) - 1) - (1 : ℝ) / (((m + 2 * k : ℕ) : ℝ) + 1)) :=
              Finset.sum_le_sum fun k _ => hterm_k k
          _ = (1 / 2 : ℝ) * ((1 : ℝ) / ((m : ℝ) - 1) -
                (1 : ℝ) / (((m + 2 * (Kmax + 1) : ℕ) : ℝ) - 1)) := by
              rw [← Finset.mul_sum, htele]
          _ ≤ 1 / (2 * ((m : ℝ) - 1)) := by
              have hpos_last : (0 : ℝ) ≤ (1 : ℝ) / (((m + 2 * (Kmax + 1) : ℕ) : ℝ) - 1) := by
                have : (1 : ℝ) < ((m + 2 * (Kmax + 1) : ℕ) : ℝ) := by
                  exact_mod_cast (by omega : 1 < m + 2 * (Kmax + 1))
                positivity
              have heq : (1 / 2 : ℝ) * ((1 : ℝ) / ((m : ℝ) - 1)) = 1 / (2 * ((m : ℝ) - 1)) := by
                have hm1 : (m : ℝ) - 1 ≠ 0 := by
                  have : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
                  linarith
                field_simp [hm1]
              linarith
      have hsq_bound : ∑ i ∈ Finset.range (N + 1), (1 : ℝ) / (x i : ℝ) ^ 2 ≤
          1 / (2 * ((m : ℝ) - 1)) := by
        rw [hsq_sum_eq]
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hmap_sub (fun _ _ _ => by positivity))
          hsq_le_tele
      have hhalf : (1 / 2 : ℝ) / (m : ℝ) ^ 2 = 1 / (2 * (m : ℝ) ^ 2) := by ring
      linarith
    have hdiff_lt : 3 - signedHarmonicF m < (m : ℝ) / (2 * ((m : ℝ) - 1)) := by
      have hstrict : ∑' i : ℕ, (1 : ℝ) / ((x i : ℝ) * (x (i + 1) : ℝ)) < 1 / (2 * ((m : ℝ) - 1)) := by
        have hpos_m2 : (0 : ℝ) < 1 / (2 * (m : ℝ) ^ 2) := by positivity
        linarith
      rw [hF_eq]
      have hmul := mul_lt_mul_of_pos_left hstrict hmR_pos
      have heq : (m : ℝ) * (1 / (2 * ((m : ℝ) - 1))) = (m : ℝ) / (2 * ((m : ℝ) - 1)) := by ring
      linarith
    have hF_gt73 : 7 / 3 < signedHarmonicF m := by
      have hm5R : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
      have hfrac : (m : ℝ) / (2 * ((m : ℝ) - 1)) < 2 / 3 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    -- Uniform Pillar 3 tail bound `3 - signedHarmonicF m ≤ 4 * ρ^(log₂ m + 1) / (1 - ρ)`
    have hF_tail : 3 - signedHarmonicF m ≤
        4 * shortcutRho ^ (Nat.log 2 m + 1) / (1 - shortcutRho) := by
      have h1 : (m : ℝ) * ∑' i : ℕ, (1 : ℝ) / ((x i : ℝ) * (x (i + 1) : ℝ)) ≤
          ∑' i : ℕ, (1 : ℝ) / (x (i + 1) : ℝ) := by
        rw [← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun i => ?_) (hsum_prod.mul_left _) hsum_inv_succ
        have hm_le : (m : ℝ) ≤ (x i : ℝ) := by exact_mod_cast hmin i
        have hxR : (0 : ℝ) < (x i : ℝ) := by exact_mod_cast hx_pos i
        have hyR : (0 : ℝ) < (x (i + 1) : ℝ) := by exact_mod_cast hx_pos (i + 1)
        have heq : (m : ℝ) * ((1 : ℝ) / ((x i : ℝ) * (x (i + 1) : ℝ))) =
            ((m : ℝ) / (x i : ℝ)) * ((1 : ℝ) / (x (i + 1) : ℝ)) := by ring
        rw [heq]
        have hrat : (m : ℝ) / (x i : ℝ) ≤ 1 := (div_le_one hxR).mpr hm_le
        nlinarith [show (0 : ℝ) ≤ (1 : ℝ) / (x (i + 1) : ℝ) by positivity]
      have h2 : ∑' i : ℕ, (1 : ℝ) / (x (i + 1) : ℝ) ≤
          ∑' k : ℕ, (if 2 ^ Nat.log 2 m ≤ shortcutIter k m then (1 : ℝ) / (shortcutIter k m : ℝ) else 0) := by
        have hsum_full := (divergent_shortcut_reciprocal_tail_bound hm hdiv).2.1
        have hsum_if : Summable (fun k : ℕ =>
            if 2 ^ Nat.log 2 m ≤ shortcutIter k m then (1 : ℝ) / (shortcutIter k m : ℝ) else 0) :=
          Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
            (fun k => by split_ifs <;> [exact le_refl _; positivity]) hsum_full
        have hcomp : ∀ i : ℕ, (1 : ℝ) / (x (i + 1) : ℝ) =
            (if 2 ^ Nat.log 2 m ≤ shortcutIter (syrValSum m (i + 1)) m then
              (1 : ℝ) / (shortcutIter (syrValSum m (i + 1)) m : ℝ) else 0) := by
          intro i
          rw [shortcutIter_syrValSum_eq_syrOdd hm (i + 1)]
          have hpow : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
          have hge : 2 ^ Nat.log 2 m ≤ syrOdd m (i + 1) := le_trans hpow (hmin (i + 1))
          simp [hge, x]
        have hfin_le : ∀ F : Finset ℕ,
            ∑ i ∈ F, (1 : ℝ) / (x (i + 1) : ℝ) ≤
              ∑' k : ℕ, (if 2 ^ Nat.log 2 m ≤ shortcutIter k m then (1 : ℝ) / (shortcutIter k m : ℝ) else 0) := by
          intro F
          have hinj_f : Function.Injective (fun i : ℕ => syrValSum m (i + 1)) :=
            (syrValSum_strictMono_31b hm).injective.comp Nat.succ_injective
          have hsum_img : ∑ i ∈ F, (1 : ℝ) / (x (i + 1) : ℝ) =
              ∑ k ∈ F.image (fun i => syrValSum m (i + 1)),
                (if 2 ^ Nat.log 2 m ≤ shortcutIter k m then (1 : ℝ) / (shortcutIter k m : ℝ) else 0) := by
            rw [Finset.sum_image (fun a _ b _ h => hinj_f h)]
            exact Finset.sum_congr rfl fun i _ => hcomp i
          rw [hsum_img]
          exact hsum_if.sum_le_tsum _ (fun k _ => by split_ifs <;> positivity)
        exact Real.tsum_le_of_sum_le (fun _ => by positivity) hfin_le
      have h3 := (divergent_shortcut_reciprocal_tail_bound hm hdiv).2.2 (Nat.log 2 m)
      rw [hF_eq]; linarith
    -- Strictly `> 50%` reciprocal-height mass at `x_i ≡ 3 (mod 4)`
    have hmass : (1 / 2 : ℝ) * (∑' i : ℕ, (1 : ℝ) / (x i : ℝ)) <
        ∑' i : ℕ, (if x i % 4 = 3 then (1 : ℝ) / (x i : ℝ) else 0) := by
      have hsum_mod3 : Summable (fun i : ℕ => if x i % 4 = 3 then (1 : ℝ) / (x i : ℝ) else 0) :=
        Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun _ => by split_ifs <;> [exact le_refl _; positivity]) hsum_inv
      have hsum_ge3 : Summable (fun i : ℕ => if 3 ≤ a i then ((2 : ℝ) ^ a i - 4) / (x i : ℝ) else 0) := by
        refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hsum_2a
        · split_ifs with h
          · have h23 : (8 : ℝ) ≤ (2 : ℝ) ^ a i := by
              have : 8 ≤ 2 ^ a i := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) h)
              exact_mod_cast this
            have hxR : (0 : ℝ) < (x i : ℝ) := by exact_mod_cast hx_pos i
            exact div_nonneg (by linarith) hxR.le
          · exact le_refl 0
        · split_ifs with h
          · exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          · positivity
      have ha1_iff : ∀ i : ℕ, a i = 1 ↔ x i % 4 = 3 := by
        intro i
        have hsp := hstep i
        have ho_next := hx_odd (i + 1)
        have ho := hx_odd i
        constructor
        · intro ha1; rw [ha1] at hsp; omega
        · intro h3
          have h1 : (3 * x i + 1) % 4 = 2 := by omega
          by_contra hne
          have ha_pos : 1 ≤ a i := by
            by_contra h0
            have ha0 : a i = 0 := by omega
            rw [ha0] at hsp; omega
          have ha2 : 2 ≤ a i := by omega
          obtain ⟨d, hd⟩ : ∃ d, a i = d + 2 := ⟨a i - 2, by omega⟩
          rw [hd, pow_add, show 2 ^ 2 = 4 by decide] at hsp
          have h4 : (2 ^ d * 4 * x (i + 1)) % 4 = 0 := by
            rw [show 2 ^ d * 4 * x (i + 1) = 4 * (2 ^ d * x (i + 1)) by ring]
            exact Nat.mul_mod_right 4 _
          omega
      have hpt : ∀ i : ℕ,
          2 * (if x i % 4 = 3 then (1 : ℝ) / (x i : ℝ) else 0) - (1 : ℝ) / (x i : ℝ) =
            ((3 : ℝ) - (2 : ℝ) ^ a i) / (x i : ℝ) +
              (if 3 ≤ a i then ((2 : ℝ) ^ a i - 4) / (x i : ℝ) else 0) := by
        intro i
        have ha_pos : 1 ≤ a i := by
          have hsp := hstep i; have ho := hx_odd i; have ho1 := hx_odd (i + 1)
          by_contra h0
          have ha0 : a i = 0 := by omega
          rw [ha0, pow_zero, one_mul] at hsp
          omega
        by_cases h1 : a i = 1
        · have hm3 : x i % 4 = 3 := (ha1_iff i).mp h1
          rw [h1]
          have hnot3 : ¬ (3 ≤ 1) := by decide
          simp only [hm3, hnot3, ↓reduceIte, pow_one, add_zero]
          ring
        · have hm3 : ¬ (x i % 4 = 3) := fun h => h1 ((ha1_iff i).mpr h)
          by_cases h2 : a i = 2
          · rw [h2]
            have hnot3 : ¬ (3 ≤ 2) := by decide
            simp only [hm3, hnot3, ↓reduceIte, add_zero]
            norm_num; ring
          · have hge3 : 3 ≤ a i := by omega
            simp only [hm3, ↓reduceIte, hge3]
            ring
      have hsum_eq : 2 * (∑' i : ℕ, if x i % 4 = 3 then (1 : ℝ) / (x i : ℝ) else 0) -
            (∑' i : ℕ, (1 : ℝ) / (x i : ℝ)) =
          (∑' i : ℕ, ((3 : ℝ) - (2 : ℝ) ^ a i) / (x i : ℝ)) +
            (∑' i : ℕ, if 3 ≤ a i then ((2 : ℝ) ^ a i - 4) / (x i : ℝ) else 0) := by
        rw [← tsum_mul_left, ← (hsum_mod3.mul_left 2).tsum_sub hsum_inv,
            ← hsum_g.tsum_add hsum_ge3]
        congr 1; funext i; exact hpt i
      have hge3_nn : 0 ≤ ∑' i : ℕ, if 3 ≤ a i then ((2 : ℝ) ^ a i - 4) / (x i : ℝ) else 0 := by
        refine tsum_nonneg fun i => ?_
        split_ifs with h
        · have h23 : (8 : ℝ) ≤ (2 : ℝ) ^ a i := by
            have : 8 ≤ 2 ^ a i := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) h)
            exact_mod_cast this
          exact div_nonneg (by linarith) (by positivity)
        · exact le_refl 0
      have hg_pos : 0 < ∑' i : ℕ, ((3 : ℝ) - (2 : ℝ) ^ a i) / (x i : ℝ) := by
        have hFm : signedHarmonicF m = (m : ℝ) * ∑' i : ℕ, ((3 : ℝ) - (2 : ℝ) ^ a i) / (x i : ℝ) := rfl
        nlinarith
      linarith
    exact ⟨hF_eq, hF_gt73, hF_lt3, hdiff_lt, hF_tail, hmass⟩
  -- Part 2: `3n - 1`
  have hpart2 : ∀ m : ℕ, m % 2 = 1 →
      Tendsto (fun i : ℕ => syrMinusIter i m) atTop atTop →
      Summable (fun i : ℕ => (1 : ℝ) / (syrMinusIter i m : ℝ)) →
      3 < signedHarmonicFMinus m := by
    intro m hm ht hsum_inv
    set y : ℕ → ℕ := fun i => syrMinusIter i m
    set a : ℕ → ℕ := fun i => syrMinusVal (y i)
    have hy_step_spec : ∀ i : ℕ, 2 ^ a i * y (i + 1) = 3 * y i - 1 ∧ y i % 2 = 1 := by
      have hodd : ∀ i : ℕ, y i % 2 = 1 := by
        intro i
        induction i with
        | zero => exact hm
        | succ i ih =>
          have hs : y (i + 1) = syrMinus (y i) := by
            have hadd : ∀ u v z : ℕ, syrMinusIter (u + v) z = syrMinusIter v (syrMinusIter u z) := by
              intro u; induction u with
              | zero => intro v z; simp [syrMinusIter]
              | succ u ihu => intro v z; rw [Nat.succ_add]; exact ihu v (syrMinus z)
            dsimp only [y]; simpa [syrMinusIter] using hadd i 1 m
          rw [hs]
          exact (twoVal_spec_31b (by omega : 0 < 3 * y i - 1)).2
      intro i
      have hs : y (i + 1) = syrMinus (y i) := by
        have hadd : ∀ u v z : ℕ, syrMinusIter (u + v) z = syrMinusIter v (syrMinusIter u z) := by
          intro u; induction u with
          | zero => intro v z; simp [syrMinusIter]
          | succ u ihu => intro v z; rw [Nat.succ_add]; exact ihu v (syrMinus z)
        dsimp only [y]; simpa [syrMinusIter] using hadd i 1 m
      rw [hs]
      have ho := hodd i
      exact ⟨(twoVal_spec_31b (by omega : 0 < 3 * y i - 1)).1, ho⟩
    have hy_pos : ∀ i : ℕ, 0 < y i := fun i => by have := (hy_step_spec i).2; omega
    have hsum_inv_succ : Summable (fun i : ℕ => (1 : ℝ) / (y (i + 1) : ℝ)) :=
      hsum_inv.comp_injective Nat.succ_injective
    have hsum_prod : Summable (fun i : ℕ => (1 : ℝ) / ((y i : ℝ) * (y (i + 1) : ℝ))) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_) hsum_inv
      have h1 : (1 : ℝ) ≤ (y (i + 1) : ℝ) := by exact_mod_cast hy_pos (i + 1)
      have hyR : (0 : ℝ) < (y i : ℝ) := by exact_mod_cast hy_pos i
      exact one_div_le_one_div_of_le hyR (by nlinarith)
    have hsum_2a : Summable (fun i : ℕ => (2 : ℝ) ^ a i / (y i : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_) (hsum_inv_succ.mul_left 3)
      have h1 : 2 ^ a i * y (i + 1) ≤ 3 * y i := by have := (hy_step_spec i).1; omega
      have h1R : (2 : ℝ) ^ a i * (y (i + 1) : ℝ) ≤ 3 * (y i : ℝ) := by exact_mod_cast h1
      have hyR : (0 : ℝ) < (y i : ℝ) := by exact_mod_cast hy_pos i
      have hy1R : (0 : ℝ) < (y (i + 1) : ℝ) := by exact_mod_cast hy_pos (i + 1)
      rw [div_le_iff₀ hyR]
      have : 3 * (1 / (y (i + 1) : ℝ)) * (y i : ℝ) = (3 * (y i : ℝ)) / (y (i + 1) : ℝ) := by ring
      rw [this, le_div_iff₀ hy1R]; exact h1R
    have hsum_g : Summable (fun i : ℕ => ((3 : ℝ) - (2 : ℝ) ^ a i) / (y i : ℝ)) := by
      have hsub : (fun i : ℕ => ((3 : ℝ) - (2 : ℝ) ^ a i) / (y i : ℝ)) =
          fun i => 3 * ((1 : ℝ) / (y i : ℝ)) - (2 : ℝ) ^ a i / (y i : ℝ) := by
        funext i; ring
      rw [hsub]; exact (hsum_inv.mul_left 3).sub hsum_2a
    have htsum_eq : ∑' i : ℕ, ((3 : ℝ) - (2 : ℝ) ^ a i) / (y i : ℝ) =
        3 / (m : ℝ) + ∑' i : ℕ, (1 : ℝ) / ((y i : ℝ) * (y (i + 1) : ℝ)) := by
      have ht1 := hsum_g.hasSum.tendsto_sum_nat
      have hpart_eq : ∀ N : ℕ,
          ∑ i ∈ Finset.range N, ((3 : ℝ) - (2 : ℝ) ^ a i) / (y i : ℝ) =
            3 / (m : ℝ) - 3 * ((1 : ℝ) / (y N : ℝ)) +
              ∑ i ∈ Finset.range N, (1 : ℝ) / ((y i : ℝ) * (y (i + 1) : ℝ)) := by
        intro N
        have hrew : ∀ i ∈ Finset.range N, ((3 : ℝ) - (2 : ℝ) ^ a i) / (y i : ℝ) =
            3 * ((1 : ℝ) / (y i : ℝ) - (1 : ℝ) / (y (i + 1) : ℝ)) +
              (1 : ℝ) / ((y i : ℝ) * (y (i + 1) : ℝ)) := fun i _ =>
          signed_step_id_3nm1 (hy_pos i) (hy_pos (i + 1)) (hy_step_spec i).1
        rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.mul_sum,
            sum_range_sub_succ_31b (fun i => (1 : ℝ) / (y i : ℝ)) N]
        have hy0 : y 0 = m := rfl
        rw [hy0]; ring
      have ht_inv0 := tendsto_inv_nat_zero_of_atTop ht
      have ht2 : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, ((3 : ℝ) - (2 : ℝ) ^ a i) / (y i : ℝ))
          atTop (nhds (3 / (m : ℝ) + ∑' i : ℕ, (1 : ℝ) / ((y i : ℝ) * (y (i + 1) : ℝ)))) := by
        simpa [hpart_eq] using
          ((tendsto_const_nhds.sub (ht_inv0.const_mul 3)).add hsum_prod.hasSum.tendsto_sum_nat)
      exact tendsto_nhds_unique ht1 ht2
    have hprod_pos : 0 < ∑' i : ℕ, (1 : ℝ) / ((y i : ℝ) * (y (i + 1) : ℝ)) := by
      have h0 : 0 < (1 : ℝ) / ((y 0 : ℝ) * (y 1 : ℝ)) := by
        have h1 : (0 : ℝ) < (y 0 : ℝ) := by exact_mod_cast hy_pos 0
        have h2 : (0 : ℝ) < (y 1 : ℝ) := by exact_mod_cast hy_pos 1
        positivity
      exact lt_of_lt_of_le h0 (hsum_prod.le_tsum 0 (fun _ _ => by positivity))
    have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    unfold signedHarmonicFMinus
    change (m : ℝ) * ∑' i : ℕ, ((3 : ℝ) - (2 : ℝ) ^ a i) / (y i : ℝ) > 3
    rw [htsum_eq, mul_add, mul_div_cancel₀ _ hmR_pos.ne']
    nlinarith
  -- Part 3: `5n + 1`
  have hpart3 : ∀ m : ℕ, m % 2 = 1 →
      Tendsto (fun i : ℕ => syr5Iter i m) atTop atTop →
      Summable (fun i : ℕ => (1 : ℝ) / (syr5Iter i m : ℝ)) →
      signedHarmonicF5 m < 5 / 3 := by
    intro m hm ht hsum_inv
    set z : ℕ → ℕ := fun i => syr5Iter i m
    set a : ℕ → ℕ := fun i => syr5Val (z i)
    have hz_step_spec : ∀ i : ℕ, 2 ^ a i * z (i + 1) = 5 * z i + 1 ∧ z i % 2 = 1 ∧ 1 ≤ a i := by
      have hadd : ∀ u v w : ℕ, syr5Iter (u + v) w = syr5Iter v (syr5Iter u w) := by
        intro u; induction u with
        | zero => intro v w; simp [syr5Iter, syrCIter]
        | succ u ihu => intro v w; rw [Nat.succ_add]; exact ihu v (syr5 w)
      have hodd : ∀ i : ℕ, z i % 2 = 1 := by
        intro i
        induction i with
        | zero => exact hm
        | succ i ih =>
          have hs : z (i + 1) = syr5 (z i) := by
            dsimp only [z]; simpa [syr5Iter, syrCIter] using hadd i 1 m
          rw [hs]; exact (twoVal_spec_31b (Nat.succ_pos (5 * z i))).2
      intro i
      have hs : z (i + 1) = syr5 (z i) := by
        dsimp only [z]; simpa [syr5Iter, syrCIter] using hadd i 1 m
      have ho := hodd i
      have hsp := twoVal_spec_31b (Nat.succ_pos (5 * z i))
      have ha1 : 1 ≤ a i := by
        have hev : (5 * z i + 1) % 2 = 0 := by omega
        obtain ⟨q, hq⟩ : ∃ q, 5 * z i + 1 = 2 * q := ⟨(5 * z i + 1) / 2, by omega⟩
        change 1 ≤ twoVal (5 * z i + 1)
        rw [hq, twoVal_two_mul_31b (by omega)]; omega
      rw [hs]; exact ⟨hsp.1, ho, ha1⟩
    have hz_pos : ∀ i : ℕ, 0 < z i := fun i => by have := (hz_step_spec i).2.1; omega
    have hsum_inv_succ : Summable (fun i : ℕ => (1 : ℝ) / (z (i + 1) : ℝ)) :=
      hsum_inv.comp_injective Nat.succ_injective
    have hsum_prod : Summable (fun i : ℕ => (1 : ℝ) / ((z i : ℝ) * (z (i + 1) : ℝ))) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_) hsum_inv
      have h1 : (1 : ℝ) ≤ (z (i + 1) : ℝ) := by exact_mod_cast hz_pos (i + 1)
      have hzR : (0 : ℝ) < (z i : ℝ) := by exact_mod_cast hz_pos i
      exact one_div_le_one_div_of_le hzR (by nlinarith)
    have hsum_2a : Summable (fun i : ℕ => (2 : ℝ) ^ a i / (z i : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_) (hsum_inv_succ.mul_left 6)
      have h1 : 2 ^ a i * z (i + 1) ≤ 6 * z i := by
        have := (hz_step_spec i).1; have := hz_pos i; omega
      have h1R : (2 : ℝ) ^ a i * (z (i + 1) : ℝ) ≤ 6 * (z i : ℝ) := by exact_mod_cast h1
      have hzR : (0 : ℝ) < (z i : ℝ) := by exact_mod_cast hz_pos i
      have hz1R : (0 : ℝ) < (z (i + 1) : ℝ) := by exact_mod_cast hz_pos (i + 1)
      rw [div_le_iff₀ hzR]
      have : 6 * (1 / (z (i + 1) : ℝ)) * (z i : ℝ) = (6 * (z i : ℝ)) / (z (i + 1) : ℝ) := by ring
      rw [this, le_div_iff₀ hz1R]; exact h1R
    have hsum_g : Summable (fun i : ℕ => 3 * (((3 : ℝ) - (2 : ℝ) ^ a i) / (z i : ℝ))) := by
      have hsub : (fun i : ℕ => 3 * (((3 : ℝ) - (2 : ℝ) ^ a i) / (z i : ℝ))) =
          fun i => 9 * ((1 : ℝ) / (z i : ℝ)) - 3 * ((2 : ℝ) ^ a i / (z i : ℝ)) := by
        funext i; ring
      rw [hsub]; exact (hsum_inv.mul_left 9).sub (hsum_2a.mul_left 3)
    have hsum_extra : Summable (fun i : ℕ => 2 * (((2 : ℝ) ^ a i - 2) / (z i : ℝ))) := by
      have hsub : (fun i : ℕ => 2 * (((2 : ℝ) ^ a i - 2) / (z i : ℝ))) =
          fun i => 2 * ((2 : ℝ) ^ a i / (z i : ℝ)) - 4 * ((1 : ℝ) / (z i : ℝ)) := by
        funext i; ring
      rw [hsub]; exact (hsum_2a.mul_left 2).sub (hsum_inv.mul_left 4)
    have htsum_eq : ∑' i : ℕ, 3 * (((3 : ℝ) - (2 : ℝ) ^ a i) / (z i : ℝ)) =
        5 / (m : ℝ) - (∑' i : ℕ, 2 * (((2 : ℝ) ^ a i - 2) / (z i : ℝ))) -
          (∑' i : ℕ, (1 : ℝ) / ((z i : ℝ) * (z (i + 1) : ℝ))) := by
      have ht1 := hsum_g.hasSum.tendsto_sum_nat
      have hpart_eq : ∀ N : ℕ,
          ∑ i ∈ Finset.range N, 3 * (((3 : ℝ) - (2 : ℝ) ^ a i) / (z i : ℝ)) =
            5 / (m : ℝ) - 5 * ((1 : ℝ) / (z N : ℝ)) -
              (∑ i ∈ Finset.range N, 2 * (((2 : ℝ) ^ a i - 2) / (z i : ℝ))) -
              (∑ i ∈ Finset.range N, (1 : ℝ) / ((z i : ℝ) * (z (i + 1) : ℝ))) := by
        intro N
        have hrew : ∀ i ∈ Finset.range N, 3 * (((3 : ℝ) - (2 : ℝ) ^ a i) / (z i : ℝ)) =
            5 * ((1 : ℝ) / (z i : ℝ) - (1 : ℝ) / (z (i + 1) : ℝ)) -
              2 * (((2 : ℝ) ^ a i - 2) / (z i : ℝ)) -
              (1 : ℝ) / ((z i : ℝ) * (z (i + 1) : ℝ)) := fun i _ =>
          signed_step_id_5n1 (hz_pos i) (hz_pos (i + 1)) (hz_step_spec i).1
        rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, sum_range_sub_succ_31b (fun i => (1 : ℝ) / (z i : ℝ)) N]
        have hz0 : z 0 = m := rfl
        rw [hz0]; ring
      have ht_inv0 := tendsto_inv_nat_zero_of_atTop ht
      have ht2 : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, 3 * (((3 : ℝ) - (2 : ℝ) ^ a i) / (z i : ℝ)))
          atTop (nhds (5 / (m : ℝ) - (∑' i : ℕ, 2 * (((2 : ℝ) ^ a i - 2) / (z i : ℝ))) -
            (∑' i : ℕ, (1 : ℝ) / ((z i : ℝ) * (z (i + 1) : ℝ))))) := by
        simpa [hpart_eq] using
          (((tendsto_const_nhds.sub (ht_inv0.const_mul 5)).sub hsum_extra.hasSum.tendsto_sum_nat).sub
            hsum_prod.hasSum.tendsto_sum_nat)
      exact tendsto_nhds_unique ht1 ht2
    have hextra_nn : 0 ≤ ∑' i : ℕ, 2 * (((2 : ℝ) ^ a i - 2) / (z i : ℝ)) := by
      refine tsum_nonneg fun i => ?_
      have ha1 := (hz_step_spec i).2.2
      have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ a i := by
        have : 2 ≤ 2 ^ a i := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha1)
        exact_mod_cast this
      exact mul_nonneg (by norm_num) (div_nonneg (by linarith) (by positivity))
    have hprod_pos : 0 < ∑' i : ℕ, (1 : ℝ) / ((z i : ℝ) * (z (i + 1) : ℝ)) := by
      have h0 : 0 < (1 : ℝ) / ((z 0 : ℝ) * (z 1 : ℝ)) := by
        have h1 : (0 : ℝ) < (z 0 : ℝ) := by exact_mod_cast hz_pos 0
        have h2 : (0 : ℝ) < (z 1 : ℝ) := by exact_mod_cast hz_pos 1
        positivity
      exact lt_of_lt_of_le h0 (hsum_prod.le_tsum 0 (fun _ _ => by positivity))
    have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h3F : 3 * signedHarmonicF5 m =
        (m : ℝ) * ∑' i : ℕ, 3 * (((3 : ℝ) - (2 : ℝ) ^ a i) / (z i : ℝ)) := by
      unfold signedHarmonicF5
      rw [tsum_mul_left]
      ring
    rw [htsum_eq, mul_sub, mul_sub, mul_div_cancel₀ _ hmR_pos.ne'] at h3F
    nlinarith
  exact ⟨hpart1, ⟨fun _ _ _ => signed_step_id_3nm1, hpart2⟩, ⟨fun _ _ _ => signed_step_id_5n1, hpart3⟩⟩

/-- **Theorem D Lemma 1:** `∑_{x=1}^{2^N} w_N(x) = 11^N` (via the shortcut parity bijection mod `2^N`). -/
theorem weighted_parity_sum_eq_eleven_pow (N : ℕ) :
    ∑ x ∈ Finset.Icc 1 (2 ^ N), w_N N x = 11 ^ N := by
  -- Shift `Icc 1 (2^N)` to `range (2^N)` via `x ↦ x % 2^N`, since `w_N N (2^N) = w_N N 0`!
  have hmod_w : ∀ x y : ℕ, x % 2 ^ N = y % 2 ^ N → w_N N x = w_N N y := by
    intro x y hmod
    unfold w_N r_N
    rw [(shortcut_mod_congr N x y hmod).2]
  have hshift : ∑ x ∈ Finset.Icc 1 (2 ^ N), w_N N x = ∑ x ∈ Finset.range (2 ^ N), w_N N x := by
    refine Finset.sum_bij (fun x _ => x % 2 ^ N) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_range.mpr (Nat.mod_lt x (by positivity))
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_Icc] at hx₁ hx₂
      by_cases h1 : x₁ = 2 ^ N
      · subst h1
        rw [Nat.mod_self] at heq
        by_cases h2 : x₂ = 2 ^ N
        · exact h2.symm
        · rw [Nat.mod_eq_of_lt (by omega)] at heq; omega
      · by_cases h2 : x₂ = 2 ^ N
        · subst h2; rw [Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
        · rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
    · intro y hy
      simp only [Finset.mem_range] at hy
      by_cases hy0 : y = 0
      · subst hy0
        exact ⟨2 ^ N, Finset.mem_Icc.mpr ⟨Nat.one_le_two_pow, le_refl _⟩, Nat.mod_self _⟩
      · exact ⟨y, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.mod_eq_of_lt hy⟩
    · intro x _; exact hmod_w x (x % 2 ^ N) (Nat.mod_mod _ _).symm
  rw [hshift]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.range (2 ^ N))
    (t := Finset.range (N + 1)) (g := r_N N) (f := w_N N)
    (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (shortcutOddCount_le N x)))
  rw [← hfib]
  have hsum_j : ∑ j ∈ Finset.range (N + 1),
      ∑ x ∈ (Finset.range (2 ^ N)).filter (fun x => r_N N x = j), w_N N x =
      ∑ j ∈ Finset.range (N + 1), 7 ^ j * 4 ^ (N - j) * Nat.choose N j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ N := by simp only [Finset.mem_range] at hj; omega
    have hconst : ∀ x ∈ (Finset.range (2 ^ N)).filter (fun x => r_N N x = j),
        w_N N x = 7 ^ j * 4 ^ (N - j) := by
      intro x hx
      simp only [Finset.mem_filter] at hx
      unfold w_N; rw [hx.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    unfold r_N
    rw [card_range_shortcutOddCount_eq N j hj_le, mul_comm]
  rw [hsum_j]
  have hbin := add_pow (7 : ℕ) (4 : ℕ) N
  simpa using hbin.symm

/-- **Theorem D Lemma 2:** Exact recursive upper bound `Z_N (N + 1) ≤ 4 * Z_N N + 3 * B_N N + 7 * (11 / 2)^N`. -/
theorem weighted_parity_Z_step (N : ℕ) :
    Z_N (N + 1) ≤ 4 * Z_N N + 3 * B_N N + 7 * (11 / 2 : ℝ) ^ N := by
  unfold Z_N B_N
  have hsplit : Finset.Icc 1 (2 ^ (N + 1)) =
      Finset.Icc 1 (2 ^ N) ∪ (Finset.Icc 1 (2 ^ N)).image (fun x => x + 2 ^ N) := by
    ext y
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hy
      by_cases hle : y ≤ 2 ^ N
      · left; exact ⟨hy.1, hle⟩
      · right
        refine ⟨y - 2 ^ N, ⟨by omega, ?_⟩, by omega⟩
        rw [pow_succ'] at hy; omega
    · rintro (⟨h1, h2⟩ | ⟨x, ⟨h1, h2⟩, rfl⟩)
      · rw [pow_succ']; omega
      · rw [pow_succ']; omega
  have hdisj : Disjoint (Finset.Icc 1 (2 ^ N)) ((Finset.Icc 1 (2 ^ N)).image (fun x => x + 2 ^ N)) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_Icc, Finset.mem_image] at hy1 hy2
    rcases hy2 with ⟨x, ⟨hx1, _⟩, rfl⟩
    omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => by omega)]
  -- Lower half: exact identity `4 * Z_N N + 3 * B_N N`
  have hlow : ∑ x ∈ Finset.Icc 1 (2 ^ N), (w_N (N + 1) x : ℝ) / (x : ℝ) =
      4 * (∑ x ∈ Finset.Icc 1 (2 ^ N), (w_N N x : ℝ) / (x : ℝ)) +
      3 * (∑ x ∈ (Finset.Icc 1 (2 ^ N)).filter (fun x => shortcutIter N x % 2 = 1),
        (w_N N x : ℝ) / (x : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (2 ^ N))
          (fun x => shortcutIter N x % 2 = 1)]
    have hsplit4 : ∑ x ∈ Finset.Icc 1 (2 ^ N), 4 * ((w_N N x : ℝ) / (x : ℝ)) =
        (∑ x ∈ (Finset.Icc 1 (2 ^ N)).filter (fun x => shortcutIter N x % 2 = 1),
          4 * ((w_N N x : ℝ) / (x : ℝ))) +
        (∑ x ∈ (Finset.Icc 1 (2 ^ N)).filter (fun x => ¬ shortcutIter N x % 2 = 1),
          4 * ((w_N N x : ℝ) / (x : ℝ))) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit4]
    have h1 : ∑ x ∈ (Finset.Icc 1 (2 ^ N)).filter (fun x => shortcutIter N x % 2 = 1),
        (w_N (N + 1) x : ℝ) / (x : ℝ) =
        (∑ x ∈ (Finset.Icc 1 (2 ^ N)).filter (fun x => shortcutIter N x % 2 = 1),
          4 * ((w_N N x : ℝ) / (x : ℝ))) +
        (∑ x ∈ (Finset.Icc 1 (2 ^ N)).filter (fun x => shortcutIter N x % 2 = 1),
          3 * ((w_N N x : ℝ) / (x : ℝ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hodd : shortcutIter N x % 2 = 1 := (Finset.mem_filter.mp hx).2
      have hw : w_N (N + 1) x = 7 * w_N N x := by
        unfold w_N r_N
        rw [shortcutOddCount_succ]
        simp only [hodd, ↓reduceIte]
        rw [pow_succ, Nat.add_sub_add_right]
        ring
      rw [hw]; push_cast; ring
    have h2 : ∑ x ∈ (Finset.Icc 1 (2 ^ N)).filter (fun x => ¬ shortcutIter N x % 2 = 1),
        (w_N (N + 1) x : ℝ) / (x : ℝ) =
        ∑ x ∈ (Finset.Icc 1 (2 ^ N)).filter (fun x => ¬ shortcutIter N x % 2 = 1),
          4 * ((w_N N x : ℝ) / (x : ℝ)) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hev : ¬ shortcutIter N x % 2 = 1 := (Finset.mem_filter.mp hx).2
      have hle : shortcutOddCount N x ≤ N := shortcutOddCount_le N x
      have hw : w_N (N + 1) x = 4 * w_N N x := by
        unfold w_N r_N
        rw [shortcutOddCount_succ]
        simp only [hev, ↓reduceIte, add_zero]
        rw [show N + 1 - shortcutOddCount N x = (N - shortcutOddCount N x) + 1 by omega, pow_succ]
        ring
      rw [hw]; push_cast; ring
    rw [h1, h2]; ring
  -- Upper half: `w_N (N + 1) (x + 2^N) ≤ 7 * w_N N x` and `2^N ≤ x + 2^N`
  have hup : ∑ x ∈ Finset.Icc 1 (2 ^ N), (w_N (N + 1) (x + 2 ^ N) : ℝ) / ((x + 2 ^ N : ℕ) : ℝ) ≤
      7 * (11 / 2 : ℝ) ^ N := by
    have hterm : ∀ x ∈ Finset.Icc 1 (2 ^ N),
        (w_N (N + 1) (x + 2 ^ N) : ℝ) / ((x + 2 ^ N : ℕ) : ℝ) ≤
          (7 : ℝ) * (w_N N x : ℝ) / (2 : ℝ) ^ N := by
      intro x _
      have hr_eq : r_N N (x + 2 ^ N) = r_N N x := by
        unfold r_N
        exact (shortcut_mod_congr N (x + 2 ^ N) x (by simp)).2
      have hw_le : w_N (N + 1) (x + 2 ^ N) ≤ 7 * w_N N x := by
        have hleN : r_N N x ≤ N := shortcutOddCount_le N x
        by_cases hodd : shortcutIter N (x + 2 ^ N) % 2 = 1
        · unfold w_N r_N
          rw [shortcutOddCount_succ]
          simp only [hodd, ↓reduceIte]
          rw [show shortcutOddCount N (x + 2 ^ N) = r_N N x from hr_eq,
              pow_succ, Nat.add_sub_add_right]
          unfold r_N; apply le_of_eq; ring
        · unfold w_N r_N
          rw [shortcutOddCount_succ]
          simp only [hodd, ↓reduceIte, add_zero]
          rw [show shortcutOddCount N (x + 2 ^ N) = r_N N x from hr_eq,
              show N + 1 - r_N N x = (N - r_N N x) + 1 by omega, pow_succ]
          unfold r_N
          nlinarith [show 0 < 7 ^ shortcutOddCount N x * 4 ^ (N - shortcutOddCount N x) by positivity]
      have hw_leR : (w_N (N + 1) (x + 2 ^ N) : ℝ) ≤ 7 * (w_N N x : ℝ) := by exact_mod_cast hw_le
      have hden : (2 : ℝ) ^ N ≤ ((x + 2 ^ N : ℕ) : ℝ) := by
        push_cast; linarith [show (0 : ℝ) ≤ (x : ℝ) by positivity]
      calc (w_N (N + 1) (x + 2 ^ N) : ℝ) / ((x + 2 ^ N : ℕ) : ℝ)
          ≤ (7 * (w_N N x : ℝ)) / ((x + 2 ^ N : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hw_leR (by positivity)
        _ ≤ (7 * (w_N N x : ℝ)) / (2 : ℝ) ^ N :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    calc ∑ x ∈ Finset.Icc 1 (2 ^ N), (w_N (N + 1) (x + 2 ^ N) : ℝ) / ((x + 2 ^ N : ℕ) : ℝ)
        ≤ ∑ x ∈ Finset.Icc 1 (2 ^ N), (7 : ℝ) * (w_N N x : ℝ) / (2 : ℝ) ^ N :=
          Finset.sum_le_sum hterm
      _ = (7 / (2 : ℝ) ^ N) * ∑ x ∈ Finset.Icc 1 (2 ^ N), (w_N N x : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      _ = (7 / (2 : ℝ) ^ N) * (11 : ℝ) ^ N := by
          have h11 : ∑ x ∈ Finset.Icc 1 (2 ^ N), (w_N N x : ℝ) = (11 : ℝ) ^ N := by
            exact_mod_cast weighted_parity_sum_eq_eleven_pow N
          rw [h11]
      _ = 7 * (11 / 2 : ℝ) ^ N := by rw [div_pow]; ring
  linarith

/-- Base verification: every positive integer `n < 16` reaches `1` under frozen `Collatz.iter`. -/
private theorem collatz_reaches_one_of_lt_16 {n : ℕ} (hpos : 0 < n) (hlt : n < 16) :
    ∃ k : ℕ, Collatz.iter k n = 1 := by
  interval_cases n
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨8, by decide⟩
  · exact ⟨16, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨19, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨14, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨17, by decide⟩
  · exact ⟨17, by decide⟩

/-- **Pillar 4B Flagship — Conditional Full-Conjecture Reduction on Frozen `Collatz.Conjecture` (`weighted_parity_ineq_implies_conjecture`):**
If `∃ N₀ : ℕ, ∀ N ≥ N₀, 20 * B_N N ≤ 11 * Z_N N`, then **`Collatz.Conjecture`** holds! -/
theorem weighted_parity_ineq_implies_conjecture
    (hH : ∃ N₀ : ℕ, ∀ N ≥ N₀, 20 * B_N N ≤ 11 * Z_N N) :
    Collatz.Conjecture := by
  obtain ⟨N₀, hN₀⟩ := hH
  -- Step 1: Exponential upper bound `Z_N N ≤ C * (113 / 20)^N` for all `N ≥ N₀`
  set γ : ℝ := 113 / 20
  set α : ℝ := 11 / 2
  set C : ℝ := (Z_N N₀ + (140 / 3 : ℝ) * α ^ N₀) / γ ^ N₀
  have hγ_pos : 0 < γ := by dsimp only [γ]; norm_num
  have hZ_ub : ∀ N : ℕ, N₀ ≤ N → Z_N N ≤ C * γ ^ N - (140 / 3 : ℝ) * α ^ N := by
    intro N hN
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    clear hN
    induction k with
    | zero =>
      simp only [add_zero]
      dsimp only [C]
      rw [div_mul_cancel₀ _ (pow_pos hγ_pos N₀).ne']
      ring_nf; exact le_refl _
    | succ k ih =>
      have hstep := weighted_parity_Z_step (N₀ + k)
      have hB := hN₀ (N₀ + k) (by omega)
      have hrec : Z_N (N₀ + k + 1) ≤ γ * Z_N (N₀ + k) + 7 * α ^ (N₀ + k) := by
        dsimp only [γ, α]; linarith
      have hmul := mul_le_mul_of_nonneg_left ih hγ_pos.le
      have hmagic : γ * ((140 / 3 : ℝ) * α ^ (N₀ + k)) - 7 * α ^ (N₀ + k) =
          (140 / 3 : ℝ) * α ^ (N₀ + k + 1) := by
        rw [pow_succ α (N₀ + k)]; dsimp only [γ, α]; ring
      rw [show N₀ + (k + 1) = N₀ + k + 1 by omega, pow_succ γ (N₀ + k)]
      linarith
  have hZ_le : ∀ N : ℕ, N₀ ≤ N → Z_N N ≤ C * (113 / 20 : ℝ) ^ N := by
    intro N hN
    have h1 := hZ_ub N hN
    have h2 : (0 : ℝ) ≤ (140 / 3 : ℝ) * α ^ N := by dsimp only [α]; positivity
    dsimp only [γ] at h1
    linarith
  -- Step 2: Suppose `¬ Collatz.Conjecture` and extract the least counterexample `m ≥ 16`
  by_contra hnot
  unfold Collatz.Conjecture at hnot
  have hex : ∃ n : ℕ, 0 < n ∧ ∀ k : ℕ, Collatz.iter k n ≠ 1 := by
    by_contra hall
    apply hnot
    intro n hn
    by_contra hno
    exact hall ⟨n, hn, fun k hk => hno ⟨k, hk⟩⟩
  set m : ℕ := Nat.find hex
  have hm_spec : 0 < m ∧ ∀ k : ℕ, Collatz.iter k m ≠ 1 := Nat.find_spec hex
  have hm_min : ∀ n : ℕ, 0 < n → n < m → ∃ k : ℕ, Collatz.iter k n = 1 := by
    intro n hn hlt
    by_contra hno
    exact Nat.find_min hex hlt ⟨hn, fun k hk => hno ⟨k, hk⟩⟩
  have hm_ge16 : 16 ≤ m := by
    by_contra hlt
    obtain ⟨k, hk⟩ := collatz_reaches_one_of_lt_16 hm_spec.1 (by omega)
    exact hm_spec.2 k hk
  -- Every shortcut iterate of `m` stays `≥ m` (and hence `≥ 16`)
  have hm_stay : ∀ k : ℕ, m ≤ shortcutIter k m := by
    intro k
    by_contra hlt
    have hpos : 0 < shortcutIter k m := shortcutIter_pos hm_spec.1 k
    obtain ⟨t2, ht2⟩ := hm_min (shortcutIter k m) hpos (by omega)
    obtain ⟨t1, _, _, ht1⟩ := shortcutIter_eq_collatz_iter k m
    have hadd : ∀ a b n : ℕ, Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
      intro a; induction a with
      | zero => intro b n; simp [Collatz.iter]
      | succ a iha => intro b n; rw [Nat.succ_add]; exact iha b (Collatz.step n)
    have hreach : Collatz.iter (t1 + t2) m = 1 := by rw [hadd, ← ht1, ht2]
    exact hm_spec.2 (t1 + t2) hreach
  -- Inductive upper bound `2^N * 16^(r_N N m) * shortcutIter N m ≤ 49^(r_N N m) * m`
  have hm_step_ub : ∀ N : ℕ,
      2 ^ N * 16 ^ (r_N N m) * shortcutIter N m ≤ 49 ^ (r_N N m) * m := by
    intro N
    induction N with
    | zero => simp [r_N, shortcutOddCount, shortcutIter]
    | succ N ih =>
      rw [shortcutIter_succ_right]
      set y := shortcutIter N m
      set r := r_N N m
      have hy_ge16 : 16 ≤ y := le_trans hm_ge16 (hm_stay N)
      by_cases hy : y % 2 = 1
      · have hr_succ : r_N (N + 1) m = r + 1 := by
          dsimp only [y] at hy
          dsimp only [r]; unfold r_N; rw [shortcutOddCount_succ]; simp only [hy, ↓reduceIte]
        rw [hr_succ]
        have hsy : 2 * shortcut y = 3 * y + 1 := by
          unfold shortcut; have hne : y % 2 ≠ 0 := by omega
          simp only [hne, ↓reduceIte]; omega
        have h49 : 16 * (2 * shortcut y) ≤ 49 * y := by omega
        calc 2 ^ (N + 1) * 16 ^ (r + 1) * shortcut y
            = 2 ^ N * 16 ^ r * (16 * (2 * shortcut y)) := by rw [pow_succ 2, pow_succ 16]; ring
          _ ≤ 2 ^ N * 16 ^ r * (49 * y) := Nat.mul_le_mul_left _ h49
          _ = 49 * (2 ^ N * 16 ^ r * y) := by ring
          _ ≤ 49 * (49 ^ r * m) := Nat.mul_le_mul_left 49 ih
          _ = 49 ^ (r + 1) * m := by rw [pow_succ]; ring
      · have hr_succ : r_N (N + 1) m = r := by
          dsimp only [y] at hy
          dsimp only [r]; unfold r_N; rw [shortcutOddCount_succ]; simp only [hy, ↓reduceIte, add_zero]
        rw [hr_succ]
        have hsy : 2 * shortcut y = y := by
          unfold shortcut; have hev : y % 2 = 0 := by omega
          simp only [hev, ↓reduceIte]; omega
        calc 2 ^ (N + 1) * 16 ^ r * shortcut y
            = 2 ^ N * 16 ^ r * (2 * shortcut y) := by rw [pow_succ 2]; ring
          _ = 2 ^ N * 16 ^ r * y := by rw [hsy]
          _ ≤ 49 ^ r * m := ih
  -- Therefore `32^N ≤ (w_N N m)^2` for EVERY `N : ℕ`!
  have hw_sq_ge : ∀ N : ℕ, 32 ^ N ≤ (w_N N m) ^ 2 := by
    intro N
    have h1 := hm_step_ub N
    have h2 : 2 ^ N * 16 ^ (r_N N m) * m ≤ 2 ^ N * 16 ^ (r_N N m) * shortcutIter N m :=
      Nat.mul_le_mul_left _ (hm_stay N)
    have h3 : 2 ^ N * 16 ^ (r_N N m) ≤ 49 ^ (r_N N m) :=
      Nat.le_of_mul_le_mul_right (le_trans h2 h1) hm_spec.1
    have hr_le : r_N N m ≤ N := shortcutOddCount_le N m
    calc 32 ^ N
        = (2 * 16) ^ N := rfl
      _ = 2 ^ N * 16 ^ N := by rw [mul_pow]
      _ = (2 ^ N * 16 ^ (r_N N m)) * 16 ^ (N - r_N N m) := by
            rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hr_le]
      _ ≤ 49 ^ (r_N N m) * 16 ^ (N - r_N N m) := Nat.mul_le_mul_right _ h3
      _ = (w_N N m) ^ 2 := by
            unfold w_N
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (r_N N m) 2, mul_comm (N - r_N N m) 2,
                pow_mul, pow_mul]
            norm_num
  -- Compare `32^N / m^2 ≤ (Z_N N)^2 ≤ C^2 * (12769 / 400)^N` for large `N`!
  have hZ_ge_m : ∀ N : ℕ, m ≤ 2 ^ N → (w_N N m : ℝ) / (m : ℝ) ≤ Z_N N := by
    intro N hm2
    unfold Z_N
    have hmem : m ∈ Finset.Icc 1 (2 ^ N) := Finset.mem_Icc.mpr ⟨hm_spec.1, hm2⟩
    exact Finset.single_le_sum (f := fun x => (w_N N x : ℝ) / (x : ℝ))
      (fun x _ => by positivity) hmem
  have hC_nn : 0 ≤ C := by
    dsimp only [C, α]
    have hZ0 : 0 ≤ Z_N N₀ := Finset.sum_nonneg (fun _ _ => by positivity)
    positivity
  have hcontra : ∀ N : ℕ, max N₀ m ≤ N →
      (12800 / 12769 : ℝ) ^ N ≤ C ^ 2 * (m : ℝ) ^ 2 := by
    intro N hN
    have hm2 : m ≤ 2 ^ N := le_trans (le_trans (le_max_right N₀ m) hN) (pow_two_gt_self_31b N).le
    have hlo : (w_N N m : ℝ) / (m : ℝ) ≤ Z_N N := hZ_ge_m N hm2
    have hhi : Z_N N ≤ C * (113 / 20 : ℝ) ^ N := hZ_le N (le_trans (le_max_left N₀ m) hN)
    have hlo_nn : 0 ≤ (w_N N m : ℝ) / (m : ℝ) := by positivity
    have hsq : ((w_N N m : ℝ) / (m : ℝ)) ^ 2 ≤ (C * (113 / 20 : ℝ) ^ N) ^ 2 :=
      pow_le_pow_left₀ hlo_nn (le_trans hlo hhi) 2
    have h32 : (32 : ℝ) ^ N ≤ (w_N N m : ℝ) ^ 2 := by exact_mod_cast hw_sq_ge N
    have hsq_R : (32 : ℝ) ^ N / (m : ℝ) ^ 2 ≤ C ^ 2 * (12769 / 400 : ℝ) ^ N := by
      have h1 : (32 : ℝ) ^ N / (m : ℝ) ^ 2 ≤ ((w_N N m : ℝ) / (m : ℝ)) ^ 2 := by
        rw [div_pow]; exact div_le_div_of_nonneg_right h32 (by positivity)
      have h2 : (C * (113 / 20 : ℝ) ^ N) ^ 2 = C ^ 2 * (12769 / 400 : ℝ) ^ N := by
        rw [mul_pow, ← pow_mul, mul_comm N 2, pow_mul]; norm_num
      linarith
    have hm_posR : (0 : ℝ) < (m : ℝ) ^ 2 := by
      have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_spec.1
      positivity
    have hmul : (32 : ℝ) ^ N ≤ (C ^ 2 * (m : ℝ) ^ 2) * (12769 / 400 : ℝ) ^ N := by
      have := (div_le_iff₀ hm_posR).mp hsq_R
      linarith
    have hdiv : (32 : ℝ) ^ N / (12769 / 400 : ℝ) ^ N ≤ C ^ 2 * (m : ℝ) ^ 2 :=
      (div_le_iff₀ (by positivity)).mpr hmul
    have hrat : (32 : ℝ) ^ N / (12769 / 400 : ℝ) ^ N = (12800 / 12769 : ℝ) ^ N := by
      rw [← div_pow]; congr 1; norm_num
    rwa [hrat] at hdiv
  -- Bernoulli `(1 + 31/12769)^N ≥ 1 + N * (31 / 12769) → ∞` gives instant contradiction!
  have hbern : ∀ N : ℕ, 1 + (N : ℝ) * (31 / 12769 : ℝ) ≤ (12800 / 12769 : ℝ) ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      have h1 : (1 + (N : ℝ) * (31 / 12769 : ℝ)) * (12800 / 12769 : ℝ) ≤
          (12800 / 12769 : ℝ) ^ N * (12800 / 12769 : ℝ) :=
        mul_le_mul_of_nonneg_right ih (by norm_num)
      nlinarith
  set Nbig : ℕ := max (max N₀ m) (Nat.ceil (500 * (C ^ 2 * (m : ℝ) ^ 2 + 1)) + 1)
  have h1 := hcontra Nbig (le_max_left _ _)
  have h2 := hbern Nbig
  have hNbig_ge : 500 * (C ^ 2 * (m : ℝ) ^ 2 + 1) ≤ (Nbig : ℝ) := by
    have hle : Nat.ceil (500 * (C ^ 2 * (m : ℝ) ^ 2 + 1)) ≤ Nbig := by
      dsimp only [Nbig]; omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
  linarith

/-- Helper: parity bijection for `3n - 1` shortcut map on `Icc 1 (2^N)`, giving `∑ w_N_minus = 11^N`. -/
private theorem shortcutMinus_parVec_sum (N : ℕ) :
    ∑ x ∈ Finset.Icc 1 (2 ^ N), w_N_minus N x = 11 ^ N ∧
    ∀ x ∈ Finset.Icc 1 (2 ^ N), r_N_minus N (x + 2 ^ N) = r_N_minus N x := by
  have hpos : ∀ x : ℕ, 1 ≤ x → 1 ≤ shortcutMinus x := by
    intro x hx; unfold shortcutMinus; split_ifs <;> omega
  have hstep_left : ∀ M x : ℕ, r_N_minus (M + 1) x =
      (if x % 2 = 1 then 1 else 0) + r_N_minus M (shortcutMinus x) := by
    intro M x
    unfold r_N_minus
    have hsplit : (Finset.range (M + 1)).filter (fun i => shortcutMinusIter i x % 2 = 1) =
        ((Finset.range 1).filter (fun i => shortcutMinusIter i x % 2 = 1)) ∪
          (((Finset.range M).filter (fun j => shortcutMinusIter j (shortcutMinus x) % 2 = 1)).image Nat.succ) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
      cases i with
      | zero =>
        simp only [Nat.succ_ne_zero, and_false, exists_false, or_false]
        exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
      | succ j =>
        simp only [Nat.lt_one_iff, Nat.succ_ne_zero, false_and, false_or, Nat.succ_inj, exists_eq_right]
        exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
    have hdisj : Disjoint ((Finset.range 1).filter (fun i => shortcutMinusIter i x % 2 = 1))
        (((Finset.range M).filter (fun j => shortcutMinusIter j (shortcutMinus x) % 2 = 1)).image Nat.succ) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hi1 hi2
      rcases hi2 with ⟨j, _, rfl⟩; omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Nat.succ_injective]
    have hcard0 : ((Finset.range 1).filter (fun i => shortcutMinusIter i x % 2 = 1)).card =
        if x % 2 = 1 then 1 else 0 := by
      split_ifs with h
      · have : (Finset.range 1).filter (fun i => shortcutMinusIter i x % 2 = 1) = {0} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · intro hi; omega
          · rintro rfl; exact ⟨by omega, h⟩
        rw [this, Finset.card_singleton]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi; have : i = 0 := by simp at hi; omega
        subst this; exact h
    rw [hcard0]
  have hmod_congr : ∀ M : ℕ, ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → x % 2 ^ M = y % 2 ^ M →
      (∀ i < M, shortcutMinusIter i x % 2 = shortcutMinusIter i y % 2) ∧
      r_N_minus M x = r_N_minus M y := by
    intro M
    induction M with
    | zero => intro x y _ _ _; exact ⟨fun i hi => by omega, by simp [r_N_minus]⟩
    | succ M ih =>
      intro x y hx hy hmod
      have hdvd : (2 : ℤ) ^ (M + 1) ∣ ((x : ℤ) - (y : ℤ)) := by
        have h1 : (x : ℤ) % (2 : ℤ) ^ (M + 1) = (y : ℤ) % (2 : ℤ) ^ (M + 1) := by exact_mod_cast hmod
        exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1)
      have h0 : x % 2 = y % 2 := by
        have h2 : (2 : ℤ) ∣ ((x : ℤ) - (y : ℤ)) :=
          dvd_trans (by rw [pow_succ]; exact dvd_mul_left _ _) hdvd
        omega
      have hsub_mod : shortcutMinus x % 2 ^ M = shortcutMinus y % 2 ^ M := by
        obtain ⟨k, hk⟩ := hdvd
        have hsdvd : (2 : ℤ) ^ M ∣ ((shortcutMinus x : ℤ) - (shortcutMinus y : ℤ)) := by
          by_cases hxe : x % 2 = 0
          · have hye : y % 2 = 0 := by omega
            have hsx : 2 * (shortcutMinus x : ℤ) = (x : ℤ) := by
              unfold shortcutMinus; simp only [hxe, ↓reduceIte]; omega
            have hsy : 2 * (shortcutMinus y : ℤ) = (y : ℤ) := by
              unfold shortcutMinus; simp only [hye, ↓reduceIte]; omega
            refine ⟨k, ?_⟩; rw [pow_succ'] at hk; linarith
          · have hsx : 2 * (shortcutMinus x : ℤ) = 3 * (x : ℤ) - 1 := by
              unfold shortcutMinus; simp only [hxe, ↓reduceIte]; omega
            have hsy : 2 * (shortcutMinus y : ℤ) = 3 * (y : ℤ) - 1 := by
              unfold shortcutMinus; simp only [show y % 2 ≠ 0 by omega, ↓reduceIte]; omega
            refine ⟨3 * k, ?_⟩; rw [pow_succ'] at hk; linarith
        have hmodZ : (shortcutMinus x : ℤ) % (2 : ℤ) ^ M = (shortcutMinus y : ℤ) % (2 : ℤ) ^ M :=
          Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hsdvd)
        exact_mod_cast hmodZ
      have hih := ih (shortcutMinus x) (shortcutMinus y) (hpos x hx) (hpos y hy) hsub_mod
      refine ⟨fun i hi => ?_, ?_⟩
      · cases i with
        | zero => exact h0
        | succ i => exact hih.1 i (by omega)
      · rw [hstep_left, hstep_left, h0, hih.2]
  have hinj_mod : ∀ M : ℕ, ∀ x y : ℕ, 1 ≤ x → 1 ≤ y →
      (∀ i < M, shortcutMinusIter i x % 2 = shortcutMinusIter i y % 2) →
      x % 2 ^ M = y % 2 ^ M := by
    intro M
    induction M with
    | zero => intro x y _ _ _; simp [Nat.mod_one]
    | succ M ih =>
      intro x y hx hy hpar
      have h0 : x % 2 = y % 2 := hpar 0 (Nat.succ_pos M)
      have hsub := ih (shortcutMinus x) (shortcutMinus y) (hpos x hx) (hpos y hy)
        (fun i hi => hpar (i + 1) (by omega))
      have hdvd_sub : (2 : ℤ) ^ M ∣ ((shortcutMinus x : ℤ) - (shortcutMinus y : ℤ)) := by
        have h1 : (shortcutMinus x : ℤ) % (2 : ℤ) ^ M = (shortcutMinus y : ℤ) % (2 : ℤ) ^ M := by
          exact_mod_cast hsub
        exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1)
      have hdvd_xy : (2 : ℤ) ^ (M + 1) ∣ ((x : ℤ) - (y : ℤ)) := by
        by_cases hxe : x % 2 = 0
        · have hye : y % 2 = 0 := by omega
          have hsx : 2 * (shortcutMinus x : ℤ) = (x : ℤ) := by
            unfold shortcutMinus; simp only [hxe, ↓reduceIte]; omega
          have hsy : 2 * (shortcutMinus y : ℤ) = (y : ℤ) := by
            unfold shortcutMinus; simp only [hye, ↓reduceIte]; omega
          obtain ⟨k, hk⟩ := hdvd_sub; refine ⟨k, ?_⟩; rw [pow_succ']; linarith
        · have hsx : 2 * (shortcutMinus x : ℤ) = 3 * (x : ℤ) - 1 := by
            unfold shortcutMinus; simp only [hxe, ↓reduceIte]; omega
          have hsy : 2 * (shortcutMinus y : ℤ) = 3 * (y : ℤ) - 1 := by
            unfold shortcutMinus; simp only [show y % 2 ≠ 0 by omega, ↓reduceIte]; omega
          have hdvd3 : (2 : ℤ) ^ (M + 1) ∣ 3 * ((x : ℤ) - (y : ℤ)) := by
            obtain ⟨k, hk⟩ := hdvd_sub; refine ⟨k, ?_⟩; rw [pow_succ']; linarith
          exact two_pow_dvd_of_mul_odd_31b (by decide) hdvd3
      have hmodZ : (x : ℤ) % (2 : ℤ) ^ (M + 1) = (y : ℤ) % (2 : ℤ) ^ (M + 1) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd_xy)
      exact_mod_cast hmodZ
  -- Cardinality of fibers on `Icc 1 (2^N)` equals `Nat.choose N j`
  have hr_le : ∀ x : ℕ, r_N_minus N x ≤ N := fun x =>
    le_trans (Finset.card_filter_le _ _) (by simp)
  have hcard_eq : ∀ j : ℕ, j ≤ N →
      ((Finset.Icc 1 (2 ^ N)).filter (fun x => r_N_minus N x = j)).card = Nat.choose N j := by
    have hle : ∀ k : ℕ, ((Finset.Icc 1 (2 ^ N)).filter (fun x => r_N_minus N x = k)).card ≤
        Nat.choose N k := by
      intro k
      set parSet : ℕ → Finset (Fin N) :=
        fun x => Finset.univ.filter (fun i : Fin N => shortcutMinusIter i.1 x % 2 = 1)
      have hcard_par : ∀ x : ℕ, (parSet x).card = r_N_minus N x := by
        intro x
        dsimp only [parSet, r_N_minus]
        refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
          exact ⟨i.2, hi⟩
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_range] at hm
          exact ⟨⟨m, hm.1⟩, by simp [hm.2], rfl⟩
      have hmaps : Set.MapsTo parSet
          ((Finset.Icc 1 (2 ^ N)).filter (fun x => r_N_minus N x = k) : Set ℕ)
          ((Finset.univ : Finset (Fin N)).powersetCard k : Set (Finset (Fin N))) := by
        intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hx ⊢
        exact ⟨Finset.subset_univ _, by rw [hcard_par x, hx.2]⟩
      have hinj : Set.InjOn parSet
          ((Finset.Icc 1 (2 ^ N)).filter (fun x => r_N_minus N x = k) : Set ℕ) := by
        intro x hx y hy heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx hy
        have hpar : ∀ i < N, shortcutMinusIter i x % 2 = shortcutMinusIter i y % 2 := by
          intro i hi
          have hmem : (⟨i, hi⟩ : Fin N) ∈ parSet x ↔ (⟨i, hi⟩ : Fin N) ∈ parSet y := by rw [heq]
          simp only [parSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          have hx01 := Nat.mod_two_eq_zero_or_one (shortcutMinusIter i x)
          have hy01 := Nat.mod_two_eq_zero_or_one (shortcutMinusIter i y)
          omega
        have hmod := hinj_mod N x y hx.1.1 hy.1.1 hpar
        by_cases hx2 : x = 2 ^ N
        · subst hx2; rw [Nat.mod_self] at hmod
          by_cases hy2 : y = 2 ^ N
          · exact hy2.symm
          · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · by_cases hy2 : y = 2 ^ N
          · subst hy2; rw [Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      simpa [Finset.card_powersetCard] using Finset.card_le_card_of_injOn parSet hmaps hinj
    have hsum_eq : ∑ k ∈ Finset.range (N + 1),
        ((Finset.Icc 1 (2 ^ N)).filter (fun x => r_N_minus N x = k)).card =
        ∑ k ∈ Finset.range (N + 1), Nat.choose N k := by
      have hL : ∑ k ∈ Finset.range (N + 1),
          ((Finset.Icc 1 (2 ^ N)).filter (fun x => r_N_minus N x = k)).card = 2 ^ N := by
        have hpart := Finset.card_eq_sum_card_fiberwise
          (s := Finset.Icc 1 (2 ^ N)) (t := Finset.range (N + 1)) (f := r_N_minus N)
          (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hr_le x)))
        simpa [Nat.card_Icc] using hpart.symm
      rw [hL, Nat.sum_range_choose N]
    intro j hj
    exact ((Finset.sum_eq_sum_iff_of_le (fun k _ => hle k)).mp hsum_eq) j
      (Finset.mem_range.mpr (by omega))
  refine ⟨?_, fun x hx => (hmod_congr N (x + 2 ^ N) x (by simp at hx; omega)
    (by simp at hx; omega) (by simp)).2⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 (2 ^ N))
    (t := Finset.range (N + 1)) (g := r_N_minus N) (f := w_N_minus N)
    (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hr_le x)))
  rw [← hfib]
  have hsum_j : ∑ j ∈ Finset.range (N + 1),
      ∑ x ∈ (Finset.Icc 1 (2 ^ N)).filter (fun x => r_N_minus N x = j), w_N_minus N x =
      ∑ j ∈ Finset.range (N + 1), 7 ^ j * 4 ^ (N - j) * Nat.choose N j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ N := by simp only [Finset.mem_range] at hj; omega
    have hconst : ∀ x ∈ (Finset.Icc 1 (2 ^ N)).filter (fun x => r_N_minus N x = j),
        w_N_minus N x = 7 ^ j * 4 ^ (N - j) := by
      intro x hx; simp only [Finset.mem_filter] at hx; unfold w_N_minus; rw [hx.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hcard_eq j hj_le, mul_comm]
  rw [hsum_j]
  simpa using (add_pow (7 : ℕ) (4 : ℕ) N).symm

/-- **Pillar 4C Honest Wall (`wave31b_honest_wall`):**
Proves the exact Test 17 failure contrasts for BOTH control maps `3n - 1` and `5n + 1`:
1. **`3n - 1` fixed-point violation:** `1 → 1` contributes `(7 : ℝ)^N` to BOTH `B_N_minus N` and
   `Z_N_minus N`, AND `(H)` **UNCONDITIONALLY FAILS** on `3n - 1`:
   `¬ (∃ N₀ : ℕ, ∀ N ≥ N₀, 20 * B_N_minus N ≤ 11 * Z_N_minus N)`!
2. **`5n + 1` ideal-balance & affine-spacing failure:**
   `13 / 2 > 4 * Real.sqrt 2` (`(13 / 2)^2 = 169 / 4 > 32`), so even ideal `50/50` parity balance
   cannot beat `(4 √2)^N` for `5n + 1`; and `2 ^ 8 = 256 < 3125 = 5 ^ 5`, breaking Pillar 2's
   `256 > 243` gap on `5n + 1`! -/
theorem wave31b_honest_wall :
    (∀ N : ℕ, (7 : ℝ) ^ N ≤ B_N_minus N ∧ (7 : ℝ) ^ N ≤ Z_N_minus N) ∧
    (¬ ∃ N₀ : ℕ, ∀ N ≥ N₀, 20 * B_N_minus N ≤ 11 * Z_N_minus N) ∧
    (4 * Real.sqrt 2 < (13 / 2 : ℝ) ∧ 2 ^ 8 < 5 ^ 5) := by
  have h1_fix : ∀ k : ℕ, shortcutMinusIter k 1 = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hs1 : shortcutMinus 1 = 1 := by decide
      change shortcutMinusIter k (shortcutMinus 1) = 1
      rw [hs1]; exact ih
  have hr1 : ∀ N : ℕ, r_N_minus N 1 = N := by
    intro N
    unfold r_N_minus
    have hfilt : (Finset.range N).filter (fun i => shortcutMinusIter i 1 % 2 = 1) = Finset.range N := by
      rw [Finset.filter_eq_self]
      intro i _; rw [h1_fix i]
    rw [hfilt, Finset.card_range]
  have hw1 : ∀ N : ℕ, w_N_minus N 1 = 7 ^ N := by
    intro N; unfold w_N_minus; rw [hr1 N, Nat.sub_self, pow_zero, mul_one]
  have h7_le : ∀ N : ℕ, (7 : ℝ) ^ N ≤ B_N_minus N ∧ (7 : ℝ) ^ N ≤ Z_N_minus N := by
    intro N
    have hmemZ : 1 ∈ Finset.Icc 1 (2 ^ N) := Finset.mem_Icc.mpr ⟨le_refl 1, Nat.one_le_two_pow⟩
    have hmemB : 1 ∈ (Finset.Icc 1 (2 ^ N)).filter (fun x => shortcutMinusIter N x % 2 = 1) := by
      rw [Finset.mem_filter]; exact ⟨hmemZ, by rw [h1_fix N]⟩
    have h1term : (w_N_minus N 1 : ℝ) / ((1 : ℕ) : ℝ) = (7 : ℝ) ^ N := by
      rw [hw1 N]; push_cast; simp
    refine ⟨?_, ?_⟩
    · rw [← h1term]
      exact Finset.single_le_sum (f := fun x => (w_N_minus N x : ℝ) / (x : ℝ))
        (fun _ _ => by positivity) hmemB
    · rw [← h1term]
      exact Finset.single_le_sum (f := fun x => (w_N_minus N x : ℝ) / (x : ℝ))
        (fun _ _ => by positivity) hmemZ
  -- Step inequality for `Z_N_minus` identical to `weighted_parity_Z_step`
  have hZ_minus_step : ∀ N : ℕ,
      Z_N_minus (N + 1) ≤ 4 * Z_N_minus N + 3 * B_N_minus N + 7 * (11 / 2 : ℝ) ^ N := by
    intro N
    unfold Z_N_minus B_N_minus
    have hsplit : Finset.Icc 1 (2 ^ (N + 1)) =
        Finset.Icc 1 (2 ^ N) ∪ (Finset.Icc 1 (2 ^ N)).image (fun x => x + 2 ^ N) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hy
        by_cases hle : y ≤ 2 ^ N
        · left; exact ⟨hy.1, hle⟩
        · right; refine ⟨y - 2 ^ N, ⟨by omega, ?_⟩, by omega⟩; rw [pow_succ'] at hy; omega
      · rintro (⟨h1, h2⟩ | ⟨x, ⟨h1, h2⟩, rfl⟩) <;> [rw [pow_succ']; rw [pow_succ']] <;> omega
    have hdisj : Disjoint (Finset.Icc 1 (2 ^ N)) ((Finset.Icc 1 (2 ^ N)).image (fun x => x + 2 ^ N)) := by
      rw [Finset.disjoint_left]; intro y hy1 hy2
      simp only [Finset.mem_Icc, Finset.mem_image] at hy1 hy2
      rcases hy2 with ⟨x, ⟨hx1, _⟩, rfl⟩; omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => by omega)]
    have hr_succ : ∀ x : ℕ, r_N_minus (N + 1) x =
        r_N_minus N x + (if shortcutMinusIter N x % 2 = 1 then 1 else 0) := by
      intro x; unfold r_N_minus; rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs <;> [rw [Finset.card_insert_of_notMem (by simp)]; simp]
    have hlow : ∑ x ∈ Finset.Icc 1 (2 ^ N), (w_N_minus (N + 1) x : ℝ) / (x : ℝ) =
        4 * (∑ x ∈ Finset.Icc 1 (2 ^ N), (w_N_minus N x : ℝ) / (x : ℝ)) +
        3 * (∑ x ∈ (Finset.Icc 1 (2 ^ N)).filter (fun x => shortcutMinusIter N x % 2 = 1),
          (w_N_minus N x : ℝ) / (x : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (2 ^ N))
            (fun x => shortcutMinusIter N x % 2 = 1)]
      have hsplit4 : ∑ x ∈ Finset.Icc 1 (2 ^ N), 4 * ((w_N_minus N x : ℝ) / (x : ℝ)) =
          (∑ x ∈ (Finset.Icc 1 (2 ^ N)).filter (fun x => shortcutMinusIter N x % 2 = 1),
            4 * ((w_N_minus N x : ℝ) / (x : ℝ))) +
          (∑ x ∈ (Finset.Icc 1 (2 ^ N)).filter (fun x => ¬ shortcutMinusIter N x % 2 = 1),
            4 * ((w_N_minus N x : ℝ) / (x : ℝ))) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [hsplit4]
      have h1 : ∑ x ∈ (Finset.Icc 1 (2 ^ N)).filter (fun x => shortcutMinusIter N x % 2 = 1),
          (w_N_minus (N + 1) x : ℝ) / (x : ℝ) =
          (∑ x ∈ (Finset.Icc 1 (2 ^ N)).filter (fun x => shortcutMinusIter N x % 2 = 1),
            4 * ((w_N_minus N x : ℝ) / (x : ℝ))) +
          (∑ x ∈ (Finset.Icc 1 (2 ^ N)).filter (fun x => shortcutMinusIter N x % 2 = 1),
            3 * ((w_N_minus N x : ℝ) / (x : ℝ))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hodd : shortcutMinusIter N x % 2 = 1 := (Finset.mem_filter.mp hx).2
        have hw : w_N_minus (N + 1) x = 7 * w_N_minus N x := by
          unfold w_N_minus; rw [hr_succ]; simp only [hodd, ↓reduceIte]
          rw [pow_succ, Nat.add_sub_add_right]; ring
        rw [hw]; push_cast; ring
      have h2 : ∑ x ∈ (Finset.Icc 1 (2 ^ N)).filter (fun x => ¬ shortcutMinusIter N x % 2 = 1),
          (w_N_minus (N + 1) x : ℝ) / (x : ℝ) =
          ∑ x ∈ (Finset.Icc 1 (2 ^ N)).filter (fun x => ¬ shortcutMinusIter N x % 2 = 1),
            4 * ((w_N_minus N x : ℝ) / (x : ℝ)) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hev : ¬ shortcutMinusIter N x % 2 = 1 := (Finset.mem_filter.mp hx).2
        have hle : r_N_minus N x ≤ N := le_trans (Finset.card_filter_le _ _) (by simp)
        have hw : w_N_minus (N + 1) x = 4 * w_N_minus N x := by
          unfold w_N_minus
          rw [hr_succ]; simp only [hev, ↓reduceIte, add_zero]
          rw [show N + 1 - r_N_minus N x = (N - r_N_minus N x) + 1 by omega, pow_succ]
          ring
        rw [hw]; push_cast; ring
      rw [h1, h2]; ring
    have hpar := shortcutMinus_parVec_sum N
    have hup : ∑ x ∈ Finset.Icc 1 (2 ^ N), (w_N_minus (N + 1) (x + 2 ^ N) : ℝ) / ((x + 2 ^ N : ℕ) : ℝ) ≤
        7 * (11 / 2 : ℝ) ^ N := by
      have hterm : ∀ x ∈ Finset.Icc 1 (2 ^ N),
          (w_N_minus (N + 1) (x + 2 ^ N) : ℝ) / ((x + 2 ^ N : ℕ) : ℝ) ≤
            (7 : ℝ) * (w_N_minus N x : ℝ) / (2 : ℝ) ^ N := by
        intro x hx
        have hr_eq := hpar.2 x hx
        have hleN : r_N_minus N x ≤ N := le_trans (Finset.card_filter_le _ _) (by simp)
        have hw_le : w_N_minus (N + 1) (x + 2 ^ N) ≤ 7 * w_N_minus N x := by
          by_cases hodd : shortcutMinusIter N (x + 2 ^ N) % 2 = 1
          · unfold w_N_minus
            rw [hr_succ]; simp only [hodd, ↓reduceIte]
            rw [hr_eq, pow_succ, Nat.add_sub_add_right]
            apply le_of_eq; ring
          · unfold w_N_minus
            rw [hr_succ]; simp only [hodd, ↓reduceIte, add_zero]
            rw [hr_eq, show N + 1 - r_N_minus N x = (N - r_N_minus N x) + 1 by omega, pow_succ]
            nlinarith [show 0 < 7 ^ r_N_minus N x * 4 ^ (N - r_N_minus N x) by positivity]
        have hw_leR : (w_N_minus (N + 1) (x + 2 ^ N) : ℝ) ≤ 7 * (w_N_minus N x : ℝ) := by exact_mod_cast hw_le
        have hden : (2 : ℝ) ^ N ≤ ((x + 2 ^ N : ℕ) : ℝ) := by
          push_cast; linarith [show (0 : ℝ) ≤ (x : ℝ) by positivity]
        calc (w_N_minus (N + 1) (x + 2 ^ N) : ℝ) / ((x + 2 ^ N : ℕ) : ℝ)
            ≤ (7 * (w_N_minus N x : ℝ)) / ((x + 2 ^ N : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hw_leR (by positivity)
          _ ≤ (7 * (w_N_minus N x : ℝ)) / (2 : ℝ) ^ N :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      calc ∑ x ∈ Finset.Icc 1 (2 ^ N), (w_N_minus (N + 1) (x + 2 ^ N) : ℝ) / ((x + 2 ^ N : ℕ) : ℝ)
          ≤ ∑ x ∈ Finset.Icc 1 (2 ^ N), (7 : ℝ) * (w_N_minus N x : ℝ) / (2 : ℝ) ^ N :=
            Finset.sum_le_sum hterm
        _ = (7 / (2 : ℝ) ^ N) * ∑ x ∈ Finset.Icc 1 (2 ^ N), (w_N_minus N x : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        _ = (7 / (2 : ℝ) ^ N) * (11 : ℝ) ^ N := by
            have h11 : ∑ x ∈ Finset.Icc 1 (2 ^ N), (w_N_minus N x : ℝ) = (11 : ℝ) ^ N := by
              exact_mod_cast hpar.1
            rw [h11]
        _ = 7 * (11 / 2 : ℝ) ^ N := by rw [div_pow]; ring
    linarith
  -- Hence `(H)` unconditionally fails on `3n - 1`!
  have hH_fails : ¬ ∃ N₀ : ℕ, ∀ N ≥ N₀, 20 * B_N_minus N ≤ 11 * Z_N_minus N := by
    rintro ⟨N₀, hN₀⟩
    set γ : ℝ := 113 / 20
    set α : ℝ := 11 / 2
    set C : ℝ := (Z_N_minus N₀ + (140 / 3 : ℝ) * α ^ N₀) / γ ^ N₀
    have hγ_pos : 0 < γ := by dsimp only [γ]; norm_num
    have hZ_ub : ∀ N : ℕ, N₀ ≤ N → Z_N_minus N ≤ C * γ ^ N - (140 / 3 : ℝ) * α ^ N := by
      intro N hN
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
      clear hN
      induction k with
      | zero =>
        simp only [add_zero]; dsimp only [C]
        rw [div_mul_cancel₀ _ (pow_pos hγ_pos N₀).ne']
        ring_nf; exact le_refl _
      | succ k ih =>
        have hstep := hZ_minus_step (N₀ + k)
        have hB := hN₀ (N₀ + k) (by omega)
        have hrec : Z_N_minus (N₀ + k + 1) ≤ γ * Z_N_minus (N₀ + k) + 7 * α ^ (N₀ + k) := by
          dsimp only [γ, α]; linarith
        have hmul := mul_le_mul_of_nonneg_left ih hγ_pos.le
        have hmagic : γ * ((140 / 3 : ℝ) * α ^ (N₀ + k)) - 7 * α ^ (N₀ + k) =
            (140 / 3 : ℝ) * α ^ (N₀ + k + 1) := by
          rw [pow_succ α (N₀ + k)]; dsimp only [γ, α]; ring
        rw [show N₀ + (k + 1) = N₀ + k + 1 by omega, pow_succ γ (N₀ + k)]
        linarith
    have hbern : ∀ N : ℕ, 1 + (N : ℝ) * (27 / 113 : ℝ) ≤ (140 / 113 : ℝ) ^ N := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [pow_succ, Nat.cast_add, Nat.cast_one]
        have h1 := mul_le_mul_of_nonneg_right ih (by norm_num : (0 : ℝ) ≤ 140 / 113)
        nlinarith
    have hC_nn : 0 ≤ C := by
      dsimp only [C, α]
      have hZ0 : 0 ≤ Z_N_minus N₀ := Finset.sum_nonneg (fun _ _ => by positivity)
      positivity
    set Nbig : ℕ := max N₀ (Nat.ceil (5 * (C + 1)) + 1)
    have hlo : (7 : ℝ) ^ Nbig ≤ Z_N_minus Nbig := (h7_le Nbig).2
    have hhi : Z_N_minus Nbig ≤ C * (113 / 20 : ℝ) ^ Nbig := by
      have h1 := hZ_ub Nbig (le_max_left _ _)
      have h2 : (0 : ℝ) ≤ (140 / 3 : ℝ) * α ^ Nbig := by dsimp only [α]; positivity
      dsimp only [γ] at h1; linarith
    have hdiv : (140 / 113 : ℝ) ^ Nbig ≤ C := by
      have hrat : (140 / 113 : ℝ) ^ Nbig = (7 : ℝ) ^ Nbig / (113 / 20 : ℝ) ^ Nbig := by
        rw [← div_pow]; congr 1; norm_num
      rw [hrat, div_le_iff₀ (by positivity)]
      linarith
    have hN_ge : 5 * (C + 1) ≤ (Nbig : ℝ) := by
      have hle : Nat.ceil (5 * (C + 1)) ≤ Nbig := by dsimp only [Nbig]; omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
    linarith [hbern Nbig]
  -- `5n + 1` contrast: `4 * √2 < 13 / 2` and `256 < 3125`
  have h5_wall : 4 * Real.sqrt 2 < (13 / 2 : ℝ) ∧ 2 ^ 8 < 5 ^ 5 := by
    refine ⟨?_, by decide⟩
    have hsq : (4 * Real.sqrt 2) ^ 2 < (13 / 2 : ℝ) ^ 2 := by
      calc (4 * Real.sqrt 2) ^ 2 = 16 * Real.sqrt 2 ^ 2 := by ring
        _ = 16 * 2 := by rw [Real.sq_sqrt (by norm_num)]
        _ < (13 / 2 : ℝ) ^ 2 := by norm_num
    nlinarith [Real.sqrt_nonneg 2]
  exact ⟨h7_le, hH_fails, h5_wall⟩

end Pillar4SignedHarmonicAndTheoremD

/-! ## Section 5: Axiom Audit for All Public Theorems -/

#print axioms aperSeq_weighted_diff_recurrence
#print axioms aperSeq_finite_horizon_quad_lower_bound
#print axioms no_aperSeq_tail
#print axioms aperSeq_two_adic_tschakaloff_irrational
#print axioms affine_spacing_gap_3n1_vs_5n1
#print axioms no_affine_spacing_divergent_tail
#print axioms divergent_shortcut_reciprocal_tail_bound
#print axioms divergent_odd_reciprocal_summable
#print axioms divergent_summable_syrTerm
#print axioms divergent_unconditional_drift_deficit_and_msb_rigidity
#print axioms signed_harmonic_valuation_three_map_separation
#print axioms weighted_parity_sum_eq_eleven_pow
#print axioms weighted_parity_Z_step
#print axioms weighted_parity_ineq_implies_conjecture
#print axioms wave31b_honest_wall

end Collatz.Wave31.DivergentSummabilityAndAffineDefects
