import Collatz.Statement
import Collatz.Theory.SyracuseAndCircuits
import Collatz.Theory.RhinWuTwoLogAndHermitePade
import Collatz.Wave260.TaoFullNaturalDensityOne
import Collatz.Wave261.QuasiPolyTaoRateAndSOLClippedTilt
import Collatz.Wave269.EndToEndShortIntervalE1LAndR1SturmianKill

/-!
# Wave 270 — Simultaneous Peak-Glide + LLN Stopping-Time, All-`δ` Affine-Sturmian & All-`r` Cycles, and `SOL` Binary-Martingale / Near-`2^L` Clipping / Odd-Haar `cos²` Identities

This module formalizes three unconditional pillars in `namespace Collatz.Wave270`:

1. **Pillar 1 (Simultaneous Tao Low-Orbit + Exact LLN Stopping-Time + Sharp `n * g(n)` Peak-Glide + Matching Pareto-1 Lower Bound):**
   Directly on frozen `Collatz.iter`, proves natural-density-`1` simultaneous entry below `f n`
   within `(3 / log (4 / 3) + ε) * log n` steps while staying below `n * g n` at every intermediate
   step, together with the matching `1 / (2 * C)` Pareto-1 lower bound via finite-`Finset`
   truncated `Geom(3/4)` tilting (zero `MeasureTheory`).

2. **Pillar 2 (Unconditional All-`δ` Affine-Sturmian Cycle Exclusion, Zero-Baker Non-Coprime `r = 2` Kill, and Universal All-`r` Continued-Fraction Convergent Gap):**
   - Complete 2-parameter generalization of Steiner (1977): across ALL `K ≥ 2`, ALL `δ ≥ 1`,
     ALL `S' ≥ 1` with `Nat.Coprime K S'` (and general non-constant `¬ K ∣ S'`), ZERO nontrivial
     `δ`-affine-Sturmian positive integer `3x + 1` cycles exist (zero `2^{71}` floor).
   - For `3x - 1`, the ONLY nontrivial `δ`-affine-Sturmian cycle (`K ≥ 2`, coprime) is
     `(K, S) = (2, 3)` (the `{5, 7}` cycle).
   - Zero-Baker exclusion of all primitive `r = 2` near-Sturmian `3x ± 1` cycles with
     `Nat.gcd K S ≥ 2`.
   - Universal all-`r` continued-fraction convergent gap theorem: for every `r ≥ 1`, `K > 5 * r`,
     and `1 ≤ h₁ ≤ K / 2`, there exists `t` (`1 ≤ t ≤ K`) with
     `1 / (r + t) - distInt (t * h₁ / K) ≥ 1 / (66 * r)`.

3. **Pillar 3 (Exact `SOL` Binary-Martingale Spine, Near-`2^L` Clipping Frobenius Collapse, & Zero-Collision Odd-Haar `cos²` Product Identity):**
   - Exact 1-step binary-martingale identity `f_{L+1}(ψ/2) = f_L(ψ)(1 + r_L(ψ))`,
     `f_{L+1}((ψ+1)/2) = f_L(ψ)(1 - r_L(ψ))`, exact Fourier persistence `fhat_{L+1}(2m) = fhat_L(m)`,
     and exact 1-step entropy increment `H_{L+1} - H_L = E[f_L * Φ(r_L)]`.
   - Unconditional full `W × W` Frobenius `Y_+` variance collapse under near-`2^L` clipping
     `M_* = 2^L / W^5`.
   - Exact zero-collision odd-Haar `cos²` product identity
     `(1 / 2^(E - R)) ∑_{z ∈ oddCoset E R s} ∏_i cos(π c_i z / 2^{n_i})^2 = (1 / 2)^m`.

## Honest Scope Statement

These results do **NOT** prove `Collatz.Conjecture`. Arbitrary non-Sturmian cycles and global
convergence of all positive integer trajectories remain open.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 600000

namespace Collatz.Wave270

open scoped BigOperators

/-! ============================================================================================
## PILLAR 1 — UNCONDITIONAL NATURAL-DENSITY-1 SIMULTANEOUS TAO LOW-ORBIT + EXACT LLN
## STOPPING-TIME + SHARP `n * g(n)` PEAK-GLIDE & MATCHING `1 / (2 * C)` PARETO-1 LOWER BOUND
============================================================================================ -/

section Pillar1SimultaneousPeakGlideAndPareto1

open scoped Classical
open Classical
open Filter
open Collatz.Theory
open Collatz.Wave247.UltrametricSyracuseDimension
open Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier
open Collatz.Wave259.UnconditionalLinearL2AndSubPowerNatDensity
open Collatz.Wave260.TaoFullNaturalDensityOne
open Collatz.Wave261.QuasiPolyTaoRateAndSOLClippedTilt

/-! ### Catch #1–#3: Chronological Word Sums, Tight Additive Drift, & Unaccelerated `Collatz.iter` Ceiling -/

/-- Chronological `j`-step suffix of a reversed `k`-step Syracuse word `w : Fin k → ℕ`. -/
def chronSuffix {k : ℕ} (w : Fin k → ℕ) (j : ℕ) (hj : j ≤ k) : Fin j → ℕ :=
  fun r => w ⟨r.val + (k - j), by omega⟩

/-- Chronological partial sum `a_0 + ... + a_{j-1}` of the first `j` Syracuse steps in `w`. -/
def chronSum {k : ℕ} (w : Fin k → ℕ) (j : ℕ) : ℕ :=
  ∑ r : Fin j, if h : r.val < k then w ⟨k - 1 - r.val, by omega⟩ + 1 else 0

/-- Chronological Syracuse multiplier `M_j(w) = 3^j / 2^{chronSum w j}`. -/
noncomputable def chronMult {k : ℕ} (w : Fin k → ℕ) (j : ℕ) : ℝ :=
  (3 : ℝ) ^ j / (2 : ℝ) ^ chronSum w j

private lemma chronSum_zero {k : ℕ} (w : Fin k → ℕ) : chronSum w 0 = 0 := by
  unfold chronSum; simp

private lemma chronMult_zero {k : ℕ} (w : Fin k → ℕ) : chronMult w 0 = 1 := by
  unfold chronMult; rw [chronSum_zero]; simp

private lemma chronSum_snoc_succ {k : ℕ} (u : Fin k → ℕ) (a j : ℕ) (hj : j ≤ k) :
    chronSum (Fin.snoc u a) (j + 1) = (a + 1) + chronSum u j := by
  unfold chronSum
  rw [Fin.sum_univ_succ]
  congr 1
  · have h0 : (0 : Fin (j + 1)).val < k + 1 := by simp
    rw [dite_eq_left h0]
    have hlast : (⟨k + 1 - 1 - (0 : Fin (j + 1)).val, by omega⟩ : Fin (k + 1)) = Fin.last k := by
      ext; simp
    rw [hlast, Fin.snoc_last]
  · refine Finset.sum_congr rfl fun r _ => ?_
    have hr1 : r.succ.val < k + 1 := by simp; omega
    have hr2 : r.val < k := by omega
    rw [dite_eq_left hr1, dite_eq_left hr2]
    have hidx : (⟨k + 1 - 1 - r.succ.val, by omega⟩ : Fin (k + 1)) =
        Fin.castSucc (⟨k - 1 - r.val, by omega⟩ : Fin k) := by
      ext; simp; omega
    rw [hidx, Fin.snoc_castSucc]

private lemma chronMult_snoc_succ {k : ℕ} (u : Fin k → ℕ) (a j : ℕ) (hj : j ≤ k) :
    chronMult (Fin.snoc u a) (j + 1) = ((3 : ℝ) / (2 : ℝ) ^ (a + 1)) * chronMult u j := by
  unfold chronMult
  rw [chronSum_snoc_succ u a j hj, pow_succ', pow_add]
  ring

private lemma chronSum_syrWord (j k n : ℕ) (hj : j ≤ k) (hn : n % 2 = 1) :
    chronSum (syrWord k n) j = wordSum0 (syrWord j n) := by
  induction j generalizing k n with
  | zero =>
    rw [chronSum_zero]; unfold syrWord wordSum0; simp
  | succ j ih =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [syrWord]
    rw [chronSum_snoc_succ _ _ j (by omega), wordSum0_fin_snoc]
    rw [ih k' (syrStep n) (by omega) (syrStep_odd n)]
    ring

private lemma chronSum_self {k : ℕ} (w : Fin k → ℕ) : chronSum w k = wordSum0 w := by
  induction k with
  | zero => rw [chronSum_zero]; unfold wordSum0; simp
  | succ k ih =>
    have hw : w = Fin.snoc (Fin.init w) (w (Fin.last k)) := (Fin.snoc_init_self w).symm
    conv_lhs => rw [hw, chronSum_snoc_succ _ _ k le_rfl, ih]
    conv_rhs => rw [hw, wordSum0_fin_snoc]
    ring

private lemma wordSum0_ge_len {k : ℕ} (w : Fin k → ℕ) : k ≤ wordSum0 w := by
  unfold wordSum0
  calc k = ∑ _i : Fin k, 1 := by simp
    _ ≤ ∑ i : Fin k, (w i + 1) := Finset.sum_le_sum fun _ _ => by omega

/-- Catch #2: Tight cleared-denominator additive-drift bound `wordNum3 w / 2^{S} < (3 / 2)^k`. -/
private lemma two_pow_mul_wordNum3_le {k : ℕ} (w : Fin k → ℕ) :
    2 ^ k * wordNum3 w + 2 ^ (k + wordSum0 w) ≤ 3 ^ k * 2 ^ wordSum0 w := by
  induction k with
  | zero =>
    have hw : w = Fin.elim0 := funext fun i => i.elim0
    subst hw
    have h0 : wordSum0 (Fin.elim0 : Fin 0 → ℕ) = 0 := by unfold wordSum0; simp
    rw [wordNum3_zero, h0]; norm_num
  | succ k ih =>
    have hw : w = Fin.snoc (Fin.init w) (w (Fin.last k)) := (Fin.snoc_init_self w).symm
    set u := Fin.init w
    set a := w (Fin.last k)
    have hih := ih u
    have hlen : k + 1 ≤ wordSum0 w := wordSum0_ge_len w
    have hS : wordSum0 w = wordSum0 u + (a + 1) := by rw [hw, wordSum0_fin_snoc]
    have hN : wordNum3 w = 2 ^ (a + 1) * wordNum3 u + 3 ^ k := by rw [hw, wordNum3_snoc]
    rw [hN, hS]
    have h1 : 2 ^ (k + 1) * (2 ^ (a + 1) * wordNum3 u) + 2 ^ (k + 1 + (wordSum0 u + (a + 1))) ≤
        2 * (3 ^ k * 2 ^ (wordSum0 u + (a + 1))) := by
      have hmul := Nat.mul_le_mul_left (2 * 2 ^ (a + 1)) hih
      calc 2 ^ (k + 1) * (2 ^ (a + 1) * wordNum3 u) + 2 ^ (k + 1 + (wordSum0 u + (a + 1)))
          = 2 * 2 ^ (a + 1) * (2 ^ k * wordNum3 u + 2 ^ (k + wordSum0 u)) := by
              rw [show k + 1 + (wordSum0 u + (a + 1)) = (a + 1) + 1 + (k + wordSum0 u) by omega,
                pow_succ', pow_add, pow_add, pow_one]; ring
        _ ≤ 2 * 2 ^ (a + 1) * (3 ^ k * 2 ^ wordSum0 u) := hmul
        _ = 2 * (3 ^ k * 2 ^ (wordSum0 u + (a + 1))) := by rw [pow_add]; ring
    have h2 : 2 ^ (k + 1) * 3 ^ k ≤ 3 ^ k * 2 ^ (wordSum0 u + (a + 1)) := by
      rw [mul_comm (2 ^ (k + 1))]
      exact Nat.mul_le_mul_left (3 ^ k) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h4 : 3 ^ (k + 1) * 2 ^ (wordSum0 u + (a + 1)) =
        2 * (3 ^ k * 2 ^ (wordSum0 u + (a + 1))) + 3 ^ k * 2 ^ (wordSum0 u + (a + 1)) := by
      rw [pow_succ']; ring
    rw [mul_add, h4]
    omega

private lemma wordNum3_div_two_pow_lt {k : ℕ} (w : Fin k → ℕ) :
    (wordNum3 w : ℝ) / (2 : ℝ) ^ wordSum0 w < (3 / 2 : ℝ) ^ k := by
  have hnat := two_pow_mul_wordNum3_le w
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + wordSum0 w) := by positivity
  have hR : (2 : ℝ) ^ k * (wordNum3 w : ℝ) + (2 : ℝ) ^ (k + wordSum0 w) ≤
      (3 : ℝ) ^ k * (2 : ℝ) ^ wordSum0 w := by exact_mod_cast hnat
  have hlt : (2 : ℝ) ^ k * (wordNum3 w : ℝ) < (3 : ℝ) ^ k * (2 : ℝ) ^ wordSum0 w := by linarith
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma collatz_iter_two_pow_mul (r u : ℕ) :
    Collatz.iter r (2 ^ r * u) = u := by
  induction r generalizing u with
  | zero => simp [Collatz.iter]
  | succ r ih =>
    rw [pow_succ, mul_right_comm, Collatz.iter, Collatz.step]
    have hev : (2 ^ r * u * 2) % 2 = 0 := by omega
    rw [ite_eq_left hev, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    exact ih u

private lemma collatz_iter_halves_le (a u : ℕ) (r : ℕ) (hr : r ≤ a) :
    Collatz.iter r (2 ^ a * u) ≤ 2 ^ a * u := by
  have hval : Collatz.iter r (2 ^ a * u) = 2 ^ (a - r) * u := by
    have hsplit : 2 ^ a * u = 2 ^ r * (2 ^ (a - r) * u) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hr]
    rw [hsplit, collatz_iter_two_pow_mul]
  rw [hval]
  exact Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le a r))

/-- Catch #3: Exact unaccelerated `Collatz.iter` intermediate-step ceiling from odd Syracuse iterates. -/
private lemma collatz_iter_le_of_syrIter_le {k n M : ℕ} (hn : n % 2 = 1)
    (hodd : ∀ j ≤ k, 3 * syrIter j n + 1 ≤ M) :
    ∀ s ≤ k + (syrPath k n).sum, Collatz.iter s n ≤ M := by
  induction k generalizing n with
  | zero =>
    intro s hs
    simp only [syrPath, List.sum_nil, add_zero] at hs
    have hs0 : s = 0 := by omega
    subst hs0
    have h0 := hodd 0 le_rfl
    simp only [Collatz.iter, syrIter] at h0 ⊢
    omega
  | succ k ih =>
    intro s hs
    simp only [syrPath, List.sum_cons] at hs
    by_cases hs0 : s = 0
    · subst hs0
      have h0 := hodd 0 (Nat.zero_le _)
      simp only [Collatz.iter, syrIter] at h0 ⊢; omega
    · by_cases hs_step : s ≤ 1 + syrExp n
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs0
        rw [Collatz.iter, Collatz.step, ite_eq_right (by omega : ¬ n % 2 = 0)]
        rw [← syrStep_factor n]
        have hle := collatz_iter_halves_le (syrExp n) (syrStep n) r (by omega)
        have h0 := hodd 0 (Nat.zero_le _)
        simp only [syrIter] at h0
        exact hle.trans (by rw [syrStep_factor n]; exact h0)
      · have hs_rem : s = (syrExp n + 1) + (s - (syrExp n + 1)) := by omega
        rw [hs_rem, collatz_iter_add_w260, ← syrStep_eq_iter hn]
        refine ih (syrStep_odd n) (fun j hj => ?_) (s - (syrExp n + 1)) (by omega)
        have hj' := hodd (j + 1) (by omega)
        simpa [syrIter] using hj'

/-! ### Finite-`Finset` Syracuse Martingale Doob Inequality (Zero `tsum`, Zero `MeasureTheory`) -/

private def boxWords (k A : ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset (fun _ : Fin k => Finset.range A)

private lemma boxWords_snoc_sum {k A : ℕ} (F : (Fin (k + 1) → ℕ) → ℝ) :
    ∑ w ∈ boxWords (k + 1) A, F w =
      ∑ a ∈ Finset.range A, ∑ u ∈ boxWords k A, F (Fin.snoc u a) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun w _ => (w (Fin.last k), Fin.init w)) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [boxWords, Fintype.mem_piFinset, Finset.mem_range] at hw
    rw [Finset.mem_product, Finset.mem_range, boxWords, Fintype.mem_piFinset]
    exact ⟨hw (Fin.last k), fun i => Finset.mem_range.mpr (hw i.castSucc)⟩
  · intro w₁ _ w₂ _ h
    have ha : w₁ (Fin.last k) = w₂ (Fin.last k) := congrArg Prod.fst h
    have hu : Fin.init w₁ = Fin.init w₂ := congrArg Prod.snd h
    rw [← Fin.snoc_init_self w₁, ← Fin.snoc_init_self w₂, ha, hu]
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, boxWords, Fintype.mem_piFinset] at hp
    refine ⟨Fin.snoc p.2 p.1, ?_, ?_⟩
    · simp only [boxWords, Fintype.mem_piFinset, Finset.mem_range]
      intro i
      refine Fin.lastCases ?_ ?_ i
      · rw [Fin.snoc_last]; exact hp.1
      · intro j; rw [Fin.snoc_castSucc]; exact Finset.mem_range.mp (hp.2 j)
    · refine Prod.ext ?_ ?_
      · simp
      · ext j; simp [Fin.init]
  · intro w _
    dsimp only
    rw [Fin.snoc_init_self]

private lemma sum_boxWords_weight (k A : ℕ) :
    ∑ w ∈ boxWords k A, ((2 : ℝ) ^ wordSum0 w)⁻¹ = (1 - (2 : ℝ)⁻¹ ^ A) ^ k := by
  induction k with
  | zero =>
    have hbox : boxWords 0 A = {Fin.elim0} := by
      ext w; simp only [boxWords, Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0, fun _ i => i.elim0⟩
    rw [hbox, Finset.sum_singleton]
    have h0 : wordSum0 (Fin.elim0 : Fin 0 → ℕ) = 0 := by unfold wordSum0; simp
    rw [h0]; simp
  | succ k ih =>
    rw [boxWords_snoc_sum]
    have hstep : ∀ a ∈ Finset.range A,
        ∑ u ∈ boxWords k A, ((2 : ℝ) ^ wordSum0 (Fin.snoc u a))⁻¹ =
          ((2 : ℝ) ^ (a + 1))⁻¹ * (1 - (2 : ℝ)⁻¹ ^ A) ^ k := by
      intro a _
      have hrew : ∀ u : Fin k → ℕ,
          ((2 : ℝ) ^ wordSum0 (Fin.snoc u a))⁻¹ = ((2 : ℝ) ^ (a + 1))⁻¹ * ((2 : ℝ) ^ wordSum0 u)⁻¹ := by
        intro u; rw [wordSum0_fin_snoc, pow_add, mul_inv, mul_comm]
      simp_rw [hrew, ← Finset.mul_sum, ih]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul, pow_succ']
    congr 1
    have hgeom : ∑ a ∈ Finset.range A, ((2 : ℝ) ^ (a + 1))⁻¹ = 1 - (2 : ℝ)⁻¹ ^ A := by
      have h1 : ∀ a : ℕ, ((2 : ℝ) ^ (a + 1))⁻¹ = (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ a := by
        intro a; rw [pow_succ', mul_inv, inv_pow]; ring
      simp_rw [h1, ← Finset.mul_sum, geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
      ring
    exact hgeom

private lemma sum_tilted_step_le_one (A : ℕ) :
    ∑ a ∈ Finset.range A, ((2 : ℝ) ^ (a + 1))⁻¹ * ((3 : ℝ) / (2 : ℝ) ^ (a + 1)) ≤ 1 := by
  have h1 : ∀ a : ℕ, ((2 : ℝ) ^ (a + 1))⁻¹ * ((3 : ℝ) / (2 : ℝ) ^ (a + 1)) =
      (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ a := by
    intro a; rw [pow_succ', div_eq_mul_inv, ← mul_assoc, mul_comm _ (3 : ℝ), mul_assoc]
    have h4 : (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ = 1 / 4 := by norm_num
    have h4a : ((2 : ℝ) ^ a)⁻¹ * ((2 : ℝ) ^ a)⁻¹ = (1 / 4 : ℝ) ^ a := by
      rw [← mul_inv, ← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num, one_div, inv_pow]
    have : ((2 : ℝ) * (2 : ℝ) ^ a)⁻¹ = (2 : ℝ)⁻¹ * ((2 : ℝ) ^ a)⁻¹ := mul_inv _ _
    rw [this]; linear_combination 3 * (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ * h4a + 3 * (1 / 4 : ℝ) ^ a * h4
  simp_rw [h1, ← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
  have hsimp : (3 / 4 : ℝ) * (((1 / 4 : ℝ) ^ A - 1) / (1 / 4 - 1)) = 1 - (1 / 4 : ℝ) ^ A := by ring
  rw [hsimp]
  have hnn : 0 ≤ (1 / 4 : ℝ) ^ A := by positivity
  linarith

/-- Pure finite-`Finset` Doob maximal inequality for the Syracuse supermartingale on `boxWords k A`. -/
private lemma finite_doob_syracuse_box (k A : ℕ) (c lam : ℝ) (hc : 0 < c) (hlam : 0 < lam) :
    ∑ w ∈ (boxWords k A).filter (fun w => ∃ j ≤ k, lam < c * chronMult w j),
      ((2 : ℝ) ^ wordSum0 w)⁻¹ ≤ c / lam := by
  induction k generalizing c with
  | zero =>
    by_cases hhit : lam < c
    · refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans ?_
      rw [sum_boxWords_weight]; simp only [pow_zero]
      exact (one_le_div hlam).mpr hhit.le
    · refine (Finset.sum_eq_zero fun w hw => False.elim ?_).le.trans (by positivity)
      obtain ⟨j, hj, hlt⟩ := (Finset.mem_filter.mp hw).2
      have hj0 : j = 0 := by omega
      subst hj0; rw [chronMult_zero, mul_one] at hlt; exact hhit hlt
  | succ k ih =>
    by_cases hhit : lam < c
    · calc ∑ w ∈ (boxWords (k + 1) A).filter (fun w => ∃ j ≤ k + 1, lam < c * chronMult w j),
              ((2 : ℝ) ^ wordSum0 w)⁻¹
          ≤ ∑ w ∈ boxWords (k + 1) A, ((2 : ℝ) ^ wordSum0 w)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ = (1 - (2 : ℝ)⁻¹ ^ A) ^ (k + 1) := sum_boxWords_weight (k + 1) A
        _ ≤ 1 := by
            have h0 : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ A := by
              have : (2 : ℝ)⁻¹ ^ A ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
              linarith
            have h1 : 1 - (2 : ℝ)⁻¹ ^ A ≤ 1 := by linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ A by positivity]
            exact pow_le_one₀ h0 h1
        _ ≤ c / lam := (one_le_div hlam).mpr hhit.le
    · push Not at hhit
      rw [Finset.sum_filter, boxWords_snoc_sum]
      have hstep : ∀ a ∈ Finset.range A,
          ∑ u ∈ boxWords k A,
            (if ∃ j ≤ k + 1, lam < c * chronMult (Fin.snoc u a) j then
              ((2 : ℝ) ^ wordSum0 (Fin.snoc u a))⁻¹ else 0) ≤
          ((2 : ℝ) ^ (a + 1))⁻¹ * ((c * ((3 : ℝ) / (2 : ℝ) ^ (a + 1))) / lam) := by
        intro a _
        have hiff : ∀ u : Fin k → ℕ,
            (∃ j ≤ k + 1, lam < c * chronMult (Fin.snoc u a) j) ↔
              (∃ j ≤ k, lam < (c * ((3 : ℝ) / (2 : ℝ) ^ (a + 1))) * chronMult u j) := by
          intro u; constructor
          · rintro ⟨j, hj, hlt⟩
            cases j with
            | zero => rw [chronMult_zero, mul_one] at hlt; linarith
            | succ j =>
              rw [chronMult_snoc_succ u a j (by omega), ← mul_assoc] at hlt
              exact ⟨j, by omega, hlt⟩
          · rintro ⟨j, hj, hlt⟩
            refine ⟨j + 1, by omega, ?_⟩
            rw [chronMult_snoc_succ u a j hj, ← mul_assoc]; exact hlt
        have hrew : ∀ u : Fin k → ℕ,
            (if ∃ j ≤ k + 1, lam < c * chronMult (Fin.snoc u a) j then
              ((2 : ℝ) ^ wordSum0 (Fin.snoc u a))⁻¹ else 0) =
            ((2 : ℝ) ^ (a + 1))⁻¹ *
              (if ∃ j ≤ k, lam < (c * ((3 : ℝ) / (2 : ℝ) ^ (a + 1))) * chronMult u j then
                ((2 : ℝ) ^ wordSum0 u)⁻¹ else 0) := by
          intro u
          by_cases h : ∃ j ≤ k, lam < (c * ((3 : ℝ) / (2 : ℝ) ^ (a + 1))) * chronMult u j
          · rw [ite_eq_left ((hiff u).mpr h), ite_eq_left h, wordSum0_fin_snoc, pow_add, mul_inv, mul_comm]
          · rw [ite_eq_right (mt (hiff u).mp h), ite_eq_right h, mul_zero]
        simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_filter]
        exact mul_le_mul_of_nonneg_left (ih (c * ((3 : ℝ) / (2 : ℝ) ^ (a + 1))) (by positivity)) (by positivity)
      calc ∑ a ∈ Finset.range A, ∑ u ∈ boxWords k A,
              (if ∃ j ≤ k + 1, lam < c * chronMult (Fin.snoc u a) j then
                ((2 : ℝ) ^ wordSum0 (Fin.snoc u a))⁻¹ else 0)
          ≤ ∑ a ∈ Finset.range A,
              ((2 : ℝ) ^ (a + 1))⁻¹ * ((c * ((3 : ℝ) / (2 : ℝ) ^ (a + 1))) / lam) :=
            Finset.sum_le_sum hstep
        _ = (c / lam) * ∑ a ∈ Finset.range A, ((2 : ℝ) ^ (a + 1))⁻¹ * ((3 : ℝ) / (2 : ℝ) ^ (a + 1)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        _ ≤ (c / lam) * 1 := mul_le_mul_of_nonneg_left (sum_tilted_step_le_one A) (by positivity)
        _ = c / lam := mul_one _

/-- Doob's maximal inequality summed over slices `S ∈ [k, 3 * k]` (all words fit inside `boxWords k (3 * k)`). -/
private lemma finite_doob_syracuse_slices (k : ℕ) (lam : ℝ) (hlam : 0 < lam) :
    ∑ S ∈ Finset.Icc k (3 * k),
      ∑ _w ∈ (sliceFinset k S).filter (fun w => ∃ j ≤ k, lam < chronMult w j),
        ((2 : ℝ) ^ S)⁻¹ ≤ 1 / lam := by
  have hdisj : Set.PairwiseDisjoint (Finset.Icc k (3 * k) : Set ℕ)
      (fun S => (sliceFinset k S).filter (fun w => ∃ j ≤ k, lam < chronMult w j)) := by
    intro S₁ _ S₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have h1 := mem_sliceFinset_iff.mp (Finset.mem_filter.mp hw1).1
    have h2 := mem_sliceFinset_iff.mp (Finset.mem_filter.mp hw2).1
    exact hne (h1.symm.trans h2)
  have heq : ∑ S ∈ Finset.Icc k (3 * k),
        ∑ w ∈ (sliceFinset k S).filter (fun w => ∃ j ≤ k, lam < chronMult w j), ((2 : ℝ) ^ S)⁻¹ =
      ∑ w ∈ (Finset.Icc k (3 * k)).biUnion
        (fun S => (sliceFinset k S).filter (fun w => ∃ j ≤ k, lam < chronMult w j)),
        ((2 : ℝ) ^ wordSum0 w)⁻¹ := by
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun w hw => ?_
    rw [mem_sliceFinset_iff.mp (Finset.mem_filter.mp hw).1]
  rw [heq]
  have hsub : (Finset.Icc k (3 * k)).biUnion
        (fun S => (sliceFinset k S).filter (fun w => ∃ j ≤ k, lam < chronMult w j)) ⊆
      (boxWords k (3 * k)).filter (fun w => ∃ j ≤ k, lam < 1 * chronMult w j) := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨S, hS, hwS⟩
    have hS_le : S ≤ 3 * k := (Finset.mem_Icc.mp hS).2
    have hw_sum : wordSum0 w = S := mem_sliceFinset_iff.mp (Finset.mem_filter.mp hwS).1
    have hw_hit := (Finset.mem_filter.mp hwS).2
    refine Finset.mem_filter.mpr ⟨?_, by simpa only [one_mul] using hw_hit⟩
    simp only [boxWords, Fintype.mem_piFinset, Finset.mem_range]
    intro i
    have hle : w i + 1 ≤ wordSum0 w := Finset.single_le_sum (f := fun j : Fin k => w j + 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
    (finite_doob_syracuse_box k (3 * k) 1 lam one_pos hlam)

/-! ### Tight-Window Geometric Chernoff Bound (`δ ∈ (0, 1/2]`) -/

/-- Tight linear window `G_k(δ) = {S ≤ 3k : (2 - δ) k ≤ S ≤ (2 + δ) k}`. -/
noncomputable def tightWindow (k : ℕ) (δ : ℝ) : Finset ℕ :=
  (Finset.range (3 * k + 1)).filter (fun S => (2 - δ) * (k : ℝ) ≤ (S : ℝ) ∧ (S : ℝ) ≤ (2 + δ) * (k : ℝ))

private lemma exp_neg_le_quad_w270 {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hg0 : g 0 = 0 := by dsimp [g]; simp
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((continuous_const.sub continuous_id).add ((continuous_pow 2).div_const 2)).sub
        (Real.continuous_exp.comp continuous_neg) |>.continuousOn
    · intro t _
      have h1 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + t) t := by
        have ha : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (-1) t := by
          simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
        have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          have h := (hasDerivAt_pow 2 t).div_const 2
          convert h using 1; ring
        exact ha.add hb
      have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id' t).neg.exp
      exact (h1.sub h2).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have h1 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + t) t := by
        have ha : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (-1) t := by
          simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
        have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          have h := (hasDerivAt_pow 2 t).div_const 2
          convert h using 1; ring
        exact ha.add hb
      have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id' t).neg.exp
      have hg' : HasDerivAt g ((-1 + t) - (-Real.exp (-t))) t := h1.sub h2
      rw [hg'.deriv]
      have hexp := Real.add_one_le_exp (-t)
      linarith
  have hge := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  rw [hg0] at hge; dsimp [g] at hge; linarith

private lemma exp_le_cubic_small_w270 {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 8) :
    Real.exp y ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 4 := by
  have h := Real.exp_bound (x := y) (n := 3) (by rw [abs_of_nonneg hy0]; linarith) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  simp only [zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat, Nat.succ_eq_add_one, Nat.cast_add, abs_of_nonneg hy0] at h
  have h3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h3] at h
  have hle : Real.exp y - (1 + y + y ^ 2 / 2) ≤ y ^ 3 * ((3 + 1) / (6 * 3)) := (le_abs_self _).trans h
  have hcoef : y ^ 3 * ((3 + 1 : ℝ) / (6 * 3)) ≤ y ^ 3 / 4 := by
    have : 0 ≤ y ^ 3 := by positivity
    nlinarith
  linarith

private lemma sum_boxWords_mgf (k A : ℕ) (r : ℝ) :
    ∑ w ∈ boxWords k A, r ^ wordSum0 w = (∑ a ∈ Finset.range A, r ^ (a + 1)) ^ k := by
  induction k with
  | zero =>
    have hbox : boxWords 0 A = {Fin.elim0} := by
      ext w; simp only [boxWords, Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0, fun _ i => i.elim0⟩
    rw [hbox, Finset.sum_singleton]
    have h0 : wordSum0 (Fin.elim0 : Fin 0 → ℕ) = 0 := by unfold wordSum0; simp
    rw [h0, pow_zero, pow_zero]
  | succ k ih =>
    rw [boxWords_snoc_sum]
    have hstep : ∀ a ∈ Finset.range A,
        ∑ u ∈ boxWords k A, r ^ wordSum0 (Fin.snoc u a) =
          r ^ (a + 1) * (∑ b ∈ Finset.range A, r ^ (b + 1)) ^ k := by
      intro a _
      have hrew : ∀ u : Fin k → ℕ, r ^ wordSum0 (Fin.snoc u a) = r ^ (a + 1) * r ^ wordSum0 u := by
        intro u; rw [wordSum0_fin_snoc, pow_add, mul_comm]
      simp_rw [hrew, ← Finset.mul_sum, ih]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul, pow_succ']

/-- Tight-window geometric Chernoff tail: for all `k ≥ 1` and `0 < δ ≤ 1 / 2`,
`1 - ∑_{S ∈ tightWindow k δ} sliceProb k S ≤ 2 * exp(-(δ^2 / 8) * k)`. -/
private lemma tight_window_geom_chernoff (k : ℕ) (_hk : 1 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    1 - ∑ S ∈ tightWindow k δ, sliceProb k S ≤ 2 * Real.exp (-(δ ^ 2 / 8) * (k : ℝ)) := by
  set x : ℝ := δ / 4
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 8 := by dsimp [x]; linarith
  -- Upper MGF step bound: `exp(-(2 + δ) x) / (2 exp(-x) - 1) ≤ exp(-2 x^2)`.
  have h2em_pos : 0 < 2 * Real.exp (-x) - 1 := by
    have h1 := Real.add_one_le_exp (-x); linarith
  have hmgf_hi : Real.exp (-(2 + δ) * x) * (1 / (2 * Real.exp (-x) - 1)) ≤ Real.exp (-2 * x ^ 2) := by
    rw [mul_one_div, div_le_iff₀ h2em_pos]
    have hsum : Real.exp x + Real.exp (-x - 2 * x ^ 2) ≤ 2 := by
      have h1 := exp_le_cubic_small_w270 hx0.le hx1
      have h2 := exp_neg_le_quad_w270 (show 0 ≤ x + 2 * x ^ 2 by positivity)
      rw [show -(x + 2 * x ^ 2) = -x - 2 * x ^ 2 by ring] at h2
      have hpoly : 1 + x + x ^ 2 / 2 + x ^ 3 / 4 + (1 - (x + 2 * x ^ 2) + (x + 2 * x ^ 2) ^ 2 / 2) =
          2 - x ^ 2 * (1 - 9 / 4 * x - 2 * x ^ 2) := by ring
      have hfac : 0 ≤ 1 - 9 / 4 * x - 2 * x ^ 2 := by nlinarith
      have hprod : 0 ≤ x ^ 2 * (1 - 9 / 4 * x - 2 * x ^ 2) := mul_nonneg (sq_nonneg x) hfac
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum (Real.exp_pos (-x - 2 * x ^ 2)).le
    have hmul2 := mul_le_mul_of_nonneg_left hsum (Real.exp_pos (-x)).le
    rw [mul_add, ← Real.exp_add, ← Real.exp_add] at hmul2
    have he1 : -x + x = 0 := by ring
    have he2 : -x + (-x - 2 * x ^ 2) = -2 * x - 2 * x ^ 2 := by ring
    rw [he1, Real.exp_zero, he2] at hmul2
    have h1 : Real.exp (-2 * x - 2 * x ^ 2) ≤ 2 * Real.exp (-x) - 1 := by linarith
    have hmul3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-2 * x ^ 2)).le
    have hcomb : Real.exp (-2 * x ^ 2) * Real.exp (-2 * x - 2 * x ^ 2) = Real.exp (-(2 + δ) * x) := by
      rw [← Real.exp_add]; congr 1; dsimp [x]; ring
    rw [hcomb] at hmul3; exact hmul3
  -- Lower MGF step bound: `exp((2 - δ) x) / (2 exp(x) - 1) ≤ exp(-2 x^2)`.
  have h2ep_pos : 0 < 2 * Real.exp x - 1 := by
    have h1 := Real.add_one_le_exp x; linarith
  have hmgf_lo : Real.exp ((2 - δ) * x) * (1 / (2 * Real.exp x - 1)) ≤ Real.exp (-2 * x ^ 2) := by
    rw [mul_one_div, div_le_iff₀ h2ep_pos]
    have hsum : Real.exp (-x) + Real.exp (x - 2 * x ^ 2) ≤ 2 := by
      have h1 := exp_neg_le_quad_w270 hx0.le
      have hy0 : 0 ≤ x - 2 * x ^ 2 := by nlinarith
      have hy1 : x - 2 * x ^ 2 ≤ 1 / 8 := by nlinarith
      have h2 := exp_le_cubic_small_w270 hy0 hy1
      nlinarith [sq_nonneg x]
    have hmul2 := mul_le_mul_of_nonneg_left hsum (Real.exp_pos x).le
    rw [mul_add, ← Real.exp_add, ← Real.exp_add] at hmul2
    have he1 : x + -x = 0 := by ring
    have he2 : x + (x - 2 * x ^ 2) = 2 * x - 2 * x ^ 2 := by ring
    rw [he1, Real.exp_zero, he2] at hmul2
    have h1 : Real.exp (2 * x - 2 * x ^ 2) ≤ 2 * Real.exp x - 1 := by linarith
    have hmul3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-2 * x ^ 2)).le
    have hcomb : Real.exp (-2 * x ^ 2) * Real.exp (2 * x - 2 * x ^ 2) = Real.exp ((2 - δ) * x) := by
      rw [← Real.exp_add]; congr 1; dsimp [x]; ring
    linarith
  -- For every `A ≥ 3 * k + 1`, bound `(1 - 2^{-A})^k - ∑_{S ∈ tightWindow} sliceProb k S ≤ 2 * exp(-δ^2 k / 8)`.
  have hbox_bd : ∀ A : ℕ, 3 * k + 1 ≤ A →
      (1 - (2 : ℝ)⁻¹ ^ A) ^ k - ∑ S ∈ tightWindow k δ, sliceProb k S ≤
        2 * Real.exp (-(δ ^ 2 / 8) * (k : ℝ)) := by
    intro A hA
    have htot := sum_boxWords_weight k A
    have hsplit : ∑ w ∈ boxWords k A, ((2 : ℝ) ^ wordSum0 w)⁻¹ =
        (∑ w ∈ (boxWords k A).filter (fun w => wordSum0 w ∈ tightWindow k δ), ((2 : ℝ) ^ wordSum0 w)⁻¹) +
        (∑ w ∈ (boxWords k A).filter (fun w => wordSum0 w ∉ tightWindow k δ), ((2 : ℝ) ^ wordSum0 w)⁻¹) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hin_eq : ∑ w ∈ (boxWords k A).filter (fun w => wordSum0 w ∈ tightWindow k δ), ((2 : ℝ) ^ wordSum0 w)⁻¹ =
        ∑ S ∈ tightWindow k δ, sliceProb k S := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := wordSum0) (t := tightWindow k δ)
        (fun w hw => (Finset.mem_filter.mp hw).2)]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hS_lt : S < 3 * k + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hS).1
      have hflt : ((boxWords k A).filter (fun w => wordSum0 w ∈ tightWindow k δ)).filter (fun w => wordSum0 w = S) =
          sliceFinset k S := by
        ext w; simp only [Finset.mem_filter, mem_sliceFinset_iff]
        constructor
        · rintro ⟨⟨_, _⟩, h⟩; exact h
        · intro h
          refine ⟨⟨?_, h ▸ hS⟩, h⟩
          simp only [boxWords, Fintype.mem_piFinset, Finset.mem_range]
          intro i
          have hle : w i + 1 ≤ wordSum0 w := Finset.single_le_sum (f := fun j : Fin k => w j + 1)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
      rw [hflt]; unfold sliceProb
      refine Finset.sum_congr rfl fun w hw => by rw [mem_sliceFinset_iff.mp hw]
    -- Split outside `tightWindow k δ` into upper (`S > (2 + δ) k`) and lower (`S < (2 - δ) k`).
    have hout_le : ∑ w ∈ (boxWords k A).filter (fun w => wordSum0 w ∉ tightWindow k δ), ((2 : ℝ) ^ wordSum0 w)⁻¹ ≤
        (∑ w ∈ (boxWords k A).filter (fun w => (2 + δ) * (k : ℝ) < (wordSum0 w : ℝ)), ((2 : ℝ) ^ wordSum0 w)⁻¹) +
        (∑ w ∈ (boxWords k A).filter (fun w => (wordSum0 w : ℝ) < (2 - δ) * (k : ℝ)), ((2 : ℝ) ^ wordSum0 w)⁻¹) := by
      have hsub : (boxWords k A).filter (fun w => wordSum0 w ∉ tightWindow k δ) ⊆
          ((boxWords k A).filter (fun w => (2 + δ) * (k : ℝ) < (wordSum0 w : ℝ))) ∪
          ((boxWords k A).filter (fun w => (wordSum0 w : ℝ) < (2 - δ) * (k : ℝ))) := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_union] at hw ⊢
        rcases hw with ⟨hwB, hnot⟩
        by_cases hhi : (2 + δ) * (k : ℝ) < (wordSum0 w : ℝ)
        · exact Or.inl ⟨hwB, hhi⟩
        · push Not at hhi
          have hS_le : wordSum0 w < 3 * k + 1 := by
            have : (wordSum0 w : ℝ) ≤ (5 / 2 : ℝ) * (k : ℝ) := by nlinarith
            have : (wordSum0 w : ℝ) < (3 * k + 1 : ℕ) := by push_cast; linarith
            exact_mod_cast this
          have hlo : (wordSum0 w : ℝ) < (2 - δ) * (k : ℝ) := by
            by_contra hge; push Not at hge
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hS_le, hge, hhi⟩)
          exact Or.inr ⟨hwB, hlo⟩
      calc _ ≤ ∑ w ∈ ((boxWords k A).filter (fun w => (2 + δ) * (k : ℝ) < (wordSum0 w : ℝ))) ∪
                ((boxWords k A).filter (fun w => (wordSum0 w : ℝ) < (2 - δ) * (k : ℝ))),
              ((2 : ℝ) ^ wordSum0 w)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ _ := by
            have hui := Finset.sum_union_inter
              (s₁ := (boxWords k A).filter (fun w => (2 + δ) * (k : ℝ) < (wordSum0 w : ℝ)))
              (s₂ := (boxWords k A).filter (fun w => (wordSum0 w : ℝ) < (2 - δ) * (k : ℝ)))
              (f := fun w => ((2 : ℝ) ^ wordSum0 w)⁻¹)
            have hnn : 0 ≤ ∑ w ∈ ((boxWords k A).filter (fun w => (2 + δ) * (k : ℝ) < (wordSum0 w : ℝ))) ∩
                ((boxWords k A).filter (fun w => (wordSum0 w : ℝ) < (2 - δ) * (k : ℝ))),
                ((2 : ℝ) ^ wordSum0 w)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
            linarith
    -- Upper tail via Markov with `exp(x * (S - (2 + δ) k))`.
    have hhi_le : ∑ w ∈ (boxWords k A).filter (fun w => (2 + δ) * (k : ℝ) < (wordSum0 w : ℝ)),
          ((2 : ℝ) ^ wordSum0 w)⁻¹ ≤ Real.exp (-(δ ^ 2 / 8) * (k : ℝ)) := by
      have hmk : ∑ w ∈ (boxWords k A).filter (fun w => (2 + δ) * (k : ℝ) < (wordSum0 w : ℝ)),
            ((2 : ℝ) ^ wordSum0 w)⁻¹ ≤
          Real.exp (-(2 + δ) * x * (k : ℝ)) * ∑ w ∈ boxWords k A, (Real.exp x / 2) ^ wordSum0 w := by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun w hw => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
        have hgt := (Finset.mem_filter.mp hw).2
        have hexp_ge1 : 1 ≤ Real.exp (-(2 + δ) * x * (k : ℝ)) * (Real.exp x) ^ wordSum0 w := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
        calc ((2 : ℝ) ^ wordSum0 w)⁻¹ = 1 * ((2 : ℝ) ^ wordSum0 w)⁻¹ := (one_mul _).symm
          _ ≤ (Real.exp (-(2 + δ) * x * (k : ℝ)) * (Real.exp x) ^ wordSum0 w) * ((2 : ℝ) ^ wordSum0 w)⁻¹ :=
              mul_le_mul_of_nonneg_right hexp_ge1 (by positivity)
          _ = Real.exp (-(2 + δ) * x * (k : ℝ)) * (Real.exp x / 2) ^ wordSum0 w := by
              rw [div_pow, div_eq_mul_inv]; ring
      rw [sum_boxWords_mgf] at hmk
      have hr_lt1 : Real.exp x / 2 < 1 := by
        have := exp_le_cubic_small_w270 hx0.le hx1; nlinarith
      have hgeo : ∑ a ∈ Finset.range A, (Real.exp x / 2) ^ (a + 1) ≤ 1 / (2 * Real.exp (-x) - 1) := by
        have h1 : ∀ a : ℕ, (Real.exp x / 2) ^ (a + 1) = (Real.exp x / 2) * (Real.exp x / 2) ^ a := fun a => pow_succ' _ _
        simp_rw [h1, ← Finset.mul_sum, geom_sum_eq hr_lt1.ne]
        have hq : ((Real.exp x / 2) ^ A - 1) / (Real.exp x / 2 - 1) ≤ 1 / (1 - Real.exp x / 2) := by
          have hneg : ((Real.exp x / 2) ^ A - 1) / (Real.exp x / 2 - 1) =
              (1 - (Real.exp x / 2) ^ A) / (1 - Real.exp x / 2) := by
            rw [← neg_div_neg_eq, neg_sub, neg_sub]
          rw [hneg]
          exact div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (Real.exp x / 2) ^ A by positivity]) (by linarith)
        have heq : (Real.exp x / 2) * (1 / (1 - Real.exp x / 2)) = 1 / (2 * Real.exp (-x) - 1) := by
          have hex : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          rw [div_mul_div_comm, mul_one, div_eq_div_iff (by linarith) h2em_pos.ne']
          linear_combination 2 * hex
        calc _ ≤ (Real.exp x / 2) * (1 / (1 - Real.exp x / 2)) := mul_le_mul_of_nonneg_left hq (by positivity)
          _ = 1 / (2 * Real.exp (-x) - 1) := heq
      calc _ ≤ Real.exp (-(2 + δ) * x * (k : ℝ)) * (1 / (2 * Real.exp (-x) - 1)) ^ k :=
            hmk.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hgeo k) (by positivity))
        _ = (Real.exp (-(2 + δ) * x) * (1 / (2 * Real.exp (-x) - 1))) ^ k := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        _ ≤ (Real.exp (-2 * x ^ 2)) ^ k := pow_le_pow_left₀ (by positivity) hmgf_hi k
        _ = Real.exp (-(δ ^ 2 / 8) * (k : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; dsimp [x]; ring
    -- Lower tail via Markov with `exp(x * ((2 - δ) k - S))`.
    have hlo_le : ∑ w ∈ (boxWords k A).filter (fun w => (wordSum0 w : ℝ) < (2 - δ) * (k : ℝ)),
          ((2 : ℝ) ^ wordSum0 w)⁻¹ ≤ Real.exp (-(δ ^ 2 / 8) * (k : ℝ)) := by
      have hmk : ∑ w ∈ (boxWords k A).filter (fun w => (wordSum0 w : ℝ) < (2 - δ) * (k : ℝ)),
            ((2 : ℝ) ^ wordSum0 w)⁻¹ ≤
          Real.exp ((2 - δ) * x * (k : ℝ)) * ∑ w ∈ boxWords k A, (Real.exp (-x) / 2) ^ wordSum0 w := by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun w hw => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
        have hlt := (Finset.mem_filter.mp hw).2
        have hexp_ge1 : 1 ≤ Real.exp ((2 - δ) * x * (k : ℝ)) * (Real.exp (-x)) ^ wordSum0 w := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
        calc ((2 : ℝ) ^ wordSum0 w)⁻¹ = 1 * ((2 : ℝ) ^ wordSum0 w)⁻¹ := (one_mul _).symm
          _ ≤ (Real.exp ((2 - δ) * x * (k : ℝ)) * (Real.exp (-x)) ^ wordSum0 w) * ((2 : ℝ) ^ wordSum0 w)⁻¹ :=
              mul_le_mul_of_nonneg_right hexp_ge1 (by positivity)
          _ = Real.exp ((2 - δ) * x * (k : ℝ)) * (Real.exp (-x) / 2) ^ wordSum0 w := by
              rw [div_pow, div_eq_mul_inv]; ring
      rw [sum_boxWords_mgf] at hmk
      have hr_lt1 : Real.exp (-x) / 2 < 1 := by
        have := exp_neg_le_quad_w270 hx0.le; nlinarith
      have hgeo : ∑ a ∈ Finset.range A, (Real.exp (-x) / 2) ^ (a + 1) ≤ 1 / (2 * Real.exp x - 1) := by
        have h1 : ∀ a : ℕ, (Real.exp (-x) / 2) ^ (a + 1) = (Real.exp (-x) / 2) * (Real.exp (-x) / 2) ^ a := fun a => pow_succ' _ _
        simp_rw [h1, ← Finset.mul_sum, geom_sum_eq hr_lt1.ne]
        have hq : ((Real.exp (-x) / 2) ^ A - 1) / (Real.exp (-x) / 2 - 1) ≤ 1 / (1 - Real.exp (-x) / 2) := by
          have hneg : ((Real.exp (-x) / 2) ^ A - 1) / (Real.exp (-x) / 2 - 1) =
              (1 - (Real.exp (-x) / 2) ^ A) / (1 - Real.exp (-x) / 2) := by
            rw [← neg_div_neg_eq, neg_sub, neg_sub]
          rw [hneg]
          exact div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (Real.exp (-x) / 2) ^ A by positivity]) (by linarith)
        have heq : (Real.exp (-x) / 2) * (1 / (1 - Real.exp (-x) / 2)) = 1 / (2 * Real.exp x - 1) := by
          have hex : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          rw [div_mul_div_comm, mul_one, div_eq_div_iff (by linarith) h2ep_pos.ne']
          linear_combination 2 * hex
        calc _ ≤ (Real.exp (-x) / 2) * (1 / (1 - Real.exp (-x) / 2)) := mul_le_mul_of_nonneg_left hq (by positivity)
          _ = 1 / (2 * Real.exp x - 1) := heq
      calc _ ≤ Real.exp ((2 - δ) * x * (k : ℝ)) * (1 / (2 * Real.exp x - 1)) ^ k :=
            hmk.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hgeo k) (by positivity))
        _ = (Real.exp ((2 - δ) * x) * (1 / (2 * Real.exp x - 1))) ^ k := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        _ ≤ (Real.exp (-2 * x ^ 2)) ^ k := pow_le_pow_left₀ (by positivity) hmgf_lo k
        _ = Real.exp (-(δ ^ 2 / 8) * (k : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; dsimp [x]; ring
    linarith
  -- Pass `A → ∞` using `(1 - (2:ℝ)⁻¹ ^ A) ^ k → 1`.
  have htend : Filter.Tendsto (fun A : ℕ => (1 - (2 : ℝ)⁻¹ ^ A) ^ k - ∑ S ∈ tightWindow k δ, sliceProb k S)
      Filter.atTop (nhds (1 - ∑ S ∈ tightWindow k δ, sliceProb k S)) := by
    have h0 : Filter.Tendsto (fun A : ℕ => (2 : ℝ)⁻¹ ^ A) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h1 : Filter.Tendsto (fun A : ℕ => 1 - (2 : ℝ)⁻¹ ^ A) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub h0
    have h2 : Filter.Tendsto (fun A : ℕ => (1 - (2 : ℝ)⁻¹ ^ A) ^ k) Filter.atTop (nhds 1) := by
      simpa using h1.pow k
    exact h2.sub tendsto_const_nhds
  exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨3 * k + 1, hbox_bd⟩)

/-! ### Catch #4 & #6: Unified Concave Piecewise-Linear Budget `T_bud` & Companion `card_word_total_le` -/

/-- Exact LLN step-rate coefficient `(3 + δ) / (log(4/3) - δ log 2)`. -/
noncomputable def alphaTot (δ : ℝ) : ℝ :=
  (3 + δ) / (Real.log (4 / 3) - δ * Real.log 2)

/-- Catch #4: Single unified concave piecewise-linear total-step budget `T_bud(Z_*, δ, Z)`. -/
noncomputable def T_bud (Z_star δ Z : ℝ) : ℝ :=
  if Z ≤ Z_star then alphaTot (1 / 20) * max 0 (Real.log Z)
  else alphaTot (1 / 20) * max 0 (Real.log Z_star) + alphaTot δ * (Real.log Z - Real.log Z_star)

private lemma log_four_thirds_bounds_w270 : (27 / 100 : ℝ) < Real.log (4 / 3) ∧ Real.log (4 / 3) < 29 / 100 := by
  have hl2_lo : (693 / 1000 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hl2_hi : Real.log 2 < 694 / 1000 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have h3b := log2_three_bounds
  have hl3_hi : Real.log 3 < (8 / 5 : ℝ) * Real.log 2 := by
    unfold log2 at h3b; exact (div_lt_iff₀ (Real.log_pos (by norm_num))).mp h3b.2
  have hl3_lo : (19 / 12 : ℝ) * Real.log 2 < Real.log 3 := by
    unfold log2 at h3b; exact (lt_div_iff₀ (Real.log_pos (by norm_num))).mp h3b.1
  have hrew : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  rw [hrew]; constructor <;> linarith

private lemma alphaTot_pos_and_mono {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 20) :
    0 < alphaTot δ ∧ alphaTot δ ≤ alphaTot (1 / 20) := by
  have ⟨hl43_lo, _⟩ := log_four_thirds_bounds_w270
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2_hi : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hd1 : 0 < Real.log (4 / 3) - δ * Real.log 2 := by nlinarith
  have hd2 : 0 < Real.log (4 / 3) - (1 / 20 : ℝ) * Real.log 2 := by nlinarith
  refine ⟨div_pos (by linarith) hd1, ?_⟩
  unfold alphaTot
  rw [div_le_div_iff₀ hd1 hd2]
  nlinarith

private lemma T_bud_nonneg_of_one_le {Z_star δ Z : ℝ} (hZs : 1 ≤ Z_star) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 20) :
    0 ≤ T_bud Z_star δ Z := by
  have ⟨hα_pos, _⟩ := alphaTot_pos_and_mono hδ0 hδ1
  have ⟨hα20_pos, _⟩ := alphaTot_pos_and_mono (by norm_num : (0 : ℝ) ≤ 1 / 20) le_rfl
  unfold T_bud
  split_ifs with h
  · exact mul_nonneg hα20_pos.le (le_max_left 0 _)
  · push Not at h
    have hlog : Real.log Z_star ≤ Real.log Z := Real.log_le_log (by linarith) h.le
    exact add_nonneg (mul_nonneg hα20_pos.le (le_max_left 0 _)) (mul_nonneg hα_pos.le (by linarith))

private lemma T_bud_step_le {Z_star δ Z : ℝ} {k S : ℕ}
    (hZs : 1 ≤ Z_star) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 20)
    (hZ1 : 1 ≤ Z)
    (hS_lo : (2 - (if Z ≤ Z_star then (1 / 20 : ℝ) else δ)) * (k : ℝ) ≤ (S : ℝ))
    (hS_hi : (S : ℝ) ≤ (2 + (if Z ≤ Z_star then (1 / 20 : ℝ) else δ)) * (k : ℝ))
    (hZS1 : 1 ≤ ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z) :
    (k : ℝ) + (S : ℝ) + T_bud Z_star δ (((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z) ≤ T_bud Z_star δ Z := by
  set δ_eff : ℝ := if Z ≤ Z_star then (1 / 20 : ℝ) else δ
  set Z' : ℝ := ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z
  have hδe0 : 0 < δ_eff := by dsimp [δ_eff]; split_ifs <;> linarith
  have hδe1 : δ_eff ≤ 1 / 20 := by dsimp [δ_eff]; split_ifs <;> linarith
  have ⟨hα_pos, hα_le⟩ := alphaTot_pos_and_mono hδe0.le hδe1
  have hlog_diff : Real.log Z - Real.log Z' = (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
    dsimp only [Z']
    rw [Real.log_mul (by positivity) (by linarith), Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    ring
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrew43 : 2 * Real.log 2 - Real.log 3 = Real.log (4 / 3) := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  have hden_pos : 0 < Real.log (4 / 3) - δ_eff * Real.log 2 := by
    have ⟨hl43_lo, _⟩ := log_four_thirds_bounds_w270
    have hl2_hi : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
    nlinarith
  have hdiff_ge : (k : ℝ) * (Real.log (4 / 3) - δ_eff * Real.log 2) ≤ Real.log Z - Real.log Z' := by
    rw [hlog_diff, ← hrew43]
    have hmul := mul_le_mul_of_nonneg_right hS_lo hl2_pos.le
    linarith
  have hkS_le : (k : ℝ) + (S : ℝ) ≤ alphaTot δ_eff * (Real.log Z - Real.log Z') := by
    unfold alphaTot
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    have h1 : (k : ℝ) + (S : ℝ) ≤ (3 + δ_eff) * (k : ℝ) := by linarith
    calc ((k : ℝ) + (S : ℝ)) * (Real.log (4 / 3) - δ_eff * Real.log 2)
        ≤ ((3 + δ_eff) * (k : ℝ)) * (Real.log (4 / 3) - δ_eff * Real.log 2) :=
          mul_le_mul_of_nonneg_right h1 hden_pos.le
      _ = (3 + δ_eff) * ((k : ℝ) * (Real.log (4 / 3) - δ_eff * Real.log 2)) := by ring
      _ ≤ (3 + δ_eff) * (Real.log Z - Real.log Z') := mul_le_mul_of_nonneg_left hdiff_ge (by linarith)
  have hZ'_le_Z : Z' ≤ Z := by
    have hlog_ge : 0 ≤ Real.log Z - Real.log Z' := le_trans (mul_nonneg (Nat.cast_nonneg k) hden_pos.le) hdiff_ge
    exact (Real.log_le_log_iff (by linarith) (by linarith)).mp (by linarith)
  have hlogZ_nn : 0 ≤ Real.log Z := Real.log_nonneg hZ1
  have hlogZ'_nn : 0 ≤ Real.log Z' := Real.log_nonneg hZS1
  have hlogZs_nn : 0 ≤ Real.log Z_star := Real.log_nonneg hZs
  unfold T_bud
  by_cases hZZs : Z ≤ Z_star
  · have hZ'Zs : Z' ≤ Z_star := le_trans hZ'_le_Z hZZs
    have hδe_eq : δ_eff = 1 / 20 := ite_eq_left hZZs
    rw [ite_eq_left hZZs, ite_eq_left hZ'Zs, max_eq_right hlogZ_nn, max_eq_right hlogZ'_nn]
    rw [hδe_eq] at hkS_le; linarith
  · have hδe_eq : δ_eff = δ := ite_eq_right hZZs
    rw [hδe_eq] at hkS_le hα_le
    rw [ite_eq_right hZZs, max_eq_right hlogZs_nn]
    by_cases hZ'Zs : Z' ≤ Z_star
    · rw [ite_eq_left hZ'Zs, max_eq_right hlogZ'_nn]
      have hlog_le : Real.log Z' ≤ Real.log Z_star := Real.log_le_log (by linarith) hZ'Zs
      have h1 : alphaTot δ * (Real.log Z_star - Real.log Z') ≤
          alphaTot (1 / 20) * (Real.log Z_star - Real.log Z') :=
        mul_le_mul_of_nonneg_right hα_le (by linarith)
      linarith
    · rw [ite_eq_right hZ'Zs]
      linarith

private lemma T_bud_at_X_le {X ε : ℝ} (hX : 1 ≤ X) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let η := ε * Real.log (4 / 3) / 20
    let δ := min (1 / 20 : ℝ) (ε * Real.log (4 / 3) / 40)
    T_bud (X ^ η) δ X ≤ (3 / Real.log (4 / 3) + ε) * Real.log X := by
  intro η δ
  have ⟨hl43_lo, hl43_hi⟩ := log_four_thirds_bounds_w270
  have hl2_hi : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_lt1 : η < 1 := by dsimp [η]; nlinarith
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 20 := min_le_left _ _
  have hδ_hi : δ ≤ ε * Real.log (4 / 3) / 40 := min_le_right _ _
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX
  have hZs_ge1 : 1 ≤ X ^ η := Real.one_le_rpow hX hη_pos.le
  have hZs_le_X : X ^ η ≤ X := by
    calc X ^ η ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX hη_lt1.le
      _ = X := Real.rpow_one X
  have hlogZs : Real.log (X ^ η) = η * Real.log X := Real.log_rpow (by linarith) η
  have hα20_le : alphaTot (1 / 20) ≤ 14 := by
    unfold alphaTot
    have hd : (23 / 100 : ℝ) < Real.log (4 / 3) - (1 / 20 : ℝ) * Real.log 2 := by nlinarith
    rw [div_le_iff₀ (by linarith)]; linarith
  have hαδ_le : alphaTot δ ≤ 3 / Real.log (4 / 3) + ε / 3 := by
    unfold alphaTot
    have hd1 : 0 < Real.log (4 / 3) - δ * Real.log 2 := by nlinarith
    have hd2 : 0 < Real.log (4 / 3) := by linarith
    have hdiff : (3 + δ) / (Real.log (4 / 3) - δ * Real.log 2) - 3 / Real.log (4 / 3) =
        δ * (Real.log (4 / 3) + 3 * Real.log 2) / ((Real.log (4 / 3) - δ * Real.log 2) * Real.log (4 / 3)) := by
      field_simp [hd1.ne', hd2.ne']; ring
    have hnum_le : δ * (Real.log (4 / 3) + 3 * Real.log 2) ≤ (ε / 3) * ((Real.log (4 / 3) - δ * Real.log 2) * Real.log (4 / 3)) := by
      have hd_lo : (23 / 100 : ℝ) ≤ Real.log (4 / 3) - δ * Real.log 2 := by nlinarith
      have hnum : Real.log (4 / 3) + 3 * Real.log 2 ≤ 24 / 10 := by linarith
      nlinarith
    have hsub_le : (3 + δ) / (Real.log (4 / 3) - δ * Real.log 2) - 3 / Real.log (4 / 3) ≤ ε / 3 := by
      rw [hdiff, div_le_iff₀ (mul_pos hd1 hd2)]; exact hnum_le
    linarith
  unfold T_bud
  by_cases hX1 : X ≤ X ^ η
  · have hlog0 : Real.log X = 0 := by
      have hle : Real.log X ≤ η * Real.log X := by
        rw [← hlogZs]; exact Real.log_le_log (by linarith) hX1
      nlinarith
    rw [ite_eq_left hX1, hlog0]; simp
  · rw [ite_eq_right hX1, max_eq_right (Real.log_nonneg hZs_ge1), hlogZs]
    have h1 : alphaTot (1 / 20) * (η * Real.log X) ≤ (ε / 2) * Real.log X := by
      have : alphaTot (1 / 20) * η ≤ ε / 2 := by dsimp [η]; nlinarith
      nlinarith
    have h2 : alphaTot δ * (Real.log X - η * Real.log X) ≤ (3 / Real.log (4 / 3) + ε / 3) * Real.log X := by
      have ⟨hα_pos, _⟩ := alphaTot_pos_and_mono hδ0.le hδ1
      have hsub : Real.log X - η * Real.log X ≤ Real.log X := by nlinarith
      calc alphaTot δ * (Real.log X - η * Real.log X)
          ≤ alphaTot δ * Real.log X := mul_le_mul_of_nonneg_left hsub hα_pos.le
        _ ≤ (3 / Real.log (4 / 3) + ε / 3) * Real.log X := mul_le_mul_of_nonneg_right hαδ_le hlogX_nn
    nlinarith

/-- Catch #6: Companion CRT upper bound to `Wave260.card_word_total_ge`:
`#{n ∈ modelDomain Z m₀ | syrWord k n = w ∧ (n : ZMod (3^m₀)) = y} ≤ M_per Z m₀ / 2^S + 1`. -/
private lemma card_word_total_le {k S m₀ : ℕ} (Z : ℝ)
    {w : Fin k → ℕ} (hw : w ∈ sliceFinset k S) (y : ZMod (3 ^ m₀)) :
    ((modelDomain Z m₀).filter (fun n => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y)).card ≤
      M_per Z m₀ / 2 ^ S + 1 := by
  have hwS : wordSum0 w = S := mem_sliceFinset_iff.mp hw
  set A_set := (modelDomain Z m₀).filter (fun n => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y)
  have h2S_pos : 0 < 2 ^ S := by positivity
  have h3m_pos : 0 < 3 ^ m₀ := by positivity
  -- Map `n ∈ A_set` to `q := ((n - nStart Z) / 2) / (2^S * 3^m₀) ∈ Finset.range (M_per Z m₀ / 2^S + 1)` injectively!
  have hmod_eq : ∀ n₁ ∈ A_set, ∀ n₂ ∈ A_set,
      ((n₁ - nStart Z) / 2) % (2 ^ S * 3 ^ m₀) = ((n₂ - nStart Z) / 2) % (2 ^ S * 3 ^ m₀) := by
    intro n₁ hn₁ n₂ hn₂
    simp only [A_set, Finset.mem_filter] at hn₁ hn₂
    have hdom1 : n₁ ∈ modelDomain Z m₀ := hn₁.1
    have hdom2 : n₂ ∈ modelDomain Z m₀ := hn₂.1
    unfold modelDomain at hdom1 hdom2
    rcases Finset.mem_image.mp hdom1 with ⟨j₁, hj₁, hjn₁⟩
    rcases Finset.mem_image.mp hdom2 with ⟨j₂, hj₂, hjn₂⟩
    have hj1_eq : (n₁ - nStart Z) / 2 = j₁ := by rw [← hjn₁]; omega
    have hj2_eq : (n₂ - nStart Z) / 2 = j₂ := by rw [← hjn₂]; omega
    rw [hj1_eq, hj2_eq]
    have hodd1 : n₁ % 2 = 1 := (mem_modelDomain_bounds hn₁.1).1
    have hodd2 : n₂ % 2 = 1 := (mem_modelDomain_bounds hn₂.1).1
    have h2pow1 := (odd_and_syrWord_eq_iff k w n₁).mp ⟨hodd1, hn₁.2.1⟩
    have h2pow2 := (odd_and_syrWord_eq_iff k w n₂).mp ⟨hodd2, hn₂.2.1⟩
    rw [hwS] at h2pow1 h2pow2
    have hmod2 : j₁ % 2 ^ S = j₂ % 2 ^ S := by
      have hdiff : (nStart Z + 2 * j₁) % 2 ^ (S + 1) = (nStart Z + 2 * j₂) % 2 ^ (S + 1) := by
        rw [hjn₁, hjn₂, h2pow1, h2pow2]
      have hdvd : (2 ^ (S + 1) : ℤ) ∣ ((nStart Z + 2 * j₁ : ℕ) : ℤ) - ((nStart Z + 2 * j₂ : ℕ) : ℤ) :=
        Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (by exact_mod_cast hdiff))
      have h2j : (2 ^ (S + 1) : ℤ) ∣ 2 * ((j₁ : ℤ) - (j₂ : ℤ)) := by
        convert hdvd using 1; push_cast; ring
      rw [pow_succ'] at h2j
      have h2S_dvd : (2 ^ S : ℤ) ∣ (j₁ : ℤ) - (j₂ : ℤ) := by
        rcases h2j with ⟨t, ht⟩; exact ⟨t, by linarith⟩
      exact_mod_cast Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h2S_dvd)
    have hmod3 : j₁ % 3 ^ m₀ = j₂ % 3 ^ m₀ := by
      have hz : ((nStart Z + 2 * j₁ : ℕ) : ZMod (3 ^ m₀)) = ((nStart Z + 2 * j₂ : ℕ) : ZMod (3 ^ m₀)) := by
        rw [hjn₁, hjn₂, hn₁.2.2, hn₂.2.2]
      push_cast at hz
      have h2z : (2 : ZMod (3 ^ m₀)) * (j₁ : ZMod (3 ^ m₀)) = (2 : ZMod (3 ^ m₀)) * (j₂ : ZMod (3 ^ m₀)) :=
        add_left_cancel hz
      have hcop23 : Nat.Coprime 2 (3 ^ m₀) := (by decide : Nat.Coprime 2 3).pow_right m₀
      let u2 : (ZMod (3 ^ m₀))ˣ := ZMod.unitOfCoprime 2 hcop23
      have hu2 : (u2 : ZMod (3 ^ m₀)) = 2 := ZMod.coe_unitOfCoprime 2 hcop23
      rw [← hu2] at h2z
      have hjz : (j₁ : ZMod (3 ^ m₀)) = (j₂ : ZMod (3 ^ m₀)) := by
        have := congrArg (fun z => (↑(u2⁻¹) : ZMod (3 ^ m₀)) * z) h2z
        simpa [← mul_assoc] using this
      have hv := congrArg ZMod.val hjz
      simp only [ZMod.val_natCast] at hv
      exact hv
    have hd2 : ((2 ^ S : ℕ) : ℤ) ∣ (j₁ : ℤ) - (j₂ : ℤ) :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (by exact_mod_cast hmod2))
    have hd3 : ((3 ^ m₀ : ℕ) : ℤ) ∣ (j₁ : ℤ) - (j₂ : ℤ) :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (by exact_mod_cast hmod3))
    have hcopZ : IsCoprime ((2 ^ S : ℕ) : ℤ) ((3 ^ m₀ : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((by decide : Nat.Coprime 2 3).pow S m₀)
    have hd23 : ((2 ^ S * 3 ^ m₀ : ℕ) : ℤ) ∣ (j₁ : ℤ) - (j₂ : ℤ) := by
      push_cast; exact hcopZ.mul_dvd hd2 hd3
    exact_mod_cast Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd23)
  have hcard_le : A_set.card ≤ (Finset.range (M_per Z m₀ / 2 ^ S + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun n => ((n - nStart Z) / 2) / (2 ^ S * 3 ^ m₀)) ?_ ?_
    · intro n hn
      have hdom := (Finset.mem_filter.mp hn).1
      unfold modelDomain at hdom
      rcases Finset.mem_image.mp hdom with ⟨j, hj, hjn⟩
      have hj_lt : j < M_per Z m₀ * 3 ^ m₀ := Finset.mem_range.mp hj
      have hj_eq : (n - nStart Z) / 2 = j := by rw [← hjn]; omega
      rw [Finset.mem_coe, Finset.mem_range]
      dsimp only
      rw [hj_eq, Nat.div_lt_iff_lt_mul (Nat.mul_pos h2S_pos h3m_pos)]
      have h1 : M_per Z m₀ < (M_per Z m₀ / 2 ^ S + 1) * 2 ^ S := by
        have hda := Nat.div_add_mod (M_per Z m₀) (2 ^ S)
        have hml := Nat.mod_lt (M_per Z m₀) h2S_pos
        rw [add_mul, one_mul, mul_comm (M_per Z m₀ / 2 ^ S)]; omega
      calc j < M_per Z m₀ * 3 ^ m₀ := hj_lt
        _ ≤ (M_per Z m₀ / 2 ^ S + 1) * 2 ^ S * 3 ^ m₀ := Nat.mul_le_mul_right _ (le_of_lt h1)
        _ = (M_per Z m₀ / 2 ^ S + 1) * (2 ^ S * 3 ^ m₀) := by ring
    · intro n₁ hn₁ n₂ hn₂ hdiv
      dsimp only at hdiv
      have hdom1 := (Finset.mem_filter.mp hn₁).1
      have hdom2 := (Finset.mem_filter.mp hn₂).1
      unfold modelDomain at hdom1 hdom2
      rcases Finset.mem_image.mp hdom1 with ⟨j₁, _, hjn₁⟩
      rcases Finset.mem_image.mp hdom2 with ⟨j₂, _, hjn₂⟩
      have hme := hmod_eq n₁ hn₁ n₂ hn₂
      have h1 := Nat.div_add_mod ((n₁ - nStart Z) / 2) (2 ^ S * 3 ^ m₀)
      have h2 := Nat.div_add_mod ((n₂ - nStart Z) / 2) (2 ^ S * 3 ^ m₀)
      have hj_eq : (n₁ - nStart Z) / 2 = (n₂ - nStart Z) / 2 := by rw [← h1, ← h2, hdiv, hme]
      omega
  simpa only [Finset.card_range] using hcard_le

/-! ### Catch #5 & #7: Generalized Simultaneous Bad-Orbit Contraction & Bucket Induction -/

/-- Simultaneous bad-orbit predicate directly on frozen `Collatz.iter`:
odd `n` failing simultaneous entry `≤ g₀`, stopping time `≤ T_bud Z_star δ Z`, and peak `≤ M_cap`. -/
def B_sim (g₀ : ℕ) (M_cap Z_star δ Z : ℝ) (n : ℕ) : Prop :=
  n % 2 = 1 ∧ ¬ (∃ t : ℕ, Collatz.iter t n ≤ g₀ ∧ (t : ℝ) ≤ T_bud Z_star δ Z ∧
    ∀ s ≤ t, (Collatz.iter s n : ℝ) ≤ M_cap)

/-- Model-weighted bad probability for `B_sim`. -/
noncomputable def badProbSim (g₀ : ℕ) (M_cap Z_star δ Z : ℝ) (m₀ : ℕ) (f : ZMod (3 ^ m₀) → ℝ) : ℝ :=
  ∑ n ∈ modelDomain Z m₀, if B_sim g₀ M_cap Z_star δ Z n then modelWeight Z m₀ f n else 0

/-- Count of `B_sim`-bad elements in `modelDomain Z M` with residue `x mod 3^M`. -/
noncomputable def countBadSim (g₀ : ℕ) (M_cap Z_star δ Z : ℝ) (M : ℕ) (x : ZMod (3 ^ M)) : ℕ :=
  ((modelDomain Z M).filter (fun n : ℕ => (n : ZMod (3 ^ M)) = x ∧ B_sim g₀ M_cap Z_star δ Z n)).card

private lemma countBadSim_le_M_per (g₀ : ℕ) (M_cap Z_star δ Z : ℝ) (M : ℕ) (x : ZMod (3 ^ M)) :
    countBadSim g₀ M_cap Z_star δ Z M x ≤ M_per Z M := by
  unfold countBadSim
  calc ((modelDomain Z M).filter (fun n : ℕ => (n : ZMod (3 ^ M)) = x ∧ B_sim g₀ M_cap Z_star δ Z n)).card
      ≤ ((modelDomain Z M).filter (fun n : ℕ => (n : ZMod (3 ^ M)) = x)).card :=
        Finset.card_le_card fun n hn => by simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩
    _ = M_per Z M := card_modelDomain_residue Z M x

private lemma badProbSim_nonneg {g₀ m₀ : ℕ} {M_cap Z_star δ Z : ℝ} {f : ZMod (3 ^ m₀) → ℝ}
    (hf0 : ∀ y, 0 ≤ f y) : 0 ≤ badProbSim g₀ M_cap Z_star δ Z m₀ f := by
  unfold badProbSim
  refine Finset.sum_nonneg fun n _ => ?_
  split_ifs
  · unfold modelWeight; exact div_nonneg (hf0 _) (Nat.cast_nonneg _)
  · exact le_rfl

private lemma badProbSim_le_one {g₀ m₀ : ℕ} {M_cap Z_star δ Z : ℝ} {f : ZMod (3 ^ m₀) → ℝ}
    (hM : 1 ≤ M_per Z m₀) (hf0 : ∀ y, 0 ≤ f y)
    (hfavg : ((3 : ℝ) ^ m₀)⁻¹ * ∑ y : ZMod (3 ^ m₀), f y = 1) :
    badProbSim g₀ M_cap Z_star δ Z m₀ f ≤ 1 := by
  calc badProbSim g₀ M_cap Z_star δ Z m₀ f
      ≤ ∑ n ∈ modelDomain Z m₀, modelWeight Z m₀ f n := by
        unfold badProbSim
        refine Finset.sum_le_sum fun n _ => ?_
        split_ifs
        · exact le_rfl
        · unfold modelWeight; exact div_nonneg (hf0 _) (Nat.cast_nonneg _)
    _ = 1 := sum_modelWeight_eq_one hM hfavg

private lemma badProbSim_eq_zero_of_le_half {g₀ m₀ : ℕ} {M_cap Z_star δ Z : ℝ}
    {f : ZMod (3 ^ m₀) → ℝ} (hZs : 1 ≤ Z_star) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 20)
    (hZ : Z ≤ (g₀ : ℝ) / 2) (hZM : 2 * Z ≤ M_cap) :
    badProbSim g₀ M_cap Z_star δ Z m₀ f = 0 := by
  unfold badProbSim
  refine Finset.sum_eq_zero fun n hn => ?_
  have ⟨_, _, hn_hi⟩ := mem_modelDomain_bounds hn
  have hnotB : ¬ B_sim g₀ M_cap Z_star δ Z n := by
    intro hB
    apply hB.2
    refine ⟨0, ?_, T_bud_nonneg_of_one_le hZs hδ0 hδ1, fun s hs => ?_⟩
    · simp only [Collatz.iter]
      have hlt : (n : ℝ) < (g₀ : ℝ) := lt_of_lt_of_le hn_hi (by linarith)
      exact_mod_cast hlt.le
    · have hs0 : s = 0 := by omega
      subst hs0; simp only [Collatz.iter]; linarith
  exact ite_eq_right hnotB

private lemma three_halves_pow_small {k : ℕ} {Z : ℝ} (hZ_pos : 0 < Z)
    (hL_ge : (100000 : ℝ) ≤ log2 Z) (hk_le : (k : ℝ) ≤ (9 / 20 : ℝ) * log2 Z) :
    3 * (3 / 2 : ℝ) ^ k + 1 ≤ Z / 4 := by
  have h32 : (3 / 2 : ℝ) ^ 5 ≤ 2 ^ 3 := by norm_num
  have hpow : (3 / 2 : ℝ) ^ k ≤ (2 : ℝ) ^ ((3 / 5 : ℝ) * (k : ℝ)) := by
    have h1 : ((3 / 2 : ℝ) ^ k) ^ 5 ≤ ((2 : ℝ) ^ ((3 / 5 : ℝ) * (k : ℝ))) ^ 5 := by
      rw [← pow_mul, mul_comm k 5, pow_mul, ← Real.rpow_natCast ((2 : ℝ) ^ _),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : (3 / 5 : ℝ) * (k : ℝ) * (5 : ℕ) = ((3 * k : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast, pow_mul]
      exact pow_le_pow_left₀ (by positivity) h32 k
    exact le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by positivity) h1
  have hZ_2L : (2 : ℝ) ^ log2 Z = Z := two_rpow_log2 hZ_pos
  have hsmall : (3 / 2 : ℝ) ^ k ≤ Z / 16 := by
    calc (3 / 2 : ℝ) ^ k ≤ (2 : ℝ) ^ ((3 / 5 : ℝ) * (k : ℝ)) := hpow
      _ ≤ (2 : ℝ) ^ (log2 Z - 4) := pow_le_rpow_two_of_le (by linarith)
      _ = Z / 16 := by
          rw [sub_eq_add_neg, Real.rpow_add (by norm_num), hZ_2L, Real.rpow_neg (by norm_num)]
          norm_num; ring
  have hZ_ge : (100 : ℝ) ≤ Z := by
    calc (100 : ℝ) ≤ (2 : ℝ) ^ (7 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ log2 Z := pow_le_rpow_two_of_le (by linarith)
      _ = Z := hZ_2L
  linarith

/-- Peak-safe words on slice `S`: `∀ j ≤ k, chronMult w j ≤ M_cap / (8 * Z)`. -/
noncomputable def safeWords (Z M_cap : ℝ) (k S : ℕ) : Finset (Fin k → ℕ) :=
  (sliceFinset k S).filter (fun w => ∀ j ≤ k, chronMult w j ≤ M_cap / (8 * Z))

/-- 1-epoch inheritance for `B_sim` on safe words in `tightWindow k δ_eff`. -/
private lemma B_sim_step_of_safe {g₀ k S m₀ : ℕ} {M_cap Z_star δ Z : ℝ}
    (hZs : 1 ≤ Z_star) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 20)
    (hZ_pos : 0 < Z) (hL_ge : (100000 : ℝ) ≤ log2 Z) (hZM : 2 * Z ≤ M_cap)
    (hk_le : (k : ℝ) ≤ (9 / 20 : ℝ) * log2 Z)
    (hS_lo : (2 - (if Z ≤ Z_star then (1 / 20 : ℝ) else δ)) * (k : ℝ) ≤ (S : ℝ))
    (hS_hi : (S : ℝ) ≤ (2 + (if Z ≤ Z_star then (1 / 20 : ℝ) else δ)) * (k : ℝ))
    (hZS1 : 1 ≤ ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z)
    {n : ℕ} (hn_dom : n ∈ modelDomain Z m₀)
    {w : Fin k → ℕ} (hw : w ∈ safeWords Z M_cap k S) (hnw : syrWord k n = w)
    (hB : B_sim g₀ M_cap Z_star δ Z n) :
    B_sim g₀ M_cap Z_star δ (((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z) (syrIter k n) := by
  have ⟨hn_odd, _, hn_hi⟩ := mem_modelDomain_bounds hn_dom
  have hw_slice : w ∈ sliceFinset k S := (Finset.mem_filter.mp hw).1
  have hw_safe := (Finset.mem_filter.mp hw).2
  have hwS : wordSum0 w = S := mem_sliceFinset_iff.mp hw_slice
  refine ⟨syrIter_odd k n hn_odd, ?_⟩
  rintro ⟨t', ht'_low, ht'_time, ht'_peak⟩
  apply hB.2
  have hpath_sum : (syrPath k n).sum = S := by rw [← wordSum0_syrWord k n hn_odd, hnw, hwS]
  have hZ1 : 1 ≤ Z := by
    rw [← two_rpow_log2 hZ_pos]
    exact (by norm_num : (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ)).le.trans (pow_le_rpow_two_of_le (by linarith))
  refine ⟨k + S + t', ?_, ?_, ?_⟩
  · rw [collatz_iter_add_w260, ← hpath_sum, ← syrIter_eq_iter k n hn_odd]
    exact ht'_low
  · have hT := T_bud_step_le hZs hδ0 hδ1 hZ1 hS_lo hS_hi hZS1
    push_cast; linarith
  · intro s hs
    by_cases hs_in : s ≤ k + S
    · have hodd_cap : ∀ j ≤ k, 3 * syrIter j n + 1 ≤ Nat.floor M_cap := by
        intro j hj
        have haff := syrAffine_syrWord j n hn_odd
        have hcs : wordSum0 (syrWord j n) = chronSum w j := by
          rw [← hnw]; exact (chronSum_syrWord j k n hj hn_odd).symm
        have hsyr_eq : (syrIter j n : ℝ) = chronMult w j * (n : ℝ) +
            (wordNum3 (syrWord j n) : ℝ) / (2 : ℝ) ^ wordSum0 (syrWord j n) := by
          have h1 : (2 : ℝ) ^ wordSum0 (syrWord j n) * (syrIter j n : ℝ) =
              (3 : ℝ) ^ j * (n : ℝ) + (wordNum3 (syrWord j n) : ℝ) := by exact_mod_cast haff
          unfold chronMult; rw [← hcs]
          field_simp [(by positivity : (2 : ℝ) ^ wordSum0 (syrWord j n) ≠ 0)]
          linarith
        have hnum_lt := wordNum3_div_two_pow_lt (syrWord j n)
        have h32_le : (3 / 2 : ℝ) ^ j ≤ (3 / 2 : ℝ) ^ k :=
          pow_le_pow_right₀ (by norm_num) hj
        have hdrift := three_halves_pow_small hZ_pos hL_ge hk_le
        have hcm := hw_safe j hj
        have hcm_nn : 0 ≤ chronMult w j := by unfold chronMult; positivity
        have hbound : (3 * syrIter j n + 1 : ℝ) ≤ M_cap := by
          have hmul1 : chronMult w j * (n : ℝ) ≤ chronMult w j * (2 * Z) :=
            mul_le_mul_of_nonneg_left hn_hi.le hcm_nn
          have hmul2 : chronMult w j * (2 * Z) ≤ (M_cap / (8 * Z)) * (2 * Z) :=
            mul_le_mul_of_nonneg_right hcm (by linarith)
          have hsimp : (M_cap / (8 * Z)) * (2 * Z) = M_cap / 4 := by field_simp [hZ_pos.ne']; ring
          linarith
        exact Nat.le_floor (by push_cast; exact hbound)
      have hstep := collatz_iter_le_of_syrIter_le hn_odd hodd_cap s (by omega)
      have hfl : (Nat.floor M_cap : ℝ) ≤ M_cap := Nat.floor_le (by linarith)
      exact (by exact_mod_cast hstep : (Collatz.iter s n : ℝ) ≤ (Nat.floor M_cap : ℝ)).trans hfl
    · have hs_rem : s = (k + S) + (s - (k + S)) := by omega
      rw [hs_rem, collatz_iter_add_w260, ← hpath_sum, ← syrIter_eq_iter k n hn_odd, hpath_sum]
      exact ht'_peak (s - (k + S)) (by omega)

/-- Generalized 1-word CRT upper bound for `B_sim` on safe words. -/
private lemma card_word_badSim_le {g₀ k S m₀ : ℕ} {M_cap Z_star δ Z : ℝ}
    (hZs : 1 ≤ Z_star) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 20)
    (hZ_pos : 0 < Z) (hL_ge : (100000 : ℝ) ≤ log2 Z) (hZM : 2 * Z ≤ M_cap)
    (hk_le : (k : ℝ) ≤ (9 / 20 : ℝ) * log2 Z)
    (hS_lo : (2 - (if Z ≤ Z_star then (1 / 20 : ℝ) else δ)) * (k : ℝ) ≤ (S : ℝ))
    (hS_hi : (S : ℝ) ≤ (2 + (if Z ≤ Z_star then (1 / 20 : ℝ) else δ)) * (k : ℝ))
    (hZS1 : 1 ≤ ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z)
    {w : Fin k → ℕ} (hw : w ∈ safeWords Z M_cap k S) (y : ZMod (3 ^ m₀)) :
    let Z' : ℝ := ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z
    ((modelDomain Z m₀).filter
      (fun n => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_sim g₀ M_cap Z_star δ Z n)).card ≤
      countBadSim g₀ M_cap Z_star δ Z' (k + m₀) (pushRes k m₀ w y) + 2 := by
  intro Z'
  have hZ'0 : 0 ≤ Z' := by positivity
  have hwS : wordSum0 w = S := mem_sliceFinset_iff.mp (Finset.mem_filter.mp hw).1
  set A_set := (modelDomain Z m₀).filter
    (fun n => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_sim g₀ M_cap Z_star δ Z n)
  set x : ZMod (3 ^ (k + m₀)) := pushRes k m₀ w y
  set B1 := (modelDomain Z' (k + m₀)).filter (fun m : ℕ => (m : ZMod (3 ^ (k + m₀))) = x ∧ B_sim g₀ M_cap Z_star δ Z' m)
  set B2 := (oddIco Z' \ modelDomain Z' (k + m₀)).filter (fun m : ℕ => (m : ZMod (3 ^ (k + m₀))) = x)
  set B3 := (Finset.Ico (Nat.ceil (2 * Z')) (Nat.ceil (2 * Z' + (3 : ℝ) ^ k))).filter
    (fun m : ℕ => m % 2 = 1 ∧ (m : ZMod (3 ^ (k + m₀))) = x)
  have hinj : Set.InjOn (syrIter k) (A_set : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_coe, A_set, Finset.mem_filter] at hn₁ hn₂
    have ha1 := syrAffine_syrWord k n₁ hn₁.2.2.2.1
    have ha2 := syrAffine_syrWord k n₂ hn₂.2.2.2.1
    rw [hn₁.2.1, hwS] at ha1
    rw [hn₂.2.1, hwS, ← heq] at ha2
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ k) (by omega)
  have hsub : A_set.image (syrIter k) ⊆ B1 ∪ (B2 ∪ B3) := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    simp only [A_set, Finset.mem_filter] at hn
    obtain ⟨hn_dom, hnw, hny, hnbad⟩ := hn
    have ⟨hn_odd, hn_lo, hn_hi⟩ := mem_modelDomain_bounds hn_dom
    have hm_bad : B_sim g₀ M_cap Z_star δ Z' (syrIter k n) :=
      B_sim_step_of_safe hZs hδ0 hδ1 hZ_pos hL_ge hZM hk_le hS_lo hS_hi hZS1 hn_dom hw hnw hnbad
    have hm_res : (syrIter k n : ZMod (3 ^ (k + m₀))) = x := by
      rw [syrIter_zmod_eq_pushRes k m₀ n hn_odd, hnw, hny]
    have haff := syrAffine_syrWord k n hn_odd
    rw [hnw, hwS] at haff
    have hm_real : (syrIter k n : ℝ) = ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * (n : ℝ) + (wordNum3 w : ℝ) / (2 : ℝ) ^ S := by
      have h1 : (2 : ℝ) ^ S * (syrIter k n : ℝ) = (3 : ℝ) ^ k * (n : ℝ) + (wordNum3 w : ℝ) := by exact_mod_cast haff
      field_simp [(by positivity : (2 : ℝ) ^ S ≠ 0)]; linarith
    have hnum_lt : (wordNum3 w : ℝ) / (2 : ℝ) ^ S < (3 : ℝ) ^ k := by
      rw [div_lt_iff₀ (by positivity)]
      have hlt := wordNum3_lt_three_pow_mul_two_pow w
      rw [hwS] at hlt; exact_mod_cast hlt
    have hm_ge : Nat.ceil Z' ≤ syrIter k n := by
      refine Nat.ceil_le.mpr ?_
      have h1 : Z' ≤ ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * (n : ℝ) := mul_le_mul_of_nonneg_left hn_lo (by positivity)
      have h2 : (0 : ℝ) ≤ (wordNum3 w : ℝ) / (2 : ℝ) ^ S := by positivity
      linarith
    have hm_lt_hi : syrIter k n < Nat.ceil (2 * Z' + (3 : ℝ) ^ k) := by
      have hlt_r : (syrIter k n : ℝ) < 2 * Z' + (3 : ℝ) ^ k := by
        have h1 : ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * (n : ℝ) < 2 * Z' := by
          dsimp only [Z']; calc _ < ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * (2 * Z) := mul_lt_mul_of_pos_left hn_hi (by positivity)
            _ = _ := by ring
        linarith
      exact_mod_cast lt_of_lt_of_le hlt_r (Nat.le_ceil _)
    simp only [Finset.mem_union]
    by_cases hm_in : syrIter k n < Nat.ceil (2 * Z')
    · have hm_ico : syrIter k n ∈ oddIco Z' := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm_ge, hm_in⟩, hm_bad.1⟩
      by_cases hm_md : syrIter k n ∈ modelDomain Z' (k + m₀)
      · exact Or.inl (Finset.mem_filter.mpr ⟨hm_md, hm_res, hm_bad⟩)
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hm_ico, hm_md⟩, hm_res⟩))
    · push Not at hm_in
      exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm_in, hm_lt_hi⟩, hm_bad.1, hm_res⟩))
  calc A_set.card = (A_set.image (syrIter k)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (B1 ∪ (B2 ∪ B3)).card := Finset.card_le_card hsub
    _ ≤ B1.card + (B2 ∪ B3).card := Finset.card_union_le _ _
    _ ≤ B1.card + (B2.card + B3.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ countBadSim g₀ M_cap Z_star δ Z' (k + m₀) x + (1 + 1) :=
        Nat.add_le_add_left (Nat.add_le_add
          (card_oddIco_sdiff_modelDomain_residue_le_one Z' (k + m₀) x)
          (card_overhang_residue_le_one Z' hZ'0 k m₀ x)) _

private lemma exp_neg_lin_le_exp_neg_log_sq_w270 {α c L : ℝ} (hα : 0 < α) (hc : 0 < c) (hL : 1 ≤ L) :
    Real.exp (-α * L) ≤ Real.exp (64 * c ^ 2 / α) * Real.exp (-c * (Real.log L) ^ 2) := by
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have hlog4 : Real.log L ≤ 4 * L ^ (1 / 4 : ℝ) := by
    have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < L ^ (1 / 4 : ℝ) by positivity)
    rw [Real.log_rpow (by linarith)] at h4; linarith
  have hsq16 : (Real.log L) ^ 2 ≤ 16 * Real.sqrt L := by
    have h := pow_le_pow_left₀ (Real.log_nonneg hL) hlog4 2
    rw [mul_pow, ← Real.rpow_natCast (L ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (by linarith),
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h
    linarith
  have hsq0 : 0 ≤ (Real.sqrt (α * L) - 8 * c / Real.sqrt α) ^ 2 := sq_nonneg _
  have h1 : (Real.sqrt (α * L)) ^ 2 = α * L := Real.sq_sqrt (by positivity)
  have h2 : (8 * c / Real.sqrt α) ^ 2 = 64 * c ^ 2 / α := by
    rw [div_pow, mul_pow, Real.sq_sqrt hα.le]; ring
  have h3 : Real.sqrt (α * L) * (8 * c / Real.sqrt α) = 8 * c * Real.sqrt L := by
    rw [Real.sqrt_mul hα.le]; field_simp [(Real.sqrt_pos.mpr hα).ne']
  have hexp : (Real.sqrt (α * L) - 8 * c / Real.sqrt α) ^ 2 =
      (Real.sqrt (α * L)) ^ 2 - 2 * (Real.sqrt (α * L) * (8 * c / Real.sqrt α)) + (8 * c / Real.sqrt α) ^ 2 := by ring
  rw [h1, h2, h3] at hexp
  have ham : 16 * c * Real.sqrt L ≤ α * L + 64 * c ^ 2 / α := by linarith
  have hc_sq : c * (Real.log L) ^ 2 ≤ 16 * c * Real.sqrt L := by
    have := mul_le_mul_of_nonneg_left hsq16 hc.le; linarith
  linarith

private lemma poly_mul_exp_neg_log_sq_le_w270 {c L : ℝ} (hc : 0 < c) (hL : 1 ≤ L) :
    L * Real.exp (-c * (Real.log L) ^ 2) ≤ Real.exp (1 / (2 * c)) * Real.exp (-(c / 2) * (Real.log L) ^ 2) := by
  have hL_eq : L = Real.exp (Real.log L) := (Real.exp_log (by linarith)).symm
  calc L * Real.exp (-c * (Real.log L) ^ 2)
      = Real.exp (Real.log L) * Real.exp (-c * (Real.log L) ^ 2) := by rw [← hL_eq]
    _ = Real.exp (Real.log L + -c * (Real.log L) ^ 2) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (1 / (2 * c) + -(c / 2) * (Real.log L) ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : 0 ≤ (Real.sqrt (c / 2) * Real.log L - 1 / (2 * Real.sqrt (c / 2))) ^ 2 := sq_nonneg _
        have h1 : (Real.sqrt (c / 2)) ^ 2 = c / 2 := Real.sq_sqrt (by positivity)
        have h2 : (1 / (2 * Real.sqrt (c / 2))) ^ 2 = 1 / (2 * c) := by
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
        have h3 : Real.sqrt (c / 2) * Real.log L * (1 / (2 * Real.sqrt (c / 2))) = Real.log L / 2 := by
          field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < c / 2)).ne']
        have hexp : (Real.sqrt (c / 2) * Real.log L - 1 / (2 * Real.sqrt (c / 2))) ^ 2 =
            (Real.sqrt (c / 2)) ^ 2 * (Real.log L) ^ 2 -
              2 * (Real.sqrt (c / 2) * Real.log L * (1 / (2 * Real.sqrt (c / 2)))) +
              (1 / (2 * Real.sqrt (c / 2))) ^ 2 := by ring
        rw [h1, h2, h3] at hexp
        have hring : -(c / 2) * (Real.log L) ^ 2 - (-c * (Real.log L) ^ 2) = c / 2 * (Real.log L) ^ 2 := by ring
        linarith
    _ = Real.exp (1 / (2 * c)) * Real.exp (-(c / 2) * (Real.log L) ^ 2) := Real.exp_add _ _

private lemma sliceProb_nonneg_w270 (q B : ℕ) : 0 ≤ sliceProb q B := by
  unfold sliceProb; exact Finset.sum_nonneg fun _ _ => by positivity

/-- Generalized single-slice CRT + mixing + coarsening step for `B_sim` (splitting safe vs unsafe words). -/
private lemma one_epoch_single_S_sim_le
    {g₀ k m₀ m' S : ℕ} {M_cap Z_star δ Z E_mix : ℝ}
    (hZs : 1 ≤ Z_star) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 20)
    (hZ_pos : 0 < Z) (hL_ge : (100000 : ℝ) ≤ log2 Z) (hZM : 2 * Z ≤ M_cap)
    (hk1 : 1 ≤ k) (hk_le : (k : ℝ) ≤ (9 / 20 : ℝ) * log2 Z) (hkS : k ≤ S) (hm'_le_k : m' ≤ k)
    (hS_lo : (2 - (if Z ≤ Z_star then (1 / 20 : ℝ) else δ)) * (k : ℝ) ≤ (S : ℝ))
    (hS_hi : (S : ℝ) ≤ (2 + (if Z ≤ Z_star then (1 / 20 : ℝ) else δ)) * (k : ℝ))
    (h3m0_div_Z : (3 : ℝ) ^ m₀ / Z ≤ (2 : ℝ) ^ (-(99 / 100 : ℝ) * log2 Z))
    (h2S3m0 : (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * log2 Z))
    (hL'_lo : (79 / 100 : ℝ) * log2 Z ≤ log2 (((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z))
    (h3km0 : (3 : ℝ) ^ (k + m₀) / (((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z) ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * log2 Z))
    {f : ZMod (3 ^ m₀) → ℝ} (hf0 : ∀ y, 0 ≤ f y)
    (hfavg : ((3 : ℝ) ^ m₀)⁻¹ * ∑ y : ZMod (3 ^ m₀), f y = 1)
    (hMper_lo : Z / 4 ≤ ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ))
    (hMix : l1Norm (k + m₀) (P_unnorm k S m₀ (fun y => f y - 1)) +
        l1Norm k (fun x => hSliceUnnorm k S x - condExp3 hm'_le_k (hSliceUnnorm k S) (projHom 3 hm'_le_k x)) ≤ E_mix) :
    let Z' : ℝ := ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z
    (∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S),
      if B_sim g₀ M_cap Z_star δ Z n then modelWeight Z m₀ f n else 0) ≤
    sliceProb k S * badProbSim g₀ M_cap Z_star δ Z' m'
        (fun z => (sliceProb k S)⁻¹ * condExp3 hm'_le_k (hSliceUnnorm k S) z) +
      (∑ _w ∈ (sliceFinset k S).filter (fun w => ∃ j ≤ k, M_cap / (8 * Z) < chronMult w j),
        ((2 : ℝ) ^ S)⁻¹) +
      (E_mix + 32 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * log2 Z)) := by
  intro Z'
  set L : ℝ := log2 Z
  have hZ_2L : (2 : ℝ) ^ L = Z := two_rpow_log2 hZ_pos
  have h2_005_gt : (1000 : ℝ) ≤ (2 : ℝ) ^ ((1 / 20 : ℝ) * L) := by
    calc (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
      _ = (2 : ℝ) ^ (10 : ℝ) := (Real.rpow_natCast 2 10).symm
      _ ≤ (2 : ℝ) ^ ((1 / 20 : ℝ) * L) := pow_le_rpow_two_of_le (by linarith only [hL_ge])
  have hZ_ge_1000 : (1000 : ℝ) ≤ Z := by
    calc (1000 : ℝ) ≤ (2 : ℝ) ^ ((1 / 20 : ℝ) * L) := h2_005_gt
      _ ≤ (2 : ℝ) ^ L := pow_le_rpow_two_of_le (by linarith only [hL_ge])
      _ = Z := hZ_2L
  have hodd_Z := oddIco_card_bounds (by linarith only [hZ_ge_1000] : (2 : ℝ) ≤ Z)
  have hZ'_pos : 0 < Z' := by dsimp only [Z']; positivity
  have hZ'_ge_1000 : (1000 : ℝ) ≤ Z' := by
    calc (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (log2 Z') := pow_le_rpow_two_of_le (by linarith only [hL_ge, hL'_lo])
      _ = Z' := two_rpow_log2 hZ'_pos
  have hZS1 : 1 ≤ Z' := by linarith
  have hodd_Z' := oddIco_card_bounds (by linarith only [hZ'_ge_1000] : (2 : ℝ) ≤ Z')
  have hε : (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) ≤ 1 / 1000 := by
    rw [show -(1 / 20 : ℝ) * L = -((1 / 20 : ℝ) * L) by ring, Real.rpow_neg (by norm_num),
        show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, inv_le_inv₀ (by positivity) (by norm_num)]
    exact h2_005_gt
  have hε0 : 0 ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by positivity
  have h3km0_small : (3 : ℝ) ^ (k + m₀) ≤ Z' / 8 := by
    calc (3 : ℝ) ^ (k + m₀) ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * Z' := (div_le_iff₀ hZ'_pos).mp h3km0
      _ ≤ (1 / 1000 : ℝ) * Z' := mul_le_mul_of_nonneg_right hε hZ'_pos.le
      _ ≤ Z' / 8 := by linarith only [hZ'_pos]
  set D_old : ℝ := ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ)
  set D_new : ℝ := ((M_per Z' (k + m₀) * 3 ^ (k + m₀) : ℕ) : ℝ)
  set D_co : ℝ := ((M_per Z' m' * 3 ^ m' : ℕ) : ℝ)
  have hM'_lo : Z' / 4 ≤ D_new := by
    have hrem : (oddIco Z').card < M_per Z' (k + m₀) * 3 ^ (k + m₀) + 3 ^ (k + m₀) := by
      unfold M_per
      have h := Nat.div_add_mod (oddIco Z').card (3 ^ (k + m₀))
      have hm := Nat.mod_lt (oddIco Z').card (by positivity : 0 < 3 ^ (k + m₀))
      rw [mul_comm] at h; omega
    have hrem_r : ((oddIco Z').card : ℝ) ≤ D_new + (3 : ℝ) ^ (k + m₀) := by
      have : ((oddIco Z').card : ℝ) < D_new + (3 : ℝ) ^ (k + m₀) := by dsimp only [D_new]; exact_mod_cast hrem
      linarith only [this]
    linarith only [hodd_Z'.1, hrem_r, h3km0_small, hZ'_ge_1000]
  have hM'_pos : 1 ≤ M_per Z' (k + m₀) := by
    by_contra h0; have hM0 : M_per Z' (k + m₀) = 0 := by omega
    have hD0 : D_new = 0 := by dsimp only [D_new]; rw [hM0, zero_mul, Nat.cast_zero]
    linarith only [hM'_lo, hD0, hZ'_pos]
  have hM'_hi : D_new ≤ Z' / 2 + 2 := by
    have hle : D_new ≤ ((oddIco Z').card : ℝ) := by
      dsimp only [D_new]; unfold M_per; exact_mod_cast Nat.div_mul_le_self (oddIco Z').card (3 ^ (k + m₀))
    linarith only [hle, hodd_Z'.2]
  have hDold_pos : 0 < D_old := by linarith only [hMper_lo, hZ_pos]
  have hDnew_pos : 0 < D_new := by linarith only [hM'_lo, hZ'_pos]
  have hMper_pos : 1 ≤ M_per Z m₀ := by
    by_contra h0; have hM0 : M_per Z m₀ = 0 := by omega
    have hD0 : D_old = 0 := by dsimp only [D_old]; rw [hM0, zero_mul, Nat.cast_zero]
    linarith only [hMper_lo, hD0, hZ_pos]
  have hM_pos_r : (0 : ℝ) < (M_per Z m₀ : ℝ) := by exact_mod_cast (by omega : 0 < M_per Z m₀)
  have hratio_le : D_new / D_old ≤ ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * (1 + 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := by
    have hrem_old : Z / 2 - 2 - (3 : ℝ) ^ m₀ ≤ D_old := by
      have hrem : (oddIco Z).card < M_per Z m₀ * 3 ^ m₀ + 3 ^ m₀ := by
        unfold M_per
        have h := Nat.div_add_mod (oddIco Z).card (3 ^ m₀)
        have hm := Nat.mod_lt (oddIco Z).card (by positivity : 0 < 3 ^ m₀)
        rw [mul_comm] at h; omega
      have : ((oddIco Z).card : ℝ) ≤ D_old + (3 : ℝ) ^ m₀ := by
        have : ((oddIco Z).card : ℝ) < D_old + (3 : ℝ) ^ m₀ := by dsimp only [D_old]; exact_mod_cast hrem
        linarith only [this]
      linarith only [this, hodd_Z.1]
    have hDold_ge : (Z / 2) * (1 - 3 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) ≤ D_old := by
      have h3m : (3 : ℝ) ^ m₀ ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * Z :=
        ((div_le_iff₀ hZ_pos).mp h3m0_div_Z).trans
          (mul_le_mul_of_nonneg_right (pow_le_rpow_two_of_le (by linarith only [hL_ge])) hZ_pos.le)
      have h2z : (2 : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * Z := by
        rw [← hZ_2L, mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        have : (4 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L + L) :=
          (by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ)).le.trans (pow_le_rpow_two_of_le (by linarith only [hL_ge]))
        linarith only [this]
      linarith only [hrem_old, h3m, h2z]
    have hDnew_le : D_new ≤ (Z' / 2) * (1 + (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := by
      have h2z' : (2 : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * Z' := by
        have h1 : (4 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * Z' := by
          rw [← two_rpow_log2 hZ'_pos, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          exact (by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ)).le.trans
            (pow_le_rpow_two_of_le (by linarith only [hL_ge, hL'_lo]))
        linarith only [h1]
      linarith only [hM'_hi, h2z']
    rw [div_le_iff₀ hDold_pos]
    have hZ'_eq : Z' / 2 = ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * (Z / 2) := by dsimp only [Z']; ring
    calc D_new ≤ (Z' / 2) * (1 + (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := hDnew_le
      _ = ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * ((Z / 2) * (1 + (2 : ℝ) ^ (-(1 / 20 : ℝ) * L))) := by rw [hZ'_eq]; ring
      _ ≤ ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * ((1 + 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) *
            ((Z / 2) * (1 - 3 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsc : 1 + (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) ≤
              (1 + 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) * (1 - 3 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := by
            nlinarith only [hε, hε0]
          have hmul := mul_le_mul_of_nonneg_left hsc (by linarith only [hZ_pos] : 0 ≤ Z / 2)
          linarith only [hmul]
      _ ≤ ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * ((1 + 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) * D_old) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDold_ge (by positivity)) (by positivity)
      _ = ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * (1 + 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) * D_old := by ring
  have hsum_f : ∑ y : ZMod (3 ^ m₀), f y = (3 : ℝ) ^ m₀ := by
    have := congrArg (fun t => (3 : ℝ) ^ m₀ * t) hfavg
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_one] at this
  -- Fiberwise split over `w ∈ sliceFinset k S`: safe words vs unsafe words!
  have hfib : (∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S),
        if B_sim g₀ M_cap Z_star δ Z n then modelWeight Z m₀ f n else 0) =
      ∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀),
        (((modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_sim g₀ M_cap Z_star δ Z n)).card : ℝ) *
          (f y / D_old) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := syrWord k) (t := sliceFinset k S)
      (fun n hn => mem_sliceFinset_iff.mpr (Finset.mem_filter.mp hn).2)]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun n : ℕ => (n : ZMod (3 ^ m₀))) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_filter]
    have hflt : ((((modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S)).filter (fun n => syrWord k n = w)).filter
          (fun n : ℕ => (n : ZMod (3 ^ m₀)) = y)).filter (fun n => B_sim g₀ M_cap Z_star δ Z n) =
        (modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_sim g₀ M_cap Z_star δ Z n) := by
      ext n; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨⟨⟨h1, _⟩, h3⟩, h4⟩, h5⟩ => ⟨h1, h3, h4, h5⟩,
        fun ⟨h1, h3, h4, h5⟩ => ⟨⟨⟨⟨h1, by rw [h3, mem_sliceFinset_iff.mp hw]⟩, h3⟩, h4⟩, h5⟩⟩
    rw [hflt]
    have hconst : ∑ n ∈ (modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_sim g₀ M_cap Z_star δ Z n),
          modelWeight Z m₀ f n =
        ∑ _n ∈ (modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_sim g₀ M_cap Z_star δ Z n),
          (f y / D_old) :=
      Finset.sum_congr rfl fun n hn => by unfold modelWeight; rw [(Finset.mem_filter.mp hn).2.2.1]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hsplit_safe :
      (∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀),
        (((modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_sim g₀ M_cap Z_star δ Z n)).card : ℝ) *
          (f y / D_old)) =
      (∑ w ∈ safeWords Z M_cap k S, ∑ y : ZMod (3 ^ m₀),
        (((modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_sim g₀ M_cap Z_star δ Z n)).card : ℝ) *
          (f y / D_old)) +
      (∑ w ∈ (sliceFinset k S).filter (fun w => ∃ j ≤ k, M_cap / (8 * Z) < chronMult w j), ∑ y : ZMod (3 ^ m₀),
        (((modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_sim g₀ M_cap Z_star δ Z n)).card : ℝ) *
          (f y / D_old)) := by
    have hcomp : (sliceFinset k S).filter (fun w => ¬ ∀ j ≤ k, chronMult w j ≤ M_cap / (8 * Z)) =
        (sliceFinset k S).filter (fun w => ∃ j ≤ k, M_cap / (8 * Z) < chronMult w j) := by
      ext w; simp only [Finset.mem_filter]; push Not; rfl
    unfold safeWords
    rw [← hcomp, Finset.sum_filter_add_sum_filter_not]
  have hcard_le : ((sliceFinset k S).card : ℝ) ≤ (2 : ℝ) ^ S := by
    have h1 : sliceProb k S ≤ 1 := by have := sum_sliceProb_le_one k {S}; simpa using this
    unfold sliceProb at h1
    rwa [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one (by positivity)] at h1
  -- Unsafe words bounded by `card_word_total_le`: `≤ ∑_{w unsafe} 2^{-S} + 4 * 2^{-(1/20) L}`!
  have hunsafe_le :
      (∑ w ∈ (sliceFinset k S).filter (fun w => ∃ j ≤ k, M_cap / (8 * Z) < chronMult w j), ∑ y : ZMod (3 ^ m₀),
        (((modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_sim g₀ M_cap Z_star δ Z n)).card : ℝ) *
          (f y / D_old)) ≤
      (∑ w ∈ (sliceFinset k S).filter (fun w => ∃ j ≤ k, M_cap / (8 * Z) < chronMult w j), ((2 : ℝ) ^ S)⁻¹) +
      4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
    have hw_bd : ∀ w ∈ (sliceFinset k S).filter (fun w => ∃ j ≤ k, M_cap / (8 * Z) < chronMult w j),
        ∑ y : ZMod (3 ^ m₀),
          (((modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_sim g₀ M_cap Z_star δ Z n)).card : ℝ) *
            (f y / D_old) ≤ ((2 : ℝ) ^ S)⁻¹ + (M_per Z m₀ : ℝ)⁻¹ := by
      intro w hw
      have hw_sl : w ∈ sliceFinset k S := (Finset.mem_filter.mp hw).1
      have hle_y : ∀ y : ZMod (3 ^ m₀),
          (((modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_sim g₀ M_cap Z_star δ Z n)).card : ℝ) *
            (f y / D_old) ≤ ((M_per Z m₀ : ℝ) / (2 : ℝ) ^ S + 1) * (f y / D_old) := by
        intro y
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (hf0 y) hDold_pos.le)
        have hsub : (modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_sim g₀ M_cap Z_star δ Z n) ⊆
            (modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y) :=
          fun n hn => by simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1, hn.2.2.1⟩
        have hc1 : ((modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_sim g₀ M_cap Z_star δ Z n)).card ≤
            M_per Z m₀ / 2 ^ S + 1 := (Finset.card_le_card hsub).trans (card_word_total_le Z hw_sl y)
        have hc2 : ((M_per Z m₀ / 2 ^ S : ℕ) : ℝ) ≤ (M_per Z m₀ : ℝ) / (2 : ℝ) ^ S := by
          rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self (M_per Z m₀) (2 ^ S)
        have hc1r : (((modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_sim g₀ M_cap Z_star δ Z n)).card : ℝ) ≤
            ((M_per Z m₀ / 2 ^ S : ℕ) : ℝ) + 1 := by exact_mod_cast hc1
        linarith
      refine (Finset.sum_le_sum fun y _ => hle_y y).trans ?_
      rw [← Finset.mul_sum, ← Finset.sum_div, hsum_f]
      dsimp only [D_old]; push_cast
      have hsimp : ((M_per Z m₀ : ℝ) / (2 : ℝ) ^ S + 1) * ((3 : ℝ) ^ m₀ / ((M_per Z m₀ : ℝ) * (3 : ℝ) ^ m₀)) =
          ((2 : ℝ) ^ S)⁻¹ + (M_per Z m₀ : ℝ)⁻¹ := by
        field_simp [hM_pos_r.ne', (by positivity : (3 : ℝ) ^ m₀ ≠ 0), (by positivity : (2 : ℝ) ^ S ≠ 0)]
      exact hsimp.le
    have hsum := (Finset.sum_le_sum hw_bd)
    rw [Finset.sum_add_distrib, Finset.sum_const (b := (M_per Z m₀ : ℝ)⁻¹), nsmul_eq_mul] at hsum
    have hcard_sub : (((sliceFinset k S).filter (fun w => ∃ j ≤ k, M_cap / (8 * Z) < chronMult w j)).card : ℝ) ≤ (2 : ℝ) ^ S :=
      (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _) : _ ≤ ((sliceFinset k S).card : ℝ)).trans hcard_le
    have hMinv : (M_per Z m₀ : ℝ)⁻¹ ≤ 4 * (3 : ℝ) ^ m₀ / Z := by
      rw [inv_le_iff_one_le_mul₀ hM_pos_r, div_mul_eq_mul_div, le_div_iff₀ hZ_pos]
      have hMlo' : Z / 4 ≤ (M_per Z m₀ : ℝ) * (3 : ℝ) ^ m₀ := by
        have h1 : Z / 4 ≤ ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ) := hMper_lo
        push_cast at h1; exact h1
      have hcomm : 4 * (3 : ℝ) ^ m₀ * (M_per Z m₀ : ℝ) = 4 * ((M_per Z m₀ : ℝ) * (3 : ℝ) ^ m₀) := by ring
      linarith only [hMlo', hcomm]
    have herr : (((sliceFinset k S).filter (fun w => ∃ j ≤ k, M_cap / (8 * Z) < chronMult w j)).card : ℝ) * (M_per Z m₀ : ℝ)⁻¹ ≤
        4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
      calc _ ≤ (2 : ℝ) ^ S * (4 * (3 : ℝ) ^ m₀ / Z) := mul_le_mul hcard_sub hMinv (by positivity) (by positivity)
        _ = 4 * ((2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z) := by ring
        _ ≤ 4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := mul_le_mul_of_nonneg_left h2S3m0 (by norm_num)
    linarith
  -- Safe words bounded identically to `one_epoch_single_S_le_w261`!
  have hcrt_safe :
      (∑ w ∈ safeWords Z M_cap k S, ∑ y : ZMod (3 ^ m₀),
        (((modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_sim g₀ M_cap Z_star δ Z n)).card : ℝ) *
          (f y / D_old)) ≤
      (1 + 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) *
        (∑ x : ZMod (3 ^ (k + m₀)), P_unnorm k S m₀ f x * ((countBadSim g₀ M_cap Z_star δ Z' (k + m₀) x : ℝ) / D_new)) +
      8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
    have hle1 : (∑ w ∈ safeWords Z M_cap k S, ∑ y : ZMod (3 ^ m₀),
          (((modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_sim g₀ M_cap Z_star δ Z n)).card : ℝ) *
            (f y / D_old)) ≤
        ∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀),
          ((countBadSim g₀ M_cap Z_star δ Z' (k + m₀) (pushRes k m₀ w y) : ℝ) + 2) * (f y / D_old) := by
      refine (Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_right ?_ (div_nonneg (hf0 y) hDold_pos.le)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          Finset.sum_nonneg fun y _ => mul_nonneg (by positivity) (div_nonneg (hf0 y) hDold_pos.le))
      dsimp only [Z']
      exact_mod_cast card_word_badSim_le hZs hδ0 hδ1 hZ_pos hL_ge hZM hk_le hS_lo hS_hi hZS1 hw y
    refine hle1.trans ?_
    have hsplit2 : ∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀),
          ((countBadSim g₀ M_cap Z_star δ Z' (k + m₀) (pushRes k m₀ w y) : ℝ) + 2) * (f y / D_old) =
        (∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀),
          (countBadSim g₀ M_cap Z_star δ Z' (k + m₀) (pushRes k m₀ w y) : ℝ) * (f y / D_old)) +
        (∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀), 2 * (f y / D_old)) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hsplit2]
    refine add_le_add ?_ ?_
    · have hrew : (∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀),
            (countBadSim g₀ M_cap Z_star δ Z' (k + m₀) (pushRes k m₀ w y) : ℝ) * (f y / D_old)) =
          (D_new / D_old) * ((2 : ℝ) ^ S / (3 : ℝ) ^ k) *
            ∑ x : ZMod (3 ^ (k + m₀)), P_unnorm k S m₀ f x * ((countBadSim g₀ M_cap Z_star δ Z' (k + m₀) x : ℝ) / D_new) := by
        unfold P_unnorm
        have h1 : ∑ x : ZMod (3 ^ (k + m₀)),
              ((3 : ℝ) ^ k * ∑ w ∈ sliceFinset k S, ((2 : ℝ) ^ S)⁻¹ *
                ∑ y : ZMod (3 ^ m₀), if pushRes k m₀ w y = x then f y else 0) *
                ((countBadSim g₀ M_cap Z_star δ Z' (k + m₀) x : ℝ) / D_new) =
            (3 : ℝ) ^ k * ((2 : ℝ) ^ S)⁻¹ *
              ∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀),
                f y * ((countBadSim g₀ M_cap Z_star δ Z' (k + m₀) (pushRes k m₀ w y) : ℝ) / D_new) := by
          have hin : ∀ x : ZMod (3 ^ (k + m₀)),
              ((3 : ℝ) ^ k * ∑ w ∈ sliceFinset k S, ((2 : ℝ) ^ S)⁻¹ *
                ∑ y : ZMod (3 ^ m₀), if pushRes k m₀ w y = x then f y else 0) *
                ((countBadSim g₀ M_cap Z_star δ Z' (k + m₀) x : ℝ) / D_new) =
              (3 : ℝ) ^ k * ((2 : ℝ) ^ S)⁻¹ * ∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀),
                if pushRes k m₀ w y = x then f y * ((countBadSim g₀ M_cap Z_star δ Z' (k + m₀) x : ℝ) / D_new) else 0 := fun x => by
            rw [mul_assoc ((3 : ℝ) ^ k), Finset.sum_mul]
            have hw_in : ∀ w ∈ sliceFinset k S,
                (((2 : ℝ) ^ S)⁻¹ * ∑ y : ZMod (3 ^ m₀), if pushRes k m₀ w y = x then f y else 0) *
                  ((countBadSim g₀ M_cap Z_star δ Z' (k + m₀) x : ℝ) / D_new) =
                ((2 : ℝ) ^ S)⁻¹ * ∑ y : ZMod (3 ^ m₀),
                  if pushRes k m₀ w y = x then f y * ((countBadSim g₀ M_cap Z_star δ Z' (k + m₀) x : ℝ) / D_new) else 0 := fun w _ => by
              rw [mul_assoc, Finset.sum_mul]; congr 1
              refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
            rw [Finset.sum_congr rfl hw_in, ← Finset.mul_sum, ← mul_assoc]
          simp_rw [hin, ← Finset.mul_sum]; congr 1
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => by
            rw [Finset.sum_ite_eq Finset.univ, ite_eq_left (Finset.mem_univ _)]
        rw [h1]
        have hcancel : (D_new / D_old) * ((2 : ℝ) ^ S / (3 : ℝ) ^ k) * ((3 : ℝ) ^ k * ((2 : ℝ) ^ S)⁻¹) =
            D_new / D_old := by
          field_simp [(by positivity : (3 : ℝ) ^ k ≠ 0), (by positivity : (2 : ℝ) ^ S ≠ 0), hDold_pos.ne']
        rw [← mul_assoc, hcancel, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by field_simp [hDold_pos.ne', hDnew_pos.ne']
      rw [hrew]
      have hP_nn : 0 ≤ ∑ x : ZMod (3 ^ (k + m₀)),
          P_unnorm k S m₀ f x * ((countBadSim g₀ M_cap Z_star δ Z' (k + m₀) x : ℝ) / D_new) :=
        Finset.sum_nonneg fun x _ => mul_nonneg (by
          unfold P_unnorm; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
            (Finset.sum_nonneg fun y _ => by split_ifs <;> [exact hf0 y; exact le_rfl]))) (by positivity)
      refine mul_le_mul_of_nonneg_right ?_ hP_nn
      calc (D_new / D_old) * ((2 : ℝ) ^ S / (3 : ℝ) ^ k)
          ≤ ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * (1 + 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) *
              ((2 : ℝ) ^ S / (3 : ℝ) ^ k) := mul_le_mul_of_nonneg_right hratio_le (by positivity)
        _ = 1 + 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
            field_simp [(by positivity : (3 : ℝ) ^ k ≠ 0), (by positivity : (2 : ℝ) ^ S ≠ 0)]
    · have heq : ∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀), 2 * (f y / D_old) =
          ((sliceFinset k S).card : ℝ) * (2 * (3 : ℝ) ^ m₀ / D_old) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_div, hsum_f, Finset.sum_const, nsmul_eq_mul]; ring
      rw [heq]
      calc ((sliceFinset k S).card : ℝ) * (2 * (3 : ℝ) ^ m₀ / D_old)
          ≤ (2 : ℝ) ^ S * (2 * (3 : ℝ) ^ m₀ / (Z / 4)) :=
            mul_le_mul hcard_le (div_le_div_of_nonneg_left (by positivity) (by linarith only [hZ_pos]) hMper_lo) (by positivity) (by positivity)
        _ = 8 * ((2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z) := by ring
        _ ≤ 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := mul_le_mul_of_nonneg_left h2S3m0 (by norm_num)
  let Q : ZMod (3 ^ (k + m₀)) → ℝ := fun x =>
    condExp3 hm'_le_k (hSliceUnnorm k S) (projHom 3 (by omega : m' ≤ k + m₀) x)
  have hL1_PQ : l1Norm (k + m₀) (fun x => P_unnorm k S m₀ f x - Q x) ≤ E_mix := by
    have hPsub : ∀ x : ZMod (3 ^ (k + m₀)),
        P_unnorm k S m₀ f x - hSliceUnnorm k S (projHom 3 (by omega : k ≤ k + m₀) x) =
          P_unnorm k S m₀ (fun y => f y - 1) x := fun x => by
      have h1 := P_unnorm_add k S m₀ (fun y => f y - 1) (fun _ => 1) x
      have hf : (fun y => f y - 1 + 1) = f := funext fun y => by ring
      rw [hf, P_unnorm_one] at h1; linarith
    have hsplit_PQ : ∀ x : ZMod (3 ^ (k + m₀)),
        P_unnorm k S m₀ f x - Q x =
          P_unnorm k S m₀ (fun y => f y - 1) x +
          (hSliceUnnorm k S (projHom 3 (by omega : k ≤ k + m₀) x) -
            condExp3 hm'_le_k (hSliceUnnorm k S) (projHom 3 hm'_le_k (projHom 3 (by omega : k ≤ k + m₀) x))) := fun x => by
      have hP1 := hPsub x
      dsimp only [Q]; rw [projHom_comp_w, ← hP1]; ring
    rw [show (fun x => P_unnorm k S m₀ f x - Q x) = _ from funext hsplit_PQ]
    refine (l1Norm_add_le (k + m₀) _ _).trans ?_
    rw [l1Norm_pullback (by omega : k ≤ k + m₀)
      (fun z => hSliceUnnorm k S z - condExp3 hm'_le_k (hSliceUnnorm k S) (projHom 3 hm'_le_k z))]
    exact hMix
  have hPQ_diff :
      (∑ x : ZMod (3 ^ (k + m₀)), P_unnorm k S m₀ f x * ((countBadSim g₀ M_cap Z_star δ Z' (k + m₀) x : ℝ) / D_new)) -
      (∑ x : ZMod (3 ^ (k + m₀)), Q x * ((countBadSim g₀ M_cap Z_star δ Z' (k + m₀) x : ℝ) / D_new)) ≤ E_mix := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ x : ZMod (3 ^ (k + m₀)), |P_unnorm k S m₀ f x - Q x| * (((3 : ℝ) ^ (k + m₀))⁻¹) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← sub_mul]
          have hcb : (countBadSim g₀ M_cap Z_star δ Z' (k + m₀) x : ℝ) / D_new ≤ ((3 : ℝ) ^ (k + m₀))⁻¹ := by
            rw [div_le_iff₀ hDnew_pos]
            have h1 : (countBadSim g₀ M_cap Z_star δ Z' (k + m₀) x : ℝ) ≤ (M_per Z' (k + m₀) : ℝ) := by
              exact_mod_cast countBadSim_le_M_per g₀ M_cap Z_star δ Z' (k + m₀) x
            dsimp only [D_new]; push_cast
            rwa [mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]
          exact (le_abs_self _).trans (by
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (countBadSim g₀ M_cap Z_star δ Z' (k + m₀) x : ℝ) / D_new)]
            exact mul_le_mul_of_nonneg_left hcb (abs_nonneg _))
      _ = l1Norm (k + m₀) (fun x => P_unnorm k S m₀ f x - Q x) := by unfold l1Norm; rw [← Finset.sum_mul, mul_comm]
      _ ≤ E_mix := hL1_PQ
  set g_S : ZMod (3 ^ m') → ℝ := fun z => (sliceProb k S)⁻¹ * condExp3 hm'_le_k (hSliceUnnorm k S) z
  have hsp_pos : 0 < sliceProb k S := sliceProb_pos_of_le hk1 hkS
  have hg_nonneg : ∀ z, 0 ≤ g_S z := fun z =>
    mul_nonneg (inv_nonneg.mpr hsp_pos.le) (condExp3_nonneg hm'_le_k (hSliceUnnorm_nonneg k S) z)
  have hg_avg : ((3 : ℝ) ^ m')⁻¹ * ∑ z : ZMod (3 ^ m'), g_S z = 1 := by
    dsimp only [g_S]
    rw [← Finset.mul_sum, mul_left_comm, avg_condExp3 hm'_le_k (hSliceUnnorm k S), avg_hSliceUnnorm]
    exact inv_mul_cancel₀ hsp_pos.ne'
  have hQ_eq : ∑ x : ZMod (3 ^ (k + m₀)), Q x * ((countBadSim g₀ M_cap Z_star δ Z' (k + m₀) x : ℝ) / D_new) =
      sliceProb k S * (D_co / D_new) *
        ∑ n ∈ modelDomain Z' (k + m₀), if B_sim g₀ M_cap Z_star δ Z' n then modelWeight Z' m' g_S n else 0 := by
    have hQ_g : ∀ x : ZMod (3 ^ (k + m₀)),
        Q x = sliceProb k S * g_S (projHom 3 (by omega : m' ≤ k + m₀) x) := fun x => by
      dsimp only [Q, g_S]; rw [← mul_assoc, mul_inv_cancel₀ hsp_pos.ne', one_mul]
    have hfib' : (∑ n ∈ modelDomain Z' (k + m₀), if B_sim g₀ M_cap Z_star δ Z' n then modelWeight Z' m' g_S n else 0) =
        ∑ x : ZMod (3 ^ (k + m₀)),
          (countBadSim g₀ M_cap Z_star δ Z' (k + m₀) x : ℝ) * (g_S (projHom 3 (by omega : m' ≤ k + m₀) x) / D_co) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun n : ℕ => (n : ZMod (3 ^ (k + m₀))))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter]
      have hflt : ((modelDomain Z' (k + m₀)).filter (fun n : ℕ => (n : ZMod (3 ^ (k + m₀))) = x)).filter
            (fun n => B_sim g₀ M_cap Z_star δ Z' n) =
          (modelDomain Z' (k + m₀)).filter (fun n : ℕ => (n : ZMod (3 ^ (k + m₀))) = x ∧ B_sim g₀ M_cap Z_star δ Z' n) := by
        ext n; simp only [Finset.mem_filter]; tauto
      rw [hflt]
      have hconst : ∑ n ∈ (modelDomain Z' (k + m₀)).filter (fun n : ℕ => (n : ZMod (3 ^ (k + m₀))) = x ∧ B_sim g₀ M_cap Z_star δ Z' n),
            modelWeight Z' m' g_S n =
          ∑ _n ∈ (modelDomain Z' (k + m₀)).filter (fun n : ℕ => (n : ZMod (3 ^ (k + m₀))) = x ∧ B_sim g₀ M_cap Z_star δ Z' n),
            (g_S (projHom 3 (by omega : m' ≤ k + m₀) x) / D_co) :=
        Finset.sum_congr rfl fun n hn => by
          unfold modelWeight; rw [← (Finset.mem_filter.mp hn).2.1]; unfold projHom; rw [map_natCast]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]; rfl
    rw [hfib', Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hDco_pos : 0 < D_co := by
      have hcard := Finset.card_le_card (modelDomain_subset_of_le (Z := Z') (by omega : m' ≤ k + m₀))
      rw [modelDomain_card, modelDomain_card] at hcard
      exact lt_of_lt_of_le hDnew_pos (by dsimp only [D_new, D_co]; exact_mod_cast hcard)
    rw [hQ_g x]; field_simp [hDnew_pos.ne', hDco_pos.ne']
  have hQ_le_bad :
      ∑ x : ZMod (3 ^ (k + m₀)), Q x * ((countBadSim g₀ M_cap Z_star δ Z' (k + m₀) x : ℝ) / D_new) ≤
      sliceProb k S * badProbSim g₀ M_cap Z_star δ Z' m' g_S + 4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
    rw [hQ_eq]
    have hsub_dom : modelDomain Z' (k + m₀) ⊆ modelDomain Z' m' := modelDomain_subset_of_le (by omega)
    have hsum_mono : (∑ n ∈ modelDomain Z' (k + m₀), if B_sim g₀ M_cap Z_star δ Z' n then modelWeight Z' m' g_S n else 0) ≤
        badProbSim g₀ M_cap Z_star δ Z' m' g_S := by
      unfold badProbSim
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_dom fun n _ _ => ?_
      split_ifs
      · unfold modelWeight; exact div_nonneg (hg_nonneg _) (Nat.cast_nonneg _)
      · exact le_rfl
    have hMco_pos : 1 ≤ M_per Z' m' := by
      have hcard := Finset.card_le_card hsub_dom
      rw [modelDomain_card, modelDomain_card] at hcard
      by_contra h0; have : M_per Z' m' = 0 := by omega
      rw [this, zero_mul] at hcard
      have : 0 < M_per Z' (k + m₀) * 3 ^ (k + m₀) := Nat.mul_pos (by omega) (by positivity)
      omega
    have hbad_le1 : badProbSim g₀ M_cap Z_star δ Z' m' g_S ≤ 1 := badProbSim_le_one hMco_pos hg_nonneg hg_avg
    have hsp_le1 : sliceProb k S ≤ 1 := by have := sum_sliceProb_le_one k {S}; simpa using this
    have hDco_diff : D_co - D_new ≤ (3 : ℝ) ^ (k + m₀) := by
      have hrem : (oddIco Z').card < M_per Z' (k + m₀) * 3 ^ (k + m₀) + 3 ^ (k + m₀) := by
        unfold M_per
        have h := Nat.div_add_mod (oddIco Z').card (3 ^ (k + m₀))
        have hm := Nat.mod_lt (oddIco Z').card (by positivity : 0 < 3 ^ (k + m₀))
        rw [mul_comm] at h; omega
      have h1 : D_co ≤ ((oddIco Z').card : ℝ) := by
        dsimp only [D_co]; unfold M_per; exact_mod_cast Nat.div_mul_le_self (oddIco Z').card (3 ^ m')
      have h2 : ((oddIco Z').card : ℝ) ≤ D_new + (3 : ℝ) ^ (k + m₀) := by
        have : ((oddIco Z').card : ℝ) < D_new + (3 : ℝ) ^ (k + m₀) := by dsimp only [D_new]; exact_mod_cast hrem
        linarith only [this]
      linarith only [h1, h2]
    have hratio_co : D_co / D_new ≤ 1 + 4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
      rw [div_le_iff₀ hDnew_pos]
      have h1 : (3 : ℝ) ^ (k + m₀) ≤ 4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * D_new := by
        calc (3 : ℝ) ^ (k + m₀) ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * Z' := (div_le_iff₀ hZ'_pos).mp h3km0
          _ = 4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * (Z' / 4) := by ring
          _ ≤ 4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * D_new := mul_le_mul_of_nonneg_left hM'_lo (by positivity)
      linarith only [hDco_diff, h1]
    calc _ ≤ sliceProb k S * (D_co / D_new) * badProbSim g₀ M_cap Z_star δ Z' m' g_S :=
            mul_le_mul_of_nonneg_left hsum_mono (by positivity)
      _ ≤ sliceProb k S * (1 + 4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) * badProbSim g₀ M_cap Z_star δ Z' m' g_S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio_co hsp_pos.le) (badProbSim_nonneg hg_nonneg)
      _ = sliceProb k S * badProbSim g₀ M_cap Z_star δ Z' m' g_S +
            (sliceProb k S * badProbSim g₀ M_cap Z_star δ Z' m' g_S) * (4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := by ring
      _ ≤ sliceProb k S * badProbSim g₀ M_cap Z_star δ Z' m' g_S + 1 * (4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
          exact (mul_le_mul hsp_le1 hbad_le1 (badProbSim_nonneg hg_nonneg) zero_le_one).trans (by norm_num)
      _ = _ := by ring
  have hP_sum_le : ∑ x : ZMod (3 ^ (k + m₀)), P_unnorm k S m₀ f x * ((countBadSim g₀ M_cap Z_star δ Z' (k + m₀) x : ℝ) / D_new) ≤ 1 := by
    have hP_sum_eq : ∑ x : ZMod (3 ^ (k + m₀)), P_unnorm k S m₀ f x = (3 : ℝ) ^ (k + m₀) * sliceProb k S := by
      unfold P_unnorm sliceProb
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hin : ∀ w ∈ sliceFinset k S,
          ∑ x : ZMod (3 ^ (k + m₀)), ((2 : ℝ) ^ S)⁻¹ * ∑ y : ZMod (3 ^ m₀),
            (if pushRes k m₀ w y = x then f y else 0) = ((2 : ℝ) ^ S)⁻¹ * (3 : ℝ) ^ m₀ := fun w _ => by
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hcol : ∀ y : ZMod (3 ^ m₀),
            (∑ x : ZMod (3 ^ (k + m₀)), if pushRes k m₀ w y = x then f y else 0) = f y := fun y => by
          rw [Finset.sum_ite_eq Finset.univ, ite_eq_left (Finset.mem_univ _)]
        simp_rw [hcol, hsum_f]
      rw [Finset.sum_congr rfl hin, ← Finset.sum_mul, pow_add]; ring
    have hsp_le1 : sliceProb k S ≤ 1 := by have := sum_sliceProb_le_one k {S}; simpa using this
    calc _ ≤ ∑ x : ZMod (3 ^ (k + m₀)), P_unnorm k S m₀ f x * ((3 : ℝ) ^ (k + m₀))⁻¹ := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (by
            unfold P_unnorm; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
              mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => by split_ifs <;> [exact hf0 y; exact le_rfl])))
          rw [div_le_iff₀ hDnew_pos]
          have h1 : (countBadSim g₀ M_cap Z_star δ Z' (k + m₀) x : ℝ) ≤ (M_per Z' (k + m₀) : ℝ) := by
            exact_mod_cast countBadSim_le_M_per g₀ M_cap Z_star δ Z' (k + m₀) x
          dsimp only [D_new]; push_cast
          rwa [mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]
      _ = sliceProb k S := by
          rw [← Finset.sum_mul, hP_sum_eq, mul_comm ((3 : ℝ) ^ (k + m₀)), mul_assoc,
              mul_inv_cancel₀ (by positivity), mul_one]
      _ ≤ 1 := hsp_le1
  have hP_nn : 0 ≤ ∑ x : ZMod (3 ^ (k + m₀)), P_unnorm k S m₀ f x * ((countBadSim g₀ M_cap Z_star δ Z' (k + m₀) x : ℝ) / D_new) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (by
      unfold P_unnorm; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => by split_ifs <;> [exact hf0 y; exact le_rfl])))
      (by positivity)
  have h8 : (1 + 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) *
        (∑ x : ZMod (3 ^ (k + m₀)), P_unnorm k S m₀ f x * ((countBadSim g₀ M_cap Z_star δ Z' (k + m₀) x : ℝ) / D_new)) ≤
      (∑ x : ZMod (3 ^ (k + m₀)), P_unnorm k S m₀ f x * ((countBadSim g₀ M_cap Z_star δ Z' (k + m₀) x : ℝ) / D_new)) +
      8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
    nlinarith only [hP_sum_le, hP_nn, hε0]
  linarith only [hfib, hsplit_safe, hunsafe_le, hcrt_safe, h8, hPQ_diff, hQ_le_bad, hε0]

/-- Extracted off-window bound for `badProbSim_one_epoch_contraction` (keeps heartbeat budget brisk). -/
private lemma badProbSim_notG_le {g₀ k m₀ : ℕ} {M_cap Z_star δ δ_eff Z : ℝ}
    (hk1 : 1 ≤ k) (hδe0 : 0 < δ_eff) (hδe1 : δ_eff ≤ 1 / 20)
    (hZ_pos : 0 < Z) (hMper_pos : 1 ≤ M_per Z m₀)
    (hMper_lo : Z / 4 ≤ ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ))
    {f : ZMod (3 ^ m₀) → ℝ} (hf0 : ∀ y, 0 ≤ f y)
    (hfavg : ((3 : ℝ) ^ m₀)⁻¹ * ∑ y : ZMod (3 ^ m₀), f y = 1) :
    let G_k : Finset ℕ := tightWindow k δ_eff
    (∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) ∉ G_k),
      if B_sim g₀ M_cap Z_star δ Z n then modelWeight Z m₀ f n else 0) ≤
    2 * Real.exp (-(δ_eff ^ 2 / 8) * (k : ℝ)) + ∑ S ∈ G_k, (4 * (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z) := by
  intro G_k
  have hdrop : (∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) ∉ G_k),
        if B_sim g₀ M_cap Z_star δ Z n then modelWeight Z m₀ f n else 0) ≤
      ∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) ∉ G_k), modelWeight Z m₀ f n :=
    Finset.sum_le_sum fun n _ => by
      split_ifs
      · exact le_rfl
      · unfold modelWeight; exact div_nonneg (hf0 _) (Nat.cast_nonneg _)
  have hcomp : ∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) ∉ G_k), modelWeight Z m₀ f n =
      1 - ∑ S ∈ G_k, ∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S), modelWeight Z m₀ f n := by
    have htot := sum_modelWeight_eq_one hMper_pos hfavg
    have hsp := Finset.sum_filter_add_sum_filter_not (modelDomain Z m₀)
      (fun n => wordSum0 (syrWord k n) ∈ G_k) (modelWeight Z m₀ f)
    have hfib : ∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) ∈ G_k), modelWeight Z m₀ f n =
        ∑ S ∈ G_k, ∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S), modelWeight Z m₀ f n := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => wordSum0 (syrWord k n))
        (fun n hn => (Finset.mem_filter.mp hn).2)]
      refine Finset.sum_congr rfl fun S hS => ?_
      congr 1; ext n; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h3 ▸ hS⟩, h3⟩⟩
    linarith
  have hS_ge : ∀ S ∈ G_k,
      sliceProb k S - 4 * (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z ≤
      ∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S), modelWeight Z m₀ f n := by
    intro S _
    have hfib_w : ∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S), modelWeight Z m₀ f n =
        ∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀),
          (((modelDomain Z m₀).filter (fun n => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y)).card : ℝ) *
            (f y / ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := syrWord k) (t := sliceFinset k S)
        (fun n hn => mem_sliceFinset_iff.mpr (Finset.mem_filter.mp hn).2)]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun n : ℕ => (n : ZMod (3 ^ m₀))) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hflt : (((modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S)).filter (fun n => syrWord k n = w)).filter
            (fun n : ℕ => (n : ZMod (3 ^ m₀)) = y) =
          (modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y) := by
        ext n; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨⟨h1, _⟩, h3⟩, h4⟩ => ⟨h1, h3, h4⟩,
          fun ⟨h1, h3, h4⟩ => ⟨⟨⟨h1, by rw [h3, mem_sliceFinset_iff.mp hw]⟩, h3⟩, h4⟩⟩
      rw [hflt]
      have hconst : ∑ n ∈ (modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y),
            modelWeight Z m₀ f n =
          ∑ _n ∈ (modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y),
            (f y / ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ)) :=
        Finset.sum_congr rfl fun n hn => by unfold modelWeight; rw [(Finset.mem_filter.mp hn).2.2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hfib_w]
    have hsum_f : ∑ y : ZMod (3 ^ m₀), f y = (3 : ℝ) ^ m₀ := by
      have := congrArg (fun t => (3 : ℝ) ^ m₀ * t) hfavg
      rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_one] at this
    have hM_pos_r : (0 : ℝ) < (M_per Z m₀ : ℝ) := by exact_mod_cast (by omega : 0 < M_per Z m₀)
    have hlow_w : ∀ w ∈ sliceFinset k S,
        ((2 : ℝ) ^ S)⁻¹ - (M_per Z m₀ : ℝ)⁻¹ ≤
        ∑ y : ZMod (3 ^ m₀),
          (((modelDomain Z m₀).filter (fun n => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y)).card : ℝ) *
            (f y / ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ)) := by
      intro w hw
      have hdiv_ge : (M_per Z m₀ : ℝ) / (2 : ℝ) ^ S - 1 ≤ ((M_per Z m₀ / 2 ^ S : ℕ) : ℝ) := by
        have h1 : M_per Z m₀ < (M_per Z m₀ / 2 ^ S + 1) * 2 ^ S := by
          have hda := Nat.div_add_mod (M_per Z m₀) (2 ^ S)
          have hml := Nat.mod_lt (M_per Z m₀) (by positivity : 0 < 2 ^ S)
          rw [add_mul, one_mul, mul_comm (M_per Z m₀ / 2 ^ S)]; omega
        have h2 : (M_per Z m₀ : ℝ) ≤ (((M_per Z m₀ / 2 ^ S : ℕ) : ℝ) + 1) * (2 : ℝ) ^ S := by
          have : (M_per Z m₀ : ℝ) < (((M_per Z m₀ / 2 ^ S : ℕ) : ℝ) + 1) * (2 : ℝ) ^ S := by exact_mod_cast h1
          linarith
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
      have hle_sum : ∑ y : ZMod (3 ^ m₀),
            ((M_per Z m₀ : ℝ) / (2 : ℝ) ^ S - 1) * (f y / ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ)) ≤
          ∑ y : ZMod (3 ^ m₀),
            (((modelDomain Z m₀).filter (fun n => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y)).card : ℝ) *
              (f y / ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
          (hdiv_ge.trans (by exact_mod_cast card_word_total_ge Z hw y)) (div_nonneg (hf0 y) (Nat.cast_nonneg _))
      refine le_trans ?_ hle_sum
      rw [← Finset.mul_sum, ← Finset.sum_div, hsum_f]; push_cast
      have hsimp : ((M_per Z m₀ : ℝ) / (2 : ℝ) ^ S - 1) * ((3 : ℝ) ^ m₀ / ((M_per Z m₀ : ℝ) * (3 : ℝ) ^ m₀)) =
          ((2 : ℝ) ^ S)⁻¹ - (M_per Z m₀ : ℝ)⁻¹ := by
        field_simp [hM_pos_r.ne', (by positivity : (3 : ℝ) ^ m₀ ≠ 0), (by positivity : (2 : ℝ) ^ S ≠ 0)]
      exact hsimp.symm.le
    have hsum_w := Finset.sum_le_sum hlow_w
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul] at hsum_w
    have hcard_le : ((sliceFinset k S).card : ℝ) ≤ (2 : ℝ) ^ S := by
      have h1 : sliceProb k S ≤ 1 := by have := sum_sliceProb_le_one k {S}; simpa using this
      unfold sliceProb at h1
      rwa [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one (by positivity)] at h1
    have hMinv : (M_per Z m₀ : ℝ)⁻¹ ≤ 4 * (3 : ℝ) ^ m₀ / Z := by
      rw [inv_le_iff_one_le_mul₀ hM_pos_r, div_mul_eq_mul_div, le_div_iff₀ hZ_pos]
      have hMlo' : Z / 4 ≤ (M_per Z m₀ : ℝ) * (3 : ℝ) ^ m₀ := by
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hMper_lo
      have hcomm : 4 * (3 : ℝ) ^ m₀ * (M_per Z m₀ : ℝ) = 4 * ((M_per Z m₀ : ℝ) * (3 : ℝ) ^ m₀) := by ring
      linarith only [hMlo', hcomm]
    have herr : ((sliceFinset k S).card : ℝ) * (M_per Z m₀ : ℝ)⁻¹ ≤ 4 * (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z := by
      calc _ ≤ (2 : ℝ) ^ S * (4 * (3 : ℝ) ^ m₀ / Z) := mul_le_mul hcard_le hMinv (by positivity) (by positivity)
        _ = 4 * (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z := by ring
    have hsp_eq : sliceProb k S = ((sliceFinset k S).card : ℝ) * ((2 : ℝ) ^ S)⁻¹ := by
      unfold sliceProb; rw [Finset.sum_const, nsmul_eq_mul]
    linarith only [hsum_w, herr, hsp_eq]
  have hsum_G := Finset.sum_le_sum hS_ge
  rw [Finset.sum_sub_distrib] at hsum_G
  have hch := tight_window_geom_chernoff k hk1 hδe0 (by linarith)
  linarith

/-- 1-epoch contraction for `badProbSim` with Doob peak cost `8 * Z / M_cap` + tight-window Chernoff. -/
private lemma badProbSim_one_epoch_contraction :
    ∃ C_step c_step : ℝ, 0 < C_step ∧ 0 < c_step ∧
      ∀ (g₀ : ℕ) (M_cap Z_star δ Z : ℝ), 1 ≤ Z_star → 0 < δ → δ ≤ 1 / 20 →
        0 < Z → (100000 : ℝ) ≤ log2 Z → 2 * Z ≤ M_cap →
        ∀ (m₀ : ℕ), m₀ ^ 2 ≤ Nat.floor (log2 Z) →
        ∀ (f : ZMod (3 ^ m₀) → ℝ), (∀ y, 0 ≤ f y) →
          ((3 : ℝ) ^ m₀)⁻¹ * ∑ y : ZMod (3 ^ m₀), f y = 1 →
          let k : ℕ := Nat.floor ((9 / 20 : ℝ) * log2 Z)
          let δ_eff : ℝ := if Z ≤ Z_star then (1 / 20 : ℝ) else δ
          let G_k : Finset ℕ := tightWindow k δ_eff
          let Z_S : ℕ → ℝ := fun S => ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z
          let m'_S : ℕ → ℕ := fun S => Nat.floor (Real.sqrt (log2 (Z_S S)))
          (∀ S ∈ G_k, (79 / 100 : ℝ) * log2 Z ≤ log2 (Z_S S) ∧ log2 (Z_S S) ≤ (85 / 100 : ℝ) * log2 Z ∧
            Z_S S ≤ Z / 2 ∧ (m'_S S) ^ 2 ≤ Nat.floor (log2 (Z_S S)) ∧ m'_S S ≤ k) ∧
          badProbSim g₀ M_cap Z_star δ Z m₀ f ≤
            (∑ S ∈ G_k, sliceProb k S *
              (if h : m'_S S ≤ k then
                badProbSim g₀ M_cap Z_star δ (Z_S S) (m'_S S)
                  (fun z => (sliceProb k S)⁻¹ * condExp3 h (hSliceUnnorm k S) z)
              else 0)) +
            8 * Z / M_cap +
            (if Z ≤ Z_star then 0 else 2 * Real.exp (-(δ ^ 2 / 24) * log2 Z)) +
            C_step * Real.exp (-c_step * (Real.log (log2 Z)) ^ 2) := by
  obtain ⟨C3, c3, hC3, hc3, hT3⟩ := theorem_termB_coarsening_quasipoly_decay
  obtain ⟨C4, c4, hC4, hc4, hT4⟩ := theorem_termA_three_factor_quasipoly_decay
  set c_mix : ℝ := min c3 c4
  have hc_mix : 0 < c_mix := lt_min hc3 hc4
  set c_0 : ℝ := c_mix / 4
  have hc_0 : 0 < c_0 := by positivity
  set c_step : ℝ := c_0 / 2
  have hc_step : 0 < c_step := by positivity
  set α_1 : ℝ := (1 / 20 : ℝ) ^ 2 / 24
  have hα_1 : 0 < α_1 := by positivity
  set α_2 : ℝ := Real.log 2 / 20
  have hα_2 : 0 < α_2 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  set C_err1 : ℝ := 2 * Real.exp (64 * c_step ^ 2 / α_1)
  set C_err2 : ℝ := 2 * (C3 + C4) * Real.exp (1 / (2 * c_0))
  set C_err3 : ℝ := 72 * Real.exp (64 * c_0 ^ 2 / α_2) * Real.exp (1 / (2 * c_0))
  set C_step : ℝ := C_err1 + C_err2 + C_err3
  have hC_step_pos : 0 < C_step := by positivity
  refine ⟨C_step, c_step, hC_step_pos, hc_step,
    fun g₀ M_cap Z_star δ Z hZs hδ0 hδ1 hZ_pos hL_ge hZM m₀ hm₀ f hf0 hfavg => ?_⟩
  set L : ℝ := log2 Z
  have hL_pos : 0 < L := by linarith
  have hL_ge1 : (1 : ℝ) ≤ L := by linarith
  set k : ℕ := Nat.floor ((9 / 20 : ℝ) * L)
  have hk_le : (k : ℝ) ≤ (9 / 20 : ℝ) * L := Nat.floor_le (by positivity)
  have hk_gt : (9 / 20 : ℝ) * L - 1 < (k : ℝ) := by
    have := Nat.lt_floor_add_one ((9 / 20 : ℝ) * L); linarith
  have hk_ge_L3 : L / 3 ≤ (k : ℝ) := by linarith
  have hk1 : 1 ≤ k := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (k : ℝ))
  have hm₀_le_L : (m₀ : ℝ) ≤ (1 / 200 : ℝ) * L := by
    have h1 : (m₀ : ℝ) ^ 2 ≤ L := (by exact_mod_cast hm₀ : (m₀ : ℝ) ^ 2 ≤ (Nat.floor L : ℝ)).trans (Nat.floor_le hL_pos.le)
    have hsq : L ≤ ((1 / 200 : ℝ) * L) ^ 2 := by nlinarith only [hL_ge]
    calc (m₀ : ℝ) = Real.sqrt ((m₀ : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt L := Real.sqrt_le_sqrt h1
      _ ≤ Real.sqrt (((1 / 200 : ℝ) * L) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (1 / 200 : ℝ) * L := Real.sqrt_sq (by positivity)
  have hm₀_sq_le_4k : m₀ ^ 2 ≤ 4 * k := by
    have h1 : (m₀ : ℝ) ^ 2 ≤ 4 * (k : ℝ) := by
      have h2 : (m₀ : ℝ) ^ 2 ≤ (Nat.floor L : ℝ) := by exact_mod_cast hm₀
      have h3 : (m₀ : ℝ) ^ 2 ≤ L := h2.trans (Nat.floor_le hL_pos.le)
      linarith
    exact_mod_cast h1
  set δ_eff : ℝ := if Z ≤ Z_star then (1 / 20 : ℝ) else δ
  have hδe0 : 0 < δ_eff := by dsimp [δ_eff]; split_ifs <;> linarith
  have hδe1 : δ_eff ≤ 1 / 20 := by dsimp [δ_eff]; split_ifs <;> linarith
  set G_k : Finset ℕ := tightWindow k δ_eff
  set Z_S : ℕ → ℝ := fun S => ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z
  set m'_S : ℕ → ℕ := fun S => Nat.floor (Real.sqrt (log2 (Z_S S)))
  have h3m0_le : (3 : ℝ) ^ m₀ ≤ (2 : ℝ) ^ ((1 / 100 : ℝ) * L) :=
    (three_pow_le_rpow_two m₀).trans (pow_le_rpow_two_of_le (by linarith))
  have hZ_2L : (2 : ℝ) ^ L = Z := two_rpow_log2 hZ_pos
  have h3m0_div_Z : (3 : ℝ) ^ m₀ / Z ≤ (2 : ℝ) ^ (-(99 / 100 : ℝ) * L) := by
    rw [div_le_iff₀ hZ_pos, ← hZ_2L, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact h3m0_le.trans (le_of_eq (by congr 1; ring))
  have hZ_ge_1000 : (1000 : ℝ) ≤ Z := by
    calc (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ L := pow_le_rpow_two_of_le (by linarith)
      _ = Z := hZ_2L
  have hodd_Z := oddIco_card_bounds (by linarith : (2 : ℝ) ≤ Z)
  have hMper_lo : Z / 4 ≤ ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ) := by
    have hrem : (oddIco Z).card < M_per Z m₀ * 3 ^ m₀ + 3 ^ m₀ := by
      unfold M_per
      have h := Nat.div_add_mod (oddIco Z).card (3 ^ m₀)
      have hm := Nat.mod_lt (oddIco Z).card (by positivity : 0 < 3 ^ m₀)
      rw [mul_comm] at h; omega
    have hrem_r : ((oddIco Z).card : ℝ) ≤ ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ) + (3 : ℝ) ^ m₀ := by
      have : ((oddIco Z).card : ℝ) < ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ) + (3 : ℝ) ^ m₀ := by exact_mod_cast hrem
      linarith
    have h3m0_small : (3 : ℝ) ^ m₀ ≤ Z / 8 := by
      calc (3 : ℝ) ^ m₀ ≤ (2 : ℝ) ^ ((1 / 100 : ℝ) * L) := h3m0_le
        _ ≤ Z / 8 := by
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8), ← hZ_2L]
            calc (2 : ℝ) ^ ((1 / 100 : ℝ) * L) * 8 = (2 : ℝ) ^ ((1 / 100 : ℝ) * L) * (2 : ℝ) ^ (3 : ℝ) := by norm_num
              _ = (2 : ℝ) ^ ((1 / 100 : ℝ) * L + 3) := (Real.rpow_add (by norm_num) _ _).symm
              _ ≤ (2 : ℝ) ^ L := pow_le_rpow_two_of_le (by linarith)
    linarith [hodd_Z.1]
  have hMper_pos : 1 ≤ M_per Z m₀ := by
    by_contra h0; have hM0 : M_per Z m₀ = 0 := by omega
    rw [hM0, zero_mul, Nat.cast_zero] at hMper_lo; linarith
  have hG_params : ∀ S ∈ G_k,
      (79 / 100 : ℝ) * L ≤ log2 (Z_S S) ∧ log2 (Z_S S) ≤ (85 / 100 : ℝ) * L ∧
      Z_S S ≤ Z / 2 ∧
      (m'_S S) ^ 2 ≤ Nat.floor (log2 (Z_S S)) ∧ m'_S S ≤ k ∧
      1 ≤ m'_S S ∧ k ≤ 4 * (m'_S S) ^ 2 ∧ S ≤ 3 * k ∧ k ≤ S ∧
      (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) ∧
      (3 : ℝ) ^ (k + m₀) / Z_S S ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
    intro S hS
    simp only [G_k, tightWindow, Finset.mem_filter, Finset.mem_range] at hS
    obtain ⟨hS_lt, hS_lo, hS_hi⟩ := hS
    have hSk : S ≤ 3 * k := by omega
    have hS_lo_r : (39 / 20 : ℝ) * (k : ℝ) ≤ (S : ℝ) := by nlinarith
    have hS_hi_r : (S : ℝ) ≤ (41 / 20 : ℝ) * (k : ℝ) := by nlinarith
    have hkS : k ≤ S := by exact_mod_cast (by linarith : (k : ℝ) ≤ (S : ℝ))
    have hZS_pos : 0 < Z_S S := by dsimp only [Z_S]; positivity
    have hlogZS : log2 (Z_S S) = (k : ℝ) * log2 3 - (S : ℝ) + L := by
      dsimp only [Z_S]
      rw [log2_mul (by positivity) hZ_pos, log2_div (by positivity) (by positivity), log2_pow, log2_two_pow]
    have h3b := log2_three_bounds
    have hL'_lo : (79 / 100 : ℝ) * L ≤ log2 (Z_S S) := by
      have h1 : (19 / 12 : ℝ) * (k : ℝ) ≤ (k : ℝ) * log2 3 := by
        rw [mul_comm (19 / 12 : ℝ)]; exact mul_le_mul_of_nonneg_left h3b.1.le (Nat.cast_nonneg k)
      linarith
    have hL'_hi : log2 (Z_S S) ≤ (85 / 100 : ℝ) * L := by
      have h1 : (k : ℝ) * log2 3 ≤ (8 / 5 : ℝ) * (k : ℝ) := by
        rw [mul_comm (8 / 5 : ℝ)]; exact mul_le_mul_of_nonneg_left h3b.2.le (Nat.cast_nonneg k)
      linarith
    have hZS_half : Z_S S ≤ Z / 2 := by
      rw [← two_rpow_log2 hZS_pos, ← hZ_2L]
      calc (2 : ℝ) ^ log2 (Z_S S) ≤ (2 : ℝ) ^ (L - 1) := pow_le_rpow_two_of_le (by linarith)
        _ = (2 : ℝ) ^ L / 2 := by
            rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg_one, div_eq_mul_inv]
    have hL'_pos : 0 < log2 (Z_S S) := by linarith
    have hm'_sq_le : (m'_S S) ^ 2 ≤ Nat.floor (log2 (Z_S S)) := by
      have h1 := Nat.floor_le (Real.sqrt_nonneg (log2 (Z_S S)))
      have h2 : ((m'_S S : ℝ)) ^ 2 ≤ log2 (Z_S S) :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2).trans (Real.sq_sqrt hL'_pos.le).le
      exact Nat.le_floor (by exact_mod_cast h2)
    have hm'_ge_100 : 100 ≤ m'_S S := by
      have h1 : (100 : ℝ) ≤ Real.sqrt (log2 (Z_S S)) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]; exact Real.sqrt_le_sqrt (by linarith)
      exact Nat.le_floor h1
    have hm'_le_k : m'_S S ≤ k := by
      have h1 := Nat.floor_le (Real.sqrt_nonneg (log2 (Z_S S)))
      have h2 : Real.sqrt (log2 (Z_S S)) ≤ (k : ℝ) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg k)]; exact Real.sqrt_le_sqrt (by nlinarith only [hL'_hi, hk_ge_L3, hL_ge])
      exact_mod_cast h1.trans h2
    have hk_le_4m'2 : k ≤ 4 * (m'_S S) ^ 2 := by
      have h1 : Real.sqrt (log2 (Z_S S)) - 1 < (m'_S S : ℝ) := by
        have := Nat.lt_floor_add_one (Real.sqrt (log2 (Z_S S))); linarith
      have hsq_ge : (100 : ℝ) ≤ Real.sqrt (log2 (Z_S S)) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]; exact Real.sqrt_le_sqrt (by linarith)
      have h2 : (1 / 2 : ℝ) * Real.sqrt (log2 (Z_S S)) ≤ (m'_S S : ℝ) := by linarith
      have h3 : (1 / 4 : ℝ) * log2 (Z_S S) ≤ ((m'_S S : ℝ)) ^ 2 := by
        calc (1 / 4 : ℝ) * log2 (Z_S S) = ((1 / 2 : ℝ) * Real.sqrt (log2 (Z_S S))) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hL'_pos.le]; ring
          _ ≤ ((m'_S S : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      exact_mod_cast (by linarith : (k : ℝ) ≤ 4 * ((m'_S S : ℝ)) ^ 2)
    have h2S3m0 : (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
      rw [div_le_iff₀ hZ_pos, ← hZ_2L, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      calc (2 : ℝ) ^ S * (3 : ℝ) ^ m₀
          ≤ (2 : ℝ) ^ (S : ℝ) * (2 : ℝ) ^ ((1 / 100 : ℝ) * L) := by
            rw [Real.rpow_natCast]; exact mul_le_mul_of_nonneg_left h3m0_le (by positivity)
        _ = (2 : ℝ) ^ ((S : ℝ) + (1 / 100 : ℝ) * L) := (Real.rpow_add (by norm_num) _ _).symm
        _ ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L + L) := pow_le_rpow_two_of_le (by linarith)
    have h3km0 : (3 : ℝ) ^ (k + m₀) / Z_S S ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
      rw [div_le_iff₀ hZS_pos, ← two_rpow_log2 hZS_pos, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      calc (3 : ℝ) ^ (k + m₀) = (3 : ℝ) ^ k * (3 : ℝ) ^ m₀ := pow_add 3 k m₀
        _ ≤ (2 : ℝ) ^ ((8 / 5 : ℝ) * (k : ℝ)) * (2 : ℝ) ^ ((1 / 100 : ℝ) * L) :=
            mul_le_mul (three_pow_le_rpow_two k) h3m0_le (by positivity) (by positivity)
        _ = (2 : ℝ) ^ ((8 / 5 : ℝ) * (k : ℝ) + (1 / 100 : ℝ) * L) := (Real.rpow_add (by norm_num) _ _).symm
        _ ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L + log2 (Z_S S)) := pow_le_rpow_two_of_le (by linarith)
    exact ⟨hL'_lo, hL'_hi, hZS_half, hm'_sq_le, hm'_le_k, by omega, hk_le_4m'2, hSk, hkS, h2S3m0, h3km0⟩
  refine ⟨fun S hS => let p := hG_params S hS; ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1⟩, ?_⟩
  have hpart_bad : badProbSim g₀ M_cap Z_star δ Z m₀ f =
      (∑ S ∈ G_k, ∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S),
        if B_sim g₀ M_cap Z_star δ Z n then modelWeight Z m₀ f n else 0) +
      (∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) ∉ G_k),
        if B_sim g₀ M_cap Z_star δ Z n then modelWeight Z m₀ f n else 0) := by
    unfold badProbSim
    rw [← Finset.sum_filter_add_sum_filter_not (modelDomain Z m₀) (fun n => wordSum0 (syrWord k n) ∈ G_k)]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => wordSum0 (syrWord k n))
      (fun n hn => (Finset.mem_filter.mp hn).2)]
    refine Finset.sum_congr rfl fun S hS => ?_
    congr 1; ext n; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h3 ▸ hS⟩, h3⟩⟩
  have hnotG_le : (∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) ∉ G_k),
        if B_sim g₀ M_cap Z_star δ Z n then modelWeight Z m₀ f n else 0) ≤
      2 * Real.exp (-(δ_eff ^ 2 / 8) * (k : ℝ)) + ∑ S ∈ G_k, (4 * (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z) :=
    badProbSim_notG_le hk1 hδe0 hδe1 hZ_pos hMper_pos hMper_lo hf0 hfavg
  have hlog_k_ge : (1 / 2 : ℝ) * Real.log L ≤ Real.log (k : ℝ) := by
    have hL_le_k2 : L ≤ (k : ℝ) ^ 2 := by nlinarith only [hk_ge_L3, hL_ge]
    have h1 := Real.log_le_log hL_pos hL_le_k2
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hlog_k_sq : (1 / 4 : ℝ) * (Real.log L) ^ 2 ≤ (Real.log (k : ℝ)) ^ 2 := by
    have h := pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.log_nonneg hL_ge1)) hlog_k_ge 2
    linarith
  have hS_upper : ∀ S ∈ G_k,
      (∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S),
        if B_sim g₀ M_cap Z_star δ Z n then modelWeight Z m₀ f n else 0) ≤
      sliceProb k S *
        (if h : m'_S S ≤ k then
          badProbSim g₀ M_cap Z_star δ (Z_S S) (m'_S S)
            (fun z => (sliceProb k S)⁻¹ * condExp3 h (hSliceUnnorm k S) z)
        else 0) +
      (∑ w ∈ (sliceFinset k S).filter (fun w => ∃ j ≤ k, M_cap / (8 * Z) < chronMult w j), ((2 : ℝ) ^ S)⁻¹) +
      ((C3 + C4) * Real.exp (-c_0 * (Real.log L) ^ 2) + 32 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := by
    intro S hS
    obtain ⟨hL'_lo, _, _, _, hm'_le_k, hm'_1, hk_4m'2, hSk, hkS, h2S3m0, h3km0⟩ := hG_params S hS
    have hS_bounds := (Finset.mem_filter.mp hS).2
    rw [dite_eq_left hm'_le_k]
    have hMix : l1Norm (k + m₀) (P_unnorm k S m₀ (fun y => f y - 1)) +
        l1Norm k (fun x => hSliceUnnorm k S x - condExp3 hm'_le_k (hSliceUnnorm k S) (projHom 3 hm'_le_k x)) ≤
        (C3 + C4) * Real.exp (-c_0 * (Real.log L) ^ 2) := by
      have h3 := hT3 k (m'_S S) S hm'_le_k hm'_1 hk_4m'2 hSk
      have h4 := hT4 k m₀ S hk1 hm₀_sq_le_4k hSk f hf0 hfavg
      have he3 : Real.exp (-c3 * (Real.log (k : ℝ)) ^ 2) ≤ Real.exp (-c_0 * (Real.log L) ^ 2) :=
        Real.exp_le_exp.mpr (by
          have : c_mix ≤ c3 := min_le_left c3 c4
          dsimp only [c_0]; nlinarith [sq_nonneg (Real.log (k : ℝ))])
      have he4 : Real.exp (-c4 * (Real.log (k : ℝ)) ^ 2) ≤ Real.exp (-c_0 * (Real.log L) ^ 2) :=
        Real.exp_le_exp.mpr (by
          have : c_mix ≤ c4 := min_le_right c3 c4
          dsimp only [c_0]; nlinarith [sq_nonneg (Real.log (k : ℝ))])
      linarith [h3.trans (mul_le_mul_of_nonneg_left he3 hC3.le), h4.trans (mul_le_mul_of_nonneg_left he4 hC4.le)]
    exact one_epoch_single_S_sim_le hZs hδ0 hδ1 hZ_pos hL_ge hZM hk1 hk_le hkS hm'_le_k
      hS_bounds.1 hS_bounds.2 h3m0_div_Z h2S3m0 hL'_lo h3km0 hf0 hfavg hMper_lo hMix
  have hsum_G_upper := Finset.sum_le_sum hS_upper
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_G_upper
  have hdoob_sum :
      ∑ S ∈ G_k, ∑ w ∈ (sliceFinset k S).filter (fun w => ∃ j ≤ k, M_cap / (8 * Z) < chronMult w j), ((2 : ℝ) ^ S)⁻¹ ≤
      8 * Z / M_cap := by
    have hsub : G_k ⊆ Finset.Icc k (3 * k) := fun S hS => by
      have p := hG_params S hS
      exact Finset.mem_Icc.mpr ⟨p.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1⟩
    have hMcap_pos : 0 < M_cap := by linarith
    calc _ ≤ ∑ S ∈ Finset.Icc k (3 * k),
            ∑ w ∈ (sliceFinset k S).filter (fun w => ∃ j ≤ k, M_cap / (8 * Z) < chronMult w j), ((2 : ℝ) ^ S)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity
      _ ≤ 1 / (M_cap / (8 * Z)) := finite_doob_syracuse_slices k (M_cap / (8 * Z)) (by positivity)
      _ = 8 * Z / M_cap := by field_simp [hZ_pos.ne', hMcap_pos.ne']
  have hGk_card : (G_k.card : ℝ) ≤ 2 * L := by
    have h1 : G_k.card ≤ 3 * k + 1 := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Finset.card_range])
    have h2 : (G_k.card : ℝ) ≤ 3 * (k : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have htail_sum : ∑ S ∈ G_k, (4 * (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z) ≤ 8 * L * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
    calc _ ≤ ∑ _S ∈ G_k, (4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := by
          refine Finset.sum_le_sum fun S hS => ?_
          have h2 := (hG_params S hS).2.2.2.2.2.2.2.2.2.1
          linarith [show 4 * (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z = 4 * ((2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z) by ring]
      _ = (G_k.card : ℝ) * (4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * L) * (4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := mul_le_mul_of_nonneg_right hGk_card (by positivity)
      _ = 8 * L * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by ring
  have hch_split : 2 * Real.exp (-(δ_eff ^ 2 / 8) * (k : ℝ)) ≤
      (if Z ≤ Z_star then 0 else 2 * Real.exp (-(δ ^ 2 / 24) * L)) +
      C_err1 * Real.exp (-c_step * (Real.log L) ^ 2) := by
    by_cases hZZs : Z ≤ Z_star
    · rw [ite_eq_left hZZs, zero_add]
      have hδe_eq : δ_eff = 1 / 20 := ite_eq_left hZZs
      rw [hδe_eq]
      have hpow : Real.exp (-((1 / 20 : ℝ) ^ 2 / 8) * (k : ℝ)) ≤ Real.exp (-α_1 * L) :=
        Real.exp_le_exp.mpr (by dsimp [α_1]; linarith only [hk_ge_L3])
      have h2 := exp_neg_lin_le_exp_neg_log_sq_w270 hα_1 hc_step hL_ge1
      dsimp only [C_err1]
      calc 2 * Real.exp (-((1 / 20 : ℝ) ^ 2 / 8) * (k : ℝ))
          ≤ 2 * Real.exp (-α_1 * L) := mul_le_mul_of_nonneg_left hpow (by norm_num)
        _ ≤ 2 * (Real.exp (64 * c_step ^ 2 / α_1) * Real.exp (-c_step * (Real.log L) ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = _ := by ring
    · rw [ite_eq_right hZZs]
      have hδe_eq : δ_eff = δ := ite_eq_right hZZs
      rw [hδe_eq]
      have hpow : Real.exp (-(δ ^ 2 / 8) * (k : ℝ)) ≤ Real.exp (-(δ ^ 2 / 24) * L) :=
        Real.exp_le_exp.mpr (by nlinarith only [hk_ge_L3, sq_nonneg δ])
      have hnn : 0 ≤ C_err1 * Real.exp (-c_step * (Real.log L) ^ 2) := by positivity
      linarith only [hpow, hnn]
  have herr2 : (G_k.card : ℝ) * ((C3 + C4) * Real.exp (-c_0 * (Real.log L) ^ 2)) ≤
      C_err2 * Real.exp (-c_step * (Real.log L) ^ 2) := by
    have hp := poly_mul_exp_neg_log_sq_le_w270 hc_0 hL_ge1
    dsimp only [C_err2, c_step]
    calc _ ≤ (2 * L) * ((C3 + C4) * Real.exp (-c_0 * (Real.log L) ^ 2)) :=
          mul_le_mul_of_nonneg_right hGk_card (by positivity)
      _ = 2 * (C3 + C4) * (L * Real.exp (-c_0 * (Real.log L) ^ 2)) := by ring
      _ ≤ 2 * (C3 + C4) * (Real.exp (1 / (2 * c_0)) * Real.exp (-(c_0 / 2) * (Real.log L) ^ 2)) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  have herr3 : (G_k.card : ℝ) * (32 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) + 8 * L * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) ≤
      C_err3 * Real.exp (-c_step * (Real.log L) ^ 2) := by
    have h2eq : (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) = Real.exp (-α_2 * L) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; dsimp only [α_2]; ring
    have h1 := exp_neg_lin_le_exp_neg_log_sq_w270 hα_2 hc_0 hL_ge1
    have hp := poly_mul_exp_neg_log_sq_le_w270 hc_0 hL_ge1
    dsimp only [C_err3, c_step]
    calc _ ≤ (2 * L) * (32 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) + 8 * L * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) :=
          add_le_add (mul_le_mul_of_nonneg_right hGk_card (by positivity)) le_rfl
      _ = 72 * L * Real.exp (-α_2 * L) := by rw [h2eq]; ring
      _ ≤ 72 * L * (Real.exp (64 * c_0 ^ 2 / α_2) * Real.exp (-c_0 * (Real.log L) ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 72 * Real.exp (64 * c_0 ^ 2 / α_2) * (L * Real.exp (-c_0 * (Real.log L) ^ 2)) := by ring
      _ ≤ 72 * Real.exp (64 * c_0 ^ 2 / α_2) *
            (Real.exp (1 / (2 * c_0)) * Real.exp (-(c_0 / 2) * (Real.log L) ^ 2)) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  have hsum_err :
      (G_k.card : ℝ) * ((C3 + C4) * Real.exp (-c_0 * (Real.log L) ^ 2) + 32 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) +
      (2 * Real.exp (-(δ_eff ^ 2 / 8) * (k : ℝ)) + ∑ S ∈ G_k, (4 * (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z)) ≤
      (if Z ≤ Z_star then 0 else 2 * Real.exp (-(δ ^ 2 / 24) * L)) +
      C_step * Real.exp (-c_step * (Real.log L) ^ 2) := by
    dsimp only [C_step]; rw [mul_add, add_mul, add_mul]
    linarith only [hch_split, herr2, herr3, htail_sum]
  linarith only [hpart_bad, hnotG_le, hsum_G_upper, hdoob_sum, hsum_err]

/-- Catch #5: Super-geometric Phase I Chernoff sum `∑_{i < j} 2 * u^((20/17)^i) ≤ 18 * u` for `u ≤ 1/2`. -/
private lemma supergeom_sum_le_18 {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) (j : ℕ) :
    (∑ i ∈ Finset.range j, 2 * u ^ ((20 / 17 : ℝ) ^ i)) ≤ 18 * u := by
  have hbern : ∀ i : ℕ, 1 + (3 / 17 : ℝ) * (i : ℝ) ≤ (20 / 17 : ℝ) ^ i := by
    intro i; induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ]; push_cast
      have hnn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      nlinarith
  have hterm : ∀ i : ℕ, 2 * u ^ ((20 / 17 : ℝ) ^ i) ≤ 2 * u * (u ^ (3 / 17 : ℝ)) ^ i := by
    intro i
    have hle : u ^ ((20 / 17 : ℝ) ^ i) ≤ u ^ (1 + (3 / 17 : ℝ) * (i : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hu0 (by linarith) (hbern i)
    rw [Real.rpow_add hu0, Real.rpow_one, Real.rpow_mul hu0.le, Real.rpow_natCast] at hle
    linarith
  have hr_le : u ^ (3 / 17 : ℝ) ≤ (1 / 2 : ℝ) ^ (3 / 17 : ℝ) :=
    Real.rpow_le_rpow hu0.le hu1 (by positivity)
  have h12_lt : (1 / 2 : ℝ) ^ (3 / 17 : ℝ) ≤ 8 / 9 := by
    have h1 : ((1 / 2 : ℝ) ^ (3 / 17 : ℝ)) ^ 17 ≤ (8 / 9 : ℝ) ^ 17 := by
      rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        show (3 / 17 : ℝ) * (17 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 17 ≠ 0) (by norm_num) h1
  have hr_lt1 : u ^ (3 / 17 : ℝ) < 1 := lt_of_le_of_lt (le_trans hr_le h12_lt) (by norm_num)
  calc ∑ i ∈ Finset.range j, 2 * u ^ ((20 / 17 : ℝ) ^ i)
      ≤ ∑ i ∈ Finset.range j, 2 * u * (u ^ (3 / 17 : ℝ)) ^ i := Finset.sum_le_sum fun i _ => hterm i
    _ = 2 * u * ∑ i ∈ Finset.range j, (u ^ (3 / 17 : ℝ)) ^ i := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * u * (1 / (1 - u ^ (3 / 17 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [geom_sum_eq hr_lt1.ne]
        have hrew : ((u ^ (3 / 17 : ℝ)) ^ j - 1) / (u ^ (3 / 17 : ℝ) - 1) =
            (1 - (u ^ (3 / 17 : ℝ)) ^ j) / (1 - u ^ (3 / 17 : ℝ)) := by
          field_simp [show u ^ (3 / 17 : ℝ) - 1 ≠ 0 by linarith, show 1 - u ^ (3 / 17 : ℝ) ≠ 0 by linarith]; ring
        rw [hrew]
        exact div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (u ^ (3 / 17 : ℝ)) ^ j by positivity]) (by linarith)
    _ ≤ 2 * u * 9 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_iff₀ (by linarith)]; linarith
    _ = 18 * u := by ring

/-- Bucket-index induction for `badProbSim` combining `16 * Z / M_cap`, quasi-poly `g₀`, and super-geom Phase I. -/
private lemma badProbSim_bucket_induction :
    ∃ C_step c_step q : ℝ, 0 < C_step ∧ 0 < c_step ∧ 0 < q ∧ q < 1 ∧
      ∀ (g₀ : ℕ), 2 ≤ g₀ → (100000 : ℝ) ≤ log2 ((g₀ : ℝ) / 2) →
        ∀ (M_cap Z_star δ : ℝ), 1 < Z_star → 0 < δ → δ ≤ 1 / 20 →
          ∀ (r : ℕ) (Z : ℝ), 0 < Z → bucketIdx g₀ Z ≤ r → 2 * Z ≤ M_cap →
            ∀ (m₀ : ℕ), m₀ ^ 2 ≤ Nat.floor (log2 Z) →
            ∀ (f : ZMod (3 ^ m₀) → ℝ), (∀ y, 0 ≤ f y) →
              ((3 : ℝ) ^ m₀)⁻¹ * ∑ y : ZMod (3 ^ m₀), f y = 1 →
              let u : ℝ := Real.exp (-(δ ^ 2 / 24) * log2 Z_star)
              let jP1 : ℕ := if Z ≤ Z_star then 0 else
                Nat.floor (Real.log (log2 Z / log2 Z_star) / Real.log (20 / 17 : ℝ)) + 1
              badProbSim g₀ M_cap Z_star δ Z m₀ f ≤
                16 * Z / M_cap +
                (C_step * Real.exp (-c_step * (Real.log (log2 ((g₀ : ℝ) / 2))) ^ 2)) *
                  ∑ i ∈ Finset.range r, q ^ i +
                ∑ i ∈ Finset.range jP1, 2 * u ^ ((20 / 17 : ℝ) ^ i) := by
  obtain ⟨C_step, c_step, hC_step, hc_step, h1ep⟩ := badProbSim_one_epoch_contraction
  set b : ℝ := Real.log (20 / 17 : ℝ)
  have hb_pos : 0 < b := Real.log_pos (by norm_num)
  set q : ℝ := Real.exp (-2 * c_step * b)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  refine ⟨C_step, c_step, q, hC_step, hc_step, hq0, hq1,
    fun g₀ hg₀_ge2 hL0_ge M_cap Z_star δ hZs_gt1 hδ0 hδ1 r => ?_⟩
  set L0 : ℝ := log2 ((g₀ : ℝ) / 2)
  have hg₀_pos : 0 < (g₀ : ℝ) / 2 := by
    have : (2 : ℝ) ≤ (g₀ : ℝ) := by exact_mod_cast hg₀_ge2
    linarith
  have hL0_pos : 0 < L0 := by linarith
  have hlogL0_ge1 : (1 : ℝ) ≤ Real.log L0 := by
    have he : Real.exp 1 ≤ L0 := (Real.exp_one_lt_d9.le).trans (by linarith)
    have h := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h
  have hLZs_pos : 0 < log2 Z_star := by
    unfold log2; exact div_pos (Real.log_pos hZs_gt1) (Real.log_pos (by norm_num))
  set u : ℝ := Real.exp (-(δ ^ 2 / 24) * log2 Z_star)
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_le1 : u ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg δ])
  induction r with
  | zero =>
    intro Z hZ_pos hZ0 hZM m₀ _ f _ _
    have hle : Z ≤ (g₀ : ℝ) / 2 := by
      by_contra hgt; unfold bucketIdx at hZ0; rw [ite_eq_right hgt] at hZ0; omega
    rw [badProbSim_eq_zero_of_le_half hZs_gt1.le hδ0.le hδ1 hle hZM]
    have hMcap_pos : 0 < M_cap := by linarith
    have h1 : 0 ≤ 16 * Z / M_cap := by positivity
    have h2 : 0 ≤ ∑ i ∈ Finset.range (if Z ≤ Z_star then 0 else
        Nat.floor (Real.log (log2 Z / log2 Z_star) / b) + 1), 2 * u ^ ((20 / 17 : ℝ) ^ i) :=
      Finset.sum_nonneg fun _ _ => by positivity
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    linarith
  | succ r ih =>
    intro Z hZ_pos hZr hZM m₀ hm₀ f hf0 hfavg
    by_cases hle_r : bucketIdx g₀ Z ≤ r
    · calc badProbSim g₀ M_cap Z_star δ Z m₀ f
          ≤ 16 * Z / M_cap +
            (C_step * Real.exp (-c_step * (Real.log L0) ^ 2)) * ∑ i ∈ Finset.range r, q ^ i +
            ∑ i ∈ Finset.range (if Z ≤ Z_star then 0 else
              Nat.floor (Real.log (log2 Z / log2 Z_star) / b) + 1), 2 * u ^ ((20 / 17 : ℝ) ^ i) :=
            ih Z hZ_pos hle_r hZM m₀ hm₀ f hf0 hfavg
        _ ≤ 16 * Z / M_cap +
            (C_step * Real.exp (-c_step * (Real.log L0) ^ 2)) * ∑ i ∈ Finset.range (r + 1), q ^ i +
            ∑ i ∈ Finset.range (if Z ≤ Z_star then 0 else
              Nat.floor (Real.log (log2 Z / log2 Z_star) / b) + 1), 2 * u ^ ((20 / 17 : ℝ) ^ i) := by
            rw [Finset.sum_range_succ]
            have : 0 ≤ (C_step * Real.exp (-c_step * (Real.log L0) ^ 2)) * q ^ r := by positivity
            linarith
    · have hEq : bucketIdx g₀ Z = r + 1 := by omega
      have hZ_gt : ¬ Z ≤ (g₀ : ℝ) / 2 := by
        intro hle; unfold bucketIdx at hEq; rw [ite_eq_left hle] at hEq; omega
      push Not at hZ_gt
      have hLZ_gt : L0 < log2 Z := by
        unfold L0 log2
        exact div_lt_div_of_pos_right (Real.log_lt_log hg₀_pos hZ_gt) (Real.log_pos (by norm_num))
      have hLZ_ge_min : (100000 : ℝ) ≤ log2 Z := by linarith
      have hLZ_pos : 0 < log2 Z := by linarith
      have hfl_eq : Nat.floor (Real.log (log2 Z / L0) / b) = r := by
        unfold bucketIdx at hEq; rw [ite_eq_right (not_le.mpr hZ_gt)] at hEq
        dsimp only [L0, b]; omega
      have hr_le_log : (r : ℝ) ≤ Real.log (log2 Z / L0) / b := by
        rw [← hfl_eq]
        exact Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hL0_pos).mpr hLZ_gt.le)) hb_pos.le)
      have hlogLZ_ge : Real.log L0 + (r : ℝ) * b ≤ Real.log (log2 Z) := by
        have h1 : (r : ℝ) * b ≤ Real.log (log2 Z / L0) := (le_div_iff₀ hb_pos).mp hr_le_log
        rw [Real.log_div hLZ_pos.ne' hL0_pos.ne'] at h1; linarith
      have hlogLZ_sq : (Real.log L0) ^ 2 + 2 * (r : ℝ) * b ≤ (Real.log (log2 Z)) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hlogLZ_ge 2
        have hcross : 2 * (r : ℝ) * b ≤ 2 * Real.log L0 * ((r : ℝ) * b) := by
          have : 0 ≤ (r : ℝ) * b := by positivity
          nlinarith
        nlinarith [sq_nonneg ((r : ℝ) * b)]
      have hstep_bd : C_step * Real.exp (-c_step * (Real.log (log2 Z)) ^ 2) ≤
          (C_step * Real.exp (-c_step * (Real.log L0) ^ 2)) * q ^ r := by
        have hqr : q ^ r = Real.exp ((r : ℝ) * (-2 * c_step * b)) := by
          dsimp only [q]; rw [← Real.exp_nat_mul]
        rw [mul_assoc, hqr, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_step.le
        nlinarith
      obtain ⟨hGp, h1ep_ineq⟩ := h1ep g₀ M_cap Z_star δ Z hZs_gt1.le hδ0 hδ1 hZ_pos hLZ_ge_min hZM m₀ hm₀ f hf0 hfavg
      set k : ℕ := Nat.floor ((9 / 20 : ℝ) * log2 Z)
      set δ_eff : ℝ := if Z ≤ Z_star then (1 / 20 : ℝ) else δ
      set G_k : Finset ℕ := tightWindow k δ_eff
      set Z_S : ℕ → ℝ := fun S => ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z
      set m'_S : ℕ → ℕ := fun S => Nat.floor (Real.sqrt (log2 (Z_S S)))
      have hk1 : 1 ≤ k := Nat.le_floor (by linarith : (1 : ℝ) ≤ (9 / 20 : ℝ) * log2 Z)
      set jP1_Z : ℕ := if Z ≤ Z_star then 0 else
        Nat.floor (Real.log (log2 Z / log2 Z_star) / b) + 1
      -- Step bound for Phase I Chernoff term at `Z > Z_star`:
      have hP1_cur : (if Z ≤ Z_star then 0 else 2 * Real.exp (-(δ ^ 2 / 24) * log2 Z)) ≤
          if Z ≤ Z_star then 0 else 2 * u ^ ((20 / 17 : ℝ) ^ (jP1_Z - 1)) := by
        by_cases hZZs : Z ≤ Z_star
        · rw [ite_eq_left hZZs, ite_eq_left hZZs]
        · rw [ite_eq_right hZZs, ite_eq_right hZZs]
          push Not at hZZs
          have hLZ_gt_s : log2 Z_star < log2 Z := by
            unfold log2; exact div_lt_div_of_pos_right (Real.log_lt_log (by linarith) hZZs) (Real.log_pos (by norm_num))
          set j0 : ℕ := Nat.floor (Real.log (log2 Z / log2 Z_star) / b)
          have hj_eq : jP1_Z - 1 = j0 := by dsimp [jP1_Z, j0]; rw [ite_eq_right (not_le.mpr hZZs)]; omega
          rw [hj_eq]
          have hj0_le : (j0 : ℝ) ≤ Real.log (log2 Z / log2 Z_star) / b :=
            Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hLZs_pos).mpr hLZ_gt_s.le)) hb_pos.le)
          have hpow_le : (20 / 17 : ℝ) ^ j0 ≤ log2 Z / log2 Z_star := by
            have h1 : (j0 : ℝ) * b ≤ Real.log (log2 Z / log2 Z_star) := (le_div_iff₀ hb_pos).mp hj0_le
            have h2 := Real.exp_le_exp.mpr h1
            rw [Real.exp_log (div_pos hLZ_pos hLZs_pos)] at h2
            have h3 : Real.exp ((j0 : ℝ) * b) = (20 / 17 : ℝ) ^ j0 := by
              dsimp only [b]; rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
            rwa [h3] at h2
          have hlog_ge : (20 / 17 : ℝ) ^ j0 * log2 Z_star ≤ log2 Z := (le_div_iff₀ hLZs_pos).mp hpow_le
          have hu_eq : u ^ ((20 / 17 : ℝ) ^ j0) = Real.exp (-(δ ^ 2 / 24) * ((20 / 17 : ℝ) ^ j0 * log2 Z_star)) := by
            dsimp only [u]; rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring
          rw [hu_eq]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg δ])) (by norm_num)
      have hS_ih : ∀ S ∈ G_k,
          sliceProb k S *
            (if h : m'_S S ≤ k then
              badProbSim g₀ M_cap Z_star δ (Z_S S) (m'_S S)
                (fun z => (sliceProb k S)⁻¹ * condExp3 h (hSliceUnnorm k S) z)
            else 0) ≤
          sliceProb k S *
            (8 * Z / M_cap +
              (C_step * Real.exp (-c_step * (Real.log L0) ^ 2)) * ∑ i ∈ Finset.range r, q ^ i +
              ∑ i ∈ Finset.range (jP1_Z - 1), 2 * u ^ ((20 / 17 : ℝ) ^ i)) := by
        intro S hS
        obtain ⟨_hL'_lo, hL'_hi, hZS_half, hm'_sq, hm'_le_k⟩ := hGp S hS
        rw [dite_eq_left hm'_le_k]
        refine mul_le_mul_of_nonneg_left ?_ (sliceProb_nonneg_w270 k S)
        have hS_lo := (Finset.mem_filter.mp hS).2.1
        have hS_ge_k : k ≤ S := by
          have : (k : ℝ) ≤ (S : ℝ) := by
            have : δ_eff ≤ 1 / 20 := by dsimp [δ_eff]; split_ifs <;> linarith
            nlinarith
          exact_mod_cast this
        have hsp_pos : 0 < sliceProb k S := sliceProb_pos_of_le hk1 hS_ge_k
        have hg_nn : ∀ z, 0 ≤ (sliceProb k S)⁻¹ * condExp3 hm'_le_k (hSliceUnnorm k S) z := fun z =>
          mul_nonneg (inv_nonneg.mpr hsp_pos.le) (condExp3_nonneg hm'_le_k (hSliceUnnorm_nonneg k S) z)
        have hg_avg : ((3 : ℝ) ^ m'_S S)⁻¹ *
            ∑ z : ZMod (3 ^ m'_S S), (sliceProb k S)⁻¹ * condExp3 hm'_le_k (hSliceUnnorm k S) z = 1 := by
          rw [← Finset.mul_sum, mul_left_comm, avg_condExp3 hm'_le_k (hSliceUnnorm k S), avg_hSliceUnnorm]
          exact inv_mul_cancel₀ hsp_pos.ne'
        have hZS_pos : 0 < Z_S S := by dsimp only [Z_S]; positivity
        have hbuck' : bucketIdx g₀ (Z_S S) ≤ r := by
          unfold bucketIdx
          split_ifs with hle'
          · exact Nat.zero_le r
          · push Not at hle'
            have hL'_gt : L0 < log2 (Z_S S) := by
              unfold L0 log2
              exact div_lt_div_of_pos_right (Real.log_lt_log hg₀_pos hle') (Real.log_pos (by norm_num))
            have hL'_pos : 0 < log2 (Z_S S) := by linarith
            have hlog_dec : Real.log (log2 (Z_S S) / L0) / b + 1 ≤ Real.log (log2 Z / L0) / b := by
              have h1 : log2 (Z_S S) / L0 ≤ (17 / 20 : ℝ) * (log2 Z / L0) := by
                have := div_le_div_of_nonneg_right hL'_hi hL0_pos.le
                linarith [show (85 / 100 : ℝ) * log2 Z / L0 = (17 / 20 : ℝ) * (log2 Z / L0) by ring]
              have h2 := Real.log_le_log (div_pos hL'_pos hL0_pos) h1
              rw [Real.log_mul (by norm_num) (div_pos hLZ_pos hL0_pos).ne'] at h2
              have hinv : Real.log (17 / 20 : ℝ) = -b := by dsimp only [b]; rw [← Real.log_inv]; norm_num
              rw [hinv] at h2
              have h3 : Real.log (log2 (Z_S S) / L0) / b ≤ (Real.log (log2 Z / L0) - b) / b :=
                div_le_div_of_nonneg_right (by linarith) hb_pos.le
              rw [sub_div, div_self hb_pos.ne'] at h3; linarith
            have hlt_r1 : Real.log (log2 (Z_S S) / L0) / b + 1 < (r : ℝ) + 1 := by
              have hfl_lt := Nat.lt_floor_add_one (Real.log (log2 Z / L0) / b)
              rw [hfl_eq] at hfl_lt; linarith
            have hfl_lt_r : Nat.floor (Real.log (log2 (Z_S S) / L0) / b) < r := by
              have : (Nat.floor (Real.log (log2 (Z_S S) / L0) / b) : ℝ) < (r : ℝ) := by
                have hle_f := Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hL0_pos).mpr hL'_gt.le)) hb_pos.le)
                linarith
              exact_mod_cast this
            dsimp only [L0, b] at hfl_lt_r; omega
        have hih_call := ih (Z_S S) hZS_pos hbuck' (by linarith) (m'_S S) hm'_sq _ hg_nn hg_avg
        have h16_half : 16 * Z_S S / M_cap ≤ 8 * Z / M_cap := by
          have hM_pos : 0 < M_cap := by linarith
          rw [div_le_div_iff_of_pos_right hM_pos]; linarith
        have hjP1_le : (if Z_S S ≤ Z_star then 0 else
            Nat.floor (Real.log (log2 (Z_S S) / log2 Z_star) / b) + 1) ≤ jP1_Z - 1 := by
          split_ifs with hZ's
          · exact Nat.zero_le _
          · push Not at hZ's
            have hZZs : ¬ Z ≤ Z_star := by linarith
            dsimp only [jP1_Z]; rw [ite_eq_right hZZs, Nat.add_sub_cancel]
            have hL'_gt_s : log2 Z_star < log2 (Z_S S) := by
              unfold log2; exact div_lt_div_of_pos_right (Real.log_lt_log (by linarith) hZ's) (Real.log_pos (by norm_num))
            have hL'_pos : 0 < log2 (Z_S S) := by linarith
            have hlog_dec : Real.log (log2 (Z_S S) / log2 Z_star) / b + 1 ≤
                Real.log (log2 Z / log2 Z_star) / b := by
              have h1 : log2 (Z_S S) / log2 Z_star ≤ (17 / 20 : ℝ) * (log2 Z / log2 Z_star) := by
                have := div_le_div_of_nonneg_right hL'_hi hLZs_pos.le
                linarith [show (85 / 100 : ℝ) * log2 Z / log2 Z_star = (17 / 20 : ℝ) * (log2 Z / log2 Z_star) by ring]
              have h2 := Real.log_le_log (div_pos hL'_pos hLZs_pos) h1
              rw [Real.log_mul (by norm_num) (div_pos hLZ_pos hLZs_pos).ne'] at h2
              have hinv : Real.log (17 / 20 : ℝ) = -b := by dsimp only [b]; rw [← Real.log_inv]; norm_num
              rw [hinv] at h2
              have h3 : Real.log (log2 (Z_S S) / log2 Z_star) / b ≤
                  (Real.log (log2 Z / log2 Z_star) - b) / b :=
                div_le_div_of_nonneg_right (by linarith) hb_pos.le
              rw [sub_div, div_self hb_pos.ne'] at h3; linarith
            have hfl_lt : Nat.floor (Real.log (log2 (Z_S S) / log2 Z_star) / b) + 1 ≤
                Nat.floor (Real.log (log2 Z / log2 Z_star) / b) := by
              have h1 : (Nat.floor (Real.log (log2 (Z_S S) / log2 Z_star) / b) : ℝ) + 1 ≤
                  Real.log (log2 Z / log2 Z_star) / b := by
                have := Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hLZs_pos).mpr hL'_gt_s.le)) hb_pos.le)
                linarith
              exact Nat.le_floor (by push_cast; exact h1)
            exact hfl_lt
        have hsum_P1_le : ∑ i ∈ Finset.range (if Z_S S ≤ Z_star then 0 else
              Nat.floor (Real.log (log2 (Z_S S) / log2 Z_star) / b) + 1), 2 * u ^ ((20 / 17 : ℝ) ^ i) ≤
            ∑ i ∈ Finset.range (jP1_Z - 1), 2 * u ^ ((20 / 17 : ℝ) ^ i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjP1_le) fun _ _ _ => by positivity
        linarith
      have hP1_comb :
          (∑ i ∈ Finset.range (jP1_Z - 1), 2 * u ^ ((20 / 17 : ℝ) ^ i)) +
          (if Z ≤ Z_star then 0 else 2 * u ^ ((20 / 17 : ℝ) ^ (jP1_Z - 1))) =
          ∑ i ∈ Finset.range jP1_Z, 2 * u ^ ((20 / 17 : ℝ) ^ i) := by
        by_cases hZZs : Z ≤ Z_star
        · have hj0 : jP1_Z = 0 := by dsimp [jP1_Z]; exact ite_eq_left hZZs
          rw [ite_eq_left hZZs, hj0]; simp
        · have hjpos : 1 ≤ jP1_Z := by dsimp [jP1_Z]; rw [ite_eq_right hZZs]; omega
          rw [ite_eq_right hZZs, ← Finset.sum_range_succ, Nat.sub_add_cancel hjpos]
      have hnonneg_rhs : 0 ≤ 8 * Z / M_cap +
          (C_step * Real.exp (-c_step * (Real.log L0) ^ 2)) * ∑ i ∈ Finset.range r, q ^ i +
          ∑ i ∈ Finset.range (jP1_Z - 1), 2 * u ^ ((20 / 17 : ℝ) ^ i) := by
        have hM_pos : 0 < M_cap := by linarith
        have h1 : 0 ≤ 8 * Z / M_cap := by positivity
        have h2 : 0 ≤ (C_step * Real.exp (-c_step * (Real.log L0) ^ 2)) * ∑ i ∈ Finset.range r, q ^ i :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
        have h3 : 0 ≤ ∑ i ∈ Finset.range (jP1_Z - 1), 2 * u ^ ((20 / 17 : ℝ) ^ i) :=
          Finset.sum_nonneg fun _ _ => by positivity
        linarith
      have hsum_G : (∑ S ∈ G_k, sliceProb k S *
            (if h : m'_S S ≤ k then
              badProbSim g₀ M_cap Z_star δ (Z_S S) (m'_S S)
                (fun z => (sliceProb k S)⁻¹ * condExp3 h (hSliceUnnorm k S) z)
            else 0)) ≤
          8 * Z / M_cap +
          (C_step * Real.exp (-c_step * (Real.log L0) ^ 2)) * ∑ i ∈ Finset.range r, q ^ i +
          ∑ i ∈ Finset.range (jP1_Z - 1), 2 * u ^ ((20 / 17 : ℝ) ^ i) := by
        calc _ ≤ ∑ S ∈ G_k, sliceProb k S *
                (8 * Z / M_cap +
                  (C_step * Real.exp (-c_step * (Real.log L0) ^ 2)) * ∑ i ∈ Finset.range r, q ^ i +
                  ∑ i ∈ Finset.range (jP1_Z - 1), 2 * u ^ ((20 / 17 : ℝ) ^ i)) := Finset.sum_le_sum hS_ih
          _ = (∑ S ∈ G_k, sliceProb k S) * _ := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (sum_sliceProb_le_one k G_k) hnonneg_rhs
          _ = _ := one_mul _
      rw [Finset.sum_range_succ, mul_add]
      have h1ep' : badProbSim g₀ M_cap Z_star δ Z m₀ f ≤
          (∑ S ∈ G_k, sliceProb k S *
            (if h : m'_S S ≤ k then
              badProbSim g₀ M_cap Z_star δ (Z_S S) (m'_S S)
                (fun z => (sliceProb k S)⁻¹ * condExp3 h (hSliceUnnorm k S) z)
            else 0)) +
          8 * Z / M_cap +
          (if Z ≤ Z_star then 0 else 2 * Real.exp (-(δ ^ 2 / 24) * log2 Z)) +
          C_step * Real.exp (-c_step * (Real.log (log2 Z)) ^ 2) := h1ep_ineq
      have h8add : 8 * Z / M_cap + 8 * Z / M_cap = 16 * Z / M_cap := by ring
      dsimp only [jP1_Z, b, L0] at hP1_cur hP1_comb hsum_G hstep_bd ⊢
      linarith only [h1ep', hsum_G, hP1_cur, hP1_comb, hstep_bd, h8add]

/-- **Pillar 1, Quantitative Dyadic Theorem (`theorem_unconditional_simultaneous_tao_lln_peak_glide_dyadic`).**
100% UNCONDITIONAL quantitative simultaneous Tao low-orbit + exact LLN stopping-time + sharp peak-glide
dyadic bound directly on frozen `Collatz.iter`:
there exist absolute constants `C₁, c₁, c₂ > 0` such that for ALL `X ≥ 1, g₀ ≥ 3, Λ ≥ 8, ε ∈ (0, 1]`,
the fraction of odd `n ∈ [X, 2X)` failing simultaneous `Collatz.iter t n ≤ g₀`,
`(t : ℝ) ≤ (3 / log (4 / 3) + ε) * log n`, AND `∀ s ≤ t, (Collatz.iter s n : ℝ) ≤ Λ * n` is at most
`16 / Λ + C₁ * exp(-c₁ * (log (log g₀))^2) + 18 * X^(-c₂ * ε^3)`! -/
theorem theorem_unconditional_simultaneous_tao_lln_peak_glide_dyadic :
    ∃ C₁ c₁ c₂ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (X g₀ : ℕ), 1 ≤ X → 3 ≤ g₀ → ∀ (Λ ε : ℝ), 8 ≤ Λ → 0 < ε → ε ≤ 1 →
        (((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1 ∧
          ¬ ∃ t : ℕ, Collatz.iter t n ≤ g₀ ∧
            (t : ℝ) ≤ (3 / Real.log (4 / 3) + ε) * Real.log (n : ℝ) ∧
            ∀ s ≤ t, (Collatz.iter s n : ℝ) ≤ Λ * (n : ℝ))).card : ℝ) /
        (((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1)).card : ℝ) ≤
        16 / Λ + C₁ * Real.exp (-c₁ * (Real.log (Real.log (g₀ : ℝ))) ^ 2) +
          18 * (X : ℝ) ^ (-c₂ * ε ^ 3) := by
  obtain ⟨C_step, c_step, q, hC_step, hc_step, hq0, hq1, hbuck⟩ := badProbSim_bucket_induction
  set c₁ : ℝ := c_step / 4
  have hc₁ : 0 < c₁ := by positivity
  set M_sm : ℝ := Real.log ((100002 : ℝ) * Real.log 2)
  set C₁ : ℝ := max (Real.exp (c₁ * M_sm ^ 2)) (C_step / (1 - q))
  have hC₁ : 0 < C₁ := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  set c₂ : ℝ := (Real.log (4 / 3)) ^ 3 / (1280000 * Real.log 2)
  have hc₂ : 0 < c₂ := by
    have ⟨hl43_lo, _⟩ := log_four_thirds_bounds_w270
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  refine ⟨C₁, c₁, c₂, hC₁, hc₁, hc₂, fun X g₀ hX hg₀ Λ ε hΛ hε0 hε1 => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlhs_le1 : (((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1 ∧
        ¬ ∃ t : ℕ, Collatz.iter t n ≤ g₀ ∧
          (t : ℝ) ≤ (3 / Real.log (4 / 3) + ε) * Real.log (n : ℝ) ∧
          ∀ s ≤ t, (Collatz.iter s n : ℝ) ≤ Λ * (n : ℝ))).card : ℝ) /
      (((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1)).card : ℝ) ≤ 1 := by
    have hsub : (Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1 ∧
        ¬ ∃ t : ℕ, Collatz.iter t n ≤ g₀ ∧
          (t : ℝ) ≤ (3 / Real.log (4 / 3) + ε) * Real.log (n : ℝ) ∧
          ∀ s ≤ t, (Collatz.iter s n : ℝ) ≤ Λ * (n : ℝ)) ⊆
        (Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1) :=
      fun n hn => by simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩
    by_cases h0 : ((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1)).card = 0
    · rw [h0, Nat.cast_zero, div_zero]; norm_num
    · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h0)]
      exact_mod_cast Finset.card_le_card hsub
  have hg₀_ge2 : 2 ≤ g₀ := by omega
  have hlog3_gt1 : (1 : ℝ) < Real.log (3 : ℝ) := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h := Real.log_lt_log (Real.exp_pos 1) he; rwa [Real.log_exp] at h
  have hlogg_gt1 : (1 : ℝ) < Real.log (g₀ : ℝ) :=
    lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) (by exact_mod_cast hg₀))
  have hloglog_nn : 0 ≤ Real.log (Real.log (g₀ : ℝ)) := Real.log_nonneg hlogg_gt1.le
  by_cases hg_small : log2 ((g₀ : ℝ) / 2) < (100000 : ℝ)
  · have hlog_le : Real.log (g₀ : ℝ) ≤ (100002 : ℝ) * Real.log 2 := by
      have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h1 : Real.log ((g₀ : ℝ) / 2) < (100000 : ℝ) * Real.log 2 := by
        unfold log2 at hg_small; exact (div_lt_iff₀ hl2_pos).mp hg_small
      rw [Real.log_div (by exact_mod_cast (by omega : g₀ ≠ 0) : (g₀ : ℝ) ≠ 0) (by norm_num)] at h1
      linarith
    have hll_le : Real.log (Real.log (g₀ : ℝ)) ≤ M_sm := Real.log_le_log (by linarith) hlog_le
    have hsq_le : (Real.log (Real.log (g₀ : ℝ))) ^ 2 ≤ M_sm ^ 2 := pow_le_pow_left₀ hloglog_nn hll_le 2
    have h1_le : 1 ≤ C₁ * Real.exp (-c₁ * (Real.log (Real.log (g₀ : ℝ))) ^ 2) := by
      calc (1 : ℝ) = Real.exp 0 := (Real.exp_zero).symm
        _ ≤ Real.exp (c₁ * M_sm ^ 2 + -c₁ * (Real.log (Real.log (g₀ : ℝ))) ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
        _ = Real.exp (c₁ * M_sm ^ 2) * Real.exp (-c₁ * (Real.log (Real.log (g₀ : ℝ))) ^ 2) := by rw [Real.exp_add]
        _ ≤ C₁ * Real.exp (-c₁ * (Real.log (Real.log (g₀ : ℝ))) ^ 2) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    have hnn1 : 0 ≤ 16 / Λ := by positivity
    have hnn2 : 0 ≤ 18 * (X : ℝ) ^ (-c₂ * ε ^ 3) := by positivity
    linarith
  · push Not at hg_small
    set η : ℝ := ε * Real.log (4 / 3) / 20
    set δ : ℝ := min (1 / 20 : ℝ) (ε * Real.log (4 / 3) / 40)
    have ⟨hl43_lo, hl43_hi⟩ := log_four_thirds_bounds_w270
    have hη_pos : 0 < η := by dsimp [η]; positivity
    have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ1 : δ ≤ 1 / 20 := min_le_left _ _
    have hδ_eq : δ = ε * Real.log (4 / 3) / 40 := min_eq_right (by nlinarith)
    set Z_star : ℝ := (X : ℝ) ^ η
    set u : ℝ := Real.exp (-(δ ^ 2 / 24) * log2 Z_star)
    -- Show `u ≤ X ^ (-c₂ * ε^3)`!
    have hu_le_X : u ≤ (X : ℝ) ^ (-c₂ * ε ^ 3) := by
      have hlogZs : log2 Z_star = η * Real.log (X : ℝ) / Real.log 2 := by
        unfold log2; dsimp only [Z_star]; rw [Real.log_rpow hX_pos]
      rw [Real.rpow_def_of_pos hX_pos]
      dsimp only [u]; rw [hlogZs]
      refine Real.exp_le_exp.mpr ?_
      have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX_ge1
      have hcoeff : c₂ * ε ^ 3 ≤ (δ ^ 2 / 24) * (η / Real.log 2) := by
        rw [hδ_eq]; dsimp only [c₂, η]
        have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hrew : (ε * Real.log (4 / 3) / 40) ^ 2 / 24 * (ε * Real.log (4 / 3) / 20 / Real.log 2) =
            (Real.log (4 / 3)) ^ 3 / (768000 * Real.log 2) * ε ^ 3 := by field_simp [hl2.ne']; ring
        rw [hrew]
        have h1 : (Real.log (4 / 3)) ^ 3 / (1280000 * Real.log 2) ≤ (Real.log (4 / 3)) ^ 3 / (768000 * Real.log 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      have hmul := mul_le_mul_of_nonneg_right hcoeff hlogX_nn
      linarith [show -(δ ^ 2 / 24) * (η * Real.log (X : ℝ) / Real.log 2) =
        -((δ ^ 2 / 24) * (η / Real.log 2) * Real.log (X : ℝ)) by ring]
    by_cases hu_big : 1 / 2 < u
    · have h18 : 1 ≤ 18 * (X : ℝ) ^ (-c₂ * ε ^ 3) := by linarith
      have hnn1 : 0 ≤ 16 / Λ := by positivity
      have hnn2 : 0 ≤ C₁ * Real.exp (-c₁ * (Real.log (Real.log (g₀ : ℝ))) ^ 2) := by positivity
      linarith
    · push Not at hu_big
      have hZs_gt1 : 1 < Z_star := by
        by_contra hle
        have hlog0 : log2 Z_star ≤ 0 := by
          unfold log2; exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by positivity) (not_lt.mp hle))
            (Real.log_pos (by norm_num)).le
        have hu1 : 1 ≤ u := Real.one_le_exp (by nlinarith [sq_nonneg δ])
        linarith
      set M_cap : ℝ := Λ * (X : ℝ)
      have hodd_eq : oddIco (X : ℝ) = (Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1) := by
        unfold oddIco
        rw [Nat.ceil_natCast, show (2 : ℝ) * (X : ℝ) = ((2 * X : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]
      have hdom_eq : modelDomain (X : ℝ) 0 = (Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1) := by
        rw [modelDomain_zero_eq_oddIco, hodd_eq]
      have hsub_bad : (Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1 ∧
            ¬ ∃ t : ℕ, Collatz.iter t n ≤ g₀ ∧
              (t : ℝ) ≤ (3 / Real.log (4 / 3) + ε) * Real.log (n : ℝ) ∧
              ∀ s ≤ t, (Collatz.iter s n : ℝ) ≤ Λ * (n : ℝ)) ⊆
          ((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1)).filter (fun n => B_sim g₀ M_cap Z_star δ (X : ℝ) n) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
        refine ⟨⟨hn.1, hn.2.1⟩, hn.2.1, fun hgood => hn.2.2 ?_⟩
        rcases hgood with ⟨t, ht_low, ht_time, ht_peak⟩
        refine ⟨t, ht_low, ?_, ?_⟩
        · have hTX := T_bud_at_X_le hX_ge1 hε0 hε1
          have hlog_le : Real.log (X : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hX_pos (by exact_mod_cast hn.1.1)
          have hc_nn : 0 ≤ 3 / Real.log (4 / 3) + ε := by positivity
          have hmul := mul_le_mul_of_nonneg_left hlog_le hc_nn
          exact le_trans ht_time (le_trans hTX hmul)
        · intro s hs
          have hXn : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1.1
          exact le_trans (ht_peak s hs) (mul_le_mul_of_nonneg_left hXn (by linarith))
      have hbad_le : (((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1 ∧
            ¬ ∃ t : ℕ, Collatz.iter t n ≤ g₀ ∧
              (t : ℝ) ≤ (3 / Real.log (4 / 3) + ε) * Real.log (n : ℝ) ∧
              ∀ s ≤ t, (Collatz.iter s n : ℝ) ≤ Λ * (n : ℝ))).card : ℝ) /
          (((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1)).card : ℝ) ≤
          badProbSim g₀ M_cap Z_star δ (X : ℝ) 0 (fun _ => 1) := by
        have heq : (((((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1)).filter
              (fun n => B_sim g₀ M_cap Z_star δ (X : ℝ) n)).card : ℝ) /
            (((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1)).card : ℝ)) =
            badProbSim g₀ M_cap Z_star δ (X : ℝ) 0 (fun _ => 1) := by
          unfold badProbSim modelWeight M_per
          rw [hdom_eq, hodd_eq]
          simp only [pow_zero, Nat.div_one, mul_one, one_div]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
        rw [← heq]
        exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_bad) (Nat.cast_nonneg _)
      have hf0 : ∀ y : ZMod (3 ^ 0), (0 : ℝ) ≤ (fun _ => (1 : ℝ)) y := fun _ => by norm_num
      have hfavg : ((3 : ℝ) ^ 0)⁻¹ * ∑ y : ZMod (3 ^ 0), (1 : ℝ) = 1 := by simp
      have h1 := hbuck g₀ hg₀_ge2 hg_small M_cap Z_star δ hZs_gt1 hδ0 hδ1
        (bucketIdx g₀ (X : ℝ)) (X : ℝ) hX_pos le_rfl (by dsimp [M_cap]; nlinarith) 0 (Nat.zero_le _) (fun _ => 1) hf0 hfavg
      have h16_eq : 16 * (X : ℝ) / M_cap = 16 / Λ := by dsimp [M_cap]; field_simp [hX_pos.ne', (by linarith : Λ ≠ 0)]
      have hgeom : ∑ j ∈ Finset.range (bucketIdx g₀ (X : ℝ)), q ^ j ≤ (1 - q)⁻¹ := by
        rw [geom_sum_eq hq1.ne]
        have hdiv : (q ^ bucketIdx g₀ (X : ℝ) - 1) / (q - 1) = (1 - q ^ bucketIdx g₀ (X : ℝ)) / (1 - q) := by
          rw [← neg_div_neg_eq, neg_sub, neg_sub]
        rw [hdiv, div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith)) (by linarith [show (0 : ℝ) ≤ q ^ bucketIdx g₀ (X : ℝ) by positivity])
      have hL0_ge : (1 / 2 : ℝ) * Real.log (g₀ : ℝ) ≤ log2 ((g₀ : ℝ) / 2) := by
        have hg_pos : (0 : ℝ) < (g₀ : ℝ) / 2 := by
          have : (2 : ℝ) ≤ (g₀ : ℝ) := by exact_mod_cast hg₀_ge2
          linarith
        have hg_ge4 : (4 : ℝ) ≤ (g₀ : ℝ) := by
          have h2 : (2 : ℝ) ≤ (g₀ : ℝ) / 2 := by
            rw [← two_rpow_log2 hg_pos]
            exact (by norm_num : (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ)).le.trans (pow_le_rpow_two_of_le (by linarith))
          linarith
        have hsq : Real.sqrt (g₀ : ℝ) ≤ (g₀ : ℝ) / 2 := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
        have hlog_half : (1 / 2 : ℝ) * Real.log (g₀ : ℝ) ≤ Real.log ((g₀ : ℝ) / 2) := by
          have h := Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) hsq
          rw [Real.log_sqrt (by linarith)] at h; linarith
        have hl2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
        have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        unfold log2
        calc (1 / 2 : ℝ) * Real.log (g₀ : ℝ) ≤ Real.log ((g₀ : ℝ) / 2) := hlog_half
          _ = Real.log ((g₀ : ℝ) / 2) / 1 := (div_one _).symm
          _ ≤ Real.log ((g₀ : ℝ) / 2) / Real.log 2 := div_le_div_of_nonneg_left (by linarith) hl2_pos hl2_lt1.le
      have hlogg_ge4 : (4 : ℝ) ≤ Real.log (g₀ : ℝ) := by
        have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have h1 : (100000 : ℝ) * Real.log 2 ≤ Real.log ((g₀ : ℝ) / 2) := by
          unfold log2 at hg_small; exact (le_div_iff₀ hl2_pos).mp hg_small
        rw [Real.log_div (by exact_mod_cast (by omega : g₀ ≠ 0) : (g₀ : ℝ) ≠ 0) (by norm_num)] at h1
        linarith [Real.log_two_gt_d9]
      have hlogL0_ge_half : (1 / 2 : ℝ) * Real.log (Real.log (g₀ : ℝ)) ≤ Real.log (log2 ((g₀ : ℝ) / 2)) := by
        have h1 : Real.sqrt (Real.log (g₀ : ℝ)) ≤ (1 / 2 : ℝ) * Real.log (g₀ : ℝ) := by
          rw [Real.sqrt_le_left (by positivity)]; nlinarith
        have h2 := Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) (h1.trans hL0_ge)
        rw [Real.log_sqrt (by linarith)] at h2; linarith
      have hexp_le : Real.exp (-c_step * (Real.log (log2 ((g₀ : ℝ) / 2))) ^ 2) ≤
          Real.exp (-c₁ * (Real.log (Real.log (g₀ : ℝ))) ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq := pow_le_pow_left₀ (by positivity) hlogL0_ge_half 2
        dsimp only [c₁]; nlinarith
      have hterm2 : (C_step * Real.exp (-c_step * (Real.log (log2 ((g₀ : ℝ) / 2))) ^ 2)) *
            ∑ j ∈ Finset.range (bucketIdx g₀ (X : ℝ)), q ^ j ≤
          C₁ * Real.exp (-c₁ * (Real.log (Real.log (g₀ : ℝ))) ^ 2) := by
        calc _ ≤ (C_step * Real.exp (-c₁ * (Real.log (Real.log (g₀ : ℝ))) ^ 2)) * (1 - q)⁻¹ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hC_step.le) hgeom
                (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          _ = (C_step / (1 - q)) * Real.exp (-c₁ * (Real.log (Real.log (g₀ : ℝ))) ^ 2) := by ring
          _ ≤ C₁ * Real.exp (-c₁ * (Real.log (Real.log (g₀ : ℝ))) ^ 2) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
      have hterm3 : (∑ i ∈ Finset.range (if (X : ℝ) ≤ Z_star then 0 else
            Nat.floor (Real.log (log2 (X : ℝ) / log2 Z_star) / Real.log (20 / 17 : ℝ)) + 1),
            2 * u ^ ((20 / 17 : ℝ) ^ i)) ≤ 18 * (X : ℝ) ^ (-c₂ * ε ^ 3) :=
        (supergeom_sum_le_18 (Real.exp_pos _) hu_big _).trans (mul_le_mul_of_nonneg_left hu_le_X (by norm_num))
      linarith

private lemma dyadic_to_prefix_cutoff_w270 (P : ℕ → Prop) [DecidablePred P] (W₀ : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ Z : ℕ,
      (∀ W : ℕ, W₀ ≤ W → W ≤ Z → (((Finset.Ico W (2 * W)).filter P).card : ℝ) ≤ δ * (W : ℝ)) →
      (((Finset.Icc 1 Z).filter P).card : ℝ) ≤ (W₀ : ℝ) + 2 * δ * (Z : ℝ) := by
  intro Z; induction Z using Nat.strong_induction_on with
  | ind Z ih =>
    intro hdy
    by_cases hZ0 : Z = 0
    · subst hZ0; simp only [show Finset.Icc 1 0 = ∅ by decide, Finset.filter_empty, Finset.card_empty,
        Nat.cast_zero, mul_zero, add_zero]; positivity
    by_cases hZlt : Z < W₀
    · have h1 : ((Finset.Icc 1 Z).filter P).card ≤ Z := by
        calc ((Finset.Icc 1 Z).filter P).card ≤ (Finset.Icc 1 Z).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = Z := by rw [Nat.card_Icc]; omega
      have h2 : (((Finset.Icc 1 Z).filter P).card : ℝ) ≤ (W₀ : ℝ) := by exact_mod_cast (le_trans h1 hZlt.le)
      linarith [show 0 ≤ 2 * δ * (Z : ℝ) by positivity]
    · set W : ℕ := Z / 2 + 1
      have hW_lt : W - 1 < Z := by omega
      have hW_le_Z : W ≤ Z := by omega
      by_cases hW_ge : W₀ ≤ W
      · have hcov : (Finset.Icc 1 Z).filter P ⊆
            ((Finset.Icc 1 (W - 1)).filter P) ∪ ((Finset.Ico W (2 * W)).filter P) := by
          intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico] at hn ⊢
          by_cases hlt : n < W
          · exact Or.inl ⟨⟨hn.1.1, by omega⟩, hn.2⟩
          · exact Or.inr ⟨⟨by omega, by omega⟩, hn.2⟩
        have hcard : (((Finset.Icc 1 Z).filter P).card : ℝ) ≤
            (((Finset.Icc 1 (W - 1)).filter P).card : ℝ) + (((Finset.Ico W (2 * W)).filter P).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        have hih := ih (W - 1) hW_lt fun V hV1 hV2 => hdy V hV1 (by omega)
        have htop := hdy W hW_ge hW_le_Z
        have hW_eq : (W - 1 : ℕ) + W ≤ Z + 1 := by omega
        have hsumW : 2 * ((W - 1 : ℕ) : ℝ) + (W : ℝ) ≤ 2 * (Z : ℝ) := by
          have : 2 * (W - 1) + W ≤ 2 * Z := by omega
          exact_mod_cast this
        nlinarith
      · -- `W < W₀ ≤ Z`, so `Z < 2 * W₀`: split into `[1, W₀ - 1]` and `[W₀, 2 * W₀)`!
        have hcov : (Finset.Icc 1 Z).filter P ⊆
            ((Finset.Icc 1 (W₀ - 1)).filter P) ∪ ((Finset.Ico W₀ (2 * W₀)).filter P) := by
          intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico] at hn ⊢
          by_cases hlt : n < W₀
          · exact Or.inl ⟨⟨hn.1.1, by omega⟩, hn.2⟩
          · exact Or.inr ⟨⟨by omega, by omega⟩, hn.2⟩
        have hcard : (((Finset.Icc 1 Z).filter P).card : ℝ) ≤
            (((Finset.Icc 1 (W₀ - 1)).filter P).card : ℝ) + (((Finset.Ico W₀ (2 * W₀)).filter P).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        have hlo : (((Finset.Icc 1 (W₀ - 1)).filter P).card : ℝ) ≤ (W₀ : ℝ) := by
          have : ((Finset.Icc 1 (W₀ - 1)).filter P).card ≤ W₀ := by
            calc _ ≤ (Finset.Icc 1 (W₀ - 1)).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ ≤ W₀ := by rw [Nat.card_Icc]; omega
          exact_mod_cast this
        have hhi := hdy W₀ le_rfl (by omega)
        have hW0_le_Z : (W₀ : ℝ) ≤ (Z : ℝ) := by exact_mod_cast (show W₀ ≤ Z by omega)
        nlinarith

private lemma tendsto_log2_nat_add_one_div_w270 :
    Filter.Tendsto (fun N : ℕ => ((Nat.log 2 N + 1 : ℕ) : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) := by
  have hbd : ∀ N : ℕ, 2 ≤ N → ((Nat.log 2 N + 1 : ℕ) : ℝ) / (N : ℝ) ≤ (2 * Real.sqrt (N : ℝ)) / (N : ℝ) := by
    intro N hN
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    have h2pow : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hl : (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
      have h1 : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by exact_mod_cast h2pow
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2; exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr h2
    have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hsqrt4 : (Nat.log 2 N : ℝ) + 1 ≤ 2 * Real.sqrt (N : ℝ) := by
      have h1 : Real.log (Real.sqrt (N : ℝ) / 2) ≤ Real.sqrt (N : ℝ) / 2 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (Real.sqrt_pos.mpr hNp).ne' (by norm_num),
        Real.log_sqrt (Nat.cast_nonneg N)] at h1
      have hl2_lt : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
      have hlogN_le : Real.log (N : ℝ) ≤ Real.sqrt (N : ℝ) - 2 + 2 * Real.log 2 := by linarith
      have hdiv2 : Real.log (N : ℝ) / Real.log 2 ≤ (Real.sqrt (N : ℝ) - 2 + 2 * Real.log 2) / Real.log 2 :=
        div_le_div_of_nonneg_right hlogN_le (Real.log_pos (by norm_num)).le
      have hl2_gt : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      have h12 : (Real.sqrt (N : ℝ) - 2 + 2 * Real.log 2) / Real.log 2 + 1 ≤ 2 * Real.sqrt (N : ℝ) := by
        rw [← le_sub_iff_add_le, div_le_iff₀ (Real.log_pos (by norm_num))]
        have hsq2 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ N))
        nlinarith
      linarith
    push_cast; linarith
  have ht_sq : Filter.Tendsto (fun N : ℕ => (2 * Real.sqrt (N : ℝ)) / (N : ℝ)) Filter.atTop (nhds 0) := by
    have hrew : ∀ N : ℕ, 1 ≤ N → (2 * Real.sqrt (N : ℝ)) / (N : ℝ) = 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      intro N hN
      have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, mul_assoc]
      congr 1
      rw [← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hNp]
      congr 1; norm_num
    refine Filter.Tendsto.congr' ?_ ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop |>.const_mul 2 |>.trans (by simp))
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact (hrew N hN).symm
  exact squeeze_zero' (Filter.eventually_atTop.mpr ⟨1, fun _ _ => by positivity⟩)
    (Filter.eventually_atTop.mpr ⟨2, hbd⟩) ht_sq

private lemma sim_good_two_pow_mul_w270 {g₀ : ℕ} {Λ ε' : ℝ} (hΛ1 : 1 ≤ Λ) (hε'0 : 0 < ε')
    {e m : ℕ} (hm1 : 1 ≤ m)
    (hgood : ∃ t : ℕ, Collatz.iter t m ≤ g₀ ∧
      (t : ℝ) ≤ (3 / Real.log (4 / 3) + ε') * Real.log (m : ℝ) ∧
      ∀ s ≤ t, (Collatz.iter s m : ℝ) ≤ Λ * (m : ℝ)) :
    ∃ t : ℕ, Collatz.iter t (2 ^ e * m) ≤ g₀ ∧
      (t : ℝ) ≤ (3 / Real.log (4 / 3) + ε') * Real.log ((2 ^ e * m : ℕ) : ℝ) ∧
      ∀ s ≤ t, (Collatz.iter s (2 ^ e * m) : ℝ) ≤ Λ * ((2 ^ e * m : ℕ) : ℝ) := by
  rcases hgood with ⟨t, ht_low, ht_time, ht_peak⟩
  have hhalve : ∀ r : ℕ, r ≤ e → Collatz.iter r (2 ^ e * m) = 2 ^ (e - r) * m := by
    intro r hr
    have hsplit : 2 ^ e * m = 2 ^ r * (2 ^ (e - r) * m) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hr]
    rw [hsplit, collatz_iter_two_pow_mul]
  refine ⟨e + t, ?_, ?_, ?_⟩
  · rw [collatz_iter_add_w260, hhalve e le_rfl, Nat.sub_self, pow_zero, one_mul]; exact ht_low
  · have hl2_lo : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have ⟨hl43_lo, hl43_hi⟩ := log_four_thirds_bounds_w270
    have hrate : (1 : ℝ) ≤ (3 / Real.log (4 / 3) + ε') * Real.log 2 := by
      have h3 : (3 : ℝ) ≤ 3 / Real.log (4 / 3) := by rw [le_div_iff₀ (by linarith)]; linarith
      nlinarith
    have hlog_eq : Real.log ((2 ^ e * m : ℕ) : ℝ) = (e : ℝ) * Real.log 2 + Real.log (m : ℝ) := by
      push_cast; rw [Real.log_mul (by positivity) (by exact_mod_cast (by omega : m ≠ 0)), Real.log_pow]
    rw [hlog_eq]; push_cast
    have he_le : (e : ℝ) ≤ (3 / Real.log (4 / 3) + ε') * ((e : ℝ) * Real.log 2) := by
      calc (e : ℝ) = (e : ℝ) * 1 := (mul_one _).symm
        _ ≤ (e : ℝ) * ((3 / Real.log (4 / 3) + ε') * Real.log 2) := mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg e)
        _ = _ := by ring
    linarith
  · intro s hs
    by_cases hse : s ≤ e
    · rw [hhalve s hse]
      have hle : 2 ^ (e - s) * m ≤ 2 ^ e * m :=
        Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le e s))
      have hleR : ((2 ^ (e - s) * m : ℕ) : ℝ) ≤ ((2 ^ e * m : ℕ) : ℝ) := by exact_mod_cast hle
      nlinarith [show (0 : ℝ) ≤ ((2 ^ e * m : ℕ) : ℝ) by positivity]
    · have hs_eq : s = e + (s - e) := by omega
      rw [hs_eq, collatz_iter_add_w260, hhalve e le_rfl, Nat.sub_self, pow_zero, one_mul]
      have h1 := ht_peak (s - e) (by omega)
      have hm_le : (m : ℝ) ≤ ((2 ^ e * m : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left m (by positivity : 0 < 2 ^ e)
      exact le_trans h1 (mul_le_mul_of_nonneg_left hm_le (by linarith))

private lemma prefix_all_bad_from_odd_w270 (Pbad : ℕ → Prop) [DecidablePred Pbad]
    (W₀ N : ℕ) {γ : ℝ} (hγ : 0 < γ)
    (hodd_pref : ∀ Z : ℕ, Z ≤ N →
      (((Finset.Icc 1 Z).filter (fun m => m % 2 = 1 ∧ Pbad m)).card : ℝ) ≤ (W₀ : ℝ) + (γ / 8) * (Z : ℝ))
    (h2_shift : ∀ (e m : ℕ), 1 ≤ m → m % 2 = 1 → Pbad (2 ^ e * m) → Pbad m) :
    (((Finset.Icc 1 N).filter Pbad).card : ℝ) ≤
      (W₀ : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) + (γ / 4) * (N : ℝ) := by
  let fib : ℕ → Finset ℕ := fun e =>
    ((Finset.Icc 1 (N / 2 ^ e)).filter (fun m => m % 2 = 1 ∧ Pbad m)).image (fun m => 2 ^ e * m)
  have hcov : (Finset.Icc 1 N).filter Pbad ⊆ (Finset.range (Nat.log 2 N + 1)).biUnion fib := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnN⟩, hBn⟩
    set e : ℕ := n.factorization 2
    set m : ℕ := n / 2 ^ e
    have h2dvd : 2 ^ e ∣ n := Nat.ordProj_dvd n 2
    have hm : 2 ^ e * m = n := Nat.mul_div_cancel' h2dvd
    have hm_odd : m % 2 = 1 := by
      have hndvd : ¬ 2 ∣ m := by
        intro h2m
        have hpow : 2 ^ (e + 1) ∣ n := by
          rw [← hm, pow_succ]; rcases h2m with ⟨k, hk⟩; exact ⟨k, by rw [hk]; ring⟩
        have hne0 : n ≠ 0 := by omega
        have hle : e + 1 ≤ n.factorization 2 :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne0).mp hpow
        dsimp only [e] at hle; omega
      omega
    have h2le : 2 ^ e ≤ N := le_trans (Nat.le_of_dvd (by omega) h2dvd) hnN
    have he_lt : e < Nat.log 2 N + 1 := Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) h2le)
    have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) h2dvd) (by positivity)
    have hm_le : m ≤ N / 2 ^ e := by
      rw [Nat.le_div_iff_mul_le (by positivity), mul_comm]; exact hm.le.trans hnN
    refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_range.mpr he_lt, Finset.mem_image.mpr ?_⟩
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hm_odd,
      h2_shift e m hm_pos hm_odd (hm.symm ▸ hBn)⟩, hm⟩
  have hcard_le : (((Finset.Icc 1 N).filter Pbad).card : ℝ) ≤
      ∑ e ∈ Finset.range (Nat.log 2 N + 1), ((fib e).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hfib_le : ∀ e ∈ Finset.range (Nat.log 2 N + 1),
      ((fib e).card : ℝ) ≤ (W₀ : ℝ) + (γ / 8) * (N : ℝ) * (2 : ℝ)⁻¹ ^ e := by
    intro e _
    have h1 : ((fib e).card : ℝ) ≤
        (((Finset.Icc 1 (N / 2 ^ e)).filter (fun m => m % 2 = 1 ∧ Pbad m)).card : ℝ) := by
      exact_mod_cast Finset.card_image_le
    have h2 := hodd_pref (N / 2 ^ e) (Nat.div_le_self N (2 ^ e))
    have hdiv : ((N / 2 ^ e : ℕ) : ℝ) ≤ (N : ℝ) / ((2 ^ e : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self N (2 ^ e)
    calc ((fib e).card : ℝ) ≤ (W₀ : ℝ) + (γ / 8) * ((N / 2 ^ e : ℕ) : ℝ) := h1.trans h2
      _ ≤ (W₀ : ℝ) + (γ / 8) * ((N : ℝ) / ((2 ^ e : ℕ) : ℝ)) := by nlinarith
      _ = (W₀ : ℝ) + (γ / 8) * (N : ℝ) * (2 : ℝ)⁻¹ ^ e := by push_cast; rw [inv_pow, div_eq_mul_inv]; ring
  have hgeom : ∑ e ∈ Finset.range (Nat.log 2 N + 1), (2 : ℝ)⁻¹ ^ e ≤ 2 := by
    calc _ ≤ ∑' e : ℕ, (2 : ℝ)⁻¹ ^ e :=
          Summable.sum_le_tsum _ (fun _ _ => by positivity)
            (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1))
      _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  calc (((Finset.Icc 1 N).filter Pbad).card : ℝ)
      ≤ ∑ e ∈ Finset.range (Nat.log 2 N + 1), ((W₀ : ℝ) + (γ / 8) * (N : ℝ) * (2 : ℝ)⁻¹ ^ e) :=
        hcard_le.trans (Finset.sum_le_sum hfib_le)
    _ = (W₀ : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) +
          ((γ / 8) * (N : ℝ)) * ∑ e ∈ Finset.range (Nat.log 2 N + 1), (2 : ℝ)⁻¹ ^ e := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]; ring
    _ ≤ (W₀ : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) + ((γ / 8) * (N : ℝ)) * 2 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hgeom (by positivity))
    _ = (W₀ : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) + (γ / 4) * (N : ℝ) := by ring

private lemma exists_g0_quasipoly_small_w270 {C₁ c₁ γ : ℝ} (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hγ : 0 < γ) :
    ∃ g₀ : ℕ, 3 ≤ g₀ ∧ C₁ * Real.exp (-c₁ * (Real.log (Real.log (g₀ : ℝ))) ^ 2) < γ / 48 := by
  have ht1 : Filter.Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ht2 : Filter.Tendsto (fun n : ℕ => C₁ * Real.exp (-c₁ * (Real.log (Real.log (n : ℝ))) ^ 2))
      Filter.atTop (nhds 0) := by
    have hsq : Filter.Tendsto (fun n : ℕ => (Real.log (Real.log (n : ℝ))) ^ 2) Filter.atTop Filter.atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp ht1
    have hneg : Filter.Tendsto (fun n : ℕ => -c₁ * (Real.log (Real.log (n : ℝ))) ^ 2) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) hsq
    have hexp := Real.tendsto_exp_atBot.comp hneg
    simpa using hexp.const_mul C₁
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht2 (γ / 48) (by positivity)
  refine ⟨max 3 N, le_max_left _ _, ?_⟩
  have hn1 := hN (max 3 N) (le_max_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hn1
  exact hn1

private lemma exists_W0_rpow_small_w270 {c₂ ε' γ : ℝ} (hc₂ : 0 < c₂) (hε'0 : 0 < ε') (hγ : 0 < γ) :
    ∃ W₀ : ℕ, 1 ≤ W₀ ∧ 18 * (W₀ : ℝ) ^ (-c₂ * ε' ^ 3) < γ / 48 := by
  have ht : Filter.Tendsto (fun n : ℕ => 18 * (n : ℝ) ^ (-c₂ * ε' ^ 3)) Filter.atTop (nhds 0) := by
    have hp := (tendsto_rpow_neg_atTop (show 0 < c₂ * ε' ^ 3 by positivity)).comp tendsto_natCast_atTop_atTop
    have heq : (fun n : ℕ => 18 * (n : ℝ) ^ (-c₂ * ε' ^ 3)) = (fun n : ℕ => 18 * (n : ℝ) ^ (-(c₂ * ε' ^ 3))) := by
      ext n; congr 2; ring
    rw [heq]; simpa using hp.const_mul 18
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (γ / 48) (by positivity)
  refine ⟨max 1 N, le_max_left _ _, ?_⟩
  have hn1 := hN (max 1 N) (le_max_right _ _)
  have hpos_m : (0 : ℝ) < ((max 1 N : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 N)
  rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hpos_m _))] at hn1
  exact hn1

private lemma exists_N1_cutoff_small_w270 (N_cut W₀ : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N →
      ((N_cut : ℝ) + 2 * (W₀ : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) / (N : ℝ) < γ / 2 := by
  have ht_tot : Filter.Tendsto
      (fun N : ℕ => ((N_cut : ℝ) + 2 * (W₀ : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) / (N : ℝ))
      Filter.atTop (nhds 0) := by
    have hrew : (fun N : ℕ => ((N_cut : ℝ) + 2 * (W₀ : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) / (N : ℝ)) =
        fun N : ℕ => (N_cut : ℝ) * ((N : ℝ)⁻¹) + 2 * (W₀ : ℝ) * (((Nat.log 2 N + 1 : ℕ) : ℝ) / (N : ℝ)) := by
      ext N; ring
    rw [hrew]
    have h1 : Filter.Tendsto (fun N : ℕ => (N_cut : ℝ) * ((N : ℝ)⁻¹)) Filter.atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (N_cut : ℝ)
    have h2 : Filter.Tendsto (fun N : ℕ => 2 * (W₀ : ℝ) * (((Nat.log 2 N + 1 : ℕ) : ℝ) / (N : ℝ)))
        Filter.atTop (nhds 0) := by simpa using tendsto_log2_nat_add_one_div_w270.const_mul (2 * (W₀ : ℝ))
    simpa using h1.add h2
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp ht_tot (γ / 2) (by positivity)
  refine ⟨max 1 N₁, le_max_left _ _, fun N hN => ?_⟩
  have h1 := hN₁ N (le_trans (le_max_right _ _) hN)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  exact h1

private lemma sim_density_step_bound_w270
    (f g : ℕ → ℝ) (ε ε' γ C₁ c₁ c₂ Λ : ℝ) (g₀ W₀ N_cut N : ℕ)
    (hε'0 : 0 < ε') (_hε'1 : ε' ≤ 1) (hε'_le : ε' ≤ ε) (hγ : 0 < γ)
    (_hC₁ : 0 < C₁) (_hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (_hg₀ : 3 ≤ g₀) (hg₀_bd : C₁ * Real.exp (-c₁ * (Real.log (Real.log (g₀ : ℝ))) ^ 2) < γ / 48)
    (hΛ8 : 8 ≤ Λ) (hΛ_bd : 16 / Λ < γ / 48)
    (hW₀_1 : 1 ≤ W₀) (hW₀_bd : 18 * (W₀ : ℝ) ^ (-c₂ * ε' ^ 3) < γ / 48)
    (hNf : ∀ n : ℕ, N_cut ≤ n → (g₀ : ℝ) ≤ f n)
    (hNg : ∀ n : ℕ, N_cut ≤ n → Λ ≤ g n)
    (hN1 : 1 ≤ N)
    (hN_bd : ((N_cut : ℝ) + 2 * (W₀ : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) / (N : ℝ) < γ / 2)
    (hdy : ∀ W : ℕ, 1 ≤ W →
      (((Finset.Ico W (2 * W)).filter (fun n => n % 2 = 1 ∧
        ¬ ∃ t : ℕ, Collatz.iter t n ≤ g₀ ∧
          (t : ℝ) ≤ (3 / Real.log (4 / 3) + ε') * Real.log (n : ℝ) ∧
          ∀ s ≤ t, (Collatz.iter s n : ℝ) ≤ Λ * (n : ℝ))).card : ℝ) /
      (((Finset.Ico W (2 * W)).filter (fun n => n % 2 = 1)).card : ℝ) ≤
      16 / Λ + C₁ * Real.exp (-c₁ * (Real.log (Real.log (g₀ : ℝ))) ^ 2) +
        18 * (W : ℝ) ^ (-c₂ * ε' ^ 3)) :
    dist
      ((((Finset.Icc 1 N).filter (fun n =>
        ∃ t : ℕ, (Collatz.iter t n : ℝ) ≤ f n ∧
          (t : ℝ) ≤ (3 / Real.log (4 / 3) + ε) * Real.log (n : ℝ) ∧
          ∀ s ≤ t, (Collatz.iter s n : ℝ) ≤ (n : ℝ) * g n)).card : ℝ) / (N : ℝ))
      1 < γ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set Pgood : ℕ → Prop := fun n =>
    ∃ t : ℕ, (Collatz.iter t n : ℝ) ≤ f n ∧
      (t : ℝ) ≤ (3 / Real.log (4 / 3) + ε) * Real.log (n : ℝ) ∧
      ∀ s ≤ t, (Collatz.iter s n : ℝ) ≤ (n : ℝ) * g n
  set Pgood_fix : ℕ → Prop := fun n =>
    ∃ t : ℕ, Collatz.iter t n ≤ g₀ ∧
      (t : ℝ) ≤ (3 / Real.log (4 / 3) + ε') * Real.log (n : ℝ) ∧
      ∀ s ≤ t, (Collatz.iter s n : ℝ) ≤ Λ * (n : ℝ)
  set good := (Finset.Icc 1 N).filter Pgood
  set bad := (Finset.Icc 1 N).filter (fun n => ¬ Pgood n)
  have hsum_card : good.card + bad.card = N := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 N) (p := Pgood)
    rwa [Nat.card_Icc, show N + 1 - 1 = N by omega] at h
  have hdist : dist ((good.card : ℝ) / (N : ℝ)) 1 = (bad.card : ℝ) / (N : ℝ) := by
    rw [Real.dist_eq]
    have heq : (good.card : ℝ) / (N : ℝ) - 1 = -((bad.card : ℝ) / (N : ℝ)) := by
      have hsr : (good.card : ℝ) + (bad.card : ℝ) = (N : ℝ) := by exact_mod_cast hsum_card
      field_simp [hNpos.ne']; linarith
    rw [heq, abs_neg, abs_of_nonneg (by positivity)]
  rw [hdist]
  have hbad_sub : bad ⊆ Finset.range N_cut ∪ (Finset.Icc 1 N).filter (fun n => ¬ Pgood_fix n) := by
    intro n hn
    simp only [bad, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_range] at hn ⊢
    by_cases hlt : n < N_cut
    · exact Or.inl hlt
    · push Not at hlt
      refine Or.inr ⟨hn.1, fun hfix => hn.2 ?_⟩
      rcases hfix with ⟨t, ht_low, ht_time, ht_peak⟩
      have hfn : (g₀ : ℝ) ≤ f n := hNf n hlt
      have hgn : Λ ≤ g n := hNg n hlt
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn.1.1)
      refine ⟨t, le_trans (by exact_mod_cast ht_low) hfn,
        le_trans ht_time (mul_le_mul_of_nonneg_right (by linarith) hlog_nn), fun s hs => ?_⟩
      exact le_trans (ht_peak s hs) (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hgn (Nat.cast_nonneg n))
  have hodd_pref : ∀ Z : ℕ, Z ≤ N →
      (((Finset.Icc 1 Z).filter (fun m => m % 2 = 1 ∧ ¬ Pgood_fix m)).card : ℝ) ≤
        (W₀ : ℝ) + (γ / 8) * (Z : ℝ) := by
    intro Z _
    have h := dyadic_to_prefix_cutoff_w270 (fun m => m % 2 = 1 ∧ ¬ Pgood_fix m) W₀ (by positivity : (0 : ℝ) ≤ γ / 16) Z
    refine (h fun W hW0 _ => ?_).trans (le_of_eq (by ring))
    have hW1 : 1 ≤ W := le_trans hW₀_1 hW0
    have hdyW := hdy W hW1
    have hW_dec : (W : ℝ) ^ (-c₂ * ε' ^ 3) ≤ (W₀ : ℝ) ^ (-c₂ * ε' ^ 3) := by
      have hle : (W₀ : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW0
      rw [show -c₂ * ε' ^ 3 = -(c₂ * ε' ^ 3) by ring, Real.rpow_neg (by exact_mod_cast (by omega : 0 ≤ W)),
        Real.rpow_neg (by exact_mod_cast (by omega : 0 ≤ W₀))]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < W₀)) _)
        (Real.rpow_le_rpow (by exact_mod_cast (by omega : 0 ≤ W₀)) hle (by positivity))
    have hsum_bd : 16 / Λ + C₁ * Real.exp (-c₁ * (Real.log (Real.log (g₀ : ℝ))) ^ 2) +
        18 * (W : ℝ) ^ (-c₂ * ε' ^ 3) ≤ γ / 16 := by linarith
    have hcard_odd_le : (((Finset.Ico W (2 * W)).filter (fun n => n % 2 = 1)).card : ℝ) ≤ (W : ℝ) := by
      have h1 : ((Finset.Ico W (2 * W)).filter (fun n => n % 2 = 1)).card ≤ (Finset.Ico W (2 * W)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [Nat.card_Ico, show 2 * W - W = W by omega] at h1; exact_mod_cast h1
    by_cases h0 : ((Finset.Ico W (2 * W)).filter (fun n => n % 2 = 1)).card = 0
    · have hsub : (Finset.Ico W (2 * W)).filter (fun m => m % 2 = 1 ∧ ¬ Pgood_fix m) ⊆
          (Finset.Ico W (2 * W)).filter (fun n => n % 2 = 1) :=
        fun n hn => by simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩
      have hnum0 : ((Finset.Ico W (2 * W)).filter (fun m => m % 2 = 1 ∧ ¬ Pgood_fix m)).card = 0 :=
        Nat.eq_zero_of_le_zero (by rw [← h0]; exact Finset.card_le_card hsub)
      rw [hnum0, Nat.cast_zero]; positivity
    · have hpos : (0 : ℝ) < (((Finset.Ico W (2 * W)).filter (fun n => n % 2 = 1)).card : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero h0
      exact ((div_le_iff₀ hpos).mp (hdyW.trans hsum_bd)).trans
        (mul_le_mul_of_nonneg_left hcard_odd_le (by positivity))
  have h2_shift : ∀ (e m : ℕ), 1 ≤ m → m % 2 = 1 → ¬ Pgood_fix (2 ^ e * m) → ¬ Pgood_fix m :=
    fun e m hm1 _ hbad_n hgood_m => hbad_n (sim_good_two_pow_mul_w270 (by linarith) hε'0 hm1 hgood_m)
  have hall_fix : (((Finset.Icc 1 N).filter (fun n => ¬ Pgood_fix n)).card : ℝ) ≤
      (W₀ : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) + (γ / 4) * (N : ℝ) :=
    prefix_all_bad_from_odd_w270 (fun n => ¬ Pgood_fix n) W₀ N hγ hodd_pref h2_shift
  have hbad_card : (bad.card : ℝ) ≤ (N_cut : ℝ) + (((Finset.Icc 1 N).filter (fun n => ¬ Pgood_fix n)).card : ℝ) := by
    have h1 := (Finset.card_le_card hbad_sub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at h1; exact_mod_cast h1
  calc (bad.card : ℝ) / (N : ℝ)
      ≤ ((N_cut : ℝ) + (W₀ : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) + (γ / 4) * (N : ℝ)) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hNpos.le
    _ ≤ ((N_cut : ℝ) + 2 * (W₀ : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) / (N : ℝ) + γ / 4 := by
        rw [add_div, mul_div_cancel_right₀ _ hNpos.ne']
        refine add_le_add (div_le_div_of_nonneg_right ?_ hNpos.le) le_rfl
        have : 0 ≤ (W₀ : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) := by positivity
        linarith
    _ < γ / 2 + γ / 4 := by linarith only [hN_bd]
    _ < γ := by linarith only [hγ]

/-- **Pillar 1, Theorem 1 (`theorem_unconditional_simultaneous_tao_lln_peak_glide`).**
100% UNCONDITIONAL natural-density-`1` simultaneous Tao low-orbit + exact LLN stopping-time +
sharp `n * g(n)` peak-glide theorem directly on frozen `Collatz.iter`:
for EVERY `f g : ℕ → ℝ` tending to `+∞` and EVERY `ε > 0`, the set of `n : ℕ` for which there
exists `t : ℕ` with `(Collatz.iter t n : ℝ) ≤ f n`,
`(t : ℝ) ≤ (3 / Real.log (4 / 3) + ε) * Real.log (n : ℝ)`, AND
`∀ s ≤ t, (Collatz.iter s n : ℝ) ≤ (n : ℝ) * g n` has natural density `1`! -/
theorem theorem_unconditional_simultaneous_tao_lln_peak_glide
    (f g : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hg : Filter.Tendsto g Filter.atTop Filter.atTop)
    (ε : ℝ) (hε : 0 < ε) :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n =>
          ∃ t : ℕ, (Collatz.iter t n : ℝ) ≤ f n ∧
            (t : ℝ) ≤ (3 / Real.log (4 / 3) + ε) * Real.log (n : ℝ) ∧
            ∀ s ≤ t, (Collatz.iter s n : ℝ) ≤ (n : ℝ) * g n)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  obtain ⟨C₁, c₁, c₂, hC₁, hc₁, hc₂, hdy⟩ := theorem_unconditional_simultaneous_tao_lln_peak_glide_dyadic
  set ε' : ℝ := min ε 1
  have hε'0 : 0 < ε' := lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  rw [Metric.tendsto_atTop]
  intro γ hγ
  obtain ⟨g₀, hg₀, hg₀_bd⟩ := exists_g0_quasipoly_small_w270 hC₁ hc₁ hγ
  set Λ : ℝ := max 8 (768 / γ + 1)
  have hΛ8 : 8 ≤ Λ := le_max_left _ _
  have hΛ_bd : 16 / Λ < γ / 48 := by
    have h1 : 768 / γ < Λ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    have := (div_lt_iff₀ hγ).mp h1; linarith
  obtain ⟨W₀, hW₀_1, hW₀_bd⟩ := exists_W0_rpow_small_w270 hc₂ hε'0 hγ
  obtain ⟨Nf, hNf⟩ := Filter.eventually_atTop.mp (hf.eventually (Filter.eventually_ge_atTop (g₀ : ℝ)))
  obtain ⟨Ng, hNg⟩ := Filter.eventually_atTop.mp (hg.eventually (Filter.eventually_ge_atTop Λ))
  set N_cut : ℕ := max Nf Ng
  obtain ⟨N₁, hN₁_1, hN₁_bd⟩ := exists_N1_cutoff_small_w270 N_cut W₀ hγ
  refine ⟨N₁, fun N hN => ?_⟩
  exact sim_density_step_bound_w270 f g ε ε' γ C₁ c₁ c₂ Λ g₀ W₀ N_cut N
    hε'0 hε'1 hε'_le hγ hC₁ hc₁ hc₂ hg₀ hg₀_bd hΛ8 hΛ_bd hW₀_1 hW₀_bd
    (fun n hn => hNf n (le_trans (le_max_left _ _) hn))
    (fun n hn => hNg n (le_trans (le_max_right _ _) hn))
    (le_trans hN₁_1 hN) (hN₁_bd N hN)
    (fun W hW => hdy W g₀ hW hg₀ Λ ε' hΛ8 hε'0 hε'1)

/-! ### Catch #8: 100% Finite-`Finset` Pareto-1 Peak-Glide Lower Bound (Zero `MeasureTheory`!) -/

/-- Unnormalized tilted `Geom(3/4)` weight `3^k / 4^{wordSum0 w}` on finite words `w : Fin k → ℕ`. -/
noncomputable def qWeight {k : ℕ} (w : Fin k → ℕ) : ℝ :=
  (3 : ℝ) ^ k / (4 : ℝ) ^ wordSum0 w

private lemma qWeight_snoc {k : ℕ} (u : Fin k → ℕ) (a : ℕ) :
    qWeight (Fin.snoc u a) = ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) * qWeight u := by
  unfold qWeight; rw [wordSum0_fin_snoc, pow_succ', pow_add]; ring

private lemma sum_qStep_eq (A : ℕ) :
    ∑ a ∈ Finset.range A, (3 : ℝ) / (4 : ℝ) ^ (a + 1) = 1 - (1 / 4 : ℝ) ^ A := by
  have h1 : ∀ a : ℕ, (3 : ℝ) / (4 : ℝ) ^ (a + 1) = (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ a := by
    intro a; rw [pow_succ', one_div, inv_pow, div_eq_mul_inv, mul_inv]; ring
  simp_rw [h1, ← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
  ring

private lemma sum_qStep_mean_le (A : ℕ) :
    ∑ a ∈ Finset.range A, ((a + 1 : ℕ) : ℝ) * ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) ≤
      (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ A) := by
  have hid : ∀ n : ℕ,
      ∑ a ∈ Finset.range n, ((a + 1 : ℕ) : ℝ) * ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) =
        4 / 3 - ((3 * (n : ℝ) + 4) / 3) * (1 / 4 : ℝ) ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hpow : (3 : ℝ) / (4 : ℝ) ^ (n + 1) = (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ n := by
        rw [pow_succ', one_div, inv_pow, div_eq_mul_inv, mul_inv]; ring
      rw [hpow, pow_succ]; push_cast; ring
  rw [hid A]
  have hnn : 0 ≤ (A : ℝ) * (1 / 4 : ℝ) ^ A := by positivity
  linarith

private lemma sum_qStep_sq_le (A : ℕ) :
    ∑ a ∈ Finset.range A, ((a + 1 : ℕ) : ℝ) ^ 2 * ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) ≤ 20 / 9 := by
  have hid : ∀ n : ℕ,
      ∑ a ∈ Finset.range n, ((a + 1 : ℕ) : ℝ) ^ 2 * ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) =
        20 / 9 - ((9 * (n : ℝ) ^ 2 + 24 * (n : ℝ) + 20) / 9) * (1 / 4 : ℝ) ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hpow : (3 : ℝ) / (4 : ℝ) ^ (n + 1) = (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ n := by
        rw [pow_succ', one_div, inv_pow, div_eq_mul_inv, mul_inv]; ring
      rw [hpow, pow_succ]; push_cast; ring
  rw [hid A]
  have hnn : 0 ≤ ((9 * (A : ℝ) ^ 2 + 24 * (A : ℝ) + 20) / 9) * (1 / 4 : ℝ) ^ A := by positivity
  linarith

private lemma sum_boxWords_qWeight (k A : ℕ) :
    ∑ w ∈ boxWords k A, qWeight w = (1 - (1 / 4 : ℝ) ^ A) ^ k := by
  induction k with
  | zero =>
    have hbox : boxWords 0 A = {Fin.elim0} := by
      ext w; simp only [boxWords, Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0, fun _ i => i.elim0⟩
    rw [hbox, Finset.sum_singleton]
    unfold qWeight; have h0 : wordSum0 (Fin.elim0 : Fin 0 → ℕ) = 0 := by unfold wordSum0; simp
    rw [h0]; simp
  | succ k ih =>
    rw [boxWords_snoc_sum]
    have hstep : ∀ a ∈ Finset.range A,
        ∑ u ∈ boxWords k A, qWeight (Fin.snoc u a) =
          ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) * (1 - (1 / 4 : ℝ) ^ A) ^ k := by
      intro a _; simp_rw [qWeight_snoc, ← Finset.mul_sum, ih]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul, sum_qStep_eq, pow_succ']

private lemma boxWords_chebyshev_qWeight (K A : ℕ) (hA : 1 ≤ A) :
    let Z : ℝ := 1 - (1 / 4 : ℝ) ^ A
    let μ : ℝ := (∑ a ∈ Finset.range A, ((a + 1 : ℕ) : ℝ) * ((3 : ℝ) / (4 : ℝ) ^ (a + 1))) / Z
    ∑ w ∈ boxWords K A, qWeight w * ((wordSum0 w : ℝ) - (K : ℝ) * μ) ^ 2 ≤
      4 * (K : ℝ) * Z ^ K := by
  intro Z μ
  have hZ_ge : (3 / 4 : ℝ) ≤ Z := by
    dsimp only [Z]
    have h1 : (1 / 4 : ℝ) ^ A ≤ (1 / 4 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hA
    linarith
  have hZ_pos : 0 < Z := by linarith
  have hsum_zero : ∀ k : ℕ, ∑ w ∈ boxWords k A, qWeight w * ((wordSum0 w : ℝ) - (k : ℝ) * μ) = 0 := by
    intro k; induction k with
    | zero =>
      have hbox : boxWords 0 A = {Fin.elim0} := by
        ext w; simp only [boxWords, Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ => funext fun i => i.elim0, fun _ i => i.elim0⟩
      rw [hbox, Finset.sum_singleton]
      have h0 : wordSum0 (Fin.elim0 : Fin 0 → ℕ) = 0 := by unfold wordSum0; simp
      rw [h0]; simp
    | succ k ih =>
      rw [boxWords_snoc_sum]
      have h1 : ∀ a ∈ Finset.range A,
          ∑ u ∈ boxWords k A, qWeight (Fin.snoc u a) * ((wordSum0 (Fin.snoc u a) : ℝ) - ((k + 1 : ℕ) : ℝ) * μ) =
            ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) * (((a + 1 : ℕ) : ℝ) - μ) * Z ^ k := by
        intro a _
        have hrew : ∀ u : Fin k → ℕ,
            qWeight (Fin.snoc u a) * ((wordSum0 (Fin.snoc u a) : ℝ) - ((k + 1 : ℕ) : ℝ) * μ) =
              ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) * (qWeight u * ((wordSum0 u : ℝ) - (k : ℝ) * μ)) +
              (((3 : ℝ) / (4 : ℝ) ^ (a + 1)) * (((a + 1 : ℕ) : ℝ) - μ)) * qWeight u := by
          intro u; rw [qWeight_snoc, wordSum0_fin_snoc]; push_cast; ring
        simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, ih, sum_boxWords_qWeight]
        dsimp only [Z]; ring
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
      have hmean : ∑ a ∈ Finset.range A, ((a + 1 : ℕ) : ℝ) * ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) = μ * Z := by
        dsimp only [μ]; exact (div_mul_cancel₀ _ hZ_pos.ne').symm
      have hμ0 : ∑ a ∈ Finset.range A, ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) * (((a + 1 : ℕ) : ℝ) - μ) = 0 := by
        have hsub : ∀ a : ℕ, ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) * (((a + 1 : ℕ) : ℝ) - μ) =
            ((a + 1 : ℕ) : ℝ) * ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) - μ * ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) := fun a => by ring
        simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_qStep_eq, hmean]
        dsimp only [Z]; ring
      rw [hμ0, zero_mul]
  have hvar1 : ∑ a ∈ Finset.range A, ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) * (((a + 1 : ℕ) : ℝ) - μ) ^ 2 ≤ 4 * Z := by
    have hsq_exp : ∑ a ∈ Finset.range A, ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) * (((a + 1 : ℕ) : ℝ) - μ) ^ 2 =
        (∑ a ∈ Finset.range A, ((a + 1 : ℕ) : ℝ) ^ 2 * ((3 : ℝ) / (4 : ℝ) ^ (a + 1))) - μ ^ 2 * Z := by
      have h1 : ∀ a : ℕ, ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) * (((a + 1 : ℕ) : ℝ) - μ) ^ 2 =
          ((a + 1 : ℕ) : ℝ) ^ 2 * ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) -
          2 * μ * (((a + 1 : ℕ) : ℝ) * ((3 : ℝ) / (4 : ℝ) ^ (a + 1))) +
          μ ^ 2 * ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) := fun a => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_qStep_eq]
      have hmean : ∑ a ∈ Finset.range A, ((a + 1 : ℕ) : ℝ) * ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) = μ * Z := by
        dsimp only [μ]; exact (div_mul_cancel₀ _ hZ_pos.ne').symm
      rw [hmean]; dsimp only [Z]; ring
    rw [hsq_exp]
    have h20 := sum_qStep_sq_le A
    nlinarith [sq_nonneg μ]
  induction K with
  | zero =>
    have hbox : boxWords 0 A = {Fin.elim0} := by
      ext w; simp only [boxWords, Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0, fun _ i => i.elim0⟩
    rw [hbox, Finset.sum_singleton]
    have h0 : wordSum0 (Fin.elim0 : Fin 0 → ℕ) = 0 := by unfold wordSum0; simp
    rw [h0]; simp
  | succ k ih =>
    rw [boxWords_snoc_sum]
    have h1 : ∀ a ∈ Finset.range A,
        ∑ u ∈ boxWords k A, qWeight (Fin.snoc u a) * ((wordSum0 (Fin.snoc u a) : ℝ) - ((k + 1 : ℕ) : ℝ) * μ) ^ 2 =
          ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) *
            (∑ u ∈ boxWords k A, qWeight u * ((wordSum0 u : ℝ) - (k : ℝ) * μ) ^ 2) +
          ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) * (((a + 1 : ℕ) : ℝ) - μ) ^ 2 * Z ^ k := by
      intro a _
      have hrew : ∀ u : Fin k → ℕ,
          qWeight (Fin.snoc u a) * ((wordSum0 (Fin.snoc u a) : ℝ) - ((k + 1 : ℕ) : ℝ) * μ) ^ 2 =
            ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) * (qWeight u * ((wordSum0 u : ℝ) - (k : ℝ) * μ) ^ 2) +
            (2 * ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) * (((a + 1 : ℕ) : ℝ) - μ)) * (qWeight u * ((wordSum0 u : ℝ) - (k : ℝ) * μ)) +
            (((3 : ℝ) / (4 : ℝ) ^ (a + 1)) * (((a + 1 : ℕ) : ℝ) - μ) ^ 2) * qWeight u := by
        intro u; rw [qWeight_snoc, wordSum0_fin_snoc]; push_cast; ring
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_zero k, sum_boxWords_qWeight]
      dsimp only [Z]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, sum_qStep_eq]
    have hterm1 : Z * ∑ u ∈ boxWords k A, qWeight u * ((wordSum0 u : ℝ) - (k : ℝ) * μ) ^ 2 ≤
        Z * (4 * (k : ℝ) * Z ^ k) := mul_le_mul_of_nonneg_left ih hZ_pos.le
    have hterm2 : (∑ a ∈ Finset.range A, ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) * (((a + 1 : ℕ) : ℝ) - μ) ^ 2) * Z ^ k ≤
        (4 * Z) * Z ^ k := mul_le_mul_of_nonneg_right hvar1 (by positivity)
    rw [pow_succ', Nat.cast_add, Nat.cast_one]
    dsimp only [Z] at hterm1 hterm2 ⊢
    linarith

private lemma chronSum_chronSuffix {k j i : ℕ} (w : Fin k → ℕ) (hj : j ≤ k) (hi : i ≤ j) :
    chronSum (chronSuffix w j hj) i = chronSum w i := by
  unfold chronSum chronSuffix
  refine Finset.sum_congr rfl fun r _ => ?_
  have hr1 : r.val < j := by omega
  have hr2 : r.val < k := by omega
  simp only [hr1, hr2, ↓reduceDIte]
  congr 1; congr 1; ext; dsimp; omega

private lemma chronMult_chronSuffix {k j i : ℕ} (w : Fin k → ℕ) (hj : j ≤ k) (hi : i ≤ j) :
    chronMult (chronSuffix w j hj) i = chronMult w i := by
  unfold chronMult; rw [chronSum_chronSuffix w hj hi]

private lemma chronSum_last_step {j : ℕ} (hj : 1 ≤ j) (u : Fin j → ℕ) :
    chronSum u j = chronSum u (j - 1) + (u ⟨0, by omega⟩ + 1) := by
  have hj_eq : j = (j - 1) + 1 := by omega
  conv_lhs => unfold chronSum
  have hsplit : ∑ r : Fin j, (if h : r.val < j then u ⟨j - 1 - r.val, by omega⟩ + 1 else 0) =
      (∑ r : Fin (j - 1), (if h : r.val < j then u ⟨j - 1 - r.val, by omega⟩ + 1 else 0)) +
      (u ⟨0, by omega⟩ + 1) := by
    have heq : ∑ r : Fin j, (if h : r.val < j then u ⟨j - 1 - r.val, by omega⟩ + 1 else 0) =
        ∑ r : Fin ((j - 1) + 1), (u ⟨(j - 1) - r.val, by omega⟩ + 1) := by
      refine Fintype.sum_equiv (finCongr hj_eq) _ _ fun r => ?_
      simp [r.isLt]
    rw [heq, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => ?_
      have hr : r.val < j := by omega
      simp [hr]
    · simp
  rw [hsplit]; rfl

private lemma syrWord_chronSuffix_eq (j k n : ℕ) (hj : j ≤ k) :
    syrWord j n = chronSuffix (syrWord k n) j hj := by
  induction j generalizing k n with
  | zero => ext i; exact i.elim0
  | succ j ih =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    ext r
    simp only [syrWord, chronSuffix]
    refine Fin.lastCases ?_ ?_ r
    · rw [Fin.snoc_last]
      have hidx : (⟨(Fin.last j).val + (k' + 1 - (j + 1)), by omega⟩ : Fin (k' + 1)) = Fin.last k' := by
        ext; simp; omega
      rw [hidx, Fin.snoc_last]
    · intro i
      rw [Fin.snoc_castSucc]
      have hidx : (⟨i.castSucc.val + (k' + 1 - (j + 1)), by omega⟩ : Fin (k' + 1)) =
          Fin.castSucc (⟨i.val + (k' - j), by omega⟩ : Fin k') := by
        ext; simp
      rw [hidx, Fin.snoc_castSucc]
      have hrec := congrFun (ih k' (syrStep n) (by omega)) i
      exact hrec

private lemma exists_trunc_geom_pow_ge_w270 (K : ℕ) {δ' : ℝ} (hδ' : 0 < δ') :
    ∃ A : ℕ, 1 ≤ A ∧ 1 - δ' / 2 ≤ (1 - (1 / 4 : ℝ) ^ A) ^ K := by
  have ht : Filter.Tendsto (fun A : ℕ => (1 - (1 / 4 : ℝ) ^ A) ^ K) Filter.atTop (nhds 1) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
    have h1 : Filter.Tendsto (fun A : ℕ => 1 - (1 / 4 : ℝ) ^ A) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub h0
    rw [sub_zero] at h1
    have h2 := h1.pow K
    rwa [one_pow] at h2
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (δ' / 2) (by positivity)
  refine ⟨max 1 N, le_max_left _ _, ?_⟩
  have hA1 := hN (max 1 N) (le_max_right _ _)
  rw [Real.dist_eq, abs_lt] at hA1; linarith

/-- **Pillar 1, Theorem 2 (`theorem_pareto1_peak_glide_lower_bound`).**
Matching Pareto-1 peak-glide lower bound directly on frozen `Collatz.iter`, proved 100% via
finite-`Finset` truncated `Geom(3/4)` tilting (zero `MeasureTheory`, zero `tsum`):
for EVERY `C ≥ 1` and EVERY `ε > 0`, there exists `N₀ : ℕ` such that for all `N ≥ N₀`:
`#{n ∈ [1, N] | ∃ t, C * n < Collatz.iter t n} / N ≥ 1 / (2 * C) - ε`! -/
theorem theorem_pareto1_peak_glide_lower_bound
    (C : ℝ) (hC : 1 ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (((Finset.Icc 1 N).filter (fun n : ℕ => ∃ t : ℕ, C * (n : ℝ) < (Collatz.iter t n : ℝ))).card : ℝ) / (N : ℝ) ≥
        1 / (2 * C) - ε := by
  by_cases hC3 : C ≤ 3
  · refine ⟨1, fun N hN => ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hsub : (Finset.Icc 1 N).filter (fun n : ℕ => n % 2 = 1) ⊆
        (Finset.Icc 1 N).filter (fun n : ℕ => ∃ t : ℕ, C * (n : ℝ) < (Collatz.iter t n : ℝ)) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      refine ⟨hn.1, 1, ?_⟩
      simp only [Collatz.iter, Collatz.step, ite_eq_right (by omega : ¬ n % 2 = 0)]
      push_cast; nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn.1.1]
    have hodd_card : (N : ℝ) / 2 ≤ (((Finset.Icc 1 N).filter (fun n : ℕ => n % 2 = 1)).card : ℝ) := by
      have hinj : (Finset.range ((N + 1) / 2)).card ≤ ((Finset.Icc 1 N).filter (fun n : ℕ => n % 2 = 1)).card := by
        refine Finset.card_le_card_of_injOn (fun k : ℕ => 2 * k + 1) ?_ ?_
        · intro k hk
          have hk_lt : k < (N + 1) / 2 := Finset.mem_range.mp hk
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]; dsimp only; omega
        · intro k₁ _ k₂ _ h; dsimp only at h; omega
      rw [Finset.card_range] at hinj
      have h1 : (N : ℝ) ≤ 2 * (((N + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ 2 * ((N + 1) / 2) by omega)
      have h2 : (((N + 1) / 2 : ℕ) : ℝ) ≤ (((Finset.Icc 1 N).filter (fun n : ℕ => n % 2 = 1)).card : ℝ) := by
        exact_mod_cast hinj
      linarith
    have hge_half : (1 / 2 : ℝ) ≤
        (((Finset.Icc 1 N).filter (fun n : ℕ => ∃ t : ℕ, C * (n : ℝ) < (Collatz.iter t n : ℝ))).card : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hNpos]
      have hc : (((Finset.Icc 1 N).filter (fun n : ℕ => n % 2 = 1)).card : ℝ) ≤
          (((Finset.Icc 1 N).filter (fun n : ℕ => ∃ t : ℕ, C * (n : ℝ) < (Collatz.iter t n : ℝ))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      linarith
    have h12C : 1 / (2 * C) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  · push Not at hC3
    set lam : ℝ := C / 3
    have hlam_gt1 : 1 < lam := by dsimp [lam]; linarith
    set δ' : ℝ := min (1 / 2 : ℝ) (ε * C / 2)
    have hδ'0 : 0 < δ' := lt_min (by norm_num) (by positivity)
    have hδ'1 : δ' ≤ 1 / 2 := min_le_left _ _
    set K : ℕ := max 1 (max (Nat.ceil (8 * log2 lam) + 1) (Nat.ceil (512 / δ') + 1))
    have hK1 : 1 ≤ K := le_max_left _ _
    have hK_lam : 8 * log2 lam ≤ (K : ℝ) := by
      have h1 : 8 * log2 lam ≤ (Nat.ceil (8 * log2 lam) : ℝ) := Nat.le_ceil _
      have h2nat : Nat.ceil (8 * log2 lam) ≤ K :=
        le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      exact h1.trans (by exact_mod_cast h2nat)
    have hK_δ : 512 / δ' ≤ (K : ℝ) := by
      have h1 : 512 / δ' ≤ (Nat.ceil (512 / δ') : ℝ) := Nat.le_ceil _
      have h2nat : Nat.ceil (512 / δ') ≤ K :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      exact h1.trans (by exact_mod_cast h2nat)
    -- Pick `A ≥ 1` so `(1 - (1/4)^A)^K ≥ 1 - δ' / 2`.
    obtain ⟨A, hA1, hA_pow⟩ := exists_trunc_geom_pow_ge_w270 K hδ'0
    set Z : ℝ := 1 - (1 / 4 : ℝ) ^ A
    have hZ_pos : 0 < Z := by
      dsimp [Z]
      have : (1 / 4 : ℝ) ^ A ≤ (1 / 4 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hA1
      linarith
    -- Step 1: Total `qWeight` of hitting words in `boxWords K A` is `≥ 1 - δ'`.
    have hhit_qWeight : 1 - δ' ≤
        ∑ w ∈ (boxWords K A).filter (fun w => ∃ j ≤ K, lam ≤ chronMult w j), qWeight w := by
      set μ : ℝ := (∑ a ∈ Finset.range A, ((a + 1 : ℕ) : ℝ) * ((3 : ℝ) / (4 : ℝ) ^ (a + 1))) / Z
      have hμ_le : μ ≤ 4 / 3 := by
        dsimp only [μ]; rw [div_le_iff₀ hZ_pos]; exact sum_qStep_mean_le A
      have hmiss_sub : (boxWords K A).filter (fun w => ¬ ∃ j ≤ K, lam ≤ chronMult w j) ⊆
          (boxWords K A).filter (fun w => (K : ℝ) * μ + (K : ℝ) / 8 < (wordSum0 w : ℝ)) := by
        intro w hw
        simp only [Finset.mem_filter] at hw ⊢
        refine ⟨hw.1, ?_⟩
        by_contra hle; push Not at hle
        apply hw.2
        refine ⟨K, le_rfl, ?_⟩
        unfold chronMult; rw [chronSum_self]
        have h3b := log2_three_bounds.1
        have hS_le : (wordSum0 w : ℝ) ≤ (K : ℝ) * log2 3 - log2 lam := by
          have h1 : (K : ℝ) * μ + (K : ℝ) / 8 ≤ (35 / 24 : ℝ) * (K : ℝ) := by nlinarith
          have h2 : (35 / 24 : ℝ) * (K : ℝ) + log2 lam ≤ (19 / 12 : ℝ) * (K : ℝ) := by linarith
          have h3 : (19 / 12 : ℝ) * (K : ℝ) ≤ (K : ℝ) * log2 3 := by nlinarith
          linarith
        have h2pow : (2 : ℝ) ^ wordSum0 w ≤ (3 : ℝ) ^ K / lam := by
          have hlog_le : (wordSum0 w : ℝ) ≤ log2 ((3 : ℝ) ^ K / lam) := by
            rw [log2_div (by positivity) (by linarith), log2_pow]; exact hS_le
          have hpow := pow_le_rpow_two_of_le hlog_le
          rwa [Real.rpow_natCast, two_rpow_log2 (by positivity)] at hpow
        exact (le_div_iff₀ (by positivity)).mpr (by
          have := mul_le_mul_of_nonneg_left h2pow (by linarith : 0 ≤ lam)
          rwa [mul_div_cancel₀ _ (by linarith : lam ≠ 0)] at this)
      have hcheb := boxWords_chebyshev_qWeight K A hA1
      have hmiss_bd : ∑ w ∈ (boxWords K A).filter (fun w => ¬ ∃ j ≤ K, lam ≤ chronMult w j), qWeight w ≤
          (δ' / 2) * Z ^ K := by
        have h1 : ((K : ℝ) / 8) ^ 2 *
            ∑ w ∈ (boxWords K A).filter (fun w => (K : ℝ) * μ + (K : ℝ) / 8 < (wordSum0 w : ℝ)), qWeight w ≤
            ∑ w ∈ boxWords K A, qWeight w * ((wordSum0 w : ℝ) - (K : ℝ) * μ) ^ 2 := by
          rw [Finset.mul_sum]
          refine (Finset.sum_le_sum fun w hw => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
              unfold qWeight; positivity)
          have hgt := (Finset.mem_filter.mp hw).2
          have hsq : ((K : ℝ) / 8) ^ 2 ≤ ((wordSum0 w : ℝ) - (K : ℝ) * μ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 2
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hsq (by unfold qWeight; positivity)
        have h2 := h1.trans hcheb
        have h3 : ∑ w ∈ (boxWords K A).filter (fun w => (K : ℝ) * μ + (K : ℝ) / 8 < (wordSum0 w : ℝ)), qWeight w ≤
            (256 / (K : ℝ)) * Z ^ K := by
          have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
          have hsq_pos : 0 < ((K : ℝ) / 8) ^ 2 := by positivity
          have hdiv := (le_div_iff₀' hsq_pos).mpr h2
          calc _ ≤ (4 * (K : ℝ) * Z ^ K) / ((K : ℝ) / 8) ^ 2 := hdiv
            _ = (256 / (K : ℝ)) * Z ^ K := by field_simp [hK_pos.ne']; ring
        have h256 : 256 / (K : ℝ) ≤ δ' / 2 := by
          have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
          rw [div_le_div_iff₀ hK_pos (by norm_num)]
          have := (div_le_iff₀ hδ'0).mp hK_δ; linarith
        calc _ ≤ ∑ w ∈ (boxWords K A).filter (fun w => (K : ℝ) * μ + (K : ℝ) / 8 < (wordSum0 w : ℝ)), qWeight w :=
              Finset.sum_le_sum_of_subset_of_nonneg hmiss_sub fun _ _ _ => by unfold qWeight; positivity
          _ ≤ (256 / (K : ℝ)) * Z ^ K := h3
          _ ≤ (δ' / 2) * Z ^ K := mul_le_mul_of_nonneg_right h256 (by positivity)
      have htot := sum_boxWords_qWeight K A
      have hsp := Finset.sum_filter_add_sum_filter_not (boxWords K A) (fun w => ∃ j ≤ K, lam ≤ chronMult w j) qWeight
      have hZ_le1 : Z ^ K ≤ 1 := pow_le_one₀ hZ_pos.le (by dsimp [Z]; linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ A by positivity])
      nlinarith
    -- Step 2: Partition hitting words by minimal hitting length `j ∈ Icc 1 K` (`minHit j`).
    let minHit : (j : ℕ) → Finset (Fin j → ℕ) := fun j =>
      (boxWords j A).filter (fun u => lam ≤ chronMult u j ∧ ∀ i < j, chronMult u i < lam)
    have hpart_le :
        (∑ w ∈ (boxWords K A).filter (fun w => ∃ j ≤ K, lam ≤ chronMult w j), qWeight w) ≤
        ∑ j ∈ Finset.Icc 1 K, ∑ u ∈ minHit j, qWeight u := by
      -- For every hitting `w`, let `τ(w)` be the least `j ≤ K` with `lam ≤ chronMult w j`.
      let τ : (Fin K → ℕ) → ℕ := fun w =>
        if h : ∃ j ≤ K, lam ≤ chronMult w j then Nat.find h else 0
      have hτ_mem : ∀ w ∈ (boxWords K A).filter (fun w => ∃ j ≤ K, lam ≤ chronMult w j),
          τ w ∈ Finset.Icc 1 K := by
        intro w hw
        have hex := (Finset.mem_filter.mp hw).2
        have hτ_eq : τ w = Nat.find hex := dite_eq_left hex
        have hsp := Nat.find_spec hex
        have hne0 : Nat.find hex ≠ 0 := by
          intro h0; rw [h0, chronMult_zero] at hsp; linarith
        rw [hτ_eq, Finset.mem_Icc]; omega
      rw [← Finset.sum_fiberwise_of_maps_to (g := τ) (t := Finset.Icc 1 K) hτ_mem]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
      have hmap_u : ∀ w ∈ ((boxWords K A).filter (fun w => ∃ i ≤ K, lam ≤ chronMult w i)).filter (fun w => τ w = j),
          chronSuffix w j hjK ∈ minHit j := by
        intro w hw
        have ⟨hwF, hτj⟩ := Finset.mem_filter.mp hw
        have ⟨hwB, hex⟩ := Finset.mem_filter.mp hwF
        have hfind : Nat.find hex = j := by rw [← hτj]; dsimp [τ]; exact (dite_eq_left hex).symm
        have hspec := Nat.find_spec hex
        rw [hfind] at hspec
        refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
        · simp only [boxWords, Fintype.mem_piFinset, Finset.mem_range] at hwB ⊢
          intro r; exact hwB ⟨r.val + (K - j), by omega⟩
        · rw [chronMult_chronSuffix w hjK le_rfl]; exact hspec.2
        · intro i hi
          rw [chronMult_chronSuffix w hjK hi.le]
          by_contra hge; push Not at hge
          have hlt := Nat.find_min hex (show i < Nat.find hex by omega)
          exact hlt ⟨by omega, hge⟩
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun w => chronSuffix w j hjK) (t := minHit j) hmap_u]
      refine Finset.sum_le_sum fun u hu => ?_
      -- Fiber of `w ∈ boxWords K A` with `chronSuffix w j hjK = u` injects into `boxWords (K - j) A`!
      set fibU := (((boxWords K A).filter (fun w => ∃ i ≤ K, lam ≤ chronMult w i)).filter (fun w => τ w = j)).filter
        (fun w => chronSuffix w j hjK = u)
      have hfib_le : ∑ w ∈ fibU, qWeight w ≤ qWeight u * ∑ v ∈ boxWords (K - j) A, qWeight v := by
        rw [Finset.mul_sum]
        let toPref : (Fin K → ℕ) → (Fin (K - j) → ℕ) := fun w r => w ⟨r.val, by omega⟩
        have hinj : Set.InjOn toPref (fibU : Set (Fin K → ℕ)) := by
          intro w₁ hw1 w₂ hw2 hEq
          have hu1 := (Finset.mem_filter.mp hw1).2
          have hu2 := (Finset.mem_filter.mp hw2).2
          ext r
          by_cases hr : r.val < K - j
          · exact congrFun hEq ⟨r.val, hr⟩
          · have h1 := congrFun hu1 ⟨r.val - (K - j), by omega⟩
            have h2 := congrFun hu2 ⟨r.val - (K - j), by omega⟩
            dsimp only [chronSuffix] at h1 h2
            have hidx : (⟨r.val - (K - j) + (K - j), by omega⟩ : Fin K) = r := by ext; dsimp; omega
            rw [hidx] at h1 h2; exact h1.trans h2.symm
        have hmaps : Set.MapsTo toPref (fibU : Set (Fin K → ℕ)) (boxWords (K - j) A : Set (Fin (K - j) → ℕ)) := by
          intro w hw
          have hwB := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1).1
          simp only [Finset.mem_coe, boxWords, Fintype.mem_piFinset, Finset.mem_range] at hwB ⊢
          intro r; exact hwB ⟨r.val, by omega⟩
        have hq_eq : ∀ w ∈ fibU, qWeight w = qWeight u * qWeight (toPref w) := by
          intro w hw
          have hu_eq : chronSuffix w j hjK = u := (Finset.mem_filter.mp hw).2
          have hS_split : wordSum0 w = wordSum0 u + wordSum0 (toPref w) := by
            rw [← hu_eq]; unfold wordSum0 chronSuffix toPref
            have heq_sum : ∑ i : Fin K, (w i + 1) =
                (∑ i : Fin (K - j), (w ⟨i.val, by omega⟩ + 1)) +
                (∑ i : Fin j, (w ⟨i.val + (K - j), by omega⟩ + 1)) := by
              have hadd : (K - j) + j = K := Nat.sub_add_cancel hjK
              have h1 := Fin.sum_univ_add (a := K - j) (b := j)
                (fun x : Fin ((K - j) + j) => w (Fin.cast hadd x) + 1)
              have h2 : ∑ x : Fin ((K - j) + j), (w (Fin.cast hadd x) + 1) = ∑ i : Fin K, (w i + 1) :=
                Fintype.sum_equiv (finCongr hadd) _ _ (fun _ => rfl)
              rw [← h2, h1]
              refine congrArg₂ (· + ·) ?_ ?_
              · refine Finset.sum_congr rfl fun r _ => ?_; congr 1
              · refine Finset.sum_congr rfl fun r _ => ?_
                congr 1; exact congrArg w (Fin.ext (by simp [Fin.natAdd, Nat.add_comm]))
            rw [heq_sum, add_comm]
          unfold qWeight
          have h3K : (3 : ℝ) ^ K = (3 : ℝ) ^ j * (3 : ℝ) ^ (K - j) := by
            rw [← pow_add, Nat.add_sub_cancel' hjK]
          rw [hS_split, pow_add, h3K]
          ring
        calc ∑ w ∈ fibU, qWeight w
            = ∑ w ∈ fibU, qWeight u * qWeight (toPref w) := Finset.sum_congr rfl hq_eq
          _ = ∑ v ∈ fibU.image toPref, qWeight u * qWeight v :=
              (Finset.sum_image (f := fun v => qWeight u * qWeight v) hinj).symm
          _ ≤ ∑ v ∈ boxWords (K - j) A, qWeight u * qWeight v :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun w hw => hmaps hw)
                fun _ _ _ => by unfold qWeight; positivity
      rw [sum_boxWords_qWeight] at hfib_le
      have hZ_le1 : Z ^ (K - j) ≤ 1 :=
        pow_le_one₀ hZ_pos.le (by dsimp [Z]; linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ A by positivity])
      exact hfib_le.trans (mul_le_of_le_one_right (by unfold qWeight; positivity) hZ_le1)
    -- Step 3: Overshoot bound: for every `u ∈ minHit j`, `((2:ℝ)^(wordSum0 u + 1))⁻¹ ≥ (1 / C) * qWeight u`!
    have hcyl_weight : ∀ j ∈ Finset.Icc 1 K, ∀ u ∈ minHit j,
        (1 / C) * qWeight u ≤ ((2 : ℝ) ^ (wordSum0 u + 1))⁻¹ := by
      intro j hj u hu
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have ⟨_, hu_ge, hu_lt⟩ := Finset.mem_filter.mp hu
      have hprev := hu_lt (j - 1) (by omega)
      have hstep : chronMult u j ≤ (3 / 2 : ℝ) * chronMult u (j - 1) := by
        unfold chronMult
        have h3j : (3 : ℝ) ^ j = (3 : ℝ) ^ (j - 1) * 3 := by rw [← pow_succ, Nat.sub_add_cancel hj1]
        rw [chronSum_last_step hj1 u, pow_add, h3j]
        have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ (u ⟨0, by omega⟩ + 1) := by
          exact_mod_cast (show 2 ≤ 2 ^ (u ⟨0, by omega⟩ + 1) from
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (u ⟨0, by omega⟩ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
        have hden : (2 : ℝ) ^ chronSum u (j - 1) * 2 ≤
            (2 : ℝ) ^ chronSum u (j - 1) * (2 : ℝ) ^ (u ⟨0, by omega⟩ + 1) :=
          mul_le_mul_of_nonneg_left h2ge (by positivity)
        calc (3 : ℝ) ^ (j - 1) * 3 / ((2 : ℝ) ^ chronSum u (j - 1) * (2 : ℝ) ^ (u ⟨0, by omega⟩ + 1))
            ≤ (3 : ℝ) ^ (j - 1) * 3 / ((2 : ℝ) ^ chronSum u (j - 1) * 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = (3 / 2 : ℝ) * ((3 : ℝ) ^ (j - 1) / (2 : ℝ) ^ chronSum u (j - 1)) := by ring
      have hcm_lt : chronMult u j ≤ C / 2 := by dsimp [lam] at hprev; linarith
      have hq_eq : qWeight u = chronMult u j * ((2 : ℝ) ^ wordSum0 u)⁻¹ := by
        unfold qWeight chronMult; rw [chronSum_self]
        have h4 : (4 : ℝ) ^ wordSum0 u = (2 : ℝ) ^ wordSum0 u * (2 : ℝ) ^ wordSum0 u := by
          rw [← mul_pow]; norm_num
        rw [h4, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
      rw [hq_eq, pow_succ, mul_inv]
      have hle : (1 / C) * (chronMult u j * ((2 : ℝ) ^ wordSum0 u)⁻¹) ≤
          (1 / C) * ((C / 2) * ((2 : ℝ) ^ wordSum0 u)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcm_lt (by positivity)) (by positivity)
      calc _ ≤ (1 / C) * ((C / 2) * ((2 : ℝ) ^ wordSum0 u)⁻¹) := hle
        _ = ((2 : ℝ) ^ wordSum0 u)⁻¹ * 2⁻¹ := by field_simp [(by linarith : C ≠ 0)]
    have htotal_dens : (1 - δ') / C ≤
        ∑ j ∈ Finset.Icc 1 K, ∑ u ∈ minHit j, ((2 : ℝ) ^ (wordSum0 u + 1))⁻¹ := by
      have h1 : (1 - δ') / C ≤ (1 / C) * ∑ j ∈ Finset.Icc 1 K, ∑ u ∈ minHit j, qWeight u := by
        rw [div_eq_mul_inv, mul_comm, ← one_div]
        exact mul_le_mul_of_nonneg_left (hhit_qWeight.trans hpart_le) (by positivity)
      refine h1.trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun u hu => hcyl_weight j hj u hu
    -- Step 4: Count disjoint cylinders in `Finset.Icc 1 N`!
    set numCyl : ℕ := ∑ j ∈ Finset.Icc 1 K, (minHit j).card
    set N₀ : ℕ := max 1 (Nat.ceil (4 * (numCyl : ℝ) / ε) + 1)
    refine ⟨N₀, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    let cyl : (j : ℕ) → (Fin j → ℕ) → Finset ℕ := fun j u =>
      (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ syrWord j n = u)
    let bigSet : Finset ℕ := (Finset.Icc 1 K).biUnion (fun j => (minHit j).biUnion (fun u => cyl j u))
    have hbig_sub : bigSet ⊆ (Finset.Icc 1 N).filter (fun n : ℕ => ∃ t : ℕ, C * (n : ℝ) < (Collatz.iter t n : ℝ)) := by
      intro n hn
      rcases Finset.mem_biUnion.mp hn with ⟨j, hj, hnu⟩
      rcases Finset.mem_biUnion.mp hnu with ⟨u, hu, hn_cyl⟩
      simp only [cyl, Finset.mem_filter] at hn_cyl
      rcases hn_cyl with ⟨hn_Icc, hn_odd, hnw⟩
      refine Finset.mem_filter.mpr ⟨hn_Icc, j + (syrPath j n).sum + 1, ?_⟩
      rw [collatz_iter_add_w260, ← syrIter_eq_iter j n hn_odd]
      have hodd_j := syrIter_odd j n hn_odd
      simp only [Collatz.iter, Collatz.step, ite_eq_right (by omega : ¬ syrIter j n % 2 = 0)]
      have haff := syrAffine_syrWord j n hn_odd
      rw [hnw] at haff
      have hcm_ge := (Finset.mem_filter.mp hu).2.1
      have hsyr_ge : lam * (n : ℝ) ≤ (syrIter j n : ℝ) := by
        have h1 : (3 : ℝ) ^ j * (n : ℝ) ≤ (2 : ℝ) ^ wordSum0 u * (syrIter j n : ℝ) := by
          have : 3 ^ j * n ≤ 2 ^ wordSum0 u * syrIter j n := by omega
          exact_mod_cast this
        have h2 : chronMult u j * (n : ℝ) ≤ (syrIter j n : ℝ) := by
          unfold chronMult; rw [chronSum_self, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          linarith
        exact le_trans (mul_le_mul_of_nonneg_right hcm_ge (Nat.cast_nonneg n)) h2
      push_cast; dsimp [lam] at hsyr_ge; linarith
    have hdisj_j : Set.PairwiseDisjoint (Finset.Icc 1 K : Set ℕ) (fun j => (minHit j).biUnion (fun u => cyl j u)) := by
      intro j₁ hj1 j₂ hj2 hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      rcases Finset.mem_biUnion.mp hn1 with ⟨u₁, hu1, hc1⟩
      rcases Finset.mem_biUnion.mp hn2 with ⟨u₂, hu2, hc2⟩
      have hw1 := (Finset.mem_filter.mp hc1).2.2
      have hw2 := (Finset.mem_filter.mp hc2).2.2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have huf : chronSuffix u₂ j₁ hlt.le = u₁ := by rw [← hw2, ← hw1]; exact (syrWord_chronSuffix_eq j₁ j₂ n hlt.le).symm
        have hcm1 := (Finset.mem_filter.mp hu1).2.1
        have hcm2 := (Finset.mem_filter.mp hu2).2.2 j₁ hlt
        rw [← chronMult_chronSuffix u₂ hlt.le le_rfl, huf] at hcm2; linarith
      · have huf : chronSuffix u₁ j₂ hgt.le = u₂ := by rw [← hw1, ← hw2]; exact (syrWord_chronSuffix_eq j₂ j₁ n hgt.le).symm
        have hcm2 := (Finset.mem_filter.mp hu2).2.1
        have hcm1 := (Finset.mem_filter.mp hu1).2.2 j₂ hgt
        rw [← chronMult_chronSuffix u₁ hgt.le le_rfl, huf] at hcm1; linarith
    have hdisj_u : ∀ j ∈ Finset.Icc 1 K, Set.PairwiseDisjoint (minHit j : Set (Fin j → ℕ)) (fun u => cyl j u) := by
      intro j _ u₁ _ u₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro n hc1 hc2
      exact hne ((Finset.mem_filter.mp hc1).2.2.symm.trans (Finset.mem_filter.mp hc2).2.2)
    have hbig_card : bigSet.card = ∑ j ∈ Finset.Icc 1 K, ∑ u ∈ minHit j, (cyl j u).card := by
      dsimp only [bigSet]
      rw [Finset.card_biUnion hdisj_j]
      refine Finset.sum_congr rfl fun j hj => Finset.card_biUnion (hdisj_u j hj)
    have hcyl_card : ∀ j u, (N : ℝ) * ((2 : ℝ) ^ (wordSum0 u + 1))⁻¹ - 2 ≤ ((cyl j u).card : ℝ) := by
      intro j u
      set M : ℕ := 2 ^ (wordSum0 u + 1)
      have hM_pos : 0 < M := by positivity
      set r₀ : ℕ := syrResidueMod2 j u
      have hr₀_odd : r₀ % 2 = 1 := syrResidueMod2_odd j u
      have hr₀_lt : r₀ < M := syrResidueMod2_lt j u
      have hinj : (Finset.range (N / M - 1)).card ≤ (cyl j u).card := by
        refine Finset.card_le_card_of_injOn (fun t => r₀ + t * M) ?_ ?_
        · intro t ht
          have ht_lt : t < N / M - 1 := Finset.mem_range.mp ht
          have hNM_ge : 2 ≤ N / M := by omega
          have hle_N : r₀ + t * M ≤ N := by
            have h1 : (t + 1) * M ≤ (N / M) * M := Nat.mul_le_mul_right M (by omega)
            have h2 : (N / M) * M ≤ N := Nat.div_mul_le_self N M
            nlinarith
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
          dsimp only
          refine ⟨⟨by omega, hle_N⟩, (odd_and_syrWord_eq_iff j u (r₀ + t * M)).mpr ?_⟩
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₀_lt]
        · intro t₁ _ t₂ _ h
          dsimp only at h
          have : t₁ * M = t₂ * M := by omega
          exact Nat.eq_of_mul_eq_mul_right hM_pos this
      rw [Finset.card_range] at hinj
      have hdiv_ge : (N : ℝ) / (M : ℝ) - 1 ≤ ((N / M : ℕ) : ℝ) := by
        have h1 : N < (N / M + 1) * M := by
          have hda := Nat.div_add_mod N M; have hml := Nat.mod_lt N hM_pos
          rw [add_mul, one_mul, mul_comm (N / M)]; omega
        have h2 : (N : ℝ) ≤ (((N / M : ℕ) : ℝ) + 1) * (M : ℝ) := by
          have : (N : ℝ) < (((N / M : ℕ) : ℝ) + 1) * (M : ℝ) := by exact_mod_cast h1
          linarith
        rw [sub_le_iff_le_add, div_le_iff₀ (by exact_mod_cast hM_pos)]; linarith
      have hsub1 : ((N / M : ℕ) : ℝ) - 1 ≤ ((N / M - 1 : ℕ) : ℝ) := by
        by_cases h0 : N / M = 0
        · rw [h0]; simp
        · rw [Nat.cast_sub (Nat.pos_of_ne_zero h0)]; simp
      have hcard_r : ((N / M - 1 : ℕ) : ℝ) ≤ ((cyl j u).card : ℝ) := by exact_mod_cast hinj
      have hMR : (M : ℝ) = (2 : ℝ) ^ (wordSum0 u + 1) := by dsimp [M]; push_cast; rfl
      rw [← hMR, ← div_eq_mul_inv]; linarith
    have hsum_cyl : (N : ℝ) * ((1 - δ') / C) - 2 * (numCyl : ℝ) ≤ (bigSet.card : ℝ) := by
      rw [hbig_card]; push_cast
      have h1 : ∑ j ∈ Finset.Icc 1 K, ∑ u ∈ minHit j, ((N : ℝ) * ((2 : ℝ) ^ (wordSum0 u + 1))⁻¹ - 2) ≤
          ∑ j ∈ Finset.Icc 1 K, ∑ u ∈ minHit j, ((cyl j u).card : ℝ) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun u _ => hcyl_card j u
      have hrew : ∑ j ∈ Finset.Icc 1 K, ∑ u ∈ minHit j, ((N : ℝ) * ((2 : ℝ) ^ (wordSum0 u + 1))⁻¹ - 2) =
          (N : ℝ) * (∑ j ∈ Finset.Icc 1 K, ∑ u ∈ minHit j, ((2 : ℝ) ^ (wordSum0 u + 1))⁻¹) - 2 * (numCyl : ℝ) := by
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        dsimp only [numCyl]; push_cast; rw [Finset.mul_sum, ← Finset.sum_mul]; ring
      rw [hrew] at h1
      have h2 := mul_le_mul_of_nonneg_left htotal_dens hNpos.le
      linarith
    have hnum_err : 2 * (numCyl : ℝ) / (N : ℝ) ≤ ε / 2 := by
      have h1 : 4 * (numCyl : ℝ) / ε < (N : ℝ) := by
        have hle : 4 * (numCyl : ℝ) / ε ≤ (Nat.ceil (4 * (numCyl : ℝ) / ε) : ℝ) := Nat.le_ceil _
        have hN_ge : ((Nat.ceil (4 * (numCyl : ℝ) / ε) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (le_max_right 1 _).trans hN
        push_cast at hN_ge; linarith
      rw [div_le_iff₀ hNpos]
      have := (div_lt_iff₀ hε).mp h1; linarith
    have hcard_ge : (bigSet.card : ℝ) ≤
        (((Finset.Icc 1 N).filter (fun n : ℕ => ∃ t : ℕ, C * (n : ℝ) < (Collatz.iter t n : ℝ))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hbig_sub
    have hdiv_ge : (1 - δ') / C - 2 * (numCyl : ℝ) / (N : ℝ) ≤
        (((Finset.Icc 1 N).filter (fun n : ℕ => ∃ t : ℕ, C * (n : ℝ) < (Collatz.iter t n : ℝ))).card : ℝ) / (N : ℝ) := by
      calc (1 - δ') / C - 2 * (numCyl : ℝ) / (N : ℝ)
          = ((N : ℝ) * ((1 - δ') / C) - 2 * (numCyl : ℝ)) / (N : ℝ) := by field_simp [hNpos.ne']
        _ ≤ (bigSet.card : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hsum_cyl hNpos.le
        _ ≤ _ := div_le_div_of_nonneg_right hcard_ge hNpos.le
    have hδC : δ' / C ≤ ε / 2 := by
      have : δ' ≤ ε * C / 2 := min_le_right _ _
      rw [div_le_iff₀ (by linarith)]; linarith
    have h1C : 1 / (2 * C) ≤ 1 / C := one_div_le_one_div_of_le (by linarith) (by linarith)
    rw [sub_div] at hdiv_ge
    linarith

end Pillar1SimultaneousPeakGlideAndPareto1

/-! ============================================================================================
## PILLAR 2 — ALL-`δ` AFFINE-STURMIAN CYCLE EXCLUSION, NON-COPRIME `r = 2` KILL,
## AND UNIVERSAL ALL-`r` CONTINUED-FRACTION CONVERGENT GAP
============================================================================================ -/

section Pillar2AllDeltaAndAllRCycles

open Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN
open Collatz.Wave269
open Collatz.Theory.RhinWuTwoLogAndHermitePade

/-! ### High-Precision Logarithm Brackets (`log 2`, `log 3`, `log 5`, `log 10`) -/

private lemma log_one_add_div_one_sub_bounds_w270 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (N : ℕ) :
    (∑ k ∈ Finset.range N, 2 * t ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) < Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) <
      (∑ k ∈ Finset.range N, 2 * t ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) +
        2 * t ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - t ^ 2)) := by
  let S : ℝ → ℝ := fun u => ∑ k ∈ Finset.range N, 2 * u ^ (2 * k + 1) / (2 * (k : ℝ) + 1)
  let f : ℝ → ℝ := fun u => Real.log ((1 + u) / (1 - u)) - S u
  have hS_deriv : ∀ u : ℝ, HasDerivAt S (∑ k ∈ Finset.range N, 2 * u ^ (2 * k)) u := by
    intro u
    have hterm : ∀ k ∈ Finset.range N,
        HasDerivAt (fun s : ℝ => 2 * s ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) (2 * u ^ (2 * k)) u := by
      intro k _
      have h1 : HasDerivAt (fun s : ℝ => s ^ (2 * k + 1)) (((2 * k + 1 : ℕ) : ℝ) * u ^ (2 * k)) u := by
        simpa using hasDerivAt_pow (2 * k + 1) u
      have h2 := (h1.const_mul 2).div_const (2 * (k : ℝ) + 1)
      convert h2 using 1
      have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp [hne]
    simpa [S] using HasDerivAt.fun_sum hterm
  have hf_deriv : ∀ u ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt f (2 * u ^ (2 * N) / (1 - u ^ 2)) u := by
    intro u hu
    have hu1 : 0 < 1 - u := by linarith [hu.2]
    have hu2 : 0 < 1 + u := by linarith [hu.1]
    have hlog : HasDerivAt (fun s => Real.log ((1 + s) / (1 - s))) (2 / (1 - u ^ 2)) u := by
      have ha : HasDerivAt (fun s : ℝ => (1 : ℝ) + s) 1 u := (hasDerivAt_id u).const_add 1
      have hb : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (-1) u := by
        have h' : HasDerivAt (fun s : ℝ => (1 : ℝ) + (-1 : ℝ) * s) (-1) u := by
          simpa [mul_one] using ((hasDerivAt_id u).const_mul (-1 : ℝ)).const_add 1
        convert h' using 1; ext s; ring
      have hdiv := ha.div hb hu1.ne'
      have hq : HasDerivAt (fun s => Real.log ((1 + s) / (1 - s)))
          ((1 * (1 - u) - (1 + u) * (-1)) / (1 - u) ^ 2 / ((1 + u) / (1 - u))) u :=
        hdiv.log (div_pos hu2 hu1).ne'
      convert hq using 1
      have hne : 1 - u ^ 2 ≠ 0 := by nlinarith
      field_simp [hu1.ne', hu2.ne', hne]; ring
    have hsub := hlog.sub (hS_deriv u)
    convert hsub using 1
    have hgeom : (∑ k ∈ Finset.range N, (u ^ 2) ^ k) * (1 - u ^ 2) = 1 - (u ^ 2) ^ N := by
      have := geom_sum_mul_neg (u ^ 2) N
      linarith
    have hne : 1 - u ^ 2 ≠ 0 := by nlinarith
    have hsum_eq : ∑ k ∈ Finset.range N, 2 * u ^ (2 * k) = 2 * ∑ k ∈ Finset.range N, (u ^ 2) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [pow_mul]
    rw [hsum_eq, div_eq_iff hne, sub_mul, div_mul_cancel₀ _ hne, mul_assoc, hgeom, ← pow_mul]
    ring
  have hf0 : f 0 = 0 := by dsimp [f, S]; simp
  have hlo : 0 < f t := by
    have hmono : StrictMonoOn f (Set.Icc 0 t) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 t)
      · exact fun u hu => (hf_deriv u hu).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu_mem : u ∈ Set.Icc (0 : ℝ) t := ⟨hu.1.le, hu.2.le⟩
        rw [(hf_deriv u hu_mem).deriv]
        have hu1 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have hup : 0 < u ^ (2 * N) := pow_pos hu.1 _
        positivity
    rw [← hf0]
    exact hmono ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0
  have hhi : f t < 2 * t ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - t ^ 2)) := by
    let g : ℝ → ℝ := fun u => 2 * u ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - t ^ 2)) - f u
    have hg0 : g 0 = 0 := by dsimp [g]; rw [hf0]; simp
    have hg_deriv : ∀ u ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt g (2 * u ^ (2 * N) / (1 - t ^ 2) - 2 * u ^ (2 * N) / (1 - u ^ 2)) u := by
      intro u hu
      have h1 : HasDerivAt (fun s : ℝ => s ^ (2 * N + 1)) (((2 * N + 1 : ℕ) : ℝ) * u ^ (2 * N)) u := by
        simpa using hasDerivAt_pow (2 * N + 1) u
      have h2 := (h1.const_mul 2).div_const ((2 * (N : ℝ) + 1) * (1 - t ^ 2))
      have h2' : HasDerivAt (fun s : ℝ => 2 * s ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - t ^ 2)))
          (2 * u ^ (2 * N) / (1 - t ^ 2)) u := by
        convert h2 using 1
        have hne1 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
        have hne2 : 1 - t ^ 2 ≠ 0 := by nlinarith
        push_cast; field_simp [hne1, hne2]
      exact h2'.sub (hf_deriv u hu)
    have hmono : StrictMonoOn g (Set.Icc 0 t) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 t)
      · exact fun u hu => (hg_deriv u hu).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu_mem : u ∈ Set.Icc (0 : ℝ) t := ⟨hu.1.le, hu.2.le⟩
        rw [(hg_deriv u hu_mem).deriv]
        have h1t : 0 < 1 - t ^ 2 := by nlinarith
        have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have hlt : 1 - t ^ 2 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have hup : 0 < 2 * u ^ (2 * N) := by have := pow_pos hu.1 (2 * N); positivity
        exact sub_pos.mpr (div_lt_div_of_pos_left hup h1t hlt)
    have hgt : g 0 < g t := hmono ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0
    rw [hg0] at hgt
    dsimp [g] at hgt; linarith
  dsimp [f, S] at hlo hhi
  exact ⟨by linarith, by linarith⟩

private def logSeriesQ_w270 (t : ℚ) : ℕ → ℚ
  | 0 => 0
  | k + 1 => logSeriesQ_w270 t k + 2 * t ^ (2 * k + 1) / (2 * (k : ℚ) + 1)

private lemma logSeriesQ_cast_w270 (t : ℚ) (N : ℕ) :
    (logSeriesQ_w270 t N : ℝ) = ∑ k ∈ Finset.range N, 2 * (t : ℝ) ^ (2 * k + 1) / (2 * (k : ℝ) + 1) := by
  induction N with
  | zero => simp [logSeriesQ_w270]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [logSeriesQ_w270]
    push_cast; rfl

private theorem check_log_series_Q_w270 :
    (6931471805 / 10000000000 : ℚ) ≤ logSeriesQ_w270 (1 / 3) 12 ∧
    logSeriesQ_w270 (1 / 3) 12 + 2 * (1 / 3 : ℚ) ^ 25 / (25 * (1 - (1 / 3 : ℚ) ^ 2)) ≤
      (6931471806 / 10000000000 : ℚ) ∧
    (4054651081 / 10000000000 : ℚ) ≤ logSeriesQ_w270 (1 / 5) 9 ∧
    logSeriesQ_w270 (1 / 5) 9 + 2 * (1 / 5 : ℚ) ^ 19 / (19 * (1 - (1 / 5 : ℚ) ^ 2)) ≤
      (4054651082 / 10000000000 : ℚ) ∧
    logSeriesQ_w270 (1 / 4) 8 + 2 * (1 / 4 : ℚ) ^ 17 / (17 * (1 - (1 / 4 : ℚ) ^ 2)) ≤
      (51082563 / 100000000 : ℚ) := by
  norm_num [logSeriesQ_w270]

private lemma log_hi_prec_w270 :
    ((6931471805 / 10000000000 : ℝ) < Real.log 2 ∧ Real.log 2 < (6931471806 / 10000000000 : ℝ)) ∧
    ((10986122886 / 10000000000 : ℝ) < Real.log 3 ∧ Real.log 3 < (10986122888 / 10000000000 : ℝ)) ∧
    Real.log 5 < (160943792 / 100000000 : ℝ) := by
  have h2 := log_one_add_div_one_sub_bounds_w270 (t := ((1 / 3 : ℚ) : ℝ)) (by norm_num) (by norm_num) 12
  have harg2 : ((1 + ((1 / 3 : ℚ) : ℝ)) / (1 - ((1 / 3 : ℚ) : ℝ))) = 2 := by norm_num
  rw [harg2, ← logSeriesQ_cast_w270] at h2
  have h2lo : (6931471805 / 10000000000 : ℝ) < Real.log 2 := by
    have hq := Rat.cast_le (K := ℝ).mpr check_log_series_Q_w270.1
    push_cast at hq; exact lt_of_le_of_lt hq h2.1
  have h2hi : Real.log 2 < (6931471806 / 10000000000 : ℝ) := by
    have hq := Rat.cast_le (K := ℝ).mpr check_log_series_Q_w270.2.1
    push_cast at hq h2
    have h25r : (2 : ℝ) * (12 : ℝ) + 1 = 25 := by norm_num
    rw [h25r] at h2
    exact lt_of_lt_of_le h2.2 hq
  have h32 := log_one_add_div_one_sub_bounds_w270 (t := ((1 / 5 : ℚ) : ℝ)) (by norm_num) (by norm_num) 9
  have harg32 : ((1 + ((1 / 5 : ℚ) : ℝ)) / (1 - ((1 / 5 : ℚ) : ℝ))) = 3 / 2 := by norm_num
  rw [harg32, Real.log_div (by norm_num) (by norm_num), ← logSeriesQ_cast_w270] at h32
  have h32lo : (4054651081 / 10000000000 : ℝ) < Real.log 3 - Real.log 2 := by
    have hq := Rat.cast_le (K := ℝ).mpr check_log_series_Q_w270.2.2.1
    push_cast at hq; exact lt_of_le_of_lt hq h32.1
  have h32hi : Real.log 3 - Real.log 2 < (4054651082 / 10000000000 : ℝ) := by
    have hq := Rat.cast_le (K := ℝ).mpr check_log_series_Q_w270.2.2.2.1
    push_cast at hq h32
    have h19r : (2 : ℝ) * (9 : ℝ) + 1 = 19 := by norm_num
    rw [h19r] at h32
    exact lt_of_lt_of_le h32.2 hq
  have h53 := log_one_add_div_one_sub_bounds_w270 (t := ((1 / 4 : ℚ) : ℝ)) (by norm_num) (by norm_num) 8
  have harg53 : ((1 + ((1 / 4 : ℚ) : ℝ)) / (1 - ((1 / 4 : ℚ) : ℝ))) = 5 / 3 := by norm_num
  rw [harg53, Real.log_div (by norm_num) (by norm_num), ← logSeriesQ_cast_w270] at h53
  have h53hi : Real.log 5 - Real.log 3 < (51082563 / 100000000 : ℝ) := by
    have hq := Rat.cast_le (K := ℝ).mpr check_log_series_Q_w270.2.2.2.2
    push_cast at hq h53
    have h17r : (2 : ℝ) * (8 : ℝ) + 1 = 17 := by norm_num
    rw [h17r] at h53
    exact lt_of_lt_of_le h53.2 hq
  refine ⟨⟨h2lo, h2hi⟩, ⟨by linarith, by linarith⟩, by linarith⟩

private lemma linear_form_lower_of_convergent_w270 (q p K S : ℕ) {eps : ℝ}
    (hne : K * p ≠ S * q)
    (heps : |(p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3| ≤ eps) :
    Real.log 2 - (K : ℝ) * eps ≤ (q : ℝ) * |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| := by
  have hint_ne : (K : ℤ) * (p : ℤ) - (S : ℤ) * (q : ℤ) ≠ 0 := by intro h0; apply hne; omega
  have hge1 : (1 : ℝ) ≤ |(K : ℝ) * (p : ℝ) - (S : ℝ) * (q : ℝ)| := by
    have h1 : (1 : ℕ) ≤ Int.natAbs ((K : ℤ) * (p : ℤ) - (S : ℤ) * (q : ℤ)) :=
      Int.natAbs_pos.mpr hint_ne
    have hcast : ((Int.natAbs ((K : ℤ) * (p : ℤ) - (S : ℤ) * (q : ℤ)) : ℕ) : ℝ) =
        |(K : ℝ) * (p : ℝ) - (S : ℝ) * (q : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; rfl
    rw [← hcast]; exact_mod_cast h1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hid : ((K : ℝ) * (p : ℝ) - (S : ℝ) * (q : ℝ)) * Real.log 2 =
      (K : ℝ) * ((p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3) -
        (q : ℝ) * ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) := by ring
  have htri : Real.log 2 ≤
      (K : ℝ) * |(p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3| +
        (q : ℝ) * |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| := by
    calc Real.log 2 ≤ |(K : ℝ) * (p : ℝ) - (S : ℝ) * (q : ℝ)| * Real.log 2 := by nlinarith
      _ = |((K : ℝ) * (p : ℝ) - (S : ℝ) * (q : ℝ)) * Real.log 2| := by
          rw [abs_mul, abs_of_pos hlog2]
      _ = |(K : ℝ) * ((p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3) -
            (q : ℝ) * ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3)| := by rw [hid]
      _ ≤ |(K : ℝ) * ((p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3)| +
            |(q : ℝ) * ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3)| := abs_sub _ _
      _ = (K : ℝ) * |(p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3| +
            (q : ℝ) * |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| := by
          simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) K),
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)]
  have hKeps : (K : ℝ) * |(p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3| ≤ (K : ℝ) * eps :=
    mul_le_mul_of_nonneg_left heps (Nat.cast_nonneg K)
  linarith

/-! ### Pillar 2, Theorems 3 & 4: All-`δ` Affine-Sturmian Cycle Exclusion (`3x + 1` & `3x - 1`) -/

private lemma prefSum_deltaAffineSturmWord (δ K S' c₀ : ℕ) (hK : 1 ≤ K) :
    prefSum (deltaAffineSturmWord δ K S' c₀) K = δ * S' + c₀ * K := by
  have hps : ∀ j ≤ K, prefSum (deltaAffineSturmWord δ K S' c₀) j =
      δ * ((j * S') / K) + c₀ * j := by
    intro j hj
    induction j with
    | zero => simp [prefSum]
    | succ t ih =>
      have hsucc : ∀ (w : Fin K → ℕ),
          prefSum w (t + 1) = prefSum w t + w ⟨t, by omega⟩ := by
        intro w; unfold prefSum
        have hflt : (Finset.univ.filter (fun j : Fin K => j.val < t + 1)) =
            insert ⟨t, by omega⟩ (Finset.univ.filter (fun j : Fin K => j.val < t)) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        rw [hflt, Finset.sum_insert (by simp)]; ring
      rw [hsucc, ih (by omega)]
      dsimp only [deltaAffineSturmWord, sturmWord, sturmPrefix]
      have hle : (t * S') / K ≤ ((t + 1) * S') / K := Nat.div_le_div_right (by nlinarith)
      zify [hle]; ring
  rw [hps K le_rfl, Nat.mul_div_cancel_left S' (by omega)]

/-- Universal lower bound `K + δ ≤ S` for every positive coprime `δ`-affine-Sturmian word (`K ≥ 2`). -/
private lemma delta_affine_S_ge_K_add_delta (δ K S' c₀ : ℕ)
    (_hδ : 1 ≤ δ) (hK : 2 ≤ K) (hcop : Nat.Coprime K S')
    (hpos_w : ∀ j : Fin K, 1 ≤ deltaAffineSturmWord δ K S' c₀ j) :
    K + δ ≤ prefSum (deltaAffineSturmWord δ K S' c₀) K := by
  rw [prefSum_deltaAffineSturmWord δ K S' c₀ (by omega)]
  have hw0 := hpos_w ⟨0, by omega⟩
  dsimp only [deltaAffineSturmWord, sturmWord, sturmPrefix] at hw0
  simp only [zero_add, one_mul, zero_mul, Nat.zero_div, Nat.sub_zero] at hw0
  have ha : 1 ≤ δ * (S' / K) + c₀ := hw0
  have hr_pos : 1 ≤ S' % K := by
    by_contra h0
    have hdvd : K ∣ S' := Nat.dvd_of_mod_eq_zero (by omega)
    have hgcd : K = Nat.gcd K S' := (Nat.gcd_eq_left hdvd).symm
    rw [Nat.coprime_iff_gcd_eq_one] at hcop; omega
  have hdiv := Nat.div_add_mod S' K
  have hS : δ * S' + c₀ * K = (δ * (S' / K) + c₀) * K + δ * (S' % K) := by
    calc δ * S' + c₀ * K = δ * (K * (S' / K) + S' % K) + c₀ * K := by rw [hdiv]
      _ = (δ * (S' / K) + c₀) * K + δ * (S' % K) := by ring
  rw [hS]
  nlinarith

/-- Core two-log wall killing ALL `K ≥ 15` whenever `|S log 2 - K log 3| < (4 / 3) / 2^K`. -/
private lemma all_delta_K_le_14_of_two_log_wall (K S : ℕ) (hK : 2 ≤ K)
    (hwall : |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| < (4 / 3 : ℝ) / (2 : ℝ) ^ K) :
    K ≤ 14 := by
  obtain ⟨⟨hl2_lo, hl2_hi⟩, ⟨hl3_lo, hl3_hi⟩, hl5_hi⟩ := log_hi_prec_w270
  have hlt672 : K < 672 := by
    by_contra hge
    have hK672 : 672 ≤ K := by omega
    have hrhin := two_log_power_bound_fortysix_fifths S K (by omega)
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have h10_pos : (0 : ℝ) < (10 : ℝ) ^ (176 : ℕ) :=
      (fun n : ℕ => pow_pos (show (0 : ℝ) < 10 by norm_num) n) 176
    have hKp_pos : (0 : ℝ) < (K : ℝ) ^ (46 / 5 : ℝ) := Real.rpow_pos_of_pos hK_pos _
    have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := pow_pos (show (0 : ℝ) < 2 by norm_num) K
    have h2K_lt : (2 : ℝ) ^ K < (4 / 3 : ℝ) * (10 : ℝ) ^ 176 * (K : ℝ) ^ (46 / 5 : ℝ) := by
      have h1 : 1 / ((10 : ℝ) ^ 176 * (K : ℝ) ^ (46 / 5 : ℝ)) < (4 / 3 : ℝ) / (2 : ℝ) ^ K :=
        lt_of_le_of_lt hrhin hwall
      have hden1 : 0 < (10 : ℝ) ^ 176 * (K : ℝ) ^ (46 / 5 : ℝ) := mul_pos h10_pos hKp_pos
      rw [div_lt_div_iff₀ hden1 h2K_pos] at h1
      linarith
    have hlog_ineq : (K : ℝ) * Real.log 2 <
        Real.log (4 / 3 : ℝ) + 176 * Real.log 10 + (46 / 5 : ℝ) * Real.log (K : ℝ) := by
      have h := Real.log_lt_log h2K_pos h2K_lt
      rw [Real.log_pow, Real.log_mul (mul_pos (by norm_num) h10_pos).ne' hKp_pos.ne',
        Real.log_mul (by norm_num) h10_pos.ne', Real.log_pow, Real.log_rpow hK_pos] at h
      push_cast at h; exact h
    have hlog10_hi : Real.log 10 < (230258511 / 100000000 : ℝ) := by
      have h10 : (10 : ℝ) = 2 * 5 := by norm_num
      rw [h10, Real.log_mul (by norm_num) (by norm_num)]; linarith
    have hlog43_hi : Real.log (4 / 3 : ℝ) < (287683 / 1000000 : ℝ) := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith
    have hlog672_hi : Real.log 672 < (65147128 / 10000000 : ℝ) := by
      have hlt675 : Real.log (672 : ℝ) < Real.log (675 : ℝ) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      have h675 : (675 : ℝ) = (3 : ℝ) ^ (3 : ℕ) * (5 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h675, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlt675
      push_cast at hlt675; linarith
    have hlogK_le : Real.log (K : ℝ) ≤ Real.log 672 + ((K : ℝ) - 672) / 672 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (K : ℝ) / 672 by positivity)
      rw [Real.log_div hK_pos.ne' (by norm_num)] at h
      linarith
    have hKR : (672 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK672
    nlinarith
  by_contra hge15
  have hK15 : 15 ≤ K := by omega
  have h2K_ge : (32768 : ℝ) ≤ (2 : ℝ) ^ K := by
    have : 32768 ≤ 2 ^ K := calc 32768 = 2 ^ 15 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK15
    exact_mod_cast this
  have hwall15 : |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| < (41 / 1000000 : ℝ) := by
    calc |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3|
        < (4 / 3 : ℝ) / (2 : ℝ) ^ K := hwall
      _ ≤ (4 / 3 : ℝ) / 32768 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2K_ge
      _ < 41 / 1000000 := by norm_num
  have hconv8_lo : (43 / 1000000 : ℝ) < (665 : ℝ) * Real.log 3 - (1054 : ℝ) * Real.log 2 := by linarith
  have hconv8_hi : |(1054 : ℝ) * Real.log 2 - (665 : ℝ) * Real.log 3| ≤ (44 / 1000000 : ℝ) := by
    rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
  by_cases hmult : K * 1054 = S * 665
  · have hcop8 : Nat.Coprime 665 1054 := by decide
    have hd : 665 ∣ K := hcop8.dvd_of_dvd_mul_right ⟨S, by linarith⟩
    rcases hd with ⟨t, ht⟩
    have ht1 : t = 1 := by omega
    have hK665 : K = 665 := by omega
    have hS1054 : S = 1054 := by nlinarith
    rw [hK665, hS1054] at hwall15
    push_cast at hwall15
    rw [abs_sub_comm, abs_of_pos (by linarith)] at hwall15
    linarith
  · have hdet := linear_form_lower_of_convergent_w270 665 1054 K S hmult hconv8_hi
    have hKR : (K : ℝ) ≤ 671 := by exact_mod_cast (show K ≤ 671 by omega)
    nlinarith

private theorem check_delta_small_plus_cases :
    ∀ K : Fin 15, ∀ S : Fin 30,
      2 ≤ K.val → 3 ^ K.val < 2 ^ S.val → ¬ (2 ^ K.val * (2 ^ S.val - 3 ^ K.val) < 2 ^ S.val) := by
  decide

private theorem check_delta_small_minus_cases :
    ∀ K : Fin 15, ∀ S : Fin 29,
      2 ≤ K.val → 2 ^ S.val < 3 ^ K.val → 2 ^ K.val * (3 ^ K.val - 2 ^ S.val) < 2 ^ S.val →
      K.val = 2 ∧ S.val = 3 := by
  decide

/-- **Pillar 2, Theorem 3 (`no_nontrivial_delta_affine_sturmian_collatz_cycle` — 2-Parameter Generalization of Steiner 1977!).**
Across ALL `K ≥ 2`, ALL `δ ≥ 1`, ALL `S' ≥ 1` with `Nat.Coprime K S'`, ALL `c₀ : ℕ` yielding a
positive word `w = deltaAffineSturmWord δ K S' c₀` (`∀ j, 1 ≤ w j`), and ALL rotations `r`:
if `3^K < 2^S` (`S = prefSum w K`), then `¬ ((2^S - 3^K) ∣ Q_carry 3 K (rotWord r w))` — ZERO `2^{71}` floor! -/
theorem no_nontrivial_delta_affine_sturmian_collatz_cycle
    (δ K S' c₀ r : ℕ) (hδ : 1 ≤ δ) (hK : 2 ≤ K) (hS' : 1 ≤ S')
    (hcop : Nat.Coprime K S')
    (hpos_w : ∀ j : Fin K, 1 ≤ deltaAffineSturmWord δ K S' c₀ j)
    (hpos : 3 ^ K < 2 ^ prefSum (deltaAffineSturmWord δ K S' c₀) K) :
    ¬ ((2 ^ prefSum (deltaAffineSturmWord δ K S' c₀) K - 3 ^ K) ∣
      Q_carry 3 K (rotWord r (deltaAffineSturmWord δ K S' c₀))) := by
  intro hdvd
  set w := deltaAffineSturmWord δ K S' c₀
  set S := prefSum w K
  have hS_eq : S = δ * S' + c₀ * K := prefSum_deltaAffineSturmWord δ K S' c₀ (by omega)
  have hS_ge : K + δ ≤ S := delta_affine_S_ge_K_add_delta δ K S' c₀ hδ hK hcop hpos_w
  have hgcd := delta_affine_sturmian_gcd_dvd 3 δ K S' c₀ r ⟨1, by norm_num⟩ (by norm_num)
    hδ (by omega) hS' hcop (by omega)
  dsimp only at hgcd
  push_cast at hgcd
  have habs : Int.natAbs ((2 : ℤ) ^ S - (3 : ℤ) ^ K) = 2 ^ S - 3 ^ K := by
    have : ((2 ^ S - 3 ^ K : ℕ) : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ K := by
      rw [Nat.cast_sub (le_of_lt hpos)]; push_cast; rfl
    rw [← this, Int.natAbs_natCast]
  rw [habs, Nat.gcd_eq_left hdvd] at hgcd
  have hD_le : 2 ^ S - 3 ^ K ≤ 2 ^ δ - 1 :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))) hgcd
  have hD_lt_2d : 2 ^ S - 3 ^ K < 2 ^ δ := by
    have : 1 ≤ 2 ^ δ := Nat.one_le_two_pow; omega
  have h2K_mul : 2 ^ K * (2 ^ S - 3 ^ K) < 2 ^ S := by
    calc 2 ^ K * (2 ^ S - 3 ^ K) < 2 ^ K * 2 ^ δ := Nat.mul_lt_mul_of_pos_left hD_lt_2d (by positivity)
      _ = 2 ^ (K + δ) := (pow_add 2 K δ).symm
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) hS_ge
  have hLam_pos : 0 < (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
    have h := Real.log_lt_log (by positivity) (by exact_mod_cast hpos : (3 : ℝ) ^ K < (2 : ℝ) ^ S)
    rw [Real.log_pow, Real.log_pow] at h; linarith
  have hwall : |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| < (4 / 3 : ℝ) / (2 : ℝ) ^ K := by
    rw [abs_of_pos hLam_pos]
    set t : ℝ := ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S
    have ht_lt : t < 1 / (2 : ℝ) ^ K := by
      dsimp only [t]
      rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
      exact_mod_cast h2K_mul
    have ht_le_quarter : t ≤ 1 / 4 := by
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ K := by
        have : 4 ≤ 2 ^ K := calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
        exact_mod_cast this
      exact le_of_lt (lt_of_lt_of_le ht_lt (one_div_le_one_div_of_le (by norm_num) h4))
    have h1mt_pos : 0 < 1 - t := by linarith
    have h1mt_eq : 1 - t = (3 : ℝ) ^ K / (2 : ℝ) ^ S := by
      dsimp only [t]; rw [Nat.cast_sub (le_of_lt hpos)]; push_cast
      field_simp [(by positivity : (2 : ℝ) ^ S ≠ 0)]; ring
    have hLam_eq : (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 = Real.log ((1 - t)⁻¹) := by
      rw [h1mt_eq, inv_div, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    rw [hLam_eq]
    have hlog_le : Real.log ((1 - t)⁻¹) ≤ t / (1 - t) := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mt_pos)
      have heq : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp [h1mt_pos.ne']; ring
      linarith
    calc Real.log ((1 - t)⁻¹) ≤ t / (1 - t) := hlog_le
      _ < (1 / (2 : ℝ) ^ K) / (3 / 4) := by
          have h1 : t / (1 - t) ≤ t / (3 / 4) :=
            div_le_div_of_nonneg_left (by dsimp [t]; positivity) (by norm_num) (by linarith)
          exact lt_of_le_of_lt h1 (div_lt_div_of_pos_right ht_lt (by norm_num))
      _ = (4 / 3 : ℝ) / (2 : ℝ) ^ K := by ring
  have hK14 : K ≤ 14 := all_delta_K_le_14_of_two_log_wall K S hK hwall
  have hS_lt30 : S < 30 := by
    have h2S_lt : 2 ^ S < 2 * 3 ^ K := by
      have h2K_ge4 : 4 ≤ 2 ^ K := calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
      have hmul : 2 ^ K * 2 ^ S - 2 ^ K * 3 ^ K < 2 ^ S := by
        rwa [← Nat.mul_sub_left_distrib]
      have hle : (2 ^ K - 1) * 2 ^ S < 2 ^ K * 3 ^ K := by
        have h1 : (2 ^ K - 1) * 2 ^ S + 2 ^ S = 2 ^ K * 2 ^ S := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
        omega
      have hhalf : 2 ^ K ≤ 2 * (2 ^ K - 1) := by omega
      have h2 : 2 ^ K * 2 ^ S ≤ 2 * ((2 ^ K - 1) * 2 ^ S) := by nlinarith
      have h3 : 2 ^ K * 2 ^ S < 2 ^ K * (2 * 3 ^ K) := by nlinarith
      exact Nat.lt_of_mul_lt_mul_left h3
    have h3K_le : 2 * 3 ^ K < 2 ^ 30 := by
      calc 2 * 3 ^ K ≤ 2 * 3 ^ 14 :=
            Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hK14)
        _ < 2 ^ 30 := by norm_num
    by_contra hge
    have : 2 ^ 30 ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact check_delta_small_plus_cases ⟨K, by omega⟩ ⟨S, hS_lt30⟩ hK hpos h2K_mul

/-- **Pillar 2, Theorem 4 (`no_nontrivial_delta_affine_sturmian_minus_cycle_except_5_7`).**
Across ALL `K ≥ 2`, ALL `δ ≥ 1`, ALL `S' ≥ 1` with `Nat.Coprime K S'`, ALL `c₀ : ℕ` yielding a
positive word `w = deltaAffineSturmWord δ K S' c₀` (`∀ j, 1 ≤ w j`), and ALL rotations `r`:
if `2^S < 3^K` (`S = prefSum w K`) and `(3^K - 2^S) ∣ Q_carry 3 K (rotWord r w)`,
then `K = 2 ∧ S = 3` (uniquely the `{5, 7}` cycle of `3x - 1`)! -/
theorem no_nontrivial_delta_affine_sturmian_minus_cycle_except_5_7
    (δ K S' c₀ r : ℕ) (hδ : 1 ≤ δ) (hK : 2 ≤ K) (hS' : 1 ≤ S')
    (hcop : Nat.Coprime K S')
    (hpos_w : ∀ j : Fin K, 1 ≤ deltaAffineSturmWord δ K S' c₀ j)
    (hneg : 2 ^ prefSum (deltaAffineSturmWord δ K S' c₀) K < 3 ^ K)
    (hdvd : (3 ^ K - 2 ^ prefSum (deltaAffineSturmWord δ K S' c₀) K) ∣
      Q_carry 3 K (rotWord r (deltaAffineSturmWord δ K S' c₀))) :
    K = 2 ∧ prefSum (deltaAffineSturmWord δ K S' c₀) K = 3 := by
  set w := deltaAffineSturmWord δ K S' c₀
  set S := prefSum w K
  have hS_eq : S = δ * S' + c₀ * K := prefSum_deltaAffineSturmWord δ K S' c₀ (by omega)
  have hS_ge : K + δ ≤ S := delta_affine_S_ge_K_add_delta δ K S' c₀ hδ hK hcop hpos_w
  have hgcd := delta_affine_sturmian_gcd_dvd 3 δ K S' c₀ r ⟨1, by norm_num⟩ (by norm_num)
    hδ (by omega) hS' hcop (by omega)
  dsimp only at hgcd
  push_cast at hgcd
  have habs : Int.natAbs ((2 : ℤ) ^ S - (3 : ℤ) ^ K) = 3 ^ K - 2 ^ S := by
    have : ((3 ^ K - 2 ^ S : ℕ) : ℤ) = -((2 : ℤ) ^ S - (3 : ℤ) ^ K) := by
      rw [Nat.cast_sub (le_of_lt hneg)]; push_cast; ring
    rw [← Int.natAbs_neg, ← this, Int.natAbs_natCast]
  rw [habs, Nat.gcd_eq_left hdvd] at hgcd
  have hD_le : 3 ^ K - 2 ^ S ≤ 2 ^ δ - 1 :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))) hgcd
  have hD_lt_2d : 3 ^ K - 2 ^ S < 2 ^ δ := by
    have : 1 ≤ 2 ^ δ := Nat.one_le_two_pow; omega
  have h2K_mul : 2 ^ K * (3 ^ K - 2 ^ S) < 2 ^ S := by
    calc 2 ^ K * (3 ^ K - 2 ^ S) < 2 ^ K * 2 ^ δ := Nat.mul_lt_mul_of_pos_left hD_lt_2d (by positivity)
      _ = 2 ^ (K + δ) := (pow_add 2 K δ).symm
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) hS_ge
  have hLam_pos : 0 < (K : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 := by
    have h := Real.log_lt_log (by positivity) (by exact_mod_cast hneg : (2 : ℝ) ^ S < (3 : ℝ) ^ K)
    rw [Real.log_pow, Real.log_pow] at h; linarith
  have hwall : |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| < (4 / 3 : ℝ) / (2 : ℝ) ^ K := by
    rw [abs_sub_comm, abs_of_pos hLam_pos]
    have hLam_eq : (K : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 = Real.log ((3 : ℝ) ^ K / (2 : ℝ) ^ S) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    rw [hLam_eq]
    have hlog_le : Real.log ((3 : ℝ) ^ K / (2 : ℝ) ^ S) ≤ ((3 ^ K - 2 ^ S : ℕ) : ℝ) / (2 : ℝ) ^ S := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (3 : ℝ) ^ K / (2 : ℝ) ^ S by positivity)
      have heq : (3 : ℝ) ^ K / (2 : ℝ) ^ S - 1 = ((3 ^ K - 2 ^ S : ℕ) : ℝ) / (2 : ℝ) ^ S := by
        rw [Nat.cast_sub (le_of_lt hneg)]; push_cast; field_simp [(by positivity : (2 : ℝ) ^ S ≠ 0)]
      linarith
    have hlt_inv : ((3 ^ K - 2 ^ S : ℕ) : ℝ) / (2 : ℝ) ^ S < 1 / (2 : ℝ) ^ K := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
      exact_mod_cast h2K_mul
    calc Real.log ((3 : ℝ) ^ K / (2 : ℝ) ^ S) < 1 / (2 : ℝ) ^ K := lt_of_le_of_lt hlog_le hlt_inv
      _ < (4 / 3 : ℝ) / (2 : ℝ) ^ K := div_lt_div_of_pos_right (by norm_num) (by positivity)
  have hK14 : K ≤ 14 := all_delta_K_le_14_of_two_log_wall K S hK hwall
  have hS_lt29 : S < 29 := by
    have h3K_lt : 3 ^ K < 2 ^ 29 := by
      calc 3 ^ K ≤ 3 ^ 14 := Nat.pow_le_pow_right (by norm_num) hK14
        _ < 2 ^ 29 := by norm_num
    by_contra hge
    have : 2 ^ 29 ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact check_delta_small_minus_cases ⟨K, by omega⟩ ⟨S, hS_lt29⟩ hK hneg h2K_mul

/-! ### Pillar 2, Theorem 5: 6-Line Zero-Baker Non-Coprime `r = 2` Kill -/

/-- Positive word `w₂ : Fin K → ℕ` obtained from `sturmWord K S` by perturbing two interior
prefix sums `1 ≤ m₁ < m₂ < K` by `σ₁, σ₂ ∈ {+1, -1}` (cyclic prefix-sum `L¹`-distance `r = 2`). -/
def IsR2SturmPerturb (K S : ℕ) (w₂ : Fin K → ℕ) (m₁ m₂ : ℕ) (σ₁ σ₂ : ℤ) : Prop :=
  1 ≤ m₁ ∧ m₁ < m₂ ∧ m₂ < K ∧
  (σ₁ = 1 ∨ σ₁ = -1) ∧ (σ₂ = 1 ∨ σ₂ = -1) ∧
  (∀ j : Fin K, 1 ≤ w₂ j) ∧
  prefSum w₂ K = S ∧
  (∀ j : ℕ, j ≤ K → j ≠ m₁ → j ≠ m₂ → prefSum w₂ j = prefSum (sturmWord K S) j) ∧
  (prefSum w₂ m₁ : ℤ) = (prefSum (sturmWord K S) m₁ : ℤ) + σ₁ ∧
  (prefSum w₂ m₂ : ℤ) = (prefSum (sturmWord K S) m₂ : ℤ) + σ₂

/-- A word `w : Fin K → ℕ` is primitive if no proper divisor shift fixes `w`. -/
def IsPrimitiveWord (K : ℕ) (w : Fin K → ℕ) : Prop :=
  ∀ p : ℕ, 0 < p → p < K → p ∣ K → rotWord p w ≠ w

private lemma prefSum_sturmWord_w270 (K S : ℕ) (_hK : 0 < K) (i : ℕ) (hi : i ≤ K) :
    prefSum (sturmWord K S) i = (i * S) / K := by
  induction i with
  | zero => simp [prefSum]
  | succ j ih =>
    have hsucc : prefSum (sturmWord K S) (j + 1) = prefSum (sturmWord K S) j + sturmWord K S ⟨j, by omega⟩ := by
      unfold prefSum
      have hflt : (Finset.univ.filter (fun x : Fin K => x.val < j + 1)) =
          insert ⟨j, by omega⟩ (Finset.univ.filter (fun x : Fin K => x.val < j)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hflt, Finset.sum_insert (by simp)]; ring
    rw [hsucc, ih (by omega)]
    dsimp only [sturmWord, sturmPrefix]
    have hle : (j * S) / K ≤ ((j + 1) * S) / K := Nat.div_le_div_right (by nlinarith)
    omega

private lemma coprime_diff_two_pow_three_pow_w270 (K S : ℕ) (hK : 1 ≤ K) (hS : 1 ≤ S) :
    Nat.Coprime (Int.natAbs ((2 : ℤ) ^ S - (3 : ℤ) ^ K)) 2 ∧
    Nat.Coprime (Int.natAbs ((2 : ℤ) ^ S - (3 : ℤ) ^ K)) 3 := by
  constructor
  · rw [Nat.coprime_two_right]
    have hodd_z : Odd ((2 : ℤ) ^ S - (3 : ℤ) ^ K) := by
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : S ≠ 0)
      have h3odd : Odd ((3 : ℤ) ^ K) := Odd.pow ⟨1, by norm_num⟩
      rcases h3odd with ⟨b, hb⟩
      exact ⟨(2 : ℤ) ^ s - b - 1, by rw [pow_succ]; linarith⟩
    rcases Int.natAbs_eq ((2 : ℤ) ^ S - (3 : ℤ) ^ K) with h | h <;>
    · rcases hodd_z with ⟨t, ht⟩
      have hm : ((Int.natAbs ((2 : ℤ) ^ S - (3 : ℤ) ^ K) : ℤ) % 2) = 1 := by omega
      exact Nat.odd_iff.mpr (by exact_mod_cast hm)
  · rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd (Int.natAbs ((2 : ℤ) ^ S - (3 : ℤ) ^ K)) 3
    have hd1 : (d : ℤ) ∣ (2 : ℤ) ^ S - (3 : ℤ) ^ K := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hd3 : d ∣ 3 := Nat.gcd_dvd_right _ _
    have hd3K : (d : ℤ) ∣ (3 : ℤ) ^ K := by exact_mod_cast dvd_pow hd3 (by omega)
    have hd2S : (d : ℤ) ∣ (2 : ℤ) ^ S := by
      have : (2 : ℤ) ^ S = ((2 : ℤ) ^ S - (3 : ℤ) ^ K) + (3 : ℤ) ^ K := by ring
      rw [this]; exact dvd_add hd1 hd3K
    have hd2Sn : d ∣ 2 ^ S := by exact_mod_cast hd2S
    have hcop23 : Nat.Coprime (2 ^ S) 3 := (by decide : Nat.Coprime 2 3).pow_left S
    exact Nat.dvd_one.mp (hcop23.gcd_eq_one ▸ Nat.dvd_gcd hd2Sn hd3)

private lemma cyclotomic_dvd_Q_carry_sturm_w270 (g K₀ S₀ : ℕ) (hg : 1 ≤ g) (hK₀ : 1 ≤ K₀) :
    (∑ a ∈ Finset.range g, (2 ^ S₀) ^ a * (3 ^ K₀) ^ (g - 1 - a)) ∣
      Q_carry 3 (g * K₀) (sturmWord (g * K₀) (g * S₀)) := by
  set K := g * K₀
  set S := g * S₀
  set Φ := ∑ a ∈ Finset.range g, (2 ^ S₀) ^ a * (3 ^ K₀) ^ (g - 1 - a)
  refine ⟨Q_carry 3 K₀ (sturmWord K₀ S₀), ?_⟩
  have hQ0_eq : Q_carry 3 K (sturmWord K S) =
      ∑ a ∈ Finset.range g, ∑ b ∈ Finset.range K₀,
        3 ^ (K - 1 - (a * K₀ + b)) * 2 ^ (((a * K₀ + b) * S) / K) := by
    unfold Q_carry
    have hsum1 : ∑ j : Fin K, 3 ^ (K - 1 - j.val) * 2 ^ prefSum (sturmWord K S) j.val =
        ∑ j ∈ Finset.range K, 3 ^ (K - 1 - j) * 2 ^ ((j * S) / K) := by
      rw [← Finset.sum_coe_sort (Finset.range K)]
      refine Finset.sum_bij (fun j _ => ⟨j.val, Finset.mem_range.mpr j.isLt⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using h))
        (fun x _ => ⟨⟨x.val, Finset.mem_range.mp x.property⟩, Finset.mem_univ _, by ext; rfl⟩)
        (fun j _ => by rw [prefSum_sturmWord_w270 K S (Nat.mul_pos hg hK₀) j.val (le_of_lt j.isLt)])
    rw [hsum1]
    have hprod : ∑ j ∈ Finset.range (g * K₀), 3 ^ (g * K₀ - 1 - j) * 2 ^ ((j * S) / (g * K₀)) =
        ∑ x ∈ (Finset.range g) ×ˢ (Finset.range K₀),
          3 ^ (g * K₀ - 1 - (x.1 * K₀ + x.2)) * 2 ^ (((x.1 * K₀ + x.2) * S) / (g * K₀)) := by
      refine Finset.sum_bij (fun j _ => (j / K₀, j % K₀)) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Finset.mem_range.mp hj), Nat.mod_lt j (by omega)⟩
      · intro j₁ _ j₂ _ h
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        have d1 := Nat.div_add_mod j₁ K₀; have d2 := Nat.div_add_mod j₂ K₀; nlinarith
      · intro x hx; rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
        refine ⟨x.1 * K₀ + x.2, Finset.mem_range.mpr (by nlinarith), ?_⟩
        ext
        · dsimp; rw [mul_comm x.1 K₀, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx.2, add_zero]
        · dsimp; rw [mul_comm x.1 K₀, Nat.mul_add_mod, Nat.mod_eq_of_lt hx.2]
      · intro j _
        have hj_eq : j / K₀ * K₀ + j % K₀ = j := by rw [mul_comm]; exact Nat.div_add_mod j K₀
        rw [hj_eq]
    rw [hprod, Finset.sum_product]
  rw [hQ0_eq]
  have hinner : ∀ a ∈ Finset.range g,
      ∑ b ∈ Finset.range K₀, 3 ^ (K - 1 - (a * K₀ + b)) * 2 ^ (((a * K₀ + b) * S) / K) =
        ((2 ^ S₀) ^ a * (3 ^ K₀) ^ (g - 1 - a)) * Q_carry 3 K₀ (sturmWord K₀ S₀) := by
    intro a ha
    have ha_lt : a < g := Finset.mem_range.mp ha
    have hQ0_small : Q_carry 3 K₀ (sturmWord K₀ S₀) =
        ∑ b ∈ Finset.range K₀, 3 ^ (K₀ - 1 - b) * 2 ^ ((b * S₀) / K₀) := by
      unfold Q_carry
      rw [← Finset.sum_coe_sort (Finset.range K₀)]
      refine Finset.sum_bij (fun j _ => ⟨j.val, Finset.mem_range.mpr j.isLt⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using h))
        (fun x _ => ⟨⟨x.val, Finset.mem_range.mp x.property⟩, Finset.mem_univ _, by ext; rfl⟩)
        (fun j _ => by rw [prefSum_sturmWord_w270 K₀ S₀ hK₀ j.val (le_of_lt j.isLt)])
    rw [hQ0_small, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb_lt : b < K₀ := Finset.mem_range.mp hb
    have hexp3 : K - 1 - (a * K₀ + b) = K₀ * (g - 1 - a) + (K₀ - 1 - b) := by
      have : g * K₀ = (g - 1 - a) * K₀ + a * K₀ + K₀ := by
        rw [← Nat.add_mul, ← Nat.add_one_mul]; congr 1; omega
      dsimp only [K]; rw [this]; ring_nf; omega
    have hexp2 : ((a * K₀ + b) * S) / K = S₀ * a + (b * S₀) / K₀ := by
      have h1 : (a * K₀ + b) * S = g * ((a * K₀ + b) * S₀) := by dsimp only [S]; ring
      rw [h1]; dsimp only [K]; rw [Nat.mul_div_mul_left _ _ hg]
      have h2 : (a * K₀ + b) * S₀ = K₀ * (S₀ * a) + b * S₀ := by ring
      rw [h2, Nat.mul_add_div hK₀]
    rw [hexp3, hexp2, pow_add, pow_add, pow_mul, pow_mul]; ring
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]

/-- **Pillar 2, Theorem 5 (`no_primitive_r2_sturmian_cycle_noncoprime` — 6-Line Zero-Baker Non-Coprime `r = 2` Kill!).**
For EVERY `K ≥ 4`, `K + 1 ≤ S ≤ 2 * K - 1` with `Nat.gcd K S ≥ 2`, EVERY primitive `r = 2`
near-Sturmian perturbation `w₂` of `sturmWord K S`, and EVERY rotation `r`,
`¬ (Int.natAbs ((2 : ℤ)^S - (3 : ℤ)^K) ∣ Q_carry 3 K (rotWord r w₂))` — 100% ZERO BAKER! -/
theorem no_primitive_r2_sturmian_cycle_noncoprime
    (K S m₁ m₂ r : ℕ) (σ₁ σ₂ : ℤ) (w₂ : Fin K → ℕ)
    (hK : 4 ≤ K) (hS_lo : K + 1 ≤ S) (hS_hi : S ≤ 2 * K - 1)
    (hg : 2 ≤ Nat.gcd K S)
    (hpert : IsR2SturmPerturb K S w₂ m₁ m₂ σ₁ σ₂)
    (hprim : IsPrimitiveWord K w₂) :
    ¬ (Int.natAbs ((2 : ℤ) ^ S - (3 : ℤ) ^ K) ∣ Q_carry 3 K (rotWord r w₂)) := by
  intro hdvd_rot
  rcases hpert with ⟨hm1_ge, hm12, hm2_lt, hσ1, hσ2, hw2_pos, hS_w2, hne_ps, hps1, hps2⟩
  set g := Nat.gcd K S
  set K₀ := K / g
  set S₀ := S / g
  have hK_eq : K = g * K₀ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left K S)).symm
  have hS_eq : S = g * S₀ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right K S)).symm
  have hK₀_pos : 1 ≤ K₀ := by
    by_contra h0; have h0' : K₀ = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', mul_zero] at hK_eq; omega
  have hS₀_gt_K₀ : K₀ < S₀ := by
    have : g * K₀ < g * S₀ := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hS₀_lt_2K₀ : S₀ < 2 * K₀ := by
    have h1 : S < 2 * K := by omega
    rw [hS_eq, hK_eq, ← mul_assoc, mul_comm 2 g, mul_assoc] at h1
    exact Nat.lt_of_mul_lt_mul_left h1
  have hK₀_ge2 : 2 ≤ K₀ := by omega
  have hS₀_ge3 : 3 ≤ S₀ := by omega
  -- Transfer divisibility from `rotWord r w₂` to `w₂`.
  set D := Int.natAbs ((2 : ℤ) ^ S - (3 : ℤ) ^ K)
  have hcop23 := coprime_diff_two_pow_three_pow_w270 K S (by omega) (by omega)
  have hdvd : D ∣ Q_carry 3 K w₂ := by
    set r' := r % K
    have hr'_lt : r' < K := Nat.mod_lt r (by omega)
    have hrot_eq : rotWord r w₂ = rotWord r' w₂ := by
      ext j; unfold rotWord; congr 1; ext; simp [r', Nat.add_mod]
    rw [hrot_eq] at hdvd_rot
    have hshift := theorem_universal_shift_difference_and_5x_r1_counterexamples.1 K r' 3 hr'_lt w₂
    dsimp only at hshift
    rw [hS_w2] at hshift
    push_cast at hshift
    have hDz : (D : ℤ) ∣ (2 : ℤ) ^ S - (3 : ℤ) ^ K := Int.natCast_dvd.mpr dvd_rfl
    have hQrz : (D : ℤ) ∣ (Q_carry 3 K (rotWord r' w₂) : ℤ) := Int.natCast_dvd_natCast.mpr hdvd_rot
    have h3Q : (D : ℤ) ∣ (3 : ℤ) ^ r' * (Q_carry 3 K w₂ : ℤ) := by
      have : (3 : ℤ) ^ r' * (Q_carry 3 K w₂ : ℤ) =
          (2 : ℤ) ^ prefSum w₂ r' * (Q_carry 3 K (rotWord r' w₂) : ℤ) -
          ((2 : ℤ) ^ S - (3 : ℤ) ^ K) * (Q_carry 3 r' (prefixWord r' (le_of_lt hr'_lt) w₂) : ℤ) := by
        linarith
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hQrz _) (dvd_mul_of_dvd_left hDz _)
    have h3Qn : D ∣ 3 ^ r' * Q_carry 3 K w₂ := by exact_mod_cast h3Q
    exact (hcop23.2.pow_right r').dvd_of_dvd_mul_left h3Qn
  -- Cyclotomic quotient `Φ = ∑_{a < g} (2^S₀)^a * (3^K₀)^(g - 1 - a)` divides `D` and `Q_carry 3 K (sturmWord K S)`.
  set Φ : ℕ := ∑ a ∈ Finset.range g, (2 ^ S₀) ^ a * (3 ^ K₀) ^ (g - 1 - a)
  have hΦ_mul : ((2 : ℤ) ^ S₀ - (3 : ℤ) ^ K₀) * (Φ : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ K := by
    have hgeom : ∀ (n : ℕ) (x y : ℤ),
        (x - y) * ∑ a ∈ Finset.range n, x ^ a * y ^ (n - 1 - a) = x ^ n - y ^ n := by
      intro n x y; induction n with
      | zero => simp
      | succ t ih =>
        rw [Finset.sum_range_succ]
        have hst : ∑ a ∈ Finset.range t, x ^ a * y ^ (t + 1 - 1 - a) =
            y * ∑ a ∈ Finset.range t, x ^ a * y ^ (t - 1 - a) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha => ?_
          have : t + 1 - 1 - a = (t - 1 - a) + 1 := by have := Finset.mem_range.mp ha; omega
          rw [this, pow_succ]; ring
        rw [hst, show t + 1 - 1 - t = 0 by omega, pow_zero, mul_one, mul_add]
        have : (x - y) * (y * ∑ a ∈ Finset.range t, x ^ a * y ^ (t - 1 - a)) = y * (x ^ t - y ^ t) := by
          rw [← ih]; ring
        rw [this, pow_succ, pow_succ]; ring
    have hg' := hgeom g ((2 : ℤ) ^ S₀) ((3 : ℤ) ^ K₀)
    have hcast : (Φ : ℤ) = ∑ a ∈ Finset.range g, ((2 : ℤ) ^ S₀) ^ a * ((3 : ℤ) ^ K₀) ^ (g - 1 - a) := by
      dsimp only [Φ]; push_cast; rfl
    rw [hcast, hg', ← pow_mul, ← pow_mul, mul_comm S₀ g, mul_comm K₀ g, ← hS_eq, ← hK_eq]
  have hΦ_dvd_D : Φ ∣ D := by
    have h1 : (Φ : ℤ) ∣ (2 : ℤ) ^ S - (3 : ℤ) ^ K := ⟨(2 : ℤ) ^ S₀ - (3 : ℤ) ^ K₀, by linarith⟩
    exact Int.natCast_dvd.mp h1
  have hΦ_cop2 : Nat.Coprime Φ 2 := Nat.Coprime.coprime_dvd_left hΦ_dvd_D hcop23.1
  have hΦ_cop3 : Nat.Coprime Φ 3 := Nat.Coprime.coprime_dvd_left hΦ_dvd_D hcop23.2
  have hΦ_dvd_Q0 : Φ ∣ Q_carry 3 K (sturmWord K S) := by
    have h := cyclotomic_dvd_Q_carry_sturm_w270 g K₀ S₀ (by omega) hK₀_pos
    rwa [← hK_eq, ← hS_eq] at h
  -- Compute `Q_carry 3 K w₂ - Q_carry 3 K (sturmWord K S)`.
  set A₁ : ℕ := min (prefSum w₂ m₁) (prefSum (sturmWord K S) m₁)
  set A₂ : ℕ := min (prefSum w₂ m₂) (prefSum (sturmWord K S) m₂)
  have hQ_diff : (Q_carry 3 K w₂ : ℤ) - (Q_carry 3 K (sturmWord K S) : ℤ) =
      σ₁ * (3 : ℤ) ^ (K - 1 - m₁) * (2 : ℤ) ^ A₁ + σ₂ * (3 : ℤ) ^ (K - 1 - m₂) * (2 : ℤ) ^ A₂ := by
    unfold Q_carry; push_cast; rw [← Finset.sum_sub_distrib]
    have hterm : ∀ j : Fin K,
        ((3 : ℤ) ^ (K - 1 - j.val) * (2 : ℤ) ^ prefSum w₂ j.val -
          (3 : ℤ) ^ (K - 1 - j.val) * (2 : ℤ) ^ prefSum (sturmWord K S) j.val) =
        (if j = ⟨m₁, by omega⟩ then σ₁ * (3 : ℤ) ^ (K - 1 - m₁) * (2 : ℤ) ^ A₁ else 0) +
        (if j = ⟨m₂, by omega⟩ then σ₂ * (3 : ℤ) ^ (K - 1 - m₂) * (2 : ℤ) ^ A₂ else 0) := by
      intro j
      by_cases hj1 : j = ⟨m₁, by omega⟩
      · subst hj1
        have hne2 : (⟨m₁, by omega⟩ : Fin K) ≠ ⟨m₂, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        simp only [↓reduceIte, hne2, add_zero]
        rcases hσ1 with rfl | rfl
        · have h1 : prefSum w₂ m₁ = prefSum (sturmWord K S) m₁ + 1 := by omega
          have hA : A₁ = prefSum (sturmWord K S) m₁ := by dsimp [A₁]; omega
          rw [h1, hA, pow_succ]; ring
        · have h1 : prefSum (sturmWord K S) m₁ = prefSum w₂ m₁ + 1 := by omega
          have hA : A₁ = prefSum w₂ m₁ := by dsimp [A₁]; omega
          rw [h1, hA, pow_succ]; ring
      · by_cases hj2 : j = ⟨m₂, by omega⟩
        · subst hj2; simp only [hj1, ↓reduceIte, zero_add]
          rcases hσ2 with rfl | rfl
          · have h1 : prefSum w₂ m₂ = prefSum (sturmWord K S) m₂ + 1 := by omega
            have hA : A₂ = prefSum (sturmWord K S) m₂ := by dsimp [A₂]; omega
            rw [h1, hA, pow_succ]; ring
          · have h1 : prefSum (sturmWord K S) m₂ = prefSum w₂ m₂ + 1 := by omega
            have hA : A₂ = prefSum w₂ m₂ := by dsimp [A₂]; omega
            rw [h1, hA, pow_succ]; ring
        · simp only [hj1, hj2, ↓reduceIte, add_zero]
          have hne1 : j.val ≠ m₁ := fun h => hj1 (Fin.ext h)
          have hne2 : j.val ≠ m₂ := fun h => hj2 (Fin.ext h)
          rw [hne_ps j.val (le_of_lt j.isLt) hne1 hne2, sub_self]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
  have hΦ_dvd_diff : (Φ : ℤ) ∣
      σ₁ * (3 : ℤ) ^ (K - 1 - m₁) * (2 : ℤ) ^ A₁ + σ₂ * (3 : ℤ) ^ (K - 1 - m₂) * (2 : ℤ) ^ A₂ := by
    rw [← hQ_diff]
    exact dvd_sub (Int.natCast_dvd_natCast.mpr (dvd_trans hΦ_dvd_D hdvd))
      (Int.natCast_dvd_natCast.mpr hΦ_dvd_Q0)
  -- Establish `1 ≤ A₁ < A₂ ≤ S - 1` (so `ΔA := A₂ - A₁ ≥ 1` and `S - ΔA ≥ 1`).
  have hA0_mono : ∀ i j : ℕ, i < j → j ≤ K → prefSum (sturmWord K S) i + (j - i) ≤ prefSum (sturmWord K S) j := by
    intro i j hij hjK
    rw [prefSum_sturmWord_w270 K S (by omega) i (by omega), prefSum_sturmWord_w270 K S (by omega) j hjK]
    have h1 : i * S + (j - i) * K ≤ j * S := by
      have : j * S = i * S + (j - i) * S := by rw [← Nat.add_mul, Nat.add_sub_cancel' (le_of_lt hij)]
      nlinarith
    have h2 : (i * S + (j - i) * K) / K ≤ (j * S) / K := Nat.div_le_div_right h1
    rw [Nat.add_mul_div_right _ _ (by omega)] at h2; exact h2
  have hps_w2_mono : ∀ i j : ℕ, i < j → j ≤ K → prefSum w₂ i + (j - i) ≤ prefSum w₂ j := by
    intro i j hij hjK
    induction j with
    | zero => omega
    | succ t ih =>
      have hsucc : prefSum w₂ (t + 1) = prefSum w₂ t + w₂ ⟨t, by omega⟩ := by
        unfold prefSum
        have hflt : (Finset.univ.filter (fun x : Fin K => x.val < t + 1)) =
            insert ⟨t, by omega⟩ (Finset.univ.filter (fun x : Fin K => x.val < t)) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        rw [hflt, Finset.sum_insert (by simp)]; ring
      have hw_ge1 := hw2_pos ⟨t, by omega⟩
      by_cases hit : i = t
      · subst hit; rw [hsucc]; omega
      · have := ih (by omega) (by omega); rw [hsucc]; omega
  have hA1_lt_A2 : A₁ < A₂ := by
    have h1 := hA0_mono m₁ m₂ hm12 (le_of_lt hm2_lt)
    have h2 := hps_w2_mono m₁ m₂ hm12 (le_of_lt hm2_lt)
    dsimp only [A₁, A₂]; omega
  have hA2_lt_S : A₂ < S := by
    have h1 := hA0_mono m₂ K hm2_lt le_rfl
    rw [prefSum_sturmWord_w270 K S (by omega) K le_rfl, Nat.mul_div_cancel_left S (by omega)] at h1
    dsimp only [A₂]; omega
  set d := m₂ - m₁
  set ΔA := A₂ - A₁
  have hΔA_pos : 1 ≤ ΔA := by omega
  have hS_sub_ΔA_pos : 1 ≤ S - ΔA := by omega
  -- Both `(d, ΔA)` and `(K - d, S - ΔA)` give divisibility by `Φ`!
  have hΦ_dvd_fwd : (Φ : ℤ) ∣ σ₁ * (3 : ℤ) ^ d + σ₂ * (2 : ℤ) ^ ΔA := by
    have hfac : σ₁ * (3 : ℤ) ^ (K - 1 - m₁) * (2 : ℤ) ^ A₁ + σ₂ * (3 : ℤ) ^ (K - 1 - m₂) * (2 : ℤ) ^ A₂ =
        ((3 ^ (K - 1 - m₂) * 2 ^ A₁ : ℕ) : ℤ) * (σ₁ * (3 : ℤ) ^ d + σ₂ * (2 : ℤ) ^ ΔA) := by
      have he3 : K - 1 - m₁ = (K - 1 - m₂) + d := by omega
      have he2 : A₂ = A₁ + ΔA := by omega
      rw [he3, he2, pow_add, pow_add]; push_cast; ring
    rw [hfac] at hΦ_dvd_diff
    have hcop_mon : Nat.Coprime Φ (3 ^ (K - 1 - m₂) * 2 ^ A₁) :=
      (hΦ_cop3.pow_right _).mul_right (hΦ_cop2.pow_right _)
    exact (IsCoprime.dvd_of_dvd_mul_left (Nat.isCoprime_iff_coprime.mpr hcop_mon) hΦ_dvd_diff)
  have hΦ_dvd_bwd : (Φ : ℤ) ∣ σ₂ * (3 : ℤ) ^ (K - d) + σ₁ * (2 : ℤ) ^ (S - ΔA) := by
    have hmul : (Φ : ℤ) ∣ (3 : ℤ) ^ (K - d) * (σ₁ * (3 : ℤ) ^ d + σ₂ * (2 : ℤ) ^ ΔA) :=
      dvd_mul_of_dvd_right hΦ_dvd_fwd _
    have hmod : (Φ : ℤ) ∣ (2 : ℤ) ^ S - (3 : ℤ) ^ K := ⟨(2 : ℤ) ^ S₀ - (3 : ℤ) ^ K₀, by linarith⟩
    have hrew : ((2 ^ ΔA : ℕ) : ℤ) * (σ₂ * (3 : ℤ) ^ (K - d) + σ₁ * (2 : ℤ) ^ (S - ΔA)) =
        (3 : ℤ) ^ (K - d) * (σ₁ * (3 : ℤ) ^ d + σ₂ * (2 : ℤ) ^ ΔA) +
        σ₁ * ((2 : ℤ) ^ S - (3 : ℤ) ^ K) := by
      have he3 : (K - d) + d = K := by omega
      have he2 : ΔA + (S - ΔA) = S := by omega
      push_cast; rw [mul_add, mul_add, ← mul_assoc, mul_left_comm ((3 : ℤ) ^ (K - d)) σ₁, ← pow_add, he3]
      rw [mul_left_comm ((2 : ℤ) ^ ΔA) σ₁, ← pow_add, he2]; ring
    have hdvd2 : (Φ : ℤ) ∣ ((2 ^ ΔA : ℕ) : ℤ) * (σ₂ * (3 : ℤ) ^ (K - d) + σ₁ * (2 : ℤ) ^ (S - ΔA)) := by
      rw [hrew]; exact dvd_add hmul (dvd_mul_of_dvd_right hmod _)
    exact IsCoprime.dvd_of_dvd_mul_left (Nat.isCoprime_iff_coprime.mpr (hΦ_cop2.pow_right ΔA)) hdvd2
  -- Helper: for any `e3 ≥ 0, e2 ≥ 1, τ₁, τ₂ ∈ {±1}`, `τ₁ * 3^e3 + τ₂ * 2^e2` is odd hence nonzero.
  have hodd_ne0 : ∀ (e3 e2 : ℕ) (τ₁ τ₂ : ℤ), 1 ≤ e2 → (τ₁ = 1 ∨ τ₁ = -1) → (τ₂ = 1 ∨ τ₂ = -1) →
      τ₁ * (3 : ℤ) ^ e3 + τ₂ * (2 : ℤ) ^ e2 ≠ 0 := by
    intro e3 e2 τ₁ τ₂ he2 hτ1 hτ2 h0
    have h3odd : Odd (τ₁ * (3 : ℤ) ^ e3) := by
      have h3 : Odd ((3 : ℤ) ^ e3) := Odd.pow ⟨1, by norm_num⟩
      rcases hτ1 with rfl | rfl <;> [simpa using h3; simpa using h3.neg]
    have h2even : Even (τ₂ * (2 : ℤ) ^ e2) := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e2 ≠ 0)
      rw [pow_succ]; exact ⟨τ₂ * (2 : ℤ) ^ t, by ring⟩
    rcases h3odd with ⟨a, ha⟩; rcases h2even with ⟨b, hb⟩; omega
  -- Helper for `g ≥ 3`: bound `|τ₁ * 3^e3 + τ₂ * 2^e2| < Φ`.
  have hkill_g3 : 3 ≤ g → False := by
    intro hg3
    have hΦ_lb : (3 ^ K₀) ^ (g - 1) + (2 ^ S₀) ^ (g - 1) < Φ := by
      have hsub : ({0, 1, g - 1} : Finset ℕ) ⊆ Finset.range g := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_range]; omega
      have hge := Finset.sum_le_sum_of_subset
        (f := fun a => (2 ^ S₀) ^ a * (3 ^ K₀) ^ (g - 1 - a)) hsub
      rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)] at hge
      have hmid : 1 ≤ (2 ^ S₀) ^ 1 * (3 ^ K₀) ^ (g - 1 - 1) :=
        Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by norm_num)))
          (Nat.pow_pos (Nat.pow_pos (by norm_num)))
      have h0 : (2 ^ S₀) ^ 0 * (3 ^ K₀) ^ (g - 1 - 0) = (3 ^ K₀) ^ (g - 1) := by simp
      have hl : (2 ^ S₀) ^ (g - 1) * (3 ^ K₀) ^ (g - 1 - (g - 1)) = (2 ^ S₀) ^ (g - 1) := by simp
      rw [h0, hl] at hge; omega
    have hK_half : (3 ^ K₀) ^ (g - 1) = 3 ^ (K - K₀) := by
      rw [← pow_mul]; congr 1; rw [hK_eq, Nat.mul_sub_left_distrib, mul_one, mul_comm]
    have hS_half : (2 ^ S₀) ^ (g - 1) = 2 ^ (S - S₀) := by
      rw [← pow_mul]; congr 1; rw [hS_eq, Nat.mul_sub_left_distrib, mul_one, mul_comm]
    have hbound : ∀ (e3 e2 : ℕ) (τ₁ τ₂ : ℤ), 1 ≤ e2 → (τ₁ = 1 ∨ τ₁ = -1) → (τ₂ = 1 ∨ τ₂ = -1) →
        (Φ : ℤ) ∣ τ₁ * (3 : ℤ) ^ e3 + τ₂ * (2 : ℤ) ^ e2 →
        e3 ≤ K / 2 → e2 ≤ S - S₀ → False := by
      intro e3 e2 τ₁ τ₂ he2 hτ1 hτ2 hdvd_e he3 he2_le
      have hne := hodd_ne0 e3 e2 τ₁ τ₂ he2 hτ1 hτ2
      have habs_ge : Φ ≤ Int.natAbs (τ₁ * (3 : ℤ) ^ e3 + τ₂ * (2 : ℤ) ^ e2) :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natCast_dvd.mp hdvd_e)
      have habs_le : Int.natAbs (τ₁ * (3 : ℤ) ^ e3 + τ₂ * (2 : ℤ) ^ e2) ≤ 3 ^ e3 + 2 ^ e2 := by
        have h1 : |τ₁ * (3 : ℤ) ^ e3 + τ₂ * (2 : ℤ) ^ e2| ≤ (3 : ℤ) ^ e3 + (2 : ℤ) ^ e2 := by
          have htri := abs_add_le (τ₁ * (3 : ℤ) ^ e3) (τ₂ * (2 : ℤ) ^ e2)
          have ha1 : |τ₁ * (3 : ℤ) ^ e3| = (3 : ℤ) ^ e3 := by
            rcases hτ1 with rfl | rfl <;> simp [abs_of_nonneg (by positivity : (0 : ℤ) ≤ 3 ^ e3)]
          have ha2 : |τ₂ * (2 : ℤ) ^ e2| = (2 : ℤ) ^ e2 := by
            rcases hτ2 with rfl | rfl <;> simp [abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ e2)]
          linarith
        have hcast : ((Int.natAbs (τ₁ * (3 : ℤ) ^ e3 + τ₂ * (2 : ℤ) ^ e2) : ℕ) : ℤ) ≤
            ((3 ^ e3 + 2 ^ e2 : ℕ) : ℤ) := by
          rw [Int.natCast_natAbs]; push_cast; exact h1
        exact_mod_cast hcast
      have he3_le : e3 ≤ K - K₀ := by
        have hKsub : K - K₀ = (g - 1) * K₀ := by
          rw [hK_eq, Nat.sub_mul, one_mul]
        have h2g : g ≤ 2 * (g - 1) := by omega
        have hK2 : K ≤ 2 * (K - K₀) := by
          rw [hKsub, hK_eq, ← mul_assoc]
          exact Nat.mul_le_mul_right K₀ h2g
        omega
      have h3le : 3 ^ e3 ≤ (3 ^ K₀) ^ (g - 1) := by rw [hK_half]; exact Nat.pow_le_pow_right (by norm_num) he3_le
      have h2le : 2 ^ e2 ≤ (2 ^ S₀) ^ (g - 1) := by rw [hS_half]; exact Nat.pow_le_pow_right (by norm_num) he2_le
      omega
    have hA0_diff_le : prefSum (sturmWord K S) m₂ - prefSum (sturmWord K S) m₁ ≤ (d * S₀) / K₀ + 1 := by
      rw [prefSum_sturmWord_w270 K S (by omega) m₂ (le_of_lt hm2_lt),
        prefSum_sturmWord_w270 K S (by omega) m₁ (by omega)]
      have hrew1 : (m₂ * S) / K = (m₂ * S₀) / K₀ := by
        rw [hS_eq, hK_eq, ← mul_assoc, mul_comm m₂ g, mul_assoc, Nat.mul_div_mul_left _ _ (by omega)]
      have hrew2 : (m₁ * S) / K = (m₁ * S₀) / K₀ := by
        rw [hS_eq, hK_eq, ← mul_assoc, mul_comm m₁ g, mul_assoc, Nat.mul_div_mul_left _ _ (by omega)]
      rw [hrew1, hrew2]
      have hdiv1 := Nat.div_add_mod (m₁ * S₀) K₀
      have hmod1 := Nat.mod_lt (m₁ * S₀) (by omega : 0 < K₀)
      have hdiv2 := Nat.div_add_mod (m₂ * S₀) K₀
      have hdiv3 := Nat.div_add_mod (d * S₀) K₀
      have hmod3 := Nat.mod_lt (d * S₀) (by omega : 0 < K₀)
      have hm2_eq : m₂ * S₀ = m₁ * S₀ + d * S₀ := by rw [← Nat.add_mul]; congr 1; omega
      have hle2 := Nat.mul_div_le (m₂ * S₀) K₀
      have hlt : K₀ * ((m₂ * S₀) / K₀) < K₀ * ((m₁ * S₀) / K₀ + (d * S₀) / K₀ + 2) := by
        rw [mul_add, mul_add, mul_comm K₀ 2]; linarith only [hdiv1, hmod1, hle2, hdiv3, hmod3, hm2_eq]
      have hdiv_lt : (m₂ * S₀) / K₀ < (m₁ * S₀) / K₀ + (d * S₀) / K₀ + 2 := Nat.lt_of_mul_lt_mul_left hlt
      exact Nat.sub_le_of_le_add (by linarith only [hdiv_lt])
    have hA0_diff_ge : (d * S₀) / K₀ ≤ prefSum (sturmWord K S) m₂ - prefSum (sturmWord K S) m₁ := by
      rw [prefSum_sturmWord_w270 K S (by omega) m₂ (le_of_lt hm2_lt),
        prefSum_sturmWord_w270 K S (by omega) m₁ (by omega)]
      have hrew1 : (m₂ * S) / K = (m₂ * S₀) / K₀ := by
        rw [hS_eq, hK_eq, ← mul_assoc, mul_comm m₂ g, mul_assoc, Nat.mul_div_mul_left _ _ (by omega)]
      have hrew2 : (m₁ * S) / K = (m₁ * S₀) / K₀ := by
        rw [hS_eq, hK_eq, ← mul_assoc, mul_comm m₁ g, mul_assoc, Nat.mul_div_mul_left _ _ (by omega)]
      rw [hrew1, hrew2]
      have hle1 := Nat.mul_div_le (m₁ * S₀) K₀
      have hdiv2 := Nat.div_add_mod (m₂ * S₀) K₀
      have hmod2 := Nat.mod_lt (m₂ * S₀) (by omega : 0 < K₀)
      have hle3 := Nat.mul_div_le (d * S₀) K₀
      have hm2_eq : m₂ * S₀ = m₁ * S₀ + d * S₀ := by rw [← Nat.add_mul]; congr 1; omega
      have hlt : K₀ * ((m₁ * S₀) / K₀ + (d * S₀) / K₀) < K₀ * ((m₂ * S₀) / K₀ + 1) := by
        rw [mul_add, mul_add, mul_one]; linarith only [hle1, hdiv2, hmod2, hle3, hm2_eq]
      have hdiv_lt : (m₁ * S₀) / K₀ + (d * S₀) / K₀ < (m₂ * S₀) / K₀ + 1 := Nat.lt_of_mul_lt_mul_left hlt
      omega
    by_cases hd_half : d ≤ K / 2
    · have hΔA_le : ΔA ≤ S / 2 + 2 := by
        have h1 : (d * S₀) / K₀ ≤ S / 2 := by
          have h2d : 2 * d ≤ g * K₀ := by rw [← hK_eq]; omega
          have h2dS : 2 * (d * S₀) ≤ K₀ * S := by rw [hS_eq]; nlinarith only [h2d, hS₀_ge3]
          have hmul : K₀ * (2 * ((d * S₀) / K₀)) ≤ K₀ * S := by
            have hle := Nat.mul_div_le (d * S₀) K₀; nlinarith only [hle, h2dS]
          have hle2 := Nat.le_of_mul_le_mul_left hmul (by omega : 0 < K₀); omega
        have hA1_ge : prefSum (sturmWord K S) m₁ - 1 ≤ A₁ := by dsimp [A₁]; omega
        have hA2_le : A₂ ≤ prefSum (sturmWord K S) m₂ := by dsimp [A₂]; omega
        omega
      by_cases hS12 : 12 ≤ S
      · exact hbound d ΔA σ₁ σ₂ hΔA_pos hσ1 hσ2 hΦ_dvd_fwd hd_half (by
          have : 3 * S₀ ≤ S := by rw [hS_eq]; exact Nat.mul_le_mul_right S₀ hg3
          omega)
      · -- The sole `g ≥ 3, S < 12` pair is `g = 3, K₀ = 2, S₀ = 3` (`K = 6, S = 9, Φ = 217`).
        have hg3_eq : g = 3 := by
          have : g * 3 ≤ S := by rw [hS_eq]; exact Nat.mul_le_mul_left g hS₀_ge3
          omega
        have hK0_2 : K₀ = 2 := by
          have : 3 * S₀ = S := by rw [hS_eq, hg3_eq]
          omega
        have hS0_3 : S₀ = 3 := by
          have : 3 * S₀ = S := by rw [hS_eq, hg3_eq]
          omega
        have hK6 : K = 6 := by rw [hK_eq, hg3_eq, hK0_2]
        have hS9 : S = 9 := by rw [hS_eq, hg3_eq, hS0_3]
        have hΦ_217 : Φ = 217 := by dsimp only [Φ]; rw [hg3_eq, hK0_2, hS0_3]; decide
        have hne := hodd_ne0 d ΔA σ₁ σ₂ hΔA_pos hσ1 hσ2
        have habs_ge : 217 ≤ Int.natAbs (σ₁ * (3 : ℤ) ^ d + σ₂ * (2 : ℤ) ^ ΔA) := by
          rw [← hΦ_217]; exact Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natCast_dvd.mp hΦ_dvd_fwd)
        have h3d : 3 ^ d ≤ 27 := by
          have : d ≤ 3 := by omega
          calc 3 ^ d ≤ 3 ^ 3 := Nat.pow_le_pow_right (by norm_num) this
            _ = 27 := by norm_num
        have h2d : 2 ^ ΔA ≤ 64 := by
          have : ΔA ≤ 6 := by omega
          calc 2 ^ ΔA ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) this
            _ = 64 := by norm_num
        have habs_le : Int.natAbs (σ₁ * (3 : ℤ) ^ d + σ₂ * (2 : ℤ) ^ ΔA) ≤ 3 ^ d + 2 ^ ΔA := by
          have h1 : |σ₁ * (3 : ℤ) ^ d + σ₂ * (2 : ℤ) ^ ΔA| ≤ (3 : ℤ) ^ d + (2 : ℤ) ^ ΔA := by
            have htri := abs_add_le (σ₁ * (3 : ℤ) ^ d) (σ₂ * (2 : ℤ) ^ ΔA)
            have ha1 : |σ₁ * (3 : ℤ) ^ d| = (3 : ℤ) ^ d := by
              rcases hσ1 with rfl | rfl <;> simp [abs_of_nonneg (by positivity : (0 : ℤ) ≤ 3 ^ d)]
            have ha2 : |σ₂ * (2 : ℤ) ^ ΔA| = (2 : ℤ) ^ ΔA := by
              rcases hσ2 with rfl | rfl <;> simp [abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ ΔA)]
            linarith
          have hcast : ((Int.natAbs (σ₁ * (3 : ℤ) ^ d + σ₂ * (2 : ℤ) ^ ΔA) : ℕ) : ℤ) ≤
              ((3 ^ d + 2 ^ ΔA : ℕ) : ℤ) := by
            rw [Int.natCast_natAbs]; push_cast; exact h1
          exact_mod_cast hcast
        omega
    · have hd'_half : K - d ≤ K / 2 := by omega
      have hΔA'_le : S - ΔA ≤ S / 2 + 2 := by
        have h1 : S ≤ 2 * ((d * S₀) / K₀) := by
          have hK_lt : g * K₀ + 1 ≤ 2 * d := by rw [← hK_eq]; omega
          have hKS : K₀ * S + S₀ ≤ 2 * (d * S₀) := by rw [hS_eq]; nlinarith only [hK_lt, hS₀_ge3]
          have hdiv := Nat.div_add_mod (d * S₀) K₀
          have hmod := Nat.mod_lt (d * S₀) (by omega : 0 < K₀)
          have hmul : K₀ * (S - 1) < K₀ * (2 * ((d * S₀) / K₀)) := by
            rw [Nat.mul_sub_left_distrib, mul_one, mul_left_comm K₀ 2]
            have hK0S : K₀ ≤ K₀ * S := Nat.le_mul_of_pos_right K₀ (by omega)
            omega
          have hlt := Nat.lt_of_mul_lt_mul_left hmul; omega
        have hA1_le : A₁ ≤ prefSum (sturmWord K S) m₁ := by dsimp [A₁]; omega
        have hA2_ge : prefSum (sturmWord K S) m₂ - 1 ≤ A₂ := by dsimp [A₂]; omega
        omega
      by_cases hS12 : 12 ≤ S
      · exact hbound (K - d) (S - ΔA) σ₂ σ₁ hS_sub_ΔA_pos hσ2 hσ1 hΦ_dvd_bwd hd'_half (by
          have : 3 * S₀ ≤ S := by rw [hS_eq]; exact Nat.mul_le_mul_right S₀ hg3
          omega)
      · have hg3_eq : g = 3 := by
          have : g * 3 ≤ S := by rw [hS_eq]; exact Nat.mul_le_mul_left g hS₀_ge3
          omega
        have hK0_2 : K₀ = 2 := by
          have : 3 * S₀ = S := by rw [hS_eq, hg3_eq]
          omega
        have hS0_3 : S₀ = 3 := by
          have : 3 * S₀ = S := by rw [hS_eq, hg3_eq]
          omega
        have hK6 : K = 6 := by rw [hK_eq, hg3_eq, hK0_2]
        have hS9 : S = 9 := by rw [hS_eq, hg3_eq, hS0_3]
        have hΦ_217 : Φ = 217 := by dsimp only [Φ]; rw [hg3_eq, hK0_2, hS0_3]; decide
        have hne := hodd_ne0 (K - d) (S - ΔA) σ₂ σ₁ hS_sub_ΔA_pos hσ2 hσ1
        have habs_ge : 217 ≤ Int.natAbs (σ₂ * (3 : ℤ) ^ (K - d) + σ₁ * (2 : ℤ) ^ (S - ΔA)) := by
          rw [← hΦ_217]; exact Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natCast_dvd.mp hΦ_dvd_bwd)
        have h3d : 3 ^ (K - d) ≤ 27 := by
          have : K - d ≤ 3 := by omega
          calc 3 ^ (K - d) ≤ 3 ^ 3 := Nat.pow_le_pow_right (by norm_num) this
            _ = 27 := by norm_num
        have h2d : 2 ^ (S - ΔA) ≤ 64 := by
          have : S - ΔA ≤ 6 := by omega
          calc 2 ^ (S - ΔA) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) this
            _ = 64 := by norm_num
        have habs_le : Int.natAbs (σ₂ * (3 : ℤ) ^ (K - d) + σ₁ * (2 : ℤ) ^ (S - ΔA)) ≤
            3 ^ (K - d) + 2 ^ (S - ΔA) := by
          have h1 : |σ₂ * (3 : ℤ) ^ (K - d) + σ₁ * (2 : ℤ) ^ (S - ΔA)| ≤
              (3 : ℤ) ^ (K - d) + (2 : ℤ) ^ (S - ΔA) := by
            have htri := abs_add_le (σ₂ * (3 : ℤ) ^ (K - d)) (σ₁ * (2 : ℤ) ^ (S - ΔA))
            have ha1 : |σ₂ * (3 : ℤ) ^ (K - d)| = (3 : ℤ) ^ (K - d) := by
              rcases hσ2 with rfl | rfl <;> simp [abs_of_nonneg (by positivity : (0 : ℤ) ≤ 3 ^ (K - d))]
            have ha2 : |σ₁ * (2 : ℤ) ^ (S - ΔA)| = (2 : ℤ) ^ (S - ΔA) := by
              rcases hσ1 with rfl | rfl <;> simp [abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ (S - ΔA))]
            linarith
          have hcast : ((Int.natAbs (σ₂ * (3 : ℤ) ^ (K - d) + σ₁ * (2 : ℤ) ^ (S - ΔA)) : ℕ) : ℤ) ≤
              ((3 ^ (K - d) + 2 ^ (S - ΔA) : ℕ) : ℤ) := by
            rw [Int.natCast_natAbs]; push_cast; exact h1
          exact_mod_cast hcast
        omega
  -- Now reduce to `g = 2`, where `Φ = 2^S₀ + 3^K₀`.
  by_cases hg3 : 3 ≤ g
  · exact hkill_g3 hg3
  · have hg2 : g = 2 := by omega
    have hK2_eq : K = 2 * K₀ := by rw [hK_eq, hg2]
    have hS2_eq : S = 2 * S₀ := by rw [hS_eq, hg2]
    have hΦ_eq : Φ = 3 ^ K₀ + 2 ^ S₀ := by
      dsimp only [Φ]; rw [hg2, Finset.sum_range_succ, Finset.sum_range_one]; simp
    have hΦ_gt1 : 1 < Φ := by
      have : 1 ≤ 3 ^ K₀ := one_le_pow₀ (by norm_num)
      have : 1 ≤ 2 ^ S₀ := one_le_pow₀ (by norm_num)
      omega
    have hkill_lt_K0 : ∀ (e3 e2 : ℕ) (τ₁ τ₂ : ℤ), 1 ≤ e2 → (τ₁ = 1 ∨ τ₁ = -1) → (τ₂ = 1 ∨ τ₂ = -1) →
        (Φ : ℤ) ∣ τ₁ * (3 : ℤ) ^ e3 + τ₂ * (2 : ℤ) ^ e2 →
        e3 ≤ K₀ - 1 → ((e2 ≤ S₀ - 1) ∨ (e2 ≤ S₀ ∧ τ₁ = -τ₂)) → False := by
      intro e3 e2 τ₁ τ₂ he2 hτ1 hτ2 hdvd_e he3 hcase
      have hne := hodd_ne0 e3 e2 τ₁ τ₂ he2 hτ1 hτ2
      have habs_ge : Φ ≤ Int.natAbs (τ₁ * (3 : ℤ) ^ e3 + τ₂ * (2 : ℤ) ^ e2) :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natCast_dvd.mp hdvd_e)
      have h3lt : 3 ^ e3 < 3 ^ K₀ := Nat.pow_lt_pow_right (by norm_num) (by omega)
      rcases hcase with he2_lt | ⟨he2_le, hopp⟩
      · have h2lt : 2 ^ e2 < 2 ^ S₀ := Nat.pow_lt_pow_right (by norm_num) (by omega)
        have habs_le : Int.natAbs (τ₁ * (3 : ℤ) ^ e3 + τ₂ * (2 : ℤ) ^ e2) ≤ 3 ^ e3 + 2 ^ e2 := by
          have h1 : |τ₁ * (3 : ℤ) ^ e3 + τ₂ * (2 : ℤ) ^ e2| ≤ (3 : ℤ) ^ e3 + (2 : ℤ) ^ e2 := by
            have htri := abs_add_le (τ₁ * (3 : ℤ) ^ e3) (τ₂ * (2 : ℤ) ^ e2)
            have ha1 : |τ₁ * (3 : ℤ) ^ e3| = (3 : ℤ) ^ e3 := by
              rcases hτ1 with rfl | rfl <;> simp [abs_of_nonneg (by positivity : (0 : ℤ) ≤ 3 ^ e3)]
            have ha2 : |τ₂ * (2 : ℤ) ^ e2| = (2 : ℤ) ^ e2 := by
              rcases hτ2 with rfl | rfl <;> simp [abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ e2)]
            linarith
          have hcast : ((Int.natAbs (τ₁ * (3 : ℤ) ^ e3 + τ₂ * (2 : ℤ) ^ e2) : ℕ) : ℤ) ≤
              ((3 ^ e3 + 2 ^ e2 : ℕ) : ℤ) := by
            rw [Int.natCast_natAbs]; push_cast; exact h1
          exact_mod_cast hcast
        omega
      · have h2le : 2 ^ e2 ≤ 2 ^ S₀ := Nat.pow_le_pow_right (by norm_num) he2_le
        have habs_lt : Int.natAbs (τ₁ * (3 : ℤ) ^ e3 + τ₂ * (2 : ℤ) ^ e2) < 3 ^ K₀ + 2 ^ S₀ := by
          have hpos3 : (1 : ℤ) ≤ (3 : ℤ) ^ e3 := one_le_pow₀ (by norm_num)
          have hpos2 : (1 : ℤ) ≤ (2 : ℤ) ^ e2 := one_le_pow₀ (by norm_num)
          have h3z : (3 : ℤ) ^ e3 < (3 : ℤ) ^ K₀ := by exact_mod_cast h3lt
          have h2z : (2 : ℤ) ^ e2 ≤ (2 : ℤ) ^ S₀ := by exact_mod_cast h2le
          have h1 : |τ₁ * (3 : ℤ) ^ e3 + τ₂ * (2 : ℤ) ^ e2| < (3 : ℤ) ^ K₀ + (2 : ℤ) ^ S₀ := by
            rcases hτ2 with rfl | rfl
            · rw [hopp, abs_lt]; constructor <;> linarith
            · rw [hopp, abs_lt]; constructor <;> linarith
          have hcast : ((Int.natAbs (τ₁ * (3 : ℤ) ^ e3 + τ₂ * (2 : ℤ) ^ e2) : ℕ) : ℤ) <
              ((3 ^ K₀ + 2 ^ S₀ : ℕ) : ℤ) := by
            rw [Int.natCast_natAbs]; push_cast; exact h1
          exact_mod_cast hcast
        omega
    rcases lt_trichotomy d K₀ with hd_lt | hd_eq | hd_gt
    · -- `d < K₀`: prove `A₂⁰ - A₁⁰ ≤ S₀ - 1`.
      have hA0_le : prefSum (sturmWord K S) m₂ - prefSum (sturmWord K S) m₁ ≤ S₀ - 1 := by
        rw [prefSum_sturmWord_w270 K S (by omega) m₂ (le_of_lt hm2_lt),
          prefSum_sturmWord_w270 K S (by omega) m₁ (by omega)]
        have hrew1 : (m₂ * S) / K = (m₂ * S₀) / K₀ := by
          rw [hS_eq, hK_eq, ← mul_assoc, mul_comm m₂ g, mul_assoc, Nat.mul_div_mul_left _ _ (by omega)]
        have hrew2 : (m₁ * S) / K = (m₁ * S₀) / K₀ := by
          rw [hS_eq, hK_eq, ← mul_assoc, mul_comm m₁ g, mul_assoc, Nat.mul_div_mul_left _ _ (by omega)]
        rw [hrew1, hrew2]
        have hdiv1 := Nat.div_add_mod (m₁ * S₀) K₀
        have hmod1 := Nat.mod_lt (m₁ * S₀) (by omega : 0 < K₀)
        have hle2 := Nat.mul_div_le (m₂ * S₀) K₀
        have hm2_eq : m₂ * S₀ = m₁ * S₀ + d * S₀ := by rw [← Nat.add_mul]; congr 1; omega
        have hdS_le : d * S₀ + S₀ ≤ K₀ * S₀ := by
          have : d + 1 ≤ K₀ := hd_lt
          nlinarith only [this, hS₀_ge3]
        have hlt : K₀ * ((m₂ * S₀) / K₀) < K₀ * ((m₁ * S₀) / K₀ + S₀) := by
          rw [mul_add]; linarith only [hdiv1, hmod1, hle2, hm2_eq, hdS_le, hS₀_gt_K₀]
        have hdiv_lt : (m₂ * S₀) / K₀ < (m₁ * S₀) / K₀ + S₀ := Nat.lt_of_mul_lt_mul_left hlt; omega
      rcases hσ1 with rfl | rfl <;> rcases hσ2 with rfl | rfl
      · exact hkill_lt_K0 d ΔA 1 1 hΔA_pos (Or.inl rfl) (Or.inl rfl) hΦ_dvd_fwd (by omega)
          (Or.inl (by dsimp [ΔA, A₁, A₂]; omega))
      · exact hkill_lt_K0 d ΔA 1 (-1) hΔA_pos (Or.inl rfl) (Or.inr rfl) hΦ_dvd_fwd (by omega)
          (Or.inl (by dsimp [ΔA, A₁, A₂]; omega))
      · exact hkill_lt_K0 d ΔA (-1) 1 hΔA_pos (Or.inr rfl) (Or.inl rfl) hΦ_dvd_fwd (by omega)
          (Or.inr ⟨by dsimp [ΔA, A₁, A₂]; omega, by norm_num⟩)
      · exact hkill_lt_K0 d ΔA (-1) (-1) hΔA_pos (Or.inr rfl) (Or.inr rfl) hΦ_dvd_fwd (by omega)
          (Or.inl (by dsimp [ΔA, A₁, A₂]; omega))
    · -- `d = K₀`: `m₂ = m₁ + K₀` and `A₂⁰ = A₁⁰ + S₀` identically!
      have hA0_eq : prefSum (sturmWord K S) m₂ = prefSum (sturmWord K S) m₁ + S₀ := by
        rw [prefSum_sturmWord_w270 K S (by omega) m₂ (le_of_lt hm2_lt),
          prefSum_sturmWord_w270 K S (by omega) m₁ (by omega)]
        have hrew1 : (m₂ * S) / K = (m₂ * S₀) / K₀ := by
          rw [hS_eq, hK_eq, ← mul_assoc, mul_comm m₂ g, mul_assoc, Nat.mul_div_mul_left _ _ (by omega)]
        have hrew2 : (m₁ * S) / K = (m₁ * S₀) / K₀ := by
          rw [hS_eq, hK_eq, ← mul_assoc, mul_comm m₁ g, mul_assoc, Nat.mul_div_mul_left _ _ (by omega)]
        rw [hrew1, hrew2, show m₂ = m₁ + K₀ by omega, add_mul, Nat.add_mul_div_left _ _ (by omega)]
      have hkill_same_sign : σ₁ = σ₂ → False := by
        intro hseq
        apply hprim K₀ (by omega) (by omega) (by rw [hK_eq]; exact dvd_mul_left K₀ g)
        have hps_shift : ∀ j : ℕ, j ≤ K →
            prefSum w₂ ((j + K₀) % K) + (if K ≤ j + K₀ then S else 0) = prefSum w₂ j + S₀ := by
          intro j hj
          have hA0_sh : ∀ t : ℕ, t ≤ K →
              prefSum (sturmWord K S) ((t + K₀) % K) + (if K ≤ t + K₀ then S else 0) =
                prefSum (sturmWord K S) t + S₀ := by
            intro t ht
            rw [prefSum_sturmWord_w270 K S (by omega) ((t + K₀) % K) (le_of_lt (Nat.mod_lt _ (by omega))),
              prefSum_sturmWord_w270 K S (by omega) t ht]
            have hrew : ∀ u, (u * S) / K = (u * S₀) / K₀ := fun u => by
              rw [hS_eq, hK_eq, ← mul_assoc, mul_comm u g, mul_assoc, Nat.mul_div_mul_left _ _ (by omega)]
            rw [hrew, hrew]
            split_ifs with hge
            · have hmod : (t + K₀) % K = t - K₀ := by
                have h1 : t + K₀ = K + (t - K₀) := by omega
                rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [hmod]
              have hdiv : (t * S₀) / K₀ = ((t - K₀) * S₀) / K₀ + S₀ := by
                have ht1 : t = (t - K₀) + K₀ := by omega
                conv_lhs => rw [ht1, add_mul, Nat.add_mul_div_left _ _ (by omega)]
              rw [hdiv]; omega
            · rw [Nat.mod_eq_of_lt (by omega), add_zero, add_mul, Nat.add_mul_div_left _ _ (by omega)]
          have hsh := hA0_sh j hj
          have hmod_val : (j + K₀) % K = if j + K₀ < K then j + K₀ else j - K₀ := by
            split_ifs with hlt
            · exact Nat.mod_eq_of_lt hlt
            · have h1 : j + K₀ = K + (j - K₀) := by omega
              rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hiff : ((j + K₀) % K = m₁ ∨ (j + K₀) % K = m₂) ↔ (j = m₁ ∨ j = m₂) := by
            rw [hmod_val]; split_ifs <;> omega
          by_cases hjm : j = m₁ ∨ j = m₂
          · have h1 : (j + K₀) % K = m₁ ∨ (j + K₀) % K = m₂ := hiff.mpr hjm
            rcases hjm with rfl | rfl <;> rcases h1 with h1 | h1 <;> rw [h1] at hsh ⊢ <;>
              (rcases hσ1 with h1' | h1' <;> omega)
          · have h1 : (j + K₀) % K ≠ m₁ ∧ (j + K₀) % K ≠ m₂ := by omega
            rw [hne_ps _ (le_of_lt (Nat.mod_lt _ (by omega))) h1.1 h1.2,
              hne_ps j hj (by omega) (by omega)]
            exact hsh
        ext j
        have hsucc_w : ∀ t : ℕ, (ht : t < K) → w₂ ⟨t, ht⟩ = prefSum w₂ (t + 1) - prefSum w₂ t := by
          intro t ht
          have hsucc : prefSum w₂ (t + 1) = prefSum w₂ t + w₂ ⟨t, ht⟩ := by
            unfold prefSum
            have hflt : (Finset.univ.filter (fun x : Fin K => x.val < t + 1)) =
                insert ⟨t, ht⟩ (Finset.univ.filter (fun x : Fin K => x.val < t)) := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
              omega
            rw [hflt, Finset.sum_insert (by simp)]; ring
          omega
        unfold rotWord
        rw [hsucc_w ((j.val + K₀) % K) (Nat.mod_lt _ (by omega)), hsucc_w j.val j.isLt]
        have hs1 := hps_shift j.val (le_of_lt j.isLt)
        have hs2 := hps_shift (j.val + 1) j.isLt
        by_cases hwrap : j.val + K₀ + 1 = K
        · have hmod0 : (j.val + K₀) % K = K - 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hmod1 : (j.val + 1 + K₀) % K = 0 := by
            rw [show j.val + 1 + K₀ = K by omega, Nat.mod_self]
          rw [hmod0, show K - 1 + 1 = K by omega, hS_w2]
          rw [hmod1] at hs2
          have hp0 : prefSum w₂ 0 = 0 := by simp [prefSum]
          rw [hp0, ite_eq_left (by omega)] at hs2
          rw [hmod0, ite_eq_right (by omega), add_zero] at hs1
          omega
        · have hmod_succ : (j.val + 1 + K₀) % K = (j.val + K₀) % K + 1 := by
            by_cases hlt : j.val + K₀ < K
            · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega
            · have h1 : j.val + K₀ = K + (j.val + K₀ - K) := by omega
              have h2 : j.val + 1 + K₀ = K + (j.val + K₀ - K + 1) := by omega
              rw [h1, h2, Nat.add_mod_left, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega)]
          rw [← hmod_succ]
          by_cases hlt : j.val + K₀ < K
          · rw [ite_eq_right (by omega), add_zero] at hs1
            rw [ite_eq_right (by omega), add_zero] at hs2
            omega
          · rw [ite_eq_left (by omega)] at hs1
            rw [ite_eq_left (by omega)] at hs2
            omega
      rcases hσ1 with rfl | rfl <;> rcases hσ2 with rfl | rfl
      · exact hkill_same_sign rfl
      · -- `σ₁ = 1, σ₂ = -1`: `ΔA = S₀ - 1`, `|3^K₀ - 2^(S₀-1)| < Φ`.
        have hΔA_eq : ΔA = S₀ - 1 := by dsimp [ΔA, A₁, A₂]; omega
        rw [hd_eq, hΔA_eq] at hΦ_dvd_fwd
        have hne := hodd_ne0 K₀ (S₀ - 1) 1 (-1) (by omega) (Or.inl rfl) (Or.inr rfl)
        have habs_ge : Φ ≤ Int.natAbs ((1 : ℤ) * (3 : ℤ) ^ K₀ + (-1 : ℤ) * (2 : ℤ) ^ (S₀ - 1)) :=
          Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natCast_dvd.mp hΦ_dvd_fwd)
        have h2lt : (2 : ℤ) ^ (S₀ - 1) < (2 : ℤ) ^ S₀ := by
          exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (by omega : S₀ - 1 < S₀)
        have h1 : |(1 : ℤ) * (3 : ℤ) ^ K₀ + (-1 : ℤ) * (2 : ℤ) ^ (S₀ - 1)| < (3 : ℤ) ^ K₀ + (2 : ℤ) ^ S₀ := by
          have h3ge : (1 : ℤ) ≤ (3 : ℤ) ^ K₀ := one_le_pow₀ (by norm_num)
          have h2ge : (1 : ℤ) ≤ (2 : ℤ) ^ (S₀ - 1) := one_le_pow₀ (by norm_num)
          rw [abs_lt]; constructor <;> linarith
        have habs_lt : Int.natAbs ((1 : ℤ) * (3 : ℤ) ^ K₀ + (-1 : ℤ) * (2 : ℤ) ^ (S₀ - 1)) < 3 ^ K₀ + 2 ^ S₀ := by
          have hcast : ((Int.natAbs ((1 : ℤ) * (3 : ℤ) ^ K₀ + (-1 : ℤ) * (2 : ℤ) ^ (S₀ - 1)) : ℕ) : ℤ) <
              ((3 ^ K₀ + 2 ^ S₀ : ℕ) : ℤ) := by
            rw [Int.natCast_natAbs]; push_cast; exact h1
          exact_mod_cast hcast
        omega
      · -- `σ₁ = -1, σ₂ = 1`: `2^(S₀+1) - 3^K₀ = 2 * Φ - 3^(K₀+1) ⇒ Φ ∣ 3^(K₀+1)`, impossible!
        have hΔA_eq : ΔA = S₀ + 1 := by dsimp [ΔA, A₁, A₂]; omega
        rw [hd_eq, hΔA_eq] at hΦ_dvd_fwd
        have hid : (3 : ℤ) ^ (K₀ + 1) = 2 * (Φ : ℤ) - ((-1 : ℤ) * (3 : ℤ) ^ K₀ + (1 : ℤ) * (2 : ℤ) ^ (S₀ + 1)) := by
          rw [hΦ_eq]; push_cast; rw [pow_succ, pow_succ]; ring
        have hΦ_dvd_3 : (Φ : ℤ) ∣ (3 : ℤ) ^ (K₀ + 1) := by
          rw [hid]; exact dvd_sub (dvd_mul_left _ _) hΦ_dvd_fwd
        have hΦ_dvd_3n : Φ ∣ 3 ^ (K₀ + 1) := by exact_mod_cast hΦ_dvd_3
        have h1 : Φ = 1 := Nat.dvd_one.mp ((hΦ_cop3.pow_right (K₀ + 1)).gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hΦ_dvd_3n)
        omega
      · exact hkill_same_sign rfl
    · -- `d > K₀`: use `(K - d, S - ΔA)` with `K - d ≤ K₀ - 1` and `S - (A₂⁰ - A₁⁰) ≤ S₀ - 1`.
      have hA0_ge : S₀ + 1 ≤ prefSum (sturmWord K S) m₂ - prefSum (sturmWord K S) m₁ := by
        rw [prefSum_sturmWord_w270 K S (by omega) m₂ (le_of_lt hm2_lt),
          prefSum_sturmWord_w270 K S (by omega) m₁ (by omega)]
        have hrew1 : (m₂ * S) / K = (m₂ * S₀) / K₀ := by
          rw [hS_eq, hK_eq, ← mul_assoc, mul_comm m₂ g, mul_assoc, Nat.mul_div_mul_left _ _ (by omega)]
        have hrew2 : (m₁ * S) / K = (m₁ * S₀) / K₀ := by
          rw [hS_eq, hK_eq, ← mul_assoc, mul_comm m₁ g, mul_assoc, Nat.mul_div_mul_left _ _ (by omega)]
        rw [hrew1, hrew2]
        have hle1 := Nat.mul_div_le (m₁ * S₀) K₀
        have hdiv2 := Nat.div_add_mod (m₂ * S₀) K₀
        have hmod2 := Nat.mod_lt (m₂ * S₀) (by omega : 0 < K₀)
        have hm2_eq : m₂ * S₀ = m₁ * S₀ + d * S₀ := by rw [← Nat.add_mul]; congr 1; omega
        have hdS_ge : K₀ * S₀ + S₀ ≤ d * S₀ := by
          have : K₀ + 1 ≤ d := hd_gt
          nlinarith only [this, hS₀_gt_K₀]
        have hlt : K₀ * ((m₁ * S₀) / K₀ + S₀) < K₀ * ((m₂ * S₀) / K₀) := by
          rw [mul_add]; linarith only [hle1, hdiv2, hmod2, hm2_eq, hdS_ge, hS₀_gt_K₀]
        have hdiv_lt : (m₁ * S₀) / K₀ + S₀ < (m₂ * S₀) / K₀ := Nat.lt_of_mul_lt_mul_left hlt; omega
      rcases hσ1 with rfl | rfl <;> rcases hσ2 with rfl | rfl
      · exact hkill_lt_K0 (K - d) (S - ΔA) 1 1 hS_sub_ΔA_pos (Or.inl rfl) (Or.inl rfl) hΦ_dvd_bwd
          (by omega) (Or.inl (by dsimp [ΔA, A₁, A₂]; omega))
      · exact hkill_lt_K0 (K - d) (S - ΔA) (-1) 1 hS_sub_ΔA_pos (Or.inr rfl) (Or.inl rfl) hΦ_dvd_bwd
          (by omega) (Or.inr ⟨by dsimp [ΔA, A₁, A₂]; omega, by norm_num⟩)
      · exact hkill_lt_K0 (K - d) (S - ΔA) 1 (-1) hS_sub_ΔA_pos (Or.inl rfl) (Or.inr rfl) hΦ_dvd_bwd
          (by omega) (Or.inl (by dsimp [ΔA, A₁, A₂]; omega))
      · exact hkill_lt_K0 (K - d) (S - ΔA) (-1) (-1) hS_sub_ΔA_pos (Or.inr rfl) (Or.inr rfl) hΦ_dvd_bwd
          (by omega) (Or.inl (by dsimp [ΔA, A₁, A₂]; omega))

/-! ### Pillar 2, Theorem 6: Universal All-`r` Continued-Fraction Convergent Gap Theorem -/

/-- Distance from a real number `x` to the nearest integer: `|x - round x|`. -/
noncomputable def distInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

private lemma distInt_le_abs_sub_int (x : ℝ) (n : ℤ) : distInt x ≤ |x - (n : ℝ)| := by
  unfold distInt
  have h1 := abs_sub_round x
  have h2 : |x - (round x : ℝ)| ≤ |x - (n : ℝ)| := by
    by_cases h : |x - (n : ℝ)| < 1 / 2
    · have hr : round x = n := by
        rw [round_eq]
        have hlt1 : (n : ℝ) ≤ x + 1 / 2 := by rw [abs_lt] at h; linarith
        have hlt2 : x + 1 / 2 < (n : ℝ) + 1 := by rw [abs_lt] at h; linarith
        exact Int.floor_eq_iff.mpr ⟨hlt1, hlt2⟩
      rw [hr]
    · push Not at h; linarith
  exact h2

private lemma cf_gap_euclidean_step (r K h₁ : ℕ) (hr : 1 ≤ r) (hK : 5 * r < K)
    (q_prev q_curr p_prev p_curr e_prev e_curr : ℕ) (sgn : ℤ)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hinv_K : q_curr * e_prev + q_prev * e_curr = K)
    (hinv_curr : (q_curr : ℤ) * (h₁ : ℤ) - (p_curr : ℤ) * (K : ℤ) = sgn * (e_curr : ℤ))
    (hinv_prev : (q_prev : ℤ) * (h₁ : ℤ) - (p_prev : ℤ) * (K : ℤ) = -sgn * (e_prev : ℤ))
    (hq_pos : 1 ≤ q_curr) (hq_le : q_curr ≤ 3 * r) (he_le : e_curr ≤ e_prev) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
      1 / ((r : ℝ) + (t : ℝ)) - distInt ((t : ℝ) * (h₁ : ℝ) / (K : ℝ)) ≥ 1 / (66 * (r : ℝ)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  by_cases he0 : e_curr = 0
  · refine ⟨q_curr, hq_pos, by omega, ?_⟩
    have hdist0 : distInt ((q_curr : ℝ) * (h₁ : ℝ) / (K : ℝ)) ≤ 0 := by
      calc distInt ((q_curr : ℝ) * (h₁ : ℝ) / (K : ℝ))
          ≤ |(q_curr : ℝ) * (h₁ : ℝ) / (K : ℝ) - (p_curr : ℝ)| :=
            distInt_le_abs_sub_int _ (p_curr : ℤ)
        _ = 0 := by
            have hzeq : (q_curr : ℝ) * (h₁ : ℝ) - (p_curr : ℝ) * (K : ℝ) = 0 := by
              have : (q_curr : ℤ) * (h₁ : ℤ) - (p_curr : ℤ) * (K : ℤ) = 0 := by rw [hinv_curr, he0]; simp
              exact_mod_cast this
            have hdiv : (q_curr : ℝ) * (h₁ : ℝ) / (K : ℝ) - (p_curr : ℝ) = 0 := by
              rw [sub_eq_zero, div_eq_iff hK_pos.ne']; linarith
            rw [hdiv, abs_zero]
    have h1 : 1 / (66 * (r : ℝ)) ≤ 1 / ((r : ℝ) + (q_curr : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by
        have : (q_curr : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast hq_le
        linarith)
    linarith
  · have he_pos : 0 < e_curr := Nat.pos_of_ne_zero he0
    set c : ℕ := e_prev / e_curr
    have hc_ge1 : 1 ≤ c := Nat.div_pos he_le he_pos
    set e_next : ℕ := e_prev % e_curr
    have he_next_lt : e_next < e_curr := Nat.mod_lt e_prev he_pos
    set q_next : ℕ := c * q_curr + q_prev
    set p_next : ℕ := c * p_curr + p_prev
    have hdiv_e : c * e_curr + e_next = e_prev := by
      dsimp only [c, e_next]; rw [mul_comm]; exact Nat.div_add_mod e_prev e_curr
    have hinv_K_next : q_next * e_curr + q_curr * e_next = K := by
      dsimp only [q_next]
      calc (c * q_curr + q_prev) * e_curr + q_curr * e_next
          = q_curr * (c * e_curr + e_next) + q_prev * e_curr := by ring
        _ = q_curr * e_prev + q_prev * e_curr := by rw [hdiv_e]
        _ = K := hinv_K
    have hinv_next : (q_next : ℤ) * (h₁ : ℤ) - (p_next : ℤ) * (K : ℤ) = (-sgn) * (e_next : ℤ) := by
      have hdiv_z : (c : ℤ) * (e_curr : ℤ) + (e_next : ℤ) = (e_prev : ℤ) := by exact_mod_cast hdiv_e
      dsimp only [q_next, p_next]; push_cast
      calc ((c : ℤ) * (q_curr : ℤ) + (q_prev : ℤ)) * (h₁ : ℤ) -
              ((c : ℤ) * (p_curr : ℤ) + (p_prev : ℤ)) * (K : ℤ)
          = (c : ℤ) * ((q_curr : ℤ) * (h₁ : ℤ) - (p_curr : ℤ) * (K : ℤ)) +
            ((q_prev : ℤ) * (h₁ : ℤ) - (p_prev : ℤ) * (K : ℤ)) := by ring
        _ = (c : ℤ) * (sgn * (e_curr : ℤ)) + (-sgn * (e_prev : ℤ)) := by rw [hinv_curr, hinv_prev]
        _ = (-sgn) * ((e_prev : ℤ) - (c : ℤ) * (e_curr : ℤ)) := by ring
        _ = (-sgn) * (e_next : ℤ) := by rw [← hdiv_z]; ring
    have hq_next_pos : 1 ≤ q_next := by nlinarith
    have hq_next_le_K : q_next ≤ K := by nlinarith
    by_cases hqn_le : q_next ≤ 3 * r
    · exact cf_gap_euclidean_step r K h₁ hr hK q_curr q_next p_curr p_next e_curr e_next (-sgn)
        (by rcases hsgn with rfl | rfl <;> [exact Or.inr rfl; exact Or.inl (by norm_num)])
        hinv_K_next hinv_next (by simpa using hinv_curr) hq_next_pos hqn_le (le_of_lt he_next_lt)
    · have hqn_gt : 3 * r < q_next := by omega
      by_cases hsubA : 3 * r + 2 * q_curr ≤ 2 * q_next
      · refine ⟨q_curr, hq_pos, by omega, ?_⟩
        have hdist_le : distInt ((q_curr : ℝ) * (h₁ : ℝ) / (K : ℝ)) ≤ 1 / (q_next : ℝ) := by
          have h1 : distInt ((q_curr : ℝ) * (h₁ : ℝ) / (K : ℝ)) ≤ (e_curr : ℝ) / (K : ℝ) := by
            calc distInt ((q_curr : ℝ) * (h₁ : ℝ) / (K : ℝ))
                ≤ |(q_curr : ℝ) * (h₁ : ℝ) / (K : ℝ) - (p_curr : ℝ)| :=
                  distInt_le_abs_sub_int _ (p_curr : ℤ)
              _ = (e_curr : ℝ) / (K : ℝ) := by
                  have hsub : (q_curr : ℝ) * (h₁ : ℝ) / (K : ℝ) - (p_curr : ℝ) =
                      (sgn : ℝ) * (e_curr : ℝ) / (K : ℝ) := by
                    have hz : (q_curr : ℝ) * (h₁ : ℝ) - (p_curr : ℝ) * (K : ℝ) = (sgn : ℝ) * (e_curr : ℝ) := by
                      exact_mod_cast hinv_curr
                    field_simp [hK_pos.ne']; linarith
                  rw [hsub, abs_div, abs_mul, abs_of_pos hK_pos]
                  rcases hsgn with rfl | rfl <;> simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) e_curr)]
          have h2 : (e_curr : ℝ) / (K : ℝ) ≤ 1 / (q_next : ℝ) := by
            rw [div_le_div_iff₀ hK_pos (by exact_mod_cast hq_next_pos), one_mul, mul_comm]
            exact_mod_cast (show q_next * e_curr ≤ K by omega)
          exact le_trans h1 h2
        have hqnR : (3 / 2 : ℝ) * (r : ℝ) + (q_curr : ℝ) ≤ (q_next : ℝ) := by
          have : 3 * (r : ℝ) + 2 * (q_curr : ℝ) ≤ 2 * (q_next : ℝ) := by exact_mod_cast hsubA
          linarith
        have hinv_le : 1 / (q_next : ℝ) ≤ 1 / ((3 / 2 : ℝ) * (r : ℝ) + (q_curr : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) hqnR
        have hqcR : (q_curr : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast hq_le
        have hgap : 1 / (66 * (r : ℝ)) ≤
            1 / ((r : ℝ) + (q_curr : ℝ)) - 1 / ((3 / 2 : ℝ) * (r : ℝ) + (q_curr : ℝ)) := by
          have hd1 : (0 : ℝ) < (r : ℝ) + (q_curr : ℝ) := by positivity
          have hd2 : (0 : ℝ) < (3 / 2 : ℝ) * (r : ℝ) + (q_curr : ℝ) := by positivity
          have hsub : 1 / ((r : ℝ) + (q_curr : ℝ)) - 1 / ((3 / 2 : ℝ) * (r : ℝ) + (q_curr : ℝ)) =
              ((r : ℝ) / 2) / (((r : ℝ) + (q_curr : ℝ)) * ((3 / 2 : ℝ) * (r : ℝ) + (q_curr : ℝ))) := by
            field_simp [hd1.ne', hd2.ne']; ring
          rw [hsub, div_le_div_iff₀ (by positivity) (mul_pos hd1 hd2)]
          nlinarith
        linarith
      · -- Subcase B: `3 * r < q_next` and `2 * q_next < 3 * r + 2 * q_curr`, so `q_curr > (3/2) r` and `q_next < (9/2) r`.
        have hqc_gt : 3 * r < 2 * q_curr := by omega
        have hqn_lt : 2 * q_next < 9 * r := by omega
        refine ⟨q_next, hq_next_pos, hq_next_le_K, ?_⟩
        by_cases hen0 : e_next = 0
        · have hdist0 : distInt ((q_next : ℝ) * (h₁ : ℝ) / (K : ℝ)) ≤ 0 := by
            calc distInt ((q_next : ℝ) * (h₁ : ℝ) / (K : ℝ))
                ≤ |(q_next : ℝ) * (h₁ : ℝ) / (K : ℝ) - (p_next : ℝ)| :=
                  distInt_le_abs_sub_int _ (p_next : ℤ)
              _ = 0 := by
                  have hzeq : (q_next : ℝ) * (h₁ : ℝ) - (p_next : ℝ) * (K : ℝ) = 0 := by
                    have : (q_next : ℤ) * (h₁ : ℤ) - (p_next : ℤ) * (K : ℤ) = 0 := by
                      rw [hinv_next, hen0]; simp
                    exact_mod_cast this
                  have hdiv : (q_next : ℝ) * (h₁ : ℝ) / (K : ℝ) - (p_next : ℝ) = 0 := by
                    rw [sub_eq_zero, div_eq_iff hK_pos.ne']; linarith
                  rw [hdiv, abs_zero]
          have h1 : 1 / (66 * (r : ℝ)) ≤ 1 / ((r : ℝ) + (q_next : ℝ)) :=
            one_div_le_one_div_of_le (by positivity) (by
              have : 2 * (q_next : ℝ) < 9 * (r : ℝ) := by exact_mod_cast hqn_lt
              linarith)
          linarith
        · have hen_pos : 0 < e_next := Nat.pos_of_ne_zero hen0
          set c₂ : ℕ := e_curr / e_next
          have hc2_ge1 : 1 ≤ c₂ := Nat.div_pos (le_of_lt he_next_lt) hen_pos
          set q_next2 : ℕ := c₂ * q_next + q_curr
          have hqn2_mul : q_next2 * e_next ≤ K := by
            have hdiv2 := Nat.div_add_mod e_curr e_next
            have h1 : q_next2 * e_next + q_next * (e_curr % e_next) = K := by
              dsimp only [q_next2, c₂]
              calc ((e_curr / e_next) * q_next + q_curr) * e_next + q_next * (e_curr % e_next)
                  = q_next * (e_next * (e_curr / e_next) + e_curr % e_next) + q_curr * e_next := by ring
                _ = q_next * e_curr + q_curr * e_next := by rw [hdiv2]
                _ = K := hinv_K_next
            omega
          have hqn2_pos : 1 ≤ q_next2 := by dsimp [q_next2]; nlinarith only [hc2_ge1, hq_next_pos]
          have hdist_le : distInt ((q_next : ℝ) * (h₁ : ℝ) / (K : ℝ)) ≤ 1 / (q_next2 : ℝ) := by
            have h1 : distInt ((q_next : ℝ) * (h₁ : ℝ) / (K : ℝ)) ≤ (e_next : ℝ) / (K : ℝ) := by
              calc distInt ((q_next : ℝ) * (h₁ : ℝ) / (K : ℝ))
                  ≤ |(q_next : ℝ) * (h₁ : ℝ) / (K : ℝ) - (p_next : ℝ)| :=
                    distInt_le_abs_sub_int _ (p_next : ℤ)
                _ = (e_next : ℝ) / (K : ℝ) := by
                    have hsub : (q_next : ℝ) * (h₁ : ℝ) / (K : ℝ) - (p_next : ℝ) =
                        ((-sgn : ℤ) : ℝ) * (e_next : ℝ) / (K : ℝ) := by
                      have hz : (q_next : ℝ) * (h₁ : ℝ) - (p_next : ℝ) * (K : ℝ) =
                          ((-sgn : ℤ) : ℝ) * (e_next : ℝ) := by exact_mod_cast hinv_next
                      field_simp [hK_pos.ne']; linarith
                    rw [hsub, abs_div, abs_mul, abs_of_pos hK_pos]
                    rcases hsgn with rfl | rfl <;> simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) e_next)]
            have h2 : (e_next : ℝ) / (K : ℝ) ≤ 1 / (q_next2 : ℝ) := by
              rw [div_le_div_iff₀ hK_pos (by exact_mod_cast hqn2_pos), one_mul, mul_comm]
              exact_mod_cast hqn2_mul
            exact le_trans h1 h2
          have hqn2_ge : (3 / 2 : ℝ) * (r : ℝ) + (q_next : ℝ) ≤ (q_next2 : ℝ) := by
            have h1 : q_next + q_curr ≤ q_next2 := by dsimp [q_next2]; nlinarith
            have h1R : (q_next : ℝ) + (q_curr : ℝ) ≤ (q_next2 : ℝ) := by exact_mod_cast h1
            have h2R : 3 * (r : ℝ) < 2 * (q_curr : ℝ) := by exact_mod_cast hqc_gt
            linarith
          have hinv_le : 1 / (q_next2 : ℝ) ≤ 1 / ((3 / 2 : ℝ) * (r : ℝ) + (q_next : ℝ)) :=
            one_div_le_one_div_of_le (by positivity) hqn2_ge
          have hqnR : (q_next : ℝ) ≤ (9 / 2 : ℝ) * (r : ℝ) := by
            have : 2 * (q_next : ℝ) < 9 * (r : ℝ) := by exact_mod_cast hqn_lt
            linarith
          have hgap : 1 / (66 * (r : ℝ)) ≤
              1 / ((r : ℝ) + (q_next : ℝ)) - 1 / ((3 / 2 : ℝ) * (r : ℝ) + (q_next : ℝ)) := by
            have hd1 : (0 : ℝ) < (r : ℝ) + (q_next : ℝ) := by positivity
            have hd2 : (0 : ℝ) < (3 / 2 : ℝ) * (r : ℝ) + (q_next : ℝ) := by positivity
            have hsub : 1 / ((r : ℝ) + (q_next : ℝ)) - 1 / ((3 / 2 : ℝ) * (r : ℝ) + (q_next : ℝ)) =
                ((r : ℝ) / 2) / (((r : ℝ) + (q_next : ℝ)) * ((3 / 2 : ℝ) * (r : ℝ) + (q_next : ℝ))) := by
              field_simp [hd1.ne', hd2.ne']; ring
            rw [hsub, div_le_div_iff₀ (by positivity) (mul_pos hd1 hd2)]
            nlinarith
          linarith
termination_by e_curr

/-- **Pillar 2, Theorem 6 (`theorem_universal_all_r_cf_convergent_gap`).**
Universal all-`r` continued-fraction convergent gap theorem: for EVERY `r ≥ 1`, `K > 5 * r`,
and `1 ≤ h₁ ≤ K / 2`, there exists a convergent denominator `t` (`1 ≤ t ≤ K`) satisfying
`1 / (r + t : ℝ) - distInt ((t : ℝ) * (h₁ : ℝ) / (K : ℝ)) ≥ 1 / (66 * r : ℝ)`. -/
theorem theorem_universal_all_r_cf_convergent_gap
    (r K h₁ : ℕ) (hr : 1 ≤ r) (hK : 5 * r < K) (hh1_lo : 1 ≤ h₁) (hh1_hi : h₁ ≤ K / 2) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
      1 / ((r : ℝ) + (t : ℝ)) - distInt ((t : ℝ) * (h₁ : ℝ) / (K : ℝ)) ≥ 1 / (66 * (r : ℝ)) := by
  have _ := hh1_lo
  exact cf_gap_euclidean_step r K h₁ hr hK 0 1 1 0 K h₁ 1 (Or.inl rfl)
    (by simp) (by simp) (by simp) le_rfl (by omega) (by omega)

end Pillar2AllDeltaAndAllRCycles

/-! ============================================================================================
## PILLAR 3 — EXACT `SOL` BINARY-MARTINGALE SPINE, NEAR-`2^L` CLIPPING FROBENIUS COLLAPSE,
## AND ZERO-COLLISION ODD-HAAR `cos²` PRODUCT IDENTITY
============================================================================================ -/

section Pillar3SOLMartingaleClippingAndOddHaarCosSq

open Collatz.Wave269

/-- Additive torus character `e(x) = exp(2π i x)`. -/
noncomputable def eTorusW270 (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

private lemma eTorusW270_zero : eTorusW270 0 = 1 := by
  unfold eTorusW270; simp

private lemma eTorusW270_add (x y : ℝ) : eTorusW270 (x + y) = eTorusW270 x * eTorusW270 y := by
  unfold eTorusW270; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma eTorusW270_int (k : ℤ) : eTorusW270 (k : ℝ) = 1 := by
  unfold eTorusW270
  have : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

private lemma eTorusW270_add_int (x : ℝ) (k : ℤ) : eTorusW270 (x + (k : ℝ)) = eTorusW270 x := by
  rw [eTorusW270_add, eTorusW270_int, mul_one]

private lemma eTorusW270_neg_odd_half (k : ℕ) (hk : Odd k) : eTorusW270 (-((k : ℝ) / 2)) = -1 := by
  rcases hk with ⟨m, rfl⟩
  have hrew : -(((2 * m + 1 : ℕ) : ℝ) / 2) = -(1 / 2 : ℝ) + ((-(m : ℤ) : ℤ) : ℝ) := by
    push_cast; ring
  rw [hrew, eTorusW270_add_int]
  unfold eTorusW270
  have : 2 * (Real.pi : ℂ) * Complex.I * ((-(1 / 2 : ℝ) : ℝ) : ℂ) = -((Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

private lemma normSq_eTorusW270 (x : ℝ) : Complex.normSq (eTorusW270 x) = 1 := by
  unfold eTorusW270
  have : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num

/-! ### Pillar 3, Theorem 7: Exact `SOL` Binary-Martingale Spine, Fourier Persistence, & 1-Step Entropy Increment -/

/-- Exact 1-step weighted unilateral shift `U₁(φ) = 2^{-1/2} (I + S_φ)` on `Fin (L + 1) → ℂ`. -/
noncomputable def solStepU {L : ℕ} (φ : ℝ) (v : Fin (L + 1) → ℂ) (s : Fin (L + 2)) : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) *
    ((if h : s.val < L + 1 then v ⟨s.val, h⟩ else 0) +
     (if h : 0 < s.val then eTorusW270 (-((3 : ℝ) ^ (s.val - 1)) * φ) * v ⟨s.val - 1, by omega⟩ else 0))

/-- Recursive `SOL` state vector `v^{(L)}(φ) = U₁^{(L)}(φ) e₀ ∈ ℂ^{L + 1}`. -/
noncomputable def solVec : (L : ℕ) → ℝ → (Fin (L + 1) → ℂ)
  | 0, _ => fun _ => 1
  | L + 1, φ => solStepU φ (solVec L (2 * φ))

/-- `SOL` density `f_L(φ) = ‖v^{(L)}(φ)‖₂²`. -/
noncomputable def solDensity (L : ℕ) (φ : ℝ) : ℝ :=
  ∑ s : Fin (L + 1), Complex.normSq (solVec L φ s)

/-- Exact 1-step cross-correlation `r_L(ψ) = Re⟨v^{(L)}(ψ), S_{ψ/2} v^{(L)}(ψ)⟩ / f_L(ψ) ∈ [-1, 1]`. -/
noncomputable def solDriftR (L : ℕ) (ψ : ℝ) : ℝ :=
  if solDensity L ψ = 0 then 0
  else
    (∑ s : Fin L,
      (star (solVec L ψ ⟨s.val + 1, by omega⟩) *
        (eTorusW270 (-((3 : ℝ) ^ s.val) * (ψ / 2)) * solVec L ψ ⟨s.val, by omega⟩)).re) /
      solDensity L ψ

/-- Binary KL increment `Φ(r) = ((1 + r) log(1 + r) + (1 - r) log(1 - r)) / 2`. -/
noncomputable def solPhi (r : ℝ) : ℝ :=
  ((1 + r) * Real.log (1 + r) + (1 - r) * Real.log (1 - r)) / 2

/-- Exact `2^N`-dyadic-grid Fourier coefficient `f̂_{N, L}(m)`. -/
noncomputable def solFourierGrid (N L : ℕ) (m : ℤ) : ℂ :=
  ((1 / (2 ^ N : ℝ) : ℝ) : ℂ) *
    ∑ j : Fin (2 ^ N), (solDensity L ((j.val : ℝ) / (2 ^ N : ℝ)) : ℂ) *
      eTorusW270 (-(m : ℝ) * ((j.val : ℝ) / (2 ^ N : ℝ)))

/-- Exact `2^N`-dyadic-grid size-biased entropy `H_{N, L} = (1 / 2^N) ∑ f_L log f_L`. -/
noncomputable def solEntropyGrid (N L : ℕ) : ℝ :=
  (1 / (2 ^ N : ℝ)) *
    ∑ j : Fin (2 ^ N),
      solDensity L ((j.val : ℝ) / (2 ^ N : ℝ)) * Real.log (solDensity L ((j.val : ℝ) / (2 ^ N : ℝ)))

private lemma solVec_add_one (L : ℕ) (φ : ℝ) : solVec L (φ + 1) = solVec L φ := by
  induction L generalizing φ with
  | zero => rfl
  | succ L ih =>
    have hrec : solVec L (2 * (φ + 1)) = solVec L (2 * φ) := by
      rw [show 2 * (φ + 1) = (2 * φ + 1) + 1 by ring, ih, ih]
    rw [solVec, solVec, hrec]
    ext s
    dsimp only [solStepU]
    refine congrArg (((1 / Real.sqrt 2 : ℝ) : ℂ) * ·) (congrArg (_ + ·) ?_)
    by_cases h0 : 0 < s.val
    · simp only [h0, ↓reduceDIte]
      have harg : -((3 : ℝ) ^ (s.val - 1)) * (φ + 1) =
          -((3 : ℝ) ^ (s.val - 1)) * φ + (((-(3 ^ (s.val - 1) : ℤ) : ℤ) : ℝ)) := by push_cast; ring
      rw [harg, eTorusW270_add_int]
    · simp [h0]

private lemma solDensity_nonneg (L : ℕ) (φ : ℝ) : 0 ≤ solDensity L φ :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private lemma solStepU_half_shift (L : ℕ) (ψ : ℝ) (s : Fin (L + 2)) :
    solVec (L + 1) (ψ / 2) s =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((if h : s.val < L + 1 then solVec L ψ ⟨s.val, h⟩ else 0) +
         (if h : 0 < s.val then
            eTorusW270 (-((3 : ℝ) ^ (s.val - 1)) * (ψ / 2)) * solVec L ψ ⟨s.val - 1, by omega⟩
          else 0)) ∧
    solVec (L + 1) ((ψ + 1) / 2) s =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((if h : s.val < L + 1 then solVec L ψ ⟨s.val, h⟩ else 0) -
         (if h : 0 < s.val then
            eTorusW270 (-((3 : ℝ) ^ (s.val - 1)) * (ψ / 2)) * solVec L ψ ⟨s.val - 1, by omega⟩
          else 0)) := by
  constructor
  · simp only [solVec, solStepU, show 2 * (ψ / 2) = ψ by ring]
  · simp only [solVec, solStepU, show 2 * ((ψ + 1) / 2) = ψ + 1 by ring, solVec_add_one]
    congr 1
    by_cases h0 : 0 < s.val
    · simp only [h0, ↓reduceDIte]
      have harg : -((3 : ℝ) ^ (s.val - 1)) * ((ψ + 1) / 2) =
          -((3 : ℝ) ^ (s.val - 1)) * (ψ / 2) + -(((3 ^ (s.val - 1) : ℕ) : ℝ) / 2) := by
        push_cast; ring
      rw [harg, eTorusW270_add, eTorusW270_neg_odd_half (3 ^ (s.val - 1)) (Odd.pow ⟨1, by norm_num⟩)]
      ring
    · simp [h0]

private lemma solDensity_step_identities (L : ℕ) (ψ : ℝ) :
    solDensity (L + 1) (ψ / 2) = solDensity L ψ * (1 + solDriftR L ψ) ∧
    solDensity (L + 1) ((ψ + 1) / 2) = solDensity L ψ * (1 - solDriftR L ψ) ∧
    -1 ≤ solDriftR L ψ ∧ solDriftR L ψ ≤ 1 := by
  let a : Fin (L + 2) → ℂ := fun s => if h : s.val < L + 1 then solVec L ψ ⟨s.val, h⟩ else 0
  let b : Fin (L + 2) → ℂ := fun s =>
    if h : 0 < s.val then
      eTorusW270 (-((3 : ℝ) ^ (s.val - 1)) * (ψ / 2)) * solVec L ψ ⟨s.val - 1, by omega⟩
    else 0
  have ha_sq : ∑ s : Fin (L + 2), Complex.normSq (a s) = solDensity L ψ := by
    rw [Fin.sum_univ_castSucc]
    have hlast : a (Fin.last (L + 1)) = 0 := by dsimp [a]; simp
    rw [hlast, map_zero, add_zero]
    unfold solDensity
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp [a]; simp [s.isLt]
  have hb_sq : ∑ s : Fin (L + 2), Complex.normSq (b s) = solDensity L ψ := by
    rw [Fin.sum_univ_succ]
    have hzero : b 0 = 0 := by dsimp [b]
    rw [hzero, map_zero, zero_add]
    unfold solDensity
    refine Finset.sum_congr rfl fun s _ => ?_
    have hb_eq : b s.succ = eTorusW270 (-((3 : ℝ) ^ s.val) * (ψ / 2)) * solVec L ψ s := by
      dsimp [b]
    rw [hb_eq, map_mul, normSq_eTorusW270, one_mul]
  let cross : ℝ := ∑ s : Fin L,
    (star (solVec L ψ ⟨s.val + 1, by omega⟩) *
      (eTorusW270 (-((3 : ℝ) ^ s.val) * (ψ / 2)) * solVec L ψ ⟨s.val, by omega⟩)).re
  have hcross_eq : ∑ s : Fin (L + 2), (star (a s) * b s).re = cross := by
    rw [Fin.sum_univ_succ]
    have h0 : b 0 = 0 := by dsimp [b]
    rw [h0, mul_zero, Complex.zero_re, zero_add, Fin.sum_univ_castSucc]
    have hl : a (Fin.last L).succ = 0 := by dsimp [a]; simp
    rw [hl, star_zero, zero_mul, Complex.zero_re, add_zero]
    refine Finset.sum_congr rfl fun s _ => ?_
    have ha_eq : a s.castSucc.succ = solVec L ψ ⟨s.val + 1, by omega⟩ := by
      dsimp [a]; have hlt : s.val + 1 < L + 1 := by omega
      simp [hlt]
    have hb_eq : b s.castSucc.succ =
        eTorusW270 (-((3 : ℝ) ^ s.val) * (ψ / 2)) * solVec L ψ ⟨s.val, by omega⟩ := by
      dsimp [b]
    rw [ha_eq, hb_eq]
  have hnorm_pm : ∀ (z w : ℂ), Complex.normSq (z + w) =
      Complex.normSq z + Complex.normSq w + 2 * (star z * w).re ∧
      Complex.normSq (z - w) =
      Complex.normSq z + Complex.normSq w - 2 * (star z * w).re := by
    intro z w
    constructor <;> (simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im]; ring)
  have hsq_half : Complex.normSq (((1 / Real.sqrt 2 : ℝ) : ℂ)) = 1 / 2 := by
    rw [Complex.normSq_ofReal, ← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hplus : solDensity (L + 1) (ψ / 2) = solDensity L ψ + cross := by
    conv_lhs => unfold solDensity
    have h1 : ∀ s : Fin (L + 2), Complex.normSq (solVec (L + 1) (ψ / 2) s) =
        (1 / 2 : ℝ) * (Complex.normSq (a s) + Complex.normSq (b s) + 2 * (star (a s) * b s).re) := by
      intro s; rw [(solStepU_half_shift L ψ s).1, map_mul, hsq_half, (hnorm_pm (a s) (b s)).1]
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ha_sq, hb_sq, hcross_eq]
    ring
  have hminus : solDensity (L + 1) ((ψ + 1) / 2) = solDensity L ψ - cross := by
    conv_lhs => unfold solDensity
    have h1 : ∀ s : Fin (L + 2), Complex.normSq (solVec (L + 1) ((ψ + 1) / 2) s) =
        (1 / 2 : ℝ) * (Complex.normSq (a s) + Complex.normSq (b s) - 2 * (star (a s) * b s).re) := by
      intro s; rw [(solStepU_half_shift L ψ s).2, map_mul, hsq_half, (hnorm_pm (a s) (b s)).2]
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ha_sq, hb_sq, hcross_eq]
    ring
  have hplus_nn : 0 ≤ solDensity L ψ + cross := hplus ▸ solDensity_nonneg (L + 1) (ψ / 2)
  have hminus_nn : 0 ≤ solDensity L ψ - cross := hminus ▸ solDensity_nonneg (L + 1) ((ψ + 1) / 2)
  by_cases hf0 : solDensity L ψ = 0
  · have hc0 : cross = 0 := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hplus, hf0, hc0]; ring
    · rw [hminus, hf0, hc0]; ring
    · unfold solDriftR; simp [hf0]
    · unfold solDriftR; simp [hf0]
  · have hf_pos : 0 < solDensity L ψ := lt_of_le_of_ne (solDensity_nonneg L ψ) (Ne.symm hf0)
    have hr_eq : solDriftR L ψ = cross / solDensity L ψ := by unfold solDriftR; simp [hf0, cross]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hplus, hr_eq]; field_simp [hf_pos.ne']
    · rw [hminus, hr_eq]; field_simp [hf_pos.ne']
    · rw [hr_eq, le_div_iff₀ hf_pos]; linarith
    · rw [hr_eq, div_le_iff₀ hf_pos]; linarith

private lemma pointwise_entropy_step_w270 {f r : ℝ} (hf : 0 ≤ f) (_hr1 : -1 ≤ r) (_hr2 : r ≤ 1) :
    ((f * (1 + r)) * Real.log (f * (1 + r)) + (f * (1 - r)) * Real.log (f * (1 - r))) / 2 =
      f * Real.log f + f * solPhi r := by
  unfold solPhi
  by_cases hf0 : f = 0
  · subst hf0; simp
  · have hf_pos : 0 < f := lt_of_le_of_ne hf (Ne.symm hf0)
    have hlog_p : (f * (1 + r)) * Real.log (f * (1 + r)) =
        f * (1 + r) * Real.log f + f * ((1 + r) * Real.log (1 + r)) := by
      by_cases h1 : 1 + r = 0
      · rw [h1]; simp
      · rw [Real.log_mul hf_pos.ne' h1]; ring
    have hlog_m : (f * (1 - r)) * Real.log (f * (1 - r)) =
        f * (1 - r) * Real.log f + f * ((1 - r) * Real.log (1 - r)) := by
      by_cases h1 : 1 - r = 0
      · rw [h1]; simp
      · rw [Real.log_mul hf_pos.ne' h1]; ring
    rw [hlog_p, hlog_m]; ring

/-- **Pillar 3, Theorem 7 (`theorem_sol_binary_martingale_and_fourier_proj`).**
For EVERY `L : ℕ`:
1. Exact binary-martingale identities `f_{L+1}(ψ/2) = f_L(ψ)(1 + r_L(ψ))`,
   `f_{L+1}((ψ+1)/2) = f_L(ψ)(1 - r_L(ψ))`, `r_L(ψ) ∈ [-1, 1]`, and
   `(f_{L+1}(ψ/2) + f_{L+1}((ψ+1)/2)) / 2 = f_L(ψ)`.
2. Exact Fourier persistence on every dyadic grid: `solFourierGrid (N + 1) (L + 1) (2 * m) = solFourierGrid N L m`.
3. Exact 1-step entropy increment on every dyadic grid:
   `solEntropyGrid (N + 1) (L + 1) - solEntropyGrid N L = (1 / 2^N) ∑_{j : Fin (2^N)} f_L(j/2^N) * solPhi(r_L(j/2^N))`. -/
theorem theorem_sol_binary_martingale_and_fourier_proj (L : ℕ) :
    (∀ ψ : ℝ,
      solDensity (L + 1) (ψ / 2) = solDensity L ψ * (1 + solDriftR L ψ) ∧
      solDensity (L + 1) ((ψ + 1) / 2) = solDensity L ψ * (1 - solDriftR L ψ) ∧
      -1 ≤ solDriftR L ψ ∧ solDriftR L ψ ≤ 1 ∧
      (solDensity (L + 1) (ψ / 2) + solDensity (L + 1) ((ψ + 1) / 2)) / 2 = solDensity L ψ) ∧
    (∀ (N : ℕ) (m : ℤ), solFourierGrid (N + 1) (L + 1) (2 * m) = solFourierGrid N L m) ∧
    (∀ N : ℕ, solEntropyGrid (N + 1) (L + 1) - solEntropyGrid N L =
      (1 / (2 ^ N : ℝ)) * ∑ j : Fin (2 ^ N),
        solDensity L ((j.val : ℝ) / (2 ^ N : ℝ)) * solPhi (solDriftR L ((j.val : ℝ) / (2 ^ N : ℝ)))) := by
  have hstep : ∀ ψ : ℝ,
      solDensity (L + 1) (ψ / 2) = solDensity L ψ * (1 + solDriftR L ψ) ∧
      solDensity (L + 1) ((ψ + 1) / 2) = solDensity L ψ * (1 - solDriftR L ψ) ∧
      -1 ≤ solDriftR L ψ ∧ solDriftR L ψ ≤ 1 ∧
      (solDensity (L + 1) (ψ / 2) + solDensity (L + 1) ((ψ + 1) / 2)) / 2 = solDensity L ψ := by
    intro ψ
    obtain ⟨h1, h2, h3, h4⟩ := solDensity_step_identities L ψ
    exact ⟨h1, h2, h3, h4, by rw [h1, h2]; ring⟩
  -- Helper to split `∑ j : Fin (2^(N+1))` into paired `(j, j + 2^N)` over `Fin (2^N)`.
  have hpair_C : ∀ (N : ℕ) (g : Fin (2 ^ (N + 1)) → ℂ),
      ∑ j : Fin (2 ^ (N + 1)), g j =
        ∑ k : Fin (2 ^ N), (g ⟨k.val, by rw [pow_succ]; omega⟩ + g ⟨k.val + 2 ^ N, by rw [pow_succ]; omega⟩) := by
    intro N g
    have hpow : 2 ^ (N + 1) = 2 ^ N + 2 ^ N := by rw [pow_succ]; ring
    rw [Finset.sum_add_distrib]
    have h1 := Fin.sum_univ_add (a := 2 ^ N) (b := 2 ^ N) (fun x : Fin (2 ^ N + 2 ^ N) => g (Fin.cast hpow.symm x))
    have h2 : ∑ x : Fin (2 ^ N + 2 ^ N), g (Fin.cast hpow.symm x) = ∑ j : Fin (2 ^ (N + 1)), g j :=
      Fintype.sum_equiv (finCongr hpow.symm) _ _ (fun _ => rfl)
    rw [← h2, h1]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun k _ => ?_
      exact congrArg g (Fin.ext (by simp [Fin.castAdd]))
    · refine Finset.sum_congr rfl fun k _ => ?_
      exact congrArg g (Fin.ext (by simp [Fin.natAdd, Nat.add_comm]))
  have hpair_R : ∀ (N : ℕ) (g : Fin (2 ^ (N + 1)) → ℝ),
      ∑ j : Fin (2 ^ (N + 1)), g j =
        ∑ k : Fin (2 ^ N), (g ⟨k.val, by rw [pow_succ]; omega⟩ + g ⟨k.val + 2 ^ N, by rw [pow_succ]; omega⟩) := by
    intro N g
    have hpow : 2 ^ (N + 1) = 2 ^ N + 2 ^ N := by rw [pow_succ]; ring
    rw [Finset.sum_add_distrib]
    have h1 := Fin.sum_univ_add (a := 2 ^ N) (b := 2 ^ N) (fun x : Fin (2 ^ N + 2 ^ N) => g (Fin.cast hpow.symm x))
    have h2 : ∑ x : Fin (2 ^ N + 2 ^ N), g (Fin.cast hpow.symm x) = ∑ j : Fin (2 ^ (N + 1)), g j :=
      Fintype.sum_equiv (finCongr hpow.symm) _ _ (fun _ => rfl)
    rw [← h2, h1]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun k _ => ?_
      exact congrArg g (Fin.ext (by simp [Fin.castAdd]))
    · refine Finset.sum_congr rfl fun k _ => ?_
      exact congrArg g (Fin.ext (by simp [Fin.natAdd, Nat.add_comm]))
  refine ⟨hstep, ?_, ?_⟩
  · intro N m
    unfold solFourierGrid
    rw [hpair_C N]
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    have h2N1 : (2 : ℝ) ^ (N + 1) = 2 * (2 : ℝ) ^ N := by rw [pow_succ]; ring
    have hterm : ∀ k : Fin (2 ^ N),
        (solDensity (L + 1) ((k.val : ℝ) / (2 ^ (N + 1) : ℝ)) : ℂ) *
          eTorusW270 (-((2 * m : ℤ) : ℝ) * ((k.val : ℝ) / (2 ^ (N + 1) : ℝ))) +
        (solDensity (L + 1) (((k.val + 2 ^ N : ℕ) : ℝ) / (2 ^ (N + 1) : ℝ)) : ℂ) *
          eTorusW270 (-((2 * m : ℤ) : ℝ) * (((k.val + 2 ^ N : ℕ) : ℝ) / (2 ^ (N + 1) : ℝ))) =
        2 * ((solDensity L ((k.val : ℝ) / (2 ^ N : ℝ)) : ℂ) *
          eTorusW270 (-(m : ℝ) * ((k.val : ℝ) / (2 ^ N : ℝ)))) := by
      intro k
      set ψ : ℝ := (k.val : ℝ) / (2 ^ N : ℝ)
      have ha1 : (k.val : ℝ) / (2 ^ (N + 1) : ℝ) = ψ / 2 := by dsimp [ψ]; rw [h2N1]; field_simp [h2N]
      have ha2 : ((k.val + 2 ^ N : ℕ) : ℝ) / (2 ^ (N + 1) : ℝ) = (ψ + 1) / 2 := by
        dsimp [ψ]; push_cast; rw [h2N1]; field_simp [h2N]
      have he1 : -((2 * m : ℤ) : ℝ) * (ψ / 2) = -(m : ℝ) * ψ := by push_cast; ring
      have he2 : -((2 * m : ℤ) : ℝ) * ((ψ + 1) / 2) = -(m : ℝ) * ψ + ((-m : ℤ) : ℝ) := by push_cast; ring
      rw [ha1, ha2, he1, he2, eTorusW270_add_int]
      have havg := (hstep ψ).2.2.2.2
      have hsum_R : solDensity (L + 1) (ψ / 2) + solDensity (L + 1) ((ψ + 1) / 2) = 2 * solDensity L ψ := by
        linarith
      have hsum_C : (solDensity (L + 1) (ψ / 2) : ℂ) + (solDensity (L + 1) ((ψ + 1) / 2) : ℂ) =
          2 * (solDensity L ψ : ℂ) := by exact_mod_cast hsum_R
      linear_combination hsum_C * eTorusW270 (-(m : ℝ) * ψ)
    simp_rw [hterm, ← Finset.mul_sum]
    have hfac : ((1 / (2 ^ (N + 1) : ℝ) : ℝ) : ℂ) * 2 = ((1 / (2 ^ N : ℝ) : ℝ) : ℂ) := by
      have hr : (1 / (2 ^ (N + 1) : ℝ)) * 2 = 1 / (2 ^ N : ℝ) := by rw [h2N1]; field_simp [h2N]
      exact_mod_cast hr
    rw [← mul_assoc, hfac]
  · intro N
    unfold solEntropyGrid
    rw [hpair_R N]
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    have h2N1 : (2 : ℝ) ^ (N + 1) = 2 * (2 : ℝ) ^ N := by rw [pow_succ]; ring
    have hterm : ∀ k : Fin (2 ^ N),
        (solDensity (L + 1) ((k.val : ℝ) / (2 ^ (N + 1) : ℝ)) *
          Real.log (solDensity (L + 1) ((k.val : ℝ) / (2 ^ (N + 1) : ℝ))) +
        solDensity (L + 1) (((k.val + 2 ^ N : ℕ) : ℝ) / (2 ^ (N + 1) : ℝ)) *
          Real.log (solDensity (L + 1) (((k.val + 2 ^ N : ℕ) : ℝ) / (2 ^ (N + 1) : ℝ)))) =
        2 * (solDensity L ((k.val : ℝ) / (2 ^ N : ℝ)) *
              Real.log (solDensity L ((k.val : ℝ) / (2 ^ N : ℝ))) +
            solDensity L ((k.val : ℝ) / (2 ^ N : ℝ)) *
              solPhi (solDriftR L ((k.val : ℝ) / (2 ^ N : ℝ)))) := by
      intro k
      set ψ : ℝ := (k.val : ℝ) / (2 ^ N : ℝ)
      have ha1 : (k.val : ℝ) / (2 ^ (N + 1) : ℝ) = ψ / 2 := by dsimp [ψ]; rw [h2N1]; field_simp [h2N]
      have ha2 : ((k.val + 2 ^ N : ℕ) : ℝ) / (2 ^ (N + 1) : ℝ) = (ψ + 1) / 2 := by
        dsimp [ψ]; push_cast; rw [h2N1]; field_simp [h2N]
      rw [ha1, ha2]
      obtain ⟨h1, h2, h3, h4, _⟩ := hstep ψ
      rw [h1, h2]
      have hp := pointwise_entropy_step_w270 (solDensity_nonneg L ψ) h3 h4
      linarith
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [h2N1]; field_simp [h2N]; ring

/-! ### Pillar 3, Theorem 8: Near-`2^L` Clipping Frobenius Collapse -/

/-- **Pillar 3, Theorem 8 (`theorem_sol_near_2L_clipping_frobenius_bound`).**
Unconditional full `W × W` Frobenius `Y_+` variance collapse under polynomial-deficit near-`2^L`
clipping `M_* = 2^L / W^5`: for ANY finite sample space `Ω`, probability weights `p ≥ 0`,
nonnegative density `f` with `∑_{ω ∈ Ω} p ω * f ω = 1`, and `0 ≤ Y_+ ≤ S_max`:
`(W^2 / 2^L) * ∑_{ω ∈ Ω} p ω * (Y_+ ω * min (f ω) (2^L / W^5))^2 ≤ (S_max / W)^2 / W`! -/
theorem theorem_sol_near_2L_clipping_frobenius_bound
    {α : Type*} (Ω : Finset α) (p f Y_plus : α → ℝ)
    (L : ℕ) (W S_max : ℝ) (hW : 0 < W) (_hS : 0 ≤ S_max)
    (hp : ∀ ω ∈ Ω, 0 ≤ p ω)
    (hf_nn : ∀ ω ∈ Ω, 0 ≤ f ω)
    (hf_mean : ∑ ω ∈ Ω, p ω * f ω = 1)
    (hY : ∀ ω ∈ Ω, 0 ≤ Y_plus ω ∧ Y_plus ω ≤ S_max) :
    (W ^ 2 / (2 : ℝ) ^ L) *
      ∑ ω ∈ Ω, p ω * (Y_plus ω * min (f ω) ((2 : ℝ) ^ L / W ^ 5)) ^ 2 ≤
    (S_max / W) ^ 2 / W := by
  set M : ℝ := (2 : ℝ) ^ L / W ^ 5
  have hM_nn : 0 ≤ M := by positivity
  have hsum_le : ∑ ω ∈ Ω, p ω * (Y_plus ω * min (f ω) M) ^ 2 ≤
      S_max ^ 2 * M * ∑ ω ∈ Ω, p ω * f ω := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω hω => ?_
    have hmin_nn : 0 ≤ min (f ω) M := le_min (hf_nn ω hω) hM_nn
    have hmin_sq : (min (f ω) M) ^ 2 ≤ M * f ω := by
      rw [sq]
      exact mul_le_mul (min_le_right _ _) (min_le_left _ _) hmin_nn hM_nn
    have hY_sq : (Y_plus ω) ^ 2 ≤ S_max ^ 2 :=
      pow_le_pow_left₀ (hY ω hω).1 (hY ω hω).2 2
    have hprod : (Y_plus ω * min (f ω) M) ^ 2 ≤ S_max ^ 2 * (M * f ω) := by
      rw [mul_pow]
      exact mul_le_mul hY_sq hmin_sq (sq_nonneg _) (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hprod (hp ω hω)
    linarith
  rw [hf_mean, mul_one] at hsum_le
  calc (W ^ 2 / (2 : ℝ) ^ L) * ∑ ω ∈ Ω, p ω * (Y_plus ω * min (f ω) M) ^ 2
      ≤ (W ^ 2 / (2 : ℝ) ^ L) * (S_max ^ 2 * M) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (S_max / W) ^ 2 / W := by
        dsimp only [M]
        field_simp [hW.ne', (by positivity : (2 : ℝ) ^ L ≠ 0)]

/-! ### Pillar 3, Theorem 9: Exact Zero-Collision Odd-Haar `cos²` Product Identity -/

private lemma oddCoset_card_w270 (E R s : ℕ) (hRE : R ≤ E) :
    (oddCoset E R s).card = 2 ^ (E - R) := by
  have : NeZero (2 ^ E) := ⟨(by positivity : 0 < 2 ^ E).ne'⟩
  have hbij : (oddCoset E R s).card = (Finset.range (2 ^ (E - R))).card := by
    refine Finset.card_bij (fun z _ => z.val / 2 ^ R) ?_ ?_ ?_
    · intro z _
      rw [Finset.mem_range, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hRE]
      exact z.val_lt
    · intro z₁ hz₁ z₂ hz₂ hdiv
      have hm1 := (Finset.mem_filter.mp hz₁).2
      have hm2 := (Finset.mem_filter.mp hz₂).2
      have h1 := Nat.div_add_mod z₁.val (2 ^ R)
      have h2 := Nat.div_add_mod z₂.val (2 ^ R)
      rw [hdiv, hm1, ← hm2] at h1
      exact ZMod.val_injective (2 ^ E) (by linarith)
    · intro u hu
      have hu_lt := Finset.mem_range.mp hu
      have hlt : s % 2 ^ R + 2 ^ R * u < 2 ^ E := by
        have hmod : s % 2 ^ R < 2 ^ R := Nat.mod_lt s (by positivity)
        have hmul : 2 ^ R * (u + 1) ≤ 2 ^ R * 2 ^ (E - R) := Nat.mul_le_mul_left _ hu_lt
        rw [← pow_add, Nat.add_sub_cancel' hRE] at hmul; linarith
      refine ⟨((s % 2 ^ R + 2 ^ R * u : ℕ) : ZMod (2 ^ E)), ?_, ?_⟩
      · unfold oddCoset; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_mod_self_left, Nat.mod_mod]
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_left _ _ (by positivity),
          Nat.div_eq_of_lt (Nat.mod_lt s (by positivity)), zero_add]
  rw [hbij, Finset.card_range]

private lemma oddCoset_char_sum_eq_zero_w270 (E R s : ℕ) (hRE : R ≤ E) (A : ℤ)
    (hndvd : ¬ ((2 : ℤ) ^ (E - R) ∣ A)) :
    ∑ z ∈ oddCoset E R s, eTorusW270 ((A : ℝ) * (z.val : ℝ) / (2 ^ E : ℝ)) = 0 := by
  have : NeZero (2 ^ E) := ⟨(by positivity : 0 < 2 ^ E).ne'⟩
  have hbij : ∑ z ∈ oddCoset E R s, eTorusW270 ((A : ℝ) * (z.val : ℝ) / (2 ^ E : ℝ)) =
      ∑ u ∈ Finset.range (2 ^ (E - R)),
        eTorusW270 ((A : ℝ) * ((s % 2 ^ R : ℕ) : ℝ) / (2 ^ E : ℝ)) *
        (eTorusW270 ((A : ℝ) / (2 ^ (E - R) : ℝ))) ^ u := by
    refine Finset.sum_bij (fun z _ => z.val / 2 ^ R) ?_ ?_ ?_ ?_
    · intro z _
      rw [Finset.mem_range, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hRE]
      exact z.val_lt
    · intro z₁ hz₁ z₂ hz₂ hdiv
      have hm1 := (Finset.mem_filter.mp hz₁).2
      have hm2 := (Finset.mem_filter.mp hz₂).2
      have h1 := Nat.div_add_mod z₁.val (2 ^ R)
      have h2 := Nat.div_add_mod z₂.val (2 ^ R)
      rw [hdiv, hm1, ← hm2] at h1
      exact ZMod.val_injective (2 ^ E) (by linarith)
    · intro u hu
      have hu_lt := Finset.mem_range.mp hu
      have hlt : s % 2 ^ R + 2 ^ R * u < 2 ^ E := by
        have hmod : s % 2 ^ R < 2 ^ R := Nat.mod_lt s (by positivity)
        have hmul : 2 ^ R * (u + 1) ≤ 2 ^ R * 2 ^ (E - R) := Nat.mul_le_mul_left _ hu_lt
        rw [← pow_add, Nat.add_sub_cancel' hRE] at hmul; linarith
      refine ⟨((s % 2 ^ R + 2 ^ R * u : ℕ) : ZMod (2 ^ E)), ?_, ?_⟩
      · unfold oddCoset; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_mod_self_left, Nat.mod_mod]
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_left _ _ (by positivity),
          Nat.div_eq_of_lt (Nat.mod_lt s (by positivity)), zero_add]
    · intro z hz
      have hmod := (Finset.mem_filter.mp hz).2
      have hval : z.val = s % 2 ^ R + 2 ^ R * (z.val / 2 ^ R) := by
        have h := Nat.div_add_mod z.val (2 ^ R); rw [hmod] at h; linarith
      have hvalR : (z.val : ℝ) = ((s % 2 ^ R : ℕ) : ℝ) + (2 ^ R : ℝ) * ((z.val / 2 ^ R : ℕ) : ℝ) := by
        exact_mod_cast hval
      have hpow : (2 ^ E : ℝ) = (2 ^ R : ℝ) * (2 ^ (E - R) : ℝ) := by
        rw [← pow_add, Nat.add_sub_cancel' hRE]
      have harg : (A : ℝ) * (z.val : ℝ) / (2 ^ E : ℝ) =
          (A : ℝ) * ((s % 2 ^ R : ℕ) : ℝ) / (2 ^ E : ℝ) +
          ((z.val / 2 ^ R : ℕ) : ℝ) * ((A : ℝ) / (2 ^ (E - R) : ℝ)) := by
        rw [hvalR, hpow]
        field_simp [show (2 ^ R : ℝ) ≠ 0 by positivity, show (2 ^ (E - R) : ℝ) ≠ 0 by positivity]
      rw [harg, eTorusW270_add]; congr 1
      unfold eTorusW270; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hbij, ← Finset.mul_sum]
  set ζ : ℂ := eTorusW270 ((A : ℝ) / (2 ^ (E - R) : ℝ))
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    dsimp [ζ, eTorusW270] at h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨k, hk⟩
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hmul : (((A : ℝ) / (2 ^ (E - R) : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hpi_ne) Complex.I_ne_zero)
      linear_combination hk
    have hreal : (A : ℝ) / (2 ^ (E - R) : ℝ) = (k : ℝ) := by
      have h := congrArg Complex.re hmul
      rw [Complex.ofReal_re, Complex.intCast_re] at h; exact h
    have hA_eq : (A : ℝ) = (2 ^ (E - R) : ℝ) * (k : ℝ) := by
      rw [div_eq_iff (by positivity)] at hreal; linarith
    exact hndvd ⟨k, by exact_mod_cast hA_eq⟩
  have hζ_pow : ζ ^ (2 ^ (E - R)) = 1 := by
    dsimp [ζ, eTorusW270]; rw [← Complex.exp_nat_mul]
    have h2c : (2 : ℂ) ^ (E - R) ≠ 0 := pow_ne_zero _ (by norm_num)
    have : ((2 ^ (E - R) : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (((A : ℝ) / (2 ^ (E - R) : ℝ) : ℝ) : ℂ)) =
        (A : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; field_simp [h2c]
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  rw [geom_sum_eq hζ_ne1, hζ_pow, sub_self, zero_div, mul_zero]

private lemma zero_collision_val_not_dvd_w270 (E R m : ℕ) (_hRE : R < E) (hm : 1 ≤ m)
    (n : Fin m → ℕ) (hn_lo : R + 1 ≤ n ⟨0, by omega⟩) (hn_mono : StrictMono n)
    (hn_hi : ∀ i, n i ≤ E) (c : Fin m → ℤ) (hc_odd : ∀ i, Odd (c i))
    (ε : Fin m → ℤ) (hε : ∀ i, ε i = -1 ∨ ε i = 0 ∨ ε i = 1) (hε_ne : ∃ i, ε i ≠ 0) :
    ¬ ((2 : ℤ) ^ (E - R) ∣ ∑ i : Fin m, ε i * c i * (2 : ℤ) ^ (E - n i)) := by
  set S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => ε i ≠ 0)
  have hS_ne : S.Nonempty := by
    rcases hε_ne with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  set iStar := S.max' hS_ne
  have hiStar_ne : ε iStar ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have hn_ge : R + 1 ≤ n iStar := by
    have h0 : (⟨0, by omega⟩ : Fin m) ≤ iStar := Nat.zero_le iStar.val
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h]; exact hn_lo
    · exact le_trans hn_lo (le_of_lt (hn_mono h))
  have hle_ER : E - n iStar + 1 ≤ E - R := by have := hn_hi iStar; omega
  intro hdvd
  have hdvd_k : (2 : ℤ) ^ (E - n iStar + 1) ∣ ∑ i : Fin m, ε i * c i * (2 : ℤ) ^ (E - n i) :=
    dvd_trans (pow_dvd_pow (2 : ℤ) hle_ER) hdvd
  have hsum_eq : ∑ i : Fin m, ε i * c i * (2 : ℤ) ^ (E - n i) =
      ε iStar * c iStar * (2 : ℤ) ^ (E - n iStar) +
      ∑ i ∈ Finset.univ.erase iStar, ε i * c i * (2 : ℤ) ^ (E - n i) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ iStar)).symm
  have hrest_dvd : (2 : ℤ) ^ (E - n iStar + 1) ∣
      ∑ i ∈ Finset.univ.erase iStar, ε i * c i * (2 : ℤ) ^ (E - n i) := by
    refine Finset.dvd_sum fun i hi => ?_
    have hine : i ≠ iStar := (Finset.mem_erase.mp hi).1
    by_cases hεi : ε i = 0
    · rw [hεi, zero_mul, zero_mul]; exact dvd_zero _
    · have hilt : i < iStar := lt_of_le_of_ne (Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hεi⟩)) hine
      have hnlt : n i < n iStar := hn_mono hilt
      exact dvd_mul_of_dvd_right (pow_dvd_pow (2 : ℤ) (by have := hn_hi iStar; omega)) _
  rw [hsum_eq] at hdvd_k
  have hlead_dvd : (2 : ℤ) ^ (E - n iStar + 1) ∣ ε iStar * c iStar * (2 : ℤ) ^ (E - n iStar) := by
    have : ε iStar * c iStar * (2 : ℤ) ^ (E - n iStar) =
        (ε iStar * c iStar * (2 : ℤ) ^ (E - n iStar) +
          ∑ i ∈ Finset.univ.erase iStar, ε i * c i * (2 : ℤ) ^ (E - n i)) -
        ∑ i ∈ Finset.univ.erase iStar, ε i * c i * (2 : ℤ) ^ (E - n i) := by ring
    rw [this]; exact dvd_sub hdvd_k hrest_dvd
  rw [pow_succ] at hlead_dvd
  have h2dvd : (2 : ℤ) ∣ ε iStar * c iStar := by
    rcases hlead_dvd with ⟨t, ht⟩
    refine ⟨t, mul_right_cancel₀ (by positivity : (2 : ℤ) ^ (E - n iStar) ≠ 0) (by linarith)⟩
  have hodd_prod : Odd (ε iStar * c iStar) := by
    rcases hε iStar with h1 | h0 | h2
    · rw [h1, neg_one_mul]; exact Odd.neg (hc_odd iStar)
    · exact absurd h0 hiStar_ne
    · rw [h2, one_mul]; exact hc_odd iStar
  rcases hodd_prod with ⟨u, hu⟩; rcases h2dvd with ⟨v, hv⟩; omega

/-- **Pillar 3, Theorem 9 (`theorem_zero_collision_odd_haar_cos_sq_product`).**
Exact zero-collision odd-Haar `cos²` product identity (the engine behind the `β = 1/2`
exceptional-horizon breakthrough): for EVERY `E > R ≥ 1`, `s : ℕ`, `m ≥ 1`, strictly increasing
dyadic levels `R + 1 ≤ n 0 < ... < n (m - 1) ≤ E`, and arbitrary odd multipliers `c : Fin m → ℤ`:
`(1 / 2^(E - R)) ∑_{z ∈ oddCoset E R s} ∏_i cos(π c_i z / 2^{n_i})² = (1 / 2)^m`! -/
theorem theorem_zero_collision_odd_haar_cos_sq_product
    (E R s m : ℕ) (_hR : 1 ≤ R) (hRE : R < E) (hm : 1 ≤ m)
    (n : Fin m → ℕ) (hn_lo : R + 1 ≤ n ⟨0, by omega⟩) (hn_mono : StrictMono n)
    (hn_hi : ∀ i, n i ≤ E) (c : Fin m → ℤ) (hc_odd : ∀ i, Odd (c i)) :
    (1 / (2 ^ (E - R) : ℝ)) * ∑ z ∈ oddCoset E R s,
      ∏ i : Fin m, (Real.cos (Real.pi * (c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ))) ^ 2 =
    (1 / 2 : ℝ) ^ m := by
  let epsVal : Fin 3 → ℤ := ![0, 1, -1]
  let epsCoeff : Fin 3 → ℂ := ![(1 / 2 : ℂ), (1 / 4 : ℂ), (1 / 4 : ℂ)]
  have hfac_eq : ∀ (z : ZMod (2 ^ E)) (i : Fin m),
      (((Real.cos (Real.pi * (c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ))) ^ 2 : ℝ) : ℂ) =
      ∑ d : Fin 3, epsCoeff d * eTorusW270 (((epsVal d * c i * (2 : ℤ) ^ (E - n i) : ℤ) : ℝ) * (z.val : ℝ) / (2 ^ E : ℝ)) := by
    intro z i
    rw [Fin.sum_univ_three]
    dsimp [epsVal, epsCoeff]
    have h0 : (((0 * c i * (2 : ℤ) ^ (E - n i) : ℤ) : ℝ) * (z.val : ℝ) / (2 ^ E : ℝ)) = 0 := by simp
    have hpow : (2 ^ E : ℝ) = (2 ^ n i : ℝ) * (2 ^ (E - n i) : ℝ) := by
      rw [← pow_add, Nat.add_sub_cancel' (hn_hi i)]
    have h1 : (((1 * c i * (2 : ℤ) ^ (E - n i) : ℤ) : ℝ) * (z.val : ℝ) / (2 ^ E : ℝ)) =
        (c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ) := by
      push_cast; rw [hpow]; field_simp [show (2 ^ n i : ℝ) ≠ 0 by positivity, show (2 ^ (E - n i) : ℝ) ≠ 0 by positivity]
    have h2 : (((-1 * c i * (2 : ℤ) ^ (E - n i) : ℤ) : ℝ) * (z.val : ℝ) / (2 ^ E : ℝ)) =
        -((c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ)) := by
      push_cast; rw [hpow]; field_simp [show (2 ^ n i : ℝ) ≠ 0 by positivity, show (2 ^ (E - n i) : ℝ) ≠ 0 by positivity]
    rw [h0, h1, h2, eTorusW270_zero, mul_one]
    have hcos_sq : (Real.cos (Real.pi * (c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ))) ^ 2 =
        1 / 2 + (1 / 2) * Real.cos (2 * Real.pi * (c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ)) := by
      have h := Real.cos_sq (Real.pi * (c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ))
      have harg : 2 * (Real.pi * (c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ)) =
          2 * Real.pi * (c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ) := by ring
      rw [harg] at h; linarith
    have hcos : eTorusW270 ((c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ)) +
        eTorusW270 (-((c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ))) =
        2 * (Real.cos (2 * Real.pi * (c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ)) : ℂ) := by
      unfold eTorusW270
      set θ := 2 * Real.pi * (c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ)
      have ha : 2 * (Real.pi : ℂ) * Complex.I * (((c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ) : ℝ) : ℂ) =
          (θ : ℂ) * Complex.I := by dsimp [θ]; push_cast; ring
      have hb : 2 * (Real.pi : ℂ) * Complex.I * ((-((c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ)) : ℝ) : ℂ) =
          -((θ : ℂ) * Complex.I) := by dsimp [θ]; push_cast; ring
      rw [ha, hb, Complex.exp_mul_I, Complex.exp_neg, Complex.exp_mul_I]
      have hinv : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I)⁻¹ =
          Complex.cos (θ : ℂ) - Complex.sin (θ : ℂ) * Complex.I := by
        apply inv_eq_of_mul_eq_one_right
        linear_combination Complex.cos_sq_add_sin_sq (θ : ℂ) - Complex.sin (θ : ℂ) ^ 2 * Complex.I_sq
      rw [hinv, ← Complex.ofReal_cos]; ring
    rw [hcos_sq, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    linear_combination ((1 : ℂ) / 4) * (-hcos)
  have hC_eq : (((1 / (2 ^ (E - R) : ℝ)) * ∑ z ∈ oddCoset E R s,
        ∏ i : Fin m, (Real.cos (Real.pi * (c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ))) ^ 2 : ℝ) : ℂ) =
      (((1 / 2 : ℝ) ^ m : ℝ) : ℂ) := by
    have hcastL : (((1 / (2 ^ (E - R) : ℝ)) * ∑ z ∈ oddCoset E R s,
          ∏ i : Fin m, (Real.cos (Real.pi * (c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ))) ^ 2 : ℝ) : ℂ) =
        (1 / (2 ^ (E - R) : ℂ)) * ∑ z ∈ oddCoset E R s,
          ∏ i : Fin m, (((Real.cos (Real.pi * (c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ))) ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcastL]
    have hprod_exp : ∀ z ∈ oddCoset E R s,
        ∏ i : Fin m, (((Real.cos (Real.pi * (c i : ℝ) * (z.val : ℝ) / (2 ^ n i : ℝ))) ^ 2 : ℝ) : ℂ) =
        ∑ f : Fin m → Fin 3, (∏ i : Fin m, epsCoeff (f i)) *
          eTorusW270 (((∑ i : Fin m, epsVal (f i) * c i * (2 : ℤ) ^ (E - n i) : ℤ) : ℝ) *
            (z.val : ℝ) / (2 ^ E : ℝ)) := by
      intro z _
      rw [Finset.prod_congr rfl (fun i _ => hfac_eq z i), Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib]; congr 1
      have hprod_e : ∀ (S : Finset (Fin m)) (g : Fin m → ℝ),
          ∏ i ∈ S, eTorusW270 (g i) = eTorusW270 (∑ i ∈ S, g i) := by
        intro S g; induction S using Finset.cons_induction with
        | empty => simp [eTorusW270_zero]
        | cons a t ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, eTorusW270_add]
      rw [hprod_e]; congr 1; rw [← Finset.sum_div, ← Finset.sum_mul]; push_cast; rfl
    rw [Finset.sum_congr rfl hprod_exp, Finset.sum_comm]
    have hterm : ∀ f : Fin m → Fin 3,
        ∑ z ∈ oddCoset E R s, (∏ i : Fin m, epsCoeff (f i)) *
          eTorusW270 (((∑ i : Fin m, epsVal (f i) * c i * (2 : ℤ) ^ (E - n i) : ℤ) : ℝ) *
            (z.val : ℝ) / (2 ^ E : ℝ)) =
        if f = (fun _ => 0) then ((2 ^ (E - R) : ℕ) : ℂ) * ((1 / 2 : ℂ) ^ m) else 0 := by
      intro f
      rw [← Finset.mul_sum]
      by_cases hf0 : f = fun _ => 0
      · subst hf0
        simp only [↓reduceIte, epsVal, epsCoeff, Matrix.cons_val_zero, zero_mul, Finset.sum_const_zero,
          Int.cast_zero, zero_div, eTorusW270_zero, Finset.sum_const, oddCoset_card_w270 E R s hRE.le,
          nsmul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring
      · rw [ite_eq_right hf0]
        have hex : ∃ i : Fin m, epsVal (f i) ≠ 0 := by
          have : ∃ i : Fin m, f i ≠ 0 := by
            by_contra hall; push Not at hall; exact hf0 (funext hall)
          rcases this with ⟨i, hi⟩
          refine ⟨i, ?_⟩
          have h3 : f i = 0 ∨ f i = 1 ∨ f i = 2 := by omega
          rcases h3 with h | h | h <;> simp_all [epsVal]
        have hε_vals : ∀ i : Fin m, epsVal (f i) = -1 ∨ epsVal (f i) = 0 ∨ epsVal (f i) = 1 := by
          intro i
          have h3 : f i = 0 ∨ f i = 1 ∨ f i = 2 := by omega
          rcases h3 with h | h | h <;> simp [h, epsVal]
        have hndvd := zero_collision_val_not_dvd_w270 E R m hRE hm n hn_lo hn_mono hn_hi c hc_odd
          (fun i => epsVal (f i)) hε_vals hex
        rw [oddCoset_char_sum_eq_zero_w270 E R s hRE.le _ hndvd, mul_zero]
    rw [Finset.sum_congr rfl (fun f _ => hterm f), Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    have h2ne : (2 : ℂ) ^ (E - R) ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast; field_simp [h2ne]
  exact Complex.ofReal_injective hC_eq

end Pillar3SOLMartingaleClippingAndOddHaarCosSq

end Collatz.Wave270

#print axioms Collatz.Wave270.theorem_unconditional_simultaneous_tao_lln_peak_glide_dyadic
#print axioms Collatz.Wave270.theorem_unconditional_simultaneous_tao_lln_peak_glide
#print axioms Collatz.Wave270.theorem_pareto1_peak_glide_lower_bound
#print axioms Collatz.Wave270.no_nontrivial_delta_affine_sturmian_collatz_cycle
#print axioms Collatz.Wave270.no_nontrivial_delta_affine_sturmian_minus_cycle_except_5_7
#print axioms Collatz.Wave270.no_primitive_r2_sturmian_cycle_noncoprime
#print axioms Collatz.Wave270.theorem_universal_all_r_cf_convergent_gap
#print axioms Collatz.Wave270.theorem_sol_binary_martingale_and_fourier_proj
#print axioms Collatz.Wave270.theorem_sol_near_2L_clipping_frobenius_bound
#print axioms Collatz.Wave270.theorem_zero_collision_odd_haar_cos_sq_product
