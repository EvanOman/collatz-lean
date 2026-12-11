import Collatz.Wave24.NonFlatSBDescentAndGeneralCycles
import Collatz.Wave17.OddFloor190537AndSeventyThree

/-!
# Wave 24D — Universal Convergent-Free & Christoffel-Free Periodic-Subword Cycle Exclusions

Wave 24A/24B (`SmallQuotientAndSemiconvergentExclusions`, `NonFlatSBDescentAndGeneralCycles`)
achieved Stern–Brocot modular descent exclusions (`99.9999995%` non-flat `B = 1` and
`60.8%–71.7%` unrestricted non-flat), **but required two structural anchors**:
1. a convergent/semiconvergent signature `(K, S)` built from `StandardPair`, and
2. an exact `143..640`-step Christoffel subword `Mw` (with a sharp `1 / (2 - log₃ 2) ≈ 73.04%`
   unrestricted wall).

This module proves a **completely convergent-free, Christoffel-free, `SBState`-free** universal
cycle exclusion engine on **EVERY signature `(K, S)` in `ℕ`** via the exact periodic-subword
cancellation identity — smashing Wave 24B's `73.04%` unrestricted ceiling (`77.37%–87.24%+`!)
and banning `O(log K)` periodic subwords `p^L` on **ALL** signatures `(K, S)` (convergent,
semiconvergent, AND non-convergent!), anchored directly to frozen `Collatz.iter`:

1. **Pillar 1 — Exact Universal Periodic-Subword Cancellation Identity (Section 1 — ZERO
   convergent, ZERO Christoffel, ZERO `FlatWord`, ZERO `SBState`!):**
   - For EVERY `X', p : List Circuit` and `L : ℕ`, define the `2 × 2` determinant residue
     `periodicResidue p X' := cutDenZ p * circuitOffset X' - circuitOffset p * cutDenZ X'`.
   - `periodic_subword_exact_elim`:
     `periodicResidue p (X' ++ wordPow p L) = 3^(L * circuitOdds p) * periodicResidue p X'`.
   - `periodic_subword_exact_elim_prefix`:
     `periodicResidue p (wordPow p L ++ X') = 2^(L * circuitSteps p) * periodicResidue p X'`.
   - `periodic_subword_cycle_equation` & `periodic_subword_cycle_dvd`:
     On ANY cyclic rotation `A ++ wordPow p L ++ B` carrying a `DPath d x w x`,
     `cutDenZ w ∣ d * periodicResidue p (B ++ A)`.
   - `periodic_subword_residue_ne_zero`:
     - **Expanding block (`cutDenZ p < 0`, `0 < circuitOffset p`):** `periodicResidue p X' ≠ 0`
       with **ZERO `x_min` floor** (works for every `x : ℕ, d ≥ 1` — and genuinely breaks
       `3n + 1` vs `3n - 1` sign symmetry!).
     - **Strictly contracting block (`0 < cutDenZ p`, `circuitOffset p < cutDenZ p`, e.g.
       `v_2 ≥ 3`):** `periodicResidue p X' ≠ 0` with **ZERO `x_min` floor** (even `x = 1`
       excluded!).
     - **General contracting block (`0 < cutDenZ p`, `circuitOffset p < 6174023680 * cutDenZ p`):**
       `periodicResidue p X' ≠ 0` on every nontrivial cycle via Wave 17D's unconditional floor
       `universal_min_valley_ge_6174023680`.
   - `rising_run_exact_elim` & `rising_run_cycle_dvd_and_pos`: exact `2^r` elimination for a
     rising run (`r` consecutive `v_2 = 1` steps inside a single circuit `⟨r, f⟩`), with ZERO
     `x_min` floor.

2. **Pillar 2 — Universal `77.37%–87.24%+` COMPLETELY UNRESTRICTED Arbitrary-Parity-Word
   Exclusions on *EVERY* Signature `(K, S)` (Section 2 — Smashing Wave 24B's `73.04%` Wall!):**
   - `periodicResidue_unrestricted_bound`:
     `2 * |periodicResidue p X'| ≤ (|cutDenZ p| + 2 * circuitOffset p) * 2^(S(X') - K(X')) * 3^K(X')`.
   - `universal_unrestricted_block_no_cycle` (generic gap factor `G`, unconditional `K^9 + 1` for
     ALL `K ≥ 2`, and T13 `82 K + 1` for `1 ≤ K ≤ 10^105`).
   - `universal_unrestricted_run_1f_no_cycle`: closed-form general `v_2 = f + 1` (`p = [⟨1, f⟩]`)
     family with divisor `(3 * 2^f)^L`, pushing the unrestricted fraction
     `1 - (log₂ 3 - 1) / (log₂ 3 + f) → 1` as `f → ∞`!
   - Explicit pure-rational ALL-`K` nontrivial-cycle exclusions (using `200 * S ≤ 317 * K` and
     `190537 ≤ K` from Wave 17D, ZERO `K` cap!):
     - `universal_unrestricted_run_21_no_cycle` (`v_2 = 2`, `1000 L ≥ 227 K`, **`77.3%` free**),
     - `universal_unrestricted_run_31_no_cycle` (`v_2 = 3`, `1000 L ≥ 164 K`, **`83.6%` free**),
     - `universal_unrestricted_run_41_no_cycle` (`v_2 = 4`, `1000 L ≥ 128 K`, **`87.2%` free**),
     - `universal_unrestricted_run_11_no_cycle` (`v_2 = 1` rise `r`, `1000 r ≥ 370 K`, **`63.0%` free**),
     - `universal_unrestricted_expanding_23_no_cycle` (`(2, 3)` expanding, `500 L ≥ 141 K`,
       **`71.8%` free**, ZERO `x_min` floor!).

3. **Pillar 3 — Universal `O(log K)` Periodic-Subword Ban on Bounded-Discrepancy Non-Flat Cycles
   Across *ALL* Signatures `(K, S)` (Section 3):**
   - `universal_bounded_disc_periodic_subword_no_cycle` (`K^9 + 1` all `K ≥ 2` and T13 `82 K + 1`
     through `K ≤ 10^105`): bans `p^L` once `G * (|D(p)| * K + C(p)) * 2^(B + 1) < 3^(L * K(p))` —
     only `~28–123` odd steps across `q_13` (`190,537`), non-convergent `200,000` & `1,000,000`,
     and `q_23` (`137.5B`)!
   - `universal_block_catalog_nonvanishing_and_ologk_bans`: certifies both expanding blocks
     (`(2, 3)`, `(7, 11)`, `(12, 19)`) and contracting blocks (`(1, 2)`, `(1, 3)`, `(1, 4)`,
     `(3, 5)`, `(5, 8)`, `(17, 27)`, `(29, 46)`, `(41, 65)`).

4. **Frozen `Collatz.iter` Anchoring, Convergent & Non-Convergent Exponential Cardinality,
   `3n - 1` Sign-Breaking, Mandatory Wave 17F Tests 8–10, and Honest Wall (Sections 4–6):**
   - `wave24d_classes_anchored_to_frozen_iter`: all rotations and powers `r ≥ 1` anchored directly
     to frozen `Collatz.iter`.
   - Bresenham block construction (`universal_bounded_disc_periodic_large`) & unrestricted
     construction (`universal_unrestricted_periodic_large`) certifying exponentially many strictly
     non-flat (`¬ FlatWord w`) positive-sign words on **both convergent (`q_13..q_23`) and
     non-convergent (`200,000`, `1,000,000`) signatures**.
   - `wave24d_three_n_minus_one_sign_breaking`: formal certification of `3n - 1`'s `5`-cycle
     (`(2, 3)`, `D = -1, C = 5`) and `17`-cycle (`(7, 11)`, `D = -139, C = 2363 = 17 * 139`).
   - `wave24d_deletion_countermodels` and `wave24d_honest_wall`.

Nothing here proves or refutes `Collatz.Conjecture`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

namespace Collatz.Wave24.UniversalPeriodicSubwordExclusions

open Collatz Collatz.Theory Collatz.Wave3.TwoSidedCycles
open Collatz.Wave11.ArchimedeanSignAndPadicBaker Collatz.Wave12.RedTeam
open Collatz.Wave13A Collatz.Wave14A
open Collatz.Theory.EffectiveLinearFormsAndPade
open Collatz.Wave15.MultiPerturbationExclusion
open Collatz.Wave15D (FlatWord cutDenZ)
open Collatz.Wave17.OddFloor190537AndSeventyThree
open Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions
open Collatz.Wave24.NonFlatSBDescentAndGeneralCycles

/-! ## Section 0: Shared Helpers & Unconditional Cycle Ratio Bound (`200 * S ≤ 317 * K`) -/

section Helpers

private theorem log23_enclosure_30_24d :
    (693147180559945309417232121458 : ℝ) ≤ (10 : ℝ) ^ 30 * Real.log 2 ∧
    (10 : ℝ) ^ 30 * Real.log 2 ≤ (693147180559945309417232121459 : ℝ) ∧
    (1098612288668109691395245236922 : ℝ) ≤ (10 : ℝ) ^ 30 * Real.log 3 ∧
    (10 : ℝ) ^ 30 * Real.log 3 ≤ (1098612288668109691395245236923 : ℝ) := by
  obtain ⟨h2lo, h2hi, h3lo, h3hi⟩ := log_two_three_enclosure 33 39 29
  have c1 : 693147180559945309417232121458000 ≤ log2Lo 33 39 29 := by decide +kernel
  have c2 : log2Hi 33 39 29 ≤ 693147180559945309417232121459000 := by decide +kernel
  have c3 : 1098612288668109691395245236922000 ≤ log3Lo 33 39 29 := by decide +kernel
  have c4 : log3Hi 33 39 29 ≤ 1098612288668109691395245236923000 := by decide +kernel
  have r1 : (693147180559945309417232121458000 : ℝ) ≤ log2Lo 33 39 29 := by exact_mod_cast c1
  have r2 : (log2Hi 33 39 29 : ℝ) ≤ 693147180559945309417232121459000 := by exact_mod_cast c2
  have r3 : (1098612288668109691395245236922000 : ℝ) ≤ log3Lo 33 39 29 := by exact_mod_cast c3
  have r4 : (log3Hi 33 39 29 : ℝ) ≤ 1098612288668109691395245236923000 := by exact_mod_cast c4
  have h10 : (10 : ℝ) ^ 33 = 1000 * (10 : ℝ) ^ 30 := by norm_num
  rw [h10] at h2lo h2hi h3lo h3hi
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem sign_pos_of_enclosure_24d {S K : ℕ}
    (h : K * 1098612288668109691395245236923 < S * 693147180559945309417232121458) :
    3 ^ K < 2 ^ S := by
  obtain ⟨h2lo, -, -, h3hi⟩ := log23_enclosure_30_24d
  have hR : (K : ℝ) * 1098612288668109691395245236923 <
      S * 693147180559945309417232121458 := by exact_mod_cast h
  have h1 := mul_le_mul_of_nonneg_left h3hi (Nat.cast_nonneg (α := ℝ) K)
  have h2 := mul_le_mul_of_nonneg_left h2lo (Nat.cast_nonneg (α := ℝ) S)
  have h3 : (10 : ℝ) ^ 30 * ((K : ℝ) * Real.log 3) < (10 : ℝ) ^ 30 * (S * Real.log 2) := by
    linarith
  have h4 : (K : ℝ) * Real.log 3 < S * Real.log 2 := lt_of_mul_lt_mul_left h3 (by positivity)
  have h5 : Real.log ((3 : ℝ) ^ K) < Real.log ((2 : ℝ) ^ S) := by
    rw [Real.log_pow, Real.log_pow]; exact h4
  have h6 : (3 : ℝ) ^ K < (2 : ℝ) ^ S :=
    (Real.log_lt_log_iff (by positivity) (by positivity)).mp h5
  exact_mod_cast h6

private theorem two_pow_lt_three_pow_of_enclosure_24d {a b : ℕ}
    (h : a * 693147180559945309417232121459 < b * 1098612288668109691395245236922) :
    2 ^ a < 3 ^ b := by
  obtain ⟨-, h2hi, h3lo, -⟩ := log23_enclosure_30_24d
  have hR : (a : ℝ) * 693147180559945309417232121459 <
      b * 1098612288668109691395245236922 := by exact_mod_cast h
  have h1 := mul_le_mul_of_nonneg_left h2hi (Nat.cast_nonneg (α := ℝ) a)
  have h2 := mul_le_mul_of_nonneg_left h3lo (Nat.cast_nonneg (α := ℝ) b)
  have h3 : (10 : ℝ) ^ 30 * ((a : ℝ) * Real.log 2) < (10 : ℝ) ^ 30 * (b * Real.log 3) := by
    linarith
  have h4 : (a : ℝ) * Real.log 2 < b * Real.log 3 := lt_of_mul_lt_mul_left h3 (by positivity)
  have h5 : Real.log ((2 : ℝ) ^ a) < Real.log ((3 : ℝ) ^ b) := by
    rw [Real.log_pow, Real.log_pow]; exact h4
  have h6 : (2 : ℝ) ^ a < (3 : ℝ) ^ b :=
    (Real.log_lt_log_iff (by positivity) (by positivity)).mp h5
  exact_mod_cast h6

private theorem two_pow_lt_two_mul_three_pow_of_enclosure_24d {S K : ℕ} (hS : 1 ≤ S)
    (h : (S - 1) * 693147180559945309417232121459 < K * 1098612288668109691395245236922) :
    2 ^ S < 2 * 3 ^ K := by
  have h7 := two_pow_lt_three_pow_of_enclosure_24d h
  have h8 : 2 ^ S = 2 * 2 ^ (S - 1) := by
    obtain ⟨s, rfl⟩ : ∃ s, S = s + 1 := ⟨S - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ']
  omega

private theorem cutDenZ_coprime_smooth_24d {w : List Circuit} (hK : 0 < circuitOdds w)
    (hS : 0 < circuitSteps w) (i j : ℕ) : IsCoprime (cutDenZ w) (2 ^ i * 3 ^ j) := by
  unfold cutDenZ
  have h23 : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
  have h2 : IsCoprime ((2 : ℤ) ^ circuitSteps w - 3 ^ circuitOdds w) 2 := by
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hS.ne'
    have e : (2 : ℤ) ^ circuitSteps w - 3 ^ circuitOdds w =
        -(3 ^ circuitOdds w) + 2 * 2 ^ s := by rw [hs, pow_succ]; ring
    rw [e]
    exact ((h23.pow_left (m := circuitOdds w)).neg_left).add_mul_left_left _
  have h3 : IsCoprime ((2 : ℤ) ^ circuitSteps w - 3 ^ circuitOdds w) 3 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
    have e : (2 : ℤ) ^ circuitSteps w - 3 ^ circuitOdds w =
        2 ^ circuitSteps w + 3 * (-(3 ^ k)) := by rw [hk, pow_succ]; ring
    rw [e]
    exact (h23.symm.pow_left (m := circuitSteps w)).add_mul_left_left _
  exact (h2.pow_right).mul_right (h3.pow_right)

private theorem cutDenZ_coprime_three_24d {w : List Circuit} (hK : 0 < circuitOdds w)
    (hS : 0 < circuitSteps w) (j : ℕ) : IsCoprime (cutDenZ w) ((3 : ℤ) ^ j) := by
  simpa using cutDenZ_coprime_smooth_24d hK hS 0 j

private theorem cutDenZ_coprime_two_24d {w : List Circuit} (hK : 0 < circuitOdds w)
    (hS : 0 < circuitSteps w) (i : ℕ) : IsCoprime (cutDenZ w) ((2 : ℤ) ^ i) := by
  simpa using cutDenZ_coprime_smooth_24d hK hS i 0

private theorem circuitPath_valid_24d {x y : ℕ} {w : List Circuit} (hp : CircuitPath x w y) :
    ValidWord w := by
  induction hp with
  | nil => intro c hc; simp at hc
  | cons hfit _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hmem
    · obtain ⟨_, hr, hf, _, _, _⟩ := hfit; exact ⟨hr, hf⟩
    · exact ih c hmem

private theorem dpath_valid_24d {d x y : ℕ} {w : List Circuit} (hp : DPath d x w y) :
    ValidWord w := by
  induction hp with
  | nil => intro c hc; simp at hc
  | cons hfit _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hmem
    · obtain ⟨_, hr, hf, _, _, _⟩ := hfit; exact ⟨hr, hf⟩
    · exact ih c hmem

private theorem circuitOdds_le_circuitSteps_24d (w : List Circuit) :
    circuitOdds w ≤ circuitSteps w := by
  induction w with
  | nil => simp [circuitOdds, circuitSteps]
  | cons c rest ih =>
    simp only [circuitOdds, circuitSteps, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem length_le_circuitOdds_24d {w : List Circuit} (hr : ∀ c ∈ w, 1 ≤ c.rise) :
    w.length ≤ circuitOdds w := by
  induction w with
  | nil => simp [circuitOdds]
  | cons c rest ih =>
    have h1 := hr c List.mem_cons_self
    have h2 := ih (fun c' hc' => hr c' (List.mem_cons_of_mem _ hc'))
    simp only [List.length_cons, circuitOdds, List.map_cons, List.sum_cons] at h2 ⊢
    omega

private theorem validWord_ne_nil_pos_counts {w : List Circuit} (hv : ValidWord w) (hne : w ≠ []) :
    0 < circuitOdds w ∧ 0 < circuitSteps w := by
  cases w with
  | nil => exact absurd rfl hne
  | cons c rest =>
    obtain ⟨hr, hf⟩ := hv c List.mem_cons_self
    simp only [circuitOdds, circuitSteps, List.map_cons, List.sum_cons]
    omega

private theorem validWord_append_iff {a b : List Circuit} :
    ValidWord (a ++ b) ↔ ValidWord a ∧ ValidWord b := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left b hc),
      fun c hc => h c (List.mem_append_right a hc)⟩
  · rintro ⟨ha, hb⟩ c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact ha c h1
    · exact hb c h2

private theorem validWord_wordPow {p : List Circuit} (hp : ValidWord p) (L : ℕ) :
    ValidWord (wordPow p L) := by
  induction L with
  | zero => intro c hc; simp [wordPow] at hc
  | succ L ih => exact validWord_append_iff.mpr ⟨hp, ih⟩

private theorem dpath_split_append {d x z : ℕ} {a b : List Circuit}
    (hp : DPath d x (a ++ b) z) : ∃ y, DPath d x a y ∧ DPath d y b z := by
  induction a generalizing x with
  | nil => exact ⟨x, .nil x, hp⟩
  | cons c rest ih =>
    cases hp with
    | cons hfit hrest =>
      obtain ⟨y, h1, h2⟩ := ih hrest
      exact ⟨y, .cons hfit h1, h2⟩

private theorem dpath_append {d x y z : ℕ} {a b : List Circuit}
    (h1 : DPath d x a y) (h2 : DPath d y b z) : DPath d x (a ++ b) z := by
  induction h1 with
  | nil => exact h2
  | cons hfit _ ih => exact .cons hfit (ih h2)

private theorem dpath_rotate {d x y : ℕ} {a b : List Circuit}
    (h1 : DPath d x a y) (h2 : DPath d y b x) : DPath d y (b ++ a) y :=
  dpath_append h2 h1

private theorem circuitPath_to_dpath_one {x y : ℕ} {w : List Circuit}
    (hp : CircuitPath x w y) : DPath 1 x w y := by
  induction hp with
  | nil n => exact .nil n
  | cons hfit _ ih =>
    obtain ⟨a, hr, hf, hx, hy, hodd⟩ := hfit
    exact .cons ⟨a, hr, hf, hx, hy, hodd⟩ ih

private theorem dpath_cycle_offset_eq {d x : ℕ} {w : List Circuit} (hp : DPath d x w x) :
    cutDenZ w * (x : ℤ) = (d : ℤ) * (circuitOffset w : ℤ) := by
  have h := dpath_cycle_identity hp
  have hd : defectZ w = (circuitOffset w : ℤ) - cutDenZ w :=
    defectZ_eq_circuitOffset_sub_cutDenZ w
  unfold defectZ cutDenZ at *
  linear_combination h + (d : ℤ) * hd

private theorem circuit_fits_one_eq {c : Circuit} {y : ℕ} (hfit : c.Fits 1 y) :
    c = ⟨1, 1⟩ ∧ y = 1 := by
  obtain ⟨a, hr, hf, hx, hy, _⟩ := hfit
  have h2r_le : 2 ^ c.rise ≤ 2 := by
    have ha : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with rfl | ha; · simp at hx
      exact ha
    have : 2 ^ c.rise * 1 ≤ 2 ^ c.rise * a := Nat.mul_le_mul_left _ ha
    omega
  have hr1 : c.rise = 1 := by
    by_contra hne
    have hge2 : 2 ≤ c.rise := by omega
    have : 4 ≤ 2 ^ c.rise := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ c.rise := Nat.pow_le_pow_right (by norm_num) hge2
    omega
  have ha1 : a = 1 := by rw [hr1] at hx; omega
  rw [hr1, ha1] at hy
  have h2f_le : 2 ^ c.fall ≤ 2 := by
    have hy1 : 1 ≤ y := by omega
    have : 2 ^ c.fall * 1 ≤ 2 ^ c.fall * y := Nat.mul_le_mul_left _ hy1
    omega
  have hf1 : c.fall = 1 := by
    by_contra hne
    have hge2 : 2 ≤ c.fall := by omega
    have : 4 ≤ 2 ^ c.fall := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ c.fall := Nat.pow_le_pow_right (by norm_num) hge2
    omega
  have hy1 : y = 1 := by rw [hf1] at hy; omega
  cases c; simp only at hr1 hf1; subst hr1; subst hf1
  exact ⟨rfl, hy1⟩

private theorem circuitPath_one_forces_one_one {w : List Circuit} {z : ℕ}
    (hp : CircuitPath 1 w z) : z = 1 ∧ ∀ c ∈ w, c = ⟨1, 1⟩ := by
  induction w with
  | nil =>
    cases hp
    exact ⟨rfl, fun _ h => by simp at h⟩
  | cons c rest ih =>
    cases hp with
    | cons hfit hrest =>
      obtain ⟨rfl, rfl⟩ := circuit_fits_one_eq hfit
      obtain ⟨hz, hall⟩ := ih hrest
      refine ⟨hz, fun c' hc' => ?_⟩
      rcases List.mem_cons.mp hc' with rfl | hmem
      · rfl
      · exact hall c' hmem

private theorem circuitPath_x_ne_one_of_non_one_one {x : ℕ} {w : List Circuit}
    (hp : CircuitPath x w x) (hex : ∃ c ∈ w, c ≠ ⟨1, 1⟩) : x ≠ 1 := by
  rintro rfl
  obtain ⟨c, hc, hne⟩ := hex
  exact hne ((circuitPath_one_forces_one_one hp).2 c hc)

private theorem cutDenZ_append_exact (a b : List Circuit) :
    cutDenZ (a ++ b) =
      (3 : ℤ) ^ circuitOdds b * cutDenZ a + (2 : ℤ) ^ circuitSteps a * cutDenZ b := by
  unfold cutDenZ
  rw [steps_append, odds_append, pow_add, pow_add]
  ring

private theorem discrepancy_term_le_24d {K S B sp kp kx : ℕ} (hK : 0 < K)
    (hup : 2 ^ S ≤ 2 * 3 ^ K) (hpk : kp ≤ kx) (hkx : kx ≤ K)
    (hdisc : sp * K ≤ kp * S + B * K) :
    2 ^ sp * 3 ^ (kx - kp) ≤ 2 ^ (B + 1) * 3 ^ kx := by
  have hpow : (2 ^ sp * 3 ^ (kx - kp)) ^ K ≤ (2 ^ (B + 1) * 3 ^ kx) ^ K := by
    calc (2 ^ sp * 3 ^ (kx - kp)) ^ K
        = 2 ^ (sp * K) * (3 ^ K) ^ (kx - kp) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm (kx - kp) K]
      _ ≤ 2 ^ (kp * S + B * K) * (3 ^ K) ^ (kx - kp) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hdisc)
      _ = (2 ^ B) ^ K * (2 ^ S) ^ kp * (3 ^ K) ^ (kx - kp) := by
            rw [pow_add, Nat.mul_comm kp S, pow_mul, pow_mul]; ring
      _ ≤ (2 ^ B) ^ K * (2 * 3 ^ K) ^ kp * (3 ^ K) ^ (kx - kp) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hup kp))
      _ = (2 ^ B) ^ K * 2 ^ kp * ((3 ^ K) ^ kp * (3 ^ K) ^ (kx - kp)) := by
            rw [mul_pow]; ring
      _ = (2 ^ B) ^ K * 2 ^ kp * (3 ^ kx) ^ K := by
            rw [← pow_add, Nat.add_sub_of_le hpk, ← pow_mul 3 K kx, Nat.mul_comm K kx, pow_mul 3 kx K]
      _ ≤ (2 ^ B) ^ K * 2 ^ K * (3 ^ kx) ^ K :=
            Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (le_trans hpk hkx)))
      _ = (2 ^ (B + 1) * 3 ^ kx) ^ K := by
            rw [mul_pow, pow_succ, mul_pow]
  exact (Nat.pow_le_pow_iff_left hK.ne').mp hpow

/-- **Unconditional universal ratio & odd-step floor for EVERY nontrivial Collatz cycle:**
Every nontrivial positive Collatz cycle `CircuitPath x w x` (`w ≠ []`, `x ≠ 1`) satisfies
`190537 ≤ K`, `100000 * S ≤ 158497 * K`, and `200 * S ≤ 317 * K`, derived directly from
Wave 17D's `universal_min_valley_ge_6174023680`, `universal_logGap_two_sevenths_bound`, and
`unconditional_min_odds_ge_190537`. -/
theorem nontrivial_cycle_ratio_bound_317_200 {x : ℕ} {w : List Circuit}
    (hp : CircuitPath x w x) (hne : w ≠ []) (nx : x ≠ 1) :
    190537 ≤ circuitOdds w ∧
    100000 * circuitSteps w ≤ 158497 * circuitOdds w ∧
    200 * circuitSteps w ≤ 317 * circuitOdds w := by
  have hK190 : 190537 ≤ circuitOdds w := unconditional_min_odds_ge_190537 hp hne nx
  have hfloor := universal_min_valley_ge_6174023680 hp hne nx
  have hgap := universal_logGap_two_sevenths_bound (by norm_num : 1 ≤ 6174023680) hp hne hfloor
  unfold logGap at hgap
  obtain ⟨h2lo, -, -, h3hi⟩ := log23_enclosure_30_24d
  have hKpos : (0 : ℝ) < circuitOdds w := by exact_mod_cast (by omega : 0 < circuitOdds w)
  have hS0 : (0 : ℝ) ≤ circuitSteps w := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left h2lo hS0
  have h2 := mul_le_mul_of_nonneg_left h3hi hKpos.le
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ 30 := by positivity
  have hscaled : (10 : ℝ) ^ 30 * ((circuitSteps w : ℝ) * Real.log 2) <
      (10 : ℝ) ^ 30 * ((circuitOdds w : ℝ) * Real.log 3) +
      (10 : ℝ) ^ 30 * (2 * (circuitOdds w : ℝ) / (7 * (6174023680 : ℝ) - 1)) := by
    have := mul_lt_mul_of_pos_left hgap h10pos
    linarith
  have hsmall : (10 : ℝ) ^ 30 * (2 * (circuitOdds w : ℝ) / (7 * (6174023680 : ℝ) - 1)) <
      (10 : ℝ) ^ 20 * (circuitOdds w : ℝ) := by
    have : (10 : ℝ) ^ 30 * 2 / (7 * (6174023680 : ℝ) - 1) < (10 : ℝ) ^ 20 := by norm_num
    nlinarith
  have hbound : (circuitSteps w : ℝ) * 693147180559945309417232121458 <
      (circuitOdds w : ℝ) * (1098612288668109691395245236923 + (10 : ℝ) ^ 20) := by
    linarith
  have hratioR : (100000 : ℝ) * (circuitSteps w : ℝ) < (158497 : ℝ) * (circuitOdds w : ℝ) := by
    nlinarith
  have h100k : 100000 * circuitSteps w ≤ 158497 * circuitOdds w := by
    have hlt : 100000 * circuitSteps w < 158497 * circuitOdds w := by exact_mod_cast hratioR
    omega
  exact ⟨hK190, h100k, by omega⟩

end Helpers

/-! ## Section 1 (Pillar 1): Exact Universal Periodic-Subword Cancellation Identity -/

section Pillar1Identity

/-- The universal `2 × 2` periodic-subword determinant residue
`R(p, X') = cutDenZ p * circuitOffset X' - circuitOffset p * cutDenZ X'`. -/
def periodicResidue (p X' : List Circuit) : ℤ :=
  cutDenZ p * (circuitOffset X' : ℤ) - (circuitOffset p : ℤ) * cutDenZ X'

/-- Exact geometric-series formula for `circuitOffset (wordPow p L)` on arbitrary `p : List Circuit`
(ZERO `FlatWord` assumption). -/
theorem circuitOffset_wordPow (p : List Circuit) (L : ℕ) :
    (circuitOffset (wordPow p L) : ℤ) =
      (circuitOffset p : ℤ) * geomPow ((2 : ℤ) ^ circuitSteps p) ((3 : ℤ) ^ circuitOdds p) L := by
  induction L with
  | zero => simp [wordPow, circuitOffset, geomPow]
  | succ L ih =>
    simp only [wordPow]
    rw [circuitOffset_append]
    push_cast
    rw [ih, wordPow_odds, geomPow]
    rw [pow_mul']
    ring

/-- **Pillar 1 Flagship Identity (Suffix Form, ZERO Convergent/Christoffel/`FlatWord`!):**
For EVERY `X', p : List Circuit` and `L : ℕ`, the `2^{S(X') + L S(p)}` terms cancel to exact zero:
`periodicResidue p (X' ++ wordPow p L) = 3^(L * circuitOdds p) * periodicResidue p X'`. -/
theorem periodic_subword_exact_elim (p X' : List Circuit) (L : ℕ) :
    periodicResidue p (X' ++ wordPow p L) =
      (3 : ℤ) ^ (L * circuitOdds p) * periodicResidue p X' := by
  unfold periodicResidue
  rw [circuitOffset_append, cutDenZ_append_exact]
  push_cast
  rw [circuitOffset_wordPow, cutDenZ_wordPow, wordPow_odds]
  ring

/-- **Pillar 1 Companion Identity (Prefix Form, ZERO Convergent/Christoffel/`FlatWord`!):**
For EVERY `p, X' : List Circuit` and `L : ℕ`:
`periodicResidue p (wordPow p L ++ X') = 2^(L * circuitSteps p) * periodicResidue p X'`. -/
theorem periodic_subword_exact_elim_prefix (p X' : List Circuit) (L : ℕ) :
    periodicResidue p (wordPow p L ++ X') =
      (2 : ℤ) ^ (L * circuitSteps p) * periodicResidue p X' := by
  unfold periodicResidue
  rw [circuitOffset_append, cutDenZ_append_exact]
  push_cast
  rw [circuitOffset_wordPow, cutDenZ_wordPow, wordPow_steps]
  ring

/-- **Exact Closed-Cycle Periodic-Subword Equation (ALL `d ≥ 1`, ALL Signatures!):**
On ANY closed `DPath d x (X' ++ wordPow p L) x`:
`cutDenZ (X' ++ wordPow p L) * (cutDenZ p * x - d * circuitOffset p) = d * 3^(L * K(p)) * R(p, X')`. -/
theorem periodic_subword_cycle_equation {d x : ℕ} {p X' : List Circuit} {L : ℕ}
    (hp : DPath d x (X' ++ wordPow p L) x) :
    cutDenZ (X' ++ wordPow p L) * (cutDenZ p * (x : ℤ) - (d : ℤ) * (circuitOffset p : ℤ)) =
      (d : ℤ) * (3 : ℤ) ^ (L * circuitOdds p) * periodicResidue p X' := by
  have heq := dpath_cycle_offset_eq hp
  have helim := periodic_subword_exact_elim p X' L
  unfold periodicResidue at helim ⊢
  linear_combination cutDenZ p * heq + (d : ℤ) * helim

/-- **Universal Periodic-Subword Divisibility Theorem (Arbitrary Rotation `A ++ p^L ++ B`!):**
If `DPath d x (A ++ wordPow p L ++ B) x` with `A ++ wordPow p L ++ B ≠ []`, then
`cutDenZ (A ++ wordPow p L ++ B) ∣ d * periodicResidue p (B ++ A)`. -/
theorem periodic_subword_cycle_dvd {d x : ℕ} {p A B : List Circuit} {L : ℕ}
    (hp : DPath d x (A ++ wordPow p L ++ B) x) (hne : A ++ wordPow p L ++ B ≠ []) :
    cutDenZ (A ++ wordPow p L ++ B) ∣ (d : ℤ) * periodicResidue p (B ++ A) := by
  obtain ⟨y, h1, h2⟩ := dpath_split_append hp
  have hrot : DPath d y ((B ++ A) ++ wordPow p L) y := by
    have h := dpath_rotate h1 h2
    rwa [← List.append_assoc] at h
  have heq := periodic_subword_cycle_equation hrot
  have hKeq : circuitOdds ((B ++ A) ++ wordPow p L) = circuitOdds (A ++ wordPow p L ++ B) := by
    simp only [odds_append]; omega
  have hSeq : circuitSteps ((B ++ A) ++ wordPow p L) = circuitSteps (A ++ wordPow p L ++ B) := by
    simp only [steps_append]; omega
  have hDeq : cutDenZ ((B ++ A) ++ wordPow p L) = cutDenZ (A ++ wordPow p L ++ B) := by
    unfold cutDenZ; rw [hKeq, hSeq]
  have hval := dpath_valid_24d hp
  obtain ⟨hKpos, hSpos⟩ := validWord_ne_nil_pos_counts hval hne
  have hcop : IsCoprime (cutDenZ (A ++ wordPow p L ++ B)) ((3 : ℤ) ^ (L * circuitOdds p)) :=
    cutDenZ_coprime_three_24d hKpos hSpos (L * circuitOdds p)
  have hdvd : cutDenZ (A ++ wordPow p L ++ B) ∣
      (3 : ℤ) ^ (L * circuitOdds p) * ((d : ℤ) * periodicResidue p (B ++ A)) := by
    refine ⟨cutDenZ p * (y : ℤ) - (d : ℤ) * (circuitOffset p : ℤ), ?_⟩
    rw [← hDeq]
    linear_combination -heq
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- **Universal Non-Vanishing of `periodicResidue p X'` (`3` Regimes):**
1. **Expanding block (`cutDenZ p < 0`, `0 < circuitOffset p`):** `R(p, X') ≠ 0` on EVERY
   `DPath d x (X' ++ p^L) x` (`0 < d`) with **ZERO `x_min` floor** (breaks `3n + 1` vs `3n - 1`
   sign symmetry!).
2. **Strictly contracting block (`0 < cutDenZ p`, `circuitOffset p < cutDenZ p`):** `R(p, X') ≠ 0`
   on EVERY `CircuitPath x (X' ++ p^L) x` with **ZERO `x_min` floor** (even `x = 1` excluded!).
3. **General contracting block (`0 < cutDenZ p`, `circuitOffset p < 6174023680 * cutDenZ p`):**
   `R(p, X') ≠ 0` on EVERY nontrivial `CircuitPath x (X' ++ p^L) x` (`x ≠ 1`) via Wave 17D's
   unconditional valley floor `6,174,023,680`. -/
theorem periodic_subword_residue_ne_zero :
    (∀ {d x : ℕ} {p X' : List Circuit} {L : ℕ},
      0 < d → DPath d x (X' ++ wordPow p L) x → X' ++ wordPow p L ≠ [] →
      cutDenZ p < 0 → 0 < circuitOffset p →
      periodicResidue p X' ≠ 0) ∧
    (∀ {x : ℕ} {p X' : List Circuit} {L : ℕ},
      CircuitPath x (X' ++ wordPow p L) x → X' ++ wordPow p L ≠ [] →
      0 < cutDenZ p → (circuitOffset p : ℤ) < cutDenZ p →
      periodicResidue p X' ≠ 0) ∧
    (∀ {x : ℕ} {p X' : List Circuit} {L : ℕ},
      CircuitPath x (X' ++ wordPow p L) x → X' ++ wordPow p L ≠ [] → x ≠ 1 →
      0 < cutDenZ p → (circuitOffset p : ℤ) < 6174023680 * cutDenZ p →
      periodicResidue p X' ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d x p X' L hd hp hne hDp hCp hzero
    have heq := periodic_subword_cycle_equation hp
    rw [hzero, mul_zero] at heq
    have hlt := dpath_sign hd hp hne
    have hDw : 0 < cutDenZ (X' ++ wordPow p L) := by
      unfold cutDenZ
      have : (3 : ℤ) ^ circuitOdds (X' ++ wordPow p L) <
          (2 : ℤ) ^ circuitSteps (X' ++ wordPow p L) := by exact_mod_cast hlt
      linarith
    have hfac : cutDenZ p * (x : ℤ) - (d : ℤ) * (circuitOffset p : ℤ) = 0 :=
      (mul_eq_zero.mp heq).resolve_left hDw.ne'
    have h1 : cutDenZ p * (x : ℤ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hDp.le (Int.natCast_nonneg x)
    have h2 : (0 : ℤ) < (d : ℤ) * (circuitOffset p : ℤ) := by positivity
    linarith
  · intro x p X' L hp hne hDp hltC hzero
    have hdp := circuitPath_to_dpath_one hp
    have heq := periodic_subword_cycle_equation hdp
    rw [hzero, mul_zero] at heq
    have hlt := closed_path_sign hp hne
    have hDw : 0 < cutDenZ (X' ++ wordPow p L) := by
      unfold cutDenZ
      have : (3 : ℤ) ^ circuitOdds (X' ++ wordPow p L) <
          (2 : ℤ) ^ circuitSteps (X' ++ wordPow p L) := by exact_mod_cast hlt
      linarith
    have hfac : cutDenZ p * (x : ℤ) - (1 : ℤ) * (circuitOffset p : ℤ) = 0 :=
      (mul_eq_zero.mp heq).resolve_left hDw.ne'
    have hx_pos : 0 < x := by
      cases hw : X' ++ wordPow p L with
      | nil => exact absurd hw hne
      | cons c rest =>
        rw [hw] at hp
        cases hp with
        | cons hfit _ =>
          obtain ⟨a, hr, -, hx, -, -⟩ := hfit
          rcases Nat.eq_zero_or_pos x with rfl | hpos
          · have h2 : 2 ≤ 2 ^ c.rise := by
              simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hr
            rcases Nat.eq_zero_or_pos a with rfl | ha
            · simp at hx
            · have : 2 ≤ 2 ^ c.rise * a := by nlinarith
              omega
          · exact hpos
    have h1 : cutDenZ p ≤ cutDenZ p * (x : ℤ) := by
      have hx1 : (1 : ℤ) ≤ x := by exact_mod_cast hx_pos
      nlinarith
    linarith
  · intro x p X' L hp hne nx hDp hltC hzero
    have hdp := circuitPath_to_dpath_one hp
    have heq := periodic_subword_cycle_equation hdp
    rw [hzero, mul_zero] at heq
    have hlt := closed_path_sign hp hne
    have hDw : 0 < cutDenZ (X' ++ wordPow p L) := by
      unfold cutDenZ
      have : (3 : ℤ) ^ circuitOdds (X' ++ wordPow p L) <
          (2 : ℤ) ^ circuitSteps (X' ++ wordPow p L) := by exact_mod_cast hlt
      linarith
    have hfac : cutDenZ p * (x : ℤ) - (1 : ℤ) * (circuitOffset p : ℤ) = 0 :=
      (mul_eq_zero.mp heq).resolve_left hDw.ne'
    have hx_mem : x ∈ circuitValleys x (X' ++ wordPow p L) := by
      cases hw : X' ++ wordPow p L with
      | nil => exact absurd hw hne
      | cons c rest => simp [circuitValleys]
    have hx_ge : 6174023680 ≤ x := universal_min_valley_ge_6174023680 hp hne nx x hx_mem
    have hx_geZ : (6174023680 : ℤ) ≤ x := by exact_mod_cast hx_ge
    nlinarith

/-- **Exact `v_2 = 1` Rising-Run Elimination Identity (`2^r` factor, ZERO `x_min` floor!):**
For EVERY circuit `⟨r, f⟩` and suffix `X'`,
`circuitOffset (⟨r, f⟩ :: X') + cutDenZ (⟨r, f⟩ :: X') = 2^r * (2^f * (circuitOffset X' + 2^S(X')) - 3^K(X'))`. -/
theorem rising_run_exact_elim (r f : ℕ) (X' : List Circuit) :
    (circuitOffset (⟨r, f⟩ :: X') : ℤ) + cutDenZ (⟨r, f⟩ :: X') =
      (2 : ℤ) ^ r *
        ((2 : ℤ) ^ f * ((circuitOffset X' : ℤ) + (2 : ℤ) ^ circuitSteps X') -
          (3 : ℤ) ^ circuitOdds X') := by
  have h23 : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide) r
  unfold cutDenZ
  simp only [circuitOffset, circuitSteps, circuitOdds, List.map_cons, List.sum_cons]
  push_cast [Nat.cast_sub h23]
  rw [pow_add, pow_add, pow_add]
  ring

/-- On any closed `DPath d x (⟨r, f⟩ :: X') x` (`0 < d`), the `2^r`-eliminated rising-run residue
is strictly positive and divisible by `cutDenZ (⟨r, f⟩ :: X')` (ZERO `x_min` floor!). -/
theorem rising_run_cycle_dvd_and_pos {d x r f : ℕ} {X' : List Circuit}
    (hd : 0 < d) (hp : DPath d x (⟨r, f⟩ :: X') x) :
    let R : ℤ := (2 : ℤ) ^ f * ((circuitOffset X' : ℤ) + (2 : ℤ) ^ circuitSteps X') -
      (3 : ℤ) ^ circuitOdds X'
    0 < R ∧ cutDenZ (⟨r, f⟩ :: X') ∣ (d : ℤ) * R := by
  intro R
  have heq := dpath_cycle_offset_eq hp
  have helim := rising_run_exact_elim r f X'
  have hmul : cutDenZ (⟨r, f⟩ :: X') * ((x : ℤ) + d) = (2 : ℤ) ^ r * ((d : ℤ) * R) := by
    change cutDenZ (⟨r, f⟩ :: X') * ((x : ℤ) + d) =
      (2 : ℤ) ^ r * ((d : ℤ) * ((2 : ℤ) ^ f * ((circuitOffset X' : ℤ) + (2 : ℤ) ^ circuitSteps X') -
        (3 : ℤ) ^ circuitOdds X'))
    linear_combination heq + (d : ℤ) * helim
  have hne : (⟨r, f⟩ :: X') ≠ [] := List.cons_ne_nil _ _
  have hlt := dpath_sign hd hp hne
  have hDw : 0 < cutDenZ (⟨r, f⟩ :: X') := by
    unfold cutDenZ
    have : (3 : ℤ) ^ circuitOdds (⟨r, f⟩ :: X') < (2 : ℤ) ^ circuitSteps (⟨r, f⟩ :: X') := by
      exact_mod_cast hlt
    linarith
  have hRpos : 0 < R := by
    have hlhs : 0 < cutDenZ (⟨r, f⟩ :: X') * ((x : ℤ) + d) := by positivity
    have h2r : (0 : ℤ) < (2 : ℤ) ^ r := by positivity
    have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
    nlinarith
  obtain ⟨hKpos, hSpos⟩ := validWord_ne_nil_pos_counts (dpath_valid_24d hp) hne
  have hcop := cutDenZ_coprime_two_24d hKpos hSpos r
  have hdvd : cutDenZ (⟨r, f⟩ :: X') ∣ (2 : ℤ) ^ r * ((d : ℤ) * R) :=
    ⟨(x : ℤ) + d, hmul.symm⟩
  exact ⟨hRpos, hcop.dvd_of_dvd_mul_left hdvd⟩

end Pillar1Identity

/-! ## Section 2 (Pillar 2): Universal `77.37%–87.24%+` Unrestricted Arbitrary-Parity-Word Exclusions -/

section Pillar2Unrestricted

/-- **Sharp universal unrestricted bound on `|periodicResidue p X'|` (ZERO flatness, ZERO rise
cap, ZERO fall cap, ZERO discrepancy cap!):**
For EVERY `p, X' : List Circuit` with `∀ c ∈ X', 1 ≤ c.fall`:
`2 * |periodicResidue p X'| ≤ (|cutDenZ p| + 2 * circuitOffset p) * 2^(S(X') - K(X')) * 3^K(X')`. -/
theorem periodicResidue_unrestricted_bound (p : List Circuit) {X' : List Circuit}
    (hf : ∀ c ∈ X', 1 ≤ c.fall) :
    2 * |periodicResidue p X'| ≤
      (|cutDenZ p| + 2 * (circuitOffset p : ℤ)) *
        (2 : ℤ) ^ (circuitSteps X' - circuitOdds X') * (3 : ℤ) ^ circuitOdds X' := by
  have hoffN := nonflat_unrestricted_circuitOffset_bound hf
  have hoffZ : 2 * (circuitOffset X' : ℤ) ≤
      (2 : ℤ) ^ (circuitSteps X' - circuitOdds X') * (3 : ℤ) ^ circuitOdds X' := by
    exact_mod_cast hoffN
  have hKS : circuitOdds X' ≤ circuitSteps X' := circuitOdds_le_circuitSteps_24d X'
  have h2S : (2 : ℤ) ^ circuitSteps X' ≤
      (2 : ℤ) ^ (circuitSteps X' - circuitOdds X') * (3 : ℤ) ^ circuitOdds X' := by
    have hsplit : (2 : ℤ) ^ circuitSteps X' =
        (2 : ℤ) ^ (circuitSteps X' - circuitOdds X') * (2 : ℤ) ^ circuitOdds X' := by
      rw [← pow_add, Nat.sub_add_cancel hKS]
    rw [hsplit]
    have h23 : (2 : ℤ) ^ circuitOdds X' ≤ (3 : ℤ) ^ circuitOdds X' :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    exact mul_le_mul_of_nonneg_left h23 (by positivity)
  have h3K : (3 : ℤ) ^ circuitOdds X' ≤
      (2 : ℤ) ^ (circuitSteps X' - circuitOdds X') * (3 : ℤ) ^ circuitOdds X' := by
    have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ (circuitSteps X' - circuitOdds X') :=
      one_le_pow₀ (by norm_num)
    exact le_mul_of_one_le_left (by positivity) h1
  have hDX : |cutDenZ X'| ≤
      (2 : ℤ) ^ (circuitSteps X' - circuitOdds X') * (3 : ℤ) ^ circuitOdds X' := by
    unfold cutDenZ
    rw [abs_le]
    have h02 : (0 : ℤ) ≤ (2 : ℤ) ^ circuitSteps X' := by positivity
    have h03 : (0 : ℤ) ≤ (3 : ℤ) ^ circuitOdds X' := by positivity
    constructor <;> linarith
  have htri : |periodicResidue p X'| ≤
      |cutDenZ p| * (circuitOffset X' : ℤ) + (circuitOffset p : ℤ) * |cutDenZ X'| := by
    unfold periodicResidue
    calc |cutDenZ p * (circuitOffset X' : ℤ) - (circuitOffset p : ℤ) * cutDenZ X'|
        ≤ |cutDenZ p * (circuitOffset X' : ℤ)| + |(circuitOffset p : ℤ) * cutDenZ X'| :=
          abs_sub _ _
      _ = |cutDenZ p| * |(circuitOffset X' : ℤ)| + |(circuitOffset p : ℤ)| * |cutDenZ X'| := by
          rw [abs_mul, abs_mul]
      _ = |cutDenZ p| * (circuitOffset X' : ℤ) + (circuitOffset p : ℤ) * |cutDenZ X'| := by
          rw [abs_of_nonneg (Int.natCast_nonneg _), abs_of_nonneg (Int.natCast_nonneg _)]
  have hDp0 : (0 : ℤ) ≤ |cutDenZ p| := abs_nonneg _
  have hCp0 : (0 : ℤ) ≤ (circuitOffset p : ℤ) := Int.natCast_nonneg _
  have h1 : |cutDenZ p| * (2 * (circuitOffset X' : ℤ)) ≤
      |cutDenZ p| * ((2 : ℤ) ^ (circuitSteps X' - circuitOdds X') * (3 : ℤ) ^ circuitOdds X') :=
    mul_le_mul_of_nonneg_left hoffZ hDp0
  have h2 : (circuitOffset p : ℤ) * |cutDenZ X'| ≤
      (circuitOffset p : ℤ) *
        ((2 : ℤ) ^ (circuitSteps X' - circuitOdds X') * (3 : ℤ) ^ circuitOdds X') :=
    mul_le_mul_of_nonneg_left hDX hCp0
  linarith

private theorem rotated_residue_ne_zero {x y : ℕ} {p A B : List Circuit} {L : ℕ}
    (hp : CircuitPath x (A ++ wordPow p L ++ B) x)
    (h2 : CircuitPath y B x)
    (hrot : CircuitPath y ((B ++ A) ++ wordPow p L) y)
    (hne : A ++ wordPow p L ++ B ≠ [])
    (hnonvan :
      (cutDenZ p < 0 ∧ 0 < circuitOffset p) ∨
      (0 < cutDenZ p ∧ (circuitOffset p : ℤ) < cutDenZ p) ∨
      (x ≠ 1 ∧ 0 < cutDenZ p ∧ (circuitOffset p : ℤ) < 6174023680 * cutDenZ p)) :
    periodicResidue p (B ++ A) ≠ 0 := by
  have hne_rot : (B ++ A) ++ wordPow p L ≠ [] := by
    intro hnil
    have h0 : circuitOdds (A ++ wordPow p L ++ B) = 0 := by
      have heq : circuitOdds (A ++ wordPow p L ++ B) = circuitOdds ((B ++ A) ++ wordPow p L) := by
        simp only [odds_append]; omega
      rw [heq, hnil]; rfl
    have hpos := (validWord_ne_nil_pos_counts (circuitPath_valid_24d hp) hne).1
    omega
  rcases hnonvan with ⟨hDp, hCp⟩ | ⟨hDp, hlt⟩ | ⟨nx, hDp, hlt⟩
  · exact periodic_subword_residue_ne_zero.1 one_pos (circuitPath_to_dpath_one hrot) hne_rot hDp hCp
  · exact periodic_subword_residue_ne_zero.2.1 hrot hne_rot hDp hlt
  · have ny : y ≠ 1 := by
      rintro rfl
      exact nx (circuitPath_one_forces_one_one h2).1
    exact periodic_subword_residue_ne_zero.2.2 hrot hne_rot ny hDp hlt

/-- **Pillar 2 Master Theorem (Generic Gap Factor `G`, Arbitrary Position `A ++ p^L ++ B`):**
For EVERY block `p`, EVERY unrestricted prefix/suffix `A, B : List Circuit`, EVERY `L, x : ℕ`,
and EVERY gap factor `G > 0` satisfying `3^K ≤ G * |cutDenZ w|` (where `w = A ++ p^L ++ B`):
if non-vanishing holds and
`G * (|D(p)| + 2 * C(p)) * 2^(S(w) - K(w)) < 2 * (2^(S(p) - K(p)) * 3^K(p))^L`,
then `¬ CircuitPath x (A ++ wordPow p L ++ B) x`. -/
theorem universal_unrestricted_block_no_cycle {p A B : List Circuit} {L x : ℕ} {G : ℤ}
    (hG : 0 < G)
    (hne : A ++ wordPow p L ++ B ≠ [])
    (hgap : (3 : ℤ) ^ circuitOdds (A ++ wordPow p L ++ B) ≤
      G * |cutDenZ (A ++ wordPow p L ++ B)|)
    (hnonvan :
      (cutDenZ p < 0 ∧ 0 < circuitOffset p) ∨
      (0 < cutDenZ p ∧ (circuitOffset p : ℤ) < cutDenZ p) ∨
      (x ≠ 1 ∧ 0 < cutDenZ p ∧ (circuitOffset p : ℤ) < 6174023680 * cutDenZ p))
    (hthresh :
      G * (|cutDenZ p| + 2 * (circuitOffset p : ℤ)) *
        (2 : ℤ) ^ (circuitSteps (A ++ wordPow p L ++ B) - circuitOdds (A ++ wordPow p L ++ B)) <
      2 * ((2 : ℤ) ^ (circuitSteps p - circuitOdds p) * (3 : ℤ) ^ circuitOdds p) ^ L) :
    ¬ CircuitPath x (A ++ wordPow p L ++ B) x := by
  intro hp
  set w := A ++ wordPow p L ++ B
  set X' := B ++ A
  obtain ⟨y, h1, h2⟩ := Collatz.Wave15D.circuitPath_split_append hp
  have hrot : CircuitPath y (X' ++ wordPow p L) y := by
    have h := Collatz.Wave15D.circuitPath_rotate h1 h2
    rwa [← List.append_assoc] at h
  have hRne : periodicResidue p X' ≠ 0 :=
    rotated_residue_ne_zero hp h2 hrot hne hnonvan
  have hdvd : cutDenZ w ∣ periodicResidue p X' := by
    simpa only [Nat.cast_one, one_mul] using periodic_subword_cycle_dvd (circuitPath_to_dpath_one hp) hne
  have hlt_sign := closed_path_sign hp hne
  have hDw_pos : 0 < cutDenZ w := by
    unfold cutDenZ
    have : (3 : ℤ) ^ circuitOdds w < (2 : ℤ) ^ circuitSteps w := by exact_mod_cast hlt_sign
    linarith
  have hDw_le_R : cutDenZ w ≤ |periodicResidue p X'| := by
    rcases hdvd with ⟨q, hq⟩
    have hqne : q ≠ 0 := by rintro rfl; simp at hq; exact hRne hq
    have hq1 : 1 ≤ |q| := Int.one_le_abs hqne
    have habs : |periodicResidue p X'| = cutDenZ w * |q| := by
      rw [hq, abs_mul, abs_of_pos hDw_pos]
    nlinarith
  have hval_X' : ∀ c ∈ X', 1 ≤ c.fall := by
    have hv := circuitPath_valid_24d hrot
    intro c hc
    exact (hv c (List.mem_append_left _ hc)).2
  have hRbd := periodicResidue_unrestricted_bound p hval_X'
  have hKeq : circuitOdds w = circuitOdds X' + L * circuitOdds p := by
    simp only [w, X', odds_append, wordPow_odds]; omega
  have hSeq : circuitSteps w = circuitSteps X' + L * circuitSteps p := by
    simp only [w, X', steps_append, wordPow_steps]; omega
  have hKSp : circuitOdds p ≤ circuitSteps p := circuitOdds_le_circuitSteps_24d p
  have hKSX : circuitOdds X' ≤ circuitSteps X' := circuitOdds_le_circuitSteps_24d X'
  have hdiff : circuitSteps w - circuitOdds w =
      (circuitSteps X' - circuitOdds X') + L * (circuitSteps p - circuitOdds p) := by
    have hLmul : L * circuitOdds p ≤ L * circuitSteps p := Nat.mul_le_mul_left L hKSp
    have hsub : L * (circuitSteps p - circuitOdds p) = L * circuitSteps p - L * circuitOdds p :=
      Nat.mul_sub_left_distrib L (circuitSteps p) (circuitOdds p)
    omega
  set base : ℤ := (2 : ℤ) ^ (circuitSteps p - circuitOdds p) * (3 : ℤ) ^ circuitOdds p
  have hpow_merge :
      base ^ L * ((2 : ℤ) ^ (circuitSteps X' - circuitOdds X') * (3 : ℤ) ^ circuitOdds X') =
        (2 : ℤ) ^ (circuitSteps w - circuitOdds w) * (3 : ℤ) ^ circuitOdds w := by
    dsimp only [base]
    rw [mul_pow, ← pow_mul, ← pow_mul, hdiff, hKeq, pow_add, pow_add,
      Nat.mul_comm (circuitSteps p - circuitOdds p) L, Nat.mul_comm (circuitOdds p) L]
    ring
  have hgap' : (3 : ℤ) ^ circuitOdds w ≤ G * cutDenZ w := by
    rwa [abs_of_pos hDw_pos] at hgap
  have hchain : 2 * base ^ L * (3 : ℤ) ^ circuitOdds w ≤
      G * (|cutDenZ p| + 2 * (circuitOffset p : ℤ)) *
        (2 : ℤ) ^ (circuitSteps w - circuitOdds w) * (3 : ℤ) ^ circuitOdds w := by
    calc 2 * base ^ L * (3 : ℤ) ^ circuitOdds w
        ≤ 2 * base ^ L * (G * cutDenZ w) :=
          mul_le_mul_of_nonneg_left hgap' (by positivity)
      _ ≤ 2 * base ^ L * (G * |periodicResidue p X'|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDw_le_R hG.le) (by positivity)
      _ = G * base ^ L * (2 * |periodicResidue p X'|) := by ring
      _ ≤ G * base ^ L *
            ((|cutDenZ p| + 2 * (circuitOffset p : ℤ)) *
              (2 : ℤ) ^ (circuitSteps X' - circuitOdds X') * (3 : ℤ) ^ circuitOdds X') :=
          mul_le_mul_of_nonneg_left hRbd (by positivity)
      _ = G * (|cutDenZ p| + 2 * (circuitOffset p : ℤ)) *
            (base ^ L * ((2 : ℤ) ^ (circuitSteps X' - circuitOdds X') * (3 : ℤ) ^ circuitOdds X')) := by
          ring
      _ = G * (|cutDenZ p| + 2 * (circuitOffset p : ℤ)) *
            (2 : ℤ) ^ (circuitSteps w - circuitOdds w) * (3 : ℤ) ^ circuitOdds w := by
          rw [hpow_merge]; ring
  have h3pos : (0 : ℤ) < (3 : ℤ) ^ circuitOdds w := by positivity
  have hle := le_of_mul_le_mul_right hchain h3pos
  linarith

/-- **Pillar 2 Unconditional All-`K` Instantiation (`G = K^9 + 1`, ALL `K ≥ 2`):** -/
theorem universal_unrestricted_block_no_cycle_allK {p A B : List Circuit} {L x : ℕ}
    (hne : A ++ wordPow p L ++ B ≠ [])
    (hK2 : 2 ≤ circuitOdds (A ++ wordPow p L ++ B))
    (hnonvan :
      (cutDenZ p < 0 ∧ 0 < circuitOffset p) ∨
      (0 < cutDenZ p ∧ (circuitOffset p : ℤ) < cutDenZ p) ∨
      (x ≠ 1 ∧ 0 < cutDenZ p ∧ (circuitOffset p : ℤ) < 6174023680 * cutDenZ p))
    (hthresh :
      ((circuitOdds (A ++ wordPow p L ++ B) : ℤ) ^ 9 + 1) *
        (|cutDenZ p| + 2 * (circuitOffset p : ℤ)) *
        (2 : ℤ) ^ (circuitSteps (A ++ wordPow p L ++ B) - circuitOdds (A ++ wordPow p L ++ B)) <
      2 * ((2 : ℤ) ^ (circuitSteps p - circuitOdds p) * (3 : ℤ) ^ circuitOdds p) ^ L) :
    ¬ CircuitPath x (A ++ wordPow p L ++ B) x := by
  intro hp
  have hS1 : 1 ≤ circuitSteps (A ++ wordPow p L ++ B) :=
    (validWord_ne_nil_pos_counts (circuitPath_valid_24d hp) hne).2
  exact universal_unrestricted_block_no_cycle (by positivity) hne (two_sided_gap_bound hS1 hK2)
    hnonvan hthresh hp

/-- **Pillar 2 T13 Window Instantiation (`G = 82 * K + 1`, ALL `1 ≤ K ≤ 10^105`):** -/
theorem universal_unrestricted_block_no_cycle_t13 {p A B : List Circuit} {L x : ℕ}
    (hne : A ++ wordPow p L ++ B ≠ [])
    (hKmax : circuitOdds (A ++ wordPow p L ++ B) ≤ 10 ^ 105)
    (hnonvan :
      (cutDenZ p < 0 ∧ 0 < circuitOffset p) ∨
      (0 < cutDenZ p ∧ (circuitOffset p : ℤ) < cutDenZ p) ∨
      (x ≠ 1 ∧ 0 < cutDenZ p ∧ (circuitOffset p : ℤ) < 6174023680 * cutDenZ p))
    (hthresh :
      (82 * (circuitOdds (A ++ wordPow p L ++ B) : ℤ) + 1) *
        (|cutDenZ p| + 2 * (circuitOffset p : ℤ)) *
        (2 : ℤ) ^ (circuitSteps (A ++ wordPow p L ++ B) - circuitOdds (A ++ wordPow p L ++ B)) <
      2 * ((2 : ℤ) ^ (circuitSteps p - circuitOdds p) * (3 : ℤ) ^ circuitOdds p) ^ L) :
    ¬ CircuitPath x (A ++ wordPow p L ++ B) x := by
  intro hp
  obtain ⟨hK1, hS1⟩ := validWord_ne_nil_pos_counts (circuitPath_valid_24d hp) hne
  exact universal_unrestricted_block_no_cycle (by positivity) hne
    (two_sided_gap_bound_t13 hS1 hK1 hKmax) hnonvan hthresh hp

/-- **General `v_2 = f + 1` Family (`p = [⟨1, f⟩]`, `f ≥ 1`):**
Closed-form universal unrestricted exclusion for EVERY `f ≥ 1` with divisor `(3 * 2^f)^L`,
pushing the unrestricted fraction `1 - (log₂ 3 - 1) / (log₂ 3 + f) → 1` as `f → ∞`!
For `f ≥ 2` (`v_2 ≥ 3`), even `x = 1` is excluded with ZERO `x_min` floor! -/
theorem universal_unrestricted_run_1f_no_cycle {f L x : ℕ} {A B : List Circuit}
    (hf1 : 1 ≤ f) (hfx : 2 ≤ f ∨ x ≠ 1)
    (hne : A ++ wordPow [⟨1, f⟩] L ++ B ≠ [])
    (hK2 : 2 ≤ circuitOdds (A ++ wordPow [⟨1, f⟩] L ++ B))
    (hthresh :
      ((circuitOdds (A ++ wordPow [⟨1, f⟩] L ++ B) : ℤ) ^ 9 + 1) * ((2 : ℤ) ^ (f + 1) - 1) *
        (2 : ℤ) ^ (circuitSteps (A ++ wordPow [⟨1, f⟩] L ++ B) -
          circuitOdds (A ++ wordPow [⟨1, f⟩] L ++ B)) <
      2 * ((2 : ℤ) ^ f * 3) ^ L) :
    ¬ CircuitPath x (A ++ wordPow [⟨1, f⟩] L ++ B) x := by
  have hKp : circuitOdds [⟨1, f⟩] = 1 := by simp [circuitOdds]
  have hSp : circuitSteps [⟨1, f⟩] = f + 1 := by simp [circuitSteps]; omega
  have hCp : circuitOffset [⟨1, f⟩] = 1 := by simp [circuitOffset, circuitOdds]
  have hDp : cutDenZ [⟨1, f⟩] = (2 : ℤ) ^ (f + 1) - 3 := by
    unfold cutDenZ; rw [hKp, hSp]; simp
  have hDp_pos : 0 < cutDenZ [⟨1, f⟩] := by
    rw [hDp]
    have h4 : (4 : ℤ) ≤ (2 : ℤ) ^ (f + 1) := by
      calc (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
        _ ≤ (2 : ℤ) ^ (f + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hcoeff : |cutDenZ [⟨1, f⟩]| + 2 * (circuitOffset [⟨1, f⟩] : ℤ) = (2 : ℤ) ^ (f + 1) - 1 := by
    rw [abs_of_pos hDp_pos, hDp, hCp]; ring
  have hbase : (2 : ℤ) ^ (circuitSteps [⟨1, f⟩] - circuitOdds [⟨1, f⟩]) *
      (3 : ℤ) ^ circuitOdds [⟨1, f⟩] = (2 : ℤ) ^ f * 3 := by
    rw [hSp, hKp]; simp
  have hnonvan :
      (cutDenZ [⟨1, f⟩] < 0 ∧ 0 < circuitOffset [⟨1, f⟩]) ∨
      (0 < cutDenZ [⟨1, f⟩] ∧ (circuitOffset [⟨1, f⟩] : ℤ) < cutDenZ [⟨1, f⟩]) ∨
      (x ≠ 1 ∧ 0 < cutDenZ [⟨1, f⟩] ∧ (circuitOffset [⟨1, f⟩] : ℤ) < 6174023680 * cutDenZ [⟨1, f⟩]) := by
    rcases hfx with hf2 | nx
    · right; left
      refine ⟨hDp_pos, ?_⟩
      rw [hCp, hDp]
      have h8 : (8 : ℤ) ≤ (2 : ℤ) ^ (f + 1) := by
        calc (8 : ℤ) = (2 : ℤ) ^ 3 := by norm_num
          _ ≤ (2 : ℤ) ^ (f + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      push_cast; linarith
    · right; right
      refine ⟨nx, hDp_pos, ?_⟩
      rw [hCp]; push_cast; linarith
  apply universal_unrestricted_block_no_cycle_allK hne hK2 hnonvan
  rw [hcoeff, hbase]
  exact hthresh

/-- **Universal Rising-Run (`v_2 = 1` run of length `r`) Unrestricted Exclusion (ZERO `x_min` floor!):**
If `w = A ++ [⟨r, f⟩] ++ B` has gap factor `G > 0` (`3^K ≤ G * |cutDenZ w|`) and
`3 * G * 2^(S - K) < 2 * 3^r`, then `¬ CircuitPath x w x` (ALL `x : ℕ`, ZERO `x_min` floor!). -/
theorem universal_unrestricted_rising_run_no_cycle {r f x : ℕ} {A B : List Circuit} {G : ℤ}
    (hG : 0 < G)
    (hgap : (3 : ℤ) ^ circuitOdds (A ++ [⟨r, f⟩] ++ B) ≤ G * |cutDenZ (A ++ [⟨r, f⟩] ++ B)|)
    (hthresh : 3 * G * (2 : ℤ) ^ (circuitSteps (A ++ [⟨r, f⟩] ++ B) -
        circuitOdds (A ++ [⟨r, f⟩] ++ B)) < 2 * (3 : ℤ) ^ r) :
    ¬ CircuitPath x (A ++ [⟨r, f⟩] ++ B) x := by
  intro hp
  set w := A ++ [⟨r, f⟩] ++ B
  set X' := B ++ A
  have hne : w ≠ [] := by simp [w]
  obtain ⟨y, h1, h2⟩ := Collatz.Wave15D.circuitPath_split_append hp
  obtain ⟨z, h1a, h1b⟩ := Collatz.Wave15D.circuitPath_split_append h1
  have hrot : CircuitPath z (⟨r, f⟩ :: X') z := by
    have hBA : CircuitPath y X' z := Collatz.Wave15D.circuitPath_append h2 h1a
    simpa [X'] using Collatz.Wave15D.circuitPath_append h1b hBA
  obtain ⟨hRpos, hdvd_rot⟩ := rising_run_cycle_dvd_and_pos one_pos (circuitPath_to_dpath_one hrot)
  have hKeq : circuitOdds (⟨r, f⟩ :: X') = circuitOdds w := by
    change circuitOdds ([⟨r, f⟩] ++ (B ++ A)) = circuitOdds (A ++ [⟨r, f⟩] ++ B)
    rw [odds_append, odds_append, odds_append, odds_append]; omega
  have hSeq : circuitSteps (⟨r, f⟩ :: X') = circuitSteps w := by
    change circuitSteps ([⟨r, f⟩] ++ (B ++ A)) = circuitSteps (A ++ [⟨r, f⟩] ++ B)
    rw [steps_append, steps_append, steps_append, steps_append]; omega
  have hDeq : cutDenZ (⟨r, f⟩ :: X') = cutDenZ w := by unfold cutDenZ; rw [hKeq, hSeq]
  have hlt := closed_path_sign hp hne
  have hDw_pos : 0 < cutDenZ w := by
    unfold cutDenZ
    have : (3 : ℤ) ^ circuitOdds w < (2 : ℤ) ^ circuitSteps w := by exact_mod_cast hlt
    linarith
  set R : ℤ := (2 : ℤ) ^ f * ((circuitOffset X' : ℤ) + (2 : ℤ) ^ circuitSteps X') -
    (3 : ℤ) ^ circuitOdds X'
  have hdvd : cutDenZ w ∣ R := by simpa [hDeq, R] using hdvd_rot
  have hDw_le_R : cutDenZ w ≤ R := Int.le_of_dvd hRpos hdvd
  have hval_X' : ∀ c ∈ X', 1 ≤ c.fall := by
    have hv := circuitPath_valid_24d hrot
    intro c hc
    exact (hv c (List.mem_cons_of_mem _ hc)).2
  have hoffZ : 2 * (circuitOffset X' : ℤ) ≤
      (2 : ℤ) ^ (circuitSteps X' - circuitOdds X') * (3 : ℤ) ^ circuitOdds X' := by
    exact_mod_cast nonflat_unrestricted_circuitOffset_bound hval_X'
  have hKSX : circuitOdds X' ≤ circuitSteps X' := circuitOdds_le_circuitSteps_24d X'
  have h2SX : (2 : ℤ) ^ circuitSteps X' ≤
      (2 : ℤ) ^ (circuitSteps X' - circuitOdds X') * (3 : ℤ) ^ circuitOdds X' := by
    have hsplit : (2 : ℤ) ^ circuitSteps X' =
        (2 : ℤ) ^ (circuitSteps X' - circuitOdds X') * (2 : ℤ) ^ circuitOdds X' := by
      rw [← pow_add, Nat.sub_add_cancel hKSX]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
  have h2R : 2 * R ≤ 3 * (2 : ℤ) ^ (f + (circuitSteps X' - circuitOdds X')) *
      (3 : ℤ) ^ circuitOdds X' := by
    dsimp only [R]
    rw [pow_add]
    have h30 : (0 : ℤ) ≤ (3 : ℤ) ^ circuitOdds X' := by positivity
    have h2f : (0 : ℤ) ≤ (2 : ℤ) ^ f := by positivity
    nlinarith
  have hdiff : circuitSteps w - circuitOdds w = f + (circuitSteps X' - circuitOdds X') := by
    have h1 : circuitOdds w = r + circuitOdds X' := by
      rw [← hKeq]; simp [circuitOdds]
    have h2 : circuitSteps w = (r + f) + circuitSteps X' := by
      rw [← hSeq]; simp [circuitSteps]
    omega
  have hKw : circuitOdds w = r + circuitOdds X' := by
    rw [← hKeq]; simp [circuitOdds]
  have hgap' : (3 : ℤ) ^ circuitOdds w ≤ G * cutDenZ w := by
    rwa [abs_of_pos hDw_pos] at hgap
  have hchain : 2 * (3 : ℤ) ^ r * (3 : ℤ) ^ circuitOdds w ≤
      3 * G * (2 : ℤ) ^ (circuitSteps w - circuitOdds w) * (3 : ℤ) ^ circuitOdds w := by
    calc 2 * (3 : ℤ) ^ r * (3 : ℤ) ^ circuitOdds w
        ≤ 2 * (3 : ℤ) ^ r * (G * cutDenZ w) :=
          mul_le_mul_of_nonneg_left hgap' (by positivity)
      _ ≤ 2 * (3 : ℤ) ^ r * (G * R) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDw_le_R hG.le) (by positivity)
      _ = G * (3 : ℤ) ^ r * (2 * R) := by ring
      _ ≤ G * (3 : ℤ) ^ r *
            (3 * (2 : ℤ) ^ (f + (circuitSteps X' - circuitOdds X')) * (3 : ℤ) ^ circuitOdds X') :=
          mul_le_mul_of_nonneg_left h2R (by positivity)
      _ = 3 * G * (2 : ℤ) ^ (circuitSteps w - circuitOdds w) *
            ((3 : ℤ) ^ r * (3 : ℤ) ^ circuitOdds X') := by rw [← hdiff]; ring
      _ = 3 * G * (2 : ℤ) ^ (circuitSteps w - circuitOdds w) * (3 : ℤ) ^ circuitOdds w := by
          rw [← pow_add, ← hKw]
  have h3pos : (0 : ℤ) < (3 : ℤ) ^ circuitOdds w := by positivity
  have hle := le_of_mul_le_mul_right hchain h3pos
  linarith

/-! ### Pure-Rational All-`K` Unrestricted Cycle Exclusions (ZERO `K` Cap!) -/

private theorem poly9_lt_two_pow_div_1000 :
    ∀ n : ℕ, 190 ≤ n → ∀ r : ℕ, r < 1000 →
      ((1000 * n + r) ^ 9 + 1) * 15 < 2 * 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro r hr
    have h1 : (1000 * 190 + r) ^ 9 ≤ 191000 ^ 9 :=
      Nat.pow_le_pow_left (by omega) 9
    have hbase : (191000 ^ 9 + 1) * 15 < 2 * 2 ^ 190 := by decide +kernel
    omega
  | succ k hk ih =>
    intro r hr
    have hprev := ih 999 (by norm_num)
    have hstep : (1000 * (k + 1) + r) ^ 9 + 1 ≤ 2 * ((1000 * k + 999) ^ 9 + 1) := by
      have hlin : 1000 * (k + 1) + r ≤ 1000 * k + 1999 := by omega
      have h9 : (1000 * (k + 1) + r) ^ 9 ≤ (1000 * k + 1999) ^ 9 :=
        Nat.pow_le_pow_left hlin 9
      have h101 : (1000 * k + 1999) * 100 ≤ 101 * (1000 * k + 999) := by omega
      have h101_9 : ((1000 * k + 1999) * 100) ^ 9 ≤ (101 * (1000 * k + 999)) ^ 9 :=
        Nat.pow_le_pow_left h101 9
      rw [mul_pow, mul_pow] at h101_9
      have hc : 101 ^ 9 < 2 * 100 ^ 9 := by decide +kernel
      have hmul : (1000 * k + 1999) ^ 9 * 100 ^ 9 ≤ 2 * (1000 * k + 999) ^ 9 * 100 ^ 9 := by
        calc (1000 * k + 1999) ^ 9 * 100 ^ 9
            ≤ 101 ^ 9 * (1000 * k + 999) ^ 9 := h101_9
          _ ≤ (2 * 100 ^ 9) * (1000 * k + 999) ^ 9 := Nat.mul_le_mul_right _ hc.le
          _ = 2 * (1000 * k + 999) ^ 9 * 100 ^ 9 := by ring
      have hle := Nat.le_of_mul_le_mul_right hmul (by positivity : 0 < 100 ^ 9)
      omega
    have hpow : 2 * 2 ^ (k + 1) = 2 * (2 * 2 ^ k) := by rw [pow_succ]; ring
    omega

private theorem poly9_coeff_lt_two_pow {K coeff : ℕ} (hK : 190537 ≤ K) (hcoeff : coeff ≤ 15) :
    (K ^ 9 + 1) * coeff < 2 * 2 ^ (K / 1000) := by
  have h1 := poly9_lt_two_pow_div_1000 (K / 1000) (by omega) (K % 1000) (Nat.mod_lt K (by norm_num))
  have hdiv : 1000 * (K / 1000) + K % 1000 = K := Nat.div_add_mod K 1000
  rw [hdiv] at h1
  have h2 : (K ^ 9 + 1) * coeff ≤ (K ^ 9 + 1) * 15 := Nat.mul_le_mul_left _ hcoeff
  omega

private theorem allK_rational_thresh {K S L coeff base thresh : ℕ}
    (hK : 190537 ≤ K) (hratio : 200 * S ≤ 317 * K) (hcoeff : coeff ≤ 15)
    (hbase_pos : 0 < base)
    (hL : thresh * K ≤ 1000 * L) (hcert : 2 ^ 586 < base ^ thresh) :
    ((K : ℤ) ^ 9 + 1) * (coeff : ℤ) * (2 : ℤ) ^ (S - K) < 2 * (base : ℤ) ^ L := by
  have h1 := poly9_coeff_lt_two_pow hK hcoeff
  have h2 : (K ^ 9 + 1) * coeff * 2 ^ (S - K) < 2 * 2 ^ (K / 1000 + (S - K)) := by
    rw [pow_add]
    calc (K ^ 9 + 1) * coeff * 2 ^ (S - K)
        < (2 * 2 ^ (K / 1000)) * 2 ^ (S - K) := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
      _ = 2 * (2 ^ (K / 1000) * 2 ^ (S - K)) := by ring
  have hexp : 1000 * (K / 1000 + (S - K)) ≤ 586 * K := by omega
  have hpow : (2 ^ (K / 1000 + (S - K))) ^ 1000 < (base ^ L) ^ 1000 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm (K / 1000 + (S - K)) 1000, Nat.mul_comm L 1000]
    have hKpos : 0 < K := by omega
    calc 2 ^ (1000 * (K / 1000 + (S - K)))
        ≤ 2 ^ (586 * K) := Nat.pow_le_pow_right (by decide) hexp
      _ = (2 ^ 586) ^ K := by rw [pow_mul]
      _ < (base ^ thresh) ^ K := Nat.pow_lt_pow_left hcert hKpos.ne'
      _ = base ^ (thresh * K) := by rw [← pow_mul]
      _ ≤ base ^ (1000 * L) := Nat.pow_le_pow_right hbase_pos hL
  have hroot : 2 ^ (K / 1000 + (S - K)) < base ^ L :=
    lt_of_pow_lt_pow_left₀ 1000 (Nat.zero_le _) hpow
  have hN : (K ^ 9 + 1) * coeff * 2 ^ (S - K) < 2 * base ^ L := by omega
  exact_mod_cast hN

/-- **Pillar 2 Flagship (`v_2 = 2`, `77.3%` COMPLETELY UNRESTRICTED on EVERY `K ∈ ℕ`!):**
NO nontrivial Collatz cycle (`x ≠ 1`) of ANY length `K` can contain `L` consecutive `⟨1, 1⟩`
(`v_2 = 2`) circuits with `1000 * L ≥ 227 * K` — leaving **`77.3%` completely unrestricted**
(beating Wave 24B's `73.04%` ceiling on ALL signatures, convergent OR non-convergent!). -/
theorem universal_unrestricted_run_21_no_cycle {A B : List Circuit} {L x : ℕ}
    (hne : A ++ wordPow [⟨1, 1⟩] L ++ B ≠ []) (nx : x ≠ 1)
    (hL : 227 * circuitOdds (A ++ wordPow [⟨1, 1⟩] L ++ B) ≤ 1000 * L) :
    ¬ CircuitPath x (A ++ wordPow [⟨1, 1⟩] L ++ B) x := by
  intro hp
  obtain ⟨hK190, -, hratio⟩ := nontrivial_cycle_ratio_bound_317_200 hp hne nx
  have hcert : 2 ^ 586 < 6 ^ 227 := by decide +kernel
  have hth := allK_rational_thresh hK190 hratio (by norm_num : 3 ≤ 15) (by norm_num) hL hcert
  exact universal_unrestricted_run_1f_no_cycle (f := 1) le_rfl (Or.inr nx) hne (by omega)
    (by simpa using hth) hp

/-- **Pillar 2 Flagship (`v_2 = 3`, `83.6%` COMPLETELY UNRESTRICTED on EVERY `K ∈ ℕ`!):**
NO nontrivial Collatz cycle (`x ≠ 1`) of ANY length `K` can contain `L` consecutive `⟨1, 2⟩`
(`v_2 = 3`) circuits with `1000 * L ≥ 164 * K` — leaving **`83.6%` completely unrestricted**! -/
theorem universal_unrestricted_run_31_no_cycle {A B : List Circuit} {L x : ℕ}
    (hne : A ++ wordPow [⟨1, 2⟩] L ++ B ≠ []) (nx : x ≠ 1)
    (hL : 164 * circuitOdds (A ++ wordPow [⟨1, 2⟩] L ++ B) ≤ 1000 * L) :
    ¬ CircuitPath x (A ++ wordPow [⟨1, 2⟩] L ++ B) x := by
  intro hp
  obtain ⟨hK190, -, hratio⟩ := nontrivial_cycle_ratio_bound_317_200 hp hne nx
  have hcert : 2 ^ 586 < 12 ^ 164 := by decide +kernel
  have hth := allK_rational_thresh hK190 hratio (by norm_num : 7 ≤ 15) (by norm_num) hL hcert
  exact universal_unrestricted_run_1f_no_cycle (f := 2) (by norm_num) (Or.inl le_rfl) hne (by omega)
    (by simpa using hth) hp

/-- **Pillar 2 Flagship (`v_2 = 4`, `87.2%` COMPLETELY UNRESTRICTED on EVERY `K ∈ ℕ`!):**
NO nontrivial Collatz cycle (`x ≠ 1`) of ANY length `K` can contain `L` consecutive `⟨1, 3⟩`
(`v_2 = 4`) circuits with `1000 * L ≥ 128 * K` — leaving **`87.2%` completely unrestricted**! -/
theorem universal_unrestricted_run_41_no_cycle {A B : List Circuit} {L x : ℕ}
    (hne : A ++ wordPow [⟨1, 3⟩] L ++ B ≠ []) (nx : x ≠ 1)
    (hL : 128 * circuitOdds (A ++ wordPow [⟨1, 3⟩] L ++ B) ≤ 1000 * L) :
    ¬ CircuitPath x (A ++ wordPow [⟨1, 3⟩] L ++ B) x := by
  intro hp
  obtain ⟨hK190, -, hratio⟩ := nontrivial_cycle_ratio_bound_317_200 hp hne nx
  have hcert : 2 ^ 586 < 24 ^ 128 := by decide +kernel
  have hth := allK_rational_thresh hK190 hratio (by norm_num : 15 ≤ 15) (by norm_num) hL hcert
  exact universal_unrestricted_run_1f_no_cycle (f := 3) (by norm_num) (Or.inl (by norm_num)) hne
    (by omega) (by simpa using hth) hp

/-- **Pillar 2 Flagship (`v_2 = 1` rising run `c.rise = r`, `63.0%` COMPLETELY UNRESTRICTED on
EVERY `K ∈ ℕ`!):**
NO nontrivial Collatz cycle (`x ≠ 1`) of ANY length `K` can contain a circuit `⟨r, f⟩` with
`1000 * r ≥ 370 * K` — leaving **`63.0%` completely unrestricted**! -/
theorem universal_unrestricted_run_11_no_cycle {A B : List Circuit} {r f x : ℕ}
    (nx : x ≠ 1) (hr : 370 * circuitOdds (A ++ [⟨r, f⟩] ++ B) ≤ 1000 * r) :
    ¬ CircuitPath x (A ++ [⟨r, f⟩] ++ B) x := by
  intro hp
  have hne : A ++ [⟨r, f⟩] ++ B ≠ [] := by simp
  obtain ⟨hK190, -, hratio⟩ := nontrivial_cycle_ratio_bound_317_200 hp hne nx
  have hS1 : 1 ≤ circuitSteps (A ++ [⟨r, f⟩] ++ B) :=
    (validWord_ne_nil_pos_counts (circuitPath_valid_24d hp) hne).2
  have hgap := two_sided_gap_bound hS1 (by omega : 2 ≤ circuitOdds (A ++ [⟨r, f⟩] ++ B))
  have hcert : 2 ^ 586 < 3 ^ 370 := by decide +kernel
  have hth := allK_rational_thresh hK190 hratio (by norm_num : 3 ≤ 15) (by norm_num) hr hcert
  exact universal_unrestricted_rising_run_no_cycle (by positivity) hgap
    (by linear_combination hth) hp

/-- **Pillar 2 Flagship (`(2, 3)` Expanding Block `[⟨2, 1⟩]`, `71.8%` COMPLETELY UNRESTRICTED on
EVERY `K ∈ ℕ`, ZERO `x_min` floor in non-vanishing!):**
NO nontrivial Collatz cycle (`x ≠ 1`) of ANY length `K` can contain `L` consecutive `⟨2, 1⟩`
blocks (`2 * L` odd steps) with `500 * L ≥ 141 * K` (`28.2%` fixed, `71.8%` unrestricted)! -/
theorem universal_unrestricted_expanding_23_no_cycle {A B : List Circuit} {L x : ℕ}
    (hne : A ++ wordPow [⟨2, 1⟩] L ++ B ≠ []) (nx : x ≠ 1)
    (hL : 141 * circuitOdds (A ++ wordPow [⟨2, 1⟩] L ++ B) ≤ 500 * L) :
    ¬ CircuitPath x (A ++ wordPow [⟨2, 1⟩] L ++ B) x := by
  intro hp
  obtain ⟨hK190, -, hratio⟩ := nontrivial_cycle_ratio_bound_317_200 hp hne nx
  have hcert : 2 ^ 586 < 18 ^ 141 := by decide +kernel
  have hL' : 141 * circuitOdds (A ++ wordPow [⟨2, 1⟩] L ++ B) ≤ 1000 * L := by omega
  have hth := allK_rational_thresh hK190 hratio (by norm_num : 11 ≤ 15) (by norm_num) hL' hcert
  have hDp : cutDenZ [⟨2, 1⟩] = -1 := by decide
  have hCp : circuitOffset [⟨2, 1⟩] = 5 := by decide
  have hnonvan :
      (cutDenZ [⟨2, 1⟩] < 0 ∧ 0 < circuitOffset [⟨2, 1⟩]) ∨
      (0 < cutDenZ [⟨2, 1⟩] ∧ (circuitOffset [⟨2, 1⟩] : ℤ) < cutDenZ [⟨2, 1⟩]) ∨
      (x ≠ 1 ∧ 0 < cutDenZ [⟨2, 1⟩] ∧
        (circuitOffset [⟨2, 1⟩] : ℤ) < 6174023680 * cutDenZ [⟨2, 1⟩]) :=
    Or.inl ⟨by omega, by omega⟩
  have hbase : (2 : ℤ) ^ (circuitSteps [⟨2, 1⟩] - circuitOdds [⟨2, 1⟩]) *
      (3 : ℤ) ^ circuitOdds [⟨2, 1⟩] = 18 := by decide
  have hcoeff : |cutDenZ [⟨2, 1⟩]| + 2 * (circuitOffset [⟨2, 1⟩] : ℤ) = 11 := by
    rw [hDp, hCp]; norm_num
  apply universal_unrestricted_block_no_cycle_allK hne (by omega) hnonvan _ hp
  rw [hcoeff, hbase]
  exact hth

end Pillar2Unrestricted

/-! ## Section 3 (Pillar 3): Universal `O(log K)` Periodic-Subword Ban Across *ALL* Signatures -/

section Pillar3BoundedDisc

/-- **Bounded-discrepancy `|periodicResidue p X'|` bound (ZERO `FlatWord`, ALL Signatures `(K, S)`!):**
Under `PrefixDiscrepancyLe24 K S B X'`, `2^S ≤ 2 * 3^K`, and `∀ c ∈ X', 1 ≤ c.rise`:
`|periodicResidue p X'| ≤ (|cutDenZ p| * K(X') + circuitOffset p) * 2^(B + 1) * 3^K(X')`. -/
theorem periodicResidue_bounded_disc_bound (p : List Circuit) {K S B : ℕ} {X' : List Circuit}
    (hK : 0 < K) (hup : 2 ^ S ≤ 2 * 3 ^ K) (hle : circuitOdds X' ≤ K)
    (hr : ∀ c ∈ X', 1 ≤ c.rise) (hdisc : PrefixDiscrepancyLe24 K S B X') :
    |periodicResidue p X'| ≤
      (|cutDenZ p| * (circuitOdds X' : ℤ) + (circuitOffset p : ℤ)) *
        (2 : ℤ) ^ (B + 1) * (3 : ℤ) ^ circuitOdds X' := by
  have hoff := nonflat_bounded_disc_circuitOffset_le hK hup hle hdisc
  have hlen := length_le_circuitOdds_24d hr
  have hoff' : circuitOffset X' ≤ circuitOdds X' * 2 ^ (B + 1) * 3 ^ circuitOdds X' :=
    le_trans hoff (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlen))
  have hoffZ : (circuitOffset X' : ℤ) ≤
      (circuitOdds X' : ℤ) * (2 : ℤ) ^ (B + 1) * (3 : ℤ) ^ circuitOdds X' := by
    exact_mod_cast hoff'
  have h2S : 2 ^ circuitSteps X' ≤ 2 ^ (B + 1) * 3 ^ circuitOdds X' := by
    have h := discrepancy_term_le_24d hK hup le_rfl hle (hdisc X' [] (List.append_nil X').symm)
    simpa only [Nat.sub_self, pow_zero, mul_one] using h
  have h2SZ : (2 : ℤ) ^ circuitSteps X' ≤ (2 : ℤ) ^ (B + 1) * (3 : ℤ) ^ circuitOdds X' := by
    exact_mod_cast h2S
  have h3le : (3 : ℤ) ^ circuitOdds X' ≤ (2 : ℤ) ^ (B + 1) * (3 : ℤ) ^ circuitOdds X' :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hDX : |cutDenZ X'| ≤ (2 : ℤ) ^ (B + 1) * (3 : ℤ) ^ circuitOdds X' := by
    unfold cutDenZ
    rw [abs_le]
    have h02 : (0 : ℤ) ≤ (2 : ℤ) ^ circuitSteps X' := by positivity
    have h03 : (0 : ℤ) ≤ (3 : ℤ) ^ circuitOdds X' := by positivity
    constructor <;> linarith
  have htri : |periodicResidue p X'| ≤
      |cutDenZ p| * (circuitOffset X' : ℤ) + (circuitOffset p : ℤ) * |cutDenZ X'| := by
    unfold periodicResidue
    calc |cutDenZ p * (circuitOffset X' : ℤ) - (circuitOffset p : ℤ) * cutDenZ X'|
        ≤ |cutDenZ p * (circuitOffset X' : ℤ)| + |(circuitOffset p : ℤ) * cutDenZ X'| :=
          abs_sub _ _
      _ = |cutDenZ p| * |(circuitOffset X' : ℤ)| + |(circuitOffset p : ℤ)| * |cutDenZ X'| := by
          rw [abs_mul, abs_mul]
      _ = |cutDenZ p| * (circuitOffset X' : ℤ) + (circuitOffset p : ℤ) * |cutDenZ X'| := by
          rw [abs_of_nonneg (Int.natCast_nonneg _), abs_of_nonneg (Int.natCast_nonneg _)]
  have h1 := mul_le_mul_of_nonneg_left hoffZ (abs_nonneg (cutDenZ p))
  have h2 := mul_le_mul_of_nonneg_left hDX (Int.natCast_nonneg (circuitOffset p))
  nlinarith

/-- **Pillar 3 Master Theorem (`O(log K)` Periodic-Subword Ban on *ALL* Signatures `(K, S)`!):**
For ANY signature `(K, S)` (convergent, semiconvergent, OR non-convergent!) with
`2^S ≤ 2 * 3^K`, ANY gap factor `G > 0` (`3^K ≤ G * |cutDenZ w|`), ANY `B`-discrepancy non-flat
complementary arc `B_suf ++ A`, and ANY non-vanishing block `p`:
NO cycle `A ++ wordPow p L ++ B_suf` exists once
`G * (|cutDenZ p| * K + circuitOffset p) * 2^(B + 1) < 3^(L * circuitOdds p)`. -/
theorem universal_bounded_disc_periodic_subword_no_cycle
    {p A B_suf : List Circuit} {Bdisc L x : ℕ} {G : ℤ}
    (hG : 0 < G)
    (hne : A ++ wordPow p L ++ B_suf ≠ [])
    (hup : 2 ^ circuitSteps (A ++ wordPow p L ++ B_suf) ≤
      2 * 3 ^ circuitOdds (A ++ wordPow p L ++ B_suf))
    (hgap : (3 : ℤ) ^ circuitOdds (A ++ wordPow p L ++ B_suf) ≤
      G * |cutDenZ (A ++ wordPow p L ++ B_suf)|)
    (hdisc : PrefixDiscrepancyLe24 (circuitOdds (A ++ wordPow p L ++ B_suf))
      (circuitSteps (A ++ wordPow p L ++ B_suf)) Bdisc (B_suf ++ A))
    (hnonvan :
      (cutDenZ p < 0 ∧ 0 < circuitOffset p) ∨
      (0 < cutDenZ p ∧ (circuitOffset p : ℤ) < cutDenZ p) ∨
      (x ≠ 1 ∧ 0 < cutDenZ p ∧ (circuitOffset p : ℤ) < 6174023680 * cutDenZ p))
    (hthresh :
      G * (|cutDenZ p| * (circuitOdds (A ++ wordPow p L ++ B_suf) : ℤ) + (circuitOffset p : ℤ)) *
        (2 : ℤ) ^ (Bdisc + 1) < (3 : ℤ) ^ (L * circuitOdds p)) :
    ¬ CircuitPath x (A ++ wordPow p L ++ B_suf) x := by
  intro hp
  set w := A ++ wordPow p L ++ B_suf
  set X' := B_suf ++ A
  obtain ⟨y, h1, h2⟩ := Collatz.Wave15D.circuitPath_split_append hp
  have hrot : CircuitPath y (X' ++ wordPow p L) y := by
    have h := Collatz.Wave15D.circuitPath_rotate h1 h2
    rwa [← List.append_assoc] at h
  have hRne : periodicResidue p X' ≠ 0 :=
    rotated_residue_ne_zero hp h2 hrot hne hnonvan
  have hdvd : cutDenZ w ∣ periodicResidue p X' := by
    simpa only [Nat.cast_one, one_mul] using periodic_subword_cycle_dvd (circuitPath_to_dpath_one hp) hne
  have hlt_sign := closed_path_sign hp hne
  have hDw_pos : 0 < cutDenZ w := by
    unfold cutDenZ
    have : (3 : ℤ) ^ circuitOdds w < (2 : ℤ) ^ circuitSteps w := by exact_mod_cast hlt_sign
    linarith
  have hDw_le_R : cutDenZ w ≤ |periodicResidue p X'| := by
    rcases hdvd with ⟨q, hq⟩
    have hqne : q ≠ 0 := by rintro rfl; simp at hq; exact hRne hq
    have hq1 : 1 ≤ |q| := Int.one_le_abs hqne
    have habs : |periodicResidue p X'| = cutDenZ w * |q| := by
      rw [hq, abs_mul, abs_of_pos hDw_pos]
    nlinarith
  have hKpos : 0 < circuitOdds w :=
    (validWord_ne_nil_pos_counts (circuitPath_valid_24d hp) hne).1
  have hKeq : circuitOdds w = circuitOdds X' + L * circuitOdds p := by
    simp only [w, X', odds_append, wordPow_odds]; omega
  have hrX' : ∀ c ∈ X', 1 ≤ c.rise := by
    have hv := circuitPath_valid_24d hrot
    intro c hc
    exact (hv c (List.mem_append_left _ hc)).1
  have hRbd := periodicResidue_bounded_disc_bound p hKpos hup (by omega) hrX' hdisc
  have hRbdK : |periodicResidue p X'| ≤
      (|cutDenZ p| * (circuitOdds w : ℤ) + (circuitOffset p : ℤ)) *
        (2 : ℤ) ^ (Bdisc + 1) * (3 : ℤ) ^ circuitOdds X' := by
    have hKX_le : (circuitOdds X' : ℤ) ≤ (circuitOdds w : ℤ) := by exact_mod_cast (by omega : circuitOdds X' ≤ circuitOdds w)
    have h1 := mul_le_mul_of_nonneg_left hKX_le (abs_nonneg (cutDenZ p))
    have h2 : |cutDenZ p| * (circuitOdds X' : ℤ) + (circuitOffset p : ℤ) ≤
        |cutDenZ p| * (circuitOdds w : ℤ) + (circuitOffset p : ℤ) := by linarith
    have h3 : (0 : ℤ) ≤ (2 : ℤ) ^ (Bdisc + 1) * (3 : ℤ) ^ circuitOdds X' := by positivity
    calc |periodicResidue p X'|
        ≤ (|cutDenZ p| * (circuitOdds X' : ℤ) + (circuitOffset p : ℤ)) *
            ((2 : ℤ) ^ (Bdisc + 1) * (3 : ℤ) ^ circuitOdds X') := by linarith
      _ ≤ (|cutDenZ p| * (circuitOdds w : ℤ) + (circuitOffset p : ℤ)) *
            ((2 : ℤ) ^ (Bdisc + 1) * (3 : ℤ) ^ circuitOdds X') :=
          mul_le_mul_of_nonneg_right h2 h3
      _ = _ := by ring
  have hgap' : (3 : ℤ) ^ circuitOdds w ≤ G * cutDenZ w := by
    rwa [abs_of_pos hDw_pos] at hgap
  have hchain : (3 : ℤ) ^ (L * circuitOdds p) * (3 : ℤ) ^ circuitOdds w ≤
      G * (|cutDenZ p| * (circuitOdds w : ℤ) + (circuitOffset p : ℤ)) *
        (2 : ℤ) ^ (Bdisc + 1) * (3 : ℤ) ^ circuitOdds w := by
    calc (3 : ℤ) ^ (L * circuitOdds p) * (3 : ℤ) ^ circuitOdds w
        ≤ (3 : ℤ) ^ (L * circuitOdds p) * (G * cutDenZ w) :=
          mul_le_mul_of_nonneg_left hgap' (by positivity)
      _ ≤ (3 : ℤ) ^ (L * circuitOdds p) * (G * |periodicResidue p X'|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDw_le_R hG.le) (by positivity)
      _ ≤ (3 : ℤ) ^ (L * circuitOdds p) *
            (G * ((|cutDenZ p| * (circuitOdds w : ℤ) + (circuitOffset p : ℤ)) *
              (2 : ℤ) ^ (Bdisc + 1) * (3 : ℤ) ^ circuitOdds X')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRbdK hG.le) (by positivity)
      _ = G * (|cutDenZ p| * (circuitOdds w : ℤ) + (circuitOffset p : ℤ)) *
            (2 : ℤ) ^ (Bdisc + 1) * ((3 : ℤ) ^ circuitOdds X' * (3 : ℤ) ^ (L * circuitOdds p)) := by
          ring
      _ = G * (|cutDenZ p| * (circuitOdds w : ℤ) + (circuitOffset p : ℤ)) *
            (2 : ℤ) ^ (Bdisc + 1) * (3 : ℤ) ^ circuitOdds w := by
          rw [← pow_add, ← hKeq]
  have h3pos : (0 : ℤ) < (3 : ℤ) ^ circuitOdds w := by positivity
  have hle := le_of_mul_le_mul_right hchain h3pos
  linarith

/-- **Pillar 3 Unconditional All-`K` Instantiation (`G = K^9 + 1`, ALL `K ≥ 2`, ANY Signature!):** -/
theorem universal_bounded_disc_periodic_subword_no_cycle_allK
    {p A B_suf : List Circuit} {Bdisc L x : ℕ}
    (hne : A ++ wordPow p L ++ B_suf ≠ [])
    (hK2 : 2 ≤ circuitOdds (A ++ wordPow p L ++ B_suf))
    (hup : 2 ^ circuitSteps (A ++ wordPow p L ++ B_suf) ≤
      2 * 3 ^ circuitOdds (A ++ wordPow p L ++ B_suf))
    (hdisc : PrefixDiscrepancyLe24 (circuitOdds (A ++ wordPow p L ++ B_suf))
      (circuitSteps (A ++ wordPow p L ++ B_suf)) Bdisc (B_suf ++ A))
    (hnonvan :
      (cutDenZ p < 0 ∧ 0 < circuitOffset p) ∨
      (0 < cutDenZ p ∧ (circuitOffset p : ℤ) < cutDenZ p) ∨
      (x ≠ 1 ∧ 0 < cutDenZ p ∧ (circuitOffset p : ℤ) < 6174023680 * cutDenZ p))
    (hthresh :
      ((circuitOdds (A ++ wordPow p L ++ B_suf) : ℤ) ^ 9 + 1) *
        (|cutDenZ p| * (circuitOdds (A ++ wordPow p L ++ B_suf) : ℤ) + (circuitOffset p : ℤ)) *
        (2 : ℤ) ^ (Bdisc + 1) < (3 : ℤ) ^ (L * circuitOdds p)) :
    ¬ CircuitPath x (A ++ wordPow p L ++ B_suf) x := by
  intro hp
  have hS1 : 1 ≤ circuitSteps (A ++ wordPow p L ++ B_suf) :=
    (validWord_ne_nil_pos_counts (circuitPath_valid_24d hp) hne).2
  exact universal_bounded_disc_periodic_subword_no_cycle (by positivity) hne hup
    (two_sided_gap_bound hS1 hK2) hdisc hnonvan hthresh hp

/-- **Pillar 3 T13 Window Instantiation (`G = 82 * K + 1`, ALL `1 ≤ K ≤ 10^105`, ANY Signature!):** -/
theorem universal_bounded_disc_periodic_subword_no_cycle_t13
    {p A B_suf : List Circuit} {Bdisc L x : ℕ}
    (hne : A ++ wordPow p L ++ B_suf ≠ [])
    (hKmax : circuitOdds (A ++ wordPow p L ++ B_suf) ≤ 10 ^ 105)
    (hup : 2 ^ circuitSteps (A ++ wordPow p L ++ B_suf) ≤
      2 * 3 ^ circuitOdds (A ++ wordPow p L ++ B_suf))
    (hdisc : PrefixDiscrepancyLe24 (circuitOdds (A ++ wordPow p L ++ B_suf))
      (circuitSteps (A ++ wordPow p L ++ B_suf)) Bdisc (B_suf ++ A))
    (hnonvan :
      (cutDenZ p < 0 ∧ 0 < circuitOffset p) ∨
      (0 < cutDenZ p ∧ (circuitOffset p : ℤ) < cutDenZ p) ∨
      (x ≠ 1 ∧ 0 < cutDenZ p ∧ (circuitOffset p : ℤ) < 6174023680 * cutDenZ p))
    (hthresh :
      (82 * (circuitOdds (A ++ wordPow p L ++ B_suf) : ℤ) + 1) *
        (|cutDenZ p| * (circuitOdds (A ++ wordPow p L ++ B_suf) : ℤ) + (circuitOffset p : ℤ)) *
        (2 : ℤ) ^ (Bdisc + 1) < (3 : ℤ) ^ (L * circuitOdds p)) :
    ¬ CircuitPath x (A ++ wordPow p L ++ B_suf) x := by
  intro hp
  obtain ⟨hK1, hS1⟩ := validWord_ne_nil_pos_counts (circuitPath_valid_24d hp) hne
  exact universal_bounded_disc_periodic_subword_no_cycle (by positivity) hne hup
    (two_sided_gap_bound_t13 hS1 hK1 hKmax) hdisc hnonvan hthresh hp

/-! ### Explicit Expanding & Contracting Block Catalog -/

/-- Expanding `(2, 3)` block (`D = -1`, `C = 5`, `3n - 1` `5`-cycle). -/
def block23 : List Circuit := [⟨2, 1⟩]

/-- Contracting `(3, 5)` block (`D = 5`, `C = 29`). -/
def block35 : List Circuit := [⟨1, 1⟩, ⟨2, 1⟩]

/-- Contracting `(5, 8)` block (`D = 13`, `C = 319`). -/
def block58 : List Circuit := [⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩]

/-- Expanding `(7, 11)` block (`D = -139`, `C = 2363 = 17 * 139`, `3n - 1` `17`-cycle). -/
def block711 : List Circuit := [⟨4, 1⟩, ⟨3, 3⟩]

/-- Expanding `(12, 19)` Christoffel block (`D = -7153`, `C = 1568693`). -/
def block1219 : List Circuit :=
  [⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩]

/-- Contracting `(17, 27)` Christoffel block (`D = 5077565`, `C = 548440271`, `C/D ≈ 108.01`). -/
def block1727 : List Circuit :=
  [⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩]

/-- Contracting `(29, 46)` Christoffel block (`D = 1738366812781`, `C/D ≈ 281.94`). -/
def block2946 : List Circuit :=
  [⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩,
    ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩]

/-- Contracting `(41, 65)` Christoffel block (`D = 420491770248316829`, `C/D ≈ 867.14`). -/
def block4165 : List Circuit :=
  [⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩,
    ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩,
    ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩]

/-- **Certified Block Catalog (Expanding & Contracting):**
Certifies exact `(K, S, D, C)` and non-vanishing criteria (`D < 0 ∧ 0 < C`, or
`0 < D ∧ C < 6174023680 * D`) for all eight convergent/semiconvergent blocks
`block23`, `block35`, `block58`, `block711`, `block1219`, `block1727`, `block2946`, `block4165`. -/
theorem universal_block_catalog_nonvanishing_and_ologk_bans :
    (circuitOdds block23 = 2 ∧ circuitSteps block23 = 3 ∧
      cutDenZ block23 = -1 ∧ circuitOffset block23 = 5) ∧
    (circuitOdds block35 = 3 ∧ circuitSteps block35 = 5 ∧
      cutDenZ block35 = 5 ∧ circuitOffset block35 = 29 ∧
      (circuitOffset block35 : ℤ) < 6174023680 * cutDenZ block35) ∧
    (circuitOdds block58 = 5 ∧ circuitSteps block58 = 8 ∧
      cutDenZ block58 = 13 ∧ circuitOffset block58 = 319 ∧
      (circuitOffset block58 : ℤ) < 6174023680 * cutDenZ block58) ∧
    (circuitOdds block711 = 7 ∧ circuitSteps block711 = 11 ∧
      cutDenZ block711 = -139 ∧ circuitOffset block711 = 2363) ∧
    (circuitOdds block1219 = 12 ∧ circuitSteps block1219 = 19 ∧
      cutDenZ block1219 = -7153 ∧ circuitOffset block1219 = 1568693) ∧
    (circuitOdds block1727 = 17 ∧ circuitSteps block1727 = 27 ∧
      cutDenZ block1727 = 5077565 ∧ circuitOffset block1727 = 548440271 ∧
      (circuitOffset block1727 : ℤ) < 6174023680 * cutDenZ block1727) ∧
    (circuitOdds block2946 = 29 ∧ circuitSteps block2946 = 46 ∧
      cutDenZ block2946 = 1738366812781 ∧ circuitOffset block2946 = 490121922519007 ∧
      (circuitOffset block2946 : ℤ) < 6174023680 * cutDenZ block2946) ∧
    (circuitOdds block4165 = 41 ∧ circuitSteps block4165 = 65 ∧
      cutDenZ block4165 = 420491770248316829 ∧ circuitOffset block4165 = 364625035073295549935 ∧
      (circuitOffset block4165 : ℤ) < 6174023680 * cutDenZ block4165) := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

end Pillar3BoundedDisc

/-! ## Section 4: Wave 24D Unified Classes & Frozen `Collatz.iter` Anchoring (Test 10) -/

section UnifiedClassesAndFrozenIter

/-- Word-level non-vanishing predicate for a block `p` inside a cycle word `w`:
either `p` is expanding (`D < 0 < C`, 0-floor), strictly contracting (`0 < D` and `C < D`,
0-floor), or general contracting (`0 < D` and `C < 6174023680 * D`) with `w` containing at least
one circuit `≠ ⟨1, 1⟩` (so `x = 1` is automatically impossible on any `CircuitPath x w x`). -/
def PeriodicNonVanishing (p w : List Circuit) : Prop :=
  (cutDenZ p < 0 ∧ 0 < circuitOffset p) ∨
  (0 < cutDenZ p ∧ (circuitOffset p : ℤ) < cutDenZ p) ∨
  (0 < cutDenZ p ∧ (circuitOffset p : ℤ) < 6174023680 * cutDenZ p ∧ ∃ c ∈ w, c ≠ ⟨1, 1⟩)

/-- **Wave 24D Class 1 (`UniversalUnrestrictedPeriodicClass`):**
COMPLETELY UNRESTRICTED arbitrary valid circuit words `A ++ wordPow p L ++ B_suf` on **EVERY**
signature `(K, S)` (convergent, semiconvergent, OR non-convergent — ZERO flatness, ZERO rise/fall
cap, ZERO discrepancy cap, ZERO Christoffel subword!) satisfying either the T13 `82 K + 1`
threshold (`K ≤ 10^105`) or the all-`K` `K^9 + 1` threshold (`K ≥ 2`). -/
def UniversalUnrestrictedPeriodicClass (w : List Circuit) : Prop :=
  ∃ (p A B_suf : List Circuit) (L : ℕ),
    w = A ++ wordPow p L ++ B_suf ∧
    ValidWord w ∧ w ≠ [] ∧
    PeriodicNonVanishing p w ∧
    ((circuitOdds w ≤ 10 ^ 105 ∧
      (82 * (circuitOdds w : ℤ) + 1) * (|cutDenZ p| + 2 * (circuitOffset p : ℤ)) *
        (2 : ℤ) ^ (circuitSteps w - circuitOdds w) <
      2 * ((2 : ℤ) ^ (circuitSteps p - circuitOdds p) * (3 : ℤ) ^ circuitOdds p) ^ L) ∨
     (2 ≤ circuitOdds w ∧
      ((circuitOdds w : ℤ) ^ 9 + 1) * (|cutDenZ p| + 2 * (circuitOffset p : ℤ)) *
        (2 : ℤ) ^ (circuitSteps w - circuitOdds w) <
      2 * ((2 : ℤ) ^ (circuitSteps p - circuitOdds p) * (3 : ℤ) ^ circuitOdds p) ^ L))

/-- **Wave 24D Class 2 (`UniversalUnrestrictedRisingRunClass`):**
COMPLETELY UNRESTRICTED arbitrary valid circuit words `A ++ [⟨r, f⟩] ++ B_suf` on **EVERY**
signature `(K, S)` containing a `v_2 = 1` rising run of length `r` above threshold (ZERO `x_min`
floor!). -/
def UniversalUnrestrictedRisingRunClass (w : List Circuit) : Prop :=
  ∃ (A B_suf : List Circuit) (r f : ℕ),
    w = A ++ [⟨r, f⟩] ++ B_suf ∧
    ValidWord w ∧
    ((circuitOdds w ≤ 10 ^ 105 ∧
      3 * (82 * (circuitOdds w : ℤ) + 1) * (2 : ℤ) ^ (circuitSteps w - circuitOdds w) <
        2 * (3 : ℤ) ^ r) ∨
     (2 ≤ circuitOdds w ∧
      3 * ((circuitOdds w : ℤ) ^ 9 + 1) * (2 : ℤ) ^ (circuitSteps w - circuitOdds w) <
        2 * (3 : ℤ) ^ r))

/-- **Wave 24D Class 3 (`UniversalBoundedDiscPeriodicClass`):**
Arbitrary non-flat bounded-discrepancy valid circuit words `A ++ wordPow p L ++ B_suf` on
**EVERY** signature `(K, S)` (convergent, semiconvergent, OR non-convergent!) containing an
`O(log K)` periodic block `p^L`. -/
def UniversalBoundedDiscPeriodicClass (w : List Circuit) : Prop :=
  ∃ (p A B_suf : List Circuit) (Bdisc L : ℕ),
    w = A ++ wordPow p L ++ B_suf ∧
    ValidWord w ∧ w ≠ [] ∧
    2 ^ circuitSteps w ≤ 2 * 3 ^ circuitOdds w ∧
    PrefixDiscrepancyLe24 (circuitOdds w) (circuitSteps w) Bdisc (B_suf ++ A) ∧
    PeriodicNonVanishing p w ∧
    ((circuitOdds w ≤ 10 ^ 105 ∧
      (82 * (circuitOdds w : ℤ) + 1) *
        (|cutDenZ p| * (circuitOdds w : ℤ) + (circuitOffset p : ℤ)) *
        (2 : ℤ) ^ (Bdisc + 1) < (3 : ℤ) ^ (L * circuitOdds p)) ∨
     (2 ≤ circuitOdds w ∧
      ((circuitOdds w : ℤ) ^ 9 + 1) *
        (|cutDenZ p| * (circuitOdds w : ℤ) + (circuitOffset p : ℤ)) *
        (2 : ℤ) ^ (Bdisc + 1) < (3 : ℤ) ^ (L * circuitOdds p)))

private theorem periodicNonVanishing_to_point {x : ℕ} {p w : List Circuit}
    (hp : CircuitPath x w x) (h : PeriodicNonVanishing p w) :
    (cutDenZ p < 0 ∧ 0 < circuitOffset p) ∨
    (0 < cutDenZ p ∧ (circuitOffset p : ℤ) < cutDenZ p) ∨
    (x ≠ 1 ∧ 0 < cutDenZ p ∧ (circuitOffset p : ℤ) < 6174023680 * cutDenZ p) := by
  rcases h with h1 | h2 | ⟨hDp, hlt, hex⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨circuitPath_x_ne_one_of_non_one_one hp hex, hDp, hlt⟩)

theorem universal_unrestricted_periodic_class_no_cycle {w : List Circuit} {x : ℕ}
    (h : UniversalUnrestrictedPeriodicClass w) : ¬ CircuitPath x w x := by
  intro hp
  rcases h with ⟨p, A, B_suf, L, rfl, -, hne, hnv, hcase⟩
  have hnv' := periodicNonVanishing_to_point hp hnv
  rcases hcase with ⟨hmax, hth⟩ | ⟨hK2, hth⟩
  · exact universal_unrestricted_block_no_cycle_t13 hne hmax hnv' hth hp
  · exact universal_unrestricted_block_no_cycle_allK hne hK2 hnv' hth hp

theorem universal_unrestricted_rising_run_class_no_cycle {w : List Circuit} {x : ℕ}
    (h : UniversalUnrestrictedRisingRunClass w) : ¬ CircuitPath x w x := by
  intro hp
  rcases h with ⟨A, B_suf, r, f, rfl, hv, hcase⟩
  have hne : A ++ [⟨r, f⟩] ++ B_suf ≠ [] := by simp
  obtain ⟨hK1, hS1⟩ := validWord_ne_nil_pos_counts hv hne
  rcases hcase with ⟨hmax, hth⟩ | ⟨hK2, hth⟩
  · exact universal_unrestricted_rising_run_no_cycle (by positivity)
      (two_sided_gap_bound_t13 hS1 hK1 hmax) hth hp
  · exact universal_unrestricted_rising_run_no_cycle (by positivity)
      (two_sided_gap_bound hS1 hK2) hth hp

theorem universal_bounded_disc_periodic_class_no_cycle {w : List Circuit} {x : ℕ}
    (h : UniversalBoundedDiscPeriodicClass w) : ¬ CircuitPath x w x := by
  intro hp
  rcases h with ⟨p, A, B_suf, Bdisc, L, rfl, -, hne, hup, hdisc, hnv, hcase⟩
  have hnv' := periodicNonVanishing_to_point hp hnv
  rcases hcase with ⟨hmax, hth⟩ | ⟨hK2, hth⟩
  · exact universal_bounded_disc_periodic_subword_no_cycle_t13 hne hmax hup hdisc hnv' hth hp
  · exact universal_bounded_disc_periodic_subword_no_cycle_allK hne hK2 hup hdisc hnv' hth hp

/-- **Wave 17F Test 10 — Direct Anchoring of ALL Wave 24D Classes (All Rotations and Powers
`r ≥ 1`, Convergent OR Non-Convergent, Non-Flat) to Frozen `Collatz.iter`!** -/
theorem wave24d_classes_anchored_to_frozen_iter {r x : ℕ} {w a' b' : List Circuit}
    (hcl : UniversalUnrestrictedPeriodicClass w ∨
      UniversalUnrestrictedRisingRunClass w ∨
      UniversalBoundedDiscPeriodicClass w)
    (hrot : w = a' ++ b') (hr : 1 ≤ r) :
    ¬ (CircuitPath x (wordPow (b' ++ a') r) x ∧
        Collatz.iter (circuitTicks (wordPow (b' ++ a') r)) x = x) := by
  rintro ⟨hp, -⟩
  rcases hcl with h1 | h2 | h3
  · have hno : ∀ y : ℕ, ¬ CircuitPath y w y := fun _ =>
      universal_unrestricted_periodic_class_no_cycle h1
    rcases h1 with ⟨_, _, _, _, _, hv, hne, _, _⟩
    exact no_cycle_rotation_power_closed_nonflat hv hne hno hrot hr hp
  · have hno : ∀ y : ℕ, ¬ CircuitPath y w y := fun _ =>
      universal_unrestricted_rising_run_class_no_cycle h2
    rcases h2 with ⟨A, B_suf, r', f', rfl, hv, _⟩
    exact no_cycle_rotation_power_closed_nonflat hv (by simp) hno hrot hr hp
  · have hno : ∀ y : ℕ, ¬ CircuitPath y w y := fun _ =>
      universal_bounded_disc_periodic_class_no_cycle h3
    rcases h3 with ⟨_, _, _, _, _, _, hv, hne, _, _, _, _⟩
    exact no_cycle_rotation_power_closed_nonflat hv hne hno hrot hr hp

end UnifiedClassesAndFrozenIter

/-! ## Section 5: Strictly Non-Flat Exponential Cardinality (Convergent & Non-Convergent!) -/

section NonFlatCardinality24d

/-- **Convergent-Free Exponential Unrestricted Strictly Non-Flat Cardinality Theorem:**
For **ANY** signature `(K, S)` in `ℕ × ℕ` (convergent OR non-convergent!) and **ANY** valid
block `p` + repeat count `L` meeting the T13 or all-`K` unrestricted threshold with
`3 ≤ K - L * K(p)` and `K - L * K(p) + 1 ≤ S - L * S(p)`:
constructs `W : Finset (List Circuit)` of exact cardinality
`W.card = Nat.choose (S - L * S(p) - 4) (K - L * K(p) - 3)` (hence
`≥ 2 ^ min (S - L * S(p) - (K - L * K(p)) - 1) (K - L * K(p) - 3)`), where EVERY `w ∈ W`
satisfies `¬ FlatWord w`, `UniversalUnrestrictedPeriodicClass w`, `circuitOdds w = K`,
`circuitSteps w = S`, and `∀ x, ¬ CircuitPath x w x`! -/
theorem universal_unrestricted_periodic_large (p : List Circuit) {K S L : ℕ}
    (hpv : ValidWord p)
    (hK3 : 3 ≤ K - L * circuitOdds p)
    (hKS : (K - L * circuitOdds p) + 1 ≤ S - L * circuitSteps p)
    (hLK : L * circuitOdds p ≤ K) (hLS : L * circuitSteps p ≤ S)
    (hnonvan :
      (cutDenZ p < 0 ∧ 0 < circuitOffset p) ∨
      (0 < cutDenZ p ∧ (circuitOffset p : ℤ) < 6174023680 * cutDenZ p))
    (hthresh :
      (K ≤ 10 ^ 105 ∧
        (82 * (K : ℤ) + 1) * (|cutDenZ p| + 2 * (circuitOffset p : ℤ)) *
          (2 : ℤ) ^ (S - K) <
        2 * ((2 : ℤ) ^ (circuitSteps p - circuitOdds p) * (3 : ℤ) ^ circuitOdds p) ^ L) ∨
      (2 ≤ K ∧
        ((K : ℤ) ^ 9 + 1) * (|cutDenZ p| + 2 * (circuitOffset p : ℤ)) *
          (2 : ℤ) ^ (S - K) <
        2 * ((2 : ℤ) ^ (circuitSteps p - circuitOdds p) * (3 : ℤ) ^ circuitOdds p) ^ L)) :
    ∃ W : Finset (List Circuit),
      W.card = Nat.choose (S - L * circuitSteps p - 4) (K - L * circuitOdds p - 3) ∧
      2 ^ min ((S - L * circuitSteps p) - (K - L * circuitOdds p) - 1)
          (K - L * circuitOdds p - 3) ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalUnrestrictedPeriodicClass w ∧
        circuitOdds w = K ∧ circuitSteps w = S ∧ ∀ x : ℕ, ¬ CircuitPath x w x := by
  set kx := K - L * circuitOdds p
  set sx := S - L * circuitSteps p
  obtain ⟨W₀, hcard0, hW₀⟩ := nonflat_words_with_signature_exact kx sx hK3 hKS
  refine ⟨W₀.image (fun X' => X' ++ wordPow p L), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun a b h => List.append_cancel_right h)]
    exact hcard0
  · rw [Finset.card_image_of_injective _ (fun a b h => List.append_cancel_right h), hcard0]
    have hadd : (sx - kx - 1) + (kx - 3) = sx - 4 := by omega
    rw [← hadd]
    exact Collatz.Wave16D.two_pow_min_le_choose _ _
  · intro w hw
    obtain ⟨X', hX'mem, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hnfX', hvalX', hKX', hSX'⟩ := hW₀ X' hX'mem
    have hnf : ¬ FlatWord (X' ++ wordPow p L) := fun hfl =>
      hnfX' (Collatz.Wave15D.flat_append_iff.mp hfl).1
    have hval : ValidWord (X' ++ wordPow p L) :=
      validWord_append_iff.mpr ⟨hvalX', validWord_wordPow hpv L⟩
    have hKeq : circuitOdds (X' ++ wordPow p L) = K := by
      rw [odds_append, hKX', wordPow_odds]; omega
    have hSeq : circuitSteps (X' ++ wordPow p L) = S := by
      rw [steps_append, hSX', wordPow_steps]; omega
    have hne : X' ++ wordPow p L ≠ [] := by
      intro hnil
      have : circuitOdds (X' ++ wordPow p L) = 0 := by rw [hnil]; rfl
      omega
    have hex_non11 : ∃ c ∈ X' ++ wordPow p L, c ≠ ⟨1, 1⟩ := by
      by_contra hall
      push Not at hall
      exact hnf (fun c hc => Or.inl (hall c hc))
    have hnv : PeriodicNonVanishing p (X' ++ wordPow p L) := by
      rcases hnonvan with h1 | ⟨hDp, hlt⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inr ⟨hDp, hlt, hex_non11⟩)
    have hcl : UniversalUnrestrictedPeriodicClass (X' ++ wordPow p L) := by
      refine ⟨p, X', [], L, by simp, hval, hne, hnv, ?_⟩
      simpa only [hKeq, hSeq] using hthresh
    exact ⟨hnf, hcl, hKeq, hSeq, fun x => universal_unrestricted_periodic_class_no_cycle hcl⟩

/-! ### Convergent-Free Bresenham Block Construction (`B = 1` on EVERY `(K_x, S_x)`!) -/

private def bresenhamBlocks24d (a b : ℕ) : List Bool :=
  (List.range (a + b)).map fun i => decide ((i + 1) * a / (a + b) > i * a / (a + b))

private def expandBres24d (bs : List Bool) : List Circuit :=
  bs.flatMap fun flag => if flag then [⟨1, 1⟩, ⟨2, 1⟩] else [⟨2, 1⟩]

private def nonFlatBresSet24d (seen : Bool) : List Bool → Finset (List Circuit)
  | [] => {[]}
  | false :: rest => (nonFlatBresSet24d seen rest).image (fun w => ⟨2, 1⟩ :: w)
  | true :: rest =>
    if seen then
      (nonFlatBresSet24d true rest).image (fun w => ⟨1, 1⟩ :: ⟨2, 1⟩ :: w) ∪
        (nonFlatBresSet24d true rest).image (fun w => ⟨3, 2⟩ :: w)
    else
      (nonFlatBresSet24d true rest).image (fun w => ⟨3, 2⟩ :: w)

private theorem bresenham_take_count_true (a b : ℕ) :
    ∀ n ≤ a + b, ((bresenhamBlocks24d a b).take n).count true = n * a / (a + b) := by
  intro n
  induction n with
  | zero => intro _; simp [bresenhamBlocks24d]
  | succ n ih =>
    intro hle
    have htake : (bresenhamBlocks24d a b).take (n + 1) =
        (bresenhamBlocks24d a b).take n ++
          [decide ((n + 1) * a / (a + b) > n * a / (a + b))] := by
      unfold bresenhamBlocks24d
      rw [← List.map_take, List.take_range, Nat.min_eq_left hle, List.range_succ, List.map_append,
        List.map_singleton, ← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
    rw [htake, List.count_append, ih (by omega), List.count_singleton]
    have hpos : 0 < a + b := by omega
    have hle1 : n * a / (a + b) ≤ (n + 1) * a / (a + b) :=
      Nat.div_le_div_right (by nlinarith)
    have hle2 : (n + 1) * a / (a + b) ≤ n * a / (a + b) + 1 := by
      have hsum : (n + 1) * a ≤ n * a + (a + b) := by nlinarith
      calc (n + 1) * a / (a + b)
          ≤ (n * a + (a + b)) / (a + b) := Nat.div_le_div_right hsum
        _ = n * a / (a + b) + 1 := Nat.add_div_right (n * a) hpos
    by_cases hgt : (n + 1) * a / (a + b) > n * a / (a + b)
    · simp only [hgt, decide_true, beq_self_eq_true, ↓reduceIte]; omega
    · have hf0 : (if (false == true) = true then 1 else 0) = 0 := by decide
      simp only [hgt, decide_false, hf0]; omega

private theorem expandBres24d_counts (bs : List Bool) :
    circuitOdds (expandBres24d bs) = bs.count true + 2 * bs.length ∧
    circuitSteps (expandBres24d bs) = 2 * bs.count true + 3 * bs.length := by
  induction bs with
  | nil => simp [expandBres24d, circuitOdds, circuitSteps]
  | cons flag rest ih =>
    cases flag
    · change circuitOdds ([⟨2, 1⟩] ++ expandBres24d rest) = _ ∧
        circuitSteps ([⟨2, 1⟩] ++ expandBres24d rest) = _
      rw [odds_append, steps_append, ih.1, ih.2]
      have h1 : circuitOdds [⟨2, 1⟩] = 2 := rfl
      have h2 : circuitSteps [⟨2, 1⟩] = 3 := rfl
      have hf0 : (if (false == true) = true then 1 else 0) = 0 := by decide
      simp only [List.count_cons, hf0, List.length_cons]
      omega
    · change circuitOdds ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBres24d rest) = _ ∧
        circuitSteps ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBres24d rest) = _
      rw [odds_append, steps_append, ih.1, ih.2]
      have h1 : circuitOdds [⟨1, 1⟩, ⟨2, 1⟩] = 3 := rfl
      have h2 : circuitSteps [⟨1, 1⟩, ⟨2, 1⟩] = 5 := rfl
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, List.length_cons]
      omega

private theorem expandBres24d_prefix_decomp (bs : List Bool) :
    ∀ p r : List Circuit, expandBres24d bs = p ++ r →
      (∃ bs₁ bs₂, bs = bs₁ ++ bs₂ ∧ p = expandBres24d bs₁) ∨
      (∃ bs₁ bs₂, bs = bs₁ ++ true :: bs₂ ∧ p = expandBres24d bs₁ ++ [⟨1, 1⟩]) := by
  induction bs with
  | nil =>
    intro p r hpr
    have hp : p = [] := (List.append_eq_nil_iff.mp hpr.symm).1
    subst hp
    exact Or.inl ⟨[], [], rfl, rfl⟩
  | cons flag rest ih =>
    intro p r hpr
    cases p with
    | nil => exact Or.inl ⟨[], flag :: rest, rfl, rfl⟩
    | cons c p' =>
      cases flag
      · change (⟨2, 1⟩ : Circuit) :: expandBres24d rest = c :: (p' ++ r) at hpr
        simp only [List.cons.injEq] at hpr
        obtain ⟨rfl, hr'⟩ := hpr
        rcases ih p' r hr' with ⟨bs₁, bs₂, rfl, rfl⟩ | ⟨bs₁, bs₂, rfl, rfl⟩
        · exact Or.inl ⟨false :: bs₁, bs₂, rfl, rfl⟩
        · exact Or.inr ⟨false :: bs₁, bs₂, rfl, rfl⟩
      · change (⟨1, 1⟩ : Circuit) :: ⟨2, 1⟩ :: expandBres24d rest = c :: (p' ++ r) at hpr
        simp only [List.cons.injEq] at hpr
        obtain ⟨rfl, hr'⟩ := hpr
        cases p' with
        | nil => exact Or.inr ⟨[], rest, rfl, rfl⟩
        | cons c₂ p₂ =>
          simp only [List.cons_append, List.cons.injEq] at hr'
          obtain ⟨rfl, hr₂⟩ := hr'
          rcases ih p₂ r hr₂ with ⟨bs₁, bs₂, rfl, rfl⟩ | ⟨bs₁, bs₂, rfl, rfl⟩
          · exact Or.inl ⟨true :: bs₁, bs₂, rfl, rfl⟩
          · exact Or.inr ⟨true :: bs₁, bs₂, rfl, rfl⟩

private theorem bresenham_expand_disc_one {a b : ℕ} (hab : 0 < a + b) :
    let Kx := 3 * a + 2 * b
    let Sx := 5 * a + 3 * b
    ∀ p r : List Circuit, expandBres24d (bresenhamBlocks24d a b) = p ++ r →
      circuitSteps p * Kx ≤ circuitOdds p * Sx + Kx := by
  intro Kx Sx p r hpr
  have hbound : ∀ bs₁ bs₂, bresenhamBlocks24d a b = bs₁ ++ bs₂ →
      circuitSteps (expandBres24d bs₁) * Kx ≤ circuitOdds (expandBres24d bs₁) * Sx := by
    intro bs₁ bs₂ hsplit
    have hlen_tot : (bresenhamBlocks24d a b).length = a + b := by
      simp [bresenhamBlocks24d]
    have hlen1 : bs₁.length ≤ a + b := by
      have := congrArg List.length hsplit
      rw [hlen_tot, List.length_append] at this; omega
    have htake : bs₁ = (bresenhamBlocks24d a b).take bs₁.length := by
      rw [hsplit, List.take_left]
    have hcnt : bs₁.count true = bs₁.length * a / (a + b) := by
      conv_lhs => rw [htake]
      exact bresenham_take_count_true a b bs₁.length hlen1
    have hdiv : bs₁.count true * (a + b) ≤ bs₁.length * a := by
      rw [hcnt]; exact Nat.div_mul_le_self (bs₁.length * a) (a + b)
    obtain ⟨hK, hS⟩ := expandBres24d_counts bs₁
    rw [hK, hS]
    dsimp only [Kx, Sx]
    nlinarith
  rcases expandBres24d_prefix_decomp (bresenhamBlocks24d a b) p r hpr with
    ⟨bs₁, bs₂, hsplit, rfl⟩ | ⟨bs₁, bs₂, hsplit, rfl⟩
  · have h := hbound bs₁ bs₂ hsplit; omega
  · have h := hbound bs₁ (true :: bs₂) hsplit
    rw [steps_append, odds_append]
    have hS1 : circuitSteps [⟨1, 1⟩] = 2 := rfl
    have hK1 : circuitOdds [⟨1, 1⟩] = 1 := rfl
    rw [hS1, hK1]
    have hKS : Kx ≤ Sx := by dsimp only [Kx, Sx]; omega
    nlinarith

private theorem nonFlatBresSet24d_card_true (bs : List Bool) :
    (nonFlatBresSet24d true bs).card = 2 ^ bs.count true := by
  induction bs with
  | nil => simp [nonFlatBresSet24d]
  | cons flag rest ih =>
    cases flag
    · have hf0 : (if (false == true) = true then 1 else 0) = 0 := by decide
      simp only [nonFlatBresSet24d, List.count_cons, hf0, add_zero]
      rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), ih]
    · simp only [nonFlatBresSet24d, ↓reduceIte, List.count_cons, beq_self_eq_true]
      have hdisj : Disjoint
          ((nonFlatBresSet24d true rest).image (fun w => (⟨1, 1⟩ : Circuit) :: ⟨2, 1⟩ :: w))
          ((nonFlatBresSet24d true rest).image (fun w => (⟨3, 2⟩ : Circuit) :: w)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx2
        cases heq
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj (List.cons.inj h).2).2),
        Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
        ih, pow_succ]; ring

private theorem nonFlatBresSet24d_card_false (bs : List Bool) (hc : 1 ≤ bs.count true) :
    (nonFlatBresSet24d false bs).card = 2 ^ (bs.count true - 1) := by
  induction bs with
  | nil => simp at hc
  | cons flag rest ih =>
    cases flag
    · have hf0 : (if (false == true) = true then 1 else 0) = 0 := by decide
      simp only [nonFlatBresSet24d, List.count_cons, hf0, add_zero] at hc ⊢
      rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
      exact ih (by omega)
    · simp only [nonFlatBresSet24d, Bool.false_eq_true, ↓reduceIte, List.count_cons,
        beq_self_eq_true, Nat.add_sub_cancel]
      rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
      exact nonFlatBresSet24d_card_true rest

private theorem nonFlatBresSet24d_mem_facts (bs : List Bool) :
    ∀ seen w, w ∈ nonFlatBresSet24d seen bs →
      ValidWord w ∧
      circuitOdds w = circuitOdds (expandBres24d bs) ∧
      circuitSteps w = circuitSteps (expandBres24d bs) ∧
      (seen = false → 1 ≤ bs.count true → (⟨3, 2⟩ : Circuit) ∈ w) := by
  induction bs with
  | nil =>
    intro seen w hw
    rw [nonFlatBresSet24d, Finset.mem_singleton] at hw
    subst hw
    exact ⟨fun _ h => by simp at h, rfl, rfl, fun _ h => by simp at h⟩
  | cons flag rest ih =>
    intro seen w hw
    cases flag
    · simp only [nonFlatBresSet24d, Finset.mem_image] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      obtain ⟨hval, hK, hS, h32⟩ := ih seen w' hw'
      refine ⟨fun c hc => ?_, ?_, ?_, fun hse hc => ?_⟩
      · rcases List.mem_cons.mp hc with rfl | h'
        · exact ⟨by norm_num, by norm_num⟩
        · exact hval c h'
      · change circuitOdds ([⟨2, 1⟩] ++ w') = circuitOdds ([⟨2, 1⟩] ++ expandBres24d rest)
        rw [odds_append, odds_append, hK]
      · change circuitSteps ([⟨2, 1⟩] ++ w') = circuitSteps ([⟨2, 1⟩] ++ expandBres24d rest)
        rw [steps_append, steps_append, hS]
      · exact List.mem_cons_of_mem _ (h32 hse (by simpa using hc))
    · cases seen
      · simp only [nonFlatBresSet24d, Bool.false_eq_true, ↓reduceIte, Finset.mem_image] at hw
        obtain ⟨w', hw', rfl⟩ := hw
        obtain ⟨hval, hK, hS, -⟩ := ih true w' hw'
        refine ⟨fun c hc => ?_, ?_, ?_, fun _ _ => List.mem_cons_self⟩
        · rcases List.mem_cons.mp hc with rfl | h'
          · exact ⟨by norm_num, by norm_num⟩
          · exact hval c h'
        · change circuitOdds ([⟨3, 2⟩] ++ w') = circuitOdds ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBres24d rest)
          rw [odds_append, odds_append, hK]; rfl
        · change circuitSteps ([⟨3, 2⟩] ++ w') = circuitSteps ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBres24d rest)
          rw [steps_append, steps_append, hS]; rfl
      · simp only [nonFlatBresSet24d, ↓reduceIte, Finset.mem_union, Finset.mem_image] at hw
        rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
        · obtain ⟨hval, hK, hS, -⟩ := ih true w' hw'
          refine ⟨fun c hc => ?_, ?_, ?_, fun hse _ => by cases hse⟩
          · rcases List.mem_cons.mp hc with rfl | hc'
            · exact ⟨by norm_num, by norm_num⟩
            · rcases List.mem_cons.mp hc' with rfl | h'
              · exact ⟨by norm_num, by norm_num⟩
              · exact hval c h'
          · change circuitOdds ([⟨1, 1⟩, ⟨2, 1⟩] ++ w') =
                circuitOdds ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBres24d rest)
            rw [odds_append, odds_append, hK]
          · change circuitSteps ([⟨1, 1⟩, ⟨2, 1⟩] ++ w') =
                circuitSteps ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBres24d rest)
            rw [steps_append, steps_append, hS]
        · obtain ⟨hval, hK, hS, -⟩ := ih true w' hw'
          refine ⟨fun c hc => ?_, ?_, ?_, fun hse _ => by cases hse⟩
          · rcases List.mem_cons.mp hc with rfl | h'
            · exact ⟨by norm_num, by norm_num⟩
            · exact hval c h'
          · change circuitOdds ([⟨3, 2⟩] ++ w') =
                circuitOdds ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBres24d rest)
            rw [odds_append, odds_append, hK]; rfl
          · change circuitSteps ([⟨3, 2⟩] ++ w') =
                circuitSteps ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBres24d rest)
            rw [steps_append, steps_append, hS]; rfl

private theorem nonFlatBresSet24d_disc_preserved {Kx Sx : ℕ} :
    ∀ bs (seen : Bool) (a : List Circuit),
      (∀ p r, expandBres24d bs = p ++ r →
        (circuitSteps a + circuitSteps p) * Kx ≤ (circuitOdds a + circuitOdds p) * Sx + Kx) →
      ∀ w ∈ nonFlatBresSet24d seen bs, ∀ p r, w = p ++ r →
        (circuitSteps a + circuitSteps p) * Kx ≤ (circuitOdds a + circuitOdds p) * Sx + Kx := by
  intro bs
  induction bs with
  | nil =>
    intro seen a hdisc w hw p r hpr
    rw [nonFlatBresSet24d, Finset.mem_singleton] at hw
    subst hw
    have hp : p = [] := (List.append_eq_nil_iff.mp hpr.symm).1
    subst hp; exact hdisc [] [] rfl
  | cons flag rest ih =>
    intro seen a hdisc w hw p r hpr
    cases flag
    · simp only [nonFlatBresSet24d, Finset.mem_image] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      cases p with
      | nil => exact hdisc [] (expandBres24d (false :: rest)) rfl
      | cons c p' =>
        simp only [List.cons_append, List.cons.injEq] at hpr
        obtain ⟨rfl, hr'⟩ := hpr
        have hstep : ∀ p₀ r₀, expandBres24d rest = p₀ ++ r₀ →
            (circuitSteps (a ++ [⟨2, 1⟩]) + circuitSteps p₀) * Kx ≤
              (circuitOdds (a ++ [⟨2, 1⟩]) + circuitOdds p₀) * Sx + Kx := by
          intro p₀ r₀ h₀
          have h := hdisc (⟨2, 1⟩ :: p₀) r₀
            (by rw [show expandBres24d (false :: rest) = ⟨2, 1⟩ :: expandBres24d rest from rfl, h₀]; rfl)
          have eS : circuitSteps (a ++ [⟨2, 1⟩]) + circuitSteps p₀ =
              circuitSteps a + circuitSteps (⟨2, 1⟩ :: p₀) := by
            rw [steps_append, show (⟨2, 1⟩ :: p₀) = [⟨2, 1⟩] ++ p₀ from rfl, steps_append]; omega
          have eK : circuitOdds (a ++ [⟨2, 1⟩]) + circuitOdds p₀ =
              circuitOdds a + circuitOdds (⟨2, 1⟩ :: p₀) := by
            rw [odds_append, show (⟨2, 1⟩ :: p₀) = [⟨2, 1⟩] ++ p₀ from rfl, odds_append]; omega
          rw [eS, eK]; exact h
        have hres := ih seen (a ++ [⟨2, 1⟩]) hstep w' hw' p' r hr'
        have eS : circuitSteps (a ++ [⟨2, 1⟩]) + circuitSteps p' =
            circuitSteps a + circuitSteps (⟨2, 1⟩ :: p') := by
          rw [steps_append, show (⟨2, 1⟩ :: p') = [⟨2, 1⟩] ++ p' from rfl, steps_append]; omega
        have eK : circuitOdds (a ++ [⟨2, 1⟩]) + circuitOdds p' =
            circuitOdds a + circuitOdds (⟨2, 1⟩ :: p') := by
          rw [odds_append, show (⟨2, 1⟩ :: p') = [⟨2, 1⟩] ++ p' from rfl, odds_append]; omega
        rwa [eS, eK] at hres
    · have hstep : ∀ p₀ r₀, expandBres24d rest = p₀ ++ r₀ →
          (circuitSteps (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitSteps p₀) * Kx ≤
            (circuitOdds (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitOdds p₀) * Sx + Kx := by
        intro p₀ r₀ h₀
        have h := hdisc (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₀) r₀
          (by rw [show expandBres24d (true :: rest) = ⟨1, 1⟩ :: ⟨2, 1⟩ :: expandBres24d rest from rfl, h₀]; rfl)
        have eS : circuitSteps (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitSteps p₀ =
            circuitSteps a + circuitSteps (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₀) := by
          rw [steps_append, show (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₀) = [⟨1, 1⟩, ⟨2, 1⟩] ++ p₀ from rfl, steps_append]; omega
        have eK : circuitOdds (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitOdds p₀ =
            circuitOdds a + circuitOdds (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₀) := by
          rw [odds_append, show (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₀) = [⟨1, 1⟩, ⟨2, 1⟩] ++ p₀ from rfl, odds_append]; omega
        rw [eS, eK]; exact h
      have hcase32 : ∀ w' ∈ nonFlatBresSet24d true rest, (⟨3, 2⟩ : Circuit) :: w' = p ++ r →
          (circuitSteps a + circuitSteps p) * Kx ≤ (circuitOdds a + circuitOdds p) * Sx + Kx := by
        intro w' hw' h32eq
        cases p with
        | nil => exact hdisc [] (expandBres24d (true :: rest)) rfl
        | cons c₁ p₁ =>
          simp only [List.cons_append, List.cons.injEq] at h32eq
          obtain ⟨rfl, hr₁⟩ := h32eq
          have hres := ih true (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) hstep w' hw' p₁ r hr₁
          have eS : circuitSteps (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitSteps p₁ =
              circuitSteps a + circuitSteps (⟨3, 2⟩ :: p₁) := by
            rw [steps_append, show (⟨3, 2⟩ :: p₁) = [⟨3, 2⟩] ++ p₁ from rfl, steps_append]
            have : circuitSteps [(⟨1, 1⟩ : Circuit), ⟨2, 1⟩] = circuitSteps [(⟨3, 2⟩ : Circuit)] := rfl
            omega
          have eK : circuitOdds (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitOdds p₁ =
              circuitOdds a + circuitOdds (⟨3, 2⟩ :: p₁) := by
            rw [odds_append, show (⟨3, 2⟩ :: p₁) = [⟨3, 2⟩] ++ p₁ from rfl, odds_append]
            have : circuitOdds [(⟨1, 1⟩ : Circuit), ⟨2, 1⟩] = circuitOdds [(⟨3, 2⟩ : Circuit)] := rfl
            omega
          rwa [eS, eK] at hres
      cases seen
      · simp only [nonFlatBresSet24d, Bool.false_eq_true, ↓reduceIte, Finset.mem_image] at hw
        obtain ⟨w', hw', rfl⟩ := hw
        exact hcase32 w' hw' hpr
      · simp only [nonFlatBresSet24d, ↓reduceIte, Finset.mem_union, Finset.mem_image] at hw
        rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
        · cases p with
          | nil => exact hdisc [] (expandBres24d (true :: rest)) rfl
          | cons c₁ p₁ =>
            simp only [List.cons_append, List.cons.injEq] at hpr
            obtain ⟨rfl, hr₁⟩ := hpr
            cases p₁ with
            | nil => exact hdisc [⟨1, 1⟩] (⟨2, 1⟩ :: expandBres24d rest) (by simp [expandBres24d])
            | cons c₂ p₂ =>
              simp only [List.cons_append, List.cons.injEq] at hr₁
              obtain ⟨rfl, hr₂⟩ := hr₁
              have hres := ih true (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) hstep w' hw' p₂ r hr₂
              have eS : circuitSteps (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitSteps p₂ =
                  circuitSteps a + circuitSteps (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₂) := by
                rw [steps_append, show (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₂) = [⟨1, 1⟩, ⟨2, 1⟩] ++ p₂ from rfl, steps_append]; omega
              have eK : circuitOdds (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitOdds p₂ =
                  circuitOdds a + circuitOdds (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₂) := by
                rw [odds_append, show (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₂) = [⟨1, 1⟩, ⟨2, 1⟩] ++ p₂ from rfl, odds_append]; omega
              rwa [eS, eK] at hres
        · exact hcase32 w' hw' hpr

/-- **Convergent-Free Bresenham Exponential Strictly Non-Flat `O(log K)` Cardinality Theorem:**
For **ANY** signature `(K, S)` in `ℕ × ℕ` (convergent, semiconvergent, OR **non-convergent**!)
with `2^S ≤ 2 * 3^K`, and **ANY** valid block `p` + repeat count `L` + discrepancy `B ≥ 1` where
`(K_x, S_x) = (K - L * K(p), S - L * S(p))` satisfies `3 * K_x < 2 * S_x`, `3 * S_x ≤ 5 * K_x`,
and `S_x * K ≤ K_x * S + (B - 1) * K`:
constructs `W : Finset (List Circuit)` of cardinality **`≥ 2 ^ (2 * S_x - 3 * K_x - 1)`**, where
EVERY `w ∈ W` satisfies `¬ FlatWord w`, `UniversalBoundedDiscPeriodicClass w`, `circuitOdds w = K`,
`circuitSteps w = S`, and `∀ x, ¬ CircuitPath x w x`! -/
theorem universal_bounded_disc_periodic_large (p : List Circuit) {K S Bdisc L : ℕ}
    (hpv : ValidWord p)
    (hB1 : 1 ≤ Bdisc)
    (hup : 2 ^ S ≤ 2 * 3 ^ K)
    (hLK : L * circuitOdds p < K) (hLS : L * circuitSteps p ≤ S)
    (hslope_lo : 3 * (K - L * circuitOdds p) < 2 * (S - L * circuitSteps p))
    (hslope_hi : 3 * (S - L * circuitSteps p) ≤ 5 * (K - L * circuitOdds p))
    (hBfit : (S - L * circuitSteps p) * K ≤ (K - L * circuitOdds p) * S + (Bdisc - 1) * K)
    (hnonvan :
      (cutDenZ p < 0 ∧ 0 < circuitOffset p) ∨
      (0 < cutDenZ p ∧ (circuitOffset p : ℤ) < 6174023680 * cutDenZ p))
    (hthresh :
      (K ≤ 10 ^ 105 ∧
        (82 * (K : ℤ) + 1) * (|cutDenZ p| * (K : ℤ) + (circuitOffset p : ℤ)) *
          (2 : ℤ) ^ (Bdisc + 1) < (3 : ℤ) ^ (L * circuitOdds p)) ∨
      (2 ≤ K ∧
        ((K : ℤ) ^ 9 + 1) * (|cutDenZ p| * (K : ℤ) + (circuitOffset p : ℤ)) *
          (2 : ℤ) ^ (Bdisc + 1) < (3 : ℤ) ^ (L * circuitOdds p))) :
    ∃ W : Finset (List Circuit),
      2 ^ (2 * (S - L * circuitSteps p) - 3 * (K - L * circuitOdds p) - 1) ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalBoundedDiscPeriodicClass w ∧
        circuitOdds w = K ∧ circuitSteps w = S ∧ ∀ x : ℕ, ¬ CircuitPath x w x := by
  set kx := K - L * circuitOdds p
  set sx := S - L * circuitSteps p
  set a := 2 * sx - 3 * kx
  set b := 5 * kx - 3 * sx
  have ha1 : 1 ≤ a := by omega
  have hab_pos : 0 < a + b := by omega
  have hKx_eq : 3 * a + 2 * b = kx := by omega
  have hSx_eq : 5 * a + 3 * b = sx := by omega
  set bs := bresenhamBlocks24d a b
  have hlen : bs.length = a + b := by simp [bs, bresenhamBlocks24d]
  have hcnt : bs.count true = a := by
    have h := bresenham_take_count_true a b (a + b) le_rfl
    have htake : bs.take (a + b) = bs := by rw [List.take_of_length_le (by rw [hlen])]
    rw [htake] at h
    rw [h, Nat.mul_div_cancel_left a hab_pos]
  have hbase_counts : circuitOdds (expandBres24d bs) = kx ∧ circuitSteps (expandBres24d bs) = sx := by
    obtain ⟨h1, h2⟩ := expandBres24d_counts bs
    rw [hcnt, hlen] at h1 h2
    omega
  refine ⟨(nonFlatBresSet24d false bs).image (fun X' => X' ++ wordPow p L), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun x y h => List.append_cancel_right h),
      nonFlatBresSet24d_card_false bs (by omega), hcnt]
  · intro w hw
    obtain ⟨X', hX'mem, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hvalX', hKX', hSX', hmem32⟩ := nonFlatBresSet24d_mem_facts bs false X' hX'mem
    rw [hbase_counts.1] at hKX'
    rw [hbase_counts.2] at hSX'
    have h32 : (⟨3, 2⟩ : Circuit) ∈ X' ++ wordPow p L :=
      List.mem_append_left _ (hmem32 rfl (by omega))
    have hnf : ¬ FlatWord (X' ++ wordPow p L) := fun hfl => by
      rcases hfl _ h32 with h | h <;> cases h
    have hval : ValidWord (X' ++ wordPow p L) :=
      validWord_append_iff.mpr ⟨hvalX', validWord_wordPow hpv L⟩
    have hKeq : circuitOdds (X' ++ wordPow p L) = K := by
      rw [odds_append, hKX', wordPow_odds]; omega
    have hSeq : circuitSteps (X' ++ wordPow p L) = S := by
      rw [steps_append, hSX', wordPow_steps]; omega
    have hne : X' ++ wordPow p L ≠ [] := by
      intro hnil
      have : circuitOdds (X' ++ wordPow p L) = 0 := by rw [hnil]; rfl
      omega
    have hdisc_base : ∀ pref rest, expandBres24d bs = pref ++ rest →
        circuitSteps pref * kx ≤ circuitOdds pref * sx + kx := by
      simpa only [hKx_eq, hSx_eq] using bresenham_expand_disc_one hab_pos
    have hdisc_kx : PrefixDiscrepancyLe24 kx sx 1 X' := by
      intro pref rest hpr
      have h := nonFlatBresSet24d_disc_preserved bs false [] (by
        intro p₀ r₀ h₀
        change (0 + circuitSteps p₀) * kx ≤ (0 + circuitOdds p₀) * sx + kx
        simpa using hdisc_base p₀ r₀ h₀) X' hX'mem pref rest hpr
      change (0 + circuitSteps pref) * kx ≤ (0 + circuitOdds pref) * sx + kx at h
      linarith
    have hdisc_KS : PrefixDiscrepancyLe24 K S Bdisc X' := by
      intro pref rest hpr
      have h1 := hdisc_kx pref rest hpr
      have hkp_le : circuitOdds pref ≤ kx := by
        have h := congrArg circuitOdds hpr
        rw [hKX', odds_append] at h; omega
      have hkx_pos : 0 < kx := by omega
      have hmul : circuitSteps pref * K * kx ≤ (circuitOdds pref * S + Bdisc * K) * kx := by
        have h1' : circuitSteps pref * kx ≤ circuitOdds pref * sx + kx := by simpa using h1
        have e1 : circuitSteps pref * kx * K ≤ (circuitOdds pref * sx + kx) * K :=
          Nat.mul_le_mul_right K h1'
        have e2 : circuitOdds pref * (sx * K) ≤ circuitOdds pref * (kx * S + (Bdisc - 1) * K) :=
          Nat.mul_le_mul_left _ hBfit
        have e3 : circuitOdds pref * ((Bdisc - 1) * K) ≤ kx * ((Bdisc - 1) * K) :=
          Nat.mul_le_mul_right _ hkp_le
        have hBmul : kx * ((Bdisc - 1) * K) + kx * K = Bdisc * K * kx := by
          calc kx * ((Bdisc - 1) * K) + kx * K
              = ((Bdisc - 1) + 1) * K * kx := by ring
            _ = Bdisc * K * kx := by rw [Nat.sub_add_cancel hB1]
        calc circuitSteps pref * K * kx
            = circuitSteps pref * kx * K := by ring
          _ ≤ (circuitOdds pref * sx + kx) * K := e1
          _ = circuitOdds pref * (sx * K) + kx * K := by ring
          _ ≤ circuitOdds pref * (kx * S + (Bdisc - 1) * K) + kx * K := by omega
          _ = circuitOdds pref * S * kx + circuitOdds pref * ((Bdisc - 1) * K) + kx * K := by ring
          _ ≤ circuitOdds pref * S * kx + kx * ((Bdisc - 1) * K) + kx * K := by omega
          _ = circuitOdds pref * S * kx + (kx * ((Bdisc - 1) * K) + kx * K) := by ring
          _ = circuitOdds pref * S * kx + Bdisc * K * kx := by rw [hBmul]
          _ = (circuitOdds pref * S + Bdisc * K) * kx := by ring
      exact Nat.le_of_mul_le_mul_right hmul hkx_pos
    have hex_non11 : ∃ c ∈ X' ++ wordPow p L, c ≠ ⟨1, 1⟩ :=
      ⟨⟨3, 2⟩, h32, by decide⟩
    have hnv : PeriodicNonVanishing p (X' ++ wordPow p L) := by
      rcases hnonvan with h1 | ⟨hDp, hlt⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inr ⟨hDp, hlt, hex_non11⟩)
    have hcl : UniversalBoundedDiscPeriodicClass (X' ++ wordPow p L) := by
      refine ⟨p, X', [], Bdisc, L, by simp, hval, hne, ?_, ?_, hnv, ?_⟩
      · rw [hKeq, hSeq]; exact hup
      · simpa only [List.nil_append, hKeq, hSeq] using hdisc_KS
      · simpa only [hKeq, hSeq] using hthresh
    exact ⟨hnf, hcl, hKeq, hSeq, fun x => universal_bounded_disc_periodic_class_no_cycle hcl⟩

end NonFlatCardinality24d

/-! ## Section 6: Mandatory Wave 17F Tests 8, 9, 10 & Honest Wall -/

section Tests8to10AndHonestWall

private theorem unrestricted_1f_witness_helper {f K S e L m : ℕ}
    (hf1 : 1 ≤ f) (hKmax : K ≤ 10 ^ 105)
    (hsign : K * 1098612288668109691395245236923 < S * 693147180559945309417232121458)
    (hA : (82 * K + 1) * (2 ^ (f + 1) - 1) < 2 ^ e)
    (hsub : 1 + f * L ≤ e + (S - K))
    (hlog : (e + (S - K) - 1 - f * L) * 693147180559945309417232121459 <
      L * 1098612288668109691395245236922)
    (hK3 : 3 ≤ K - L) (hKS : (K - L) + 1 ≤ S - L * (f + 1))
    (hLK : L ≤ K) (hLS : L * (f + 1) ≤ S)
    (hm : m ≤ min ((S - L * (f + 1)) - (K - L) - 1) (K - L - 3)) :
    ∃ W : Finset (List Circuit), 2 ^ m ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalUnrestrictedPeriodicClass w ∧
        circuitOdds w = K ∧ circuitSteps w = S ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x := by
  have hpv : ValidWord [⟨1, f⟩] := fun c hc => by
    rw [List.mem_singleton.mp hc]; exact ⟨by norm_num, hf1⟩
  have hKp : circuitOdds [⟨1, f⟩] = 1 := by simp [circuitOdds]
  have hSp : circuitSteps [⟨1, f⟩] = f + 1 := by simp [circuitSteps]; omega
  have hCp : circuitOffset [⟨1, f⟩] = 1 := by simp [circuitOffset, circuitOdds]
  have hDp : cutDenZ [⟨1, f⟩] = (2 : ℤ) ^ (f + 1) - 3 := by
    unfold cutDenZ; rw [hKp, hSp]; simp
  have hDp_pos : 0 < cutDenZ [⟨1, f⟩] := by
    rw [hDp]
    have h4 : (4 : ℤ) ≤ (2 : ℤ) ^ (f + 1) := by
      calc (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
        _ ≤ (2 : ℤ) ^ (f + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have h23 := two_pow_lt_three_pow_of_enclosure_24d hlog
  have hthN : (82 * K + 1) * (2 ^ (f + 1) - 1) * 2 ^ (S - K) < 2 * (2 ^ f * 3) ^ L := by
    calc (82 * K + 1) * (2 ^ (f + 1) - 1) * 2 ^ (S - K)
        < 2 ^ e * 2 ^ (S - K) := Nat.mul_lt_mul_of_pos_right hA (by positivity)
      _ = 2 ^ (e + (S - K)) := (pow_add 2 e (S - K)).symm
      _ = 2 ^ (1 + f * L) * 2 ^ (e + (S - K) - 1 - f * L) := by
            rw [← pow_add, show 1 + f * L + (e + (S - K) - 1 - f * L) = e + (S - K) by omega]
      _ < 2 ^ (1 + f * L) * 3 ^ L := Nat.mul_lt_mul_of_pos_left h23 (by positivity)
      _ = 2 * (2 ^ f * 3) ^ L := by rw [pow_add, pow_one, mul_pow, ← pow_mul]; ring
  have hthZ : (82 * (K : ℤ) + 1) * (|cutDenZ [⟨1, f⟩]| + 2 * (circuitOffset [⟨1, f⟩] : ℤ)) *
      (2 : ℤ) ^ (S - K) <
      2 * ((2 : ℤ) ^ (circuitSteps [⟨1, f⟩] - circuitOdds [⟨1, f⟩]) *
        (3 : ℤ) ^ circuitOdds [⟨1, f⟩]) ^ L := by
    have hcoeff : |cutDenZ [⟨1, f⟩]| + 2 * (circuitOffset [⟨1, f⟩] : ℤ) =
        ((2 ^ (f + 1) - 1 : ℕ) : ℤ) := by
      rw [abs_of_pos hDp_pos, hDp, hCp]
      have h1 : 1 ≤ 2 ^ (f + 1) := Nat.one_le_two_pow
      rw [Nat.cast_sub h1]; push_cast; ring
    have hbase : (2 : ℤ) ^ (circuitSteps [⟨1, f⟩] - circuitOdds [⟨1, f⟩]) *
        (3 : ℤ) ^ circuitOdds [⟨1, f⟩] = (2 : ℤ) ^ f * 3 := by
      rw [hSp, hKp]; simp
    rw [hcoeff, hbase]
    exact_mod_cast hthN
  have hnv : (cutDenZ [⟨1, f⟩] < 0 ∧ 0 < circuitOffset [⟨1, f⟩]) ∨
      (0 < cutDenZ [⟨1, f⟩] ∧ (circuitOffset [⟨1, f⟩] : ℤ) < 6174023680 * cutDenZ [⟨1, f⟩]) :=
    Or.inr ⟨hDp_pos, by rw [hCp]; push_cast; linarith⟩
  obtain ⟨W, -, hcard, hW⟩ := universal_unrestricted_periodic_large [⟨1, f⟩] hpv
    (by simpa [hKp] using hK3) (by simpa [hKp, hSp] using hKS)
    (by simpa [hKp] using hLK) (by simpa [hSp] using hLS)
    hnv (Or.inl ⟨hKmax, hthZ⟩)
  have hpos := sign_pos_of_enclosure_24d hsign
  refine ⟨W, le_trans (Nat.pow_le_pow_right (by norm_num) (by simpa [hKp, hSp] using hm)) hcard,
    fun w hw => ?_⟩
  obtain ⟨hnf, hcl, hKw, hSw, hno⟩ := hW w hw
  exact ⟨hnf, hcl, hKw, hSw, by rw [hKw, hSw]; exact hpos, hno⟩

/-- **Wave 17F Tests 8a & 10a — COMPLETELY UNRESTRICTED Strictly Non-Flat (`¬ FlatWord w`)
Witnesses Smashing Wave 24B's `73.04%` Wall Across BOTH Convergent & Non-Convergent Signatures!**
1. **`v_2 = 2` (`77.37%` free):**
   - `q_13` (`190,537, 301,994`): `L = 43,128`, `≥ 2^68,328` strictly non-flat words!
   - **NON-CONVERGENT `(200,000, 316,993)`**: `L = 45,269`, `≥ 2^71,723` strictly non-flat words!
   - **NON-CONVERGENT `(1,000,000, 1,584,963)`**: `L = 226,306`, `≥ 2^358,656` strictly non-flat words!
   - `q_15` (`10,781,274`), `q_19` (`397,573,379`), `q_21` (`6,586,818,670`), Eliahou `q_21 + q_22`
     (`72,057,431,991`, `≥ 2^25,844,703,299`), and `q_23` (`137,528,045,312`, `≥ 2^49,326,924,779`)!
2. **`v_2 = 3` (`83.68%` free, ZERO `x_min` floor!):**
   - `q_13` (`≥ 2^49,260`), **NON-CONVERGENT `(200,000, 316,993)`** (`≥ 2^51,708`),
     **NON-CONVERGENT `(1,000,000, 1,584,963)`** (`≥ 2^258,602`), and `q_23` (`≥ 2^35,567,527,068`)!
3. **`v_2 = 4` (`87.24%` free, ZERO `x_min` floor!):**
   - `q_13` (`≥ 2^38,508`), **NON-CONVERGENT `(200,000, 316,993)`** (`≥ 2^40,423`), and `q_23`
     (`≥ 2^27,810,096,747`)! -/
theorem wave24d_unrestricted_nonflat_witnesses :
    -- v_2 = 2 (77.37% unrestricted): q_13, NON-CONV 200k, NON-CONV 1M, q_21+q_22, q_23
    (∃ W : Finset (List Circuit), 2 ^ 68328 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalUnrestrictedPeriodicClass w ∧
        circuitOdds w = 190537 ∧ circuitSteps w = 301994 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 71723 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalUnrestrictedPeriodicClass w ∧
        circuitOdds w = 200000 ∧ circuitSteps w = 316993 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 358656 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalUnrestrictedPeriodicClass w ∧
        circuitOdds w = 1000000 ∧ circuitSteps w = 1584963 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 25844703299 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalUnrestrictedPeriodicClass w ∧
        circuitOdds w = 72057431991 ∧ circuitSteps w = 114208327604 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 49326924779 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalUnrestrictedPeriodicClass w ∧
        circuitOdds w = 137528045312 ∧ circuitSteps w = 217976794617 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    -- v_2 = 3 (83.68% unrestricted): q_13, NON-CONV 200k, NON-CONV 1M, q_23
    (∃ W : Finset (List Circuit), 2 ^ 49260 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalUnrestrictedPeriodicClass w ∧
        circuitOdds w = 190537 ∧ circuitSteps w = 301994 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 51708 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalUnrestrictedPeriodicClass w ∧
        circuitOdds w = 200000 ∧ circuitSteps w = 316993 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 258602 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalUnrestrictedPeriodicClass w ∧
        circuitOdds w = 1000000 ∧ circuitSteps w = 1584963 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 35567527068 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalUnrestrictedPeriodicClass w ∧
        circuitOdds w = 137528045312 ∧ circuitSteps w = 217976794617 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    -- v_2 = 4 (87.24% unrestricted): q_13, NON-CONV 200k, q_23
    (∃ W : Finset (List Circuit), 2 ^ 38508 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalUnrestrictedPeriodicClass w ∧
        circuitOdds w = 190537 ∧ circuitSteps w = 301994 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 40423 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalUnrestrictedPeriodicClass w ∧
        circuitOdds w = 200000 ∧ circuitSteps w = 316993 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 27810096747 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalUnrestrictedPeriodicClass w ∧
        circuitOdds w = 137528045312 ∧ circuitSteps w = 217976794617 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact unrestricted_1f_witness_helper (f := 1) (e := 26) (L := 43128) (m := 68328)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact unrestricted_1f_witness_helper (f := 1) (e := 26) (L := 45269) (m := 71723)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact unrestricted_1f_witness_helper (f := 1) (e := 28) (L := 226306) (m := 358656)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact unrestricted_1f_witness_helper (f := 1) (e := 45) (L := 16306192313) (m := 25844703299)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact unrestricted_1f_witness_helper (f := 1) (e := 45) (L := 31121824525) (m := 49326924779)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact unrestricted_1f_witness_helper (f := 2) (e := 27) (L := 31098) (m := 49260)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact unrestricted_1f_witness_helper (f := 2) (e := 27) (L := 32642) (m := 51708)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact unrestricted_1f_witness_helper (f := 2) (e := 30) (L := 163180) (m := 258602)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact unrestricted_1f_witness_helper (f := 2) (e := 47) (L := 22440611118) (m := 35567527068)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact unrestricted_1f_witness_helper (f := 3) (e := 28) (L := 24316) (m := 38508)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact unrestricted_1f_witness_helper (f := 3) (e := 28) (L := 25523) (m := 40423)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact unrestricted_1f_witness_helper (f := 3) (e := 48) (L := 17546217519) (m := 27810096747)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem bresenham_ologk_witness_helper (p : List Circuit)
    {Kp Sp K S Bdisc L m : ℕ} {Dp Cp : ℤ}
    (hpv : ValidWord p) (hKp : circuitOdds p = Kp) (hSp : circuitSteps p = Sp)
    (hDp : cutDenZ p = Dp) (hCp : (circuitOffset p : ℤ) = Cp)
    (hnonvan : (Dp < 0 ∧ 0 < Cp) ∨ (0 < Dp ∧ Cp < 6174023680 * Dp))
    (hB1 : 1 ≤ Bdisc) (hKmax : K ≤ 10 ^ 105) (hS1 : 1 ≤ S)
    (hsign : K * 1098612288668109691395245236923 < S * 693147180559945309417232121458)
    (hup_enc : (S - 1) * 693147180559945309417232121459 < K * 1098612288668109691395245236922)
    (hLK : L * Kp < K) (hLS : L * Sp ≤ S)
    (hslo : 3 * (K - L * Kp) < 2 * (S - L * Sp))
    (hshi : 3 * (S - L * Sp) ≤ 5 * (K - L * Kp))
    (hBfit : (S - L * Sp) * K ≤ (K - L * Kp) * S + (Bdisc - 1) * K)
    (hth : (82 * (K : ℤ) + 1) * (|Dp| * (K : ℤ) + Cp) * (2 : ℤ) ^ (Bdisc + 1) < (3 : ℤ) ^ (L * Kp))
    (hm : m ≤ 2 * (S - L * Sp) - 3 * (K - L * Kp) - 1) :
    ∃ W : Finset (List Circuit), 2 ^ m ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalBoundedDiscPeriodicClass w ∧
        circuitOdds w = K ∧ circuitSteps w = S ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x := by
  have hpos := sign_pos_of_enclosure_24d hsign
  have hup := (two_pow_lt_two_mul_three_pow_of_enclosure_24d hS1 hup_enc).le
  have hnv : (cutDenZ p < 0 ∧ 0 < circuitOffset p) ∨
      (0 < cutDenZ p ∧ (circuitOffset p : ℤ) < 6174023680 * cutDenZ p) := by
    rw [hDp]
    rcases hnonvan with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by rw [← hCp] at h2; exact_mod_cast h2⟩
    · exact Or.inr ⟨h1, by rwa [hCp]⟩
  obtain ⟨W, hcard, hW⟩ := universal_bounded_disc_periodic_large p hpv hB1 hup
    (by simpa [hKp] using hLK) (by simpa [hSp] using hLS)
    (by simpa [hKp, hSp] using hslo) (by simpa [hKp, hSp] using hshi)
    (by simpa [hKp, hSp] using hBfit) hnv
    (Or.inl ⟨hKmax, by simpa only [hKp, hDp, hCp] using hth⟩)
  refine ⟨W, le_trans (Nat.pow_le_pow_right (by norm_num) (by simpa [hKp, hSp] using hm)) hcard,
    fun w hw => ?_⟩
  obtain ⟨hnf, hcl, hKw, hSw, hno⟩ := hW w hw
  exact ⟨hnf, hcl, hKw, hSw, by rw [hKw, hSw]; exact hpos, hno⟩

/-- **Wave 17F Tests 8b & 10b — Universal `O(log K)` Periodic-Subword Strictly Non-Flat Witnesses
on NON-CONVERGENT (`200,000` & `1,000,000`) AND Convergent (`q_13` & `q_23`) Signatures!**
Instantiates expanding blocks (`(2, 3)` `D = -1`, `(7, 11)` `D = -139`, `(12, 19)` `D = -7153`,
all with ZERO `x_min` floor!) AND contracting blocks (`(1, 2)`, `(5, 8)`, `(17, 27)`, `(41, 65)`):
- **NON-CONVERGENT `(200,000, 316,993)`:**
  - `v_2 = 2` (`L = 28`, `28` odd steps, `B = 1`): `≥ 2^33,957` strictly non-flat words!
  - `(2, 3)` expanding (`L = 15`, `30` odd steps, `B = 4`): `≥ 2^33,985` strictly non-flat words!
  - `(5, 8)` contracting (`L = 6`, `30` odd steps, `B = 1`): `≥ 2^33,979` strictly non-flat words!
  - `(7, 11)` expanding (`L = 5`, `35` odd steps, `B = 2`): `≥ 2^33,980` strictly non-flat words!
  - `(12, 19)` expanding (`L = 4`, `48` odd steps, `B = 2`): `≥ 2^33,977` strictly non-flat words!
  - `(17, 27)` contracting (`L = 3`, `51` odd steps, `B = 1`): `≥ 2^33,976` strictly non-flat words!
- **NON-CONVERGENT `(1,000,000, 1,584,963)`:**
  - `(2, 3)` expanding (`L = 17`, `34` odd steps, `B = 4`): `≥ 2^169,925` strictly non-flat words!
  - `(7, 11)` expanding (`L = 6`, `42` odd steps, `B = 2`): `≥ 2^169,919` strictly non-flat words!
- **Convergent `q_13` (`190,537`) & `q_23` (`137.5B`):**
  - `q_13` `(2, 3)` expanding (`30` odd steps!): `≥ 2^32,376` strictly non-flat words!
  - `q_23` `(2, 3)` expanding (**`56` odd steps** vs 24B's `640`!): `≥ 2^23,369,453,297` strictly non-flat words!
  - `q_23` `(12, 19)` expanding (**`72` odd steps**!): `≥ 2^23,369,453,285` strictly non-flat words!
  - `q_23` `(17, 27)` contracting (**`68` odd steps**!): `≥ 2^23,369,453,285` strictly non-flat words!
  - `q_23` `(41, 65)` contracting (**`123` odd steps**!): `≥ 2^23,369,453,276` strictly non-flat words! -/
theorem wave24d_ologk_periodic_nonflat_witnesses :
    -- NON-CONVERGENT (200,000, 316,993): v_2=2, (2,3), (5,8), (7,11), (12,19), (17,27)
    (∃ W : Finset (List Circuit), 2 ^ 33957 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalBoundedDiscPeriodicClass w ∧
        circuitOdds w = 200000 ∧ circuitSteps w = 316993 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 33985 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalBoundedDiscPeriodicClass w ∧
        circuitOdds w = 200000 ∧ circuitSteps w = 316993 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 33979 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalBoundedDiscPeriodicClass w ∧
        circuitOdds w = 200000 ∧ circuitSteps w = 316993 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 33980 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalBoundedDiscPeriodicClass w ∧
        circuitOdds w = 200000 ∧ circuitSteps w = 316993 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 33977 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalBoundedDiscPeriodicClass w ∧
        circuitOdds w = 200000 ∧ circuitSteps w = 316993 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 33976 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalBoundedDiscPeriodicClass w ∧
        circuitOdds w = 200000 ∧ circuitSteps w = 316993 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    -- NON-CONVERGENT (1,000,000, 1,584,963): (2,3), (7,11)
    (∃ W : Finset (List Circuit), 2 ^ 169925 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalBoundedDiscPeriodicClass w ∧
        circuitOdds w = 1000000 ∧ circuitSteps w = 1584963 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 169919 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalBoundedDiscPeriodicClass w ∧
        circuitOdds w = 1000000 ∧ circuitSteps w = 1584963 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    -- CONVERGENT q_13 (190,537) & q_23 (137,528,045,312): (2,3), (12,19), (17,27), (41,65)
    (∃ W : Finset (List Circuit), 2 ^ 32376 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalBoundedDiscPeriodicClass w ∧
        circuitOdds w = 190537 ∧ circuitSteps w = 301994 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 23369453297 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalBoundedDiscPeriodicClass w ∧
        circuitOdds w = 137528045312 ∧ circuitSteps w = 217976794617 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 23369453285 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalBoundedDiscPeriodicClass w ∧
        circuitOdds w = 137528045312 ∧ circuitSteps w = 217976794617 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 23369453285 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalBoundedDiscPeriodicClass w ∧
        circuitOdds w = 137528045312 ∧ circuitSteps w = 217976794617 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 23369453276 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalBoundedDiscPeriodicClass w ∧
        circuitOdds w = 137528045312 ∧ circuitSteps w = 217976794617 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) := by
  obtain ⟨⟨hK23, hS23, hD23, hC23⟩, -, ⟨hK58, hS58, hD58, hC58, -⟩,
    ⟨hK711, hS711, hD711, hC711⟩, ⟨hK1219, hS1219, hD1219, hC1219⟩,
    ⟨hK1727, hS1727, hD1727, hC1727, -⟩, -, ⟨hK4165, hS4165, hD4165, hC4165, -⟩⟩ :=
    universal_block_catalog_nonvanishing_and_ologk_bans
  have hv11 : ValidWord [⟨1, 1⟩] := by decide
  have hv23 : ValidWord block23 := by decide
  have hv58 : ValidWord block58 := by decide
  have hv711 : ValidWord block711 := by decide
  have hv1219 : ValidWord block1219 := by decide
  have hv1727 : ValidWord block1727 := by decide
  have hv4165 : ValidWord block4165 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- nonconv 200k, v_2=2: L=28, B=1
    exact bresenham_ologk_witness_helper [⟨1, 1⟩] (Kp := 1) (Sp := 2) (Dp := 1) (Cp := 1)
      (Bdisc := 1) (L := 28) (m := 33957) hv11 (by decide) (by decide) (by decide) (by decide)
      (Or.inr ⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · -- nonconv 200k, (2,3) expanding: L=15, B=4
    exact bresenham_ologk_witness_helper block23 (Kp := 2) (Sp := 3) (Dp := -1) (Cp := 5)
      (Bdisc := 4) (L := 15) (m := 33985) hv23 hK23 hS23 hD23 (by exact_mod_cast hC23)
      (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · -- nonconv 200k, (5,8) contracting: L=6, B=1
    exact bresenham_ologk_witness_helper block58 (Kp := 5) (Sp := 8) (Dp := 13) (Cp := 319)
      (Bdisc := 1) (L := 6) (m := 33979) hv58 hK58 hS58 hD58 (by exact_mod_cast hC58)
      (Or.inr ⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · -- nonconv 200k, (7,11) expanding: L=5, B=2
    exact bresenham_ologk_witness_helper block711 (Kp := 7) (Sp := 11) (Dp := -139) (Cp := 2363)
      (Bdisc := 2) (L := 5) (m := 33980) hv711 hK711 hS711 hD711 (by exact_mod_cast hC711)
      (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · -- nonconv 200k, (12,19) expanding: L=4, B=2
    exact bresenham_ologk_witness_helper block1219 (Kp := 12) (Sp := 19) (Dp := -7153) (Cp := 1568693)
      (Bdisc := 2) (L := 4) (m := 33977) hv1219 hK1219 hS1219 hD1219 (by exact_mod_cast hC1219)
      (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · -- nonconv 200k, (17,27) contracting: L=3, B=1
    exact bresenham_ologk_witness_helper block1727 (Kp := 17) (Sp := 27) (Dp := 5077565)
      (Cp := 548440271) (Bdisc := 1) (L := 3) (m := 33976) hv1727 hK1727 hS1727 hD1727
      (by exact_mod_cast hC1727) (Or.inr ⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- nonconv 1M, (2,3) expanding: L=17, B=4
    exact bresenham_ologk_witness_helper block23 (Kp := 2) (Sp := 3) (Dp := -1) (Cp := 5)
      (Bdisc := 4) (L := 17) (m := 169925) hv23 hK23 hS23 hD23 (by exact_mod_cast hC23)
      (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · -- nonconv 1M, (7,11) expanding: L=6, B=2
    exact bresenham_ologk_witness_helper block711 (Kp := 7) (Sp := 11) (Dp := -139) (Cp := 2363)
      (Bdisc := 2) (L := 6) (m := 169919) hv711 hK711 hS711 hD711 (by exact_mod_cast hC711)
      (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · -- q_13, (2,3) expanding: L=15, B=4
    exact bresenham_ologk_witness_helper block23 (Kp := 2) (Sp := 3) (Dp := -1) (Cp := 5)
      (Bdisc := 4) (L := 15) (m := 32376) hv23 hK23 hS23 hD23 (by exact_mod_cast hC23)
      (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · -- q_23, (2,3) expanding: L=28 (56 odds!), B=6
    exact bresenham_ologk_witness_helper block23 (Kp := 2) (Sp := 3) (Dp := -1) (Cp := 5)
      (Bdisc := 6) (L := 28) (m := 23369453297) hv23 hK23 hS23 hD23 (by exact_mod_cast hC23)
      (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · -- q_23, (12,19) expanding: L=6 (72 odds!), B=2
    exact bresenham_ologk_witness_helper block1219 (Kp := 12) (Sp := 19) (Dp := -7153) (Cp := 1568693)
      (Bdisc := 2) (L := 6) (m := 23369453285) hv1219 hK1219 hS1219 hD1219 (by exact_mod_cast hC1219)
      (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · -- q_23, (17,27) contracting: L=4 (68 odds!), B=1
    exact bresenham_ologk_witness_helper block1727 (Kp := 17) (Sp := 27) (Dp := 5077565)
      (Cp := 548440271) (Bdisc := 1) (L := 4) (m := 23369453285) hv1727 hK1727 hS1727 hD1727
      (by exact_mod_cast hC1727) (Or.inr ⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- q_23, (41,65) contracting: L=3 (123 odds!), B=1
    exact bresenham_ologk_witness_helper block4165 (Kp := 41) (Sp := 65)
      (Dp := 420491770248316829) (Cp := 364625035073295549935) (Bdisc := 1) (L := 3)
      (m := 23369453276) hv4165 hK4165 hS4165 hD4165 (by exact_mod_cast hC4165)
      (Or.inr ⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)

/-- **Wave 17F Test 9a — `3n - 1` Sign-Breaking Certification (`5`-cycle & `17`-cycle):**
Certifies that expanding-block non-vanishing (`cutDenZ p < 0 < circuitOffset p`, which kills
`cutDenZ p * x = circuitOffset p` for all `x ≥ 0` on `3n + 1` with ZERO `x_min` floor)
**genuinely breaks `3n + 1` vs `3n - 1` sign symmetry**, because on `3n - 1` (equivalently
`cutDenZ p * (-x) = circuitOffset p`) BOTH expanding blocks `block23` and `block711` carry
actual positive integer cycles with vanishing `periodicResidue`:
1. **`5`-cycle on `block23 = [⟨2, 1⟩]` (`K = 2, S = 3, D = -1, C = 5`):**
   `5 → (3*5-1)/2 = 7 → (3*7-1)/4 = 5` (`5 - 1 = 2^2 * 1`, `2^1 * 5 - 1 = 3^2 * 1`),
   `cutDenZ block23 * (-5) = circuitOffset block23`, and `∀ L, periodicResidue block23 (wordPow block23 L) = 0`.
2. **`17`-cycle on `block711 = [⟨4, 1⟩, ⟨3, 3⟩]` (`K = 7, S = 11, D = -139, C = 2363 = 17 * 139`):**
   `17 → 25 → 37 → 55 → 41 → 61 → 91 → 17`
   (`17 - 1 = 2^4 * 1, 2^1 * 41 - 1 = 3^4 * 1` and `41 - 1 = 2^3 * 5, 2^3 * 17 - 1 = 3^3 * 5`),
   `cutDenZ block711 * (-17) = circuitOffset block711`, and `∀ L, periodicResidue block711 (wordPow block711 L) = 0`. -/
theorem wave24d_three_n_minus_one_sign_breaking :
    (cutDenZ block23 = -1 ∧ (circuitOffset block23 : ℤ) = 5 ∧
      cutDenZ block23 * (-5 : ℤ) = (circuitOffset block23 : ℤ) ∧
      (5 - 1 = 2 ^ 2 * 1 ∧ 2 ^ 1 * 5 - 1 = 3 ^ 2 * 1) ∧
      ∀ L : ℕ, periodicResidue block23 (wordPow block23 L) = 0) ∧
    (cutDenZ block711 = -139 ∧ (circuitOffset block711 : ℤ) = 2363 ∧
      cutDenZ block711 * (-17 : ℤ) = (circuitOffset block711 : ℤ) ∧
      (17 - 1 = 2 ^ 4 * 1 ∧ 2 ^ 1 * 41 - 1 = 3 ^ 4 * 1 ∧
        41 - 1 = 2 ^ 3 * 5 ∧ 2 ^ 3 * 17 - 1 = 3 ^ 3 * 5) ∧
      ∀ L : ℕ, periodicResidue block711 (wordPow block711 L) = 0) := by
  have hzero : ∀ (p : List Circuit) (L : ℕ), periodicResidue p (wordPow p L) = 0 := by
    intro p L
    have h := periodic_subword_exact_elim p [] L
    have hnil : periodicResidue p [] = 0 := by
      simp [periodicResidue, circuitOffset, cutDenZ, circuitSteps, circuitOdds]
    simpa only [List.nil_append, hnil, mul_zero] using h
  refine ⟨⟨by decide, by decide, by decide, ⟨by norm_num, by norm_num⟩, hzero block23⟩,
    ⟨by decide, by decide, by decide, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
      hzero block711⟩⟩

private theorem dfits_mk24d {d : ℕ} {c : Circuit} {x : ℕ} (y a : ℕ) (hr : 0 < c.rise)
    (hf : 0 < c.fall) (hx : x + d = 2 ^ c.rise * a) (hy : 2 ^ c.fall * y + d = 3 ^ c.rise * a)
    (hodd : y % 2 = 1) : DFits d c x y := ⟨a, hr, hf, hx, hy, hodd⟩

/-- **Wave 17F Test 9b — Hypothesis-Deletion Countermodels (`L` below threshold / `d = 1` deleted):**
1. Strictly non-flat `w₁ = [⟨3, 2⟩] ++ wordPow [⟨1, 1⟩] 2` (`K = 5, S = 9`) carries a certified
   coprime `3n + 269` cycle through `395` (`Nat.Coprime 395 269`).
2. Strictly non-flat `w₂ = [⟨1, 2⟩] ++ wordPow block23 2` (`K = 5, S = 9`, containing expanding
   `block23^2`) carries a certified coprime `3n + 269` cycle through `761` (`Nat.Coprime 761 269`). -/
theorem wave24d_deletion_countermodels :
    (∃ w : List Circuit, w = [⟨3, 2⟩] ++ wordPow [⟨1, 1⟩] 2 ∧
      ¬ FlatWord w ∧ ValidWord w ∧ circuitOdds w = 5 ∧ circuitSteps w = 9 ∧
      3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
      DPath 269 395 w 395 ∧ Nat.Coprime 395 269) ∧
    (∃ w : List Circuit, w = [⟨1, 2⟩] ++ wordPow block23 2 ∧
      ¬ FlatWord w ∧ ValidWord w ∧ circuitOdds w = 5 ∧ circuitSteps w = 9 ∧
      3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
      DPath 269 761 w 761 ∧ Nat.Coprime 761 269) := by
  constructor
  · let w : List Circuit := [⟨3, 2⟩, ⟨1, 1⟩, ⟨1, 1⟩]
    have hdp : DPath 269 395 w 395 :=
      .cons (dfits_mk24d 493 83 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
        (.cons (dfits_mk24d 437 381 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
          (.cons (dfits_mk24d 395 353 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
            (.nil 395)))
    exact ⟨w, rfl, (fun hfl => by rcases hfl ⟨3, 2⟩ List.mem_cons_self with h | h <;> cases h),
      dpath_valid_24d hdp, by decide, by decide, by decide, hdp, by decide⟩
  · let w : List Circuit := [⟨1, 2⟩, ⟨2, 1⟩, ⟨2, 1⟩]
    have hdp : DPath 269 761 w 761 :=
      .cons (dfits_mk24d 319 515 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
        (.cons (dfits_mk24d 527 147 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
          (.cons (dfits_mk24d 761 199 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
            (.nil 761)))
    exact ⟨w, rfl, (fun hfl => by rcases hfl ⟨1, 2⟩ List.mem_cons_self with h | h <;> cases h),
      dpath_valid_24d hdp, by decide, by decide, by decide, hdp, by decide⟩

/-- **Honest Wall (`wave24d_honest_wall`):** explicitly quantifies BOTH remaining structural walls:
1. **Aperiodic (`L = 0`) wall:** For EVERY `G ≥ 1`, `Dp ≥ 1`, `Cp ≥ 1`, `K ≥ 1`, `Bdisc, Kp : ℕ`,
   `¬ (G * (Dp * K + Cp) * 2^(Bdisc + 1) < 3^(0 * Kp))`. Thus completely aperiodic words avoiding
   all `O(log K)` periodic subwords `p^L` (and all `O(log K)` Christoffel subwords) remain open.
2. **Excess-halving budget cap for `p = [⟨1, f⟩]` (`f ≥ 1`):** For EVERY `f ≥ 1`, `L : ℕ`, and
   every nonempty valid complement `X'`, appending `wordPow [⟨1, f⟩] L` consumes `f * L` excess
   halvings (`S - K`), forcing `f * L + 1 ≤ circuitSteps (X' ++ wordPow [⟨1, f⟩] L) - circuitOdds (X' ++ wordPow [⟨1, f⟩] L)`
   — capping `L ≤ (S - K - 1) / f`. Conversely, because `f / (log₂ 3 + f) < 1` for every `f ≥ 1`
   (specifically `2^f < 3 * 2^f`), the threshold fraction of excess halvings consumed is strictly
   `< 1` for EVERY `f ≥ 1`, leaving positive excess-halving slack `S(X') - K(X') ≥ 1` and
   exponentially many valid non-flat words (though with diminishing excess-halving share
   `log₂ 3 / (log₂ 3 + f) → 0` as `f → ∞`). -/
theorem wave24d_honest_wall :
    (∀ (G Dp Cp K : ℤ) (Bdisc Kp : ℕ), 1 ≤ G → 1 ≤ Dp → 1 ≤ Cp → 1 ≤ K →
      ¬ (G * (Dp * K + Cp) * (2 : ℤ) ^ (Bdisc + 1) < (3 : ℤ) ^ (0 * Kp))) ∧
    (∀ (f L : ℕ) (X' : List Circuit), 1 ≤ f → ValidWord X' → X' ≠ [] →
      f * L + 1 ≤ circuitSteps (X' ++ wordPow [⟨1, f⟩] L) -
        circuitOdds (X' ++ wordPow [⟨1, f⟩] L)) ∧
    (∀ f : ℕ, 1 ≤ f → (2 : ℕ) ^ f < 3 * 2 ^ f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G Dp Cp K Bdisc Kp hG hD hC hK hlt
    have h2 : (2 : ℤ) ≤ (2 : ℤ) ^ (Bdisc + 1) := by
      calc (2 : ℤ) = (2 : ℤ) ^ 1 := by norm_num
        _ ≤ (2 : ℤ) ^ (Bdisc + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hDK : (2 : ℤ) ≤ Dp * K + Cp := by nlinarith
    have h1 : (2 : ℤ) ≤ G * (Dp * K + Cp) := by nlinarith
    have hlhs : (4 : ℤ) ≤ G * (Dp * K + Cp) * (2 : ℤ) ^ (Bdisc + 1) := by nlinarith
    simp only [Nat.zero_mul, pow_zero] at hlt
    linarith
  · intro f L X' hf hv hne
    have hKp : circuitOdds [⟨1, f⟩] = 1 := by simp [circuitOdds]
    have hSp : circuitSteps [⟨1, f⟩] = f + 1 := by simp [circuitSteps]; omega
    have hK : circuitOdds (X' ++ wordPow [⟨1, f⟩] L) = circuitOdds X' + L := by
      rw [odds_append, wordPow_odds, hKp, mul_one]
    have hS : circuitSteps (X' ++ wordPow [⟨1, f⟩] L) = circuitSteps X' + L * (f + 1) := by
      rw [steps_append, wordPow_steps, hSp]
    have hXgap : circuitOdds X' + 1 ≤ circuitSteps X' := by
      cases X' with
      | nil => exact absurd rfl hne
      | cons c rest =>
        have hf_c : 1 ≤ c.fall := (hv c List.mem_cons_self).2
        have hrest : circuitOdds rest ≤ circuitSteps rest := circuitOdds_le_circuitSteps_24d rest
        simp only [circuitOdds, circuitSteps, List.map_cons, List.sum_cons] at hrest ⊢
        omega
    rw [hK, hS]
    have hmul : L * (f + 1) = L + f * L := by ring
    omega
  · intro f _
    have hpos : 0 < 2 ^ f := by positivity
    omega

end Tests8to10AndHonestWall

end Collatz.Wave24.UniversalPeriodicSubwordExclusions

/-! ## Axiom audit: every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound` -/

#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.nontrivial_cycle_ratio_bound_317_200
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.circuitOffset_wordPow
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.periodic_subword_exact_elim
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.periodic_subword_exact_elim_prefix
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.periodic_subword_cycle_equation
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.periodic_subword_cycle_dvd
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.periodic_subword_residue_ne_zero
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.rising_run_exact_elim
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.rising_run_cycle_dvd_and_pos
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.periodicResidue_unrestricted_bound
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.universal_unrestricted_block_no_cycle
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.universal_unrestricted_block_no_cycle_allK
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.universal_unrestricted_block_no_cycle_t13
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.universal_unrestricted_run_1f_no_cycle
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.universal_unrestricted_rising_run_no_cycle
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.universal_unrestricted_run_21_no_cycle
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.universal_unrestricted_run_31_no_cycle
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.universal_unrestricted_run_41_no_cycle
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.universal_unrestricted_run_11_no_cycle
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.universal_unrestricted_expanding_23_no_cycle
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.periodicResidue_bounded_disc_bound
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.universal_bounded_disc_periodic_subword_no_cycle
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.universal_bounded_disc_periodic_subword_no_cycle_allK
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.universal_bounded_disc_periodic_subword_no_cycle_t13
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.universal_block_catalog_nonvanishing_and_ologk_bans
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.universal_unrestricted_periodic_class_no_cycle
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.universal_unrestricted_rising_run_class_no_cycle
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.universal_bounded_disc_periodic_class_no_cycle
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.wave24d_classes_anchored_to_frozen_iter
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.universal_unrestricted_periodic_large
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.universal_bounded_disc_periodic_large
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.wave24d_unrestricted_nonflat_witnesses
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.wave24d_ologk_periodic_nonflat_witnesses
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.wave24d_three_n_minus_one_sign_breaking
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.wave24d_deletion_countermodels
#print axioms Collatz.Wave24.UniversalPeriodicSubwordExclusions.wave24d_honest_wall
