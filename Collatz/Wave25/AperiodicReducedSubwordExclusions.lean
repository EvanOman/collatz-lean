import Collatz.Wave24.UniversalPeriodicSubwordExclusions

/-!
# Wave 25A — Universal `gcd(|D(T)|, C(T))` Reduced-Subword Cancellation & Exponential Aperiodic (`w(ε) ++ w(¬ε)` / Cube-Free Thue–Morse) Cycle Exclusions

Wave 24B (`NonFlatSBDescentAndGeneralCycles`) excluded cycles containing an `O(log K)` Christoffel
subword (`143..640` odd steps), and Wave 24D (`UniversalPeriodicSubwordExclusions`) excluded cycles
containing an `O(log K)` periodic power `p^L` (`28..56` odd steps) across all signatures `(K, S)`.
The uncovered frontier is **completely aperiodic cycles** avoiding both Christoffel subwords and
periodic powers `p^L`.

This module establishes a **universal reduced-subword cancellation engine** working for **ANY**
nonempty circuit word `T` — periodic OR completely aperiodic — whenever `g = gcd(|D(T)|, C(T))` is
large, and deploys it to ban **exponentially large (`2^M`) families of strictly aperiodic,
non-Christoffel, non-flat, cube-free (including Thue–Morse!) subwords `T` of length `O(log K)`**
across **EVERY** signature `(K, S)` in `ℕ` (convergent, semiconvergent, AND non-convergent!),
anchored directly to frozen `Collatz.iter`:

1. **Pillar 1 — Universal Reduced-Subword Cancellation Engine (Section 1 — ZERO Periodicity, ZERO
   Christoffel, ZERO Convergent Hypothesis!):**
   - `subword_exact_elim` & `subword_exact_elim_prefix`: exact `3^(K(T))` / `2^(S(T))` elimination
     identities for ANY subword `T`.
   - `reducedResidue D₀ C₀ w := D₀ * circuitOffset w - C₀ * cutDenZ w` and
     `reduced_subword_exact_elim` / `reduced_subword_exact_elim_prefix`: whenever `cutDenZ T = g * D₀`
     and `circuitOffset T = g * C₀`, the `g` factor divides out with **ZERO `gcd(g, D(w))` loss**:
     `reducedResidue D₀ C₀ (X' ++ T) = 3^(K(T)) * reducedResidue D₀ C₀ X'`.
   - `reduced_subword_gcd_exists`, `reduced_subword_cycle_equation`, `reduced_subword_cycle_dvd`,
     and `reduced_subword_residue_ne_zero` (3 regimes: expanding `D₀ < 0 < C₀` with ZERO `x_min`
     floor, strictly contracting `0 < D₀, C₀ < D₀` with ZERO `x_min` floor, and general contracting
     `0 < D₀, C₀ < 6174023680 * D₀` via Wave 17D).
   - `universal_reduced_subword_bounded_disc_no_cycle` (`_allK`, `_t13`) and
     `universal_reduced_subword_unrestricted_no_cycle` (`_allK`, `_t13`).

2. **Pillar 2 — Exponential (`2^M`) Complemented-Pair, General `r`-Fold Balanced, & Cube-Free
   Thue–Morse Aperiodic Families (Section 2):**
   - For ANY two distinct same-signature blocks `A, B` (`k, s ≥ 1`, `C(A) ≠ C(B)`), define
     `compPairWord A B ε := blockWord A B ε ++ blockWord A B (ε.map (!·))`.
   - `compPairWord_geom_dvd_gcd`: proves `G_M = geomPow (2^s) (3^k) M` divides BOTH
     `cutDenZ (compPairWord A B ε)` AND `circuitOffset (compPairWord A B ε)` for EVERY `ε ∈ {0,1}^M`,
     with exact reduced quotients `D₀ = D(A) * (a^M + b^M)` and
     `min(C(A), C(B)) * (a^M + b^M) ≤ C₀ ≤ max(C(A), C(B)) * (a^M + b^M)` — preserving the FULL
     `3^(M * k)` exponential cancellation gain and exact ratio bounds across all `2^M` aperiodic words!
   - `balanced_rfold_aperiodic_gcd`: generalizes `r = 2` to arbitrary `r ≥ 2` bitstrings of length `M`
     with constant pointwise column sum `c`, proving `G_M ∣ gcd(|D(T)|, C(T))` and the sharp convex
     bound on `C₀ / D₀`.
   - Strict aperiodicity & cube-freeness: `compPairWord_not_square` (all `2^M` words are non-square),
     `compPairWord_not_power_of_pow2` (when `M` and `A.length` are powers of `2`, all `2^M` words
     are non-powers `T ≠ p^r` for all `r ≥ 2`), `thueMorseBits_overlap_free`,
     `thueMorseBits_cube_free`, `thueMorseBits_non_sturmian` (contains both `00` and `11`, violating
     Christoffel/Sturmian `1`-balancedness), and `thueMorseWord_not_power`.
   - `compPair_bounded_disc_no_cycle`, `thueMorse_aperiodic_subword_no_cycle`,
     `compPair_unrestricted_no_cycle`, and pure-rational ALL-`K` unrestricted linear-density
     aperiodic bans (`68.0%` free for `scon25`, `71.6%` free for `scon26`, `54.4%` free for `exp46`,
     ALL with ZERO `x_min` floor in non-vanishing!).

3. **Pillar 3 — Frozen `Collatz.iter` Anchoring, Product-Cardinality Builders, Mandatory Tests 8–10,
   `3n - 1` Sign-Breaking, and Honest Wall (Section 3):**
   - `wave25a_pair_catalog` & `wave25a_classes_anchored_to_frozen_iter` (Test 10).
   - `universal_bounded_disc_aperiodic_large` & `universal_unrestricted_aperiodic_large`: construct
     BOTH `2^M` distinct strictly non-square aperiodic subwords AND product-cardinality
     `2^M * |W_comp|` strictly non-flat cycle words across convergent and non-convergent signatures.
   - `wave25a_aperiodic_ologk_nonflat_witnesses` & `wave25a_aperiodic_unrestricted_nonflat_witnesses`
     (Test 8).
   - `wave25a_three_n_minus_one_sign_breaking` & `wave25a_deletion_countermodels` (Test 9).
   - `wave25a_honest_wall`: proves BOTH the coprime-subword (`g = 1`) impossibility wall
     (`3 * C(T) ≥ 3^K(T)`, so zero-cancellation words can NEVER fire either engine) AND the
     subword entropy / density wall (`K * 2^M < 2^(2 M k)` once `K < 2^((2k - 1) M)`).

Nothing here proves or refutes `Collatz.Conjecture`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

namespace Collatz.Wave25.AperiodicReducedSubwordExclusions

open Collatz Collatz.Theory Collatz.Wave3.TwoSidedCycles
open Collatz.Wave11.ArchimedeanSignAndPadicBaker Collatz.Wave12.RedTeam
open Collatz.Wave13A Collatz.Wave14A
open Collatz.Theory.EffectiveLinearFormsAndPade
open Collatz.Wave15.MultiPerturbationExclusion
open Collatz.Wave15D (FlatWord cutDenZ)
open Collatz.Wave17.OddFloor190537AndSeventyThree
open Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions
open Collatz.Wave24.NonFlatSBDescentAndGeneralCycles
open Collatz.Wave24.UniversalPeriodicSubwordExclusions

/-! ## Section 0: Shared Local Helpers -/

section Helpers25a

private theorem log23_enclosure_30_25a :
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

private theorem sign_pos_of_enclosure_25a {S K : ℕ}
    (h : K * 1098612288668109691395245236923 < S * 693147180559945309417232121458) :
    3 ^ K < 2 ^ S := by
  obtain ⟨h2lo, -, -, h3hi⟩ := log23_enclosure_30_25a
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

private theorem two_pow_lt_three_pow_of_enclosure_25a {a b : ℕ}
    (h : a * 693147180559945309417232121459 < b * 1098612288668109691395245236922) :
    2 ^ a < 3 ^ b := by
  obtain ⟨-, h2hi, h3lo, -⟩ := log23_enclosure_30_25a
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

private theorem two_pow_lt_two_mul_three_pow_of_enclosure_25a {S K : ℕ} (hS : 1 ≤ S)
    (h : (S - 1) * 693147180559945309417232121459 < K * 1098612288668109691395245236922) :
    2 ^ S < 2 * 3 ^ K := by
  have h7 := two_pow_lt_three_pow_of_enclosure_25a h
  have h8 : 2 ^ S = 2 * 2 ^ (S - 1) := by
    obtain ⟨s, rfl⟩ : ∃ s, S = s + 1 := ⟨S - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ']
  omega

private theorem cutDenZ_coprime_three_25a {w : List Circuit} (hK : 0 < circuitOdds w)
    (j : ℕ) : IsCoprime (cutDenZ w) ((3 : ℤ) ^ j) := by
  unfold cutDenZ
  have h23 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  have h3 : IsCoprime ((2 : ℤ) ^ circuitSteps w - 3 ^ circuitOdds w) 3 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
    have e : (2 : ℤ) ^ circuitSteps w - 3 ^ circuitOdds w =
        2 ^ circuitSteps w + 3 * (-(3 ^ k)) := by rw [hk, pow_succ]; ring
    rw [e]
    exact (h23.pow_left (m := circuitSteps w)).add_mul_left_left _
  exact h3.pow_right

private theorem circuitPath_valid_25a {x y : ℕ} {w : List Circuit} (hp : CircuitPath x w y) :
    ValidWord w := by
  induction hp with
  | nil => intro c hc; simp at hc
  | cons hfit _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hmem
    · obtain ⟨_, hr, hf, _, _, _⟩ := hfit; exact ⟨hr, hf⟩
    · exact ih c hmem

private theorem dpath_valid_25a {d x y : ℕ} {w : List Circuit} (hp : DPath d x w y) :
    ValidWord w := by
  induction hp with
  | nil => intro c hc; simp at hc
  | cons hfit _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hmem
    · obtain ⟨_, hr, hf, _, _, _⟩ := hfit; exact ⟨hr, hf⟩
    · exact ih c hmem

private theorem validWord_ne_nil_pos_counts_25a {w : List Circuit} (hv : ValidWord w) (hne : w ≠ []) :
    0 < circuitOdds w ∧ 0 < circuitSteps w := by
  cases w with
  | nil => exact absurd rfl hne
  | cons c rest =>
    obtain ⟨hr, hf⟩ := hv c List.mem_cons_self
    simp only [circuitOdds, circuitSteps, List.map_cons, List.sum_cons]
    omega

private theorem validWord_append_iff_25a {a b : List Circuit} :
    ValidWord (a ++ b) ↔ ValidWord a ∧ ValidWord b := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left b hc),
      fun c hc => h c (List.mem_append_right a hc)⟩
  · rintro ⟨ha, hb⟩ c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact ha c h1
    · exact hb c h2

private theorem circuitOdds_le_circuitSteps_25a (w : List Circuit) :
    circuitOdds w ≤ circuitSteps w := by
  induction w with
  | nil => simp [circuitOdds, circuitSteps]
  | cons c rest ih =>
    simp only [circuitOdds, circuitSteps, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem length_le_circuitOdds_25a {w : List Circuit} (hr : ∀ c ∈ w, 1 ≤ c.rise) :
    w.length ≤ circuitOdds w := by
  induction w with
  | nil => simp [circuitOdds]
  | cons c rest ih =>
    have h1 := hr c List.mem_cons_self
    have h2 := ih (fun c' hc' => hr c' (List.mem_cons_of_mem _ hc'))
    simp only [List.length_cons, circuitOdds, List.map_cons, List.sum_cons] at h2 ⊢
    omega

private theorem dpath_split_append_25a {d x z : ℕ} {a b : List Circuit}
    (hp : DPath d x (a ++ b) z) : ∃ y, DPath d x a y ∧ DPath d y b z := by
  induction a generalizing x with
  | nil => exact ⟨x, .nil x, hp⟩
  | cons c rest ih =>
    cases hp with
    | cons hfit hrest =>
      obtain ⟨y, h1, h2⟩ := ih hrest
      exact ⟨y, .cons hfit h1, h2⟩

private theorem dpath_append_25a {d x y z : ℕ} {a b : List Circuit}
    (h1 : DPath d x a y) (h2 : DPath d y b z) : DPath d x (a ++ b) z := by
  induction h1 with
  | nil => exact h2
  | cons hfit _ ih => exact .cons hfit (ih h2)

private theorem circuitPath_to_dpath_one_25a {x y : ℕ} {w : List Circuit}
    (hp : CircuitPath x w y) : DPath 1 x w y := by
  induction hp with
  | nil n => exact .nil n
  | cons hfit _ ih =>
    obtain ⟨a, hr, hf, hx, hy, hodd⟩ := hfit
    exact .cons ⟨a, hr, hf, hx, hy, hodd⟩ ih

private theorem dpath_cycle_offset_eq_25a {d x : ℕ} {w : List Circuit} (hp : DPath d x w x) :
    cutDenZ w * (x : ℤ) = (d : ℤ) * (circuitOffset w : ℤ) := by
  have h := dpath_cycle_identity hp
  have hd : defectZ w = (circuitOffset w : ℤ) - cutDenZ w :=
    defectZ_eq_circuitOffset_sub_cutDenZ w
  unfold defectZ cutDenZ at *
  linear_combination h + (d : ℤ) * hd

private theorem cutDenZ_append_exact_25a (a b : List Circuit) :
    cutDenZ (a ++ b) =
      (3 : ℤ) ^ circuitOdds b * cutDenZ a + (2 : ℤ) ^ circuitSteps a * cutDenZ b := by
  unfold cutDenZ
  rw [steps_append, odds_append, pow_add, pow_add]
  ring

private theorem circuit_fits_one_eq_25a {c : Circuit} {y : ℕ} (hfit : c.Fits 1 y) :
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

private theorem circuitPath_one_forces_one_one_25a {w : List Circuit} {z : ℕ}
    (hp : CircuitPath 1 w z) : z = 1 ∧ ∀ c ∈ w, c = ⟨1, 1⟩ := by
  induction w with
  | nil =>
    cases hp
    exact ⟨rfl, fun _ h => by simp at h⟩
  | cons c rest ih =>
    cases hp with
    | cons hfit hrest =>
      obtain ⟨rfl, rfl⟩ := circuit_fits_one_eq_25a hfit
      obtain ⟨hz, hall⟩ := ih hrest
      refine ⟨hz, fun c' hc' => ?_⟩
      rcases List.mem_cons.mp hc' with rfl | hmem
      · rfl
      · exact hall c' hmem

private theorem circuitPath_x_ne_one_of_non_one_one_25a {x : ℕ} {w : List Circuit}
    (hp : CircuitPath x w x) (hex : ∃ c ∈ w, c ≠ ⟨1, 1⟩) : x ≠ 1 := by
  rintro rfl
  obtain ⟨c, hc, hne⟩ := hex
  exact hne ((circuitPath_one_forces_one_one_25a hp).2 c hc)

private theorem discrepancy_term_le_25a {K S B sp kp kx : ℕ} (hK : 0 < K)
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

private theorem geomPow_pos_25a {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    ∀ {m : ℕ}, 1 ≤ m → 0 < geomPow a b m
  | 0, h => by omega
  | 1, _ => by simp [geomPow]
  | m + 2, _ => by
    rw [geomPow]
    have h1 : 0 < b ^ (m + 1) := by positivity
    have h2 : 0 < geomPow a b (m + 1) := geomPow_pos_25a ha hb (by omega)
    nlinarith

private theorem geomPow_nonneg_25a {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ m : ℕ, 0 ≤ geomPow a b m
  | 0 => by simp [geomPow]
  | m + 1 => by
    simp only [geomPow]
    have h1 : 0 ≤ b ^ m := pow_nonneg hb m
    have h2 : 0 ≤ geomPow a b m := geomPow_nonneg_25a ha hb m
    nlinarith

private theorem dfits_mk25a {d : ℕ} {c : Circuit} {x : ℕ} (y a : ℕ) (hr : 0 < c.rise)
    (hf : 0 < c.fall) (hx : x + d = 2 ^ c.rise * a) (hy : 2 ^ c.fall * y + d = 3 ^ c.rise * a)
    (hodd : y % 2 = 1) : DFits d c x y := ⟨a, hr, hf, hx, hy, hodd⟩

end Helpers25a

/-! ## Section 1 (Pillar 1): Universal Reduced-Subword Cancellation Theorem -/

section Pillar1ReducedSubword

/-- The universal reduced-subword determinant residue
`R(D₀, C₀; w) = D₀ * circuitOffset w - C₀ * cutDenZ w`, valid for ANY integers `(D₀, C₀)`
representing the reduced ratio of an arbitrary (periodic OR completely aperiodic) subword `T`. -/
def reducedResidue (D₀ C₀ : ℤ) (w : List Circuit) : ℤ :=
  D₀ * (circuitOffset w : ℤ) - C₀ * cutDenZ w

/-- **Exact Universal Subword Identity (Suffix Form, ZERO Periodicity / Christoffel / Convergent!):**
For EVERY `T, X' : List Circuit`:
`periodicResidue T (X' ++ T) = 3^(circuitOdds T) * periodicResidue T X'`. -/
theorem subword_exact_elim (T X' : List Circuit) :
    periodicResidue T (X' ++ T) = (3 : ℤ) ^ circuitOdds T * periodicResidue T X' := by
  unfold periodicResidue
  rw [circuitOffset_append, cutDenZ_append_exact_25a]
  push_cast
  ring

/-- **Exact Universal Subword Identity (Prefix Form):**
For EVERY `T, X' : List Circuit`:
`periodicResidue T (T ++ X') = 2^(circuitSteps T) * periodicResidue T X'`. -/
theorem subword_exact_elim_prefix (T X' : List Circuit) :
    periodicResidue T (T ++ X') = (2 : ℤ) ^ circuitSteps T * periodicResidue T X' := by
  unfold periodicResidue
  rw [circuitOffset_append, cutDenZ_append_exact_25a]
  push_cast
  ring

/-- **Pillar 1 Flagship — Exact Reduced-Subword Cancellation Identity (Suffix Form, ZERO `gcd(g, D(w))` Loss!):**
For ANY circuit word `T` (periodic OR completely aperiodic!) and ANY common factor `g` with
`cutDenZ T = g * D₀` and `(circuitOffset T : ℤ) = g * C₀`:
`reducedResidue D₀ C₀ (X' ++ T) = 3^(circuitOdds T) * reducedResidue D₀ C₀ X'`. -/
theorem reduced_subword_exact_elim {T : List Circuit} {g D₀ C₀ : ℤ}
    (hD : cutDenZ T = g * D₀) (hC : (circuitOffset T : ℤ) = g * C₀) (X' : List Circuit) :
    reducedResidue D₀ C₀ (X' ++ T) = (3 : ℤ) ^ circuitOdds T * reducedResidue D₀ C₀ X' := by
  unfold reducedResidue
  rw [circuitOffset_append, cutDenZ_append_exact_25a]
  push_cast
  rw [hD, hC]
  ring

/-- **Pillar 1 Companion — Exact Reduced-Subword Cancellation Identity (Prefix Form):**
Under `cutDenZ T = g * D₀` and `(circuitOffset T : ℤ) = g * C₀`:
`reducedResidue D₀ C₀ (T ++ X') = 2^(circuitSteps T) * reducedResidue D₀ C₀ X'`. -/
theorem reduced_subword_exact_elim_prefix {T : List Circuit} {g D₀ C₀ : ℤ}
    (hD : cutDenZ T = g * D₀) (hC : (circuitOffset T : ℤ) = g * C₀) (X' : List Circuit) :
    reducedResidue D₀ C₀ (T ++ X') = (2 : ℤ) ^ circuitSteps T * reducedResidue D₀ C₀ X' := by
  unfold reducedResidue
  rw [circuitOffset_append, cutDenZ_append_exact_25a]
  push_cast
  rw [hD, hC]
  ring

/-- Canonical `gcd(|D(T)|, C(T))` factorization for ANY circuit word `T` with
`cutDenZ T ≠ 0 ∨ circuitOffset T ≠ 0`, yielding the sharpest coprime reduced pair `(D₀, C₀)`. -/
theorem reduced_subword_gcd_exists (T : List Circuit)
    (hne : cutDenZ T ≠ 0 ∨ circuitOffset T ≠ 0) :
    let g : ℤ := (Nat.gcd (cutDenZ T).natAbs (circuitOffset T) : ℤ)
    ∃ D₀ C₀ : ℤ, 0 < g ∧ cutDenZ T = g * D₀ ∧ (circuitOffset T : ℤ) = g * C₀ ∧
      Nat.Coprime D₀.natAbs C₀.natAbs := by
  intro g
  set gn : ℕ := Nat.gcd (cutDenZ T).natAbs (circuitOffset T)
  have hgn_pos : 0 < gn := by
    rcases hne with hD | hC
    · exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hD)
    · exact Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hC)
  have hdvdD : (gn : ℤ) ∣ cutDenZ T :=
    Int.natCast_dvd.mpr (Nat.gcd_dvd_left (cutDenZ T).natAbs (circuitOffset T))
  have hdvdC : (gn : ℤ) ∣ (circuitOffset T : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right (cutDenZ T).natAbs (circuitOffset T))
  rcases hdvdD with ⟨D₀, hD₀⟩
  rcases hdvdC with ⟨C₀, hC₀⟩
  have hDabs : D₀.natAbs = (cutDenZ T).natAbs / gn := by
    have h1 : (cutDenZ T).natAbs = gn * D₀.natAbs := by
      simpa [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hD₀
    rw [h1, Nat.mul_div_cancel_left _ hgn_pos]
  have hCabs : C₀.natAbs = circuitOffset T / gn := by
    have h1 : circuitOffset T = gn * C₀.natAbs := by
      simpa [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hC₀
    rw [h1, Nat.mul_div_cancel_left _ hgn_pos]
  refine ⟨D₀, C₀, by dsimp only [g]; exact_mod_cast hgn_pos, hD₀, hC₀, ?_⟩
  rw [hDabs, hCabs]
  exact Nat.coprime_div_gcd_div_gcd hgn_pos

/-- Wave 24D's periodic power `p^L` is a direct special case of `reduced_subword_exact_elim`
with `g = geomPow (2^S(p)) (3^K(p)) L`, `D₀ = cutDenZ p`, `C₀ = circuitOffset p`. -/
theorem wordPow_reduced_factor (p : List Circuit) (L : ℕ) :
    cutDenZ (wordPow p L) =
      geomPow ((2 : ℤ) ^ circuitSteps p) ((3 : ℤ) ^ circuitOdds p) L * cutDenZ p ∧
    (circuitOffset (wordPow p L) : ℤ) =
      geomPow ((2 : ℤ) ^ circuitSteps p) ((3 : ℤ) ^ circuitOdds p) L * (circuitOffset p : ℤ) := by
  refine ⟨?_, ?_⟩
  · rw [cutDenZ_wordPow]; ring
  · rw [circuitOffset_wordPow]; ring

/-- **Exact Closed-Cycle Reduced-Subword Equation (ALL `d ≥ 1`, ALL Signatures, ANY Subword `T`!):**
On ANY closed `DPath d x (X' ++ T) x` with `cutDenZ T = g * D₀` and `circuitOffset T = g * C₀`:
`cutDenZ (X' ++ T) * (D₀ * x - d * C₀) = d * 3^(circuitOdds T) * reducedResidue D₀ C₀ X'`. -/
theorem reduced_subword_cycle_equation {d x : ℕ} {T X' : List Circuit} {g D₀ C₀ : ℤ}
    (hD : cutDenZ T = g * D₀) (hC : (circuitOffset T : ℤ) = g * C₀)
    (hp : DPath d x (X' ++ T) x) :
    cutDenZ (X' ++ T) * (D₀ * (x : ℤ) - (d : ℤ) * C₀) =
      (d : ℤ) * (3 : ℤ) ^ circuitOdds T * reducedResidue D₀ C₀ X' := by
  have heq := dpath_cycle_offset_eq_25a hp
  have helim := reduced_subword_exact_elim hD hC X'
  unfold reducedResidue at helim ⊢
  linear_combination D₀ * heq + (d : ℤ) * helim

/-- **Universal Reduced-Subword Divisibility Theorem (Arbitrary Rotation `A ++ T ++ B`!):**
On ANY `DPath d x (A ++ T ++ B) x` with `A ++ T ++ B ≠ []` and `cutDenZ T = g * D₀`,
`circuitOffset T = g * C₀`:
`cutDenZ (A ++ T ++ B) ∣ d * reducedResidue D₀ C₀ (B ++ A)`. -/
theorem reduced_subword_cycle_dvd {d x : ℕ} {T A B : List Circuit} {g D₀ C₀ : ℤ}
    (hD : cutDenZ T = g * D₀) (hC : (circuitOffset T : ℤ) = g * C₀)
    (hp : DPath d x (A ++ T ++ B) x) (hne : A ++ T ++ B ≠ []) :
    cutDenZ (A ++ T ++ B) ∣ (d : ℤ) * reducedResidue D₀ C₀ (B ++ A) := by
  obtain ⟨y, h1, h2⟩ := dpath_split_append_25a hp
  have hrot : DPath d y ((B ++ A) ++ T) y := by
    have h := dpath_append_25a h2 h1
    rwa [← List.append_assoc] at h
  have heq := reduced_subword_cycle_equation hD hC hrot
  have hKeq : circuitOdds ((B ++ A) ++ T) = circuitOdds (A ++ T ++ B) := by
    simp only [odds_append]; omega
  have hSeq : circuitSteps ((B ++ A) ++ T) = circuitSteps (A ++ T ++ B) := by
    simp only [steps_append]; omega
  have hDeq : cutDenZ ((B ++ A) ++ T) = cutDenZ (A ++ T ++ B) := by
    unfold cutDenZ; rw [hKeq, hSeq]
  have hval := dpath_valid_25a hp
  obtain ⟨hKpos, -⟩ := validWord_ne_nil_pos_counts_25a hval hne
  have hcop : IsCoprime (cutDenZ (A ++ T ++ B)) ((3 : ℤ) ^ circuitOdds T) :=
    cutDenZ_coprime_three_25a hKpos (circuitOdds T)
  have hdvd : cutDenZ (A ++ T ++ B) ∣
      (3 : ℤ) ^ circuitOdds T * ((d : ℤ) * reducedResidue D₀ C₀ (B ++ A)) := by
    refine ⟨D₀ * (y : ℤ) - (d : ℤ) * C₀, ?_⟩
    rw [← hDeq]
    linear_combination -heq
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- **Universal Non-Vanishing of `reducedResidue D₀ C₀ X'` (`3` Regimes):**
1. **Expanding (`D₀ < 0 < C₀`):** `reducedResidue D₀ C₀ X' ≠ 0` on EVERY `DPath d x (X' ++ T) x`
   (`0 < d`) with **ZERO `x_min` floor** (genuinely breaks `3n + 1` vs `3n - 1` sign symmetry!).
2. **Strictly Contracting (`0 < D₀`, `C₀ < D₀`):** `reducedResidue D₀ C₀ X' ≠ 0` on EVERY
   `CircuitPath x (X' ++ T) x` with **ZERO `x_min` floor** (even `x = 1` excluded!).
3. **General Contracting (`0 < D₀`, `C₀ < 6174023680 * D₀`):** `reducedResidue D₀ C₀ X' ≠ 0` on
   EVERY nontrivial `CircuitPath x (X' ++ T) x` (`x ≠ 1`) via Wave 17D's valley floor. -/
theorem reduced_subword_residue_ne_zero :
    (∀ {d x : ℕ} {T X' : List Circuit} {g D₀ C₀ : ℤ},
      0 < d → cutDenZ T = g * D₀ → (circuitOffset T : ℤ) = g * C₀ →
      DPath d x (X' ++ T) x → X' ++ T ≠ [] →
      D₀ < 0 → 0 < C₀ →
      reducedResidue D₀ C₀ X' ≠ 0) ∧
    (∀ {x : ℕ} {T X' : List Circuit} {g D₀ C₀ : ℤ},
      cutDenZ T = g * D₀ → (circuitOffset T : ℤ) = g * C₀ →
      CircuitPath x (X' ++ T) x → X' ++ T ≠ [] →
      0 < D₀ → C₀ < D₀ →
      reducedResidue D₀ C₀ X' ≠ 0) ∧
    (∀ {x : ℕ} {T X' : List Circuit} {g D₀ C₀ : ℤ},
      cutDenZ T = g * D₀ → (circuitOffset T : ℤ) = g * C₀ →
      CircuitPath x (X' ++ T) x → X' ++ T ≠ [] → x ≠ 1 →
      0 < D₀ → C₀ < 6174023680 * D₀ →
      reducedResidue D₀ C₀ X' ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d x T X' g D₀ C₀ hd hD hC hp hne hDneg hCpos hzero
    have heq := reduced_subword_cycle_equation hD hC hp
    rw [hzero, mul_zero] at heq
    have hlt := dpath_sign hd hp hne
    have hDw : 0 < cutDenZ (X' ++ T) := by
      unfold cutDenZ
      have : (3 : ℤ) ^ circuitOdds (X' ++ T) < (2 : ℤ) ^ circuitSteps (X' ++ T) := by
        exact_mod_cast hlt
      linarith
    have hfac : D₀ * (x : ℤ) - (d : ℤ) * C₀ = 0 := (mul_eq_zero.mp heq).resolve_left hDw.ne'
    have h1 : D₀ * (x : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hDneg.le (Int.natCast_nonneg x)
    have h2 : (0 : ℤ) < (d : ℤ) * C₀ := by positivity
    linarith
  · intro x T X' g D₀ C₀ hD hC hp hne hDpos hltC hzero
    have heq := reduced_subword_cycle_equation hD hC (circuitPath_to_dpath_one_25a hp)
    rw [hzero, mul_zero] at heq
    have hlt := closed_path_sign hp hne
    have hDw : 0 < cutDenZ (X' ++ T) := by
      unfold cutDenZ
      have : (3 : ℤ) ^ circuitOdds (X' ++ T) < (2 : ℤ) ^ circuitSteps (X' ++ T) := by
        exact_mod_cast hlt
      linarith
    have hfac : D₀ * (x : ℤ) - (1 : ℤ) * C₀ = 0 := (mul_eq_zero.mp heq).resolve_left hDw.ne'
    have hx_pos : 0 < x := by
      cases hw : X' ++ T with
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
    have hx1 : (1 : ℤ) ≤ x := by exact_mod_cast hx_pos
    nlinarith
  · intro x T X' g D₀ C₀ hD hC hp hne nx hDpos hltC hzero
    have heq := reduced_subword_cycle_equation hD hC (circuitPath_to_dpath_one_25a hp)
    rw [hzero, mul_zero] at heq
    have hlt := closed_path_sign hp hne
    have hDw : 0 < cutDenZ (X' ++ T) := by
      unfold cutDenZ
      have : (3 : ℤ) ^ circuitOdds (X' ++ T) < (2 : ℤ) ^ circuitSteps (X' ++ T) := by
        exact_mod_cast hlt
      linarith
    have hfac : D₀ * (x : ℤ) - (1 : ℤ) * C₀ = 0 := (mul_eq_zero.mp heq).resolve_left hDw.ne'
    have hx_mem : x ∈ circuitValleys x (X' ++ T) := by
      cases hw : X' ++ T with
      | nil => exact absurd hw hne
      | cons c rest => simp [circuitValleys]
    have hx_ge : 6174023680 ≤ x := universal_min_valley_ge_6174023680 hp hne nx x hx_mem
    have hx_geZ : (6174023680 : ℤ) ≤ x := by exact_mod_cast hx_ge
    nlinarith

/-- **Bounded-Discrepancy `|reducedResidue D₀ C₀ X'|` Bound (ZERO `FlatWord`, ALL Signatures!):** -/
theorem reducedResidue_bounded_disc_bound (D₀ C₀ : ℤ) {K S B : ℕ} {X' : List Circuit}
    (hK : 0 < K) (hup : 2 ^ S ≤ 2 * 3 ^ K) (hle : circuitOdds X' ≤ K)
    (hr : ∀ c ∈ X', 1 ≤ c.rise) (hdisc : PrefixDiscrepancyLe24 K S B X') :
    |reducedResidue D₀ C₀ X'| ≤
      (|D₀| * (circuitOdds X' : ℤ) + |C₀|) * (2 : ℤ) ^ (B + 1) * (3 : ℤ) ^ circuitOdds X' := by
  have hoff := nonflat_bounded_disc_circuitOffset_le hK hup hle hdisc
  have hlen := length_le_circuitOdds_25a hr
  have hoff' : circuitOffset X' ≤ circuitOdds X' * 2 ^ (B + 1) * 3 ^ circuitOdds X' :=
    le_trans hoff (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlen))
  have hoffZ : (circuitOffset X' : ℤ) ≤
      (circuitOdds X' : ℤ) * (2 : ℤ) ^ (B + 1) * (3 : ℤ) ^ circuitOdds X' := by
    exact_mod_cast hoff'
  have h2S : 2 ^ circuitSteps X' ≤ 2 ^ (B + 1) * 3 ^ circuitOdds X' := by
    have h := discrepancy_term_le_25a hK hup le_rfl hle (hdisc X' [] (List.append_nil X').symm)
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
  have htri : |reducedResidue D₀ C₀ X'| ≤
      |D₀| * (circuitOffset X' : ℤ) + |C₀| * |cutDenZ X'| := by
    unfold reducedResidue
    calc |D₀ * (circuitOffset X' : ℤ) - C₀ * cutDenZ X'|
        ≤ |D₀ * (circuitOffset X' : ℤ)| + |C₀ * cutDenZ X'| := abs_sub _ _
      _ = |D₀| * |(circuitOffset X' : ℤ)| + |C₀| * |cutDenZ X'| := by rw [abs_mul, abs_mul]
      _ = |D₀| * (circuitOffset X' : ℤ) + |C₀| * |cutDenZ X'| := by
          rw [abs_of_nonneg (Int.natCast_nonneg _)]
  have h1 := mul_le_mul_of_nonneg_left hoffZ (abs_nonneg D₀)
  have h2 := mul_le_mul_of_nonneg_left hDX (abs_nonneg C₀)
  nlinarith

/-- **Unrestricted `|reducedResidue D₀ C₀ X'|` Bound (ZERO Flatness, ZERO Discrepancy Cap!):** -/
theorem reducedResidue_unrestricted_bound (D₀ C₀ : ℤ) {X' : List Circuit}
    (hf : ∀ c ∈ X', 1 ≤ c.fall) :
    2 * |reducedResidue D₀ C₀ X'| ≤
      (|D₀| + 2 * |C₀|) *
        (2 : ℤ) ^ (circuitSteps X' - circuitOdds X') * (3 : ℤ) ^ circuitOdds X' := by
  have hoffZ : 2 * (circuitOffset X' : ℤ) ≤
      (2 : ℤ) ^ (circuitSteps X' - circuitOdds X') * (3 : ℤ) ^ circuitOdds X' := by
    exact_mod_cast nonflat_unrestricted_circuitOffset_bound hf
  have hKS : circuitOdds X' ≤ circuitSteps X' := circuitOdds_le_circuitSteps_25a X'
  have h2S : (2 : ℤ) ^ circuitSteps X' ≤
      (2 : ℤ) ^ (circuitSteps X' - circuitOdds X') * (3 : ℤ) ^ circuitOdds X' := by
    have hsplit : (2 : ℤ) ^ circuitSteps X' =
        (2 : ℤ) ^ (circuitSteps X' - circuitOdds X') * (2 : ℤ) ^ circuitOdds X' := by
      rw [← pow_add, Nat.sub_add_cancel hKS]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
  have h3K : (3 : ℤ) ^ circuitOdds X' ≤
      (2 : ℤ) ^ (circuitSteps X' - circuitOdds X') * (3 : ℤ) ^ circuitOdds X' :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hDX : |cutDenZ X'| ≤
      (2 : ℤ) ^ (circuitSteps X' - circuitOdds X') * (3 : ℤ) ^ circuitOdds X' := by
    unfold cutDenZ
    rw [abs_le]
    have h02 : (0 : ℤ) ≤ (2 : ℤ) ^ circuitSteps X' := by positivity
    have h03 : (0 : ℤ) ≤ (3 : ℤ) ^ circuitOdds X' := by positivity
    constructor <;> linarith
  have htri : |reducedResidue D₀ C₀ X'| ≤
      |D₀| * (circuitOffset X' : ℤ) + |C₀| * |cutDenZ X'| := by
    unfold reducedResidue
    calc |D₀ * (circuitOffset X' : ℤ) - C₀ * cutDenZ X'|
        ≤ |D₀ * (circuitOffset X' : ℤ)| + |C₀ * cutDenZ X'| := abs_sub _ _
      _ = |D₀| * |(circuitOffset X' : ℤ)| + |C₀| * |cutDenZ X'| := by rw [abs_mul, abs_mul]
      _ = |D₀| * (circuitOffset X' : ℤ) + |C₀| * |cutDenZ X'| := by
          rw [abs_of_nonneg (Int.natCast_nonneg _)]
  have h1 := mul_le_mul_of_nonneg_left hoffZ (abs_nonneg D₀)
  have h2 := mul_le_mul_of_nonneg_left hDX (abs_nonneg C₀)
  linarith

private theorem rotated_reduced_residue_ne_zero {x y : ℕ} {T A B : List Circuit} {g D₀ C₀ : ℤ}
    (hD : cutDenZ T = g * D₀) (hC : (circuitOffset T : ℤ) = g * C₀)
    (hp : CircuitPath x (A ++ T ++ B) x)
    (h2 : CircuitPath y B x)
    (hrot : CircuitPath y ((B ++ A) ++ T) y)
    (hne : A ++ T ++ B ≠ [])
    (hnonvan :
      (D₀ < 0 ∧ 0 < C₀) ∨
      (0 < D₀ ∧ C₀ < D₀) ∨
      (x ≠ 1 ∧ 0 < D₀ ∧ C₀ < 6174023680 * D₀)) :
    reducedResidue D₀ C₀ (B ++ A) ≠ 0 := by
  have hne_rot : (B ++ A) ++ T ≠ [] := by
    intro hnil
    have h0 : circuitOdds (A ++ T ++ B) = 0 := by
      have heq : circuitOdds (A ++ T ++ B) = circuitOdds ((B ++ A) ++ T) := by
        simp only [odds_append]; omega
      rw [heq, hnil]; rfl
    have hpos := (validWord_ne_nil_pos_counts_25a (circuitPath_valid_25a hp) hne).1
    omega
  rcases hnonvan with ⟨hDneg, hCpos⟩ | ⟨hDpos, hlt⟩ | ⟨nx, hDpos, hlt⟩
  · exact reduced_subword_residue_ne_zero.1 one_pos hD hC
      (circuitPath_to_dpath_one_25a hrot) hne_rot hDneg hCpos
  · exact reduced_subword_residue_ne_zero.2.1 hD hC hrot hne_rot hDpos hlt
  · have ny : y ≠ 1 := by
      rintro rfl
      exact nx (circuitPath_one_forces_one_one_25a h2).1
    exact reduced_subword_residue_ne_zero.2.2 hD hC hrot hne_rot ny hDpos hlt

/-- **Pillar 1 Master Bounded-Discrepancy Exclusion (ANY Subword `T`, Periodic OR Aperiodic, ANY Signature!):**
If `cutDenZ T = g * D₀`, `circuitOffset T = g * C₀`, `3^K ≤ G * |cutDenZ w|`, `2^S ≤ 2 * 3^K`,
`PrefixDiscrepancyLe24 K S Bdisc (B_suf ++ A)`, non-vanishing holds, and
`G * (|D₀| * K + |C₀|) * 2^(Bdisc + 1) < 3^(circuitOdds T)`,
then `¬ CircuitPath x (A ++ T ++ B_suf) x`. -/
theorem universal_reduced_subword_bounded_disc_no_cycle
    {T A B_suf : List Circuit} {Bdisc x : ℕ} {g D₀ C₀ G : ℤ}
    (hG : 0 < G)
    (hD : cutDenZ T = g * D₀) (hC : (circuitOffset T : ℤ) = g * C₀)
    (hne : A ++ T ++ B_suf ≠ [])
    (hup : 2 ^ circuitSteps (A ++ T ++ B_suf) ≤ 2 * 3 ^ circuitOdds (A ++ T ++ B_suf))
    (hgap : (3 : ℤ) ^ circuitOdds (A ++ T ++ B_suf) ≤ G * |cutDenZ (A ++ T ++ B_suf)|)
    (hdisc : PrefixDiscrepancyLe24 (circuitOdds (A ++ T ++ B_suf))
      (circuitSteps (A ++ T ++ B_suf)) Bdisc (B_suf ++ A))
    (hnonvan :
      (D₀ < 0 ∧ 0 < C₀) ∨
      (0 < D₀ ∧ C₀ < D₀) ∨
      (x ≠ 1 ∧ 0 < D₀ ∧ C₀ < 6174023680 * D₀))
    (hthresh :
      G * (|D₀| * (circuitOdds (A ++ T ++ B_suf) : ℤ) + |C₀|) *
        (2 : ℤ) ^ (Bdisc + 1) < (3 : ℤ) ^ circuitOdds T) :
    ¬ CircuitPath x (A ++ T ++ B_suf) x := by
  intro hp
  set w := A ++ T ++ B_suf
  set X' := B_suf ++ A
  obtain ⟨y, h1, h2⟩ := Collatz.Wave15D.circuitPath_split_append hp
  have hrot : CircuitPath y (X' ++ T) y := by
    have h := Collatz.Wave15D.circuitPath_rotate h1 h2
    rwa [← List.append_assoc] at h
  have hRne := rotated_reduced_residue_ne_zero hD hC hp h2 hrot hne hnonvan
  have hdvd : cutDenZ w ∣ reducedResidue D₀ C₀ X' := by
    simpa only [Nat.cast_one, one_mul] using
      reduced_subword_cycle_dvd hD hC (circuitPath_to_dpath_one_25a hp) hne
  have hlt_sign := closed_path_sign hp hne
  have hDw_pos : 0 < cutDenZ w := by
    unfold cutDenZ
    have : (3 : ℤ) ^ circuitOdds w < (2 : ℤ) ^ circuitSteps w := by exact_mod_cast hlt_sign
    linarith
  have hDw_le_R : cutDenZ w ≤ |reducedResidue D₀ C₀ X'| := by
    rcases hdvd with ⟨q, hq⟩
    have hqne : q ≠ 0 := by rintro rfl; simp at hq; exact hRne hq
    have hq1 : 1 ≤ |q| := Int.one_le_abs hqne
    have habs : |reducedResidue D₀ C₀ X'| = cutDenZ w * |q| := by
      rw [hq, abs_mul, abs_of_pos hDw_pos]
    nlinarith
  have hKpos : 0 < circuitOdds w :=
    (validWord_ne_nil_pos_counts_25a (circuitPath_valid_25a hp) hne).1
  have hKeq : circuitOdds w = circuitOdds X' + circuitOdds T := by
    simp only [w, X', odds_append]; omega
  have hrX' : ∀ c ∈ X', 1 ≤ c.rise := by
    have hv := circuitPath_valid_25a hrot
    intro c hc
    exact (hv c (List.mem_append_left _ hc)).1
  have hRbd := reducedResidue_bounded_disc_bound D₀ C₀ hKpos hup (by omega) hrX' hdisc
  have hRbdK : |reducedResidue D₀ C₀ X'| ≤
      (|D₀| * (circuitOdds w : ℤ) + |C₀|) *
        (2 : ℤ) ^ (Bdisc + 1) * (3 : ℤ) ^ circuitOdds X' := by
    have hKX_le : (circuitOdds X' : ℤ) ≤ (circuitOdds w : ℤ) := by
      exact_mod_cast (by omega : circuitOdds X' ≤ circuitOdds w)
    have h1 := mul_le_mul_of_nonneg_left hKX_le (abs_nonneg D₀)
    have h2 : |D₀| * (circuitOdds X' : ℤ) + |C₀| ≤ |D₀| * (circuitOdds w : ℤ) + |C₀| := by linarith
    have h3 : (0 : ℤ) ≤ (2 : ℤ) ^ (Bdisc + 1) * (3 : ℤ) ^ circuitOdds X' := by positivity
    calc |reducedResidue D₀ C₀ X'|
        ≤ (|D₀| * (circuitOdds X' : ℤ) + |C₀|) *
            ((2 : ℤ) ^ (Bdisc + 1) * (3 : ℤ) ^ circuitOdds X') := by linarith
      _ ≤ (|D₀| * (circuitOdds w : ℤ) + |C₀|) *
            ((2 : ℤ) ^ (Bdisc + 1) * (3 : ℤ) ^ circuitOdds X') :=
          mul_le_mul_of_nonneg_right h2 h3
      _ = _ := by ring
  have hgap' : (3 : ℤ) ^ circuitOdds w ≤ G * cutDenZ w := by
    rwa [abs_of_pos hDw_pos] at hgap
  have hchain : (3 : ℤ) ^ circuitOdds T * (3 : ℤ) ^ circuitOdds w ≤
      G * (|D₀| * (circuitOdds w : ℤ) + |C₀|) *
        (2 : ℤ) ^ (Bdisc + 1) * (3 : ℤ) ^ circuitOdds w := by
    calc (3 : ℤ) ^ circuitOdds T * (3 : ℤ) ^ circuitOdds w
        ≤ (3 : ℤ) ^ circuitOdds T * (G * cutDenZ w) :=
          mul_le_mul_of_nonneg_left hgap' (by positivity)
      _ ≤ (3 : ℤ) ^ circuitOdds T * (G * |reducedResidue D₀ C₀ X'|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDw_le_R hG.le) (by positivity)
      _ ≤ (3 : ℤ) ^ circuitOdds T *
            (G * ((|D₀| * (circuitOdds w : ℤ) + |C₀|) *
              (2 : ℤ) ^ (Bdisc + 1) * (3 : ℤ) ^ circuitOdds X')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRbdK hG.le) (by positivity)
      _ = G * (|D₀| * (circuitOdds w : ℤ) + |C₀|) *
            (2 : ℤ) ^ (Bdisc + 1) * ((3 : ℤ) ^ circuitOdds X' * (3 : ℤ) ^ circuitOdds T) := by
          ring
      _ = G * (|D₀| * (circuitOdds w : ℤ) + |C₀|) *
            (2 : ℤ) ^ (Bdisc + 1) * (3 : ℤ) ^ circuitOdds w := by
          rw [← pow_add, ← hKeq]
  have h3pos : (0 : ℤ) < (3 : ℤ) ^ circuitOdds w := by positivity
  have hle := le_of_mul_le_mul_right hchain h3pos
  linarith

/-- All-`K` (`G = K^9 + 1`, `K ≥ 2`) instantiation of `universal_reduced_subword_bounded_disc_no_cycle`. -/
theorem universal_reduced_subword_bounded_disc_no_cycle_allK
    {T A B_suf : List Circuit} {Bdisc x : ℕ} {g D₀ C₀ : ℤ}
    (hD : cutDenZ T = g * D₀) (hC : (circuitOffset T : ℤ) = g * C₀)
    (hne : A ++ T ++ B_suf ≠ [])
    (hK2 : 2 ≤ circuitOdds (A ++ T ++ B_suf))
    (hup : 2 ^ circuitSteps (A ++ T ++ B_suf) ≤ 2 * 3 ^ circuitOdds (A ++ T ++ B_suf))
    (hdisc : PrefixDiscrepancyLe24 (circuitOdds (A ++ T ++ B_suf))
      (circuitSteps (A ++ T ++ B_suf)) Bdisc (B_suf ++ A))
    (hnonvan :
      (D₀ < 0 ∧ 0 < C₀) ∨
      (0 < D₀ ∧ C₀ < D₀) ∨
      (x ≠ 1 ∧ 0 < D₀ ∧ C₀ < 6174023680 * D₀))
    (hthresh :
      ((circuitOdds (A ++ T ++ B_suf) : ℤ) ^ 9 + 1) *
        (|D₀| * (circuitOdds (A ++ T ++ B_suf) : ℤ) + |C₀|) *
        (2 : ℤ) ^ (Bdisc + 1) < (3 : ℤ) ^ circuitOdds T) :
    ¬ CircuitPath x (A ++ T ++ B_suf) x := by
  intro hp
  have hS1 : 1 ≤ circuitSteps (A ++ T ++ B_suf) :=
    (validWord_ne_nil_pos_counts_25a (circuitPath_valid_25a hp) hne).2
  exact universal_reduced_subword_bounded_disc_no_cycle (by positivity) hD hC hne hup
    (two_sided_gap_bound hS1 hK2) hdisc hnonvan hthresh hp

/-- T13 window (`G = 82 K + 1`, `1 ≤ K ≤ 10^105`) instantiation of
`universal_reduced_subword_bounded_disc_no_cycle`. -/
theorem universal_reduced_subword_bounded_disc_no_cycle_t13
    {T A B_suf : List Circuit} {Bdisc x : ℕ} {g D₀ C₀ : ℤ}
    (hD : cutDenZ T = g * D₀) (hC : (circuitOffset T : ℤ) = g * C₀)
    (hne : A ++ T ++ B_suf ≠ [])
    (hKmax : circuitOdds (A ++ T ++ B_suf) ≤ 10 ^ 105)
    (hup : 2 ^ circuitSteps (A ++ T ++ B_suf) ≤ 2 * 3 ^ circuitOdds (A ++ T ++ B_suf))
    (hdisc : PrefixDiscrepancyLe24 (circuitOdds (A ++ T ++ B_suf))
      (circuitSteps (A ++ T ++ B_suf)) Bdisc (B_suf ++ A))
    (hnonvan :
      (D₀ < 0 ∧ 0 < C₀) ∨
      (0 < D₀ ∧ C₀ < D₀) ∨
      (x ≠ 1 ∧ 0 < D₀ ∧ C₀ < 6174023680 * D₀))
    (hthresh :
      (82 * (circuitOdds (A ++ T ++ B_suf) : ℤ) + 1) *
        (|D₀| * (circuitOdds (A ++ T ++ B_suf) : ℤ) + |C₀|) *
        (2 : ℤ) ^ (Bdisc + 1) < (3 : ℤ) ^ circuitOdds T) :
    ¬ CircuitPath x (A ++ T ++ B_suf) x := by
  intro hp
  obtain ⟨hK1, hS1⟩ := validWord_ne_nil_pos_counts_25a (circuitPath_valid_25a hp) hne
  exact universal_reduced_subword_bounded_disc_no_cycle (by positivity) hD hC hne hup
    (two_sided_gap_bound_t13 hS1 hK1 hKmax) hdisc hnonvan hthresh hp

/-- **Pillar 1 Master Unrestricted Exclusion (ANY Subword `T`, ZERO Discrepancy Cap, ANY Signature!):**
If `cutDenZ T = g * D₀`, `circuitOffset T = g * C₀`, `3^K ≤ G * |cutDenZ w|`, non-vanishing holds,
and `G * (|D₀| + 2 * |C₀|) * 2^(S(w) - K(w)) < 2 * 2^(S(T) - K(T)) * 3^(K(T))`,
then `¬ CircuitPath x (A ++ T ++ B_suf) x`. -/
theorem universal_reduced_subword_unrestricted_no_cycle
    {T A B_suf : List Circuit} {x : ℕ} {g D₀ C₀ G : ℤ}
    (hG : 0 < G)
    (hD : cutDenZ T = g * D₀) (hC : (circuitOffset T : ℤ) = g * C₀)
    (hne : A ++ T ++ B_suf ≠ [])
    (hgap : (3 : ℤ) ^ circuitOdds (A ++ T ++ B_suf) ≤ G * |cutDenZ (A ++ T ++ B_suf)|)
    (hnonvan :
      (D₀ < 0 ∧ 0 < C₀) ∨
      (0 < D₀ ∧ C₀ < D₀) ∨
      (x ≠ 1 ∧ 0 < D₀ ∧ C₀ < 6174023680 * D₀))
    (hthresh :
      G * (|D₀| + 2 * |C₀|) *
        (2 : ℤ) ^ (circuitSteps (A ++ T ++ B_suf) - circuitOdds (A ++ T ++ B_suf)) <
      2 * (2 : ℤ) ^ (circuitSteps T - circuitOdds T) * (3 : ℤ) ^ circuitOdds T) :
    ¬ CircuitPath x (A ++ T ++ B_suf) x := by
  intro hp
  set w := A ++ T ++ B_suf
  set X' := B_suf ++ A
  obtain ⟨y, h1, h2⟩ := Collatz.Wave15D.circuitPath_split_append hp
  have hrot : CircuitPath y (X' ++ T) y := by
    have h := Collatz.Wave15D.circuitPath_rotate h1 h2
    rwa [← List.append_assoc] at h
  have hRne := rotated_reduced_residue_ne_zero hD hC hp h2 hrot hne hnonvan
  have hdvd : cutDenZ w ∣ reducedResidue D₀ C₀ X' := by
    simpa only [Nat.cast_one, one_mul] using
      reduced_subword_cycle_dvd hD hC (circuitPath_to_dpath_one_25a hp) hne
  have hlt_sign := closed_path_sign hp hne
  have hDw_pos : 0 < cutDenZ w := by
    unfold cutDenZ
    have : (3 : ℤ) ^ circuitOdds w < (2 : ℤ) ^ circuitSteps w := by exact_mod_cast hlt_sign
    linarith
  have hDw_le_R : cutDenZ w ≤ |reducedResidue D₀ C₀ X'| := by
    rcases hdvd with ⟨q, hq⟩
    have hqne : q ≠ 0 := by rintro rfl; simp at hq; exact hRne hq
    have hq1 : 1 ≤ |q| := Int.one_le_abs hqne
    have habs : |reducedResidue D₀ C₀ X'| = cutDenZ w * |q| := by
      rw [hq, abs_mul, abs_of_pos hDw_pos]
    nlinarith
  have hval_X' : ∀ c ∈ X', 1 ≤ c.fall := by
    have hv := circuitPath_valid_25a hrot
    intro c hc
    exact (hv c (List.mem_append_left _ hc)).2
  have hRbd := reducedResidue_unrestricted_bound D₀ C₀ hval_X'
  have hKeq : circuitOdds w = circuitOdds X' + circuitOdds T := by
    simp only [w, X', odds_append]; omega
  have hSeq : circuitSteps w = circuitSteps X' + circuitSteps T := by
    simp only [w, X', steps_append]; omega
  have hKST : circuitOdds T ≤ circuitSteps T := circuitOdds_le_circuitSteps_25a T
  have hKSX : circuitOdds X' ≤ circuitSteps X' := circuitOdds_le_circuitSteps_25a X'
  have hdiff : circuitSteps w - circuitOdds w =
      (circuitSteps X' - circuitOdds X') + (circuitSteps T - circuitOdds T) := by omega
  set fac : ℤ := (2 : ℤ) ^ (circuitSteps T - circuitOdds T) * (3 : ℤ) ^ circuitOdds T
  have hpow_merge :
      fac * ((2 : ℤ) ^ (circuitSteps X' - circuitOdds X') * (3 : ℤ) ^ circuitOdds X') =
        (2 : ℤ) ^ (circuitSteps w - circuitOdds w) * (3 : ℤ) ^ circuitOdds w := by
    dsimp only [fac]
    rw [hdiff, hKeq, pow_add, pow_add]
    ring
  have hgap' : (3 : ℤ) ^ circuitOdds w ≤ G * cutDenZ w := by
    rwa [abs_of_pos hDw_pos] at hgap
  have hchain : 2 * fac * (3 : ℤ) ^ circuitOdds w ≤
      G * (|D₀| + 2 * |C₀|) *
        (2 : ℤ) ^ (circuitSteps w - circuitOdds w) * (3 : ℤ) ^ circuitOdds w := by
    calc 2 * fac * (3 : ℤ) ^ circuitOdds w
        ≤ 2 * fac * (G * cutDenZ w) := mul_le_mul_of_nonneg_left hgap' (by positivity)
      _ ≤ 2 * fac * (G * |reducedResidue D₀ C₀ X'|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDw_le_R hG.le) (by positivity)
      _ = G * fac * (2 * |reducedResidue D₀ C₀ X'|) := by ring
      _ ≤ G * fac *
            ((|D₀| + 2 * |C₀|) *
              (2 : ℤ) ^ (circuitSteps X' - circuitOdds X') * (3 : ℤ) ^ circuitOdds X') :=
          mul_le_mul_of_nonneg_left hRbd (by positivity)
      _ = G * (|D₀| + 2 * |C₀|) *
            (fac * ((2 : ℤ) ^ (circuitSteps X' - circuitOdds X') * (3 : ℤ) ^ circuitOdds X')) := by
          ring
      _ = G * (|D₀| + 2 * |C₀|) *
            (2 : ℤ) ^ (circuitSteps w - circuitOdds w) * (3 : ℤ) ^ circuitOdds w := by
          rw [hpow_merge]; ring
  have h3pos : (0 : ℤ) < (3 : ℤ) ^ circuitOdds w := by positivity
  have hle := le_of_mul_le_mul_right hchain h3pos
  dsimp only [fac] at hle
  linarith

/-- All-`K` (`G = K^9 + 1`, `K ≥ 2`) instantiation of `universal_reduced_subword_unrestricted_no_cycle`. -/
theorem universal_reduced_subword_unrestricted_no_cycle_allK
    {T A B_suf : List Circuit} {x : ℕ} {g D₀ C₀ : ℤ}
    (hD : cutDenZ T = g * D₀) (hC : (circuitOffset T : ℤ) = g * C₀)
    (hne : A ++ T ++ B_suf ≠ [])
    (hK2 : 2 ≤ circuitOdds (A ++ T ++ B_suf))
    (hnonvan :
      (D₀ < 0 ∧ 0 < C₀) ∨
      (0 < D₀ ∧ C₀ < D₀) ∨
      (x ≠ 1 ∧ 0 < D₀ ∧ C₀ < 6174023680 * D₀))
    (hthresh :
      ((circuitOdds (A ++ T ++ B_suf) : ℤ) ^ 9 + 1) * (|D₀| + 2 * |C₀|) *
        (2 : ℤ) ^ (circuitSteps (A ++ T ++ B_suf) - circuitOdds (A ++ T ++ B_suf)) <
      2 * (2 : ℤ) ^ (circuitSteps T - circuitOdds T) * (3 : ℤ) ^ circuitOdds T) :
    ¬ CircuitPath x (A ++ T ++ B_suf) x := by
  intro hp
  have hS1 : 1 ≤ circuitSteps (A ++ T ++ B_suf) :=
    (validWord_ne_nil_pos_counts_25a (circuitPath_valid_25a hp) hne).2
  exact universal_reduced_subword_unrestricted_no_cycle (by positivity) hD hC hne
    (two_sided_gap_bound hS1 hK2) hnonvan hthresh hp

/-- T13 window (`G = 82 K + 1`, `1 ≤ K ≤ 10^105`) instantiation of
`universal_reduced_subword_unrestricted_no_cycle`. -/
theorem universal_reduced_subword_unrestricted_no_cycle_t13
    {T A B_suf : List Circuit} {x : ℕ} {g D₀ C₀ : ℤ}
    (hD : cutDenZ T = g * D₀) (hC : (circuitOffset T : ℤ) = g * C₀)
    (hne : A ++ T ++ B_suf ≠ [])
    (hKmax : circuitOdds (A ++ T ++ B_suf) ≤ 10 ^ 105)
    (hnonvan :
      (D₀ < 0 ∧ 0 < C₀) ∨
      (0 < D₀ ∧ C₀ < D₀) ∨
      (x ≠ 1 ∧ 0 < D₀ ∧ C₀ < 6174023680 * D₀))
    (hthresh :
      (82 * (circuitOdds (A ++ T ++ B_suf) : ℤ) + 1) * (|D₀| + 2 * |C₀|) *
        (2 : ℤ) ^ (circuitSteps (A ++ T ++ B_suf) - circuitOdds (A ++ T ++ B_suf)) <
      2 * (2 : ℤ) ^ (circuitSteps T - circuitOdds T) * (3 : ℤ) ^ circuitOdds T) :
    ¬ CircuitPath x (A ++ T ++ B_suf) x := by
  intro hp
  obtain ⟨hK1, hS1⟩ := validWord_ne_nil_pos_counts_25a (circuitPath_valid_25a hp) hne
  exact universal_reduced_subword_unrestricted_no_cycle (by positivity) hD hC hne
    (two_sided_gap_bound_t13 hS1 hK1 hKmax) hnonvan hthresh hp

end Pillar1ReducedSubword

/-! ## Section 2 (Pillar 2): Exponential (`2^M`) Aperiodic Complemented-Pair, `r`-Fold Balanced, & Cube-Free Thue–Morse Families -/

section Pillar2AperiodicFamilies

/-- Substitute `false ↦ A`, `true ↦ B` into a bitstring `ε : List Bool`. -/
def blockWord (A B : List Circuit) : List Bool → List Circuit
  | [] => []
  | false :: rest => A ++ blockWord A B rest
  | true :: rest => B ++ blockWord A B rest

/-- Complemented-pair aperiodic subword `w(ε) ++ w(¬ε)` of odd-step length `2 * ε.length * K(A)`. -/
def compPairWord (A B : List Circuit) (ε : List Bool) : List Circuit :=
  blockWord A B ε ++ blockWord A B (ε.map (!·))

/-- Bit-weighted geometric polynomial `P_ε(a, b) = ∑_{j : ε[j] = true} a^j * b^(M - 1 - j)`. -/
def bitWeight (a b : ℤ) : List Bool → ℤ
  | [] => 0
  | flag :: rest => (if flag then b ^ rest.length else 0) + a * bitWeight a b rest

/-- Concatenation of `r` block words `blockWord A B ε_0 ++ ... ++ blockWord A B ε_{r-1}`. -/
def multiBlockWord (A B : List Circuit) : List (List Bool) → List Circuit
  | [] => []
  | ε :: rest => blockWord A B ε ++ multiBlockWord A B rest

/-- Canonical Thue–Morse bitstring of length `2^n` (`0 ↦ [false]`, `n + 1 ↦ w ++ ¬w`). -/
def thueMorseBits : ℕ → List Bool
  | 0 => [false]
  | n + 1 => thueMorseBits n ++ (thueMorseBits n).map (!·)

/-- Canonical Thue–Morse circuit word `blockWord A B (thueMorseBits n)`. -/
def thueMorseWord (A B : List Circuit) (n : ℕ) : List Circuit :=
  blockWord A B (thueMorseBits n)

/-- Thue–Morse morphism `false ↦ [false, true]`, `true ↦ [true, false]`. -/
def tmMorph : List Bool → List Bool
  | [] => []
  | b :: rest => b :: (!b) :: tmMorph rest

/-- Index-based overlap predicate on a Boolean word: `∃ i, p > 0`, `w[i + j] = w[i + p + j]`
for all `0 ≤ j ≤ p`. Every cube `u ++ u ++ u` (`u ≠ []`) is a special case of an overlap. -/
def HasOverlap (w : List Bool) : Prop :=
  ∃ (i p : ℕ), 0 < p ∧ i + 2 * p < w.length ∧
    ∀ j ≤ p, w.getD (i + j) false = w.getD (i + p + j) false

/-- Finset of all `2^M` bitstrings of exact length `M`. -/
def boolListsOfLen : ℕ → Finset (List Bool)
  | 0 => {[]}
  | m + 1 =>
    (boolListsOfLen m).image (fun bs => false :: bs) ∪
    (boolListsOfLen m).image (fun bs => true :: bs)

theorem boolListsOfLen_card (M : ℕ) : (boolListsOfLen M).card = 2 ^ M := by
  induction M with
  | zero => simp [boolListsOfLen]
  | succ m ih =>
    simp only [boolListsOfLen]
    have hdisj : Disjoint
        ((boolListsOfLen m).image (fun bs => false :: bs))
        ((boolListsOfLen m).image (fun bs => true :: bs)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx2
      cases heq
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
      ih, pow_succ]
    ring

theorem boolListsOfLen_mem_length {M : ℕ} {ε : List Bool} (h : ε ∈ boolListsOfLen M) :
    ε.length = M := by
  induction M generalizing ε with
  | zero =>
    rw [boolListsOfLen, Finset.mem_singleton] at h
    subst h; rfl
  | succ m ih =>
    rw [boolListsOfLen, Finset.mem_union] at h
    rcases h with h1 | h2
    · obtain ⟨bs, hbs, rfl⟩ := Finset.mem_image.mp h1
      simp [ih hbs]
    · obtain ⟨bs, hbs, rfl⟩ := Finset.mem_image.mp h2
      simp [ih hbs]

theorem blockWord_append (A B : List Circuit) (u v : List Bool) :
    blockWord A B (u ++ v) = blockWord A B u ++ blockWord A B v := by
  induction u with
  | nil => simp [blockWord]
  | cons flag rest ih =>
    cases flag <;> simp [blockWord, ih, List.append_assoc]

theorem blockWord_counts {A B : List Circuit}
    (hK : circuitOdds A = circuitOdds B) (hS : circuitSteps A = circuitSteps B) (ε : List Bool) :
    circuitOdds (blockWord A B ε) = ε.length * circuitOdds A ∧
    circuitSteps (blockWord A B ε) = ε.length * circuitSteps A := by
  induction ε with
  | nil => simp [blockWord, circuitOdds, circuitSteps]
  | cons flag rest ih =>
    cases flag
    · simp only [blockWord, odds_append, steps_append, ih.1, ih.2, List.length_cons]
      exact ⟨by ring, by ring⟩
    · simp only [blockWord, odds_append, steps_append, ih.1, ih.2, List.length_cons, ← hK, ← hS]
      exact ⟨by ring, by ring⟩

theorem blockWord_length {A B : List Circuit} (hL : A.length = B.length) (ε : List Bool) :
    (blockWord A B ε).length = ε.length * A.length := by
  induction ε with
  | nil => simp [blockWord]
  | cons flag rest ih =>
    cases flag
    · simp only [blockWord, List.length_append, ih, List.length_cons]; ring
    · simp only [blockWord, List.length_append, ih, List.length_cons, ← hL]; ring

theorem blockWord_valid {A B : List Circuit} (hA : ValidWord A) (hB : ValidWord B) (ε : List Bool) :
    ValidWord (blockWord A B ε) := by
  induction ε with
  | nil => intro c hc; simp [blockWord] at hc
  | cons flag rest ih =>
    cases flag
    · exact validWord_append_iff_25a.mpr ⟨hA, ih⟩
    · exact validWord_append_iff_25a.mpr ⟨hB, ih⟩

theorem bitWeight_add_comp (a b : ℤ) (ε : List Bool) :
    bitWeight a b ε + bitWeight a b (ε.map (!·)) = geomPow a b ε.length := by
  induction ε with
  | nil => simp [bitWeight, geomPow]
  | cons flag rest ih =>
    cases flag
    · simp only [bitWeight, List.map_cons, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
        List.length_cons, List.length_map, geomPow]
      linear_combination a * ih
    · simp only [bitWeight, List.map_cons, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
        List.length_cons, geomPow]
      linear_combination a * ih

theorem bitWeight_bounds {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ε : List Bool) :
    0 ≤ bitWeight a b ε ∧ bitWeight a b ε ≤ geomPow a b ε.length := by
  induction ε with
  | nil => simp [bitWeight, geomPow]
  | cons flag rest ih =>
    have hbpow : 0 ≤ b ^ rest.length := pow_nonneg hb rest.length
    cases flag
    · simp only [bitWeight, Bool.false_eq_true, ↓reduceIte, zero_add, List.length_cons, geomPow]
      exact ⟨by nlinarith, by nlinarith⟩
    · simp only [bitWeight, ↓reduceIte, List.length_cons, geomPow]
      exact ⟨by nlinarith, by nlinarith⟩

/-- Exact formula for `circuitOffset (blockWord A B ε)` in terms of `geomPow` and `bitWeight`. -/
theorem circuitOffset_blockWord {A B : List Circuit}
    (hK : circuitOdds A = circuitOdds B) (hS : circuitSteps A = circuitSteps B) (ε : List Bool) :
    (circuitOffset (blockWord A B ε) : ℤ) =
      (circuitOffset A : ℤ) * geomPow ((2 : ℤ) ^ circuitSteps A) ((3 : ℤ) ^ circuitOdds A) ε.length +
      ((circuitOffset B : ℤ) - (circuitOffset A : ℤ)) *
        bitWeight ((2 : ℤ) ^ circuitSteps A) ((3 : ℤ) ^ circuitOdds A) ε := by
  induction ε with
  | nil => simp [blockWord, circuitOffset, geomPow, bitWeight]
  | cons flag rest ih =>
    have hcnt := blockWord_counts hK hS rest
    cases flag
    · simp only [blockWord, List.length_cons, geomPow, bitWeight, Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [circuitOffset_append, hcnt.1]
      push_cast
      rw [ih, pow_mul']
      ring
    · simp only [blockWord, List.length_cons, geomPow, bitWeight, ↓reduceIte]
      rw [circuitOffset_append, hcnt.1, ← hS]
      push_cast
      rw [ih, pow_mul']
      ring

/-- Sharp convex bounds on `circuitOffset (blockWord A B ε)` independent of `ε`:
`min(C(A), C(B)) * G_M ≤ C(blockWord A B ε) ≤ max(C(A), C(B)) * G_M`. -/
theorem circuitOffset_blockWord_bounds {A B : List Circuit}
    (hK : circuitOdds A = circuitOdds B) (hS : circuitSteps A = circuitSteps B) (ε : List Bool) :
    min (circuitOffset A : ℤ) (circuitOffset B : ℤ) *
        geomPow ((2 : ℤ) ^ circuitSteps A) ((3 : ℤ) ^ circuitOdds A) ε.length ≤
      (circuitOffset (blockWord A B ε) : ℤ) ∧
    (circuitOffset (blockWord A B ε) : ℤ) ≤
      max (circuitOffset A : ℤ) (circuitOffset B : ℤ) *
        geomPow ((2 : ℤ) ^ circuitSteps A) ((3 : ℤ) ^ circuitOdds A) ε.length := by
  set a : ℤ := (2 : ℤ) ^ circuitSteps A
  set b : ℤ := (3 : ℤ) ^ circuitOdds A
  set G : ℤ := geomPow a b ε.length
  set P : ℤ := bitWeight a b ε
  have hP := bitWeight_bounds (a := a) (b := b) (by positivity) (by positivity) ε
  have hrew : (circuitOffset (blockWord A B ε) : ℤ) =
      (circuitOffset A : ℤ) * (G - P) + (circuitOffset B : ℤ) * P := by
    rw [circuitOffset_blockWord hK hS ε]
    dsimp only [a, b, G, P]; ring
  rw [hrew]
  have hGP : 0 ≤ G - P := by linarith [hP.2]
  have hmA : min (circuitOffset A : ℤ) (circuitOffset B : ℤ) ≤ (circuitOffset A : ℤ) := min_le_left _ _
  have hmB : min (circuitOffset A : ℤ) (circuitOffset B : ℤ) ≤ (circuitOffset B : ℤ) := min_le_right _ _
  have hMA : (circuitOffset A : ℤ) ≤ max (circuitOffset A : ℤ) (circuitOffset B : ℤ) := le_max_left _ _
  have hMB : (circuitOffset B : ℤ) ≤ max (circuitOffset A : ℤ) (circuitOffset B : ℤ) := le_max_right _ _
  constructor <;> nlinarith [hP.1, hGP]

/-- **Pillar 2 Flagship — Exact Exponential-GCD Theorem for `compPairWord A B ε`:**
For ANY same-signature blocks `A, B` and ANY bitstring `ε` of length `M`:
letting `a = 2^S(A)`, `b = 3^K(A)`, `G_M = geomPow a b M`, `P_ε = bitWeight a b ε`,
- `cutDenZ (compPairWord A B ε) = G_M * (cutDenZ A * (a^M + b^M))`,
- `(circuitOffset (compPairWord A B ε) : ℤ) = G_M * C₀` where
  `C₀ = b^M * C(A) + a^M * C(B) - cutDenZ A * (C(B) - C(A)) * P_ε`,
- **Sharp `ε`-independent convex bound (BOTH signs of `D(A)`!):**
  `min(C(A), C(B)) * (a^M + b^M) ≤ C₀ ≤ max(C(A), C(B)) * (a^M + b^M)`,
- and `G_M ∣ (Nat.gcd (cutDenZ (compPairWord A B ε)).natAbs (circuitOffset (compPairWord A B ε)) : ℤ)`! -/
theorem compPairWord_geom_dvd_gcd {A B : List Circuit}
    (hK : circuitOdds A = circuitOdds B) (hS : circuitSteps A = circuitSteps B)
    (ε : List Bool) (hM : 1 ≤ ε.length) :
    let a : ℤ := (2 : ℤ) ^ circuitSteps A
    let b : ℤ := (3 : ℤ) ^ circuitOdds A
    let M : ℕ := ε.length
    let G : ℤ := geomPow a b M
    let D₀ : ℤ := cutDenZ A * (a ^ M + b ^ M)
    let C₀ : ℤ := b ^ M * (circuitOffset A : ℤ) + a ^ M * (circuitOffset B : ℤ) -
      cutDenZ A * ((circuitOffset B : ℤ) - (circuitOffset A : ℤ)) * bitWeight a b ε
    0 < G ∧
    circuitOdds (compPairWord A B ε) = 2 * M * circuitOdds A ∧
    circuitSteps (compPairWord A B ε) = 2 * M * circuitSteps A ∧
    cutDenZ (compPairWord A B ε) = G * D₀ ∧
    (circuitOffset (compPairWord A B ε) : ℤ) = G * C₀ ∧
    min (circuitOffset A : ℤ) (circuitOffset B : ℤ) * (a ^ M + b ^ M) ≤ C₀ ∧
    C₀ ≤ max (circuitOffset A : ℤ) (circuitOffset B : ℤ) * (a ^ M + b ^ M) ∧
    G ∣ (Nat.gcd (cutDenZ (compPairWord A B ε)).natAbs (circuitOffset (compPairWord A B ε)) : ℤ) := by
  intro a b M G D₀ C₀
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hGpos : 0 < G := geomPow_pos_25a ha hb hM
  have hcnt1 := blockWord_counts hK hS ε
  have hcnt2 := blockWord_counts hK hS (ε.map (!·))
  have hKeq : circuitOdds (compPairWord A B ε) = 2 * M * circuitOdds A := by
    unfold compPairWord
    rw [odds_append, hcnt1.1, hcnt2.1, List.length_map]
    dsimp only [M]; ring
  have hSeq : circuitSteps (compPairWord A B ε) = 2 * M * circuitSteps A := by
    unfold compPairWord
    rw [steps_append, hcnt1.2, hcnt2.2, List.length_map]
    dsimp only [M]; ring
  have hDA : cutDenZ A = a - b := rfl
  have hgm : cutDenZ A * G = a ^ M - b ^ M := by
    rw [hDA]; exact geomPow_mul_sub a b M
  have hDeq : cutDenZ (compPairWord A B ε) = G * D₀ := by
    unfold cutDenZ
    rw [hSeq, hKeq]
    have h1 : (2 : ℤ) ^ (2 * M * circuitSteps A) = (a ^ M) ^ 2 := by
      dsimp only [a]; rw [← pow_mul, ← pow_mul]; congr 1; ring
    have h2 : (3 : ℤ) ^ (2 * M * circuitOdds A) = (b ^ M) ^ 2 := by
      dsimp only [b]; rw [← pow_mul, ← pow_mul]; congr 1; ring
    rw [h1, h2]
    dsimp only [D₀]
    linear_combination (a ^ M + b ^ M) * hgm.symm
  have hCeq : (circuitOffset (compPairWord A B ε) : ℤ) = G * C₀ := by
    unfold compPairWord
    rw [circuitOffset_append, hcnt2.1, hcnt1.2, List.length_map]
    push_cast
    rw [circuitOffset_blockWord hK hS ε, circuitOffset_blockWord hK hS (ε.map (!·)),
      List.length_map]
    have hsum := bitWeight_add_comp a b ε
    have hcomp : bitWeight a b (ε.map (!·)) = G - bitWeight a b ε := by
      dsimp only [G, M]; linarith
    have hbM : (3 : ℤ) ^ (M * circuitOdds A) = b ^ M := by dsimp only [b]; rw [pow_mul']
    have haM : (2 : ℤ) ^ (M * circuitSteps A) = a ^ M := by dsimp only [a]; rw [pow_mul']
    change (3 : ℤ) ^ (M * circuitOdds A) * _ + (2 : ℤ) ^ (M * circuitSteps A) * _ = G * C₀
    rw [hbM, haM, hcomp]
    dsimp only [C₀]
    linear_combination ((circuitOffset B : ℤ) - (circuitOffset A : ℤ)) * bitWeight a b ε * hgm
  have hbd1 := circuitOffset_blockWord_bounds hK hS ε
  have hbd2 := circuitOffset_blockWord_bounds hK hS (ε.map (!·))
  have hCexpand : (circuitOffset (compPairWord A B ε) : ℤ) =
      b ^ M * (circuitOffset (blockWord A B ε) : ℤ) +
      a ^ M * (circuitOffset (blockWord A B (ε.map (!·))) : ℤ) := by
    unfold compPairWord
    rw [circuitOffset_append, hcnt2.1, hcnt1.2, List.length_map]
    push_cast
    have hbM : (3 : ℤ) ^ (M * circuitOdds A) = b ^ M := by dsimp only [b]; rw [pow_mul']
    have haM : (2 : ℤ) ^ (M * circuitSteps A) = a ^ M := by dsimp only [a]; rw [pow_mul']
    rw [hbM, haM]
  have hC0_lo : min (circuitOffset A : ℤ) (circuitOffset B : ℤ) * (a ^ M + b ^ M) ≤ C₀ := by
    have hmul : G * (min (circuitOffset A : ℤ) (circuitOffset B : ℤ) * (a ^ M + b ^ M)) ≤ G * C₀ := by
      rw [← hCeq, hCexpand]
      have h1 : b ^ M * (min (circuitOffset A : ℤ) (circuitOffset B : ℤ) * G) ≤
          b ^ M * (circuitOffset (blockWord A B ε) : ℤ) :=
        mul_le_mul_of_nonneg_left hbd1.1 (by positivity)
      have h2 : a ^ M * (min (circuitOffset A : ℤ) (circuitOffset B : ℤ) * G) ≤
          a ^ M * (circuitOffset (blockWord A B (ε.map (!·))) : ℤ) :=
        mul_le_mul_of_nonneg_left (by simpa only [List.length_map] using hbd2.1) (by positivity)
      linarith
    exact le_of_mul_le_mul_left hmul hGpos
  have hC0_hi : C₀ ≤ max (circuitOffset A : ℤ) (circuitOffset B : ℤ) * (a ^ M + b ^ M) := by
    have hmul : G * C₀ ≤ G * (max (circuitOffset A : ℤ) (circuitOffset B : ℤ) * (a ^ M + b ^ M)) := by
      rw [← hCeq, hCexpand]
      have h1 : b ^ M * (circuitOffset (blockWord A B ε) : ℤ) ≤
          b ^ M * (max (circuitOffset A : ℤ) (circuitOffset B : ℤ) * G) :=
        mul_le_mul_of_nonneg_left hbd1.2 (by positivity)
      have h2 : a ^ M * (circuitOffset (blockWord A B (ε.map (!·))) : ℤ) ≤
          a ^ M * (max (circuitOffset A : ℤ) (circuitOffset B : ℤ) * G) :=
        mul_le_mul_of_nonneg_left (by simpa only [List.length_map] using hbd2.2) (by positivity)
      linarith
    exact le_of_mul_le_mul_left hmul hGpos
  have hgcd : G ∣ (Nat.gcd (cutDenZ (compPairWord A B ε)).natAbs
      (circuitOffset (compPairWord A B ε)) : ℤ) := by
    have hGn : G = (G.natAbs : ℤ) := (Int.natAbs_of_nonneg hGpos.le).symm
    rw [hGn]
    apply Int.natCast_dvd_natCast.mpr
    apply Nat.dvd_gcd
    · exact Int.natCast_dvd.mp ⟨D₀, by rw [← hGn]; exact hDeq⟩
    · exact Int.natCast_dvd_natCast.mp ⟨C₀, by rw [← hGn]; exact hCeq⟩
  exact ⟨hGpos, hKeq, hSeq, hDeq, hCeq, hC0_lo, hC0_hi, hgcd⟩

/-! ### General `r`-Fold Balanced Aperiodic Family (`balanced_rfold_aperiodic_gcd`) -/

private def bitWeightSum (a b : ℤ) : List (List Bool) → ℤ
  | [] => 0
  | ε :: rest => bitWeight a b ε + bitWeightSum a b rest

private def multiBitWeight (a b : ℤ) (M : ℕ) : List (List Bool) → ℤ
  | [] => 0
  | ε :: rest => (b ^ M) ^ rest.length * bitWeight a b ε + a ^ M * multiBitWeight a b M rest

private theorem multiBlockWord_counts {A B : List Circuit}
    (hK : circuitOdds A = circuitOdds B) (hS : circuitSteps A = circuitSteps B)
    (M : ℕ) (E : List (List Bool)) (hlen : ∀ ε ∈ E, ε.length = M) :
    circuitOdds (multiBlockWord A B E) = E.length * M * circuitOdds A ∧
    circuitSteps (multiBlockWord A B E) = E.length * M * circuitSteps A := by
  induction E with
  | nil => simp [multiBlockWord, circuitOdds, circuitSteps]
  | cons ε rest ih =>
    have hε : ε.length = M := hlen ε List.mem_cons_self
    have hrest := ih (fun e he => hlen e (List.mem_cons_of_mem _ he))
    have h1 := blockWord_counts hK hS ε
    simp only [multiBlockWord, odds_append, steps_append, h1.1, h1.2, hε, hrest.1, hrest.2,
      List.length_cons]
    exact ⟨by ring, by ring⟩

private theorem circuitOffset_multiBlockWord {A B : List Circuit}
    (hK : circuitOdds A = circuitOdds B) (hS : circuitSteps A = circuitSteps B)
    (M : ℕ) (E : List (List Bool)) (hlen : ∀ ε ∈ E, ε.length = M) :
    let a : ℤ := (2 : ℤ) ^ circuitSteps A
    let b : ℤ := (3 : ℤ) ^ circuitOdds A
    (circuitOffset (multiBlockWord A B E) : ℤ) =
      (circuitOffset A : ℤ) * geomPow a b M * geomPow (a ^ M) (b ^ M) E.length +
      ((circuitOffset B : ℤ) - (circuitOffset A : ℤ)) * multiBitWeight a b M E := by
  induction E with
  | nil => simp [multiBlockWord, circuitOffset, geomPow, multiBitWeight]
  | cons ε rest ih =>
    have hε : ε.length = M := hlen ε List.mem_cons_self
    have hrest_len : ∀ e ∈ rest, e.length = M := fun e he => hlen e (List.mem_cons_of_mem _ he)
    have hcnt_r := multiBlockWord_counts hK hS M rest hrest_len
    have hcnt_ε := blockWord_counts hK hS ε
    have hih := ih hrest_len
    dsimp only at hih ⊢
    simp only [multiBlockWord, List.length_cons, geomPow, multiBitWeight]
    rw [circuitOffset_append, hcnt_r.1, hcnt_ε.2, hε]
    push_cast
    rw [circuitOffset_blockWord hK hS ε, hε, hih]
    have hb : (3 : ℤ) ^ (rest.length * M * circuitOdds A) =
        (((3 : ℤ) ^ circuitOdds A) ^ M) ^ rest.length := by
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    have ha : (2 : ℤ) ^ (M * circuitSteps A) = ((2 : ℤ) ^ circuitSteps A) ^ M := by
      rw [pow_mul']
    rw [hb, ha]
    ring

private theorem multiBitWeight_mod_geomPow (a b : ℤ) (M : ℕ) (E : List (List Bool)) :
    geomPow a b M ∣ (multiBitWeight a b M E - (b ^ M) ^ (E.length - 1) * bitWeightSum a b E) := by
  induction E with
  | nil => simp [multiBitWeight, bitWeightSum]
  | cons ε rest ih =>
    cases rest with
    | nil => simp [multiBitWeight, bitWeightSum]
    | cons ε' rest' =>
      rcases ih with ⟨q, hq⟩
      have hgm : a ^ M - b ^ M = (a - b) * geomPow a b M := (geomPow_mul_sub a b M).symm
      refine ⟨(a - b) * ((b ^ M) ^ rest'.length * bitWeightSum a b (ε' :: rest')) + a ^ M * q, ?_⟩
      have hmbw : multiBitWeight a b M (ε' :: rest') =
          (b ^ M) ^ rest'.length * bitWeightSum a b (ε' :: rest') + geomPow a b M * q := by
        have hlen1 : (ε' :: rest').length - 1 = rest'.length := rfl
        rw [hlen1] at hq
        linarith
      have hlen2 : (ε :: ε' :: rest').length - 1 = rest'.length + 1 := rfl
      rw [multiBitWeight, bitWeightSum, hlen2, hmbw]
      have hpow : (b ^ M) ^ (rest'.length + 1) = b ^ M * (b ^ M) ^ rest'.length := pow_succ' _ _
      rw [show (ε' :: rest').length = rest'.length + 1 from rfl, hpow]
      linear_combination ((b ^ M) ^ rest'.length * bitWeightSum a b (ε' :: rest')) * hgm

private theorem bitWeightSum_of_const_col_sum (a b : ℤ) :
    ∀ (M c : ℕ) (E : List (List Bool)),
      (∀ ε ∈ E, ε.length = M) →
      (∀ j < M, (E.map (fun ε => if ε.getD j false then 1 else 0)).sum = c) →
      bitWeightSum a b E = (c : ℤ) * geomPow a b M := by
  intro M
  induction M with
  | zero =>
    intro c E hlen _
    have h0 : bitWeightSum a b E = 0 := by
      induction E with
      | nil => rfl
      | cons ε rest ih =>
        have hε : ε = [] := List.eq_nil_of_length_eq_zero (hlen ε List.mem_cons_self)
        subst hε
        simp [bitWeightSum, bitWeight, ih (fun e he => hlen e (List.mem_cons_of_mem _ he))]
    simp [h0, geomPow]
  | succ m ih =>
    intro c E hlen hcol
    have hsplit : bitWeightSum a b E =
        ((E.map (fun ε => if ε.getD 0 false then 1 else 0)).sum : ℤ) * b ^ m +
          a * bitWeightSum a b (E.map List.tail) := by
      clear hcol ih
      induction E with
      | nil => simp [bitWeightSum]
      | cons ε rest ihr =>
        have hε_len : ε.length = m + 1 := hlen ε List.mem_cons_self
        cases ε with
        | nil => simp at hε_len
        | cons flag tail =>
          have htail : tail.length = m := by simpa using hε_len
          have hrest := ihr (fun e he => hlen e (List.mem_cons_of_mem _ he))
          cases flag
          · simp only [bitWeightSum, bitWeight, Bool.false_eq_true, ↓reduceIte, zero_add,
              List.map_cons, List.getD_cons_zero, List.sum_cons, List.tail_cons, hrest]
            ring
          · simp only [bitWeightSum, bitWeight, ↓reduceIte, List.map_cons, List.getD_cons_zero,
              List.sum_cons, List.tail_cons, htail, hrest]
            ring
    have hcol0 : (E.map (fun ε => if ε.getD 0 false then 1 else 0)).sum = c :=
      hcol 0 (Nat.zero_lt_succ m)
    have hcol0Z : (E.map (fun ε => if ε.getD 0 false then (1 : ℤ) else 0)).sum = (c : ℤ) := by
      rw [← hcol0]
      clear hsplit hcol0 hcol hlen ih
      induction E with
      | nil => simp
      | cons ε rest ihE =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, ihE]
        cases ε.getD 0 false <;> norm_num
    have htail_len : ∀ ε' ∈ E.map List.tail, ε'.length = m := by
      intro ε' hmem
      obtain ⟨ε, hε, rfl⟩ := List.mem_map.mp hmem
      have hl := hlen ε hε
      cases ε with
      | nil => simp at hl
      | cons _ tl => simpa using hl
    have htail_col : ∀ j < m,
        ((E.map List.tail).map (fun ε => if ε.getD j false then 1 else 0)).sum = c := by
      intro j hj
      have heq : (E.map List.tail).map (fun ε => if ε.getD j false then 1 else 0) =
          E.map (fun ε => if ε.getD (j + 1) false then 1 else 0) := by
        rw [List.map_map]
        refine List.map_congr_left (fun ε hε => ?_)
        have hl := hlen ε hε
        cases ε with
        | nil => simp at hl
        | cons _ tl => rfl
      rw [heq]
      exact hcol (j + 1) (by omega)
    rw [hsplit, hcol0Z, ih c (E.map List.tail) htail_len htail_col, geomPow]
    ring

private theorem circuitOffset_multiBlockWord_bounds {A B : List Circuit}
    (hK : circuitOdds A = circuitOdds B) (hS : circuitSteps A = circuitSteps B)
    (M : ℕ) (E : List (List Bool)) (hlen : ∀ ε ∈ E, ε.length = M) :
    let a : ℤ := (2 : ℤ) ^ circuitSteps A
    let b : ℤ := (3 : ℤ) ^ circuitOdds A
    min (circuitOffset A : ℤ) (circuitOffset B : ℤ) * geomPow a b M * geomPow (a ^ M) (b ^ M) E.length ≤
      (circuitOffset (multiBlockWord A B E) : ℤ) ∧
    (circuitOffset (multiBlockWord A B E) : ℤ) ≤
      max (circuitOffset A : ℤ) (circuitOffset B : ℤ) * geomPow a b M * geomPow (a ^ M) (b ^ M) E.length := by
  induction E with
  | nil => simp [multiBlockWord, circuitOffset, geomPow]
  | cons ε rest ih =>
    have hε : ε.length = M := hlen ε List.mem_cons_self
    have hrest_len : ∀ e ∈ rest, e.length = M := fun e he => hlen e (List.mem_cons_of_mem _ he)
    have hih := ih hrest_len
    have hbd_ε := circuitOffset_blockWord_bounds hK hS ε
    rw [hε] at hbd_ε
    have hcnt_r := multiBlockWord_counts hK hS M rest hrest_len
    have hcnt_ε := blockWord_counts hK hS ε
    dsimp only at hih ⊢
    simp only [multiBlockWord, List.length_cons, geomPow]
    rw [circuitOffset_append, hcnt_r.1, hcnt_ε.2, hε]
    push_cast
    have hb : (3 : ℤ) ^ (rest.length * M * circuitOdds A) =
        (((3 : ℤ) ^ circuitOdds A) ^ M) ^ rest.length := by
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    have ha : (2 : ℤ) ^ (M * circuitSteps A) = ((2 : ℤ) ^ circuitSteps A) ^ M := by
      rw [pow_mul']
    rw [hb, ha]
    have hb0 : (0 : ℤ) ≤ (((3 : ℤ) ^ circuitOdds A) ^ M) ^ rest.length := by positivity
    have ha0 : (0 : ℤ) ≤ ((2 : ℤ) ^ circuitSteps A) ^ M := by positivity
    constructor
    · have h1 := mul_le_mul_of_nonneg_left hbd_ε.1 hb0
      have h2 := mul_le_mul_of_nonneg_left hih.1 ha0
      linarith
    · have h1 := mul_le_mul_of_nonneg_left hbd_ε.2 hb0
      have h2 := mul_le_mul_of_nonneg_left hih.2 ha0
      linarith

/-- **Pillar 2 Generalization — `r`-Fold Balanced Aperiodic GCD Theorem (`balanced_rfold_aperiodic_gcd`):**
For ANY same-signature `(A, B)`, ANY `M ≥ 1`, and ANY list `E` of `r` bitstrings of length `M` with
constant pointwise column sum `c`:
`G_M = geomPow (2^S(A)) (3^K(A)) M` divides BOTH `cutDenZ (multiBlockWord A B E)` (with exact
quotient `D₀ = cutDenZ A * geomPow (a^M) (b^M) r`) AND `circuitOffset (multiBlockWord A B E)`
(with quotient `C₀` satisfying `min(C(A), C(B)) * G_r ≤ C₀ ≤ max(C(A), C(B)) * G_r`)! -/
theorem balanced_rfold_aperiodic_gcd {A B : List Circuit}
    (hK : circuitOdds A = circuitOdds B) (hS : circuitSteps A = circuitSteps B)
    {M c : ℕ} (hM : 1 ≤ M) (E : List (List Bool))
    (hlen : ∀ ε ∈ E, ε.length = M)
    (hcol : ∀ j < M, (E.map (fun ε => if ε.getD j false then 1 else 0)).sum = c) :
    let a : ℤ := (2 : ℤ) ^ circuitSteps A
    let b : ℤ := (3 : ℤ) ^ circuitOdds A
    let G : ℤ := geomPow a b M
    let Gr : ℤ := geomPow (a ^ M) (b ^ M) E.length
    let D₀ : ℤ := cutDenZ A * Gr
    0 < G ∧
    cutDenZ (multiBlockWord A B E) = G * D₀ ∧
    ∃ C₀ : ℤ, (circuitOffset (multiBlockWord A B E) : ℤ) = G * C₀ ∧
      min (circuitOffset A : ℤ) (circuitOffset B : ℤ) * Gr ≤ C₀ ∧
      C₀ ≤ max (circuitOffset A : ℤ) (circuitOffset B : ℤ) * Gr ∧
      G ∣ (Nat.gcd (cutDenZ (multiBlockWord A B E)).natAbs
        (circuitOffset (multiBlockWord A B E)) : ℤ) := by
  intro a b G Gr D₀
  have hGpos : 0 < G := geomPow_pos_25a (by positivity) (by positivity) hM
  have hcnt := multiBlockWord_counts hK hS M E hlen
  have hDA : cutDenZ A = a - b := rfl
  have hDeq : cutDenZ (multiBlockWord A B E) = G * D₀ := by
    unfold cutDenZ
    rw [hcnt.1, hcnt.2]
    have h1 : (2 : ℤ) ^ (E.length * M * circuitSteps A) = (a ^ M) ^ E.length := by
      dsimp only [a]; rw [← pow_mul, ← pow_mul]; congr 1; ring
    have h2 : (3 : ℤ) ^ (E.length * M * circuitOdds A) = (b ^ M) ^ E.length := by
      dsimp only [b]; rw [← pow_mul, ← pow_mul]; congr 1; ring
    rw [h1, h2]
    have hgr : (a ^ M - b ^ M) * Gr = (a ^ M) ^ E.length - (b ^ M) ^ E.length :=
      geomPow_mul_sub (a ^ M) (b ^ M) E.length
    have hgm : (a - b) * G = a ^ M - b ^ M := geomPow_mul_sub a b M
    dsimp only [D₀]
    rw [hDA]
    linear_combination -hgr - Gr * hgm
  have hmod := multiBitWeight_mod_geomPow a b M E
  have hsum := bitWeightSum_of_const_col_sum a b M c E hlen hcol
  have hdvd_mbw : G ∣ multiBitWeight a b M E := by
    rcases hmod with ⟨q, hq⟩
    refine ⟨(b ^ M) ^ (E.length - 1) * (c : ℤ) + q, ?_⟩
    rw [hsum] at hq
    dsimp only [G]
    linear_combination hq
  rcases hdvd_mbw with ⟨q_m, hq_m⟩
  set C₀ : ℤ := (circuitOffset A : ℤ) * Gr + ((circuitOffset B : ℤ) - (circuitOffset A : ℤ)) * q_m
  have hCeq : (circuitOffset (multiBlockWord A B E) : ℤ) = G * C₀ := by
    rw [circuitOffset_multiBlockWord hK hS M E hlen]
    change (circuitOffset A : ℤ) * G * Gr +
      ((circuitOffset B : ℤ) - (circuitOffset A : ℤ)) * multiBitWeight a b M E = G * C₀
    rw [hq_m]
    dsimp only [C₀]
    ring
  have hbd := circuitOffset_multiBlockWord_bounds hK hS M E hlen
  have hC0_lo : min (circuitOffset A : ℤ) (circuitOffset B : ℤ) * Gr ≤ C₀ := by
    apply le_of_mul_le_mul_left _ hGpos
    rw [← hCeq]
    have := hbd.1
    dsimp only [a, b, G, Gr] at this ⊢
    linarith
  have hC0_hi : C₀ ≤ max (circuitOffset A : ℤ) (circuitOffset B : ℤ) * Gr := by
    apply le_of_mul_le_mul_left _ hGpos
    rw [← hCeq]
    have := hbd.2
    dsimp only [a, b, G, Gr] at this ⊢
    linarith
  have hgcd : G ∣ (Nat.gcd (cutDenZ (multiBlockWord A B E)).natAbs
      (circuitOffset (multiBlockWord A B E)) : ℤ) := by
    have hGn : G = (G.natAbs : ℤ) := (Int.natAbs_of_nonneg hGpos.le).symm
    rw [hGn]
    apply Int.natCast_dvd_natCast.mpr
    apply Nat.dvd_gcd
    · exact Int.natCast_dvd.mp ⟨D₀, by rw [← hGn]; exact hDeq⟩
    · exact Int.natCast_dvd_natCast.mp ⟨C₀, by rw [← hGn]; exact hCeq⟩
  exact ⟨hGpos, hDeq, C₀, hCeq, hC0_lo, hC0_hi, hgcd⟩

/-! ### Strict Aperiodicity, Injectivity, Cube-Freeness & Non-Sturmianness -/

/-- `blockWord A B` is injective on equal-length bitstrings whenever `A.length = B.length` and `A ≠ B`. -/
theorem blockWord_injective_of_eq_length {A B : List Circuit}
    (hL : A.length = B.length) (hne : A ≠ B) :
    ∀ {ε₁ ε₂ : List Bool}, ε₁.length = ε₂.length →
      blockWord A B ε₁ = blockWord A B ε₂ → ε₁ = ε₂ := by
  intro ε₁
  induction ε₁ with
  | nil =>
    intro ε₂ hlen _
    exact (List.eq_nil_of_length_eq_zero hlen.symm).symm
  | cons b₁ r₁ ih =>
    intro ε₂ hlen heq
    cases ε₂ with
    | nil => simp at hlen
    | cons b₂ r₂ =>
      have hrlen : r₁.length = r₂.length := by simpa using hlen
      cases b₁ <;> cases b₂
      · simp only [blockWord] at heq
        have hrest := List.append_cancel_left heq
        rw [ih hrlen hrest]
      · simp only [blockWord] at heq
        have hAB : A = B := (List.append_inj heq hL).1
        exact absurd hAB hne
      · simp only [blockWord] at heq
        have hBA : B = A := (List.append_inj heq hL.symm).1
        exact absurd hBA.symm hne
      · simp only [blockWord] at heq
        have hrest := List.append_cancel_left heq
        rw [ih hrlen hrest]

/-- `compPairWord A B` is injective on equal-length bitstrings (`A.length = B.length`, `A ≠ B`),
yielding `2^M` distinct subwords! -/
theorem compPairWord_injective {A B : List Circuit}
    (hL : A.length = B.length) (hne : A ≠ B)
    {ε₁ ε₂ : List Bool} (hlen : ε₁.length = ε₂.length)
    (heq : compPairWord A B ε₁ = compPairWord A B ε₂) : ε₁ = ε₂ := by
  unfold compPairWord at heq
  have hl1 : (blockWord A B ε₁).length = (blockWord A B ε₂).length := by
    rw [blockWord_length hL, blockWord_length hL, hlen]
  have hfirst := (List.append_inj heq hl1).1
  exact blockWord_injective_of_eq_length hL hne hlen hfirst

/-- Exact cardinality `2^M` for the Finset of all complemented-pair words `compPairWord A B ε`
over bitstrings `ε` of length `M`. -/
theorem compPairWord_finset_card {A B : List Circuit}
    (hL : A.length = B.length) (hne : A ≠ B) (M : ℕ) :
    ((boolListsOfLen M).image (compPairWord A B)).card = 2 ^ M := by
  rw [Finset.card_image_of_injOn]
  · exact boolListsOfLen_card M
  · intro ε₁ h₁ ε₂ h₂ heq
    exact compPairWord_injective hL hne
      ((boolListsOfLen_mem_length h₁).trans (boolListsOfLen_mem_length h₂).symm) heq

/-- **Strict Non-Squareness:** For EVERY `ε ≠ []`, `compPairWord A B ε` is NEVER a square `u ++ u`! -/
theorem compPairWord_not_square {A B : List Circuit}
    (hL : A.length = B.length) (hne : A ≠ B) {ε : List Bool} (hε : ε ≠ []) :
    ∀ u : List Circuit, compPairWord A B ε ≠ u ++ u := by
  intro u heq
  unfold compPairWord at heq
  have hl_half : (blockWord A B ε).length = (blockWord A B (ε.map (!·))).length := by
    rw [blockWord_length hL, blockWord_length hL, List.length_map]
  have hlen_tot := congrArg List.length heq
  rw [List.length_append, List.length_append, hl_half] at hlen_tot
  have hl_u : (blockWord A B ε).length = u.length := by omega
  obtain ⟨h1, h2⟩ := List.append_inj heq hl_u
  have hbw : blockWord A B ε = blockWord A B (ε.map (!·)) := h1.trans h2.symm
  have hbits : ε = ε.map (!·) :=
    blockWord_injective_of_eq_length hL hne (List.length_map _).symm hbw
  cases ε with
  | nil => exact absurd rfl hε
  | cons b rest =>
    simp only [List.map_cons, List.cons.injEq] at hbits
    cases b <;> cases hbits.1

private theorem wordPow_length (p : List Circuit) (r : ℕ) :
    (wordPow p r).length = r * p.length := by
  induction r with
  | zero => simp [wordPow]
  | succ r ih => simp [wordPow, List.length_append, ih]; ring

private theorem wordPow_add (p : List Circuit) (a b : ℕ) :
    wordPow p (a + b) = wordPow p a ++ wordPow p b := by
  induction a with
  | zero => simp [wordPow]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [wordPow, ih, List.append_assoc]

/-- **Complete Non-Powerness for Power-of-2 Length (`compPairWord_not_power_of_pow2`):**
When `ε.length = 2^m` and `A.length = B.length = 2^t` (`A ≠ B`), EVERY ONE of the `2^(2^m)`
complemented-pair words `compPairWord A B ε` is **NOT** ANY nontrivial periodic power `wordPow p r`
(`r ≥ 2`)! -/
theorem compPairWord_not_power_of_pow2 {A B : List Circuit} {m t : ℕ}
    (hAL : A.length = 2 ^ t) (hBL : B.length = 2 ^ t) (hne : A ≠ B)
    {ε : List Bool} (hM : ε.length = 2 ^ m) :
    ∀ (p : List Circuit) (r : ℕ), 2 ≤ r → compPairWord A B ε ≠ wordPow p r := by
  intro p r hr heq
  have hlen := congrArg List.length heq
  have hL : A.length = B.length := hAL.trans hBL.symm
  have hcomp_len : (compPairWord A B ε).length = 2 ^ (m + t + 1) := by
    unfold compPairWord
    rw [List.length_append, blockWord_length hL, blockWord_length hL, List.length_map, hM, hAL]
    rw [pow_succ, pow_add]; ring
  rw [hcomp_len, wordPow_length] at hlen
  have hr_dvd : r ∣ 2 ^ (m + t + 1) := ⟨p.length, hlen⟩
  have h2_dvd_r : 2 ∣ r := by
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hr_dvd with ⟨k, -, rfl⟩
    cases k with
    | zero => simp at hr
    | succ k' => exact ⟨2 ^ k', by rw [pow_succ']⟩
  rcases h2_dvd_r with ⟨q, rfl⟩
  have hsq : wordPow p (2 * q) = wordPow p q ++ wordPow p q := by
    rw [two_mul, wordPow_add]
  rw [hsq] at heq
  have hεne : ε ≠ [] := by
    intro hnil
    rw [hnil] at hM
    have : 0 < 2 ^ m := by positivity
    simp only [List.length_nil] at hM
    omega
  exact compPairWord_not_square hL hne hεne (wordPow p q) heq

/-! ### Exact Thue–Morse Overlap-Freeness, Cube-Freeness, & Non-Sturmianness -/

theorem thueMorseBits_length (n : ℕ) : (thueMorseBits n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [thueMorseBits, List.length_append, List.length_map, ih, pow_succ]
    ring

theorem thueMorseWord_succ_eq_compPair (A B : List Circuit) (n : ℕ) :
    thueMorseWord A B (n + 1) = compPairWord A B (thueMorseBits n) := by
  rw [thueMorseWord, thueMorseBits, compPairWord, blockWord_append]

private theorem tmMorph_append (u v : List Bool) :
    tmMorph (u ++ v) = tmMorph u ++ tmMorph v := by
  induction u with
  | nil => rfl
  | cons b rest ih => simp [tmMorph, ih]

private theorem tmMorph_map_not (u : List Bool) :
    tmMorph (u.map (!·)) = (tmMorph u).map (!·) := by
  induction u with
  | nil => rfl
  | cons b rest ih => simp [tmMorph, ih]

private theorem thueMorseBits_succ_eq_morph (n : ℕ) :
    thueMorseBits (n + 1) = tmMorph (thueMorseBits n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc thueMorseBits (n + 2)
        = thueMorseBits (n + 1) ++ (thueMorseBits (n + 1)).map (!·) := rfl
      _ = tmMorph (thueMorseBits n) ++ (tmMorph (thueMorseBits n)).map (!·) := by rw [ih]
      _ = tmMorph (thueMorseBits n) ++ tmMorph ((thueMorseBits n).map (!·)) := by rw [tmMorph_map_not]
      _ = tmMorph (thueMorseBits n ++ (thueMorseBits n).map (!·)) := (tmMorph_append _ _).symm
      _ = tmMorph (thueMorseBits (n + 1)) := rfl

private theorem tmMorph_length (w : List Bool) : (tmMorph w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons b rest ih => simp [tmMorph, ih]; omega

private theorem tmMorph_getD_even (w : List Bool) :
    ∀ k < w.length, (tmMorph w).getD (2 * k) false = w.getD k false := by
  induction w with
  | nil => intro k hk; simp at hk
  | cons b rest ih =>
    intro k hk
    cases k with
    | zero => rfl
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      have hidx : 2 * (k' + 1) = (2 * k') + 2 := by omega
      rw [hidx]
      exact ih k' hk'

private theorem tmMorph_getD_odd (w : List Bool) :
    ∀ k < w.length, (tmMorph w).getD (2 * k + 1) false = !(w.getD k false) := by
  induction w with
  | nil => intro k hk; simp at hk
  | cons b rest ih =>
    intro k hk
    cases k with
    | zero => rfl
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      have hidx : 2 * (k' + 1) + 1 = (2 * k' + 1) + 2 := by omega
      rw [hidx]
      exact ih k' hk'

private theorem bool_eq_of_eq_not {a b c : Bool} (h1 : a = (!b)) (h2 : (!a) = c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp at h1 h2 ⊢

private theorem tmMorph_overlap_reflect (w : List Bool) (h : HasOverlap (tmMorph w)) :
    HasOverlap w := by
  obtain ⟨i, p, hp, hlen, heq⟩ := h
  rw [tmMorph_length] at hlen
  rcases Nat.even_or_odd p with ⟨q, hpq⟩ | ⟨q, hpq⟩
  · -- Case 1: p = 2 * q (even), q > 0
    have hq : 0 < q := by omega
    rcases Nat.even_or_odd i with ⟨m, him⟩ | ⟨m, him⟩
    · -- Subcase 1a: i = 2 * m (even)
      refine ⟨m, q, hq, by omega, fun r hr => ?_⟩
      have h2r := heq (2 * r) (by omega)
      have e1 : i + 2 * r = 2 * (m + r) := by omega
      have e2 : i + p + 2 * r = 2 * (m + q + r) := by omega
      rw [e1, e2, tmMorph_getD_even w (m + r) (by omega),
        tmMorph_getD_even w (m + q + r) (by omega)] at h2r
      exact h2r
    · -- Subcase 1b: i = 2 * m + 1 (odd)
      refine ⟨m, q, hq, by omega, fun r hr => ?_⟩
      cases r with
      | zero =>
        have h0 := heq 0 (by omega)
        have e1 : i + 0 = 2 * m + 1 := by omega
        have e2 : i + p + 0 = 2 * (m + q) + 1 := by omega
        rw [e1, e2, tmMorph_getD_odd w m (by omega),
          tmMorph_getD_odd w (m + q) (by omega)] at h0
        simpa using congrArg (!·) h0
      | succ r' =>
        have h2r := heq (2 * r' + 1) (by omega)
        have e1 : i + (2 * r' + 1) = 2 * (m + (r' + 1)) := by omega
        have e2 : i + p + (2 * r' + 1) = 2 * (m + q + (r' + 1)) := by omega
        rw [e1, e2, tmMorph_getD_even w (m + (r' + 1)) (by omega),
          tmMorph_getD_even w (m + q + (r' + 1)) (by omega)] at h2r
        exact h2r
  · -- Case 2: p = 2 * q + 1 (odd)
    by_cases hq0 : q = 0
    · -- Subcase 2a: p = 1 => triple in tmMorph w, impossible!
      have h0 := heq 0 (by omega)
      have h1 := heq 1 (by omega)
      rcases Nat.even_or_odd i with ⟨m, him⟩ | ⟨m, him⟩
      · have e0 : i + 0 = 2 * m := by omega
        have e1 : i + p + 0 = 2 * m + 1 := by omega
        rw [e0, e1, tmMorph_getD_even w m (by omega), tmMorph_getD_odd w m (by omega)] at h0
        cases hval : w.getD m false <;> simp at h0
      · have e0 : i + 1 = 2 * (m + 1) := by omega
        have e1 : i + p + 1 = 2 * (m + 1) + 1 := by omega
        rw [e0, e1, tmMorph_getD_even w (m + 1) (by omega),
          tmMorph_getD_odd w (m + 1) (by omega)] at h1
        cases hval : w.getD (m + 1) false <;> simp at h1
    · by_cases hq1 : q = 1
      · -- Subcase 2b: p = 3 => direct contradiction in w!
        rcases Nat.even_or_odd i with ⟨m, him⟩ | ⟨m, him⟩
        · have h0 := heq 0 (by omega)
          have h1 := heq 1 (by omega)
          have h2 := heq 2 (by omega)
          rw [show i + 0 = 2 * m by omega, show i + p + 0 = 2 * (m + 1) + 1 by omega,
            tmMorph_getD_even w m (by omega), tmMorph_getD_odd w (m + 1) (by omega)] at h0
          rw [show i + 1 = 2 * m + 1 by omega, show i + p + 1 = 2 * (m + 2) by omega,
            tmMorph_getD_odd w m (by omega), tmMorph_getD_even w (m + 2) (by omega)] at h1
          rw [show i + 2 = 2 * (m + 1) by omega, show i + p + 2 = 2 * (m + 2) + 1 by omega,
            tmMorph_getD_even w (m + 1) (by omega), tmMorph_getD_odd w (m + 2) (by omega)] at h2
          have heq12 : w.getD (m + 1) false = w.getD (m + 2) false := bool_eq_of_eq_not h0 h1
          rw [heq12] at h2
          cases hval : w.getD (m + 2) false <;> simp at h2
        · have h1 := heq 1 (by omega)
          have h2 := heq 2 (by omega)
          have h3 := heq 3 (by omega)
          rw [show i + 1 = 2 * (m + 1) by omega, show i + p + 1 = 2 * (m + 2) + 1 by omega,
            tmMorph_getD_even w (m + 1) (by omega), tmMorph_getD_odd w (m + 2) (by omega)] at h1
          rw [show i + 2 = 2 * (m + 1) + 1 by omega, show i + p + 2 = 2 * (m + 3) by omega,
            tmMorph_getD_odd w (m + 1) (by omega), tmMorph_getD_even w (m + 3) (by omega)] at h2
          rw [show i + 3 = 2 * (m + 2) by omega, show i + p + 3 = 2 * (m + 3) + 1 by omega,
            tmMorph_getD_even w (m + 2) (by omega), tmMorph_getD_odd w (m + 3) (by omega)] at h3
          have heq23 : w.getD (m + 2) false = w.getD (m + 3) false := bool_eq_of_eq_not h1 h2
          rw [heq23] at h3
          cases hval : w.getD (m + 3) false <;> simp at h3
      · -- Subcase 2c: q ≥ 2 (p ≥ 5) => yields a triple (overlap with period 1) in w!
        have hq2 : 2 ≤ q := by omega
        rcases Nat.even_or_odd i with ⟨m, him⟩ | ⟨m, him⟩
        · have h0 := heq 0 (by omega)
          have h1 := heq 1 (by omega)
          have h2 := heq 2 (by omega)
          have h3 := heq 3 (by omega)
          rw [show i + 0 = 2 * m by omega, show i + p + 0 = 2 * (m + q) + 1 by omega,
            tmMorph_getD_even w m (by omega), tmMorph_getD_odd w (m + q) (by omega)] at h0
          rw [show i + 1 = 2 * m + 1 by omega, show i + p + 1 = 2 * (m + q + 1) by omega,
            tmMorph_getD_odd w m (by omega), tmMorph_getD_even w (m + q + 1) (by omega)] at h1
          rw [show i + 2 = 2 * (m + 1) by omega, show i + p + 2 = 2 * (m + q + 1) + 1 by omega,
            tmMorph_getD_even w (m + 1) (by omega), tmMorph_getD_odd w (m + q + 1) (by omega)] at h2
          rw [show i + 3 = 2 * (m + 1) + 1 by omega, show i + p + 3 = 2 * (m + q + 2) by omega,
            tmMorph_getD_odd w (m + 1) (by omega), tmMorph_getD_even w (m + q + 2) (by omega)] at h3
          have ha := bool_eq_of_eq_not h0 h1
          have hb := bool_eq_of_eq_not h2 h3
          refine ⟨m + q, 1, by omega, by omega, fun j hj => ?_⟩
          have hjcases : j = 0 ∨ j = 1 := by omega
          rcases hjcases with rfl | rfl
          · simpa using ha
          · simpa [Nat.add_assoc] using hb
        · have h1 := heq 1 (by omega)
          have h2 := heq 2 (by omega)
          have h3 := heq 3 (by omega)
          have h4 := heq 4 (by omega)
          rw [show i + 1 = 2 * (m + 1) by omega, show i + p + 1 = 2 * (m + q + 1) + 1 by omega,
            tmMorph_getD_even w (m + 1) (by omega), tmMorph_getD_odd w (m + q + 1) (by omega)] at h1
          rw [show i + 2 = 2 * (m + 1) + 1 by omega, show i + p + 2 = 2 * (m + q + 2) by omega,
            tmMorph_getD_odd w (m + 1) (by omega), tmMorph_getD_even w (m + q + 2) (by omega)] at h2
          rw [show i + 3 = 2 * (m + 2) by omega, show i + p + 3 = 2 * (m + q + 2) + 1 by omega,
            tmMorph_getD_even w (m + 2) (by omega), tmMorph_getD_odd w (m + q + 2) (by omega)] at h3
          rw [show i + 4 = 2 * (m + 2) + 1 by omega, show i + p + 4 = 2 * (m + q + 3) by omega,
            tmMorph_getD_odd w (m + 2) (by omega), tmMorph_getD_even w (m + q + 3) (by omega)] at h4
          have ha := bool_eq_of_eq_not h1 h2
          have hb := bool_eq_of_eq_not h3 h4
          refine ⟨m + q + 1, 1, by omega, by omega, fun j hj => ?_⟩
          have hjcases : j = 0 ∨ j = 1 := by omega
          rcases hjcases with rfl | rfl
          · simpa using ha
          · simpa [Nat.add_assoc] using hb

/-- **Thue–Morse Overlap-Freeness (`thueMorseBits_overlap_free`):**
For EVERY `n : ℕ`, `thueMorseBits n` has NO overlap (`¬ HasOverlap (thueMorseBits n)`). -/
theorem thueMorseBits_overlap_free (n : ℕ) : ¬ HasOverlap (thueMorseBits n) := by
  induction n with
  | zero =>
    rintro ⟨i, p, hp, hlen, -⟩
    simp [thueMorseBits] at hlen
    omega
  | succ n ih =>
    intro h
    rw [thueMorseBits_succ_eq_morph] at h
    exact ih (tmMorph_overlap_reflect _ h)

private theorem list_getD_append_left {α : Type*} (d : α) (u v : List α) {i : ℕ} (hi : i < u.length) :
    (u ++ v).getD i d = u.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem list_getD_append_right {α : Type*} (d : α) (u v : List α) {i : ℕ} (hi : u.length ≤ i) :
    (u ++ v).getD i d = v.getD (i - u.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

/-- **Thue–Morse Cube-Freeness (`thueMorseBits_cube_free`):**
For EVERY `n : ℕ`, `thueMorseBits n` contains NO nonempty cube `u ++ u ++ u` anywhere! -/
theorem thueMorseBits_cube_free (n : ℕ) :
    ∀ (pre suf u : List Bool), u ≠ [] → thueMorseBits n ≠ pre ++ u ++ u ++ u ++ suf := by
  intro pre suf u hne heq
  apply thueMorseBits_overlap_free n
  have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hne
  refine ⟨pre.length, u.length, hu_pos, ?_, fun j hj => ?_⟩
  · rw [heq]
    simp only [List.length_append]
    omega
  · rw [heq]
    have hassoc : pre ++ u ++ u ++ u ++ suf = pre ++ (u ++ (u ++ (u ++ suf))) := by
      simp [List.append_assoc]
    rw [hassoc]
    rw [list_getD_append_right false pre _ (by omega),
      list_getD_append_right false pre _ (by omega)]
    have hs1 : pre.length + j - pre.length = j := by omega
    have hs2 : pre.length + u.length + j - pre.length = u.length + j := by omega
    rw [hs1, hs2]
    rcases lt_or_eq_of_le hj with hlt | rfl
    · rw [list_getD_append_left false u _ hlt,
        list_getD_append_right false u _ (by omega),
        show u.length + j - u.length = j by omega,
        list_getD_append_left false u _ hlt]
    · rw [list_getD_append_right false u _ le_rfl, Nat.sub_self,
        list_getD_append_left false u _ hu_pos,
        list_getD_append_right false u _ (by omega),
        show u.length + u.length - u.length = u.length by omega,
        list_getD_append_right false u _ le_rfl, Nat.sub_self,
        list_getD_append_left false u _ hu_pos]

private theorem thueMorseBits_prefix_le :
    ∀ {m n : ℕ}, m ≤ n → ∃ suf, thueMorseBits n = thueMorseBits m ++ suf := by
  intro m n hle
  induction hle with
  | refl => exact ⟨[], (List.append_nil _).symm⟩
  | @step k _ ih =>
    rcases ih with ⟨suf, hsuf⟩
    refine ⟨suf ++ (thueMorseBits k).map (!·), ?_⟩
    simp only [thueMorseBits, hsuf, List.append_assoc]

/-- **Thue–Morse Non-Sturmian / Non-Christoffel Certificate (`thueMorseBits_non_sturmian`):**
For EVERY `n ≥ 3`, `thueMorseBits n` contains BOTH `[false, false]` AND `[true, true]` as
contiguous factors (violating Sturmian/Christoffel `1`-balancedness since
`|[true, true].count true - [false, false].count true| = 2 > 1`)! -/
theorem thueMorseBits_non_sturmian {n : ℕ} (hn : 3 ≤ n) :
    (∃ pre suf, thueMorseBits n = pre ++ [false, false] ++ suf) ∧
    (∃ pre suf, thueMorseBits n = pre ++ [true, true] ++ suf) ∧
    ([true, true].count true - [false, false].count true = 2) := by
  obtain ⟨suf, hsuf⟩ := thueMorseBits_prefix_le hn
  have h3 : thueMorseBits 3 = [false, true, true, false, true, false, false, true] := by decide
  rw [h3] at hsuf
  refine ⟨⟨[false, true, true, false, true], [true] ++ suf, ?_⟩,
    ⟨[false], [false, true, false, false, true] ++ suf, ?_⟩, by decide⟩
  · simpa [List.append_assoc] using hsuf
  · simpa [List.append_assoc] using hsuf

/-- **Circuit-Level Non-Powerness of Thue–Morse (`thueMorseWord_not_power`):**
For EVERY `n ≥ 1` and ANY pair `A, B` with `A.length = B.length = 2^t` and `A ≠ B`,
`thueMorseWord A B n` is NOT ANY nontrivial periodic power `wordPow p r` (`r ≥ 2`)! -/
theorem thueMorseWord_not_power {A B : List Circuit} {t n : ℕ}
    (hAL : A.length = 2 ^ t) (hBL : B.length = 2 ^ t) (hne : A ≠ B) (hn : 1 ≤ n) :
    ∀ (p : List Circuit) (r : ℕ), 2 ≤ r → thueMorseWord A B n ≠ wordPow p r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [thueMorseWord_succ_eq_compPair]
  exact compPairWord_not_power_of_pow2 hAL hBL hne (thueMorseBits_length m)

/-! ### Bounded-Discrepancy & Unrestricted Exclusion Engines for `compPairWord` & `thueMorseWord` -/

/-- **Pillar 2 Flagship — Universal `O(log K)` Aperiodic Complemented-Pair Bounded-Discrepancy Ban:**
Excludes EVERY cycle `A_pre ++ compPairWord A B ε ++ B_suf` across ALL `2^M` bitstrings `ε`
simultaneously on EVERY signature `(K, S)` (convergent OR non-convergent!) using ONE `ε`-independent
threshold! -/
theorem compPair_bounded_disc_no_cycle
    {A B A_pre B_suf : List Circuit} {ε : List Bool} {Bdisc x : ℕ} {G : ℤ}
    (hG : 0 < G)
    (hK : circuitOdds A = circuitOdds B) (hS : circuitSteps A = circuitSteps B)
    (hM : 1 ≤ ε.length)
    (hne : A_pre ++ compPairWord A B ε ++ B_suf ≠ [])
    (hup : 2 ^ circuitSteps (A_pre ++ compPairWord A B ε ++ B_suf) ≤
      2 * 3 ^ circuitOdds (A_pre ++ compPairWord A B ε ++ B_suf))
    (hgap : (3 : ℤ) ^ circuitOdds (A_pre ++ compPairWord A B ε ++ B_suf) ≤
      G * |cutDenZ (A_pre ++ compPairWord A B ε ++ B_suf)|)
    (hdisc : PrefixDiscrepancyLe24 (circuitOdds (A_pre ++ compPairWord A B ε ++ B_suf))
      (circuitSteps (A_pre ++ compPairWord A B ε ++ B_suf)) Bdisc (B_suf ++ A_pre))
    (hnonvan :
      (cutDenZ A < 0 ∧ 0 < min (circuitOffset A : ℤ) (circuitOffset B : ℤ)) ∨
      (0 < cutDenZ A ∧ max (circuitOffset A : ℤ) (circuitOffset B : ℤ) < cutDenZ A) ∨
      (x ≠ 1 ∧ 0 < cutDenZ A ∧
        max (circuitOffset A : ℤ) (circuitOffset B : ℤ) < 6174023680 * cutDenZ A))
    (hthresh :
      G * (|cutDenZ A| * (circuitOdds (A_pre ++ compPairWord A B ε ++ B_suf) : ℤ) +
          max (circuitOffset A : ℤ) (circuitOffset B : ℤ)) *
        (((2 : ℤ) ^ circuitSteps A) ^ ε.length + ((3 : ℤ) ^ circuitOdds A) ^ ε.length) *
        (2 : ℤ) ^ (Bdisc + 1) < (3 : ℤ) ^ (2 * ε.length * circuitOdds A)) :
    ¬ CircuitPath x (A_pre ++ compPairWord A B ε ++ B_suf) x := by
  obtain ⟨hGpos, hKT, -, hD, hC, hC0_lo, hC0_hi, -⟩ := compPairWord_geom_dvd_gcd hK hS ε hM
  set a : ℤ := (2 : ℤ) ^ circuitSteps A
  set b : ℤ := (3 : ℤ) ^ circuitOdds A
  set M : ℕ := ε.length
  set S_ab : ℤ := a ^ M + b ^ M
  set D₀ : ℤ := cutDenZ A * S_ab
  set C₀ : ℤ := b ^ M * (circuitOffset A : ℤ) + a ^ M * (circuitOffset B : ℤ) -
    cutDenZ A * ((circuitOffset B : ℤ) - (circuitOffset A : ℤ)) * bitWeight a b ε
  have hSab_pos : 0 < S_ab := by dsimp only [S_ab, a, b]; positivity
  have hC0_nonneg : 0 ≤ C₀ := by
    have hm0 : 0 ≤ min (circuitOffset A : ℤ) (circuitOffset B : ℤ) :=
      le_min (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    nlinarith
  have hnv : (D₀ < 0 ∧ 0 < C₀) ∨ (0 < D₀ ∧ C₀ < D₀) ∨ (x ≠ 1 ∧ 0 < D₀ ∧ C₀ < 6174023680 * D₀) := by
    rcases hnonvan with ⟨hDA, hm⟩ | ⟨hDA, hM_lt⟩ | ⟨nx, hDA, hM_lt⟩
    · left
      exact ⟨mul_neg_of_neg_of_pos hDA hSab_pos, lt_of_lt_of_le (mul_pos hm hSab_pos) hC0_lo⟩
    · right; left
      refine ⟨mul_pos hDA hSab_pos, lt_of_le_of_lt hC0_hi ?_⟩
      exact mul_lt_mul_of_pos_right hM_lt hSab_pos
    · right; right
      refine ⟨nx, mul_pos hDA hSab_pos, lt_of_le_of_lt hC0_hi ?_⟩
      have := mul_lt_mul_of_pos_right hM_lt hSab_pos
      dsimp only [D₀]; linarith
  have hD0_abs : |D₀| = |cutDenZ A| * S_ab := by
    dsimp only [D₀]; rw [abs_mul, abs_of_pos hSab_pos]
  have hC0_abs : |C₀| ≤ max (circuitOffset A : ℤ) (circuitOffset B : ℤ) * S_ab := by
    rwa [abs_of_nonneg hC0_nonneg]
  have hth' : G * (|D₀| * (circuitOdds (A_pre ++ compPairWord A B ε ++ B_suf) : ℤ) + |C₀|) *
      (2 : ℤ) ^ (Bdisc + 1) < (3 : ℤ) ^ circuitOdds (compPairWord A B ε) := by
    rw [hKT, hD0_abs]
    have hK0 : (0 : ℤ) ≤ (circuitOdds (A_pre ++ compPairWord A B ε ++ B_suf) : ℤ) :=
      Int.natCast_nonneg _
    have h2pos : (0 : ℤ) < (2 : ℤ) ^ (Bdisc + 1) := by positivity
    have hinner : |cutDenZ A| * S_ab * (circuitOdds (A_pre ++ compPairWord A B ε ++ B_suf) : ℤ) + |C₀| ≤
        (|cutDenZ A| * (circuitOdds (A_pre ++ compPairWord A B ε ++ B_suf) : ℤ) +
          max (circuitOffset A : ℤ) (circuitOffset B : ℤ)) * S_ab := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner hG.le) h2pos.le
    dsimp only [S_ab, a, b, M] at hmul
    linarith
  exact universal_reduced_subword_bounded_disc_no_cycle hG hD hC hne hup hgap hdisc hnv hth'

/-- **Simplified Expanding-Pair `O(log K)` Bounded-Discrepancy Ban (ZERO `x_min` Floor!):**
When `cutDenZ A < 0` (`2^S(A) < 3^K(A)`), `a^M + b^M ≤ 2 * 3^(M * K(A))`, so canceling `3^(M * K(A))`
yields the clean `ε`-free condition
`G * (|cutDenZ A| * K + max(C(A), C(B))) * 2^(Bdisc + 2) < 3^(M * K(A))`! -/
theorem compPair_expanding_bounded_disc_no_cycle
    {A B A_pre B_suf : List Circuit} {ε : List Bool} {Bdisc x : ℕ} {G : ℤ}
    (hG : 0 < G)
    (hK : circuitOdds A = circuitOdds B) (hS : circuitSteps A = circuitSteps B)
    (hM : 1 ≤ ε.length)
    (hDA : cutDenZ A < 0) (hminC : 0 < min (circuitOffset A : ℤ) (circuitOffset B : ℤ))
    (hne : A_pre ++ compPairWord A B ε ++ B_suf ≠ [])
    (hup : 2 ^ circuitSteps (A_pre ++ compPairWord A B ε ++ B_suf) ≤
      2 * 3 ^ circuitOdds (A_pre ++ compPairWord A B ε ++ B_suf))
    (hgap : (3 : ℤ) ^ circuitOdds (A_pre ++ compPairWord A B ε ++ B_suf) ≤
      G * |cutDenZ (A_pre ++ compPairWord A B ε ++ B_suf)|)
    (hdisc : PrefixDiscrepancyLe24 (circuitOdds (A_pre ++ compPairWord A B ε ++ B_suf))
      (circuitSteps (A_pre ++ compPairWord A B ε ++ B_suf)) Bdisc (B_suf ++ A_pre))
    (hthresh :
      G * (|cutDenZ A| * (circuitOdds (A_pre ++ compPairWord A B ε ++ B_suf) : ℤ) +
          max (circuitOffset A : ℤ) (circuitOffset B : ℤ)) *
        (2 : ℤ) ^ (Bdisc + 2) < (3 : ℤ) ^ (ε.length * circuitOdds A)) :
    ¬ CircuitPath x (A_pre ++ compPairWord A B ε ++ B_suf) x := by
  apply compPair_bounded_disc_no_cycle hG hK hS hM hne hup hgap hdisc (Or.inl ⟨hDA, hminC⟩)
  have hab : ((2 : ℤ) ^ circuitSteps A) ≤ (3 : ℤ) ^ circuitOdds A := by
    unfold cutDenZ at hDA; linarith
  have hpow_le : ((2 : ℤ) ^ circuitSteps A) ^ ε.length ≤ ((3 : ℤ) ^ circuitOdds A) ^ ε.length :=
    pow_le_pow_left₀ (by positivity) hab ε.length
  have hsum_le : ((2 : ℤ) ^ circuitSteps A) ^ ε.length + ((3 : ℤ) ^ circuitOdds A) ^ ε.length ≤
      2 * (3 : ℤ) ^ (ε.length * circuitOdds A) := by
    have hb : ((3 : ℤ) ^ circuitOdds A) ^ ε.length = (3 : ℤ) ^ (ε.length * circuitOdds A) := by
      rw [← pow_mul, Nat.mul_comm]
    linarith
  have h3pos : (0 : ℤ) < (3 : ℤ) ^ (ε.length * circuitOdds A) := by positivity
  have hfactor : (3 : ℤ) ^ (2 * ε.length * circuitOdds A) =
      (3 : ℤ) ^ (ε.length * circuitOdds A) * (3 : ℤ) ^ (ε.length * circuitOdds A) := by
    rw [← pow_add]; congr 1; ring
  have h2pow : (2 : ℤ) ^ (Bdisc + 2) = 2 * (2 : ℤ) ^ (Bdisc + 1) := by
    rw [show Bdisc + 2 = (Bdisc + 1) + 1 by omega, pow_succ']
  have hfac0 : 0 ≤ G * (|cutDenZ A| * (circuitOdds (A_pre ++ compPairWord A B ε ++ B_suf) : ℤ) +
      max (circuitOffset A : ℤ) (circuitOffset B : ℤ)) := by
    have hK0 : (0 : ℤ) ≤ (circuitOdds (A_pre ++ compPairWord A B ε ++ B_suf) : ℤ) :=
      Int.natCast_nonneg _
    have hM0 : (0 : ℤ) ≤ max (circuitOffset A : ℤ) (circuitOffset B : ℤ) :=
      le_trans (Int.natCast_nonneg _) (le_max_left _ _)
    have : 0 ≤ |cutDenZ A| * (circuitOdds (A_pre ++ compPairWord A B ε ++ B_suf) : ℤ) +
        max (circuitOffset A : ℤ) (circuitOffset B : ℤ) := by
      have : 0 ≤ |cutDenZ A| * (circuitOdds (A_pre ++ compPairWord A B ε ++ B_suf) : ℤ) :=
        mul_nonneg (abs_nonneg _) hK0
      linarith
    exact mul_nonneg hG.le this
  calc G * (|cutDenZ A| * (circuitOdds (A_pre ++ compPairWord A B ε ++ B_suf) : ℤ) +
        max (circuitOffset A : ℤ) (circuitOffset B : ℤ)) *
        (((2 : ℤ) ^ circuitSteps A) ^ ε.length + ((3 : ℤ) ^ circuitOdds A) ^ ε.length) *
        (2 : ℤ) ^ (Bdisc + 1)
      ≤ G * (|cutDenZ A| * (circuitOdds (A_pre ++ compPairWord A B ε ++ B_suf) : ℤ) +
          max (circuitOffset A : ℤ) (circuitOffset B : ℤ)) *
          (2 * (3 : ℤ) ^ (ε.length * circuitOdds A)) * (2 : ℤ) ^ (Bdisc + 1) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le hfac0) (by positivity)
    _ = (G * (|cutDenZ A| * (circuitOdds (A_pre ++ compPairWord A B ε ++ B_suf) : ℤ) +
          max (circuitOffset A : ℤ) (circuitOffset B : ℤ)) * (2 : ℤ) ^ (Bdisc + 2)) *
          (3 : ℤ) ^ (ε.length * circuitOdds A) := by rw [h2pow]; ring
    _ < (3 : ℤ) ^ (ε.length * circuitOdds A) * (3 : ℤ) ^ (ε.length * circuitOdds A) :=
        mul_lt_mul_of_pos_right hthresh h3pos
    _ = (3 : ℤ) ^ (2 * ε.length * circuitOdds A) := hfactor.symm

/-- **Pillar 2 Flagship — Cube-Free Non-Sturmian Thue–Morse Subword Ban (`thueMorse_aperiodic_subword_no_cycle`):**
NO bounded-discrepancy Collatz cycle on ANY signature `(K, S)` can contain the cube-free
Thue–Morse word `thueMorseWord A B (n + 1)` anywhere in its period once `2^n * K(A) > O(log K + B)`! -/
theorem thueMorse_aperiodic_subword_no_cycle
    {A B A_pre B_suf : List Circuit} {n Bdisc x : ℕ} {G : ℤ}
    (hG : 0 < G)
    (hK : circuitOdds A = circuitOdds B) (hS : circuitSteps A = circuitSteps B)
    (hne : A_pre ++ thueMorseWord A B (n + 1) ++ B_suf ≠ [])
    (hup : 2 ^ circuitSteps (A_pre ++ thueMorseWord A B (n + 1) ++ B_suf) ≤
      2 * 3 ^ circuitOdds (A_pre ++ thueMorseWord A B (n + 1) ++ B_suf))
    (hgap : (3 : ℤ) ^ circuitOdds (A_pre ++ thueMorseWord A B (n + 1) ++ B_suf) ≤
      G * |cutDenZ (A_pre ++ thueMorseWord A B (n + 1) ++ B_suf)|)
    (hdisc : PrefixDiscrepancyLe24 (circuitOdds (A_pre ++ thueMorseWord A B (n + 1) ++ B_suf))
      (circuitSteps (A_pre ++ thueMorseWord A B (n + 1) ++ B_suf)) Bdisc (B_suf ++ A_pre))
    (hnonvan :
      (cutDenZ A < 0 ∧ 0 < min (circuitOffset A : ℤ) (circuitOffset B : ℤ)) ∨
      (0 < cutDenZ A ∧ max (circuitOffset A : ℤ) (circuitOffset B : ℤ) < cutDenZ A) ∨
      (x ≠ 1 ∧ 0 < cutDenZ A ∧
        max (circuitOffset A : ℤ) (circuitOffset B : ℤ) < 6174023680 * cutDenZ A))
    (hthresh :
      G * (|cutDenZ A| * (circuitOdds (A_pre ++ thueMorseWord A B (n + 1) ++ B_suf) : ℤ) +
          max (circuitOffset A : ℤ) (circuitOffset B : ℤ)) *
        (((2 : ℤ) ^ circuitSteps A) ^ (2 ^ n) + ((3 : ℤ) ^ circuitOdds A) ^ (2 ^ n)) *
        (2 : ℤ) ^ (Bdisc + 1) < (3 : ℤ) ^ (2 * 2 ^ n * circuitOdds A)) :
    ¬ CircuitPath x (A_pre ++ thueMorseWord A B (n + 1) ++ B_suf) x := by
  rw [thueMorseWord_succ_eq_compPair] at hne hup hgap hdisc hthresh ⊢
  have hlen := thueMorseBits_length n
  have hM : 1 ≤ (thueMorseBits n).length := by rw [hlen]; exact Nat.one_le_two_pow
  apply compPair_bounded_disc_no_cycle hG hK hS hM hne hup hgap hdisc hnonvan
  simpa only [hlen] using hthresh

/-- **Pillar 2 Flagship — Universal COMPLETELY UNRESTRICTED Aperiodic Complemented-Pair Ban:**
Excludes EVERY cycle `A_pre ++ compPairWord A B ε ++ B_suf` across ALL `2^M` bitstrings `ε`
with ZERO flatness, ZERO rise/fall cap, and ZERO discrepancy cap! -/
theorem compPair_unrestricted_no_cycle
    {A B A_pre B_suf : List Circuit} {ε : List Bool} {x : ℕ} {G : ℤ}
    (hG : 0 < G)
    (hK : circuitOdds A = circuitOdds B) (hS : circuitSteps A = circuitSteps B)
    (hM : 1 ≤ ε.length)
    (hne : A_pre ++ compPairWord A B ε ++ B_suf ≠ [])
    (hgap : (3 : ℤ) ^ circuitOdds (A_pre ++ compPairWord A B ε ++ B_suf) ≤
      G * |cutDenZ (A_pre ++ compPairWord A B ε ++ B_suf)|)
    (hnonvan :
      (cutDenZ A < 0 ∧ 0 < min (circuitOffset A : ℤ) (circuitOffset B : ℤ)) ∨
      (0 < cutDenZ A ∧ max (circuitOffset A : ℤ) (circuitOffset B : ℤ) < cutDenZ A) ∨
      (x ≠ 1 ∧ 0 < cutDenZ A ∧
        max (circuitOffset A : ℤ) (circuitOffset B : ℤ) < 6174023680 * cutDenZ A))
    (hthresh :
      G * (|cutDenZ A| + 2 * max (circuitOffset A : ℤ) (circuitOffset B : ℤ)) *
        (((2 : ℤ) ^ circuitSteps A) ^ ε.length + ((3 : ℤ) ^ circuitOdds A) ^ ε.length) *
        (2 : ℤ) ^ (circuitSteps (A_pre ++ compPairWord A B ε ++ B_suf) -
          circuitOdds (A_pre ++ compPairWord A B ε ++ B_suf)) <
      2 * (2 : ℤ) ^ (2 * ε.length * circuitSteps A - 2 * ε.length * circuitOdds A) *
        (3 : ℤ) ^ (2 * ε.length * circuitOdds A)) :
    ¬ CircuitPath x (A_pre ++ compPairWord A B ε ++ B_suf) x := by
  obtain ⟨-, hKT, hST, hD, hC, hC0_lo, hC0_hi, -⟩ := compPairWord_geom_dvd_gcd hK hS ε hM
  set a : ℤ := (2 : ℤ) ^ circuitSteps A
  set b : ℤ := (3 : ℤ) ^ circuitOdds A
  set M : ℕ := ε.length
  set S_ab : ℤ := a ^ M + b ^ M
  set D₀ : ℤ := cutDenZ A * S_ab
  set C₀ : ℤ := b ^ M * (circuitOffset A : ℤ) + a ^ M * (circuitOffset B : ℤ) -
    cutDenZ A * ((circuitOffset B : ℤ) - (circuitOffset A : ℤ)) * bitWeight a b ε
  have hSab_pos : 0 < S_ab := by dsimp only [S_ab, a, b]; positivity
  have hC0_nonneg : 0 ≤ C₀ := by
    have hm0 : 0 ≤ min (circuitOffset A : ℤ) (circuitOffset B : ℤ) :=
      le_min (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    nlinarith
  have hnv : (D₀ < 0 ∧ 0 < C₀) ∨ (0 < D₀ ∧ C₀ < D₀) ∨ (x ≠ 1 ∧ 0 < D₀ ∧ C₀ < 6174023680 * D₀) := by
    rcases hnonvan with ⟨hDA, hm⟩ | ⟨hDA, hM_lt⟩ | ⟨nx, hDA, hM_lt⟩
    · left
      exact ⟨mul_neg_of_neg_of_pos hDA hSab_pos, lt_of_lt_of_le (mul_pos hm hSab_pos) hC0_lo⟩
    · right; left
      refine ⟨mul_pos hDA hSab_pos, lt_of_le_of_lt hC0_hi ?_⟩
      exact mul_lt_mul_of_pos_right hM_lt hSab_pos
    · right; right
      refine ⟨nx, mul_pos hDA hSab_pos, lt_of_le_of_lt hC0_hi ?_⟩
      have := mul_lt_mul_of_pos_right hM_lt hSab_pos
      dsimp only [D₀]; linarith
  have hD0_abs : |D₀| = |cutDenZ A| * S_ab := by
    dsimp only [D₀]; rw [abs_mul, abs_of_pos hSab_pos]
  have hC0_abs : |C₀| ≤ max (circuitOffset A : ℤ) (circuitOffset B : ℤ) * S_ab := by
    rwa [abs_of_nonneg hC0_nonneg]
  have hth' : G * (|D₀| + 2 * |C₀|) *
      (2 : ℤ) ^ (circuitSteps (A_pre ++ compPairWord A B ε ++ B_suf) -
        circuitOdds (A_pre ++ compPairWord A B ε ++ B_suf)) <
      2 * (2 : ℤ) ^ (circuitSteps (compPairWord A B ε) - circuitOdds (compPairWord A B ε)) *
        (3 : ℤ) ^ circuitOdds (compPairWord A B ε) := by
    rw [hKT, hST, hD0_abs]
    have hinner : |cutDenZ A| * S_ab + 2 * |C₀| ≤
        (|cutDenZ A| + 2 * max (circuitOffset A : ℤ) (circuitOffset B : ℤ)) * S_ab := by
      linarith
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner hG.le)
      (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ (circuitSteps (A_pre ++ compPairWord A B ε ++ B_suf) -
        circuitOdds (A_pre ++ compPairWord A B ε ++ B_suf)))
    dsimp only [S_ab, a, b, M] at hmul
    linarith
  exact universal_reduced_subword_unrestricted_no_cycle hG hD hC hne hgap hnv hth'

/-! ### Certified Same-Signature Pair Catalog -/

/-- Expanding `(4, 6)` pair (`D = -17 < 0`, `C ∈ {73, 103}`, ZERO `x_min` floor!). -/
def pairExp46A : List Circuit := [⟨3, 1⟩, ⟨1, 1⟩]
def pairExp46B : List Circuit := [⟨1, 1⟩, ⟨3, 1⟩]

/-- Near-`log₂ 3` expanding `(7, 11)` pair (`D = -139 < 0`, `C ∈ {3767, 4583}`, ZERO `x_min` floor!). -/
def pairExp711A : List Circuit := [⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩]
def pairExp711B : List Circuit := [⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩]

/-- Near-`log₂ 3` contracting `(5, 8)` pair (`D = +13 > 0`, `C ∈ {319, 421}`, `B = 1`!). -/
def pairCon58A : List Circuit := [⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩]
def pairCon58B : List Circuit := [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩]

/-- Strictly contracting high-excess `(2, 5)` pair (`D = +23 > 0`, `C ∈ {7, 11} < 23`, ZERO `x_min` floor!). -/
def pairScon25A : List Circuit := [⟨1, 2⟩, ⟨1, 1⟩]
def pairScon25B : List Circuit := [⟨1, 1⟩, ⟨1, 2⟩]

/-- Strictly contracting high-excess `(2, 6)` pair (`D = +55 > 0`, `C ∈ {7, 19} < 55`, ZERO `x_min` floor!). -/
def pairScon26A : List Circuit := [⟨1, 3⟩, ⟨1, 1⟩]
def pairScon26B : List Circuit := [⟨1, 1⟩, ⟨1, 3⟩]

/-- `3n - 1` 17-cycle rotation pair (`(7, 11)`, `D = -139 < 0`, `C ∈ {17*139, 41*139}`). -/
def pairExp17A : List Circuit := [⟨4, 1⟩, ⟨3, 3⟩]
def pairExp17B : List Circuit := [⟨3, 3⟩, ⟨4, 1⟩]

/-- **Certified Same-Signature Pair Catalog (`wave25a_pair_catalog`):**
Certifies `(K, S, D, C(A), C(B))`, `ValidWord`, equal length, distinctness, and non-vanishing for
all six aperiodic generator pairs. -/
theorem wave25a_pair_catalog :
    (ValidWord pairExp46A ∧ ValidWord pairExp46B ∧ pairExp46A ≠ pairExp46B ∧
      pairExp46A.length = 2 ∧ pairExp46B.length = 2 ∧
      circuitOdds pairExp46A = 4 ∧ circuitOdds pairExp46B = 4 ∧
      circuitSteps pairExp46A = 6 ∧ circuitSteps pairExp46B = 6 ∧
      cutDenZ pairExp46A = -17 ∧ circuitOffset pairExp46A = 73 ∧ circuitOffset pairExp46B = 103) ∧
    (ValidWord pairExp711A ∧ ValidWord pairExp711B ∧ pairExp711A ≠ pairExp711B ∧
      pairExp711A.length = 4 ∧ pairExp711B.length = 4 ∧
      circuitOdds pairExp711A = 7 ∧ circuitOdds pairExp711B = 7 ∧
      circuitSteps pairExp711A = 11 ∧ circuitSteps pairExp711B = 11 ∧
      cutDenZ pairExp711A = -139 ∧ circuitOffset pairExp711A = 3767 ∧ circuitOffset pairExp711B = 4583) ∧
    (ValidWord pairCon58A ∧ ValidWord pairCon58B ∧ pairCon58A ≠ pairCon58B ∧
      pairCon58A.length = 3 ∧ pairCon58B.length = 3 ∧
      circuitOdds pairCon58A = 5 ∧ circuitOdds pairCon58B = 5 ∧
      circuitSteps pairCon58A = 8 ∧ circuitSteps pairCon58B = 8 ∧
      cutDenZ pairCon58A = 13 ∧ circuitOffset pairCon58A = 319 ∧ circuitOffset pairCon58B = 421) ∧
    (ValidWord pairScon25A ∧ ValidWord pairScon25B ∧ pairScon25A ≠ pairScon25B ∧
      pairScon25A.length = 2 ∧ pairScon25B.length = 2 ∧
      circuitOdds pairScon25A = 2 ∧ circuitOdds pairScon25B = 2 ∧
      circuitSteps pairScon25A = 5 ∧ circuitSteps pairScon25B = 5 ∧
      cutDenZ pairScon25A = 23 ∧ circuitOffset pairScon25A = 11 ∧ circuitOffset pairScon25B = 7) ∧
    (ValidWord pairScon26A ∧ ValidWord pairScon26B ∧ pairScon26A ≠ pairScon26B ∧
      pairScon26A.length = 2 ∧ pairScon26B.length = 2 ∧
      circuitOdds pairScon26A = 2 ∧ circuitOdds pairScon26B = 2 ∧
      circuitSteps pairScon26A = 6 ∧ circuitSteps pairScon26B = 6 ∧
      cutDenZ pairScon26A = 55 ∧ circuitOffset pairScon26A = 19 ∧ circuitOffset pairScon26B = 7) ∧
    (ValidWord pairExp17A ∧ ValidWord pairExp17B ∧ pairExp17A ≠ pairExp17B ∧
      pairExp17A.length = 2 ∧ pairExp17B.length = 2 ∧
      circuitOdds pairExp17A = 7 ∧ circuitOdds pairExp17B = 7 ∧
      circuitSteps pairExp17A = 11 ∧ circuitSteps pairExp17B = 11 ∧
      cutDenZ pairExp17A = -139 ∧ circuitOffset pairExp17A = 2363 ∧ circuitOffset pairExp17B = 5699) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩⟩

/-! ### Pure-Rational All-`K` Unrestricted Linear-Density Aperiodic Exclusions (ZERO `K` Cap!) -/

private theorem poly9_lt_two_pow_div_1000_25a :
    ∀ n : ℕ, 190 ≤ n → ∀ r : ℕ, r < 1000 →
      ((1000 * n + r) ^ 9 + 1) * 1335 < 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro r hr
    have h1 : (1000 * 190 + r) ^ 9 ≤ 191000 ^ 9 := Nat.pow_le_pow_left (by omega) 9
    have hbase : (191000 ^ 9 + 1) * 1335 < 2 ^ 190 := by decide +kernel
    omega
  | succ k hk ih =>
    intro r hr
    have hprev := ih 999 (by norm_num)
    have hstep : (1000 * (k + 1) + r) ^ 9 + 1 ≤ 2 * ((1000 * k + 999) ^ 9 + 1) := by
      have hlin : 1000 * (k + 1) + r ≤ 1000 * k + 1999 := by omega
      have h9 : (1000 * (k + 1) + r) ^ 9 ≤ (1000 * k + 1999) ^ 9 := Nat.pow_le_pow_left hlin 9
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
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    omega

private theorem allK_aperiodic_rational_thresh {K S M coeff base thresh : ℕ}
    (hK : 190537 ≤ K) (hratio : 200 * S ≤ 317 * K) (hcoeff : coeff ≤ 1335)
    (hbase_pos : 0 < base)
    (hM : thresh * K ≤ 1000 * M) (hcert : 2 ^ 586 < base ^ thresh) :
    ((K : ℤ) ^ 9 + 1) * (coeff : ℤ) * (2 : ℤ) ^ (S - K) < (base : ℤ) ^ M := by
  have h1 : (K ^ 9 + 1) * coeff < 2 ^ (K / 1000) := by
    have h := poly9_lt_two_pow_div_1000_25a (K / 1000) (by omega) (K % 1000)
      (Nat.mod_lt K (by norm_num))
    rw [Nat.div_add_mod K 1000] at h
    have h2 : (K ^ 9 + 1) * coeff ≤ (K ^ 9 + 1) * 1335 := Nat.mul_le_mul_left _ hcoeff
    omega
  have h2 : (K ^ 9 + 1) * coeff * 2 ^ (S - K) < 2 ^ (K / 1000 + (S - K)) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right h1 (by positivity)
  have hexp : 1000 * (K / 1000 + (S - K)) ≤ 586 * K := by omega
  have hpow : (2 ^ (K / 1000 + (S - K))) ^ 1000 < (base ^ M) ^ 1000 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm (K / 1000 + (S - K)) 1000, Nat.mul_comm M 1000]
    have hKpos : 0 < K := by omega
    calc 2 ^ (1000 * (K / 1000 + (S - K)))
        ≤ 2 ^ (586 * K) := Nat.pow_le_pow_right (by decide) hexp
      _ = (2 ^ 586) ^ K := by rw [pow_mul]
      _ < (base ^ thresh) ^ K := Nat.pow_lt_pow_left hcert hKpos.ne'
      _ = base ^ (thresh * K) := by rw [← pow_mul]
      _ ≤ base ^ (1000 * M) := Nat.pow_le_pow_right hbase_pos hM
  have hroot : 2 ^ (K / 1000 + (S - K)) < base ^ M :=
    lt_of_pow_lt_pow_left₀ 1000 (Nat.zero_le _) hpow
  have hN : (K ^ 9 + 1) * coeff * 2 ^ (S - K) < base ^ M := lt_trans h2 hroot
  exact_mod_cast hN

/-- **Pure-Rational All-`K` Unrestricted Aperiodic Ban (`pairScon25`, `68.0%` FREE, ALL `2^M` Subwords, ZERO `x_min` Floor!):**
NO nontrivial Collatz cycle (`x ≠ 1`) of ANY length `K ∈ ℕ` can contain ANY of the `2^M` strictly
non-square aperiodic subwords `compPairWord pairScon25A pairScon25B ε` with `1000 * M ≥ 80 * K`
(`K(T) = 4M`, `68.0%` of the cycle completely unrestricted!). -/
theorem universal_unrestricted_aperiodic_scon25_no_cycle
    {A_pre B_suf : List Circuit} {ε : List Bool} {x : ℕ}
    (hne : A_pre ++ compPairWord pairScon25A pairScon25B ε ++ B_suf ≠ []) (nx : x ≠ 1)
    (hM : 80 * circuitOdds (A_pre ++ compPairWord pairScon25A pairScon25B ε ++ B_suf) ≤
      1000 * ε.length) :
    ¬ CircuitPath x (A_pre ++ compPairWord pairScon25A pairScon25B ε ++ B_suf) x := by
  intro hp
  obtain ⟨hK190, -, hratio⟩ := nontrivial_cycle_ratio_bound_317_200 hp hne nx
  have hS1 : 1 ≤ circuitSteps (A_pre ++ compPairWord pairScon25A pairScon25B ε ++ B_suf) :=
    (validWord_ne_nil_pos_counts_25a (circuitPath_valid_25a hp) hne).2
  have hM1 : 1 ≤ ε.length := by omega
  have hK2 : 2 ≤ circuitOdds (A_pre ++ compPairWord pairScon25A pairScon25B ε ++ B_suf) := by omega
  have hgap := two_sided_gap_bound hS1 hK2
  have hGpos : (0 : ℤ) < (circuitOdds (A_pre ++ compPairWord pairScon25A pairScon25B ε ++ B_suf) : ℤ) ^ 9 + 1 := by
    positivity
  have hcert : 2 ^ 586 < 162 ^ 80 := by decide +kernel
  have hth := allK_aperiodic_rational_thresh hK190 hratio (by norm_num : 45 ≤ 1335) (by norm_num)
    hM hcert
  obtain ⟨-, -, -, ⟨-, -, -, -, -, hKA, hKB, hSA, hSB, hDA, hCA, hCB⟩, -, -⟩ := wave25a_pair_catalog
  apply compPair_unrestricted_no_cycle hGpos (hKA.trans hKB.symm) (hSA.trans hSB.symm)
    hM1 hne hgap
  · right; left; rw [hDA, hCA, hCB]; norm_num
  · rw [hDA, hCA, hCB, hKA, hSA]
    push_cast
    have hcoeff : |(23 : ℤ)| + 2 * max (11 : ℤ) 7 = 45 := by norm_num
    rw [hcoeff]
    have hsum : ((2 : ℤ) ^ 5) ^ ε.length + ((3 : ℤ) ^ 2) ^ ε.length ≤ 2 * ((2 : ℤ) ^ 5) ^ ε.length := by
      have : ((3 : ℤ) ^ 2) ^ ε.length ≤ ((2 : ℤ) ^ 5) ^ ε.length :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      linarith
    have hfac : (2 : ℤ) * (2 : ℤ) ^ (2 * ε.length * 5 - 2 * ε.length * 2) *
        (3 : ℤ) ^ (2 * ε.length * 2) =
        2 * ((2 : ℤ) ^ 5) ^ ε.length * (162 : ℤ) ^ ε.length := by
      have hsub : 2 * ε.length * 5 - 2 * ε.length * 2 = 6 * ε.length := by omega
      rw [hsub]
      have e1 : (2 : ℤ) ^ (6 * ε.length) = (2 ^ 5) ^ ε.length * 2 ^ ε.length := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      have e2 : (3 : ℤ) ^ (2 * ε.length * 2) = (81 : ℤ) ^ ε.length := by
        rw [show (81 : ℤ) = 3 ^ 4 by norm_num, ← pow_mul]; congr 1; ring
      have e3 : (162 : ℤ) ^ ε.length = (2 : ℤ) ^ ε.length * (81 : ℤ) ^ ε.length := by
        rw [← mul_pow]; norm_num
      rw [e1, e2, e3]; ring
    rw [hfac]
    have hG2 : (0 : ℤ) ≤ (((circuitOdds (A_pre ++ compPairWord pairScon25A pairScon25B ε ++ B_suf) : ℤ) ^ 9 + 1) * 45) := by
      positivity
    have h2pos : (0 : ℤ) < 2 * ((2 : ℤ) ^ 5) ^ ε.length := by positivity
    calc (((circuitOdds (A_pre ++ compPairWord pairScon25A pairScon25B ε ++ B_suf) : ℤ) ^ 9 + 1) * 45) *
          (((2 : ℤ) ^ 5) ^ ε.length + ((3 : ℤ) ^ 2) ^ ε.length) *
          (2 : ℤ) ^ (circuitSteps (A_pre ++ compPairWord pairScon25A pairScon25B ε ++ B_suf) -
            circuitOdds (A_pre ++ compPairWord pairScon25A pairScon25B ε ++ B_suf))
        ≤ (((circuitOdds (A_pre ++ compPairWord pairScon25A pairScon25B ε ++ B_suf) : ℤ) ^ 9 + 1) * 45) *
            (2 * ((2 : ℤ) ^ 5) ^ ε.length) *
            (2 : ℤ) ^ (circuitSteps (A_pre ++ compPairWord pairScon25A pairScon25B ε ++ B_suf) -
              circuitOdds (A_pre ++ compPairWord pairScon25A pairScon25B ε ++ B_suf)) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hG2) (by positivity)
      _ = 2 * ((2 : ℤ) ^ 5) ^ ε.length *
            ((((circuitOdds (A_pre ++ compPairWord pairScon25A pairScon25B ε ++ B_suf) : ℤ) ^ 9 + 1) * 45) *
              (2 : ℤ) ^ (circuitSteps (A_pre ++ compPairWord pairScon25A pairScon25B ε ++ B_suf) -
                circuitOdds (A_pre ++ compPairWord pairScon25A pairScon25B ε ++ B_suf))) := by ring
      _ < 2 * ((2 : ℤ) ^ 5) ^ ε.length * (162 : ℤ) ^ ε.length :=
          mul_lt_mul_of_pos_left hth h2pos
  exact hp

/-- **Pure-Rational All-`K` Unrestricted Aperiodic Ban (`pairScon26`, `71.6%` FREE, ALL `2^M` Subwords, ZERO `x_min` Floor!):**
NO nontrivial Collatz cycle (`x ≠ 1`) of ANY length `K ∈ ℕ` can contain ANY of the `2^M` strictly
non-square aperiodic subwords `compPairWord pairScon26A pairScon26B ε` with `1000 * M ≥ 71 * K`
(`K(T) = 4M`, `71.6%` of the cycle completely unrestricted!). -/
theorem universal_unrestricted_aperiodic_scon26_no_cycle
    {A_pre B_suf : List Circuit} {ε : List Bool} {x : ℕ}
    (hne : A_pre ++ compPairWord pairScon26A pairScon26B ε ++ B_suf ≠ []) (nx : x ≠ 1)
    (hM : 71 * circuitOdds (A_pre ++ compPairWord pairScon26A pairScon26B ε ++ B_suf) ≤
      1000 * ε.length) :
    ¬ CircuitPath x (A_pre ++ compPairWord pairScon26A pairScon26B ε ++ B_suf) x := by
  intro hp
  obtain ⟨hK190, -, hratio⟩ := nontrivial_cycle_ratio_bound_317_200 hp hne nx
  have hS1 : 1 ≤ circuitSteps (A_pre ++ compPairWord pairScon26A pairScon26B ε ++ B_suf) :=
    (validWord_ne_nil_pos_counts_25a (circuitPath_valid_25a hp) hne).2
  have hM1 : 1 ≤ ε.length := by omega
  have hK2 : 2 ≤ circuitOdds (A_pre ++ compPairWord pairScon26A pairScon26B ε ++ B_suf) := by omega
  have hgap := two_sided_gap_bound hS1 hK2
  have hGpos : (0 : ℤ) < (circuitOdds (A_pre ++ compPairWord pairScon26A pairScon26B ε ++ B_suf) : ℤ) ^ 9 + 1 := by
    positivity
  have hcert : 2 ^ 586 < 324 ^ 71 := by decide +kernel
  have hth := allK_aperiodic_rational_thresh hK190 hratio (by norm_num : 93 ≤ 1335) (by norm_num)
    hM hcert
  obtain ⟨-, -, -, -, ⟨-, -, -, -, -, hKA, hKB, hSA, hSB, hDA, hCA, hCB⟩, -⟩ := wave25a_pair_catalog
  apply compPair_unrestricted_no_cycle hGpos (hKA.trans hKB.symm) (hSA.trans hSB.symm)
    hM1 hne hgap
  · right; left; rw [hDA, hCA, hCB]; norm_num
  · rw [hDA, hCA, hCB, hKA, hSA]
    push_cast
    have hcoeff : |(55 : ℤ)| + 2 * max (19 : ℤ) 7 = 93 := by norm_num
    rw [hcoeff]
    have hsum : ((2 : ℤ) ^ 6) ^ ε.length + ((3 : ℤ) ^ 2) ^ ε.length ≤ 2 * ((2 : ℤ) ^ 6) ^ ε.length := by
      have : ((3 : ℤ) ^ 2) ^ ε.length ≤ ((2 : ℤ) ^ 6) ^ ε.length :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      linarith
    have hfac : (2 : ℤ) * (2 : ℤ) ^ (2 * ε.length * 6 - 2 * ε.length * 2) *
        (3 : ℤ) ^ (2 * ε.length * 2) =
        2 * ((2 : ℤ) ^ 6) ^ ε.length * (324 : ℤ) ^ ε.length := by
      have hsub : 2 * ε.length * 6 - 2 * ε.length * 2 = 8 * ε.length := by omega
      rw [hsub]
      have e1 : (2 : ℤ) ^ (8 * ε.length) = (2 ^ 6) ^ ε.length * (4 : ℤ) ^ ε.length := by
        rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      have e2 : (3 : ℤ) ^ (2 * ε.length * 2) = (81 : ℤ) ^ ε.length := by
        rw [show (81 : ℤ) = 3 ^ 4 by norm_num, ← pow_mul]; congr 1; ring
      have e3 : (324 : ℤ) ^ ε.length = (4 : ℤ) ^ ε.length * (81 : ℤ) ^ ε.length := by
        rw [← mul_pow]; norm_num
      rw [e1, e2, e3]; ring
    rw [hfac]
    have hG2 : (0 : ℤ) ≤ (((circuitOdds (A_pre ++ compPairWord pairScon26A pairScon26B ε ++ B_suf) : ℤ) ^ 9 + 1) * 93) := by
      positivity
    have h2pos : (0 : ℤ) < 2 * ((2 : ℤ) ^ 6) ^ ε.length := by positivity
    calc (((circuitOdds (A_pre ++ compPairWord pairScon26A pairScon26B ε ++ B_suf) : ℤ) ^ 9 + 1) * 93) *
          (((2 : ℤ) ^ 6) ^ ε.length + ((3 : ℤ) ^ 2) ^ ε.length) *
          (2 : ℤ) ^ (circuitSteps (A_pre ++ compPairWord pairScon26A pairScon26B ε ++ B_suf) -
            circuitOdds (A_pre ++ compPairWord pairScon26A pairScon26B ε ++ B_suf))
        ≤ (((circuitOdds (A_pre ++ compPairWord pairScon26A pairScon26B ε ++ B_suf) : ℤ) ^ 9 + 1) * 93) *
            (2 * ((2 : ℤ) ^ 6) ^ ε.length) *
            (2 : ℤ) ^ (circuitSteps (A_pre ++ compPairWord pairScon26A pairScon26B ε ++ B_suf) -
              circuitOdds (A_pre ++ compPairWord pairScon26A pairScon26B ε ++ B_suf)) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hG2) (by positivity)
      _ = 2 * ((2 : ℤ) ^ 6) ^ ε.length *
            ((((circuitOdds (A_pre ++ compPairWord pairScon26A pairScon26B ε ++ B_suf) : ℤ) ^ 9 + 1) * 93) *
              (2 : ℤ) ^ (circuitSteps (A_pre ++ compPairWord pairScon26A pairScon26B ε ++ B_suf) -
                circuitOdds (A_pre ++ compPairWord pairScon26A pairScon26B ε ++ B_suf))) := by ring
      _ < 2 * ((2 : ℤ) ^ 6) ^ ε.length * (324 : ℤ) ^ ε.length :=
          mul_lt_mul_of_pos_left hth h2pos
  exact hp

/-- **Pure-Rational All-`K` Unrestricted Aperiodic Expanding Ban (`pairExp46`, `54.4%` FREE, ALL `2^M` Subwords, ZERO `x_min` Floor!):**
NO nontrivial Collatz cycle (`x ≠ 1`) of ANY length `K ∈ ℕ` can contain ANY of the `2^M` strictly
non-square expanding aperiodic subwords `compPairWord pairExp46A pairExp46B ε` with
`1000 * M ≥ 57 * K` (`K(T) = 8M`, `54.4%` completely unrestricted, breaking `3n + 1` vs `3n - 1`!). -/
theorem universal_unrestricted_aperiodic_exp46_no_cycle
    {A_pre B_suf : List Circuit} {ε : List Bool} {x : ℕ}
    (hne : A_pre ++ compPairWord pairExp46A pairExp46B ε ++ B_suf ≠ []) (nx : x ≠ 1)
    (hM : 57 * circuitOdds (A_pre ++ compPairWord pairExp46A pairExp46B ε ++ B_suf) ≤
      1000 * ε.length) :
    ¬ CircuitPath x (A_pre ++ compPairWord pairExp46A pairExp46B ε ++ B_suf) x := by
  intro hp
  obtain ⟨hK190, -, hratio⟩ := nontrivial_cycle_ratio_bound_317_200 hp hne nx
  have hS1 : 1 ≤ circuitSteps (A_pre ++ compPairWord pairExp46A pairExp46B ε ++ B_suf) :=
    (validWord_ne_nil_pos_counts_25a (circuitPath_valid_25a hp) hne).2
  have hM1 : 1 ≤ ε.length := by omega
  have hK2 : 2 ≤ circuitOdds (A_pre ++ compPairWord pairExp46A pairExp46B ε ++ B_suf) := by omega
  have hgap := two_sided_gap_bound hS1 hK2
  have hGpos : (0 : ℤ) < (circuitOdds (A_pre ++ compPairWord pairExp46A pairExp46B ε ++ B_suf) : ℤ) ^ 9 + 1 := by
    positivity
  have hcert : 2 ^ 586 < 1296 ^ 57 := by decide +kernel
  have hth := allK_aperiodic_rational_thresh hK190 hratio (by norm_num : 223 ≤ 1335) (by norm_num)
    hM hcert
  obtain ⟨⟨-, -, -, -, -, hKA, hKB, hSA, hSB, hDA, hCA, hCB⟩, -, -, -, -, -⟩ := wave25a_pair_catalog
  apply compPair_unrestricted_no_cycle hGpos (hKA.trans hKB.symm) (hSA.trans hSB.symm)
    hM1 hne hgap
  · left; rw [hDA, hCA, hCB]; norm_num
  · rw [hDA, hCA, hCB, hKA, hSA]
    push_cast
    have hcoeff : |(-17 : ℤ)| + 2 * max (73 : ℤ) 103 = 223 := by norm_num
    rw [hcoeff]
    have hsum : ((2 : ℤ) ^ 6) ^ ε.length + ((3 : ℤ) ^ 4) ^ ε.length ≤ 2 * ((3 : ℤ) ^ 4) ^ ε.length := by
      have : ((2 : ℤ) ^ 6) ^ ε.length ≤ ((3 : ℤ) ^ 4) ^ ε.length :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      linarith
    have hfac : (2 : ℤ) * (2 : ℤ) ^ (2 * ε.length * 6 - 2 * ε.length * 4) *
        (3 : ℤ) ^ (2 * ε.length * 4) =
        2 * ((3 : ℤ) ^ 4) ^ ε.length * (1296 : ℤ) ^ ε.length := by
      have hsub : 2 * ε.length * 6 - 2 * ε.length * 4 = 4 * ε.length := by omega
      rw [hsub]
      have e1 : (2 : ℤ) ^ (4 * ε.length) = (16 : ℤ) ^ ε.length := by
        rw [show (16 : ℤ) = 2 ^ 4 by norm_num, ← pow_mul]
      have e2 : (3 : ℤ) ^ (2 * ε.length * 4) = ((3 : ℤ) ^ 4) ^ ε.length * (81 : ℤ) ^ ε.length := by
        rw [show (81 : ℤ) = 3 ^ 4 by norm_num, ← pow_mul, ← pow_add]; congr 1; ring
      have e3 : (1296 : ℤ) ^ ε.length = (16 : ℤ) ^ ε.length * (81 : ℤ) ^ ε.length := by
        rw [← mul_pow]; norm_num
      rw [e1, e2, e3]; ring
    rw [hfac]
    have hG2 : (0 : ℤ) ≤ (((circuitOdds (A_pre ++ compPairWord pairExp46A pairExp46B ε ++ B_suf) : ℤ) ^ 9 + 1) * 223) := by
      positivity
    have h2pos : (0 : ℤ) < 2 * ((3 : ℤ) ^ 4) ^ ε.length := by positivity
    calc (((circuitOdds (A_pre ++ compPairWord pairExp46A pairExp46B ε ++ B_suf) : ℤ) ^ 9 + 1) * 223) *
          (((2 : ℤ) ^ 6) ^ ε.length + ((3 : ℤ) ^ 4) ^ ε.length) *
          (2 : ℤ) ^ (circuitSteps (A_pre ++ compPairWord pairExp46A pairExp46B ε ++ B_suf) -
            circuitOdds (A_pre ++ compPairWord pairExp46A pairExp46B ε ++ B_suf))
        ≤ (((circuitOdds (A_pre ++ compPairWord pairExp46A pairExp46B ε ++ B_suf) : ℤ) ^ 9 + 1) * 223) *
            (2 * ((3 : ℤ) ^ 4) ^ ε.length) *
            (2 : ℤ) ^ (circuitSteps (A_pre ++ compPairWord pairExp46A pairExp46B ε ++ B_suf) -
              circuitOdds (A_pre ++ compPairWord pairExp46A pairExp46B ε ++ B_suf)) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hG2) (by positivity)
      _ = 2 * ((3 : ℤ) ^ 4) ^ ε.length *
            ((((circuitOdds (A_pre ++ compPairWord pairExp46A pairExp46B ε ++ B_suf) : ℤ) ^ 9 + 1) * 223) *
              (2 : ℤ) ^ (circuitSteps (A_pre ++ compPairWord pairExp46A pairExp46B ε ++ B_suf) -
                circuitOdds (A_pre ++ compPairWord pairExp46A pairExp46B ε ++ B_suf))) := by ring
      _ < 2 * ((3 : ℤ) ^ 4) ^ ε.length * (1296 : ℤ) ^ ε.length :=
          mul_lt_mul_of_pos_left hth h2pos
  exact hp

end Pillar2AperiodicFamilies

/-! ## Section 3 (Pillar 3): Unified Classes, Frozen `Collatz.iter` Anchoring, Product Cardinality, Tests 8–10, & Honest Wall -/

section Pillar3TestsAndHonestWall

/-- Word-level non-vanishing predicate for a reduced ratio `(D₀, C₀)` inside a cycle word `w`. -/
def ReducedNonVanishing (D₀ C₀ : ℤ) (w : List Circuit) : Prop :=
  (D₀ < 0 ∧ 0 < C₀) ∨
  (0 < D₀ ∧ C₀ < D₀) ∨
  (0 < D₀ ∧ C₀ < 6174023680 * D₀ ∧ ∃ c ∈ w, c ≠ ⟨1, 1⟩)

/-- **Wave 25A Class 1 (`UniversalBoundedDiscReducedSubwordClass`):**
Arbitrary non-flat bounded-discrepancy valid circuit words `A ++ T ++ B_suf` on **EVERY** signature
`(K, S)` containing ANY (periodic OR completely aperiodic!) subword `T` with common factor `g`
meeting the T13 (`82 K + 1`) or all-`K` (`K^9 + 1`) reduced-subword threshold. -/
def UniversalBoundedDiscReducedSubwordClass (w : List Circuit) : Prop :=
  ∃ (T A B_suf : List Circuit) (Bdisc : ℕ) (g D₀ C₀ : ℤ),
    w = A ++ T ++ B_suf ∧
    ValidWord w ∧ w ≠ [] ∧
    cutDenZ T = g * D₀ ∧ (circuitOffset T : ℤ) = g * C₀ ∧
    2 ^ circuitSteps w ≤ 2 * 3 ^ circuitOdds w ∧
    PrefixDiscrepancyLe24 (circuitOdds w) (circuitSteps w) Bdisc (B_suf ++ A) ∧
    ReducedNonVanishing D₀ C₀ w ∧
    ((circuitOdds w ≤ 10 ^ 105 ∧
      (82 * (circuitOdds w : ℤ) + 1) * (|D₀| * (circuitOdds w : ℤ) + |C₀|) *
        (2 : ℤ) ^ (Bdisc + 1) < (3 : ℤ) ^ circuitOdds T) ∨
     (2 ≤ circuitOdds w ∧
      ((circuitOdds w : ℤ) ^ 9 + 1) * (|D₀| * (circuitOdds w : ℤ) + |C₀|) *
        (2 : ℤ) ^ (Bdisc + 1) < (3 : ℤ) ^ circuitOdds T))

/-- **Wave 25A Class 2 (`UniversalUnrestrictedReducedSubwordClass`):**
COMPLETELY UNRESTRICTED arbitrary valid circuit words `A ++ T ++ B_suf` on **EVERY** signature
`(K, S)` containing ANY (periodic OR completely aperiodic!) subword `T` with common factor `g`
meeting the T13 or all-`K` unrestricted reduced-subword threshold. -/
def UniversalUnrestrictedReducedSubwordClass (w : List Circuit) : Prop :=
  ∃ (T A B_suf : List Circuit) (g D₀ C₀ : ℤ),
    w = A ++ T ++ B_suf ∧
    ValidWord w ∧ w ≠ [] ∧
    cutDenZ T = g * D₀ ∧ (circuitOffset T : ℤ) = g * C₀ ∧
    ReducedNonVanishing D₀ C₀ w ∧
    ((circuitOdds w ≤ 10 ^ 105 ∧
      (82 * (circuitOdds w : ℤ) + 1) * (|D₀| + 2 * |C₀|) *
        (2 : ℤ) ^ (circuitSteps w - circuitOdds w) <
      2 * (2 : ℤ) ^ (circuitSteps T - circuitOdds T) * (3 : ℤ) ^ circuitOdds T) ∨
     (2 ≤ circuitOdds w ∧
      ((circuitOdds w : ℤ) ^ 9 + 1) * (|D₀| + 2 * |C₀|) *
        (2 : ℤ) ^ (circuitSteps w - circuitOdds w) <
      2 * (2 : ℤ) ^ (circuitSteps T - circuitOdds T) * (3 : ℤ) ^ circuitOdds T))

private theorem reducedNonVanishing_to_point {x : ℕ} {D₀ C₀ : ℤ} {w : List Circuit}
    (hp : CircuitPath x w x) (h : ReducedNonVanishing D₀ C₀ w) :
    (D₀ < 0 ∧ 0 < C₀) ∨
    (0 < D₀ ∧ C₀ < D₀) ∨
    (x ≠ 1 ∧ 0 < D₀ ∧ C₀ < 6174023680 * D₀) := by
  rcases h with h1 | h2 | ⟨hD, hlt, hex⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨circuitPath_x_ne_one_of_non_one_one_25a hp hex, hD, hlt⟩)

theorem universal_bounded_disc_reduced_class_no_cycle {w : List Circuit} {x : ℕ}
    (h : UniversalBoundedDiscReducedSubwordClass w) : ¬ CircuitPath x w x := by
  intro hp
  rcases h with ⟨T, A, B_suf, Bdisc, g, D₀, C₀, rfl, -, hne, hD, hC, hup, hdisc, hnv, hcase⟩
  have hnv' := reducedNonVanishing_to_point hp hnv
  rcases hcase with ⟨hmax, hth⟩ | ⟨hK2, hth⟩
  · exact universal_reduced_subword_bounded_disc_no_cycle_t13 hD hC hne hmax hup hdisc hnv' hth hp
  · exact universal_reduced_subword_bounded_disc_no_cycle_allK hD hC hne hK2 hup hdisc hnv' hth hp

theorem universal_unrestricted_reduced_class_no_cycle {w : List Circuit} {x : ℕ}
    (h : UniversalUnrestrictedReducedSubwordClass w) : ¬ CircuitPath x w x := by
  intro hp
  rcases h with ⟨T, A, B_suf, g, D₀, C₀, rfl, -, hne, hD, hC, hnv, hcase⟩
  have hnv' := reducedNonVanishing_to_point hp hnv
  rcases hcase with ⟨hmax, hth⟩ | ⟨hK2, hth⟩
  · exact universal_reduced_subword_unrestricted_no_cycle_t13 hD hC hne hmax hnv' hth hp
  · exact universal_reduced_subword_unrestricted_no_cycle_allK hD hC hne hK2 hnv' hth hp

/-- **Wave 17F Test 10 — Direct Anchoring of ALL Wave 25A Reduced-Subword & Aperiodic Classes
(All Rotations and Powers `r ≥ 1`, Convergent OR Non-Convergent, Non-Flat) to Frozen `Collatz.iter`!** -/
theorem wave25a_classes_anchored_to_frozen_iter {r x : ℕ} {w a' b' : List Circuit}
    (hcl : UniversalBoundedDiscReducedSubwordClass w ∨
      UniversalUnrestrictedReducedSubwordClass w)
    (hrot : w = a' ++ b') (hr : 1 ≤ r) :
    ¬ (CircuitPath x (wordPow (b' ++ a') r) x ∧
        Collatz.iter (circuitTicks (wordPow (b' ++ a') r)) x = x) := by
  rintro ⟨hp, -⟩
  rcases hcl with h1 | h2
  · have hno : ∀ y : ℕ, ¬ CircuitPath y w y := fun _ =>
      universal_bounded_disc_reduced_class_no_cycle h1
    rcases h1 with ⟨_, _, _, _, _, _, _, _, hv, hne, _, _, _, _, _, _⟩
    exact no_cycle_rotation_power_closed_nonflat hv hne hno hrot hr hp
  · have hno : ∀ y : ℕ, ¬ CircuitPath y w y := fun _ =>
      universal_unrestricted_reduced_class_no_cycle h2
    rcases h2 with ⟨_, _, _, _, _, _, _, hv, hne, _, _, _, _⟩
    exact no_cycle_rotation_power_closed_nonflat hv hne hno hrot hr hp

/-! ### Local Bresenham Non-Flat Builder for Product-Cardinality Witnesses -/

private def bresenhamBlocks25a (a b : ℕ) : List Bool :=
  (List.range (a + b)).map fun i => decide ((i + 1) * a / (a + b) > i * a / (a + b))

private def expandBres25a (bs : List Bool) : List Circuit :=
  bs.flatMap fun flag => if flag then [⟨1, 1⟩, ⟨2, 1⟩] else [⟨2, 1⟩]

private def nonFlatBresSet25a (seen : Bool) : List Bool → Finset (List Circuit)
  | [] => {[]}
  | false :: rest => (nonFlatBresSet25a seen rest).image (fun w => ⟨2, 1⟩ :: w)
  | true :: rest =>
    if seen then
      (nonFlatBresSet25a true rest).image (fun w => ⟨1, 1⟩ :: ⟨2, 1⟩ :: w) ∪
        (nonFlatBresSet25a true rest).image (fun w => ⟨3, 2⟩ :: w)
    else
      (nonFlatBresSet25a true rest).image (fun w => ⟨3, 2⟩ :: w)

private theorem bresenham_take_count_true_25a (a b : ℕ) :
    ∀ n ≤ a + b, ((bresenhamBlocks25a a b).take n).count true = n * a / (a + b) := by
  intro n
  induction n with
  | zero => intro _; simp [bresenhamBlocks25a]
  | succ n ih =>
    intro hle
    have htake : (bresenhamBlocks25a a b).take (n + 1) =
        (bresenhamBlocks25a a b).take n ++
          [decide ((n + 1) * a / (a + b) > n * a / (a + b))] := by
      unfold bresenhamBlocks25a
      rw [← List.map_take, List.take_range, Nat.min_eq_left hle, List.range_succ, List.map_append,
        List.map_singleton, ← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
    rw [htake, List.count_append, ih (by omega), List.count_singleton]
    have hpos : 0 < a + b := by omega
    have hle1 : n * a / (a + b) ≤ (n + 1) * a / (a + b) := Nat.div_le_div_right (by nlinarith)
    have hle2 : (n + 1) * a / (a + b) ≤ n * a / (a + b) + 1 := by
      have hsum : (n + 1) * a ≤ n * a + (a + b) := by nlinarith
      calc (n + 1) * a / (a + b)
          ≤ (n * a + (a + b)) / (a + b) := Nat.div_le_div_right hsum
        _ = n * a / (a + b) + 1 := Nat.add_div_right (n * a) hpos
    by_cases hgt : (n + 1) * a / (a + b) > n * a / (a + b)
    · simp only [hgt, decide_true, beq_self_eq_true, ↓reduceIte]; omega
    · have hf0 : (if (false == true) = true then 1 else 0) = 0 := by decide
      simp only [hgt, decide_false, hf0]; omega

private theorem expandBres25a_counts (bs : List Bool) :
    circuitOdds (expandBres25a bs) = bs.count true + 2 * bs.length ∧
    circuitSteps (expandBres25a bs) = 2 * bs.count true + 3 * bs.length := by
  induction bs with
  | nil => simp [expandBres25a, circuitOdds, circuitSteps]
  | cons flag rest ih =>
    cases flag
    · change circuitOdds ([⟨2, 1⟩] ++ expandBres25a rest) = _ ∧
        circuitSteps ([⟨2, 1⟩] ++ expandBres25a rest) = _
      rw [odds_append, steps_append, ih.1, ih.2]
      have h1 : circuitOdds [⟨2, 1⟩] = 2 := rfl
      have h2 : circuitSteps [⟨2, 1⟩] = 3 := rfl
      have hf0 : (if (false == true) = true then 1 else 0) = 0 := by decide
      simp only [List.count_cons, hf0, List.length_cons]
      omega
    · change circuitOdds ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBres25a rest) = _ ∧
        circuitSteps ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBres25a rest) = _
      rw [odds_append, steps_append, ih.1, ih.2]
      have h1 : circuitOdds [⟨1, 1⟩, ⟨2, 1⟩] = 3 := rfl
      have h2 : circuitSteps [⟨1, 1⟩, ⟨2, 1⟩] = 5 := rfl
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, List.length_cons]
      omega

private theorem expandBres25a_prefix_decomp (bs : List Bool) :
    ∀ p r : List Circuit, expandBres25a bs = p ++ r →
      (∃ bs₁ bs₂, bs = bs₁ ++ bs₂ ∧ p = expandBres25a bs₁) ∨
      (∃ bs₁ bs₂, bs = bs₁ ++ true :: bs₂ ∧ p = expandBres25a bs₁ ++ [⟨1, 1⟩]) := by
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
      · change (⟨2, 1⟩ : Circuit) :: expandBres25a rest = c :: (p' ++ r) at hpr
        simp only [List.cons.injEq] at hpr
        obtain ⟨rfl, hr'⟩ := hpr
        rcases ih p' r hr' with ⟨bs₁, bs₂, rfl, rfl⟩ | ⟨bs₁, bs₂, rfl, rfl⟩
        · exact Or.inl ⟨false :: bs₁, bs₂, rfl, rfl⟩
        · exact Or.inr ⟨false :: bs₁, bs₂, rfl, rfl⟩
      · change (⟨1, 1⟩ : Circuit) :: ⟨2, 1⟩ :: expandBres25a rest = c :: (p' ++ r) at hpr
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

private theorem bresenham_expand_disc_one_25a {a b : ℕ} (hab : 0 < a + b) :
    let Kx := 3 * a + 2 * b
    let Sx := 5 * a + 3 * b
    ∀ p r : List Circuit, expandBres25a (bresenhamBlocks25a a b) = p ++ r →
      circuitSteps p * Kx ≤ circuitOdds p * Sx + Kx := by
  intro Kx Sx p r hpr
  have hbound : ∀ bs₁ bs₂, bresenhamBlocks25a a b = bs₁ ++ bs₂ →
      circuitSteps (expandBres25a bs₁) * Kx ≤ circuitOdds (expandBres25a bs₁) * Sx := by
    intro bs₁ bs₂ hsplit
    have hlen_tot : (bresenhamBlocks25a a b).length = a + b := by simp [bresenhamBlocks25a]
    have hlen1 : bs₁.length ≤ a + b := by
      have := congrArg List.length hsplit
      rw [hlen_tot, List.length_append] at this; omega
    have htake : bs₁ = (bresenhamBlocks25a a b).take bs₁.length := by
      rw [hsplit, List.take_left]
    have hcnt : bs₁.count true = bs₁.length * a / (a + b) := by
      conv_lhs => rw [htake]
      exact bresenham_take_count_true_25a a b bs₁.length hlen1
    have hdiv : bs₁.count true * (a + b) ≤ bs₁.length * a := by
      rw [hcnt]; exact Nat.div_mul_le_self (bs₁.length * a) (a + b)
    obtain ⟨hK, hS⟩ := expandBres25a_counts bs₁
    rw [hK, hS]
    dsimp only [Kx, Sx]
    nlinarith
  rcases expandBres25a_prefix_decomp (bresenhamBlocks25a a b) p r hpr with
    ⟨bs₁, bs₂, hsplit, rfl⟩ | ⟨bs₁, bs₂, hsplit, rfl⟩
  · have h := hbound bs₁ bs₂ hsplit; omega
  · have h := hbound bs₁ (true :: bs₂) hsplit
    rw [steps_append, odds_append]
    have hS1 : circuitSteps [⟨1, 1⟩] = 2 := rfl
    have hK1 : circuitOdds [⟨1, 1⟩] = 1 := rfl
    rw [hS1, hK1]
    have hKS : Kx ≤ Sx := by dsimp only [Kx, Sx]; omega
    nlinarith

private theorem nonFlatBresSet25a_card_true (bs : List Bool) :
    (nonFlatBresSet25a true bs).card = 2 ^ bs.count true := by
  induction bs with
  | nil => simp [nonFlatBresSet25a]
  | cons flag rest ih =>
    cases flag
    · have hf0 : (if (false == true) = true then 1 else 0) = 0 := by decide
      simp only [nonFlatBresSet25a, List.count_cons, hf0, add_zero]
      rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), ih]
    · simp only [nonFlatBresSet25a, ↓reduceIte, List.count_cons, beq_self_eq_true]
      have hdisj : Disjoint
          ((nonFlatBresSet25a true rest).image (fun w => (⟨1, 1⟩ : Circuit) :: ⟨2, 1⟩ :: w))
          ((nonFlatBresSet25a true rest).image (fun w => (⟨3, 2⟩ : Circuit) :: w)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx2
        cases heq
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj (List.cons.inj h).2).2),
        Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
        ih, pow_succ]; ring

private theorem nonFlatBresSet25a_card_false (bs : List Bool) (hc : 1 ≤ bs.count true) :
    (nonFlatBresSet25a false bs).card = 2 ^ (bs.count true - 1) := by
  induction bs with
  | nil => simp at hc
  | cons flag rest ih =>
    cases flag
    · have hf0 : (if (false == true) = true then 1 else 0) = 0 := by decide
      simp only [nonFlatBresSet25a, List.count_cons, hf0, add_zero] at hc ⊢
      rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
      exact ih (by omega)
    · simp only [nonFlatBresSet25a, Bool.false_eq_true, ↓reduceIte, List.count_cons,
        beq_self_eq_true, Nat.add_sub_cancel]
      rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
      exact nonFlatBresSet25a_card_true rest

private theorem nonFlatBresSet25a_mem_facts (bs : List Bool) :
    ∀ seen w, w ∈ nonFlatBresSet25a seen bs →
      ValidWord w ∧
      circuitOdds w = circuitOdds (expandBres25a bs) ∧
      circuitSteps w = circuitSteps (expandBres25a bs) ∧
      (seen = false → 1 ≤ bs.count true → (⟨3, 2⟩ : Circuit) ∈ w) := by
  induction bs with
  | nil =>
    intro seen w hw
    rw [nonFlatBresSet25a, Finset.mem_singleton] at hw
    subst hw
    exact ⟨fun _ h => by simp at h, rfl, rfl, fun _ h => by simp at h⟩
  | cons flag rest ih =>
    intro seen w hw
    cases flag
    · simp only [nonFlatBresSet25a, Finset.mem_image] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      obtain ⟨hval, hK, hS, h32⟩ := ih seen w' hw'
      refine ⟨fun c hc => ?_, ?_, ?_, fun hse hc => ?_⟩
      · rcases List.mem_cons.mp hc with rfl | h'
        · exact ⟨by norm_num, by norm_num⟩
        · exact hval c h'
      · change circuitOdds ([⟨2, 1⟩] ++ w') = circuitOdds ([⟨2, 1⟩] ++ expandBres25a rest)
        rw [odds_append, odds_append, hK]
      · change circuitSteps ([⟨2, 1⟩] ++ w') = circuitSteps ([⟨2, 1⟩] ++ expandBres25a rest)
        rw [steps_append, steps_append, hS]
      · exact List.mem_cons_of_mem _ (h32 hse (by simpa using hc))
    · cases seen
      · simp only [nonFlatBresSet25a, Bool.false_eq_true, ↓reduceIte, Finset.mem_image] at hw
        obtain ⟨w', hw', rfl⟩ := hw
        obtain ⟨hval, hK, hS, -⟩ := ih true w' hw'
        refine ⟨fun c hc => ?_, ?_, ?_, fun _ _ => List.mem_cons_self⟩
        · rcases List.mem_cons.mp hc with rfl | h'
          · exact ⟨by norm_num, by norm_num⟩
          · exact hval c h'
        · change circuitOdds ([⟨3, 2⟩] ++ w') = circuitOdds ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBres25a rest)
          rw [odds_append, odds_append, hK]; rfl
        · change circuitSteps ([⟨3, 2⟩] ++ w') = circuitSteps ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBres25a rest)
          rw [steps_append, steps_append, hS]; rfl
      · simp only [nonFlatBresSet25a, ↓reduceIte, Finset.mem_union, Finset.mem_image] at hw
        rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
        · obtain ⟨hval, hK, hS, -⟩ := ih true w' hw'
          refine ⟨fun c hc => ?_, ?_, ?_, fun h => by cases h⟩
          · rcases List.mem_cons.mp hc with rfl | hc'
            · exact ⟨by norm_num, by norm_num⟩
            · rcases List.mem_cons.mp hc' with rfl | h'
              · exact ⟨by norm_num, by norm_num⟩
              · exact hval c h'
          · change circuitOdds ([⟨1, 1⟩, ⟨2, 1⟩] ++ w') = circuitOdds ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBres25a rest)
            rw [odds_append, odds_append, hK]
          · change circuitSteps ([⟨1, 1⟩, ⟨2, 1⟩] ++ w') = circuitSteps ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBres25a rest)
            rw [steps_append, steps_append, hS]
        · obtain ⟨hval, hK, hS, -⟩ := ih true w' hw'
          refine ⟨fun c hc => ?_, ?_, ?_, fun h => by cases h⟩
          · rcases List.mem_cons.mp hc with rfl | h'
            · exact ⟨by norm_num, by norm_num⟩
            · exact hval c h'
          · change circuitOdds ([⟨3, 2⟩] ++ w') = circuitOdds ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBres25a rest)
            rw [odds_append, odds_append, hK]; rfl
          · change circuitSteps ([⟨3, 2⟩] ++ w') = circuitSteps ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBres25a rest)
            rw [steps_append, steps_append, hS]; rfl

private theorem nonFlatBresSet25a_disc_preserved {Kx Sx : ℕ} (bs : List Bool) :
    ∀ seen (a : List Circuit),
      (∀ p r, expandBres25a bs = p ++ r →
        (circuitSteps a + circuitSteps p) * Kx ≤ (circuitOdds a + circuitOdds p) * Sx + Kx) →
      ∀ w ∈ nonFlatBresSet25a seen bs, ∀ p r, w = p ++ r →
        (circuitSteps a + circuitSteps p) * Kx ≤ (circuitOdds a + circuitOdds p) * Sx + Kx := by
  induction bs with
  | nil =>
    intro seen a hdisc w hw p r hpr
    rw [nonFlatBresSet25a, Finset.mem_singleton] at hw
    subst hw
    have hp : p = [] := (List.append_eq_nil_iff.mp hpr.symm).1
    subst hp
    exact hdisc [] [] rfl
  | cons flag rest ih =>
    intro seen a hdisc w hw p r hpr
    cases flag
    · simp only [nonFlatBresSet25a, Finset.mem_image] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      cases p with
      | nil => exact hdisc [] (expandBres25a (false :: rest)) rfl
      | cons c p' =>
        simp only [List.cons_append, List.cons.injEq] at hpr
        obtain ⟨rfl, hr'⟩ := hpr
        have hstep : ∀ p₀ r₀, expandBres25a rest = p₀ ++ r₀ →
            (circuitSteps (a ++ [⟨2, 1⟩]) + circuitSteps p₀) * Kx ≤
              (circuitOdds (a ++ [⟨2, 1⟩]) + circuitOdds p₀) * Sx + Kx := by
          intro p₀ r₀ h₀
          have h := hdisc (⟨2, 1⟩ :: p₀) r₀
            (by rw [show expandBres25a (false :: rest) = ⟨2, 1⟩ :: expandBres25a rest from rfl, h₀]; rfl)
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
    · have hstep : ∀ p₀ r₀, expandBres25a rest = p₀ ++ r₀ →
          (circuitSteps (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitSteps p₀) * Kx ≤
            (circuitOdds (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitOdds p₀) * Sx + Kx := by
        intro p₀ r₀ h₀
        have h := hdisc (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₀) r₀
          (by rw [show expandBres25a (true :: rest) = ⟨1, 1⟩ :: ⟨2, 1⟩ :: expandBres25a rest from rfl, h₀]; rfl)
        have eS : circuitSteps (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitSteps p₀ =
            circuitSteps a + circuitSteps (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₀) := by
          rw [steps_append, show (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₀) = [⟨1, 1⟩, ⟨2, 1⟩] ++ p₀ from rfl, steps_append]; omega
        have eK : circuitOdds (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitOdds p₀ =
            circuitOdds a + circuitOdds (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₀) := by
          rw [odds_append, show (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₀) = [⟨1, 1⟩, ⟨2, 1⟩] ++ p₀ from rfl, odds_append]; omega
        rw [eS, eK]; exact h
      have hcase32 : ∀ w' ∈ nonFlatBresSet25a true rest, (⟨3, 2⟩ : Circuit) :: w' = p ++ r →
          (circuitSteps a + circuitSteps p) * Kx ≤ (circuitOdds a + circuitOdds p) * Sx + Kx := by
        intro w' hw' h32eq
        cases p with
        | nil => exact hdisc [] (expandBres25a (true :: rest)) rfl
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
      · simp only [nonFlatBresSet25a, Bool.false_eq_true, ↓reduceIte, Finset.mem_image] at hw
        obtain ⟨w', hw', rfl⟩ := hw
        exact hcase32 w' hw' hpr
      · simp only [nonFlatBresSet25a, ↓reduceIte, Finset.mem_union, Finset.mem_image] at hw
        rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
        · cases p with
          | nil => exact hdisc [] (expandBres25a (true :: rest)) rfl
          | cons c₁ p₁ =>
            simp only [List.cons_append, List.cons.injEq] at hpr
            obtain ⟨rfl, hr₁⟩ := hpr
            cases p₁ with
            | nil => exact hdisc [⟨1, 1⟩] (⟨2, 1⟩ :: expandBres25a rest) (by simp [expandBres25a])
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

/-! ### Product-Cardinality Aperiodic Builders (Bounded-Discrepancy & Unrestricted!) -/

/-- **Convergent-Free Product-Cardinality `O(log K)` Aperiodic Strictly Non-Flat Theorem:**
Constructs BOTH:
1. A Finset `Tset` of **`2^M` distinct strictly non-square aperiodic subwords** `compPairWord A B ε`,
2. A Finset `W` of full cycle words `X' ++ T` of **exact product cardinality
   `≥ 2 ^ (M + (2 * S_x - 3 * K_x - 1))`** where EVERY `w ∈ W` is strictly non-flat (`¬ FlatWord w`),
   belongs to `UniversalBoundedDiscReducedSubwordClass`, carries one of the `2^M` aperiodic subwords
   `T ∈ Tset`, has exact signature `(K, S)`, and satisfies `∀ x, ¬ CircuitPath x w x`! -/
theorem universal_bounded_disc_aperiodic_large (A B : List Circuit) {K S Bdisc M : ℕ}
    (hAv : ValidWord A) (hBv : ValidWord B)
    (hL : A.length = B.length) (hneAB : A ≠ B)
    (hK : circuitOdds A = circuitOdds B) (hS : circuitSteps A = circuitSteps B)
    (hM1 : 1 ≤ M) (hB1 : 1 ≤ Bdisc)
    (hup : 2 ^ S ≤ 2 * 3 ^ K)
    (hMK : 2 * M * circuitOdds A < K) (hMS : 2 * M * circuitSteps A ≤ S)
    (hslo : 3 * (K - 2 * M * circuitOdds A) < 2 * (S - 2 * M * circuitSteps A))
    (hshi : 3 * (S - 2 * M * circuitSteps A) ≤ 5 * (K - 2 * M * circuitOdds A))
    (hBfit : (S - 2 * M * circuitSteps A) * K ≤ (K - 2 * M * circuitOdds A) * S + (Bdisc - 1) * K)
    (hnonvan :
      (cutDenZ A < 0 ∧ 0 < min (circuitOffset A : ℤ) (circuitOffset B : ℤ)) ∨
      (0 < cutDenZ A ∧ max (circuitOffset A : ℤ) (circuitOffset B : ℤ) < 6174023680 * cutDenZ A))
    (hthresh :
      (K ≤ 10 ^ 105 ∧
        (82 * (K : ℤ) + 1) *
          (|cutDenZ A| * (K : ℤ) + max (circuitOffset A : ℤ) (circuitOffset B : ℤ)) *
          (((2 : ℤ) ^ circuitSteps A) ^ M + ((3 : ℤ) ^ circuitOdds A) ^ M) *
          (2 : ℤ) ^ (Bdisc + 1) < (3 : ℤ) ^ (2 * M * circuitOdds A)) ∨
      (2 ≤ K ∧
        ((K : ℤ) ^ 9 + 1) *
          (|cutDenZ A| * (K : ℤ) + max (circuitOffset A : ℤ) (circuitOffset B : ℤ)) *
          (((2 : ℤ) ^ circuitSteps A) ^ M + ((3 : ℤ) ^ circuitOdds A) ^ M) *
          (2 : ℤ) ^ (Bdisc + 1) < (3 : ℤ) ^ (2 * M * circuitOdds A))) :
    ∃ (Tset W : Finset (List Circuit)),
      Tset.card = 2 ^ M ∧
      (∀ T ∈ Tset, (∀ u, T ≠ u ++ u) ∧
        circuitOdds T = 2 * M * circuitOdds A ∧ circuitSteps T = 2 * M * circuitSteps A) ∧
      2 ^ (M + (2 * (S - 2 * M * circuitSteps A) - 3 * (K - 2 * M * circuitOdds A) - 1)) ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalBoundedDiscReducedSubwordClass w ∧
        (∃ X' T, T ∈ Tset ∧ w = X' ++ T) ∧
        circuitOdds w = K ∧ circuitSteps w = S ∧ ∀ x : ℕ, ¬ CircuitPath x w x := by
  set kx := K - 2 * M * circuitOdds A
  set sx := S - 2 * M * circuitSteps A
  set a := 2 * sx - 3 * kx
  set b := 5 * kx - 3 * sx
  have ha1 : 1 ≤ a := by omega
  have hab_pos : 0 < a + b := by omega
  have hKx_eq : 3 * a + 2 * b = kx := by omega
  have hSx_eq : 5 * a + 3 * b = sx := by omega
  set bs := bresenhamBlocks25a a b
  have hlen_bs : bs.length = a + b := by simp [bs, bresenhamBlocks25a]
  have hcnt_bs : bs.count true = a := by
    have h := bresenham_take_count_true_25a a b (a + b) le_rfl
    have htake : bs.take (a + b) = bs := by rw [List.take_of_length_le (by rw [hlen_bs])]
    rw [htake] at h
    rw [h, Nat.mul_div_cancel_left a hab_pos]
  have hbase_counts : circuitOdds (expandBres25a bs) = kx ∧ circuitSteps (expandBres25a bs) = sx := by
    obtain ⟨h1, h2⟩ := expandBres25a_counts bs
    rw [hcnt_bs, hlen_bs] at h1 h2
    omega
  set Xset := nonFlatBresSet25a false bs
  set Tset := (boolListsOfLen M).image (compPairWord A B)
  set W := (Xset ×ˢ Tset).image (fun p => p.1 ++ p.2)
  have hTlen : ∀ T ∈ Tset, T.length = 2 * M * A.length := by
    intro T hT
    obtain ⟨ε, hε, rfl⟩ := Finset.mem_image.mp hT
    have hεl := boolListsOfLen_mem_length hε
    unfold compPairWord
    rw [List.length_append, blockWord_length hL, blockWord_length hL, List.length_map, hεl]
    ring
  have hinj : Set.InjOn (fun p : List Circuit × List Circuit => p.1 ++ p.2) (↑(Xset ×ˢ Tset)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
    have hlen_eq : p₁.2.length = p₂.2.length := (hTlen _ hp₁.2).trans (hTlen _ hp₂.2).symm
    exact Prod.ext (List.append_inj_left' heq hlen_eq) (List.append_inj_right' heq hlen_eq)
  refine ⟨Tset, W, compPairWord_finset_card hL hneAB M, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨ε, hε, rfl⟩ := Finset.mem_image.mp hT
    have hεl := boolListsOfLen_mem_length hε
    have hεne : ε ≠ [] := by intro hnil; rw [hnil] at hεl; simp at hεl; omega
    obtain ⟨-, hKT, hST, -, -, -, -, -⟩ := compPairWord_geom_dvd_gcd hK hS ε (by omega)
    exact ⟨compPairWord_not_square hL hneAB hεne, by simpa only [hεl] using hKT,
      by simpa only [hεl] using hST⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_product,
      nonFlatBresSet25a_card_false bs (by omega), hcnt_bs, compPairWord_finset_card hL hneAB M,
      pow_add, Nat.mul_comm]
  · intro w hw
    obtain ⟨⟨X', T⟩, hmem, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hX'mem, hTmem⟩ := Finset.mem_product.mp hmem
    obtain ⟨ε, hεmem, rfl⟩ := Finset.mem_image.mp hTmem
    have hεl : ε.length = M := boolListsOfLen_mem_length hεmem
    obtain ⟨hvalX', hKX', hSX', hmem32⟩ := nonFlatBresSet25a_mem_facts bs false X' hX'mem
    rw [hbase_counts.1] at hKX'
    rw [hbase_counts.2] at hSX'
    have h32 : (⟨3, 2⟩ : Circuit) ∈ X' ++ compPairWord A B ε :=
      List.mem_append_left _ (hmem32 rfl (by omega))
    have hnf : ¬ FlatWord (X' ++ compPairWord A B ε) := fun hfl => by
      rcases hfl _ h32 with h | h <;> cases h
    have hvalT : ValidWord (compPairWord A B ε) :=
      validWord_append_iff_25a.mpr ⟨blockWord_valid hAv hBv ε, blockWord_valid hAv hBv _⟩
    have hval : ValidWord (X' ++ compPairWord A B ε) :=
      validWord_append_iff_25a.mpr ⟨hvalX', hvalT⟩
    obtain ⟨hGpos, hKT, hST, hDT, hCT, hC0_lo, hC0_hi, -⟩ :=
      compPairWord_geom_dvd_gcd hK hS ε (by omega)
    rw [hεl] at hKT hST hDT hCT hC0_lo hC0_hi
    have hKeq : circuitOdds (X' ++ compPairWord A B ε) = K := by
      rw [odds_append, hKX', hKT]; omega
    have hSeq : circuitSteps (X' ++ compPairWord A B ε) = S := by
      rw [steps_append, hSX', hST]; omega
    have hne : X' ++ compPairWord A B ε ≠ [] := by
      intro hnil
      have : circuitOdds (X' ++ compPairWord A B ε) = 0 := by rw [hnil]; rfl
      omega
    have hdisc_base : ∀ pref rest, expandBres25a bs = pref ++ rest →
        circuitSteps pref * kx ≤ circuitOdds pref * sx + kx := by
      simpa only [hKx_eq, hSx_eq] using bresenham_expand_disc_one_25a hab_pos
    have hdisc_kx : PrefixDiscrepancyLe24 kx sx 1 X' := by
      intro pref rest hpr
      have h := nonFlatBresSet25a_disc_preserved bs false [] (by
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
    set a_z : ℤ := (2 : ℤ) ^ circuitSteps A
    set b_z : ℤ := (3 : ℤ) ^ circuitOdds A
    set S_ab : ℤ := a_z ^ M + b_z ^ M
    set D₀ : ℤ := cutDenZ A * S_ab
    set C₀ : ℤ := b_z ^ M * (circuitOffset A : ℤ) + a_z ^ M * (circuitOffset B : ℤ) -
      cutDenZ A * ((circuitOffset B : ℤ) - (circuitOffset A : ℤ)) * bitWeight a_z b_z ε
    have hSab_pos : 0 < S_ab := by dsimp only [S_ab, a_z, b_z]; positivity
    have hC0_nonneg : 0 ≤ C₀ := by
      have hm0 : 0 ≤ min (circuitOffset A : ℤ) (circuitOffset B : ℤ) :=
        le_min (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      nlinarith
    have hD0_abs : |D₀| = |cutDenZ A| * S_ab := by
      dsimp only [D₀]; rw [abs_mul, abs_of_pos hSab_pos]
    have hC0_abs : |C₀| ≤ max (circuitOffset A : ℤ) (circuitOffset B : ℤ) * S_ab := by
      rwa [abs_of_nonneg hC0_nonneg]
    have hnv : ReducedNonVanishing D₀ C₀ (X' ++ compPairWord A B ε) := by
      rcases hnonvan with ⟨hDA, hm⟩ | ⟨hDA, hM_lt⟩
      · exact Or.inl ⟨mul_neg_of_neg_of_pos hDA hSab_pos, lt_of_lt_of_le (mul_pos hm hSab_pos) hC0_lo⟩
      · refine Or.inr (Or.inr ⟨mul_pos hDA hSab_pos, lt_of_le_of_lt hC0_hi ?_, ⟨⟨3, 2⟩, h32, by decide⟩⟩)
        have := mul_lt_mul_of_pos_right hM_lt hSab_pos
        dsimp only [D₀]; linarith
    have hcl : UniversalBoundedDiscReducedSubwordClass (X' ++ compPairWord A B ε) := by
      refine ⟨compPairWord A B ε, X', [], Bdisc, geomPow a_z b_z M, D₀, C₀, by simp, hval, hne,
        hDT, hCT, ?_, ?_, hnv, ?_⟩
      · rw [hKeq, hSeq]; exact hup
      · simpa only [List.nil_append, hKeq, hSeq] using hdisc_KS
      · rw [hKeq, hKT, hD0_abs]
        have hinner : |cutDenZ A| * S_ab * (K : ℤ) + |C₀| ≤
            (|cutDenZ A| * (K : ℤ) + max (circuitOffset A : ℤ) (circuitOffset B : ℤ)) * S_ab := by
          have : (0 : ℤ) ≤ (K : ℤ) := Int.natCast_nonneg K
          nlinarith
        have h2pos : (0 : ℤ) < (2 : ℤ) ^ (Bdisc + 1) := by positivity
        rcases hthresh with ⟨hmax, hth⟩ | ⟨hK2, hth⟩
        · left
          refine ⟨hmax, ?_⟩
          have hG0 : (0 : ℤ) ≤ 82 * (K : ℤ) + 1 := by positivity
          have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner hG0) h2pos.le
          dsimp only [S_ab, a_z, b_z] at hmul
          linarith
        · right
          refine ⟨hK2, ?_⟩
          have hG0 : (0 : ℤ) ≤ (K : ℤ) ^ 9 + 1 := by positivity
          have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner hG0) h2pos.le
          dsimp only [S_ab, a_z, b_z] at hmul
          linarith
    exact ⟨hnf, hcl, ⟨X', compPairWord A B ε, hTmem, rfl⟩, hKeq, hSeq,
      fun x => universal_bounded_disc_reduced_class_no_cycle hcl⟩

/-- **Convergent-Free Product-Cardinality Unrestricted Aperiodic Strictly Non-Flat Theorem:**
Constructs BOTH `2^M` distinct strictly non-square aperiodic subwords `Tset` AND full strictly
non-flat cycle words `W` of cardinality `≥ 2 ^ (M + min (S_x - K_x - 1) (K_x - 3))`! -/
theorem universal_unrestricted_aperiodic_large (A B : List Circuit) {K S M : ℕ}
    (hAv : ValidWord A) (hBv : ValidWord B)
    (hL : A.length = B.length) (hneAB : A ≠ B)
    (hK : circuitOdds A = circuitOdds B) (hS : circuitSteps A = circuitSteps B)
    (hM1 : 1 ≤ M)
    (hK3 : 3 ≤ K - 2 * M * circuitOdds A)
    (hKS : (K - 2 * M * circuitOdds A) + 1 ≤ S - 2 * M * circuitSteps A)
    (hMK : 2 * M * circuitOdds A ≤ K) (hMS : 2 * M * circuitSteps A ≤ S)
    (hnonvan :
      (cutDenZ A < 0 ∧ 0 < min (circuitOffset A : ℤ) (circuitOffset B : ℤ)) ∨
      (0 < cutDenZ A ∧ max (circuitOffset A : ℤ) (circuitOffset B : ℤ) < cutDenZ A) ∨
      (0 < cutDenZ A ∧ max (circuitOffset A : ℤ) (circuitOffset B : ℤ) < 6174023680 * cutDenZ A))
    (hthresh :
      (K ≤ 10 ^ 105 ∧
        (82 * (K : ℤ) + 1) *
          (|cutDenZ A| + 2 * max (circuitOffset A : ℤ) (circuitOffset B : ℤ)) *
          (((2 : ℤ) ^ circuitSteps A) ^ M + ((3 : ℤ) ^ circuitOdds A) ^ M) *
          (2 : ℤ) ^ (S - K) <
        2 * (2 : ℤ) ^ (2 * M * circuitSteps A - 2 * M * circuitOdds A) *
          (3 : ℤ) ^ (2 * M * circuitOdds A)) ∨
      (2 ≤ K ∧
        ((K : ℤ) ^ 9 + 1) *
          (|cutDenZ A| + 2 * max (circuitOffset A : ℤ) (circuitOffset B : ℤ)) *
          (((2 : ℤ) ^ circuitSteps A) ^ M + ((3 : ℤ) ^ circuitOdds A) ^ M) *
          (2 : ℤ) ^ (S - K) <
        2 * (2 : ℤ) ^ (2 * M * circuitSteps A - 2 * M * circuitOdds A) *
          (3 : ℤ) ^ (2 * M * circuitOdds A))) :
    ∃ (Tset W : Finset (List Circuit)),
      Tset.card = 2 ^ M ∧
      (∀ T ∈ Tset, (∀ u, T ≠ u ++ u) ∧
        circuitOdds T = 2 * M * circuitOdds A ∧ circuitSteps T = 2 * M * circuitSteps A) ∧
      2 ^ (M + min ((S - 2 * M * circuitSteps A) - (K - 2 * M * circuitOdds A) - 1)
          (K - 2 * M * circuitOdds A - 3)) ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalUnrestrictedReducedSubwordClass w ∧
        (∃ X' T, T ∈ Tset ∧ w = X' ++ T) ∧
        circuitOdds w = K ∧ circuitSteps w = S ∧ ∀ x : ℕ, ¬ CircuitPath x w x := by
  set kx := K - 2 * M * circuitOdds A
  set sx := S - 2 * M * circuitSteps A
  obtain ⟨W₀, hcard0, hW₀⟩ := nonflat_words_with_signature_exact kx sx hK3 hKS
  set Tset := (boolListsOfLen M).image (compPairWord A B)
  set W := (W₀ ×ˢ Tset).image (fun p => p.1 ++ p.2)
  have hTlen : ∀ T ∈ Tset, T.length = 2 * M * A.length := by
    intro T hT
    obtain ⟨ε, hε, rfl⟩ := Finset.mem_image.mp hT
    have hεl := boolListsOfLen_mem_length hε
    unfold compPairWord
    rw [List.length_append, blockWord_length hL, blockWord_length hL, List.length_map, hεl]
    ring
  have hinj : Set.InjOn (fun p : List Circuit × List Circuit => p.1 ++ p.2) (↑(W₀ ×ˢ Tset)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
    have hlen_eq : p₁.2.length = p₂.2.length := (hTlen _ hp₁.2).trans (hTlen _ hp₂.2).symm
    exact Prod.ext (List.append_inj_left' heq hlen_eq) (List.append_inj_right' heq hlen_eq)
  refine ⟨Tset, W, compPairWord_finset_card hL hneAB M, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨ε, hε, rfl⟩ := Finset.mem_image.mp hT
    have hεl := boolListsOfLen_mem_length hε
    have hεne : ε ≠ [] := by intro hnil; rw [hnil] at hεl; simp at hεl; omega
    obtain ⟨-, hKT, hST, -, -, -, -, -⟩ := compPairWord_geom_dvd_gcd hK hS ε (by omega)
    exact ⟨compPairWord_not_square hL hneAB hεne, by simpa only [hεl] using hKT,
      by simpa only [hεl] using hST⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_product, hcard0,
      compPairWord_finset_card hL hneAB M, pow_add, Nat.mul_comm]
    have hadd : (sx - kx - 1) + (kx - 3) = sx - 4 := by omega
    have hch : 2 ^ min (sx - kx - 1) (kx - 3) ≤ Nat.choose (sx - 4) (kx - 3) := by
      rw [← hadd]; exact Collatz.Wave16D.two_pow_min_le_choose _ _
    exact Nat.mul_le_mul_right _ hch
  · intro w hw
    obtain ⟨⟨X', T⟩, hmem, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hX'mem, hTmem⟩ := Finset.mem_product.mp hmem
    obtain ⟨ε, hεmem, rfl⟩ := Finset.mem_image.mp hTmem
    have hεl : ε.length = M := boolListsOfLen_mem_length hεmem
    obtain ⟨hnfX', hvalX', hKX', hSX'⟩ := hW₀ X' hX'mem
    have hnf : ¬ FlatWord (X' ++ compPairWord A B ε) := fun hfl =>
      hnfX' (Collatz.Wave15D.flat_append_iff.mp hfl).1
    have hvalT : ValidWord (compPairWord A B ε) :=
      validWord_append_iff_25a.mpr ⟨blockWord_valid hAv hBv ε, blockWord_valid hAv hBv _⟩
    have hval : ValidWord (X' ++ compPairWord A B ε) :=
      validWord_append_iff_25a.mpr ⟨hvalX', hvalT⟩
    obtain ⟨-, hKT, hST, hDT, hCT, hC0_lo, hC0_hi, -⟩ :=
      compPairWord_geom_dvd_gcd hK hS ε (by omega)
    rw [hεl] at hKT hST hDT hCT hC0_lo hC0_hi
    have hKeq : circuitOdds (X' ++ compPairWord A B ε) = K := by
      rw [odds_append, hKX', hKT]; omega
    have hSeq : circuitSteps (X' ++ compPairWord A B ε) = S := by
      rw [steps_append, hSX', hST]; omega
    have hne : X' ++ compPairWord A B ε ≠ [] := by
      intro hnil
      have : circuitOdds (X' ++ compPairWord A B ε) = 0 := by rw [hnil]; rfl
      omega
    have hex_non11 : ∃ c ∈ X' ++ compPairWord A B ε, c ≠ ⟨1, 1⟩ := by
      by_contra hall
      push Not at hall
      exact hnf (fun c hc => Or.inl (hall c hc))
    set a_z : ℤ := (2 : ℤ) ^ circuitSteps A
    set b_z : ℤ := (3 : ℤ) ^ circuitOdds A
    set S_ab : ℤ := a_z ^ M + b_z ^ M
    set D₀ : ℤ := cutDenZ A * S_ab
    set C₀ : ℤ := b_z ^ M * (circuitOffset A : ℤ) + a_z ^ M * (circuitOffset B : ℤ) -
      cutDenZ A * ((circuitOffset B : ℤ) - (circuitOffset A : ℤ)) * bitWeight a_z b_z ε
    have hSab_pos : 0 < S_ab := by dsimp only [S_ab, a_z, b_z]; positivity
    have hC0_nonneg : 0 ≤ C₀ := by
      have hm0 : 0 ≤ min (circuitOffset A : ℤ) (circuitOffset B : ℤ) :=
        le_min (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      nlinarith
    have hD0_abs : |D₀| = |cutDenZ A| * S_ab := by
      dsimp only [D₀]; rw [abs_mul, abs_of_pos hSab_pos]
    have hC0_abs : |C₀| ≤ max (circuitOffset A : ℤ) (circuitOffset B : ℤ) * S_ab := by
      rwa [abs_of_nonneg hC0_nonneg]
    have hnv : ReducedNonVanishing D₀ C₀ (X' ++ compPairWord A B ε) := by
      rcases hnonvan with ⟨hDA, hm⟩ | ⟨hDA, hM_lt⟩ | ⟨hDA, hM_lt⟩
      · exact Or.inl ⟨mul_neg_of_neg_of_pos hDA hSab_pos, lt_of_lt_of_le (mul_pos hm hSab_pos) hC0_lo⟩
      · exact Or.inr (Or.inl ⟨mul_pos hDA hSab_pos,
          lt_of_le_of_lt hC0_hi (mul_lt_mul_of_pos_right hM_lt hSab_pos)⟩)
      · refine Or.inr (Or.inr ⟨mul_pos hDA hSab_pos, lt_of_le_of_lt hC0_hi ?_, hex_non11⟩)
        have := mul_lt_mul_of_pos_right hM_lt hSab_pos
        dsimp only [D₀]; linarith
    have hcl : UniversalUnrestrictedReducedSubwordClass (X' ++ compPairWord A B ε) := by
      refine ⟨compPairWord A B ε, X', [], geomPow a_z b_z M, D₀, C₀, by simp, hval, hne,
        hDT, hCT, hnv, ?_⟩
      rw [hKeq, hSeq, hKT, hST, hD0_abs]
      have hinner : |cutDenZ A| * S_ab + 2 * |C₀| ≤
          (|cutDenZ A| + 2 * max (circuitOffset A : ℤ) (circuitOffset B : ℤ)) * S_ab := by
        linarith
      have h2pos : (0 : ℤ) ≤ (2 : ℤ) ^ (S - K) := by positivity
      rcases hthresh with ⟨hmax, hth⟩ | ⟨hK2, hth⟩
      · left
        refine ⟨hmax, ?_⟩
        have hG0 : (0 : ℤ) ≤ 82 * (K : ℤ) + 1 := by positivity
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner hG0) h2pos
        dsimp only [S_ab, a_z, b_z] at hmul
        linarith
      · right
        refine ⟨hK2, ?_⟩
        have hG0 : (0 : ℤ) ≤ (K : ℤ) ^ 9 + 1 := by positivity
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner hG0) h2pos
        dsimp only [S_ab, a_z, b_z] at hmul
        linarith
    exact ⟨hnf, hcl, ⟨X', compPairWord A B ε, hTmem, rfl⟩, hKeq, hSeq,
      fun x => universal_unrestricted_reduced_class_no_cycle hcl⟩

/-! ### Mandatory Wave 17F Tests 8, 9, 10 & Honest Wall -/

private theorem ologk_aperiodic_witness_helper (A B : List Circuit)
    {k s K S Bdisc M m : ℕ} {DA CA CB : ℤ}
    (hAv : ValidWord A) (hBv : ValidWord B) (hL : A.length = B.length) (hneAB : A ≠ B)
    (hKA : circuitOdds A = k) (hKB : circuitOdds B = k)
    (hSA : circuitSteps A = s) (hSB : circuitSteps B = s)
    (hDA : cutDenZ A = DA) (hCA : (circuitOffset A : ℤ) = CA) (hCB : (circuitOffset B : ℤ) = CB)
    (hnonvan : (DA < 0 ∧ 0 < min CA CB) ∨ (0 < DA ∧ max CA CB < 6174023680 * DA))
    (hM1 : 1 ≤ M) (hB1 : 1 ≤ Bdisc) (hKmax : K ≤ 10 ^ 105) (hS1 : 1 ≤ S)
    (hsign : K * 1098612288668109691395245236923 < S * 693147180559945309417232121458)
    (hup_enc : (S - 1) * 693147180559945309417232121459 < K * 1098612288668109691395245236922)
    (hMK : 2 * M * k < K) (hMS : 2 * M * s ≤ S)
    (hslo : 3 * (K - 2 * M * k) < 2 * (S - 2 * M * s))
    (hshi : 3 * (S - 2 * M * s) ≤ 5 * (K - 2 * M * k))
    (hBfit : (S - 2 * M * s) * K ≤ (K - 2 * M * k) * S + (Bdisc - 1) * K)
    (hth : (82 * (K : ℤ) + 1) * (|DA| * (K : ℤ) + max CA CB) *
        (((2 : ℤ) ^ s) ^ M + ((3 : ℤ) ^ k) ^ M) * (2 : ℤ) ^ (Bdisc + 1) < (3 : ℤ) ^ (2 * M * k))
    (hm : m ≤ M + (2 * (S - 2 * M * s) - 3 * (K - 2 * M * k) - 1)) :
    ∃ (Tset W : Finset (List Circuit)),
      Tset.card = 2 ^ M ∧
      (∀ T ∈ Tset, (∀ u, T ≠ u ++ u) ∧ circuitOdds T = 2 * M * k ∧ circuitSteps T = 2 * M * s) ∧
      2 ^ m ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalBoundedDiscReducedSubwordClass w ∧
        (∃ X' T, T ∈ Tset ∧ w = X' ++ T) ∧
        circuitOdds w = K ∧ circuitSteps w = S ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x := by
  have hpos := sign_pos_of_enclosure_25a hsign
  have hup := (two_pow_lt_two_mul_three_pow_of_enclosure_25a hS1 hup_enc).le
  have hnv : (cutDenZ A < 0 ∧ 0 < min (circuitOffset A : ℤ) (circuitOffset B : ℤ)) ∨
      (0 < cutDenZ A ∧ max (circuitOffset A : ℤ) (circuitOffset B : ℤ) < 6174023680 * cutDenZ A) := by
    rwa [hDA, hCA, hCB]
  obtain ⟨Tset, W, hTcard, hTprop, hWcard, hW⟩ :=
    universal_bounded_disc_aperiodic_large A B hAv hBv hL hneAB
      (hKA.trans hKB.symm) (hSA.trans hSB.symm) hM1 hB1 hup
      (by simpa [hKA] using hMK) (by simpa [hSA] using hMS)
      (by simpa [hKA, hSA] using hslo) (by simpa [hKA, hSA] using hshi)
      (by simpa [hKA, hSA] using hBfit) hnv
      (Or.inl ⟨hKmax, by simpa only [hKA, hSA, hDA, hCA, hCB] using hth⟩)
  refine ⟨Tset, W, hTcard, fun T hT => by simpa only [hKA, hSA] using hTprop T hT,
    le_trans (Nat.pow_le_pow_right (by norm_num) (by simpa [hKA, hSA] using hm)) hWcard,
    fun w hw => ?_⟩
  obtain ⟨hnf, hcl, hsub, hKw, hSw, hno⟩ := hW w hw
  exact ⟨hnf, hcl, hsub, hKw, hSw, by rw [hKw, hSw]; exact hpos, hno⟩

/-- **Wave 17F Tests 8a & 10a — Exponential (`2^M`) Strictly Aperiodic, Non-Christoffel, Cube-Free
Thue–Morse, Strictly Non-Flat `O(log K)` Witnesses Across BOTH Non-Convergent & Convergent Signatures!**
1. **Expanding `(7, 11)` (`pairExp711`, `D = -139`, ZERO `x_min` floor!, tiny `B = 2..5`):**
   - **NON-CONVERGENT `(200,000, 316,993)`**: `M = 5` (`2^5` aperiodic subwords, `70` odd steps, `B = 2`, `≥ 2^33,980` full non-flat words) AND `M = 8` (`2^8` completely non-power subwords including cube-free non-Sturmian Thue–Morse `n = 4` of `112` odd steps, `B = 3`, `≥ 2^33,977` full non-flat words)!
   - **NON-CONVERGENT `(1,000,000, 1,584,963)`**: `M = 8` (`2^8` completely non-power subwords including Thue–Morse `n = 4`, `112` odd steps, `B = 3`, `≥ 2^169,917` full non-flat words)!
   - **Convergent `q_13` (`190,537`)**: `M = 5` (`70` odd steps, `B = 2`, `≥ 2^32,371`) AND `M = 8` (Thue–Morse `n = 4`, `112` odd steps, `B = 3`, `≥ 2^32,368`)!
   - **Eliahou `q_21 + q_22` (`72.06B`)**: `M = 9` (`2^9` subwords, `126` odd steps, `B = 3`, `≥ 2^12,244,359,225`) AND `M = 16` (`2^16` completely non-power subwords including Thue–Morse `n = 5`, `224` odd steps, `B = 5`, `≥ 2^12,244,359,218`)!
   - **Convergent `q_23` (`137.5B`)**: `M = 9` (`2^9` subwords, `126` odd steps, `B = 3`, `≥ 2^23,369,453,288`) AND `M = 16` (`2^16` completely non-power subwords including Thue–Morse `n = 5`, `224` odd steps, `B = 5`, `≥ 2^23,369,453,281`)!
2. **Contracting `(5, 8)` (`pairCon58`, `D = +13`, SHARP `B = 1`!):**
   - **NON-CONVERGENT `(200,000, 316,993)`**: `M = 7` (`2^7` aperiodic subwords, `70` odd steps, `B = 1`, `≥ 2^33,978`) AND `M = 8` (Thue–Morse `n = 4`, `80` odd steps, `B = 1`, `≥ 2^33,977`)!
   - **Convergent `q_23` (`137.5B`)**: `M = 12` (`2^12` aperiodic subwords, `120` odd steps, `B = 1`, `≥ 2^23,369,453,285`) AND `M = 16` (Thue–Morse `n = 5`, `160` odd steps, `B = 1`, `≥ 2^23,369,453,281`)! -/
theorem wave25a_aperiodic_ologk_nonflat_witnesses :
    -- NON-CONV 200k: exp_7_11 M=5 (70 odds, B=2) & M=8 (TM n=4, 112 odds, B=3)
    (∃ Tset W : Finset (List Circuit), Tset.card = 2 ^ 5 ∧
      (∀ T ∈ Tset, (∀ u, T ≠ u ++ u) ∧ circuitOdds T = 70 ∧ circuitSteps T = 110) ∧
      2 ^ 33980 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalBoundedDiscReducedSubwordClass w ∧
        (∃ X' T, T ∈ Tset ∧ w = X' ++ T) ∧
        circuitOdds w = 200000 ∧ circuitSteps w = 316993 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ Tset W : Finset (List Circuit), Tset.card = 2 ^ 8 ∧
      (∀ T ∈ Tset, (∀ u, T ≠ u ++ u) ∧ circuitOdds T = 112 ∧ circuitSteps T = 176) ∧
      2 ^ 33977 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalBoundedDiscReducedSubwordClass w ∧
        (∃ X' T, T ∈ Tset ∧ w = X' ++ T) ∧
        circuitOdds w = 200000 ∧ circuitSteps w = 316993 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    -- NON-CONV 1M: exp_7_11 M=8 (TM n=4, 112 odds, B=3)
    (∃ Tset W : Finset (List Circuit), Tset.card = 2 ^ 8 ∧
      (∀ T ∈ Tset, (∀ u, T ≠ u ++ u) ∧ circuitOdds T = 112 ∧ circuitSteps T = 176) ∧
      2 ^ 169917 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalBoundedDiscReducedSubwordClass w ∧
        (∃ X' T, T ∈ Tset ∧ w = X' ++ T) ∧
        circuitOdds w = 1000000 ∧ circuitSteps w = 1584963 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    -- q_13: exp_7_11 M=5 (70 odds, B=2) & M=8 (TM n=4, 112 odds, B=3)
    (∃ Tset W : Finset (List Circuit), Tset.card = 2 ^ 5 ∧
      (∀ T ∈ Tset, (∀ u, T ≠ u ++ u) ∧ circuitOdds T = 70 ∧ circuitSteps T = 110) ∧
      2 ^ 32371 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalBoundedDiscReducedSubwordClass w ∧
        (∃ X' T, T ∈ Tset ∧ w = X' ++ T) ∧
        circuitOdds w = 190537 ∧ circuitSteps w = 301994 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ Tset W : Finset (List Circuit), Tset.card = 2 ^ 8 ∧
      (∀ T ∈ Tset, (∀ u, T ≠ u ++ u) ∧ circuitOdds T = 112 ∧ circuitSteps T = 176) ∧
      2 ^ 32368 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalBoundedDiscReducedSubwordClass w ∧
        (∃ X' T, T ∈ Tset ∧ w = X' ++ T) ∧
        circuitOdds w = 190537 ∧ circuitSteps w = 301994 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    -- q_21+q_22: exp_7_11 M=9 (126 odds, B=3) & M=16 (TM n=5, 224 odds, B=5)
    (∃ Tset W : Finset (List Circuit), Tset.card = 2 ^ 9 ∧
      (∀ T ∈ Tset, (∀ u, T ≠ u ++ u) ∧ circuitOdds T = 126 ∧ circuitSteps T = 198) ∧
      2 ^ 12244359225 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalBoundedDiscReducedSubwordClass w ∧
        (∃ X' T, T ∈ Tset ∧ w = X' ++ T) ∧
        circuitOdds w = 72057431991 ∧ circuitSteps w = 114208327604 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ Tset W : Finset (List Circuit), Tset.card = 2 ^ 16 ∧
      (∀ T ∈ Tset, (∀ u, T ≠ u ++ u) ∧ circuitOdds T = 224 ∧ circuitSteps T = 352) ∧
      2 ^ 12244359218 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalBoundedDiscReducedSubwordClass w ∧
        (∃ X' T, T ∈ Tset ∧ w = X' ++ T) ∧
        circuitOdds w = 72057431991 ∧ circuitSteps w = 114208327604 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    -- q_23: exp_7_11 M=9 (126 odds, B=3) & M=16 (TM n=5, 224 odds, B=5)
    (∃ Tset W : Finset (List Circuit), Tset.card = 2 ^ 9 ∧
      (∀ T ∈ Tset, (∀ u, T ≠ u ++ u) ∧ circuitOdds T = 126 ∧ circuitSteps T = 198) ∧
      2 ^ 23369453288 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalBoundedDiscReducedSubwordClass w ∧
        (∃ X' T, T ∈ Tset ∧ w = X' ++ T) ∧
        circuitOdds w = 137528045312 ∧ circuitSteps w = 217976794617 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ Tset W : Finset (List Circuit), Tset.card = 2 ^ 16 ∧
      (∀ T ∈ Tset, (∀ u, T ≠ u ++ u) ∧ circuitOdds T = 224 ∧ circuitSteps T = 352) ∧
      2 ^ 23369453281 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalBoundedDiscReducedSubwordClass w ∧
        (∃ X' T, T ∈ Tset ∧ w = X' ++ T) ∧
        circuitOdds w = 137528045312 ∧ circuitSteps w = 217976794617 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    -- SHARP B=1 con_5_8: NON-CONV 200k (M=7, 70 odds, B=1) & q_23 (M=12, 120 odds, B=1)
    (∃ Tset W : Finset (List Circuit), Tset.card = 2 ^ 7 ∧
      (∀ T ∈ Tset, (∀ u, T ≠ u ++ u) ∧ circuitOdds T = 70 ∧ circuitSteps T = 112) ∧
      2 ^ 33978 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalBoundedDiscReducedSubwordClass w ∧
        (∃ X' T, T ∈ Tset ∧ w = X' ++ T) ∧
        circuitOdds w = 200000 ∧ circuitSteps w = 316993 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ Tset W : Finset (List Circuit), Tset.card = 2 ^ 12 ∧
      (∀ T ∈ Tset, (∀ u, T ≠ u ++ u) ∧ circuitOdds T = 120 ∧ circuitSteps T = 192) ∧
      2 ^ 23369453285 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalBoundedDiscReducedSubwordClass w ∧
        (∃ X' T, T ∈ Tset ∧ w = X' ++ T) ∧
        circuitOdds w = 137528045312 ∧ circuitSteps w = 217976794617 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) := by
  obtain ⟨-, ⟨h7Av, h7Bv, h7ne, h7AL, h7BL, h7KA, h7KB, h7SA, h7SB, h7DA, h7CA, h7CB⟩,
    ⟨h5Av, h5Bv, h5ne, h5AL, h5BL, h5KA, h5KB, h5SA, h5SB, h5DA, h5CA, h5CB⟩, -, -, -⟩ :=
    wave25a_pair_catalog
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ologk_aperiodic_witness_helper pairExp711A pairExp711B (k := 7) (s := 11)
      (Bdisc := 2) (M := 5) (m := 33980) (DA := -139) (CA := 3767) (CB := 4583)
      h7Av h7Bv (h7AL.trans h7BL.symm) h7ne h7KA h7KB h7SA h7SB h7DA
      (by exact_mod_cast h7CA) (by exact_mod_cast h7CB) (Or.inl ⟨by norm_num, by norm_num⟩)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact ologk_aperiodic_witness_helper pairExp711A pairExp711B (k := 7) (s := 11)
      (Bdisc := 3) (M := 8) (m := 33977) (DA := -139) (CA := 3767) (CB := 4583)
      h7Av h7Bv (h7AL.trans h7BL.symm) h7ne h7KA h7KB h7SA h7SB h7DA
      (by exact_mod_cast h7CA) (by exact_mod_cast h7CB) (Or.inl ⟨by norm_num, by norm_num⟩)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact ologk_aperiodic_witness_helper pairExp711A pairExp711B (k := 7) (s := 11)
      (Bdisc := 3) (M := 8) (m := 169917) (DA := -139) (CA := 3767) (CB := 4583)
      h7Av h7Bv (h7AL.trans h7BL.symm) h7ne h7KA h7KB h7SA h7SB h7DA
      (by exact_mod_cast h7CA) (by exact_mod_cast h7CB) (Or.inl ⟨by norm_num, by norm_num⟩)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact ologk_aperiodic_witness_helper pairExp711A pairExp711B (k := 7) (s := 11)
      (Bdisc := 2) (M := 5) (m := 32371) (DA := -139) (CA := 3767) (CB := 4583)
      h7Av h7Bv (h7AL.trans h7BL.symm) h7ne h7KA h7KB h7SA h7SB h7DA
      (by exact_mod_cast h7CA) (by exact_mod_cast h7CB) (Or.inl ⟨by norm_num, by norm_num⟩)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact ologk_aperiodic_witness_helper pairExp711A pairExp711B (k := 7) (s := 11)
      (Bdisc := 3) (M := 8) (m := 32368) (DA := -139) (CA := 3767) (CB := 4583)
      h7Av h7Bv (h7AL.trans h7BL.symm) h7ne h7KA h7KB h7SA h7SB h7DA
      (by exact_mod_cast h7CA) (by exact_mod_cast h7CB) (Or.inl ⟨by norm_num, by norm_num⟩)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact ologk_aperiodic_witness_helper pairExp711A pairExp711B (k := 7) (s := 11)
      (Bdisc := 3) (M := 9) (m := 12244359225) (DA := -139) (CA := 3767) (CB := 4583)
      h7Av h7Bv (h7AL.trans h7BL.symm) h7ne h7KA h7KB h7SA h7SB h7DA
      (by exact_mod_cast h7CA) (by exact_mod_cast h7CB) (Or.inl ⟨by norm_num, by norm_num⟩)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact ologk_aperiodic_witness_helper pairExp711A pairExp711B (k := 7) (s := 11)
      (Bdisc := 5) (M := 16) (m := 12244359218) (DA := -139) (CA := 3767) (CB := 4583)
      h7Av h7Bv (h7AL.trans h7BL.symm) h7ne h7KA h7KB h7SA h7SB h7DA
      (by exact_mod_cast h7CA) (by exact_mod_cast h7CB) (Or.inl ⟨by norm_num, by norm_num⟩)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact ologk_aperiodic_witness_helper pairExp711A pairExp711B (k := 7) (s := 11)
      (Bdisc := 3) (M := 9) (m := 23369453288) (DA := -139) (CA := 3767) (CB := 4583)
      h7Av h7Bv (h7AL.trans h7BL.symm) h7ne h7KA h7KB h7SA h7SB h7DA
      (by exact_mod_cast h7CA) (by exact_mod_cast h7CB) (Or.inl ⟨by norm_num, by norm_num⟩)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact ologk_aperiodic_witness_helper pairExp711A pairExp711B (k := 7) (s := 11)
      (Bdisc := 5) (M := 16) (m := 23369453281) (DA := -139) (CA := 3767) (CB := 4583)
      h7Av h7Bv (h7AL.trans h7BL.symm) h7ne h7KA h7KB h7SA h7SB h7DA
      (by exact_mod_cast h7CA) (by exact_mod_cast h7CB) (Or.inl ⟨by norm_num, by norm_num⟩)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact ologk_aperiodic_witness_helper pairCon58A pairCon58B (k := 5) (s := 8)
      (Bdisc := 1) (M := 7) (m := 33978) (DA := 13) (CA := 319) (CB := 421)
      h5Av h5Bv (h5AL.trans h5BL.symm) h5ne h5KA h5KB h5SA h5SB h5DA
      (by exact_mod_cast h5CA) (by exact_mod_cast h5CB) (Or.inr ⟨by norm_num, by norm_num⟩)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact ologk_aperiodic_witness_helper pairCon58A pairCon58B (k := 5) (s := 8)
      (Bdisc := 1) (M := 12) (m := 23369453285) (DA := 13) (CA := 319) (CB := 421)
      h5Av h5Bv (h5AL.trans h5BL.symm) h5ne h5KA h5KB h5SA h5SB h5DA
      (by exact_mod_cast h5CA) (by exact_mod_cast h5CB) (Or.inr ⟨by norm_num, by norm_num⟩)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem unrestricted_scon25_witness_helper {K S e M m : ℕ}
    (hKmax : K ≤ 10 ^ 105) (hM1 : 1 ≤ M)
    (hsign : K * 1098612288668109691395245236923 < S * 693147180559945309417232121458)
    (hA : (82 * K + 1) * 45 < 2 ^ e)
    (hsub : M ≤ e + (S - K))
    (hlog : (e + (S - K) - M) * 693147180559945309417232121459 <
      (4 * M) * 1098612288668109691395245236922)
    (hK3 : 3 ≤ K - 4 * M) (hKS : (K - 4 * M) + 1 ≤ S - 10 * M)
    (hMK : 4 * M ≤ K) (hMS : 10 * M ≤ S)
    (hm : m ≤ M + min ((S - 10 * M) - (K - 4 * M) - 1) (K - 4 * M - 3)) :
    ∃ (Tset W : Finset (List Circuit)),
      Tset.card = 2 ^ M ∧
      (∀ T ∈ Tset, (∀ u, T ≠ u ++ u) ∧ circuitOdds T = 4 * M ∧ circuitSteps T = 10 * M) ∧
      2 ^ m ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalUnrestrictedReducedSubwordClass w ∧
        (∃ X' T, T ∈ Tset ∧ w = X' ++ T) ∧
        circuitOdds w = K ∧ circuitSteps w = S ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x := by
  obtain ⟨-, -, -, ⟨hAv, hBv, hneAB, hAL, hBL, hKA, hKB, hSA, hSB, hDA, hCA, hCB⟩, -, -⟩ :=
    wave25a_pair_catalog
  have h23 := two_pow_lt_three_pow_of_enclosure_25a hlog
  have hthN : (82 * K + 1) * 45 * 2 ^ (S - K) < 162 ^ M := by
    calc (82 * K + 1) * 45 * 2 ^ (S - K)
        < 2 ^ e * 2 ^ (S - K) := Nat.mul_lt_mul_of_pos_right hA (by positivity)
      _ = 2 ^ (e + (S - K)) := (pow_add 2 e (S - K)).symm
      _ = 2 ^ M * 2 ^ (e + (S - K) - M) := by rw [← pow_add, Nat.add_sub_cancel' hsub]
      _ < 2 ^ M * 3 ^ (4 * M) := Nat.mul_lt_mul_of_pos_left h23 (by positivity)
      _ = 162 ^ M := by
          rw [show 3 ^ (4 * M) = 81 ^ M by rw [show 81 = 3 ^ 4 by norm_num, ← pow_mul], ← mul_pow]
          norm_num
  have hthZ : (82 * (K : ℤ) + 1) *
      (|cutDenZ pairScon25A| + 2 * max (circuitOffset pairScon25A : ℤ) (circuitOffset pairScon25B : ℤ)) *
      (((2 : ℤ) ^ circuitSteps pairScon25A) ^ M + ((3 : ℤ) ^ circuitOdds pairScon25A) ^ M) *
      (2 : ℤ) ^ (S - K) <
      2 * (2 : ℤ) ^ (2 * M * circuitSteps pairScon25A - 2 * M * circuitOdds pairScon25A) *
        (3 : ℤ) ^ (2 * M * circuitOdds pairScon25A) := by
    rw [hDA, hCA, hCB, hKA, hSA]
    push_cast
    have hcoeff : |(23 : ℤ)| + 2 * max (11 : ℤ) 7 = 45 := by norm_num
    rw [hcoeff]
    have hsum : ((2 : ℤ) ^ 5) ^ M + ((3 : ℤ) ^ 2) ^ M ≤ 2 * ((2 : ℤ) ^ 5) ^ M := by
      have : ((3 : ℤ) ^ 2) ^ M ≤ ((2 : ℤ) ^ 5) ^ M := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      linarith
    have hfac : (2 : ℤ) * (2 : ℤ) ^ (2 * M * 5 - 2 * M * 2) * (3 : ℤ) ^ (2 * M * 2) =
        2 * ((2 : ℤ) ^ 5) ^ M * (162 : ℤ) ^ M := by
      have hsub' : 2 * M * 5 - 2 * M * 2 = 6 * M := by omega
      rw [hsub']
      have e1 : (2 : ℤ) ^ (6 * M) = ((2 : ℤ) ^ 5) ^ M * (2 : ℤ) ^ M := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      have e2 : (3 : ℤ) ^ (2 * M * 2) = (81 : ℤ) ^ M := by
        rw [show (81 : ℤ) = 3 ^ 4 by norm_num, ← pow_mul]; congr 1; ring
      have e3 : (162 : ℤ) ^ M = (2 : ℤ) ^ M * (81 : ℤ) ^ M := by rw [← mul_pow]; norm_num
      rw [e1, e2, e3]; ring
    rw [hfac]
    have hthZ' : (82 * (K : ℤ) + 1) * 45 * (2 : ℤ) ^ (S - K) < (162 : ℤ) ^ M := by
      exact_mod_cast hthN
    have h2pos : (0 : ℤ) < 2 * ((2 : ℤ) ^ 5) ^ M := by positivity
    calc (82 * (K : ℤ) + 1) * 45 * (((2 : ℤ) ^ 5) ^ M + ((3 : ℤ) ^ 2) ^ M) * (2 : ℤ) ^ (S - K)
        ≤ (82 * (K : ℤ) + 1) * 45 * (2 * ((2 : ℤ) ^ 5) ^ M) * (2 : ℤ) ^ (S - K) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity)
      _ = 2 * ((2 : ℤ) ^ 5) ^ M * ((82 * (K : ℤ) + 1) * 45 * (2 : ℤ) ^ (S - K)) := by ring
      _ < 2 * ((2 : ℤ) ^ 5) ^ M * (162 : ℤ) ^ M := mul_lt_mul_of_pos_left hthZ' h2pos
  have hnv : (cutDenZ pairScon25A < 0 ∧
        0 < min (circuitOffset pairScon25A : ℤ) (circuitOffset pairScon25B : ℤ)) ∨
      (0 < cutDenZ pairScon25A ∧
        max (circuitOffset pairScon25A : ℤ) (circuitOffset pairScon25B : ℤ) < cutDenZ pairScon25A) ∨
      (0 < cutDenZ pairScon25A ∧
        max (circuitOffset pairScon25A : ℤ) (circuitOffset pairScon25B : ℤ) <
          6174023680 * cutDenZ pairScon25A) := by
    right; left; rw [hDA, hCA, hCB]; norm_num
  have hKeq4 : 2 * M * circuitOdds pairScon25A = 4 * M := by rw [hKA]; ring
  have hSeq10 : 2 * M * circuitSteps pairScon25A = 10 * M := by rw [hSA]; ring
  obtain ⟨Tset, W, hTcard, hTprop, hWcard, hW⟩ :=
    universal_unrestricted_aperiodic_large pairScon25A pairScon25B hAv hBv (hAL.trans hBL.symm) hneAB
      (hKA.trans hKB.symm) (hSA.trans hSB.symm) hM1
      (by rwa [hKeq4]) (by rwa [hKeq4, hSeq10]) (by rwa [hKeq4]) (by rwa [hSeq10])
      hnv (Or.inl ⟨hKmax, hthZ⟩)
  have hpos := sign_pos_of_enclosure_25a hsign
  refine ⟨Tset, W, hTcard, fun T hT => by simpa only [hKeq4, hSeq10] using hTprop T hT,
    le_trans (Nat.pow_le_pow_right (by norm_num) (by simpa only [hKeq4, hSeq10] using hm)) hWcard,
    fun w hw => ?_⟩
  obtain ⟨hnf, hcl, hsub, hKw, hSw, hno⟩ := hW w hw
  exact ⟨hnf, hcl, hsub, hKw, hSw, by rw [hKw, hSw]; exact hpos, hno⟩

/-- **Wave 17F Tests 8b & 10b — COMPLETELY UNRESTRICTED (`68.1%` Free, ZERO `x_min` Floor!)
Exponential Aperiodic (`2^M` Subwords × Exponential Complements) Strictly Non-Flat Witnesses
Across BOTH Non-Convergent & Convergent Signatures!**
- `q_13` (`190,537`): `2^15,190` distinct aperiodic subwords × `≥ 2^20,316` complements = `≥ 2^35,506` words!
- **NON-CONVERGENT `(200,000, 316,993)`**: `2^15,944` aperiodic subwords × `≥ 2^21,328` = `≥ 2^37,272` words!
- **NON-CONVERGENT `(1,000,000, 1,584,963)`**: `2^79,702` aperiodic subwords × `≥ 2^106,750` = `≥ 2^186,452` words!
- **Convergent `q_23` (`137.5B`)**: `2^{10,960,544,061}` aperiodic subwords × `≥ 2^{14,685,484,938}` = `≥ 2^{25,646,028,999}` words! -/
theorem wave25a_aperiodic_unrestricted_nonflat_witnesses :
    (∃ Tset W : Finset (List Circuit), Tset.card = 2 ^ 15190 ∧
      (∀ T ∈ Tset, (∀ u, T ≠ u ++ u) ∧ circuitOdds T = 60760 ∧ circuitSteps T = 151900) ∧
      2 ^ 35506 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalUnrestrictedReducedSubwordClass w ∧
        (∃ X' T, T ∈ Tset ∧ w = X' ++ T) ∧
        circuitOdds w = 190537 ∧ circuitSteps w = 301994 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ Tset W : Finset (List Circuit), Tset.card = 2 ^ 15944 ∧
      (∀ T ∈ Tset, (∀ u, T ≠ u ++ u) ∧ circuitOdds T = 63776 ∧ circuitSteps T = 159440) ∧
      2 ^ 37272 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalUnrestrictedReducedSubwordClass w ∧
        (∃ X' T, T ∈ Tset ∧ w = X' ++ T) ∧
        circuitOdds w = 200000 ∧ circuitSteps w = 316993 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ Tset W : Finset (List Circuit), Tset.card = 2 ^ 79702 ∧
      (∀ T ∈ Tset, (∀ u, T ≠ u ++ u) ∧ circuitOdds T = 318808 ∧ circuitSteps T = 797020) ∧
      2 ^ 186452 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalUnrestrictedReducedSubwordClass w ∧
        (∃ X' T, T ∈ Tset ∧ w = X' ++ T) ∧
        circuitOdds w = 1000000 ∧ circuitSteps w = 1584963 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ Tset W : Finset (List Circuit), Tset.card = 2 ^ 10960544061 ∧
      (∀ T ∈ Tset, (∀ u, T ≠ u ++ u) ∧
        circuitOdds T = 43842176244 ∧ circuitSteps T = 109605440610) ∧
      2 ^ 25646028999 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ UniversalUnrestrictedReducedSubwordClass w ∧
        (∃ X' T, T ∈ Tset ∧ w = X' ++ T) ∧
        circuitOdds w = 137528045312 ∧ circuitSteps w = 217976794617 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact unrestricted_scon25_witness_helper (e := 30) (M := 15190) (m := 35506)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact unrestricted_scon25_witness_helper (e := 30) (M := 15944) (m := 37272)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact unrestricted_scon25_witness_helper (e := 32) (M := 79702) (m := 186452)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact unrestricted_scon25_witness_helper (e := 49) (M := 10960544061) (m := 25646028999)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Wave 17F Test 9a — `3n - 1` Sign-Breaking Certification for Expanding Aperiodic Pairs:**
1. On `3n - 1` (`cutDenZ w * (-x) = circuitOffset w`), the expanding `(7, 11)` rotation pair
   `pairExp17A = [⟨4, 1⟩, ⟨3, 3⟩]` and `pairExp17B = [⟨3, 3⟩, ⟨4, 1⟩]` carries BOTH valleys `17`
   and `41` of `3n - 1`'s `17`-cycle (`17 → 41 → 17` and `41 → 17 → 41`, `D = -139`,
   `C(A) = 17 * 139`, `C(B) = 41 * 139`), and `139 * G_M` divides BOTH `D(T)` and `C(T)` on
   EVERY aperiodic word `T = compPairWord pairExp17A pairExp17B ε`!
2. On ANY expanding reduced pair `(D₀ < 0 < C₀)`, while `D₀ * x = d * C₀` is IMPOSSIBLE for all
   `x ≥ 0, d > 0` (`3n + d` with `d > 0`), the sign-flipped `3n - |D₀|` equation
   `D₀ * (-C₀) = (-D₀) * C₀` ALWAYS holds with strictly positive `x = C₀ > 0` and `-D₀ > 0`! -/
theorem wave25a_three_n_minus_one_sign_breaking :
    (cutDenZ pairExp17A = -139 ∧ (circuitOffset pairExp17A : ℤ) = 17 * 139 ∧
      (circuitOffset pairExp17B : ℤ) = 41 * 139 ∧
      cutDenZ pairExp17A * (-17 : ℤ) = (circuitOffset pairExp17A : ℤ) ∧
      cutDenZ pairExp17B * (-41 : ℤ) = (circuitOffset pairExp17B : ℤ) ∧
      (17 - 1 = 2 ^ 4 * 1 ∧ 2 ^ 1 * 41 - 1 = 3 ^ 4 * 1 ∧
        41 - 1 = 2 ^ 3 * 5 ∧ 2 ^ 3 * 17 - 1 = 3 ^ 3 * 5) ∧
      (∀ ε : List Bool, 1 ≤ ε.length →
        (139 : ℤ) * geomPow ((2 : ℤ) ^ 11) ((3 : ℤ) ^ 7) ε.length ∣
          cutDenZ (compPairWord pairExp17A pairExp17B ε) ∧
        (139 : ℤ) * geomPow ((2 : ℤ) ^ 11) ((3 : ℤ) ^ 7) ε.length ∣
          (circuitOffset (compPairWord pairExp17A pairExp17B ε) : ℤ))) ∧
    (∀ D₀ C₀ : ℤ, D₀ < 0 → 0 < C₀ →
      (∀ (d x : ℕ), 0 < d → D₀ * (x : ℤ) ≠ (d : ℤ) * C₀) ∧
      (0 < -D₀ ∧ D₀ * (-C₀) = (-D₀) * C₀)) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide,
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩, ?_⟩
  · intro ε hM
    obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, hKA, hKB, hSA, hSB, hDA, hCA, hCB⟩⟩ := wave25a_pair_catalog
    obtain ⟨-, -, -, hD, hC, -, -, -⟩ :=
      compPairWord_geom_dvd_gcd (hKA.trans hKB.symm) (hSA.trans hSB.symm) ε hM
    rw [hKA, hSA, hDA] at hD
    rw [hKA, hSA, hDA, hCA, hCB] at hC
    refine ⟨⟨-(((2 : ℤ) ^ 11) ^ ε.length + ((3 : ℤ) ^ 7) ^ ε.length), ?_⟩,
      ⟨((3 : ℤ) ^ 7) ^ ε.length * 17 + ((2 : ℤ) ^ 11) ^ ε.length * 41 +
        139 * 24 * bitWeight ((2 : ℤ) ^ 11) ((3 : ℤ) ^ 7) ε, ?_⟩⟩
    · rw [hD]; ring
    · rw [hC]; ring
  · intro D₀ C₀ hD hC
    refine ⟨fun d x hd heq => ?_, by omega, by ring⟩
    have h1 : D₀ * (x : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hD.le (Int.natCast_nonneg x)
    have h2 : (0 : ℤ) < (d : ℤ) * C₀ := by positivity
    linarith

/-- **Wave 17F Test 9b — Hypothesis-Deletion Countermodels (`d = 1` / Threshold Deleted):**
1. Strictly non-flat `w₁ = [⟨2, 1⟩] ++ thueMorseWord pairScon25A pairScon25B 2` (`K = 10, S = 23`,
   carrying the non-square cube-free Thue–Morse subword `A B B A` of length `8` circuits!) carries
   a certified coprime `3n + 8,329,559` cycle through `3,641,789`.
2. Strictly non-flat `w₂ = [⟨1, 3⟩] ++ compPairWord pairExp46A pairExp46B [false]` (`K = 9, S = 16`,
   carrying the expanding complemented pair `A ++ B`!) carries a certified coprime `3n + 45,853`
   cycle through `206,641`. -/
theorem wave25a_deletion_countermodels :
    (∃ w : List Circuit, w = [⟨2, 1⟩] ++ thueMorseWord pairScon25A pairScon25B 2 ∧
      ¬ FlatWord w ∧ ValidWord w ∧ circuitOdds w = 10 ∧ circuitSteps w = 23 ∧
      3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
      (∀ u, thueMorseWord pairScon25A pairScon25B 2 ≠ u ++ u) ∧
      DPath 8329559 3641789 w 3641789 ∧ Nat.Coprime 3641789 8329559) ∧
    (∃ w : List Circuit, w = [⟨1, 3⟩] ++ compPairWord pairExp46A pairExp46B [false] ∧
      ¬ FlatWord w ∧ ValidWord w ∧ circuitOdds w = 9 ∧ circuitSteps w = 16 ∧
      3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
      (∀ u, compPairWord pairExp46A pairExp46B [false] ≠ u ++ u) ∧
      DPath 45853 206641 w 206641 ∧ Nat.Coprime 206641 45853) := by
  constructor
  · let w : List Circuit := [⟨2, 1⟩] ++ thueMorseWord pairScon25A pairScon25B 2
    have hw_eq : w = [⟨2, 1⟩, ⟨1, 2⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨1, 2⟩, ⟨1, 1⟩] := rfl
    have hdp : DPath 8329559 3641789 w 3641789 := by
      rw [hw_eq]
      exact .cons (dfits_mk25a 9302987 2992837 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
        (.cons (dfits_mk25a 4529815 8816273 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
          (.cons (dfits_mk25a 5479751 6429687 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
            (.cons (dfits_mk25a 6192203 6904655 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
              (.cons (dfits_mk25a 3363271 7260881 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
                (.cons (dfits_mk25a 4604843 5846415 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
                  (.cons (dfits_mk25a 2768011 6467201 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
                    (.cons (dfits_mk25a 2079199 5548785 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
                      (.cons (dfits_mk25a 3641789 5204379 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
                        (.nil 3641789)))))))))
    have hnf : ¬ FlatWord w := fun hfl => by
      have hmem : (⟨1, 2⟩ : Circuit) ∈ w := by rw [hw_eq]; simp
      rcases hfl _ hmem with h | h <;> cases h
    have hnsq : ∀ u, thueMorseWord pairScon25A pairScon25B 2 ≠ u ++ u := by
      rw [thueMorseWord_succ_eq_compPair]
      exact compPairWord_not_square (by decide) (by decide) (by decide)
    exact ⟨w, rfl, hnf, dpath_valid_25a hdp, by decide, by decide, by decide, hnsq, hdp, by decide⟩
  · let w : List Circuit := [⟨1, 3⟩] ++ compPairWord pairExp46A pairExp46B [false]
    have hw_eq : w = [⟨1, 3⟩, ⟨3, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨3, 1⟩] := rfl
    have hdp : DPath 45853 206641 w 206641 := by
      rw [hw_eq]
      exact .cons (dfits_mk25a 41611 126247 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
        (.cons (dfits_mk25a 124669 10933 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
          (.cons (dfits_mk25a 104965 85261 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
            (.cons (dfits_mk25a 90187 75409 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
              (.cons (dfits_mk25a 206641 17005 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
                (.nil 206641)))))
    have hnf : ¬ FlatWord w := fun hfl => by
      have hmem : (⟨1, 3⟩ : Circuit) ∈ w := by rw [hw_eq]; simp
      rcases hfl _ hmem with h | h <;> cases h
    have hnsq : ∀ u, compPairWord pairExp46A pairExp46B [false] ≠ u ++ u :=
      compPairWord_not_square (by decide) (by decide) (by decide)
    exact ⟨w, rfl, hnf, dpath_valid_25a hdp, by decide, by decide, by decide, hnsq, hdp, by decide⟩

private theorem three_mul_circuitOffset_ge_three_pow {T : List Circuit}
    (hv : ValidWord T) (hne : T ≠ []) :
    3 ^ circuitOdds T ≤ 3 * circuitOffset T := by
  cases T with
  | nil => exact absurd rfl hne
  | cons c rest =>
    have hr : 1 ≤ c.rise := (hv c List.mem_cons_self).1
    have h32 : 3 * 2 ^ c.rise ≤ 2 * 3 ^ c.rise := by
      obtain ⟨r, hr_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c.rise ≠ 0)
      have hpow : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide) r
      rw [hr_eq, pow_succ', pow_succ']
      omega
    have h23 : 2 ^ c.rise ≤ 3 ^ c.rise := Nat.pow_le_pow_left (by decide) c.rise
    have hdiff : 3 ^ c.rise ≤ 3 * (3 ^ c.rise - 2 ^ c.rise) := by omega
    simp only [circuitOffset, circuitOdds, List.map_cons, List.sum_cons, pow_add]
    calc 3 ^ c.rise * 3 ^ (List.map Circuit.rise rest).sum
        ≤ (3 * (3 ^ c.rise - 2 ^ c.rise)) * 3 ^ (List.map Circuit.rise rest).sum :=
          Nat.mul_le_mul_right _ hdiff
      _ = 3 * (3 ^ (List.map Circuit.rise rest).sum * (3 ^ c.rise - 2 ^ c.rise)) := by ring
      _ ≤ 3 * (3 ^ (List.map Circuit.rise rest).sum * (3 ^ c.rise - 2 ^ c.rise) +
            2 ^ c.rise * 2 ^ c.fall * circuitOffset rest) := by omega

/-- **Honest Wall (`wave25a_honest_wall`):** explicitly proves BOTH fundamental mathematical walls
left open by Wave 25A:
1. **Zero-Cancellation (`g = 1`) Impossibility Wall:** For EVERY nonempty valid word `T`,
   `3^(circuitOdds T) ≤ 3 * circuitOffset T`! Consequently, when `gcd(|D(T)|, C(T)) = 1`
   (`|D₀| = |D(T)|`, `|C₀| = C(T)`), NEITHER the bounded-discrepancy reduced-subword engine
   (for ANY `G ≥ 2, Bdisc, K : ℕ`) NOR the unrestricted engine (for ANY `G ≥ 3` and `S_w - K_w ≥ S_T - K_T`)
   can EVER fire!
2. **Subword Entropy / Density Wall:** For EVERY block odd-step length `k ≥ 2` and `M ≥ 1`:
   - `2^M * 2^((2 * k - 1) * M) = 2^(2 * M * k)`, so the `2^M` complemented-pair subwords occupy
     only an exponentially tiny `2^(-(2k - 1) M)` fraction of `{0, 1}^{2Mk}`;
   - once `K < 2^((2 * k - 1) * M)` (which holds at the `O(log K)` threshold!), the union bound
     across all `K` positions satisfies `K * 2^M < 2^(2 * M * k)`, so a generic random word of
     length `K` still avoids ALL `compPairWord` subwords of length `Θ(log K)`! -/
theorem wave25a_honest_wall :
    (∀ (T : List Circuit), ValidWord T → T ≠ [] → 3 ^ circuitOdds T ≤ 3 * circuitOffset T) ∧
    (∀ (T : List Circuit) (G : ℤ) (Bdisc K : ℕ), ValidWord T → T ≠ [] → 2 ≤ G →
      ¬ (G * (|cutDenZ T| * (K : ℤ) + (circuitOffset T : ℤ)) * (2 : ℤ) ^ (Bdisc + 1) <
        (3 : ℤ) ^ circuitOdds T)) ∧
    (∀ (T w : List Circuit) (G : ℤ), ValidWord T → T ≠ [] → 3 ≤ G →
      circuitSteps T - circuitOdds T ≤ circuitSteps w - circuitOdds w →
      ¬ (G * (|cutDenZ T| + 2 * (circuitOffset T : ℤ)) * (2 : ℤ) ^ (circuitSteps w - circuitOdds w) <
        2 * (2 : ℤ) ^ (circuitSteps T - circuitOdds T) * (3 : ℤ) ^ circuitOdds T)) ∧
    (∀ (k M : ℕ), 2 ≤ k → 1 ≤ M → 2 ^ M * 2 ^ ((2 * k - 1) * M) = 2 ^ (2 * M * k)) ∧
    (∀ (k M K : ℕ), 2 ≤ k → 1 ≤ M → K < 2 ^ ((2 * k - 1) * M) → K * 2 ^ M < 2 ^ (2 * M * k)) := by
  refine ⟨fun T hv hne => three_mul_circuitOffset_ge_three_pow hv hne, ?_, ?_, ?_, ?_⟩
  · intro T G Bdisc K hv hne hG hlt
    have h3 : (3 : ℤ) ^ circuitOdds T ≤ 3 * (circuitOffset T : ℤ) := by
      exact_mod_cast three_mul_circuitOffset_ge_three_pow hv hne
    have h2 : (2 : ℤ) ≤ (2 : ℤ) ^ (Bdisc + 1) := by
      calc (2 : ℤ) = (2 : ℤ) ^ 1 := by norm_num
        _ ≤ (2 : ℤ) ^ (Bdisc + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hDK0 : 0 ≤ |cutDenZ T| * (K : ℤ) := mul_nonneg (abs_nonneg _) (Int.natCast_nonneg K)
    have hC0 : (0 : ℤ) ≤ (circuitOffset T : ℤ) := Int.natCast_nonneg _
    have h1 : (circuitOffset T : ℤ) ≤ |cutDenZ T| * (K : ℤ) + (circuitOffset T : ℤ) := by linarith
    have hG2 : 2 * (circuitOffset T : ℤ) ≤ G * (|cutDenZ T| * (K : ℤ) + (circuitOffset T : ℤ)) := by
      nlinarith
    have h4 : 4 * (circuitOffset T : ℤ) ≤
        G * (|cutDenZ T| * (K : ℤ) + (circuitOffset T : ℤ)) * (2 : ℤ) ^ (Bdisc + 1) := by
      nlinarith
    linarith
  · intro T w G hv hne hG hsub hlt
    have h3 : (3 : ℤ) ^ circuitOdds T ≤ 3 * (circuitOffset T : ℤ) := by
      exact_mod_cast three_mul_circuitOffset_ge_three_pow hv hne
    have hpow : (2 : ℤ) ^ (circuitSteps T - circuitOdds T) ≤
        (2 : ℤ) ^ (circuitSteps w - circuitOdds w) := pow_le_pow_right₀ (by norm_num) hsub
    have hC0 : (0 : ℤ) ≤ (circuitOffset T : ℤ) := Int.natCast_nonneg _
    have hD0 : 0 ≤ |cutDenZ T| := abs_nonneg _
    have h1 : 6 * (circuitOffset T : ℤ) ≤ G * (|cutDenZ T| + 2 * (circuitOffset T : ℤ)) := by
      nlinarith
    have h2 : 2 * (2 : ℤ) ^ (circuitSteps T - circuitOdds T) * (3 : ℤ) ^ circuitOdds T ≤
        G * (|cutDenZ T| + 2 * (circuitOffset T : ℤ)) *
          (2 : ℤ) ^ (circuitSteps w - circuitOdds w) := by
      calc 2 * (2 : ℤ) ^ (circuitSteps T - circuitOdds T) * (3 : ℤ) ^ circuitOdds T
          ≤ 2 * (2 : ℤ) ^ (circuitSteps T - circuitOdds T) * (3 * (circuitOffset T : ℤ)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (6 * (circuitOffset T : ℤ)) * (2 : ℤ) ^ (circuitSteps T - circuitOdds T) := by ring
        _ ≤ (G * (|cutDenZ T| + 2 * (circuitOffset T : ℤ))) *
              (2 : ℤ) ^ (circuitSteps w - circuitOdds w) :=
            mul_le_mul h1 hpow (by positivity) (by positivity)
    linarith
  · intro k M hk hM
    rw [← pow_add]
    congr 1
    have h1 : 1 ≤ 2 * k := by omega
    calc M + (2 * k - 1) * M = (1 + (2 * k - 1)) * M := by ring
      _ = 2 * k * M := by rw [Nat.add_sub_cancel' h1]
      _ = 2 * M * k := by ring
  · intro k M K hk hM hK
    have hid : 2 ^ M * 2 ^ ((2 * k - 1) * M) = 2 ^ (2 * M * k) := by
      rw [← pow_add]
      congr 1
      have h1 : 1 ≤ 2 * k := by omega
      calc M + (2 * k - 1) * M = (1 + (2 * k - 1)) * M := by ring
        _ = 2 * k * M := by rw [Nat.add_sub_cancel' h1]
        _ = 2 * M * k := by ring
    calc K * 2 ^ M < 2 ^ ((2 * k - 1) * M) * 2 ^ M := Nat.mul_lt_mul_of_pos_right hK (by positivity)
      _ = 2 ^ M * 2 ^ ((2 * k - 1) * M) := by ring
      _ = 2 ^ (2 * M * k) := hid

end Pillar3TestsAndHonestWall

end Collatz.Wave25.AperiodicReducedSubwordExclusions

/-! ## Axiom audit: every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound` -/

#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.subword_exact_elim
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.subword_exact_elim_prefix
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.reduced_subword_exact_elim
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.reduced_subword_exact_elim_prefix
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.reduced_subword_gcd_exists
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.wordPow_reduced_factor
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.reduced_subword_cycle_equation
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.reduced_subword_cycle_dvd
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.reduced_subword_residue_ne_zero
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.reducedResidue_bounded_disc_bound
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.reducedResidue_unrestricted_bound
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.universal_reduced_subword_bounded_disc_no_cycle
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.universal_reduced_subword_bounded_disc_no_cycle_allK
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.universal_reduced_subword_bounded_disc_no_cycle_t13
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.universal_reduced_subword_unrestricted_no_cycle
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.universal_reduced_subword_unrestricted_no_cycle_allK
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.universal_reduced_subword_unrestricted_no_cycle_t13
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.boolListsOfLen_card
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.boolListsOfLen_mem_length
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.blockWord_append
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.blockWord_counts
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.blockWord_length
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.blockWord_valid
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.bitWeight_add_comp
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.bitWeight_bounds
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.circuitOffset_blockWord
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.circuitOffset_blockWord_bounds
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.compPairWord_geom_dvd_gcd
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.balanced_rfold_aperiodic_gcd
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.blockWord_injective_of_eq_length
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.compPairWord_injective
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.compPairWord_finset_card
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.compPairWord_not_square
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.compPairWord_not_power_of_pow2
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.thueMorseBits_length
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.thueMorseWord_succ_eq_compPair
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.thueMorseBits_overlap_free
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.thueMorseBits_cube_free
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.thueMorseBits_non_sturmian
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.thueMorseWord_not_power
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.compPair_bounded_disc_no_cycle
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.compPair_expanding_bounded_disc_no_cycle
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.thueMorse_aperiodic_subword_no_cycle
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.compPair_unrestricted_no_cycle
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.wave25a_pair_catalog
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.universal_unrestricted_aperiodic_scon25_no_cycle
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.universal_unrestricted_aperiodic_scon26_no_cycle
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.universal_unrestricted_aperiodic_exp46_no_cycle
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.universal_bounded_disc_reduced_class_no_cycle
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.universal_unrestricted_reduced_class_no_cycle
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.wave25a_classes_anchored_to_frozen_iter
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.universal_bounded_disc_aperiodic_large
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.universal_unrestricted_aperiodic_large
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.wave25a_aperiodic_ologk_nonflat_witnesses
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.wave25a_aperiodic_unrestricted_nonflat_witnesses
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.wave25a_three_n_minus_one_sign_breaking
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.wave25a_deletion_countermodels
#print axioms Collatz.Wave25.AperiodicReducedSubwordExclusions.wave25a_honest_wall
