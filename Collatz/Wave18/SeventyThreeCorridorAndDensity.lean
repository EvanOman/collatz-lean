import Collatz.Wave17.OddFloor190537AndSeventyThree
import Collatz.Wave17.MultiSwapCorridorAndEscapeDensity
import Collatz.Wave16.SeventyTwoUnconditional

/-!
# Wave 18A — Compressed `m = 73` Corridor Checker & First Density-Form Cycle Obstructions

This module advances two orthogonal positive frontiers (strictly targeted imports, zero
monolithic `import Mathlib`, zero `sorry` / `admit` / `native_decide` / custom `axiom`):

## Pillar 1 — Compressed `m = 73` Corridor Checker, Mod-12 Filter, Tight Ceiling & Raised Floor
Building directly on Wave 17D (`seventy_three_exponents_pinned`, `seventy_three_valley_profile`,
`universal_min_valley_ge_6174023680`) and Wave 16A's symbolic corridor framework:
- Proves **`valley_mod_three_ne_zero`** (every valley `v` of every nonempty closed circuit path
  satisfies `v % 3 ≠ 0`) and **`minimal_valley_mod_twelve`** (every minimal valley `n` of every
  nontrivial cycle satisfies `n % 12 = 7 ∨ n % 12 = 11`).
- Proves **`seventy_three_low_valley_tight`**: every nontrivial 73-circuit cycle has a valley
  strictly below **`45,757,000,000`**, cutting `22,962,476,736` (`36.71%`) off the top of
  Wave 17D's `[6,174,023,680, 2^36)` corridor before scanning begins.
- Builds the **11-slot compressed corridor checker** (`scan73`, `shard73`) incorporating:
  1. 11-slot caps `(2, 3, 4, 5, 6, 7, 11)` below `(2^34, 2^35, 2^36, 2^38, 2^42, 2^49, 2^84)`,
  2. an **O(1) multi-bit valley jump rule (`tryJumpP`)** certified by `3^t (w + 1) ≤ 2^(t+1) Z`
     and exact mod-`2^t` congruence checking (jumping up to `23` bits in one step and bulk-killing
     classes when `cnt ≤ j0`),
  3. a **mod-3 minimal-valley leaf filter (`soloMod3`)** killing `1/3` of all solo leaves in O(1)
     without duplicating the upper 2-adic tree, and
  4. kernel-optimal `SOLO_MAX = 4`.
- Proves `scan73_sound`, `shard73_sound`, `class73_split`, `corridor73_of_class`.
- Certifies **`corridor73_floor_certificate`** (`CorridorEmpty73 6174023680 6250000000`, 138
  kernel-checked leaves), raising the unconditional 73-circuit valley floor in-file to
  **`6,250,000,000`** (`seventy_three_valley_floor_raised`) and proving the residual reductions
  `seventy_three_of_residual_corridor` and `seventy_three_of_residual_scan` on
  `[6,250,000,000, 45,757,000,000)`.

## Pillar 2 — First Density-Form Cycle Obstructions (All Arbitrary Circuit Words)
Addressing Wave 16D Acceptance Tests #1 and #2, anchored to `raw_floor_6174023680`
(`X₀ = 6,174,023,680`) and `universal_logGap_two_sevenths_bound` (`2K / (7 X₀ - 1)`):
- **`cycle_step_ratio_tight_pinning`** & **`cycle_fall_ratio_tight_pinning`**: pins `S / K`
  and `F / K` of EVERY nontrivial Collatz cycle to **9 decimal places**
  (`15849625007 * K < 10^10 * S < 15849625008 * K`, `log₂ 3 < S/K < log₂ 3 + 10⁻¹⁰`).
- **`cycle_circuit_density_upper`**: `10^10 * m < 5849625008 * K` (every cycle has `< 0.585 K`
  circuits, average rise `> 1.7095`).
- **`cycle_defect_balance_law`** & **`cycle_pos_defect_rise_density_lower`**: exact global
  linear-density coupling between nonpositive-defect circuits `m_neg`, positive-defect circuits
  `m_pos`, and positive-defect odd steps `K_pos` (`70951129 * m_neg + 170951129 * m_pos <
  10^8 * K_pos + 12 * K`).
- **`cycle_high_rise_density_lower`**: `4150374992 * K < 10^10 * K_{≥2}` — generalizes Wave 16D's
  flat-word `0.4146 K` lower bound to **ALL arbitrary circuit words** (sharpened to `> 41.5037%`).
- **`cycle_high_fall_density_upper`**: exact density cap on circuits with `c.fall ≥ L₀` for all
  `L₀ ≥ 2`.
- **`cycle_trivial_vs_high_rise_density`**: proves that `m₁ / K ≥ 0.17` forces positive excess rise
  of height `k_i ≥ 3` (`∑ (k_i - 2) > 0`), and `m₁ / K ≥ 0.4151` forces `K_pos > 0.2945 K`,
  `K_{≥2} > 0.4150 K`, and `∑ (k_i - 2) > 0.2451 K`.
- **`cycle_flat_exact_densities`**: pins both `(1,1)` and `(2,1)` densities on any flat cycle to
  9 decimal places.
- **`cycle_d_specificity_3n_plus_5_and_13`**: explicitly exhibits kernel-checked `DPath 5`
  (`x = 23`, `S/K = 5/3`) and `DPath 13` (`x = 319`, `S/K = 8/5`) cycles violating the 9-decimal
  pinning and density laws, certifying genuine `d = 1` specificity (Wave 16D Test #2).
-/

namespace Collatz.Wave18.SeventyThreeCorridorAndDensity

open Collatz Collatz.Theory Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
open Collatz.Wave12.RedTeam Collatz.Wave15.MultiPerturbationExclusion
open Collatz.Wave15D (FlatWord countOneOne countTwoOne)
open Collatz.Wave16A (thr RiseEnd FallEnd)
open Collatz.Wave16D (posDefectCount)
open Collatz.Wave17.OddFloor190537AndSeventyThree

set_option quotPrecheck false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

local elab "p5% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave5.UnconditionalCircuits
      (`Collatz.Wave5A ++ n.getId.eraseMacroScopes))

/-! ## Section 1: Pillar 1 — Mod-12 Minimal-Valley Filter, Tight `45.757B` Ceiling & Compressed 11-Slot Checker -/

section Pillar1Mod12AndCeiling

private theorem fits_end_mod_three {u v : ℕ} {c : Circuit} (hf : c.Fits u v) : v % 3 ≠ 0 := by
  obtain ⟨a, hk, -, -, hy, -⟩ := hf
  obtain ⟨k', hk'⟩ : ∃ k', c.rise = k' + 1 := ⟨c.rise - 1, by omega⟩
  rw [hk', pow_succ] at hy
  intro h3
  have h1 : (2 ^ c.fall * v + 1) % 3 = 1 := by
    have : (2 ^ c.fall * v) % 3 = 0 := by
      rw [Nat.mul_mod, h3, Nat.mul_zero, Nat.zero_mod]
    omega
  have h0 : (3 ^ k' * 3 * a) % 3 = 0 := by
    have : 3 ^ k' * 3 * a = 3 * (3 ^ k' * a) := by ring
    rw [this]
    exact Nat.mul_mod_right 3 _
  omega

private theorem path_end_mod_three {x y : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs y) (ne : cs ≠ []) : y % 3 ≠ 0 := by
  induction p with
  | nil => exact absurd rfl ne
  | @cons a b z c rest hf p' ih =>
    cases rest with
    | nil =>
      cases p'
      exact fits_end_mod_three hf
    | cons _ _ => exact ih (by simp)

private theorem valleys_append_18 {x y : ℕ} {a : List Circuit} (b : List Circuit)
    (p : CircuitPath x a y) :
    circuitValleys x (a ++ b) = circuitValleys x a ++ circuitValleys y b := by
  induction p with
  | nil => rfl
  | cons f _ ih => simp only [List.cons_append, circuitValleys, f.next_eq, ih]

/-- **Universal Mod-3 Valley Filter:**
Every valley `v` of every nonempty closed positive Collatz circuit path satisfies `3 ∤ v`
(`v % 3 ≠ 0`), because `v` is the exit of a circuit `2^l · v + 1 = 3^k · a` with `k ≥ 1`. -/
theorem valley_mod_three_ne_zero {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) : ∀ v ∈ circuitValleys x cs, v % 3 ≠ 0 := by
  intro v hv
  obtain ⟨a, b, rfl, pa, pb⟩ := (p5% rotateAt) p hv
  have q : CircuitPath v (b ++ a) v := (p5% joinPath) pb pa
  have hne' : b ++ a ≠ [] := by
    intro h
    have h1 : (a ++ b).length = (b ++ a).length := by simp [Nat.add_comm]
    rw [h] at h1
    exact ne (List.eq_nil_of_length_eq_zero h1)
  exact path_end_mod_three q hne'

/-- **Universal Mod-12 Minimal-Valley Filter:**
Every minimal valley `n` of every nontrivial (`x ≠ 1`, `cs ≠ []`) closed Collatz circuit path
satisfies **`n % 12 = 7 ∨ n % 12 = 11`** (only 2 of 12 residue classes: `n % 4 = 3` because
`n % 4 = 1 ⇒ (3n + 1)/4 < n` for `n > 1`, and `n % 3 ≠ 0` from `valley_mod_three_ne_zero`). -/
theorem minimal_valley_mod_twelve {x n : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (nx : x ≠ 1)
    (hn_mem : n ∈ circuitValleys x cs) (hn_min : ∀ v ∈ circuitValleys x cs, n ≤ v) :
    n % 12 = 7 ∨ n % 12 = 11 := by
  have hn3 : n % 3 ≠ 0 := valley_mod_three_ne_zero p ne n hn_mem
  have hn_gt1 : 1 < n := by
    have hfl := universal_min_valley_ge_6174023680 p ne nx n hn_mem
    omega
  obtain ⟨a, b, rfl, pa, pb⟩ := (p5% rotateAt) p hn_mem
  have q : CircuitPath n (b ++ a) n := (p5% joinPath) pb pa
  have hne' : b ++ a ≠ [] := by
    intro h
    have h1 : (a ++ b).length = (b ++ a).length := by simp [Nat.add_comm]
    rw [h] at h1
    exact ne (List.eq_nil_of_length_eq_zero h1)
  have hval_sub : ∀ w ∈ circuitValleys n (b ++ a), w ∈ circuitValleys x (a ++ b) := by
    intro w hw
    rw [valleys_append_18 a pb] at hw
    rw [valleys_append_18 b pa]
    simp only [List.mem_append] at hw ⊢
    exact hw.symm
  cases hba : b ++ a with
  | nil => exact absurd hba hne'
  | cons c rest =>
    rw [hba] at q
    cases q with
    | @cons _ y1 _ _ _ hf prest =>
      have hy1_ge : n ≤ y1 := by
        cases rest with
        | nil =>
          cases prest
          exact le_rfl
        | cons c2 rest2 =>
          have hy1_mem : y1 ∈ circuitValleys n (b ++ a) := by
            rw [hba]
            simp [circuitValleys, hf.next_eq]
          exact hn_min y1 (hval_sub y1 hy1_mem)
      obtain ⟨u, hk, hl, hxeq, hyeq, -⟩ := hf
      have hn_odd : n % 2 = 1 := by
        obtain ⟨k', hk'⟩ : ∃ k', c.rise = k' + 1 := ⟨c.rise - 1, by omega⟩
        rw [hk', pow_succ] at hxeq
        have : (n + 1) % 2 = 0 := by
          have : 2 ^ k' * 2 * u = 2 * (2 ^ k' * u) := by ring
          rw [hxeq, this]; exact Nat.mul_mod_right 2 _
        omega
      have hn4_ne1 : n % 4 ≠ 1 := by
        intro h1
        have hk1 : c.rise = 1 := by
          by_contra hne1
          have hk2 : 2 ≤ c.rise := by omega
          obtain ⟨k', hk'⟩ : ∃ k', c.rise = k' + 2 := ⟨c.rise - 2, by omega⟩
          rw [hk', pow_add] at hxeq
          have h4 : (n + 1) % 4 = 0 := by
            have : 2 ^ k' * 2 ^ 2 * u = 4 * (2 ^ k' * u) := by ring
            rw [hxeq, this]; exact Nat.mul_mod_right 4 _
          omega
        rw [hk1, pow_one] at hxeq hyeq
        have hstep : 2 ^ (c.fall + 1) * y1 = 3 * n + 1 := by
          have h2f : 2 ^ (c.fall + 1) * y1 = 2 * (2 ^ c.fall * y1) := by rw [pow_succ]; ring
          have : 2 * (2 ^ c.fall * y1 + 1) = 3 * (2 * u) := by rw [hyeq]; ring
          rw [← hxeq] at this
          omega
        have hpow4 : 4 ≤ 2 ^ (c.fall + 1) := by
          have : 2 ^ 2 ≤ 2 ^ (c.fall + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          simpa using this
        have h4y : 4 * y1 ≤ 3 * n + 1 := by
          calc 4 * y1 ≤ 2 ^ (c.fall + 1) * y1 := Nat.mul_le_mul_right y1 hpow4
            _ = 3 * n + 1 := hstep
        omega
      omega

private def High18 (T : ℕ) (vs : List ℕ) : ℕ :=
  vs.countP (fun v => decide (T ≤ v))

private theorem high18_add_low (T : ℕ) (vs : List ℕ) :
    High18 T vs + vs.countP (fun v => decide (v < T)) = vs.length := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    simp only [High18, List.countP_cons, List.length_cons] at ih ⊢
    by_cases h : T ≤ v
    · have hnot : ¬ v < T := by omega
      simp only [h, hnot, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega
    · have hlt : v < T := by omega
      simp only [h, hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

private theorem sixBands45B (vs : List ℕ) (hfloor : ∀ v ∈ vs, 45757000000 ≤ v) :
    (vs.map (fun (v : ℕ) => (1 : ℝ) / (v : ℝ))).sum ≤
      (vs.length : ℝ) / 45757000000 -
      (High18 (2 ^ 36) vs : ℝ) * (1 / 45757000000 - 1 / 2 ^ 36) -
      (High18 (2 ^ 38) vs : ℝ) * (1 / 2 ^ 36 - 1 / 2 ^ 38) -
      (High18 (2 ^ 42) vs : ℝ) * (1 / 2 ^ 38 - 1 / 2 ^ 42) -
      (High18 (2 ^ 49) vs : ℝ) * (1 / 2 ^ 42 - 1 / 2 ^ 49) -
      (High18 (2 ^ 84) vs : ℝ) * (1 / 2 ^ 49 - 1 / 2 ^ 84) := by
  induction vs with
  | nil => simp [High18]
  | cons v rest ih =>
    have hv : 45757000000 ≤ v := hfloor v (by simp)
    have hrest := ih (fun w hw => hfloor w (by simp [hw]))
    have hinv : ∀ T : ℕ, 0 < T → T ≤ v → (1 : ℝ) / (v : ℝ) ≤ 1 / (T : ℝ) := by
      intro T hT hTv
      exact one_div_le_one_div_of_le (by exact_mod_cast hT) (by exact_mod_cast hTv)
    have hstep :
        (1 : ℝ) / (v : ℝ) ≤
          1 / 45757000000 -
          (if 2 ^ 36 ≤ v then (1 : ℝ) else 0) * (1 / 45757000000 - 1 / 2 ^ 36) -
          (if 2 ^ 38 ≤ v then (1 : ℝ) else 0) * (1 / 2 ^ 36 - 1 / 2 ^ 38) -
          (if 2 ^ 42 ≤ v then (1 : ℝ) else 0) * (1 / 2 ^ 38 - 1 / 2 ^ 42) -
          (if 2 ^ 49 ≤ v then (1 : ℝ) else 0) * (1 / 2 ^ 42 - 1 / 2 ^ 49) -
          (if 2 ^ 84 ≤ v then (1 : ℝ) else 0) * (1 / 2 ^ 49 - 1 / 2 ^ 84) := by
      by_cases h84 : 2 ^ 84 ≤ v
      · have h49 : 2 ^ 49 ≤ v := (by decide : 2 ^ 49 ≤ 2 ^ 84).trans h84
        have h42 : 2 ^ 42 ≤ v := (by decide : 2 ^ 42 ≤ 2 ^ 49).trans h49
        have h38 : 2 ^ 38 ≤ v := (by decide : 2 ^ 38 ≤ 2 ^ 42).trans h42
        have h36 : 2 ^ 36 ≤ v := (by decide : 2 ^ 36 ≤ 2 ^ 38).trans h38
        simp only [h84, h49, h42, h38, h36, ↓reduceIte]
        have := hinv (2 ^ 84) (by decide) h84
        push_cast at this; linarith
      · by_cases h49 : 2 ^ 49 ≤ v
        · have h42 : 2 ^ 42 ≤ v := (by decide : 2 ^ 42 ≤ 2 ^ 49).trans h49
          have h38 : 2 ^ 38 ≤ v := (by decide : 2 ^ 38 ≤ 2 ^ 42).trans h42
          have h36 : 2 ^ 36 ≤ v := (by decide : 2 ^ 36 ≤ 2 ^ 38).trans h38
          simp only [h84, h49, h42, h38, h36, ↓reduceIte]
          have := hinv (2 ^ 49) (by decide) h49
          push_cast at this; linarith
        · by_cases h42 : 2 ^ 42 ≤ v
          · have h38 : 2 ^ 38 ≤ v := (by decide : 2 ^ 38 ≤ 2 ^ 42).trans h42
            have h36 : 2 ^ 36 ≤ v := (by decide : 2 ^ 36 ≤ 2 ^ 38).trans h38
            simp only [h84, h49, h42, h38, h36, ↓reduceIte]
            have := hinv (2 ^ 42) (by decide) h42
            push_cast at this; linarith
          · by_cases h38 : 2 ^ 38 ≤ v
            · have h36 : 2 ^ 36 ≤ v := (by decide : 2 ^ 36 ≤ 2 ^ 38).trans h38
              simp only [h84, h49, h42, h38, h36, ↓reduceIte]
              have := hinv (2 ^ 38) (by decide) h38
              push_cast at this; linarith
            · by_cases h36 : 2 ^ 36 ≤ v
              · simp only [h84, h49, h42, h38, h36, ↓reduceIte]
                have := hinv (2 ^ 36) (by decide) h36
                push_cast at this; linarith
              · simp only [h84, h49, h42, h38, h36, ↓reduceIte]
                have := hinv 45757000000 (by decide) hv
                push_cast at this; linarith
    have hcnt : ∀ T, (High18 T (v :: rest) : ℝ) =
        (High18 T rest : ℝ) + (if T ≤ v then 1 else 0) := by
      intro T
      by_cases h : T ≤ v
      · simp [High18, h]
      · simp [High18, h]
    have hmap : ((v :: rest).map (fun (x : ℕ) => (1 : ℝ) / (x : ℝ))).sum =
        (1 : ℝ) / (v : ℝ) + (rest.map (fun (x : ℕ) => (1 : ℝ) / (x : ℝ))).sum := by
      simp
    have hlen : ((v :: rest).length : ℝ) = (rest.length : ℝ) + 1 := by simp
    rw [hmap, hlen, hcnt (2 ^ 36), hcnt (2 ^ 38), hcnt (2 ^ 42), hcnt (2 ^ 49), hcnt (2 ^ 84)]
    linarith

/-- **Tightened Reciprocal-Sum Ceiling for `m = 73` (`< 45,757,000,000`):**
Every nontrivial 73-circuit Collatz cycle has a valley strictly below `45,757,000,000`
(tightening Wave 17D's `2^36 = 68,719,476,736` by `22,962,476,736` — cutting `36.71%` off
the top of the `[6,174,023,680, 2^36)` corridor before scanning begins!). -/
theorem seventy_three_low_valley_tight {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 73) (nx : x ≠ 1) :
    ∃ v ∈ circuitValleys x cs, v < 45757000000 := by
  by_contra! all
  obtain ⟨len, hK, hS⟩ := seventy_three_exponents_pinned p ne size nx
  obtain ⟨-, -, -, c36, c38, c42, c49, c84⟩ := seventy_three_valley_profile p ne size nx
  have vl : (circuitValleys x cs).length = 73 := by
    rw [(p5% valley_len) x cs, len]
  have h36 : 69 ≤ High18 (2 ^ 36) (circuitValleys x cs) := by
    have := high18_add_low (2 ^ 36) (circuitValleys x cs); omega
  have h38 : 68 ≤ High18 (2 ^ 38) (circuitValleys x cs) := by
    have := high18_add_low (2 ^ 38) (circuitValleys x cs); omega
  have h42 : 67 ≤ High18 (2 ^ 42) (circuitValleys x cs) := by
    have := high18_add_low (2 ^ 42) (circuitValleys x cs); omega
  have h49 : 66 ≤ High18 (2 ^ 49) (circuitValleys x cs) := by
    have := high18_add_low (2 ^ 49) (circuitValleys x cs); omega
  have h84 : 62 ≤ High18 (2 ^ 84) (circuitValleys x cs) := by
    have := high18_add_low (2 ^ 84) (circuitValleys x cs); omega
  have r36 : (69 : ℝ) ≤ High18 (2 ^ 36) (circuitValleys x cs) := by exact_mod_cast h36
  have r38 : (68 : ℝ) ≤ High18 (2 ^ 38) (circuitValleys x cs) := by exact_mod_cast h38
  have r42 : (67 : ℝ) ≤ High18 (2 ^ 42) (circuitValleys x cs) := by exact_mod_cast h42
  have r49 : (66 : ℝ) ≤ High18 (2 ^ 49) (circuitValleys x cs) := by exact_mod_cast h49
  have r84 : (62 : ℝ) ≤ High18 (2 ^ 84) (circuitValleys x cs) := by exact_mod_cast h84
  have mix := sixBands45B (circuitValleys x cs) all
  rw [vl] at mix
  have gapSum := (individual_reciprocal_gap p ne).trans_le mix
  obtain ⟨l, u, a, b⟩ := (p5% narrow_logs)
  rw [hS, hK] at gapSum
  norm_num only [logGap, Nat.reducePow, Nat.cast_ofNat] at gapSum r36 r38 r42 r49 r84
  linarith only [r36, r38, r42, r49, r84, gapSum, l, u, a, b]

end Pillar1Mod12AndCeiling

/-! ## Section 2: Compressed 11-Slot `m = 73` Corridor Semantics, Checker & Soundness -/

section Pillar1CorridorChecker

private theorem thr_mono {i j : ℕ} (h : i ≤ j) (hj : j < 7) : thr i ≤ thr j := by
  interval_cases j <;> interval_cases i <;> simp [thr]

/-- `Arr73 N y r L`: `y` starts an open circuit path of at least `L` circuits with all valleys
`≥ N`, at most `r i` valleys below `thr i`, and `N % 3 ≠ 0` (every minimal valley of a closed
cycle satisfies `3 ∤ N`). -/
def Arr73 (N y : ℕ) (r : ℕ → ℕ) (L : ℕ) : Prop :=
  N % 3 ≠ 0 ∧ ∃ ds z, CircuitPath y ds z ∧ L ≤ ds.length ∧ (∀ v ∈ circuitValleys y ds, N ≤ v) ∧
    ∀ i, i < 7 → (circuitValleys y ds).countP (fun v => decide (v < thr i)) ≤ r i

/-- A future of the current value in the `m = 73` corridor. -/
def Fut73 (prev : Bool) (N x : ℕ) (r : ℕ → ℕ) (L : ℕ) : Prop :=
  ∃ y, (match prev with
    | true => RiseEnd x y
    | false => FallEnd x y) ∧ Arr73 N y r L

private theorem arr73_step {N y L : ℕ} {r : ℕ → ℕ} (h : Arr73 N y r L) (hL : 0 < L) :
    N ≤ y ∧ y % 2 = 1 ∧ (∀ i, i < 7 → y < thr i → 0 < r i) ∧
    ∃ y1, RiseEnd y y1 ∧ Arr73 N y1 (fun i => r i - (if y < thr i then 1 else 0)) (L - 1) := by
  obtain ⟨hN3, ds, z, p, len, fl, cnt⟩ := h
  cases p with
  | nil => simp at len; omega
  | @cons _ y1 _ c ds' f rest =>
    have hv : circuitValleys y (c :: ds') = y :: circuitValleys y1 ds' := by
      simp [circuitValleys, f.next_eq]
    rw [hv] at fl cnt
    obtain ⟨a, hk, hl, hx, hy, hodd⟩ := f
    have yodd : y % 2 = 1 := by
      obtain ⟨k, hk'⟩ : ∃ k, c.rise = k + 1 := ⟨c.rise - 1, by omega⟩
      rw [hk', pow_succ] at hx
      have : (y + 1) % 2 = 0 := by rw [hx, Nat.mul_assoc, Nat.mul_comm, Nat.mul_assoc]; simp
      omega
    have cnt' : ∀ i, i < 7 → (circuitValleys y1 ds').countP (fun v => decide (v < thr i)) +
        (if y < thr i then 1 else 0) ≤ r i := by
      intro i hi
      have := cnt i hi
      rw [List.countP_cons] at this
      simpa using this
    refine ⟨fl y (by simp), yodd, ?_, y1, ⟨c.rise, c.fall, a, hl, hx, hy, hodd⟩, hN3, ds', z, rest,
      ?_, ?_, ?_⟩
    · intro i hi lt
      have := cnt' i hi
      simp only [lt, ↓reduceIte] at this
      omega
    · simp at len; omega
    · exact fun v hv => fl v (by simp [hv])
    · intro i hi
      have := cnt' i hi
      show _ ≤ r i - (if y < thr i then 1 else 0)
      split_ifs at this ⊢ <;> omega

private theorem riseEnd_odd {z y : ℕ} (h : RiseEnd z y) (hz : z % 2 = 1) :
    RiseEnd ((3 * z + 1) / 2) y := by
  obtain ⟨j, l, a, hl, hx, hy, hodd⟩ := h
  cases j with
  | zero =>
    exfalso
    obtain ⟨l, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    rw [pow_succ, pow_zero, Nat.one_mul] at hy
    rw [pow_zero, Nat.one_mul] at hx
    have : (2 ^ l * 2 * y) % 2 = 0 := by rw [Nat.mul_assoc, Nat.mul_comm, Nat.mul_assoc]; simp
    omega
  | succ j =>
    refine ⟨j, l, 3 * a, hl, ?_, ?_, hodd⟩
    · rw [pow_succ] at hx
      have e : z + 1 = 2 * (2 ^ j * a) := by rw [hx]; ring
      have : 2 ^ j * (3 * a) = 3 * (2 ^ j * a) := by ring
      rw [this]; omega
    · rw [hy, pow_succ]; ring

private theorem riseEnd_even {z y : ℕ} (h : RiseEnd z y) (hz : z % 2 = 0) : FallEnd (z / 2) y := by
  obtain ⟨j, l, a, hl, hx, hy, hodd⟩ := h
  cases j with
  | succ j =>
    exfalso
    rw [pow_succ] at hx
    have : (2 ^ j * 2 * a) % 2 = 0 := by rw [Nat.mul_assoc, Nat.mul_comm, Nat.mul_assoc]; simp
    omega
  | zero =>
    obtain ⟨l, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    refine ⟨l, ?_, hodd⟩
    rw [pow_zero, Nat.one_mul] at hx hy
    rw [pow_succ] at hy
    have e : z = 2 * (2 ^ l * y) := by
      have : 2 ^ l * 2 * y = 2 * (2 ^ l * y) := by ring
      omega
    rw [e]; simp

private theorem fallEnd_even {x y : ℕ} (h : FallEnd x y) (hx : x % 2 = 0) : FallEnd (x / 2) y := by
  obtain ⟨l, rfl, hodd⟩ := h
  cases l with
  | zero => simp at hx; omega
  | succ l =>
    refine ⟨l, ?_, hodd⟩
    have : 2 ^ (l + 1) * y = 2 * (2 ^ l * y) := by rw [pow_succ]; ring
    rw [this]; simp

private theorem fallEnd_odd {x y : ℕ} (h : FallEnd x y) (hx : x % 2 = 1) : x = y := by
  obtain ⟨l, rfl, _⟩ := h
  cases l with
  | zero => simp
  | succ l =>
    exfalso
    have : (2 ^ (l + 1) * y) % 2 = 0 := by rw [pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_assoc]; simp
    omega

private theorem fallEnd_le {x y : ℕ} (h : FallEnd x y) : y ≤ x := by
  obtain ⟨l, rfl, _⟩ := h
  exact Nat.le_mul_of_pos_left _ (by positivity)

/-! ### 11-slot bookkeeping for `m = 73` (`caps = (2, 3, 4, 5, 6, 7, 11)`) -/

/-- Modulus isolating the slots usable below `thr i` in an 11-bit mask. -/
def lim73 : ℕ → ℕ
  | 0 => 4
  | 1 => 8
  | 2 => 16
  | 3 => 32
  | 4 => 64
  | 5 => 128
  | _ => 2048

/-- Bitmask of the slots usable below `thr i` in an 11-bit mask. -/
def maskOf73 : ℕ → ℕ
  | 0 => 3
  | 1 => 7
  | 2 => 15
  | 3 => 31
  | 4 => 63
  | 5 => 127
  | _ => 2047

/-- Popcount of an 11-bit mask. -/
def pc11 (x : ℕ) : ℕ :=
  Nat.add (Nat.mod x 2) (Nat.add (Nat.mod (Nat.div x 2) 2) (Nat.add (Nat.mod (Nat.div x 4) 2)
    (Nat.add (Nat.mod (Nat.div x 8) 2) (Nat.add (Nat.mod (Nat.div x 16) 2)
      (Nat.add (Nat.mod (Nat.div x 32) 2) (Nat.add (Nat.mod (Nat.div x 64) 2)
        (Nat.add (Nat.mod (Nat.div x 128) 2) (Nat.add (Nat.mod (Nat.div x 256) 2)
          (Nat.add (Nat.mod (Nat.div x 512) 2) (Nat.mod (Nat.div x 1024) 2))))))))))

/-- `allow73 R i`: how many more valleys below `thr i` the 11-bit slot mask `R` permits. -/
def allow73 (R i : ℕ) : ℕ := pc11 (Nat.mod R (lim73 i))

/-- Admissible 11-bit slot masks (640 states: the four top slots `2^49` are consumed top-down). -/
def SlotInv73 (R : ℕ) : Prop :=
  R < 2048 ∧ (R / 128 = 15 ∨ R / 128 = 7 ∨ R / 128 = 3 ∨ R / 128 = 1 ∨ R / 128 = 0)

/-- `Z` is a threshold below which the free slots `R` permit no further valley. -/
def DeadThr73 (R Z : ℕ) : Prop := Z = 0 ∨ ∃ i, i < 7 ∧ Z = thr i ∧ allow73 R i = 0

/-! ### The compressed kernel-evaluable `m = 73` checker -/

noncomputable def bandMask73 (w : ℕ) : ℕ :=
  @Bool.rec (fun _ => ℕ)
   (@Bool.rec (fun _ => ℕ)
    (@Bool.rec (fun _ => ℕ)
     (@Bool.rec (fun _ => ℕ)
      (@Bool.rec (fun _ => ℕ)
       (@Bool.rec (fun _ => ℕ)
        (@Bool.rec (fun _ => ℕ) 0 2047 (Nat.ble w 19342813113834066795298815))
        127 (Nat.ble w 562949953421311))
       63 (Nat.ble w 4398046511103))
      31 (Nat.ble w 274877906943))
     15 (Nat.ble w 68719476735))
    7 (Nat.ble w 34359738367))
   3 (Nat.ble w 17179869183)

noncomputable def zOf73 (R : ℕ) : ℕ :=
  @Bool.rec (fun _ => ℕ) 0
   (@Bool.rec (fun _ => ℕ) 17179869184
    (@Bool.rec (fun _ => ℕ) 34359738368
     (@Bool.rec (fun _ => ℕ) 68719476736
      (@Bool.rec (fun _ => ℕ) 274877906944
       (@Bool.rec (fun _ => ℕ) 4398046511104
        (@Bool.rec (fun _ => ℕ) 562949953421312 19342813113834066795298816
          (Nat.beq (Nat.mod R 2048) 0))
        (Nat.beq (Nat.mod R 128) 0))
       (Nat.beq (Nat.mod R 64) 0))
      (Nat.beq (Nat.mod R 32) 0))
     (Nat.beq (Nat.mod R 16) 0))
    (Nat.beq (Nat.mod R 8) 0))
   (Nat.beq (Nat.mod R 4) 0)

noncomputable def take73 (R M : ℕ) : ℕ := Nat.sub R (Nat.pow 2 (Nat.log2 (Nat.land R M)))

abbrev K73 := ℕ → ℕ → ℕ → ℕ → ℕ → Bool → ℕ → ℕ → Bool
abbrev KS73 := ℕ → ℕ → Bool → ℕ → ℕ → Bool

noncomputable def upS73 (k : KS73) (a b R Z : ℕ) : Bool :=
  k a (Nat.div (Nat.add (Nat.mul 3 b) 1) 2) true R Z

noncomputable def arriveRS73 (k : KS73) (a b R : ℕ) : Bool := upS73 k a b R (zOf73 R)

noncomputable def arriveMS73 (k : KS73) (a b R M : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool) (arriveRS73 k a b (take73 R M)) (Nat.ble 1 M)
    (Nat.beq (Nat.land R M) 0)

noncomputable def fallS73 (k : KS73) (a b R Z : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool) true
    (@Bool.rec (fun _ => Bool) true (k a b false R Z) (Nat.ble a b)) (Nat.ble Z b)

noncomputable def oddS73 (k : KS73) (a b : ℕ) (prev : Bool) (R Z : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool) (arriveMS73 k a b R (bandMask73 b)) (upS73 k a b R Z) prev

noncomputable def stepS73 (k : KS73) : KS73 := fun a b prev R Z =>
  @Nat.rec (fun _ => Bool) (fallS73 k a (Nat.div b 2) R Z)
    (fun _ _ => oddS73 k a b prev R Z) (Nat.mod b 2)

noncomputable def solo73 (f : ℕ) : KS73 :=
  @Nat.rec (fun _ => KS73) (fun _ _ _ _ _ => false) (fun _ k => stepS73 k) f

/-- Single-candidate check with O(1) mod-3 minimal-valley kill (`3 ∣ a` dies immediately). -/
noncomputable def soloMod3 (a b : ℕ) (prev : Bool) (R Z : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool) (solo73 600 a b prev R Z) true (Nat.beq (Nat.mod a 3) 0)

noncomputable def soloAll73 (a m b s cnt : ℕ) (prev : Bool) (R Z : ℕ) : Bool :=
  @Nat.rec (fun _ => Bool) true
    (fun j ih => @Bool.rec (fun _ => Bool) false ih
      (soloMod3 (Nat.add a (Nat.mul m j)) (Nat.add b (Nat.mul s j)) prev R Z)) cnt

noncomputable def up73 (k : K73) (a m b sh cnt R Z : ℕ) : Bool :=
  k a m (Nat.div (Nat.add (Nat.mul 3 b) 1) 2) (Nat.mul 3 sh) cnt true R Z

/-- Fast modular inverse of odd `u` modulo `p2 = 2^t` (`u` itself for `t ≤ 3`, 3 Newton steps
otherwise; soundness never depends on this heuristic because `jumpCheck` certifies the residue). -/
noncomputable def invPow2Fast (u p2 t : ℕ) : ℕ :=
  @Bool.rec (fun _ => ℕ)
    (@Nat.rec (fun _ => ℕ → ℕ) (fun inv => inv)
      (fun _ ih inv =>
        ih (Nat.mod (Nat.mul inv (Nat.sub (Nat.add p2 2) (Nat.mod (Nat.mul u inv) p2))) p2))
      3 u)
    u (Nat.ble t 3)

/-- Heuristic jump depth `t` from `Z` and `w + 1` (capped at `28`; soundness never depends on
this heuristic because `tryJumpP` certifies `3^t * (w + 1) ≤ 2^(t + 1) * Z`). -/
noncomputable def guessT (w1 Z : ℕ) : ℕ :=
  let q := Nat.div (Nat.mul 2 Z) w1
  @Bool.rec (fun _ => ℕ)
    (let t := Nat.div (Nat.mul (Nat.log2 q) 17) 10
     @Bool.rec (fun _ => ℕ) 28 t (Nat.ble t 28))
    (@Bool.rec (fun _ => ℕ) 0 1 (Nat.ble (Nat.mul 3 w1) (Nat.mul 4 Z)))
    (Nat.ble q 1)

/-- Execute a certified `t`-bit valley jump: bulk-kill if `cnt ≤ j0`, otherwise advance `t + 1`
odd steps and thin the class modulus by `2^t` in O(1). -/
noncomputable def jumpExec (k : K73) (a m b sh cnt R Z p2 p3 j0 : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool)
    (let p3n := Nat.mul 3 p3
     let b_start := Nat.add b (Nat.mul (Nat.mul 2 sh) j0)
     let b_new := Nat.sub (Nat.mul (Nat.div (Nat.add b_start 1) (Nat.mul 2 p2)) p3n) 1
     let cnt_new := Nat.add (Nat.div (Nat.sub (Nat.sub cnt 1) j0) p2) 1
     k (Nat.add a (Nat.mul m j0)) (Nat.mul m p2) b_new (Nat.mul sh p3n) cnt_new true R Z)
    true (Nat.ble cnt j0)

/-- Certify `(u + sh * j0) % 2^t = 0` before jumping; fallback to `up73` otherwise. -/
noncomputable def jumpCheck (k : K73) (a m b sh cnt R Z p2 p3 u j0 : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool) (up73 k a m b sh cnt R Z)
    (jumpExec k a m b sh cnt R Z p2 p3 j0)
    (Nat.beq (Nat.mod (Nat.add u (Nat.mul sh j0)) p2) 0)

/-- Certified O(1) multi-bit valley jump rule: checks `3^t * (w + 1) ≤ 2 * 2^t * Z` and `sh % 2 = 1`. -/
noncomputable def tryJumpP (k : K73) (a m b sh cnt R Z w1 t p2 p3 : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool) (up73 k a m b sh cnt R Z)
    (@Bool.rec (fun _ => Bool)
      (let u := Nat.div (Nat.add b 1) 2
       let inv := invPow2Fast (Nat.mod sh p2) p2 t
       let j0 := Nat.mod (Nat.sub p2 (Nat.mod (Nat.mul u inv) p2)) p2
       jumpCheck k a m b sh cnt R Z p2 p3 u j0)
      (up73 k a m b sh cnt R Z) (Nat.beq (Nat.mod sh 2) 0))
    (Nat.ble (Nat.mul p3 w1) (Nat.mul (Nat.mul 2 p2) Z))

noncomputable def arriveRT73 (k : K73) (a m b sh cnt R Z w1 t : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool) (tryJumpP k a m b sh cnt R Z w1 t (Nat.pow 2 t) (Nat.pow 3 t))
    (up73 k a m b sh cnt R Z) (Nat.beq t 0)

noncomputable def arriveRZ73 (k : K73) (a m b sh cnt R Z w1 : ℕ) : Bool :=
  arriveRT73 k a m b sh cnt R Z w1 (guessT w1 Z)

noncomputable def arriveR73 (k : K73) (a m b sh cnt R w : ℕ) : Bool :=
  arriveRZ73 k a m b sh cnt R (zOf73 R) (Nat.add w 1)

noncomputable def arriveM73 (k : K73) (a m b sh cnt R w M : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool) (arriveR73 k a m b sh cnt (take73 R M) w) (Nat.ble 1 M)
    (Nat.beq (Nat.land R M) 0)

noncomputable def arriveW73 (k : K73) (a m b sh cnt R w : ℕ) : Bool :=
  arriveM73 k a m b sh cnt R w (bandMask73 w)

noncomputable def noDrop73 (a m b sh cnt w : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool) (Nat.ble (Nat.add a (Nat.mul m (Nat.sub cnt 1))) w)
    (Nat.ble a b) (Nat.ble sh m)

noncomputable def fallW73 (k : K73) (a m b sh cnt R Z w : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool) true
    (@Bool.rec (fun _ => Bool) true (k a m b sh cnt false R Z) (noDrop73 a m b sh cnt w))
    (Nat.ble Z w)

noncomputable def fall73 (k : K73) (a m b sh cnt R Z : ℕ) : Bool :=
  fallW73 k a m (Nat.div b 2) sh cnt R Z (Nat.add (Nat.div b 2) (Nat.mul sh (Nat.sub cnt 1)))

noncomputable def odd73 (k : K73) (a m b sh cnt : ℕ) (prev : Bool) (R Z : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool)
    (arriveW73 k a m b sh cnt R (Nat.add b (Nat.mul (Nat.mul 2 sh) (Nat.sub cnt 1))))
    (up73 k a m b sh cnt R Z) prev

noncomputable def step73 (k : K73) (a m b sh cnt : ℕ) (prev : Bool) (R Z : ℕ) : Bool :=
  @Nat.rec (fun _ => Bool) (fall73 k a m b sh cnt R Z)
    (fun _ _ => odd73 k a m b sh cnt prev R Z) (Nat.mod b 2)

/-- Split the class by parity of `j` when `s` is odd; classes with `cnt ≤ 4` go to `soloAll73`
(with O(1) mod-3 leaf filtering). -/
noncomputable def node73 (k : K73) : K73 := fun a m b s cnt prev R Z =>
  @Bool.rec (fun _ => Bool)
    (@Nat.rec (fun _ => Bool) (step73 k a m b (Nat.div s 2) cnt prev R Z)
      (fun _ _ => @Bool.rec (fun _ => Bool) false
        (step73 k (Nat.add a m) (Nat.mul 2 m) (Nat.add b s) s (Nat.div cnt 2) prev R Z)
        (step73 k a (Nat.mul 2 m) b s (Nat.div (Nat.add cnt 1) 2) prev R Z))
      (Nat.mod s 2))
    (soloAll73 a m b s cnt prev R Z) (Nat.ble cnt 4)

/-- The compressed 11-slot `m = 73` corridor checker with fuel `f`. -/
noncomputable def scan73 (f : ℕ) : K73 :=
  @Nat.rec (fun _ => K73) (fun _ _ _ _ _ _ _ _ => false) (fun _ k => node73 k) f

noncomputable def shardQ73 (M c qlo qhi : ℕ) : Bool :=
  scan73 200 (Nat.add c (Nat.mul M qlo)) M (Nat.add c (Nat.mul M qlo)) M (Nat.sub qhi qlo)
    false 2047 0

/-- Compressed `m = 73` corridor checker on residue class `c` modulo `M` of `[lo, hi)`. -/
noncomputable def shard73 (lo hi M c : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool) false
    (shardQ73 M c (Nat.div (Nat.sub (Nat.add lo (Nat.sub M 1)) c) M)
      (Nat.div (Nat.sub (Nat.add hi (Nat.sub M 1)) c) M))
    (Nat.ble (Nat.add c 1) M)

/-! ### Soundness of the compressed 11-slot checker (including mod-3 & O(1) valley jump) -/

def Sound73 (a m b s cnt : ℕ) (prev : Bool) (R : ℕ) : Prop :=
  ∀ j, j < cnt → ∀ L, allow73 R 6 < L → ¬ Fut73 prev (a + m * j) (b + s * j) (allow73 R) L

def KSound73 (k : K73) : Prop :=
  ∀ a m b s cnt prev R Z, SlotInv73 R → DeadThr73 R Z → k a m b s cnt prev R Z = true →
    Sound73 a m b s cnt prev R

def KSoundS73 (k : KS73) : Prop :=
  ∀ a b prev R Z, SlotInv73 R → DeadThr73 R Z → k a b prev R Z = true →
    ∀ L, allow73 R 6 < L → ¬ Fut73 prev a b (allow73 R) L

private theorem ble_true {x y : ℕ} (h : Nat.ble x y = true) : x ≤ y := Nat.le_of_ble_eq_true h

private theorem ble_false {x y : ℕ} (h : Nat.ble x y = false) : y < x := by
  by_contra hc
  rw [Nat.ble_eq_true_of_le (Nat.le_of_not_lt hc)] at h
  cases h

private theorem brec_eq {α : Type} (c : Bool) (t f : α) :
    @Bool.rec (fun _ => α) f t c = if c = true then t else f := by cases c <;> rfl

private theorem bandMask73_spec {w : ℕ} (h : bandMask73 w ≠ 0) :
    ∃ k, k < 7 ∧ w < thr k ∧ bandMask73 w = maskOf73 k := by
  simp only [bandMask73, brec_eq, Nat.ble_eq] at h ⊢
  split_ifs at h ⊢
  · exact ⟨0, by decide, by simp only [thr]; omega, rfl⟩
  · exact ⟨1, by decide, by simp only [thr]; omega, rfl⟩
  · exact ⟨2, by decide, by simp only [thr]; omega, rfl⟩
  · exact ⟨3, by decide, by simp only [thr]; omega, rfl⟩
  · exact ⟨4, by decide, by simp only [thr]; omega, rfl⟩
  · exact ⟨5, by decide, by simp only [thr]; omega, rfl⟩
  · exact ⟨6, by decide, by simp only [thr]; omega, rfl⟩
  · exact absurd rfl h

abbrev SlotProp73 (k R : ℕ) : Prop :=
  (Nat.land R (maskOf73 k) = 0 → allow73 R k = 0) ∧
  (Nat.land R (maskOf73 k) ≠ 0 →
    (take73 R (maskOf73 k) < 2048 ∧
      (take73 R (maskOf73 k) / 128 = 15 ∨ take73 R (maskOf73 k) / 128 = 7 ∨
       take73 R (maskOf73 k) / 128 = 3 ∨ take73 R (maskOf73 k) / 128 = 1 ∨
       take73 R (maskOf73 k) / 128 = 0)) ∧
    allow73 (take73 R (maskOf73 k)) 6 < allow73 R 6 ∧
    (∀ i, i < 7 →
      (i < k → allow73 R i ≤ allow73 (take73 R (maskOf73 k)) i ∨
        allow73 R k - 1 ≤ allow73 (take73 R (maskOf73 k)) i) ∧
      (k ≤ i → allow73 R i - 1 ≤ allow73 (take73 R (maskOf73 k)) i)) ∧
    (zOf73 (take73 R (maskOf73 k)) = 0 ∨ ∃ i, i < 7 ∧ zOf73 (take73 R (maskOf73 k)) = thr i ∧
      allow73 (take73 R (maskOf73 k)) i = 0))

abbrev SlotStep73 (k : ℕ) : Prop :=
  ∀ t, t < 5 → ∀ low, low < 128 → SlotProp73 k (low + 128 * (2 ^ t - 1))

section SlotCheck73
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
private theorem slotStep73_0 : SlotStep73 0 := by decide +kernel
private theorem slotStep73_1 : SlotStep73 1 := by decide +kernel
private theorem slotStep73_2 : SlotStep73 2 := by decide +kernel
private theorem slotStep73_3 : SlotStep73 3 := by decide +kernel
private theorem slotStep73_4 : SlotStep73 4 := by decide +kernel
private theorem slotStep73_5 : SlotStep73 5 := by decide +kernel
private theorem slotStep73_6 : SlotStep73 6 := by decide +kernel
end SlotCheck73

private theorem consume73_ok {k : ℕ} (hk : k < 7) {R : ℕ} (hR : SlotInv73 R) : SlotProp73 k R := by
  have all : SlotStep73 k := by
    interval_cases k
    exacts [slotStep73_0, slotStep73_1, slotStep73_2, slotStep73_3, slotStep73_4, slotStep73_5, slotStep73_6]
  obtain ⟨-, h2⟩ := hR
  have key : ∀ t, t < 5 → R / 128 = 2 ^ t - 1 → SlotProp73 k R := by
    intro t ht e
    have := all t ht (R % 128) (Nat.mod_lt _ (by decide))
    rwa [show R % 128 + 128 * (2 ^ t - 1) = R by rw [← e]; omega] at this
  rcases h2 with e | e | e | e | e
  · exact key 4 (by decide) e
  · exact key 3 (by decide) e
  · exact key 2 (by decide) e
  · exact key 1 (by decide) e
  · exact key 0 (by decide) e

private theorem fall73_core {N x y R Z L : ℕ} (hZ : DeadThr73 R Z) (hL : allow73 R 6 < L)
    (hf : FallEnd x y) (ha : Arr73 N y (allow73 R) L) : Z ≤ x ∧ N ≤ x := by
  obtain ⟨hN, -, pos, -⟩ := arr73_step ha (by omega)
  have hy := fallEnd_le hf
  refine ⟨?_, by omega⟩
  by_contra hz
  rcases hZ with rfl | ⟨i, hi7, rfl, hzero⟩
  · omega
  · have := pos i hi7 (by omega)
    omega

private theorem arrive73_core_raw {N x w R L : ℕ} (hR : SlotInv73 R) (hL : allow73 R 6 < L)
    (ha : Arr73 N x (allow73 R) L) (hw : x ≤ w) :
    (bandMask73 w ≠ 0 → Nat.land R (bandMask73 w) ≠ 0) ∧
    (Nat.land R (bandMask73 w) ≠ 0 →
      SlotInv73 (take73 R (bandMask73 w)) ∧
      DeadThr73 (take73 R (bandMask73 w)) (zOf73 (take73 R (bandMask73 w))) ∧
      allow73 (take73 R (bandMask73 w)) 6 < L - 1 ∧
      ∃ y1, RiseEnd x y1 ∧ Arr73 N y1 (allow73 (take73 R (bandMask73 w))) (L - 1)) := by
  by_cases hM : bandMask73 w = 0
  · rw [hM]
    exact ⟨fun h => absurd rfl h, fun h => absurd (Nat.and_zero R) h⟩
  obtain ⟨-, -, pos, y1, hr, ha1⟩ := arr73_step ha (by omega)
  obtain ⟨kk, hkk, hlt, hmask⟩ := bandMask73_spec hM
  have hxk : x < thr kk := lt_of_le_of_lt hw hlt
  obtain ⟨c0, c1⟩ := consume73_ok hkk hR
  rw [hmask]
  refine ⟨fun _ hav => ?_, fun hav => ?_⟩
  · have := pos kk hkk hxk
    have := c0 hav
    omega
  · obtain ⟨inv', dec, nest, dead'⟩ := c1 hav
    refine ⟨inv', dead', by omega, y1, hr, ?_⟩
    obtain ⟨hN3, ds, z, p, len, fl, cnt⟩ := ha1
    refine ⟨hN3, ds, z, p, len, fl, fun i hi7 => ?_⟩
    obtain ⟨n1, n2⟩ := nest i hi7
    have ci := cnt i hi7
    by_cases hik : i < kk
    · rcases n1 hik with n1 | n1
      · exact (ci.trans (Nat.sub_le _ _)).trans n1
      · have ck := cnt kk hkk
        simp only [hxk, ↓reduceIte] at ck
        refine le_trans (List.countP_mono_left fun v _ hv => ?_) (ck.trans n1)
        simp only [decide_eq_true_eq] at hv ⊢
        exact lt_of_lt_of_le hv (thr_mono hik.le hkk)
    · have hki : kk ≤ i := Nat.le_of_not_lt hik
      have hxi : x < thr i := lt_of_lt_of_le hxk (thr_mono hki hi7)
      simp only [hxi, ↓reduceIte] at ci
      exact ci.trans (n2 hki)

/-! ### Single-candidate soundness (with mod-3 filter) -/

private theorem stepS73_sound {k : KS73} (hk : KSoundS73 k) : KSoundS73 (stepS73 k) := by
  intro a b prev R Z hR hZ h L hL ⟨y, he, ha⟩
  unfold stepS73 at h
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · rw [show Nat.mod b 2 = 0 from hb] at h
    have hf : FallEnd (b / 2) y := by
      cases prev
      · exact fallEnd_even he hb
      · exact riseEnd_even he hb
    obtain ⟨hz, hn⟩ := fall73_core hZ hL hf ha
    have h' : fallS73 k a (b / 2) R Z = true := h
    unfold fallS73 at h'
    rw [Nat.ble_eq_true_of_le hz, Nat.ble_eq_true_of_le hn] at h'
    exact hk a _ false R Z hR hZ h' L hL ⟨y, hf, ha⟩
  · rw [show Nat.mod b 2 = 1 from hb] at h
    unfold oddS73 at h
    cases prev
    · have e : b = y := fallEnd_odd he hb
      rw [← e] at ha
      obtain ⟨c0, c1⟩ := arrive73_core_raw hR hL ha (Nat.le_refl b)
      unfold arriveMS73 at h
      cases hav : Nat.beq (Nat.land R (bandMask73 b)) 0
      · rw [hav] at h
        obtain ⟨inv', dead', hL', y1, hr, ha1⟩ := c1 (Nat.ne_of_beq_eq_false hav)
        exact hk a _ true _ _ inv' dead' h (L - 1) hL' ⟨y1, riseEnd_odd hr hb, ha1⟩
      · rw [hav] at h
        have : 1 ≤ bandMask73 b := ble_true h
        exact c0 (by omega) (Nat.eq_of_beq_eq_true hav)
    · exact hk a _ true R Z hR hZ h L hL ⟨y, riseEnd_odd he hb, ha⟩

private theorem solo73_sound (f : ℕ) : KSoundS73 (solo73 f) := by
  induction f with
  | zero => intro _ _ _ _ _ _ _ h; cases h
  | succ f ih => exact stepS73_sound ih

private theorem soloMod3_sound {a b : ℕ} {prev : Bool} {R Z : ℕ}
    (hR : SlotInv73 R) (hZ : DeadThr73 R Z) (h : soloMod3 a b prev R Z = true)
    {L : ℕ} (hL : allow73 R 6 < L) : ¬ Fut73 prev a b (allow73 R) L := by
  unfold soloMod3 at h
  cases hm : Nat.beq (Nat.mod a 3) 0
  · rw [hm] at h
    exact solo73_sound 600 a b prev R Z hR hZ h L hL
  · intro ⟨_, _, hN3, _⟩
    exact hN3 (Nat.eq_of_beq_eq_true hm)

private theorem soloAll73_sound {a m b s : ℕ} {prev : Bool} {R Z : ℕ} (hR : SlotInv73 R)
    (hZ : DeadThr73 R Z) {cnt : ℕ} (h : soloAll73 a m b s cnt prev R Z = true) :
    Sound73 a m b s cnt prev R := by
  induction cnt with
  | zero => intro j h2; omega
  | succ n ih =>
    have h' : @Bool.rec (fun _ => Bool) false (soloAll73 a m b s n prev R Z)
        (soloMod3 (a + m * n) (b + s * n) prev R Z) = true := h
    cases h0 : soloMod3 (a + m * n) (b + s * n) prev R Z
    · rw [h0] at h'; cases h'
    · rw [h0] at h'
      intro j h2 L hL
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h3 | rfl
      · exact ih h' j h3 L hL
      · exact soloMod3_sound hR hZ h0 hL

/-! ### Class soundness (including certified O(1) valley jump) -/

private theorem up73_sound {k : K73} (hk : KSound73 k) {a m b sh cnt R Z : ℕ} (hR : SlotInv73 R)
    (hZ : DeadThr73 R Z) (h : up73 k a m b sh cnt R Z = true) (hb : b % 2 = 1) {j : ℕ}
    (h2 : j < cnt) {L : ℕ} (hL : allow73 R 6 < L) {y : ℕ}
    (hr : RiseEnd ((3 * (b + 2 * sh * j) + 1) / 2) y) (ha : Arr73 (a + m * j) y (allow73 R) L) :
    False := by
  have e : (3 * (b + 2 * sh * j) + 1) / 2 = (3 * b + 1) / 2 + 3 * sh * j := by
    rw [Nat.mul_assoc 2 sh j, Nat.mul_assoc 3 sh j]
    omega
  rw [e] at hr
  exact hk a m _ _ cnt true R Z hR hZ h j h2 L hL ⟨y, hr, ha⟩

/-- Core mathematical lemma for the O(1) multi-bit valley jump rule:
if `RiseEnd x y1` with `Z ≤ y1` and `3^t * (x + 1) ≤ 2^(t + 1) * Z`, then `x` has at least
`t + 1` consecutive odd steps, i.e., `2^(t + 1) ∣ x + 1` and the `t + 1` steps land at
`RiseEnd (((x + 1) / 2^(t+1)) * 3^(t+1) - 1) y1`. -/
private theorem riseEnd_jump_core {x y1 Z t : ℕ} (hr : RiseEnd x y1) (hZ : Z ≤ y1)
    (hbound : 3 ^ t * (x + 1) ≤ 2 * 2 ^ t * Z) :
    2 ^ (t + 1) ∣ x + 1 ∧
      RiseEnd (((x + 1) / (2 * 2 ^ t)) * (3 * 3 ^ t) - 1) y1 := by
  obtain ⟨r, l, u0, hl, hx, hy, hodd⟩ := hr
  have h1 : 2 ^ (r + 1) * y1 < 3 ^ r * (x + 1) := by
    have hpow : 2 ^ (r + 1) ≤ 2 ^ (r + l) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpos : 0 < 2 ^ r := by positivity
    calc 2 ^ (r + 1) * y1
        ≤ 2 ^ (r + l) * y1 := Nat.mul_le_mul_right y1 hpow
      _ < 2 ^ (r + l) * y1 + 2 ^ r := by omega
      _ = 2 ^ r * (2 ^ l * y1 + 1) := by rw [pow_add]; ring
      _ = 2 ^ r * (3 ^ r * u0) := by rw [hy]
      _ = 3 ^ r * (2 ^ r * u0) := by ring
      _ = 3 ^ r * (x + 1) := by rw [hx]
  have hr_gt : t < r := by
    by_contra hle
    have hrt : r ≤ t := Nat.le_of_not_lt hle
    have hpow23 : 2 ^ (t - r) ≤ 3 ^ (t - r) := Nat.pow_le_pow_left (by decide) (t - r)
    have h3pos : 0 < 3 ^ (t - r) := by positivity
    have hlt1 : 3 ^ (t - r) * (2 ^ (r + 1) * y1) < 3 ^ (t - r) * (3 ^ r * (x + 1)) :=
      Nat.mul_lt_mul_of_pos_left h1 h3pos
    have h3eq : 3 ^ (t - r) * (3 ^ r * (x + 1)) = 3 ^ t * (x + 1) := by
      rw [← Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hrt]
    have h2eq : 2 ^ (t - r) * (2 ^ (r + 1) * y1) = 2 * 2 ^ t * y1 := by
      have : t - r + (r + 1) = t + 1 := by omega
      rw [← Nat.mul_assoc, ← pow_add, this, pow_succ]; ring
    have hle1 : 2 ^ (t - r) * (2 ^ (r + 1) * y1) ≤ 3 ^ (t - r) * (2 ^ (r + 1) * y1) :=
      Nat.mul_le_mul_right _ hpow23
    have hle2 : 3 ^ t * (x + 1) ≤ 2 * 2 ^ t * y1 :=
      hbound.trans (Nat.mul_le_mul_left (2 * 2 ^ t) hZ)
    omega
  have hr_ge : t + 1 ≤ r := hr_gt
  have h2eq : 2 * 2 ^ t = 2 ^ (t + 1) := by rw [pow_succ]; ring
  have h3eq : 3 * 3 ^ t = 3 ^ (t + 1) := by rw [pow_succ]; ring
  have hdvd : 2 ^ (t + 1) ∣ x + 1 := by
    refine ⟨2 ^ (r - (t + 1)) * u0, ?_⟩
    rw [hx, ← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hr_ge]
  refine ⟨hdvd, ?_⟩
  refine ⟨r - (t + 1), l, 3 ^ (t + 1) * u0, hl, ?_, ?_, hodd⟩
  · have hq : (x + 1) / (2 * 2 ^ t) = 2 ^ (r - (t + 1)) * u0 := by
      rw [h2eq, hx]
      have : 2 ^ r * u0 = 2 ^ (t + 1) * (2 ^ (r - (t + 1)) * u0) := by
        rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hr_ge]
      rw [this, Nat.mul_div_right _ (by positivity)]
    have hu0 : 1 ≤ u0 := by
      by_contra h0
      have : u0 = 0 := by omega
      rw [this, Nat.mul_zero] at hx
      omega
    have hpos_prod : 1 ≤ (x + 1) / (2 * 2 ^ t) * (3 * 3 ^ t) := by
      rw [hq, h3eq]
      have h1' : 1 ≤ 2 ^ (r - (t + 1)) := Nat.one_le_two_pow
      have h2' : 1 ≤ 3 ^ (t + 1) := Nat.one_le_pow _ _ (by decide)
      exact Nat.mul_le_mul (Nat.mul_le_mul h1' hu0) h2'
    rw [Nat.sub_add_cancel hpos_prod, hq, h3eq]
    ring
  · rw [hy, ← Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hr_ge]

private theorem mod_pow2_unique_of_odd {u sh j j0 p2 : ℕ}
    (hsh : sh % 2 = 1) (hp2 : ∃ t, p2 = 2 ^ t) (hj0_lt : j0 < p2)
    (h1 : (u + sh * j) % p2 = 0) (h2 : (u + sh * j0) % p2 = 0) :
    j % p2 = j0 := by
  obtain ⟨t, rfl⟩ := hp2
  have hcop : Nat.Coprime sh (2 ^ t) := by
    refine Nat.Coprime.pow_right t ?_
    rw [Nat.coprime_two_right]
    exact Nat.odd_iff.mpr hsh
  have hd1 : 2 ^ t ∣ u + sh * j := Nat.dvd_of_mod_eq_zero h1
  have hd2 : 2 ^ t ∣ u + sh * j0 := Nat.dvd_of_mod_eq_zero h2
  have hsub : ∀ a b : ℕ, a ≤ b → 2 ^ t ∣ u + sh * a → 2 ^ t ∣ u + sh * b → 2 ^ t ∣ b - a := by
    intro a b hab ha hb
    have hdiff : 2 ^ t ∣ (u + sh * b) - (u + sh * a) := Nat.dvd_sub hb ha
    have heq : (u + sh * b) - (u + sh * a) = sh * (b - a) := by
      rw [Nat.mul_sub_left_distrib]
      have : sh * a ≤ sh * b := Nat.mul_le_mul_left sh hab
      omega
    rw [heq] at hdiff
    exact hcop.symm.dvd_of_dvd_mul_left hdiff
  rcases le_total j0 j with hle | hle
  · obtain ⟨q, hq⟩ := hsub j0 j hle hd2 hd1
    have hj : j = j0 + 2 ^ t * q := by omega
    rw [hj, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj0_lt]
  · obtain ⟨q, hq⟩ := hsub j j0 hle hd1 hd2
    have hlt : j0 - j < 2 ^ t := by omega
    have hq0 : q = 0 := by
      by_contra hne
      have h1' : 2 ^ t ≤ 2 ^ t * q := Nat.le_mul_of_pos_right (2 ^ t) (by omega)
      have h2' : 2 ^ t ≤ j0 - j := by rw [hq]; exact h1'
      exact Nat.not_le_of_lt hlt h2'
    rw [hq0, Nat.mul_zero] at hq
    have heq : j = j0 := by omega
    rw [heq, Nat.mod_eq_of_lt hj0_lt]

private theorem tryJumpP_sound {k : K73} (hk : KSound73 k) {a m b sh cnt R Z w1 t : ℕ}
    (hR : SlotInv73 R) (hZ : DeadThr73 R Z)
    (h : tryJumpP k a m b sh cnt R Z w1 t (Nat.pow 2 t) (Nat.pow 3 t) = true)
    (hb : b % 2 = 1) (hw1 : w1 = b + 2 * sh * (cnt - 1) + 1)
    {j : ℕ} (h2 : j < cnt) {L : ℕ} (hL : allow73 R 6 < L) {y1 : ℕ}
    (hr : RiseEnd (b + 2 * sh * j) y1) (ha : Arr73 (a + m * j) y1 (allow73 R) L) : False := by
  unfold tryJumpP at h
  cases hble : Nat.ble (Nat.mul (Nat.pow 3 t) w1) (Nat.mul (Nat.mul 2 (Nat.pow 2 t)) Z)
  · rw [hble] at h
    exact up73_sound hk hR hZ h hb h2 hL (riseEnd_odd hr (by rw [Nat.mul_assoc]; omega)) ha
  · rw [hble] at h
    cases hsh : Nat.beq (Nat.mod sh 2) 0
    swap
    · rw [hsh] at h
      exact up73_sound hk hR hZ h hb h2 hL (riseEnd_odd hr (by rw [Nat.mul_assoc]; omega)) ha
    · rw [hsh] at h
      have hsh_odd : sh % 2 = 1 := by
        have hne : sh % 2 ≠ 0 := Nat.ne_of_beq_eq_false hsh
        omega
      set p2 := Nat.pow 2 t
      set p3 := Nat.pow 3 t
      set u := Nat.div (Nat.add b 1) 2
      set inv := invPow2Fast (Nat.mod sh p2) p2 t
      set j0 := Nat.mod (Nat.sub p2 (Nat.mod (Nat.mul u inv) p2)) p2
      dsimp only at h
      unfold jumpCheck at h
      cases hchk : Nat.beq (Nat.mod (Nat.add u (Nat.mul sh j0)) p2) 0
      · rw [hchk] at h
        exact up73_sound hk hR hZ h hb h2 hL (riseEnd_odd hr (by rw [Nat.mul_assoc]; omega)) ha
      · rw [hchk] at h
        dsimp only at h
        have hZy1 : Z ≤ y1 := (fall73_core hZ hL ⟨0, by simp, (arr73_step ha (by omega)).2.1⟩ ha).1
        have hbx_le : b + 2 * sh * j + 1 ≤ w1 := by
          rw [hw1]
          have : 2 * sh * j ≤ 2 * sh * (cnt - 1) := Nat.mul_le_mul_left _ (by omega)
          omega
        have hbound : 3 ^ t * (b + 2 * sh * j + 1) ≤ 2 * 2 ^ t * Z := by
          have h1 := ble_true hble
          exact (Nat.mul_le_mul_left (3 ^ t) hbx_le).trans h1
        obtain ⟨hdvd, hr_jump⟩ := riseEnd_jump_core hr hZy1 hbound
        have hp2_eq : p2 = 2 ^ t := rfl
        have hp3_eq : p3 = 3 ^ t := rfl
        have hmod1 : (u + sh * j) % p2 = 0 := by
          obtain ⟨q, hq⟩ := hdvd
          have h2u : 2 * u = b + 1 := by show 2 * ((b + 1) / 2) = b + 1; omega
          have h2lhs : 2 * (u + sh * j) = b + 2 * sh * j + 1 := by linarith
          have h2rhs : 2 ^ (t + 1) * q = 2 * (p2 * q) := by rw [hp2_eq, pow_succ]; ring
          have : u + sh * j = p2 * q := by linarith
          rw [this, Nat.mul_mod_right]
        have hmod2 : (u + sh * j0) % p2 = 0 := Nat.eq_of_beq_eq_true hchk
        have hp2_pos : 0 < p2 := by rw [hp2_eq]; positivity
        have hj0_lt : j0 < p2 := Nat.mod_lt _ hp2_pos
        have hj_mod : j % p2 = j0 := mod_pow2_unique_of_odd hsh_odd ⟨t, rfl⟩ hj0_lt hmod1 hmod2
        unfold jumpExec at h
        cases hcnt : Nat.ble cnt j0
        · rw [hcnt] at h
          have hj0_lt_cnt : j0 < cnt := ble_false hcnt
          have hj_ge_j0 : j0 ≤ j := by
            rw [← hj_mod]
            exact Nat.mod_le j p2
          set j' := (j - j0) / p2
          have hj_eq : j = j0 + p2 * j' := by
            have hd : p2 ∣ j - j0 := by
              have := Nat.div_add_mod j p2
              rw [hj_mod] at this
              exact ⟨j / p2, by omega⟩
            have hmul : p2 * j' = j - j0 := Nat.mul_div_cancel' hd
            omega
          have hj'_lt : j' < (cnt - 1 - j0) / p2 + 1 := by
            have hle : j - j0 ≤ cnt - 1 - j0 := by omega
            have hdiv := Nat.div_le_div_right (c := p2) hle
            omega
          have ha_eq : (a + m * j0) + (m * p2) * j' = a + m * j := by
            rw [hj_eq]; ring
          have hb_start_dvd : 2 * p2 ∣ (b + 2 * sh * j0) + 1 := by
            have h2u : 2 * u = b + 1 := by show 2 * ((b + 1) / 2) = b + 1; omega
            obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod2
            refine ⟨q, ?_⟩
            linarith [hq, h2u]
          have hb_div : ((b + 2 * sh * j) + 1) / (2 * p2) =
              ((b + 2 * sh * j0) + 1) / (2 * p2) + sh * j' := by
            have h1 : (b + 2 * sh * j) + 1 = ((b + 2 * sh * j0) + 1) + (2 * p2) * (sh * j') := by
              rw [hj_eq]; ring
            rw [h1, Nat.add_mul_div_left _ _ (by omega)]
          have hq0_pos : 1 ≤ ((b + 2 * sh * j0) + 1) / (2 * p2) := by
            obtain ⟨q, hq⟩ := hb_start_dvd
            have hqpos : 0 < q := by
              by_contra h0
              have : q = 0 := by omega
              rw [this, Nat.mul_zero] at hq
              omega
            rw [hq, Nat.mul_div_right _ (by omega)]
            exact hqpos
          have hbn_eq :
              (((b + 2 * sh * j0) + 1) / (2 * p2) * (3 * p3) - 1) + (sh * (3 * p3)) * j' =
                ((b + 2 * sh * j) + 1) / (2 * p2) * (3 * p3) - 1 := by
            rw [hb_div, Nat.add_mul]
            have hge1 : 1 ≤ ((b + 2 * sh * j0) + 1) / (2 * p2) * (3 * p3) := by
              have h3p : 1 ≤ 3 * p3 := by
                rw [hp3_eq]
                have : 1 ≤ 3 ^ t := Nat.one_le_pow _ _ (by decide)
                omega
              exact Nat.mul_le_mul hq0_pos h3p
            have hcomm : sh * j' * (3 * p3) = sh * (3 * p3) * j' := by ring
            omega
          have hfail := hk (a + m * j0) (m * p2)
            (((b + 2 * sh * j0) + 1) / (2 * p2) * (3 * p3) - 1) (sh * (3 * p3))
            ((cnt - 1 - j0) / p2 + 1) true R Z hR hZ h j' hj'_lt L hL
          rw [ha_eq, hbn_eq] at hfail
          exact hfail ⟨y1, hr_jump, ha⟩
        · have hcj : cnt ≤ j0 := ble_true hcnt
          have : j0 ≤ j := by rw [← hj_mod]; exact Nat.mod_le j p2
          omega

private theorem noDrop73_false {a m b sh cnt : ℕ}
    (h : noDrop73 a m b sh cnt (b + sh * (cnt - 1)) = false) {j : ℕ} (h2 : j < cnt) :
    b + sh * j < a + m * j := by
  unfold noDrop73 at h
  cases hs : Nat.ble sh m
  · rw [hs] at h
    have hlt : b + sh * (cnt - 1) < a + m * (cnt - 1) := ble_false h
    have hms : m < sh := ble_false hs
    obtain ⟨d, hd⟩ : ∃ d, cnt - 1 = j + d := ⟨cnt - 1 - j, by omega⟩
    rw [hd, Nat.mul_add, Nat.mul_add] at hlt
    have := Nat.mul_le_mul_right d hms.le
    omega
  · rw [hs] at h
    have hlt : b < a := ble_false h
    have hsm : sh ≤ m := ble_true hs
    have := Nat.mul_le_mul_right j hsm
    omega

private theorem fallW73_cases {k : K73} {a m b sh cnt R Z w : ℕ}
    (h : fallW73 k a m b sh cnt R Z w = true) :
    w < Z ∨ noDrop73 a m b sh cnt w = false ∨ k a m b sh cnt false R Z = true := by
  unfold fallW73 at h
  cases hz : Nat.ble Z w
  · exact Or.inl (ble_false hz)
  · cases hd : noDrop73 a m b sh cnt w
    · exact Or.inr (Or.inl rfl)
    · rw [hz, hd] at h
      exact Or.inr (Or.inr h)

private theorem fall73_sound {k : K73} (hk : KSound73 k) {a m b sh cnt R Z : ℕ} (hR : SlotInv73 R)
    (hZ : DeadThr73 R Z) (h : fall73 k a m b sh cnt R Z = true) {j : ℕ}
    (h2 : j < cnt) {L : ℕ} (hL : allow73 R 6 < L) {y : ℕ}
    (hf : FallEnd (b / 2 + sh * j) y) (ha : Arr73 (a + m * j) y (allow73 R) L) : False := by
  obtain ⟨hz', hn'⟩ := fall73_core hZ hL hf ha
  have hw : b / 2 + sh * j ≤ b / 2 + sh * (cnt - 1) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  rcases fallW73_cases (w := b / 2 + sh * (cnt - 1)) h with hz | hd | hc
  · omega
  · have : b / 2 + sh * j < a + m * j := noDrop73_false hd h2
    omega
  · exact hk a m _ _ cnt false R Z hR hZ hc j h2 L hL ⟨y, hf, ha⟩

private theorem arriveW73_sound {k : K73} (hk : KSound73 k) {a m b sh cnt R : ℕ} (hR : SlotInv73 R)
    (h : arriveW73 k a m b sh cnt R (b + 2 * sh * (cnt - 1)) = true) (hb : b % 2 = 1) {j : ℕ}
    (h2 : j < cnt) {L : ℕ} (hL : allow73 R 6 < L)
    (ha : Arr73 (a + m * j) (b + 2 * sh * j) (allow73 R) L) : False := by
  have hw : b + 2 * sh * j ≤ b + 2 * sh * (cnt - 1) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  obtain ⟨c0, c1⟩ := arrive73_core_raw hR hL ha hw
  have h' : arriveM73 k a m b sh cnt R (b + 2 * sh * (cnt - 1))
      (bandMask73 (b + 2 * sh * (cnt - 1))) = true := h
  unfold arriveM73 at h'
  cases hav : Nat.beq (Nat.land R (bandMask73 (b + 2 * sh * (cnt - 1)))) 0
  · rw [hav] at h'
    obtain ⟨inv', dead', hL', y1, hr, ha1⟩ := c1 (Nat.ne_of_beq_eq_false hav)
    unfold arriveR73 arriveRZ73 arriveRT73 at h'
    cases ht : Nat.beq (guessT (Nat.add (b + 2 * sh * (cnt - 1)) 1)
        (zOf73 (take73 R (bandMask73 (b + 2 * sh * (cnt - 1)))))) 0
    · rw [ht] at h'
      exact tryJumpP_sound hk inv' dead' h' hb rfl h2 hL' hr ha1
    · rw [ht] at h'
      exact up73_sound hk inv' dead' h' hb h2 hL' (riseEnd_odd hr (by rw [Nat.mul_assoc]; omega)) ha1
  · rw [hav] at h'
    have : 1 ≤ bandMask73 (b + 2 * sh * (cnt - 1)) := ble_true h'
    exact c0 (by omega) (Nat.eq_of_beq_eq_true hav)

private theorem step73_sound {k : K73} (hk : KSound73 k) {a m b sh cnt : ℕ} {prev : Bool}
    {R Z : ℕ} (hR : SlotInv73 R) (hZ : DeadThr73 R Z)
    (h : step73 k a m b sh cnt prev R Z = true) : Sound73 a m b (2 * sh) cnt prev R := by
  intro j h2 L hL ⟨y, he, ha⟩
  unfold step73 at h
  have par : (b + 2 * sh * j) % 2 = b % 2 := by rw [Nat.mul_assoc]; omega
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · rw [show Nat.mod b 2 = 0 from hb] at h
    have half : (b + 2 * sh * j) / 2 = b / 2 + sh * j := by rw [Nat.mul_assoc]; omega
    have hf : FallEnd (b / 2 + sh * j) y := by
      rw [← half]
      cases prev
      · exact fallEnd_even he (by omega)
      · exact riseEnd_even he (by omega)
    exact fall73_sound hk hR hZ h h2 hL hf ha
  · rw [show Nat.mod b 2 = 1 from hb] at h
    unfold odd73 at h
    cases prev
    · have e : b + 2 * sh * j = y := fallEnd_odd he (by omega)
      rw [← e] at ha
      exact arriveW73_sound hk hR h hb h2 hL ha
    · exact up73_sound hk hR hZ h hb h2 hL (riseEnd_odd he (by omega)) ha

private theorem node73_sound {k : K73} (hk : KSound73 k) : KSound73 (node73 k) := by
  intro a m b s cnt prev R Z hR hZ h
  unfold node73 at h
  cases hc : Nat.ble cnt 4
  swap
  · rw [hc] at h
    exact soloAll73_sound hR hZ h
  rw [hc] at h
  rcases Nat.mod_two_eq_zero_or_one s with hs | hs
  · rw [show Nat.mod s 2 = 0 from hs] at h
    have := step73_sound hk hR hZ h
    rwa [show 2 * Nat.div s 2 = s from by show 2 * (s / 2) = s; omega] at this
  · rw [show Nat.mod s 2 = 1 from hs] at h
    cases h0 : step73 k a (Nat.mul 2 m) b s (Nat.div (Nat.add cnt 1) 2) prev R Z
    · rw [h0] at h; cases h
    · rw [h0] at h
      have s0 := step73_sound hk hR hZ h0
      have s1 := step73_sound hk hR hZ h
      intro j h2 L hL hF
      rcases Nat.mod_two_eq_zero_or_one j with hj | hj
      · apply s0 (j / 2) (by show j / 2 < (cnt + 1) / 2; omega) L hL
        have e1 : a + Nat.mul 2 m * (j / 2) = a + m * j := by
          show a + 2 * m * (j / 2) = a + m * j
          rw [Nat.mul_comm 2 m, Nat.mul_assoc]; congr 2; omega
        have e2 : b + 2 * s * (j / 2) = b + s * j := by
          rw [Nat.mul_comm 2 s, Nat.mul_assoc]; congr 2; omega
        rw [e1, e2]; exact hF
      · apply s1 (j / 2) (by show j / 2 < cnt / 2; omega) L hL
        have hj2 : j = 2 * (j / 2) + 1 := by omega
        have e1 : Nat.add a m + Nat.mul 2 m * (j / 2) = a + m * j := by
          show a + m + 2 * m * (j / 2) = a + m * j
          rw [Nat.mul_comm 2 m, Nat.mul_assoc]
          conv_rhs => rw [hj2, Nat.mul_add, Nat.mul_one]
          omega
        have e2 : Nat.add b s + 2 * s * (j / 2) = b + s * j := by
          show b + s + 2 * s * (j / 2) = b + s * j
          rw [Nat.mul_comm 2 s, Nat.mul_assoc]
          conv_rhs => rw [hj2, Nat.mul_add, Nat.mul_one]
          omega
        rw [e1, e2]; exact hF

/-- **Soundness of the compressed 11-slot `m = 73` corridor checker.** -/
theorem scan73_sound (f : ℕ) : KSound73 (scan73 f) := by
  induction f with
  | zero => intro _ _ _ _ _ _ _ _ _ _ h; cases h
  | succ f ih => exact node73_sound ih

/-- No odd `n` in `[lo, hi)` is the minimal valley of an admissible 73-circuit path. -/
def CorridorEmpty73 (lo hi : ℕ) : Prop :=
  ∀ n, lo ≤ n → n < hi → n % 2 = 1 → ¬ Fut73 false n n (allow73 2047) 73

/-- Residue class `c` modulo `M` in `[lo, hi)` is empty in the 73-circuit corridor. -/
def ClassEmpty73 (lo hi M c : ℕ) : Prop :=
  ∀ n, lo ≤ n → n < hi → n % M = c → ¬ Fut73 false n n (allow73 2047) 73

/-- **Soundness of a compressed 73-circuit shard.** -/
theorem shard73_sound {lo hi M c : ℕ} (h : shard73 lo hi M c = true) : ClassEmpty73 lo hi M c := by
  unfold shard73 at h
  cases hc : Nat.ble (Nat.add c 1) M
  · rw [hc] at h; cases h
  rw [hc] at h
  have hcM : c + 1 ≤ M := ble_true hc
  intro n hlo hhi hmod hF
  have dm := Nat.div_add_mod' n M
  have q1 : (lo + (M - 1) - c) / M ≤ n / M := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]
    omega
  have q2 : n / M < (hi + (M - 1) - c) / M := by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), Nat.add_mul]
    omega
  have key := scan73_sound 200 _ M _ M _ false 2047 0 ⟨by decide, by decide⟩ (Or.inl rfl) h
    (n / M - (lo + (M - 1) - c) / M)
    (by show n / M - (lo + (M - 1) - c) / M < (hi + (M - 1) - c) / M - (lo + (M - 1) - c) / M
        omega)
    73 (by decide)
  have e : c + M * ((lo + (M - 1) - c) / M) + M * (n / M - (lo + (M - 1) - c) / M) = n := by
    rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' q1, Nat.mul_comm]
    omega
  have key' : ¬ Fut73 false
      (c + M * ((lo + (M - 1) - c) / M) + M * (n / M - (lo + (M - 1) - c) / M))
      (c + M * ((lo + (M - 1) - c) / M) + M * (n / M - (lo + (M - 1) - c) / M))
      (allow73 2047) 73 := key
  rw [e] at key'
  exact key' hF

/-- A residue class modulo `M` splits into two classes modulo `2 M`. -/
theorem class73_split {lo hi M c : ℕ} (h0 : ClassEmpty73 lo hi (2 * M) c)
    (h1 : ClassEmpty73 lo hi (2 * M) (c + M)) : ClassEmpty73 lo hi M c := by
  intro n hlo hhi hmod
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact h0 n hlo hhi (by simpa using hmod)
  have h2 : n % (2 * M) % M = n % M := Nat.mod_mul_left_mod n 2 M
  have h3 : n % (2 * M) < 2 * M := Nat.mod_lt _ (by omega)
  have h4 := Nat.div_add_mod (n % (2 * M)) M
  have h5 : n % (2 * M) / M < 2 := by rw [Nat.div_lt_iff_lt_mul hM]; omega
  rw [h2, hmod] at h4
  obtain ⟨t, ht⟩ : ∃ t, t = n % (2 * M) / M := ⟨_, rfl⟩
  rw [← ht] at h4 h5
  rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
  · rw [Nat.mul_zero, Nat.zero_add] at h4
    exact h0 n hlo hhi h4.symm
  · rw [Nat.mul_one, Nat.add_comm] at h4
    exact h1 n hlo hhi h4.symm

theorem corridor73_of_class {lo hi : ℕ} (h : ClassEmpty73 lo hi 2 1) : CorridorEmpty73 lo hi :=
  fun n hlo hhi hodd => h n hlo hhi hodd

end Pillar1CorridorChecker

/-! ## Section 3: Bridge to `m = 73`, In-File Raised Floor `6,250,000,000` & Residual Reduction -/

section Pillar1BridgeAndCert

/-- **Minimal Valley of a 73-Circuit Cycle (Unconditional):**
Every nontrivial closed path with `≤ 73` circuits has a minimal valley `n` in
`[6,174,023,680, 45,757,000,000)` with `n % 12 ∈ {7, 11}` starting an admissible 73-circuit
corridor future `Fut73 false n n (allow73 2047) 73`. -/
theorem seventy_three_minimal_valley {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 73) (nx : x ≠ 1) :
    ∃ n, n ∈ circuitValleys x cs ∧ (∀ v ∈ circuitValleys x cs, n ≤ v) ∧
      6174023680 ≤ n ∧ n < 45757000000 ∧ (n % 12 = 7 ∨ n % 12 = 11) ∧
      Fut73 false n n (allow73 2047) 73 := by
  have ex : ∃ v, v ∈ circuitValleys x cs := by
    cases cs with
    | nil => exact absurd rfl ne
    | cons _ _ => exact ⟨x, by simp [circuitValleys]⟩
  classical
  obtain ⟨n, mem, least⟩ :
      ∃ n, n ∈ circuitValleys x cs ∧ ∀ v ∈ circuitValleys x cs, n ≤ v :=
    ⟨Nat.find ex, Nat.find_spec ex, fun v hv => Nat.find_min' ex hv⟩
  obtain ⟨floor, -⟩ := seventy_three_valley_profile p ne size nx
  obtain ⟨v, hv, vlt⟩ := seventy_three_low_valley_tight p ne size nx
  obtain ⟨len, -, -⟩ := seventy_three_exponents_pinned p ne size nx
  have nlow := floor n mem
  have nhigh : n < 45757000000 := lt_of_le_of_lt (least v hv) vlt
  have hmod12 := minimal_valley_mod_twelve p ne nx mem least
  have hn3 : n % 3 ≠ 0 := by omega
  have hodd : n % 2 = 1 := by omega
  obtain ⟨a, b, rfl, pa, pb⟩ := (p5% rotateAt) p mem
  have q : CircuitPath n (b ++ a) n := (p5% joinPath) pb pa
  have len' : (b ++ a).length = 73 := by rw [List.length_append] at len ⊢; omega
  have ne' : b ++ a ≠ [] := by intro h; rw [h] at len'; cases len'
  obtain ⟨-, c34, c35, c36, c38, c42, c49, c84⟩ :=
    seventy_three_valley_profile q ne' (by omega) (by omega)
  have vs : ∀ w, w ∈ circuitValleys n (b ++ a) → w ∈ circuitValleys x (a ++ b) := by
    intro w hw
    rw [valleys_append_18 a pb] at hw
    rw [valleys_append_18 b pa]
    simp only [List.mem_append] at hw ⊢
    exact hw.symm
  have arr : Arr73 n n (allow73 2047) 73 := by
    refine ⟨hn3, b ++ a, n, q, len'.ge, fun w hw => least w (vs w hw), fun i hi => ?_⟩
    have ha0 : allow73 2047 0 = 2 := by decide
    have ha1 : allow73 2047 1 = 3 := by decide
    have ha2 : allow73 2047 2 = 4 := by decide
    have ha3 : allow73 2047 3 = 5 := by decide
    have ha4 : allow73 2047 4 = 6 := by decide
    have ha5 : allow73 2047 5 = 7 := by decide
    have ha6 : allow73 2047 6 = 11 := by decide
    interval_cases i
    · rw [ha0]; exact c34
    · rw [ha1]; exact c35
    · rw [ha2]; exact c36
    · rw [ha3]; exact c38
    · rw [ha4]; exact c42
    · rw [ha5]; exact c49
    · rw [ha6]; exact c84
  exact ⟨n, mem, least, nlow, nhigh, hmod12, n, ⟨0, by simp, hodd⟩, arr⟩

-- BEGIN GENERATED CERTIFICATE (scripts/wave18_18a.py --update-lean)

private theorem leaf_0 : shard73 6174023680 6250000000 4 1 = true := by
  decide +kernel
private theorem leaf_1 : shard73 6174023680 6250000000 16 3 = true := by
  decide +kernel
private theorem leaf_2 : shard73 6174023680 6250000000 32 11 = true := by
  decide +kernel
private theorem leaf_3 : shard73 6174023680 6250000000 512 27 = true := by
  decide +kernel
private theorem leaf_4 : shard73 6174023680 6250000000 1024 283 = true := by
  decide +kernel
private theorem leaf_5 : shard73 6174023680 6250000000 2048 795 = true := by
  decide +kernel
private theorem leaf_6 : shard73 6174023680 6250000000 32768 1819 = true := by
  decide +kernel
private theorem leaf_7 : shard73 6174023680 6250000000 32768 18203 = true := by
  decide +kernel
private theorem leaf_8 : shard73 6174023680 6250000000 16384 10011 = true := by
  decide +kernel
private theorem leaf_9 : shard73 6174023680 6250000000 8192 5915 = true := by
  decide +kernel
private theorem leaf_10 : shard73 6174023680 6250000000 4096 3867 = true := by
  decide +kernel
private theorem leaf_11 : shard73 6174023680 6250000000 256 155 = true := by
  decide +kernel
private theorem leaf_12 : shard73 6174023680 6250000000 128 91 = true := by
  decide +kernel
private theorem leaf_13 : shard73 6174023680 6250000000 64 59 = true := by
  decide +kernel
private theorem leaf_14 : shard73 6174023680 6250000000 64 7 = true := by
  decide +kernel
private theorem leaf_15 : shard73 6174023680 6250000000 128 39 = true := by
  decide +kernel
private theorem leaf_16 : shard73 6174023680 6250000000 512 103 = true := by
  decide +kernel
private theorem leaf_17 : shard73 6174023680 6250000000 1024 359 = true := by
  decide +kernel
private theorem leaf_18 : shard73 6174023680 6250000000 2048 871 = true := by
  decide +kernel
private theorem leaf_19 : shard73 6174023680 6250000000 4096 1895 = true := by
  decide +kernel
private theorem leaf_20 : shard73 6174023680 6250000000 16384 3943 = true := by
  decide +kernel
private theorem leaf_21 : shard73 6174023680 6250000000 32768 12135 = true := by
  decide +kernel
private theorem leaf_22 : shard73 6174023680 6250000000 32768 28519 = true := by
  decide +kernel
private theorem leaf_23 : shard73 6174023680 6250000000 8192 8039 = true := by
  decide +kernel
private theorem leaf_24 : shard73 6174023680 6250000000 256 231 = true := by
  decide +kernel
private theorem leaf_25 : shard73 6174023680 6250000000 32 23 = true := by
  decide +kernel
private theorem leaf_26 : shard73 6174023680 6250000000 128 15 = true := by
  decide +kernel
private theorem leaf_27 : shard73 6174023680 6250000000 256 79 = true := by
  decide +kernel
private theorem leaf_28 : shard73 6174023680 6250000000 1024 207 = true := by
  decide +kernel
private theorem leaf_29 : shard73 6174023680 6250000000 2048 719 = true := by
  decide +kernel
private theorem leaf_30 : shard73 6174023680 6250000000 4096 1743 = true := by
  decide +kernel
private theorem leaf_31 : shard73 6174023680 6250000000 8192 3791 = true := by
  decide +kernel
private theorem leaf_32 : shard73 6174023680 6250000000 8192 7887 = true := by
  decide +kernel
private theorem leaf_33 : shard73 6174023680 6250000000 512 463 = true := by
  decide +kernel
private theorem leaf_34 : shard73 6174023680 6250000000 128 47 = true := by
  decide +kernel
private theorem leaf_35 : shard73 6174023680 6250000000 256 111 = true := by
  decide +kernel
private theorem leaf_36 : shard73 6174023680 6250000000 2048 239 = true := by
  decide +kernel
private theorem leaf_37 : shard73 6174023680 6250000000 8192 1263 = true := by
  decide +kernel
private theorem leaf_38 : shard73 6174023680 6250000000 16384 5359 = true := by
  decide +kernel
private theorem leaf_39 : shard73 6174023680 6250000000 32768 13551 = true := by
  decide +kernel
private theorem leaf_40 : shard73 6174023680 6250000000 32768 29935 = true := by
  decide +kernel
private theorem leaf_41 : shard73 6174023680 6250000000 4096 3311 = true := by
  decide +kernel
private theorem leaf_42 : shard73 6174023680 6250000000 1024 751 = true := by
  decide +kernel
private theorem leaf_43 : shard73 6174023680 6250000000 512 495 = true := by
  decide +kernel
private theorem leaf_44 : shard73 6174023680 6250000000 256 31 = true := by
  decide +kernel
private theorem leaf_45 : shard73 6174023680 6250000000 4096 159 = true := by
  decide +kernel
private theorem leaf_46 : shard73 6174023680 6250000000 8192 2207 = true := by
  decide +kernel
private theorem leaf_47 : shard73 6174023680 6250000000 16384 6303 = true := by
  decide +kernel
private theorem leaf_48 : shard73 6174023680 6250000000 32768 14495 = true := by
  decide +kernel
private theorem leaf_49 : shard73 6174023680 6250000000 32768 30879 = true := by
  decide +kernel
private theorem leaf_50 : shard73 6174023680 6250000000 2048 1183 = true := by
  decide +kernel
private theorem leaf_51 : shard73 6174023680 6250000000 1024 671 = true := by
  decide +kernel
private theorem leaf_52 : shard73 6174023680 6250000000 512 415 = true := by
  decide +kernel
private theorem leaf_53 : shard73 6174023680 6250000000 256 95 = true := by
  decide +kernel
private theorem leaf_54 : shard73 6174023680 6250000000 512 223 = true := by
  decide +kernel
private theorem leaf_55 : shard73 6174023680 6250000000 4096 479 = true := by
  decide +kernel
private theorem leaf_56 : shard73 6174023680 6250000000 8192 2527 = true := by
  decide +kernel
private theorem leaf_57 : shard73 6174023680 6250000000 8192 6623 = true := by
  decide +kernel
private theorem leaf_58 : shard73 6174023680 6250000000 2048 1503 = true := by
  decide +kernel
private theorem leaf_59 : shard73 6174023680 6250000000 1024 991 = true := by
  decide +kernel
private theorem leaf_60 : shard73 6174023680 6250000000 512 63 = true := by
  decide +kernel
private theorem leaf_61 : shard73 6174023680 6250000000 8192 319 = true := by
  decide +kernel
private theorem leaf_62 : shard73 6174023680 6250000000 16384 4415 = true := by
  decide +kernel
private theorem leaf_63 : shard73 6174023680 6250000000 16384 12607 = true := by
  decide +kernel
private theorem leaf_64 : shard73 6174023680 6250000000 4096 2367 = true := by
  decide +kernel
private theorem leaf_65 : shard73 6174023680 6250000000 2048 1343 = true := by
  decide +kernel
private theorem leaf_66 : shard73 6174023680 6250000000 1024 831 = true := by
  decide +kernel
private theorem leaf_67 : shard73 6174023680 6250000000 512 191 = true := by
  decide +kernel
private theorem leaf_68 : shard73 6174023680 6250000000 2048 447 = true := by
  decide +kernel
private theorem leaf_69 : shard73 6174023680 6250000000 16384 1471 = true := by
  decide +kernel
private theorem leaf_70 : shard73 6174023680 6250000000 65536 9663 = true := by
  decide +kernel
private theorem leaf_71 : shard73 6174023680 6250000000 65536 42431 = true := by
  decide +kernel
private theorem leaf_72 : shard73 6174023680 6250000000 32768 26047 = true := by
  decide +kernel
private theorem leaf_73 : shard73 6174023680 6250000000 8192 5567 = true := by
  decide +kernel
private theorem leaf_74 : shard73 6174023680 6250000000 4096 3519 = true := by
  decide +kernel
private theorem leaf_75 : shard73 6174023680 6250000000 1024 959 = true := by
  decide +kernel
private theorem leaf_76 : shard73 6174023680 6250000000 1024 127 = true := by
  decide +kernel
private theorem leaf_77 : shard73 6174023680 6250000000 2048 639 = true := by
  decide +kernel
private theorem leaf_78 : shard73 6174023680 6250000000 4096 1663 = true := by
  decide +kernel
private theorem leaf_79 : shard73 6174023680 6250000000 16384 3711 = true := by
  decide +kernel
private theorem leaf_80 : shard73 6174023680 6250000000 32768 11903 = true := by
  decide +kernel
private theorem leaf_81 : shard73 6174023680 6250000000 65536 28287 = true := by
  decide +kernel
private theorem leaf_82 : shard73 6174023680 6250000000 65536 61055 = true := by
  decide +kernel
private theorem leaf_83 : shard73 6174023680 6250000000 8192 7807 = true := by
  decide +kernel
private theorem leaf_84 : shard73 6174023680 6250000000 1024 383 = true := by
  decide +kernel
private theorem leaf_85 : shard73 6174023680 6250000000 4096 895 = true := by
  decide +kernel
private theorem leaf_86 : shard73 6174023680 6250000000 16384 2943 = true := by
  decide +kernel
private theorem leaf_87 : shard73 6174023680 6250000000 16384 11135 = true := by
  decide +kernel
private theorem leaf_88 : shard73 6174023680 6250000000 8192 7039 = true := by
  decide +kernel
private theorem leaf_89 : shard73 6174023680 6250000000 2048 1919 = true := by
  decide +kernel
private theorem leaf_90 : shard73 6174023680 6250000000 2048 255 = true := by
  decide +kernel
private theorem leaf_91 : shard73 6174023680 6250000000 4096 1279 = true := by
  decide +kernel
private theorem leaf_92 : shard73 6174023680 6250000000 8192 3327 = true := by
  decide +kernel
private theorem leaf_93 : shard73 6174023680 6250000000 16384 7423 = true := by
  decide +kernel
private theorem leaf_94 : shard73 6174023680 6250000000 16384 15615 = true := by
  decide +kernel
private theorem leaf_95 : shard73 6174023680 6250000000 2048 767 = true := by
  decide +kernel
private theorem leaf_96 : shard73 6174023680 6250000000 4096 1791 = true := by
  decide +kernel
private theorem leaf_97 : shard73 6174023680 6250000000 8192 3839 = true := by
  decide +kernel
private theorem leaf_98 : shard73 6174023680 6250000000 65536 7935 = true := by
  decide +kernel
private theorem leaf_99 : shard73 6174023680 6250000000 65536 40703 = true := by
  decide +kernel
private theorem leaf_100 : shard73 6174023680 6250000000 32768 24319 = true := by
  decide +kernel
private theorem leaf_101 : shard73 6174023680 6250000000 16384 16127 = true := by
  decide +kernel
private theorem leaf_102 : shard73 6174023680 6250000000 4096 511 = true := by
  decide +kernel
private theorem leaf_103 : shard73 6174023680 6250000000 16384 2559 = true := by
  decide +kernel
private theorem leaf_104 : shard73 6174023680 6250000000 32768 10751 = true := by
  decide +kernel
private theorem leaf_105 : shard73 6174023680 6250000000 65536 27135 = true := by
  decide +kernel
private theorem leaf_106 : shard73 6174023680 6250000000 65536 59903 = true := by
  decide +kernel
private theorem leaf_107 : shard73 6174023680 6250000000 8192 6655 = true := by
  decide +kernel
private theorem leaf_108 : shard73 6174023680 6250000000 4096 1535 = true := by
  decide +kernel
private theorem leaf_109 : shard73 6174023680 6250000000 8192 3583 = true := by
  decide +kernel
private theorem leaf_110 : shard73 6174023680 6250000000 16384 7679 = true := by
  decide +kernel
private theorem leaf_111 : shard73 6174023680 6250000000 16384 15871 = true := by
  decide +kernel
private theorem leaf_112 : shard73 6174023680 6250000000 8192 1023 = true := by
  decide +kernel
private theorem leaf_113 : shard73 6174023680 6250000000 16384 5119 = true := by
  decide +kernel
private theorem leaf_114 : shard73 6174023680 6250000000 16384 13311 = true := by
  decide +kernel
private theorem leaf_115 : shard73 6174023680 6250000000 8192 3071 = true := by
  decide +kernel
private theorem leaf_116 : shard73 6174023680 6250000000 65536 7167 = true := by
  decide +kernel
private theorem leaf_117 : shard73 6174023680 6250000000 65536 39935 = true := by
  decide +kernel
private theorem leaf_118 : shard73 6174023680 6250000000 32768 23551 = true := by
  decide +kernel
private theorem leaf_119 : shard73 6174023680 6250000000 16384 15359 = true := by
  decide +kernel
private theorem leaf_120 : shard73 6174023680 6250000000 16384 2047 = true := by
  decide +kernel
private theorem leaf_121 : shard73 6174023680 6250000000 32768 10239 = true := by
  decide +kernel
private theorem leaf_122 : shard73 6174023680 6250000000 65536 26623 = true := by
  decide +kernel
private theorem leaf_123 : shard73 6174023680 6250000000 65536 59391 = true := by
  decide +kernel
private theorem leaf_124 : shard73 6174023680 6250000000 16384 6143 = true := by
  decide +kernel
private theorem leaf_125 : shard73 6174023680 6250000000 16384 14335 = true := by
  decide +kernel
private theorem leaf_126 : shard73 6174023680 6250000000 32768 4095 = true := by
  decide +kernel
private theorem leaf_127 : shard73 6174023680 6250000000 32768 20479 = true := by
  decide +kernel
private theorem leaf_128 : shard73 6174023680 6250000000 32768 12287 = true := by
  decide +kernel
private theorem leaf_129 : shard73 6174023680 6250000000 65536 28671 = true := by
  decide +kernel
private theorem leaf_130 : shard73 6174023680 6250000000 65536 61439 = true := by
  decide +kernel
private theorem leaf_131 : shard73 6174023680 6250000000 65536 8191 = true := by
  decide +kernel
private theorem leaf_132 : shard73 6174023680 6250000000 65536 40959 = true := by
  decide +kernel
private theorem leaf_133 : shard73 6174023680 6250000000 32768 24575 = true := by
  decide +kernel
private theorem leaf_134 : shard73 6174023680 6250000000 65536 16383 = true := by
  decide +kernel
private theorem leaf_135 : shard73 6174023680 6250000000 65536 49151 = true := by
  decide +kernel
private theorem leaf_136 : shard73 6174023680 6250000000 65536 32767 = true := by
  decide +kernel
private theorem leaf_137 : shard73 6174023680 6250000000 65536 65535 = true := by
  decide +kernel

private theorem floor73_cover : ClassEmpty73 6174023680 6250000000 2 1 :=
  (class73_split (M := 2) (c := 1)
    (shard73_sound leaf_0)
    (class73_split (M := 4) (c := 3)
      (class73_split (M := 8) (c := 3)
        (shard73_sound leaf_1)
        (class73_split (M := 16) (c := 11)
          (shard73_sound leaf_2)
          (class73_split (M := 32) (c := 27)
            (class73_split (M := 64) (c := 27)
              (class73_split (M := 128) (c := 27)
                (class73_split (M := 256) (c := 27)
                  (shard73_sound leaf_3)
                  (class73_split (M := 512) (c := 283)
                    (shard73_sound leaf_4)
                    (class73_split (M := 1024) (c := 795)
                      (shard73_sound leaf_5)
                      (class73_split (M := 2048) (c := 1819)
                        (class73_split (M := 4096) (c := 1819)
                          (class73_split (M := 8192) (c := 1819)
                            (class73_split (M := 16384) (c := 1819)
                              (shard73_sound leaf_6)
                              (shard73_sound leaf_7))
                            (shard73_sound leaf_8))
                          (shard73_sound leaf_9))
                        (shard73_sound leaf_10)))))
                (shard73_sound leaf_11))
              (shard73_sound leaf_12))
            (shard73_sound leaf_13))))
      (class73_split (M := 8) (c := 7)
        (class73_split (M := 16) (c := 7)
          (class73_split (M := 32) (c := 7)
            (shard73_sound leaf_14)
            (class73_split (M := 64) (c := 39)
              (shard73_sound leaf_15)
              (class73_split (M := 128) (c := 103)
                (class73_split (M := 256) (c := 103)
                  (shard73_sound leaf_16)
                  (class73_split (M := 512) (c := 359)
                    (shard73_sound leaf_17)
                    (class73_split (M := 1024) (c := 871)
                      (shard73_sound leaf_18)
                      (class73_split (M := 2048) (c := 1895)
                        (shard73_sound leaf_19)
                        (class73_split (M := 4096) (c := 3943)
                          (class73_split (M := 8192) (c := 3943)
                            (shard73_sound leaf_20)
                            (class73_split (M := 16384) (c := 12135)
                              (shard73_sound leaf_21)
                              (shard73_sound leaf_22)))
                          (shard73_sound leaf_23))))))
                (shard73_sound leaf_24))))
          (shard73_sound leaf_25))
        (class73_split (M := 16) (c := 15)
          (class73_split (M := 32) (c := 15)
            (class73_split (M := 64) (c := 15)
              (shard73_sound leaf_26)
              (class73_split (M := 128) (c := 79)
                (shard73_sound leaf_27)
                (class73_split (M := 256) (c := 207)
                  (class73_split (M := 512) (c := 207)
                    (shard73_sound leaf_28)
                    (class73_split (M := 1024) (c := 719)
                      (shard73_sound leaf_29)
                      (class73_split (M := 2048) (c := 1743)
                        (shard73_sound leaf_30)
                        (class73_split (M := 4096) (c := 3791)
                          (shard73_sound leaf_31)
                          (shard73_sound leaf_32)))))
                  (shard73_sound leaf_33))))
            (class73_split (M := 64) (c := 47)
              (shard73_sound leaf_34)
              (class73_split (M := 128) (c := 111)
                (shard73_sound leaf_35)
                (class73_split (M := 256) (c := 239)
                  (class73_split (M := 512) (c := 239)
                    (class73_split (M := 1024) (c := 239)
                      (shard73_sound leaf_36)
                      (class73_split (M := 2048) (c := 1263)
                        (class73_split (M := 4096) (c := 1263)
                          (shard73_sound leaf_37)
                          (class73_split (M := 8192) (c := 5359)
                            (shard73_sound leaf_38)
                            (class73_split (M := 16384) (c := 13551)
                              (shard73_sound leaf_39)
                              (shard73_sound leaf_40))))
                        (shard73_sound leaf_41)))
                    (shard73_sound leaf_42))
                  (shard73_sound leaf_43)))))
          (class73_split (M := 32) (c := 31)
            (class73_split (M := 64) (c := 31)
              (class73_split (M := 128) (c := 31)
                (shard73_sound leaf_44)
                (class73_split (M := 256) (c := 159)
                  (class73_split (M := 512) (c := 159)
                    (class73_split (M := 1024) (c := 159)
                      (class73_split (M := 2048) (c := 159)
                        (shard73_sound leaf_45)
                        (class73_split (M := 4096) (c := 2207)
                          (shard73_sound leaf_46)
                          (class73_split (M := 8192) (c := 6303)
                            (shard73_sound leaf_47)
                            (class73_split (M := 16384) (c := 14495)
                              (shard73_sound leaf_48)
                              (shard73_sound leaf_49)))))
                      (shard73_sound leaf_50))
                    (shard73_sound leaf_51))
                  (shard73_sound leaf_52)))
              (class73_split (M := 128) (c := 95)
                (shard73_sound leaf_53)
                (class73_split (M := 256) (c := 223)
                  (shard73_sound leaf_54)
                  (class73_split (M := 512) (c := 479)
                    (class73_split (M := 1024) (c := 479)
                      (class73_split (M := 2048) (c := 479)
                        (shard73_sound leaf_55)
                        (class73_split (M := 4096) (c := 2527)
                          (shard73_sound leaf_56)
                          (shard73_sound leaf_57)))
                      (shard73_sound leaf_58))
                    (shard73_sound leaf_59)))))
            (class73_split (M := 64) (c := 63)
              (class73_split (M := 128) (c := 63)
                (class73_split (M := 256) (c := 63)
                  (shard73_sound leaf_60)
                  (class73_split (M := 512) (c := 319)
                    (class73_split (M := 1024) (c := 319)
                      (class73_split (M := 2048) (c := 319)
                        (class73_split (M := 4096) (c := 319)
                          (shard73_sound leaf_61)
                          (class73_split (M := 8192) (c := 4415)
                            (shard73_sound leaf_62)
                            (shard73_sound leaf_63)))
                        (shard73_sound leaf_64))
                      (shard73_sound leaf_65))
                    (shard73_sound leaf_66)))
                (class73_split (M := 256) (c := 191)
                  (shard73_sound leaf_67)
                  (class73_split (M := 512) (c := 447)
                    (class73_split (M := 1024) (c := 447)
                      (shard73_sound leaf_68)
                      (class73_split (M := 2048) (c := 1471)
                        (class73_split (M := 4096) (c := 1471)
                          (class73_split (M := 8192) (c := 1471)
                            (shard73_sound leaf_69)
                            (class73_split (M := 16384) (c := 9663)
                              (class73_split (M := 32768) (c := 9663)
                                (shard73_sound leaf_70)
                                (shard73_sound leaf_71))
                              (shard73_sound leaf_72)))
                          (shard73_sound leaf_73))
                        (shard73_sound leaf_74)))
                    (shard73_sound leaf_75))))
              (class73_split (M := 128) (c := 127)
                (class73_split (M := 256) (c := 127)
                  (class73_split (M := 512) (c := 127)
                    (shard73_sound leaf_76)
                    (class73_split (M := 1024) (c := 639)
                      (shard73_sound leaf_77)
                      (class73_split (M := 2048) (c := 1663)
                        (shard73_sound leaf_78)
                        (class73_split (M := 4096) (c := 3711)
                          (class73_split (M := 8192) (c := 3711)
                            (shard73_sound leaf_79)
                            (class73_split (M := 16384) (c := 11903)
                              (shard73_sound leaf_80)
                              (class73_split (M := 32768) (c := 28287)
                                (shard73_sound leaf_81)
                                (shard73_sound leaf_82))))
                          (shard73_sound leaf_83)))))
                  (class73_split (M := 512) (c := 383)
                    (shard73_sound leaf_84)
                    (class73_split (M := 1024) (c := 895)
                      (class73_split (M := 2048) (c := 895)
                        (shard73_sound leaf_85)
                        (class73_split (M := 4096) (c := 2943)
                          (class73_split (M := 8192) (c := 2943)
                            (shard73_sound leaf_86)
                            (shard73_sound leaf_87))
                          (shard73_sound leaf_88)))
                      (shard73_sound leaf_89))))
                (class73_split (M := 256) (c := 255)
                  (class73_split (M := 512) (c := 255)
                    (class73_split (M := 1024) (c := 255)
                      (shard73_sound leaf_90)
                      (class73_split (M := 2048) (c := 1279)
                        (shard73_sound leaf_91)
                        (class73_split (M := 4096) (c := 3327)
                          (shard73_sound leaf_92)
                          (class73_split (M := 8192) (c := 7423)
                            (shard73_sound leaf_93)
                            (shard73_sound leaf_94)))))
                    (class73_split (M := 1024) (c := 767)
                      (shard73_sound leaf_95)
                      (class73_split (M := 2048) (c := 1791)
                        (shard73_sound leaf_96)
                        (class73_split (M := 4096) (c := 3839)
                          (shard73_sound leaf_97)
                          (class73_split (M := 8192) (c := 7935)
                            (class73_split (M := 16384) (c := 7935)
                              (class73_split (M := 32768) (c := 7935)
                                (shard73_sound leaf_98)
                                (shard73_sound leaf_99))
                              (shard73_sound leaf_100))
                            (shard73_sound leaf_101))))))
                  (class73_split (M := 512) (c := 511)
                    (class73_split (M := 1024) (c := 511)
                      (class73_split (M := 2048) (c := 511)
                        (shard73_sound leaf_102)
                        (class73_split (M := 4096) (c := 2559)
                          (class73_split (M := 8192) (c := 2559)
                            (shard73_sound leaf_103)
                            (class73_split (M := 16384) (c := 10751)
                              (shard73_sound leaf_104)
                              (class73_split (M := 32768) (c := 27135)
                                (shard73_sound leaf_105)
                                (shard73_sound leaf_106))))
                          (shard73_sound leaf_107)))
                      (class73_split (M := 2048) (c := 1535)
                        (shard73_sound leaf_108)
                        (class73_split (M := 4096) (c := 3583)
                          (shard73_sound leaf_109)
                          (class73_split (M := 8192) (c := 7679)
                            (shard73_sound leaf_110)
                            (shard73_sound leaf_111)))))
                    (class73_split (M := 1024) (c := 1023)
                      (class73_split (M := 2048) (c := 1023)
                        (class73_split (M := 4096) (c := 1023)
                          (shard73_sound leaf_112)
                          (class73_split (M := 8192) (c := 5119)
                            (shard73_sound leaf_113)
                            (shard73_sound leaf_114)))
                        (class73_split (M := 4096) (c := 3071)
                          (shard73_sound leaf_115)
                          (class73_split (M := 8192) (c := 7167)
                            (class73_split (M := 16384) (c := 7167)
                              (class73_split (M := 32768) (c := 7167)
                                (shard73_sound leaf_116)
                                (shard73_sound leaf_117))
                              (shard73_sound leaf_118))
                            (shard73_sound leaf_119))))
                      (class73_split (M := 2048) (c := 2047)
                        (class73_split (M := 4096) (c := 2047)
                          (class73_split (M := 8192) (c := 2047)
                            (shard73_sound leaf_120)
                            (class73_split (M := 16384) (c := 10239)
                              (shard73_sound leaf_121)
                              (class73_split (M := 32768) (c := 26623)
                                (shard73_sound leaf_122)
                                (shard73_sound leaf_123))))
                          (class73_split (M := 8192) (c := 6143)
                            (shard73_sound leaf_124)
                            (shard73_sound leaf_125)))
                        (class73_split (M := 4096) (c := 4095)
                          (class73_split (M := 8192) (c := 4095)
                            (class73_split (M := 16384) (c := 4095)
                              (shard73_sound leaf_126)
                              (shard73_sound leaf_127))
                            (class73_split (M := 16384) (c := 12287)
                              (shard73_sound leaf_128)
                              (class73_split (M := 32768) (c := 28671)
                                (shard73_sound leaf_129)
                                (shard73_sound leaf_130))))
                          (class73_split (M := 8192) (c := 8191)
                            (class73_split (M := 16384) (c := 8191)
                              (class73_split (M := 32768) (c := 8191)
                                (shard73_sound leaf_131)
                                (shard73_sound leaf_132))
                              (shard73_sound leaf_133))
                            (class73_split (M := 16384) (c := 16383)
                              (class73_split (M := 32768) (c := 16383)
                                (shard73_sound leaf_134)
                                (shard73_sound leaf_135))
                              (class73_split (M := 32768) (c := 32767)
                                (shard73_sound leaf_136)
                                (shard73_sound leaf_137))))))))))))))))

-- END GENERATED CERTIFICATE

/-- **In-file Kernel Certificate on `[6,174,023,680, 6,250,000,000)`:**
138 kernel-verified leaves certify that no odd `n ∈ [6,174,023,680, 6,250,000,000)` can be the
minimal valley of a 73-circuit Collatz cycle. -/
theorem corridor73_floor_certificate : CorridorEmpty73 6174023680 6250000000 :=
  corridor73_of_class floor73_cover

/-- **Pillar 1 Flagship — Raised 73-Circuit Minimal-Valley Floor `≥ 6,250,000,000` (Unconditional):**
Every valley of every nontrivial closed Collatz path with `≤ 73` circuits is at least
`6,250,000,000` (raising Wave 17D's `6,174,023,680` floor by `+75,976,320` in-file). -/
theorem seventy_three_valley_floor_raised {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 73) (nx : x ≠ 1) :
    ∀ v ∈ circuitValleys x cs, 6250000000 ≤ v := by
  obtain ⟨n, -, least, nlow, -, hmod12, fut⟩ := seventy_three_minimal_valley p ne size nx
  intro v hv
  by_contra hlt
  exact corridor73_floor_certificate n nlow (by have := least v hv; omega) (by omega) fut

/-- **Tightened Minimal-Valley Window for `m = 73` (`[6,250,000,000, 45,757,000,000)`):** -/
theorem seventy_three_minimal_valley_window {x : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (ne : cs ≠ []) (size : cs.length ≤ 73) (nx : x ≠ 1) :
    ∃ n, n ∈ circuitValleys x cs ∧ (∀ v ∈ circuitValleys x cs, n ≤ v) ∧
      6250000000 ≤ n ∧ n < 45757000000 ∧ (n % 12 = 7 ∨ n % 12 = 11) ∧
      Fut73 false n n (allow73 2047) 73 := by
  obtain ⟨n, mem, least, -, nhigh, hmod12, fut⟩ := seventy_three_minimal_valley p ne size nx
  exact ⟨n, mem, least, seventy_three_valley_floor_raised p ne size nx n mem, nhigh, hmod12, fut⟩

/-- **Pillar 1 Flagship — Conditional 73-Circuit Exclusion from the Compressed Residual Corridor:**
Unconditional exclusion of `m = 73` (`≥ 74` circuits) reduces directly to emptiness of the
compressed residual window `[6,250,000,000, 45,757,000,000)`. -/
theorem seventy_three_of_residual_corridor (high : CorridorEmpty73 6250000000 45757000000)
    {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (size : cs.length ≤ 73) : x = 1 := by
  by_contra nx
  obtain ⟨n, -, -, nlow, nhigh, hmod12, fut⟩ := seventy_three_minimal_valley_window p ne size nx
  exact high n nlow nhigh (by omega) fut

/-- **73-Circuit Exclusion from 32 Compressed Residual Scans (`mod 64`):** -/
theorem seventy_three_of_residual_scan
    (cert : ∀ c, c < 64 → c % 2 = 1 → shard73 6250000000 45757000000 64 c = true)
    {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (size : cs.length ≤ 73) : x = 1 := by
  refine seventy_three_of_residual_corridor (fun n hlo hhi hodd => ?_) p ne size
  exact shard73_sound (cert (n % 64) (Nat.mod_lt _ (by decide)) (by omega)) n hlo hhi rfl

end Pillar1BridgeAndCert

/-! ## Section 4: Pillar 2 — First Density-Form Cycle Obstructions (All Arbitrary Circuit Words) -/

section Pillar2DensityLaws

/-- Total fall steps `F(w) = ∑ c.fall` of a circuit word (`S = K + F`). -/
def circuitFalls (w : List Circuit) : ℕ :=
  (w.map Circuit.fall).sum

/-- Count `m₁` of `(1, 1)` trivial circuits in `w`. -/
def trivCount (w : List Circuit) : ℕ :=
  w.countP (fun c => decide (c = (⟨1, 1⟩ : Circuit)))

/-- Count `m_neg` of nonpositive-defect circuits (`defectZ [c] ≤ 0`) in `w`. -/
def nonposDefectCount (w : List Circuit) : ℕ :=
  w.countP (fun c => decide (defectZ [c] ≤ 0))

/-- Total odd steps `K_pos = ∑_{defectZ [c] > 0} c.rise` in positive-defect circuits. -/
def posDefectOdds (w : List Circuit) : ℕ :=
  ((w.filter (fun c => decide (0 < defectZ [c]))).map Circuit.rise).sum

/-- Total steps `S_pos = ∑_{defectZ [c] > 0} (c.rise + c.fall)` in positive-defect circuits. -/
def posDefectSteps (w : List Circuit) : ℕ :=
  ((w.filter (fun c => decide (0 < defectZ [c]))).map (fun c => c.rise + c.fall)).sum

/-- Count `K₁` of rise-1 circuits (`c.rise = 1`) in `w`. -/
def riseOneCount (w : List Circuit) : ℕ :=
  w.countP (fun c => decide (c.rise = 1))

/-- Total odd steps `K_{≥ 2} = ∑_{c.rise ≥ 2} c.rise` in circuits of rise height `≥ 2`. -/
def highRiseOdds (w : List Circuit) : ℕ :=
  ((w.filter (fun c => decide (2 ≤ c.rise))).map Circuit.rise).sum

/-- Excess rise above height 2: `∑_{c ∈ w} (c.rise - 2) = ∑_{c.rise ≥ 3} (c.rise - 2)`. -/
def riseExcessAboveTwo (w : List Circuit) : ℕ :=
  (w.map (fun c => c.rise - 2)).sum

/-- Count of circuits with fall at least `L0`: `#{c ∈ w : L0 ≤ c.fall}`. -/
def highFallCount (L0 : ℕ) (w : List Circuit) : ℕ :=
  w.countP (fun c => decide (L0 ≤ c.fall))

private theorem steps_eq_odds_add_falls (w : List Circuit) :
    circuitSteps w = circuitOdds w + circuitFalls w := by
  induction w with
  | nil => simp [circuitSteps, circuitOdds, circuitFalls]
  | cons c rest ih =>
    simp only [circuitSteps, circuitOdds, circuitFalls, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem log2_log3_bounds :
    (6931471805599453094172321214581765 : ℝ) / 10 ^ 34 ≤ Real.log 2 ∧
    Real.log 2 ≤ (6931471805599453094172321214581772 : ℝ) / 10 ^ 34 ∧
    (10986122886681096913952452369225256 : ℝ) / 10 ^ 34 ≤ Real.log 3 ∧
    Real.log 3 ≤ (10986122886681096913952452369225267 : ℝ) / 10 ^ 34 := by
  obtain ⟨h1, h2, h3, h4⟩ := (p5% narrow_logs)
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Pillar 2 Flagship 1 — Exact 9-Decimal Step-Ratio Pinning (`ALL` Nontrivial Cycles):**
Anchored to `raw_floor_6174023680` and `universal_logGap_two_sevenths_bound`, EVERY nontrivial
Collatz cycle (arbitrary circuit count `m` and arbitrary word `cs`) satisfies:
- `15849625007 * K < 10^10 * S < 15849625008 * K` (hence `< 15849625009 * K`), and
- `log₂ 3 < S / K < log₂ 3 + 10⁻¹⁰`. -/
theorem cycle_step_ratio_tight_pinning {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (nx : x ≠ 1) :
    15849625007 * circuitOdds cs < 10000000000 * circuitSteps cs ∧
    10000000000 * circuitSteps cs < 15849625008 * circuitOdds cs ∧
    10000000000 * circuitSteps cs < 15849625009 * circuitOdds cs ∧
    Real.log 3 / Real.log 2 < (circuitSteps cs : ℝ) / (circuitOdds cs : ℝ) ∧
    (circuitSteps cs : ℝ) / (circuitOdds cs : ℝ) < Real.log 3 / Real.log 2 + (1 : ℝ) / 10 ^ 10 := by
  have hfloor := universal_min_valley_ge_6174023680 p ne nx
  have hgap := universal_logGap_two_sevenths_bound (X := 6174023680) (by decide) p ne hfloor
  have hpos := (circuit_log_gap p ne (by decide) hfloor).1
  have hKpos_nat : 0 < circuitOdds cs :=
    (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have hKpos : (0 : ℝ) < (circuitOdds cs : ℝ) := by exact_mod_cast hKpos_nat
  obtain ⟨hl2, hu2, hl3, hu3⟩ := log2_log3_bounds
  have hln2_pos : (0 : ℝ) < Real.log 2 := by linarith
  unfold logGap at hgap hpos
  have hrat_lo_R : (15849625007 : ℝ) * (circuitOdds cs : ℝ) <
      (10000000000 : ℝ) * (circuitSteps cs : ℝ) := by
    have hcoeff : (15849625007 : ℝ) * Real.log 2 < (10000000000 : ℝ) * Real.log 3 := by linarith
    nlinarith
  have hrat_hi_R : (10000000000 : ℝ) * (circuitSteps cs : ℝ) <
      (15849625008 : ℝ) * (circuitOdds cs : ℝ) := by
    have hcoeff : (10000000000 : ℝ) * (Real.log 3 + 2 / (7 * (6174023680 : ℝ) - 1)) <
        (15849625008 : ℝ) * Real.log 2 := by norm_num; linarith
    have hS : (circuitSteps cs : ℝ) * Real.log 2 <
        (circuitOdds cs : ℝ) * (Real.log 3 + 2 / (7 * (6174023680 : ℝ) - 1)) := by
      have : 2 * (circuitOdds cs : ℝ) / (7 * (6174023680 : ℝ) - 1) =
          (circuitOdds cs : ℝ) * (2 / (7 * (6174023680 : ℝ) - 1)) := by ring
      linarith
    nlinarith
  have hrat_lo : 15849625007 * circuitOdds cs < 10000000000 * circuitSteps cs := by
    exact_mod_cast hrat_lo_R
  have hrat_hi8 : 10000000000 * circuitSteps cs < 15849625008 * circuitOdds cs := by
    exact_mod_cast hrat_hi_R
  have hreal_lo : Real.log 3 / Real.log 2 < (circuitSteps cs : ℝ) / (circuitOdds cs : ℝ) := by
    rw [div_lt_div_iff₀ hln2_pos hKpos]
    linarith
  have hreal_hi : (circuitSteps cs : ℝ) / (circuitOdds cs : ℝ) <
      Real.log 3 / Real.log 2 + (1 : ℝ) / 10 ^ 10 := by
    have hmul : (circuitSteps cs : ℝ) * Real.log 2 <
        (circuitOdds cs : ℝ) * (Real.log 3 + Real.log 2 / 10 ^ 10) := by
      have hsmall : 2 / (7 * (6174023680 : ℝ) - 1) < Real.log 2 / 10 ^ 10 := by
        norm_num; linarith
      have : 2 * (circuitOdds cs : ℝ) / (7 * (6174023680 : ℝ) - 1) =
          (circuitOdds cs : ℝ) * (2 / (7 * (6174023680 : ℝ) - 1)) := by ring
      nlinarith
    rw [div_lt_iff₀ hKpos]
    have hdiv : (Real.log 3 / Real.log 2 + (1 : ℝ) / 10 ^ 10) * Real.log 2 =
        Real.log 3 + Real.log 2 / 10 ^ 10 := by
      field_simp
    nlinarith
  exact ⟨hrat_lo, hrat_hi8, by omega, hreal_lo, hreal_hi⟩

/-- **Exact 9-Decimal Average-Fall Pinning (`F / K ∈ (0.5849625007, 0.5849625008)`):** -/
theorem cycle_fall_ratio_tight_pinning {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (nx : x ≠ 1) :
    5849625007 * circuitOdds cs < 10000000000 * circuitFalls cs ∧
    10000000000 * circuitFalls cs < 5849625008 * circuitOdds cs := by
  obtain ⟨hlo, hhi, -, -, -⟩ := cycle_step_ratio_tight_pinning p ne nx
  have hs := steps_eq_odds_add_falls cs
  omega

private theorem path_valid_word {x y : ℕ} {cs : List Circuit} (p : CircuitPath x cs y) :
    ∀ c ∈ cs, 1 ≤ c.rise ∧ 1 ≤ c.fall := by
  induction p with
  | nil => intro c hc; cases hc
  | cons hf _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hmem
    · obtain ⟨_, hk, hl, _, _, _⟩ := hf
      exact ⟨hk, hl⟩
    · exact ih c hmem

private theorem length_le_falls {w : List Circuit} (hv : ∀ c ∈ w, 1 ≤ c.rise ∧ 1 ≤ c.fall) :
    w.length ≤ circuitFalls w := by
  induction w with
  | nil => simp [circuitFalls]
  | cons c rest ih =>
    have hc := (hv c (by simp)).2
    have hr := ih (fun d hd => hv d (by simp [hd]))
    simp only [List.length_cons, circuitFalls, List.map_cons, List.sum_cons] at hr ⊢
    omega

/-- **Universal Circuit-Density Upper Bound (`m / K < 0.5849625008`):**
Every nontrivial Collatz cycle has fewer than `0.5849625008 · K` circuits (equivalently, average
circuit rise `K / m > 1.709511`). -/
theorem cycle_circuit_density_upper {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (nx : x ≠ 1) :
    10000000000 * cs.length < 5849625008 * circuitOdds cs := by
  have hlen := length_le_falls (path_valid_word p)
  have hhi := (cycle_fall_ratio_tight_pinning p ne nx).2
  omega

/-- Key single-circuit inequality: EVERY valid circuit with `defectZ [c] ≤ 0` satisfies
`4 * 3^k ≤ 3 * 2^(k + l)`, i.e., `(k + l) * log 2 - k * log 3 ≥ 2 * log 2 - log 3 = log(4/3)`. -/
private theorem nonpos_defect_circuit_log_surplus {c : Circuit} (hl : 1 ≤ c.fall)
    (hd : defectZ [c] ≤ 0) :
    2 * Real.log 2 - Real.log 3 ≤
      ((c.rise + c.fall : ℕ) : ℝ) * Real.log 2 - (c.rise : ℝ) * Real.log 3 := by
  rw [defectZ_singleton] at hd
  have h2l : (2 : ℤ) ≤ (2 : ℤ) ^ c.fall := by
    have : 2 ^ 1 ≤ 2 ^ c.fall := Nat.pow_le_pow_right (by decide) hl
    exact_mod_cast this
  have h2k_pos : (0 : ℤ) ≤ (2 : ℤ) ^ c.rise := by positivity
  have h2kl : (2 : ℤ) * (2 : ℤ) ^ c.rise ≤ (2 : ℤ) ^ (c.rise + c.fall) := by
    rw [pow_add]
    have := mul_le_mul_of_nonneg_left h2l h2k_pos
    linarith
  have h43Z : (4 : ℤ) * (3 : ℤ) ^ c.rise ≤ (3 : ℤ) * (2 : ℤ) ^ (c.rise + c.fall) := by
    linarith
  have h43R : (4 : ℝ) * (3 : ℝ) ^ c.rise ≤ (3 : ℝ) * (2 : ℝ) ^ (c.rise + c.fall) := by
    exact_mod_cast h43Z
  have hlog := Real.log_le_log (by positivity) h43R
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow] at hlog
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]; norm_num
  rw [hlog4] at hlog
  push_cast at hlog ⊢
  linarith

private theorem word_defect_log_lower {w : List Circuit}
    (hv : ∀ c ∈ w, 1 ≤ c.rise ∧ 1 ≤ c.fall) :
    (nonposDefectCount w : ℝ) * (2 * Real.log 2 - Real.log 3) +
      (posDefectCount w : ℝ) * Real.log 2 -
      (posDefectOdds w : ℝ) * (Real.log 3 - Real.log 2) ≤
      (circuitSteps w : ℝ) * Real.log 2 - (circuitOdds w : ℝ) * Real.log 3 := by
  induction w with
  | nil =>
    simp [nonposDefectCount, posDefectCount, posDefectOdds, circuitSteps, circuitOdds]
  | cons c rest ih =>
    have hc := hv c (by simp)
    have hrest := ih (fun d hd => hv d (by simp [hd]))
    have hln2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    simp only [nonposDefectCount, posDefectCount, posDefectOdds, circuitSteps, circuitOdds,
      List.countP_cons, List.filter_cons, List.map_cons, List.sum_cons] at hrest ⊢
    by_cases hpos : 0 < defectZ [c]
    · have hnot : ¬ defectZ [c] ≤ 0 := by omega
      simp only [hpos, hnot, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one, add_zero]
      have hfl : (1 : ℝ) ≤ (c.fall : ℝ) := by exact_mod_cast hc.2
      nlinarith
    · have hle : defectZ [c] ≤ 0 := by omega
      simp only [hpos, hle, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        Nat.cast_add, Nat.cast_one, add_zero]
      have hsurp := nonpos_defect_circuit_log_surplus hc.2 hle
      push_cast at hsurp
      linarith

/-- **Pillar 2 Flagship 2 — Master Defect-Balance Law (ALL Arbitrary Circuit Words):**
For EVERY nontrivial Collatz cycle word `cs`, the nonpositive-defect circuit count `m_neg`,
positive-defect circuit count `m_pos`, and positive-defect odd-step total `K_pos` satisfy the
exact linear-density balance law:
`m_neg · log(4/3) + m_pos · log 2 < K_pos · log(3/2) + 2 · K / (7 · 6174023680 - 1)`. -/
theorem cycle_defect_balance_law {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (nx : x ≠ 1) :
    (nonposDefectCount cs : ℝ) * (2 * Real.log 2 - Real.log 3) +
      (posDefectCount cs : ℝ) * Real.log 2 <
      (posDefectOdds cs : ℝ) * (Real.log 3 - Real.log 2) +
      2 * (circuitOdds cs : ℝ) / (7 * 6174023680 - 1) := by
  have hfloor := universal_min_valley_ge_6174023680 p ne nx
  have hgap := universal_logGap_two_sevenths_bound (X := 6174023680) (by decide) p ne hfloor
  have hlow := word_defect_log_lower (path_valid_word p)
  unfold logGap at hgap
  linarith

private theorem triv_le_nonpos (w : List Circuit) : trivCount w ≤ nonposDefectCount w := by
  unfold trivCount nonposDefectCount
  refine List.countP_mono_left fun c _ hc => ?_
  simp only [decide_eq_true_eq] at hc ⊢
  rw [hc, defectZ_singleton]
  norm_num

/-- **Pillar 2 Flagship 3 — Positive-Defect Rise Density Lower Bound (ALL Arbitrary Words):**
In exact integer form, every nontrivial Collatz cycle satisfies
`70951129 * m_neg + 170951129 * m_pos < 10^8 * K_pos + 12 * K`
and hence `7095 * m₁ + 17095 * m_pos < 10000 * K_pos + K`:
having `(1, 1)` trivial-circuit density `m₁ / K ≥ θ` forces positive-defect rise density
`K_pos / K > 0.7095 · θ`! -/
theorem cycle_pos_defect_rise_density_lower {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (nx : x ≠ 1) :
    70951129 * nonposDefectCount cs + 170951129 * posDefectCount cs <
      100000000 * posDefectOdds cs + 12 * circuitOdds cs ∧
    7095 * trivCount cs + 17095 * posDefectCount cs <
      10000 * posDefectOdds cs + circuitOdds cs := by
  have hbal := cycle_defect_balance_law p ne nx
  obtain ⟨hl2, hu2, hl3, hu3⟩ := log2_log3_bounds
  have hlog32_pos : (0 : ℝ) < Real.log 3 - Real.log 2 := by linarith
  have hc1 : (70951129 : ℝ) * (Real.log 3 - Real.log 2) <
      (100000000 : ℝ) * (2 * Real.log 2 - Real.log 3) := by linarith
  have hc2 : (170951129 : ℝ) * (Real.log 3 - Real.log 2) <
      (100000000 : ℝ) * Real.log 2 := by linarith
  have hc3 : (100000000 : ℝ) * (2 / (7 * (6174023680 : ℝ) - 1)) <
      (12 : ℝ) * (Real.log 3 - Real.log 2) := by norm_num; linarith
  have hKpos_nat : 0 < circuitOdds cs :=
    (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have hKpos : (0 : ℝ) < (circuitOdds cs : ℝ) := by exact_mod_cast hKpos_nat
  have hmn : (0 : ℝ) ≤ (nonposDefectCount cs : ℝ) := Nat.cast_nonneg _
  have hmp : (0 : ℝ) ≤ (posDefectCount cs : ℝ) := Nat.cast_nonneg _
  have hR : ((70951129 * nonposDefectCount cs + 170951129 * posDefectCount cs : ℕ) : ℝ) <
      ((100000000 * posDefectOdds cs + 12 * circuitOdds cs : ℕ) : ℝ) := by
    push_cast
    have hmul : (100000000 : ℝ) * ((nonposDefectCount cs : ℝ) * (2 * Real.log 2 - Real.log 3) +
        (posDefectCount cs : ℝ) * Real.log 2) <
        (100000000 : ℝ) * ((posDefectOdds cs : ℝ) * (Real.log 3 - Real.log 2) +
          (circuitOdds cs : ℝ) * (2 / (7 * (6174023680 : ℝ) - 1))) := by
      have : 2 * (circuitOdds cs : ℝ) / (7 * (6174023680 : ℝ) - 1) =
          (circuitOdds cs : ℝ) * (2 / (7 * (6174023680 : ℝ) - 1)) := by ring
      nlinarith
    nlinarith
  have hmain : 70951129 * nonposDefectCount cs + 170951129 * posDefectCount cs <
      100000000 * posDefectOdds cs + 12 * circuitOdds cs := by exact_mod_cast hR
  have htriv := triv_le_nonpos cs
  exact ⟨hmain, by omega⟩

private theorem odds_split_rise_one {w : List Circuit}
    (hv : ∀ c ∈ w, 1 ≤ c.rise ∧ 1 ≤ c.fall) :
    circuitOdds w = riseOneCount w + highRiseOdds w := by
  induction w with
  | nil => simp [circuitOdds, riseOneCount, highRiseOdds]
  | cons c rest ih =>
    have hc := (hv c (by simp)).1
    have hrest := ih (fun d hd => hv d (by simp [hd]))
    simp only [circuitOdds, riseOneCount, highRiseOdds, List.map_cons, List.sum_cons,
      List.countP_cons, List.filter_cons] at hrest ⊢
    by_cases h1 : c.rise = 1
    · simp only [h1, decide_true, ↓reduceIte]
      have hd : decide (2 ≤ 1) = false := rfl
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      omega
    · have hge2 : 2 ≤ c.rise := by omega
      simp only [h1, hge2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons]
      omega

private theorem riseOne_le_length (w : List Circuit) : riseOneCount w ≤ w.length :=
  List.countP_le_length

/-- **Pillar 2 Flagship 4 — Universal Rise-`≥ 2` Odd-Step Density (`> 41.5037%` for ALL Words!):**
Generalizes Wave 16D's flat-word `b ≥ 0.4146 · K` bound to **ALL arbitrary circuit words**
(no flatness, bounded-rise, or bounded-fall hypothesis):
in EVERY nontrivial Collatz cycle, over **`41.50374992%`** of all odd steps belong to circuits
of rise height `k_i ≥ 2` (`4150374992 * K < 10^10 * K_{≥ 2}`). -/
theorem cycle_high_rise_density_lower {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (nx : x ≠ 1) :
    4150374992 * circuitOdds cs < 10000000000 * highRiseOdds cs := by
  have hsplit := odds_split_rise_one (path_valid_word p)
  have hle := riseOne_le_length cs
  have hlen := cycle_circuit_density_upper p ne nx
  omega

private theorem highFall_linear_le_falls (L0 : ℕ) (hL0 : 1 ≤ L0) {w : List Circuit}
    (hv : ∀ c ∈ w, 1 ≤ c.rise ∧ 1 ≤ c.fall) :
    w.length + (L0 - 1) * highFallCount L0 w ≤ circuitFalls w := by
  induction w with
  | nil => simp [highFallCount, circuitFalls]
  | cons c rest ih =>
    have hc := (hv c (by simp)).2
    have hrest := ih (fun d hd => hv d (by simp [hd]))
    simp only [List.length_cons, highFallCount, circuitFalls, List.countP_cons, List.map_cons,
      List.sum_cons] at hrest ⊢
    by_cases hf : L0 ≤ c.fall
    · simp only [hf, decide_true, ↓reduceIte]
      have : (L0 - 1) * (List.countP (fun c => decide (L0 ≤ c.fall)) rest + 1) =
          (L0 - 1) * List.countP (fun c => decide (L0 ≤ c.fall)) rest + (L0 - 1) := by ring
      omega
    · simp only [hf, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega

/-- **Pillar 2 Flagship 5 — Sharp High-Fall Circuit Density Cap (ALL `L₀ ≥ 2`):**
For EVERY threshold `L₀ ≥ 2` and EVERY nontrivial Collatz cycle:
`10^10 * (m + (L₀ - 1) * #{c ∈ cs : c.fall ≥ L₀}) < 5849625008 * K`,
and in particular `#{c ∈ cs : c.fall ≥ L₀} / K < 0.5849625008 / L₀`. -/
theorem cycle_high_fall_density_upper (L0 : ℕ) (hL0 : 2 ≤ L0) {x : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (ne : cs ≠ []) (nx : x ≠ 1) :
    10000000000 * (cs.length + (L0 - 1) * highFallCount L0 cs) < 5849625008 * circuitOdds cs ∧
    10000000000 * (L0 * highFallCount L0 cs) < 5849625008 * circuitOdds cs := by
  have h1 := highFall_linear_le_falls L0 (by omega) (path_valid_word p)
  have h2 := (cycle_fall_ratio_tight_pinning p ne nx).2
  have hcnt : highFallCount L0 cs ≤ cs.length := List.countP_le_length
  have h3 : L0 * highFallCount L0 cs ≤ cs.length + (L0 - 1) * highFallCount L0 cs := by
    have : L0 * highFallCount L0 cs = highFallCount L0 cs + (L0 - 1) * highFallCount L0 cs := by
      cases L0 with
      | zero => omega
      | succ n => simp [Nat.succ_mul, Nat.add_comm]
    omega
  exact ⟨by omega, by omega⟩

private theorem odds_eq_two_len_sub_riseOne_add_excess {w : List Circuit}
    (hv : ∀ c ∈ w, 1 ≤ c.rise ∧ 1 ≤ c.fall) :
    circuitOdds w + riseOneCount w = 2 * w.length + riseExcessAboveTwo w := by
  induction w with
  | nil => simp [circuitOdds, riseOneCount, riseExcessAboveTwo]
  | cons c rest ih =>
    have hc := (hv c (by simp)).1
    have hrest := ih (fun d hd => hv d (by simp [hd]))
    simp only [circuitOdds, riseOneCount, riseExcessAboveTwo, List.map_cons, List.sum_cons,
      List.countP_cons, List.length_cons] at hrest ⊢
    by_cases h1 : c.rise = 1
    · simp only [h1, decide_true, ↓reduceIte]; omega
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

private theorem triv_le_riseOne (w : List Circuit) : trivCount w ≤ riseOneCount w := by
  unfold trivCount riseOneCount
  refine List.countP_mono_left fun c _ hc => ?_
  simp only [decide_eq_true_eq] at hc ⊢
  rw [hc]

/-- **Pillar 2 Flagship 6 — Trivial-Circuit vs High-Rise Density Coupling (ALL Arbitrary Words):**
1. Exact excess-rise forcing: `10^10 * riseOneCount cs < 1699250016 * K + 10^10 * riseExcessAboveTwo cs`.
2. Any cycle with `≥ 17%` `(1, 1)` trivial circuits (`17 * K ≤ 100 * trivCount cs`) MUST have
   rises of height `k_i ≥ 3` (`0 < riseExcessAboveTwo cs`), ruling out all flat words.
3. Any cycle with `≥ 41.51%` `(1, 1)` trivial circuits (`4151 * K ≤ 10000 * trivCount cs`) MUST
   simultaneously carry `> 29.45%` positive-defect rise density (`2945 * K < 10000 * K_pos`),
   `> 41.50%` rise-`≥ 2` odd-step density (`4150 * K < 10000 * K_{≥ 2}`), AND `> 24.51%` excess
   rise above height 2 (`2451 * K < 10000 * riseExcessAboveTwo cs`). -/
theorem cycle_trivial_vs_high_rise_density {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (nx : x ≠ 1) :
    10000000000 * riseOneCount cs < 1699250016 * circuitOdds cs + 10000000000 * riseExcessAboveTwo cs ∧
    (17 * circuitOdds cs ≤ 100 * trivCount cs → 0 < riseExcessAboveTwo cs) ∧
    (4151 * circuitOdds cs ≤ 10000 * trivCount cs →
      2945 * circuitOdds cs < 10000 * posDefectOdds cs ∧
      4150 * circuitOdds cs < 10000 * highRiseOdds cs ∧
      2451 * circuitOdds cs < 10000 * riseExcessAboveTwo cs) := by
  have hid := odds_eq_two_len_sub_riseOne_add_excess (path_valid_word p)
  have hlen := cycle_circuit_density_upper p ne nx
  have htriv := triv_le_riseOne cs
  have hmain : 10000000000 * riseOneCount cs <
      1699250016 * circuitOdds cs + 10000000000 * riseExcessAboveTwo cs := by omega
  have hpos_den := (cycle_pos_defect_rise_density_lower p ne nx).1
  have htriv_neg := triv_le_nonpos cs
  have hhi_den := cycle_high_rise_density_lower p ne nx
  have hKpos : 0 < circuitOdds cs := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  refine ⟨hmain, fun h17 => by omega, fun h4151 => ⟨by omega, by omega, by omega⟩⟩

private theorem flat_counts_identities {w : List Circuit} (hw : FlatWord w) :
    circuitOdds w = countOneOne w + 2 * countTwoOne w ∧
    circuitSteps w = 2 * countOneOne w + 3 * countTwoOne w := by
  induction w with
  | nil => simp [circuitOdds, circuitSteps, countOneOne, countTwoOne]
  | cons c rest ih =>
    have hc := hw c (by simp)
    have hrest := ih (fun d hd => hw d (by simp [hd]))
    simp only [circuitOdds, circuitSteps, countOneOne, countTwoOne, List.map_cons, List.sum_cons,
      List.countP_cons] at hrest ⊢
    rcases hc with rfl | rfl
    · have hne : (⟨1, 1⟩ : Circuit) ≠ ⟨2, 1⟩ := by decide
      simp only [hne, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    · have hne : (⟨2, 1⟩ : Circuit) ≠ ⟨1, 1⟩ := by decide
      simp only [hne, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- **Exact 9-Decimal Flat-Word Density Pinning:**
On ANY flat nontrivial Collatz cycle (`FlatWord cs`), both `(2, 1)` density and `(1, 1)` density
are pinned to 9 decimal places:
- `0.4150374992 < countTwoOne cs / K < 0.4150374993`
- `0.1699250014 < countOneOne cs / K < 0.1699250016` -/
theorem cycle_flat_exact_densities {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (nx : x ≠ 1) (hw : FlatWord cs) :
    4150374992 * circuitOdds cs < 10000000000 * countTwoOne cs ∧
    10000000000 * countTwoOne cs < 4150374993 * circuitOdds cs ∧
    1699250014 * circuitOdds cs < 10000000000 * countOneOne cs ∧
    10000000000 * countOneOne cs < 1699250016 * circuitOdds cs := by
  obtain ⟨hK, hS⟩ := flat_counts_identities hw
  obtain ⟨hlo, hhi, -, -, -⟩ := cycle_step_ratio_tight_pinning p ne nx
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem dfits_mk_18 {d : ℕ} {c : Circuit} {x : ℕ} (y a : ℕ) (hr : 0 < c.rise)
    (hf : 0 < c.fall) (hx : x + d = 2 ^ c.rise * a) (hy : 2 ^ c.fall * y + d = 3 ^ c.rise * a)
    (hodd : y % 2 = 1) : DFits d c x y := ⟨a, hr, hf, hx, hy, hodd⟩

/-- **Wave 16D Acceptance Test #2 (`d = 1` vs `3n + d` Separation):**
Explicitly constructs genuine closed `DPath` cycles on `3n + 5` (`x = 23`, valleys `[23, 29]`,
word `[⟨2, 1⟩, ⟨1, 1⟩]`, `S / K = 5 / 3 = 1.6667`, flat with `33.3%` `(1, 1)` circuits and zero
`k ≥ 3` rises!) and `3n + 13` (`x = 319`, word `[⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩]`, `S / K = 8 / 5 = 1.600`),
proving that BOTH violate `cycle_step_ratio_tight_pinning`, `cycle_circuit_density_upper`, and
(for `3n + 5`) `cycle_trivial_vs_high_rise_density` — demonstrating that the 9-decimal pinning
genuinely uses `d = 1` (via `raw_floor_6174023680`) and cleanly separates `3n + 1` from small
`3n + d` cycles. -/
theorem cycle_d_specificity_3n_plus_5_and_13 :
    let w5 : List Circuit := [⟨2, 1⟩, ⟨1, 1⟩]
    let w13 : List Circuit := [⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩]
    DPath 5 23 w5 23 ∧
    ¬ (10000000000 * circuitSteps w5 < 15849625009 * circuitOdds w5) ∧
    ¬ (10000000000 * w5.length < 5849625008 * circuitOdds w5) ∧
    (17 * circuitOdds w5 ≤ 100 * trivCount w5 ∧ riseExcessAboveTwo w5 = 0) ∧
    DPath 13 319 w13 319 ∧
    ¬ (10000000000 * circuitSteps w13 < 15849625009 * circuitOdds w13) ∧
    ¬ (10000000000 * w13.length < 5849625008 * circuitOdds w13) := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact .cons (dfits_mk_18 29 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
      (.cons (dfits_mk_18 23 17 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
        (.nil 23))
  · decide
  · decide
  · decide
  · decide
  · exact .cons (dfits_mk_18 367 83 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
      (.cons (dfits_mk_18 421 95 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
        (.cons (dfits_mk_18 319 217 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
          (.nil 319)))
  · decide
  · decide

end Pillar2DensityLaws

/-! ## Public Theorem Axiom Audit (ALL Public Theorems) -/

#print axioms valley_mod_three_ne_zero
#print axioms minimal_valley_mod_twelve
#print axioms seventy_three_low_valley_tight
#print axioms scan73_sound
#print axioms shard73_sound
#print axioms class73_split
#print axioms corridor73_of_class
#print axioms seventy_three_minimal_valley
#print axioms corridor73_floor_certificate
#print axioms seventy_three_valley_floor_raised
#print axioms seventy_three_minimal_valley_window
#print axioms seventy_three_of_residual_corridor
#print axioms seventy_three_of_residual_scan
#print axioms cycle_step_ratio_tight_pinning
#print axioms cycle_fall_ratio_tight_pinning
#print axioms cycle_circuit_density_upper
#print axioms cycle_defect_balance_law
#print axioms cycle_pos_defect_rise_density_lower
#print axioms cycle_high_rise_density_lower
#print axioms cycle_high_fall_density_upper
#print axioms cycle_trivial_vs_high_rise_density
#print axioms cycle_flat_exact_densities
#print axioms cycle_d_specificity_3n_plus_5_and_13

end Collatz.Wave18.SeventyThreeCorridorAndDensity
