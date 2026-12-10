/-
Wave 16B: Universal Two-Block Christoffel Cocycle Algebra, All-`K` Two-Circuit
Alphabet Exclusions, Adjacent-Swap S-Unit Reduction, and `r = 4` Non-Alternating Closure.

Builds directly on Wave 15C (`Collatz.Wave15.MultiPerturbationExclusion`) and
Wave 15D (`Collatz.Wave15.FlatWordCorridorAndBoundedRise`).

Architecture:
* Pillar 1a (Universal Two-Block Christoffel Cocycle Algebra):
  - `cocycleDet u v := defectZ u * cutDenZ v - defectZ v * cutDenZ u` (identical for `F_Z`),
  - Exact Nielsen move scaling `cocycleDet (u ++ v) v = 3^{K(v)} cocycleDet u v` and
    `cocycleDet u (u ++ v) = 2^{S(u)} cocycleDet u v`,
  - `standardPair_det_smooth`, `standardPair_mod_D_identity`, `defectZ_rotate_identity`,
    `standardPair_gcd_divides_det`, and `christoffel_exists_all_coprime`.
* Pillar 1b (Fixed-Point Uniqueness, All-`K` Smooth & Bounded-Det Exclusions):
  - `cocycleDet_zero_iff`: for ALL valid circuits `c₁, c₂`, `cocycleDet [c₁] [c₂] = 0 ↔ c₁ = c₂`
    (zero off-diagonal collisions in the entire quadrant `ℕ₊² × ℕ₊²`!),
  - `christoffel_smooth_pair_no_cycle`: zero-floor, zero-Baker all-`K` exclusion whenever
    `oddCoprime3 |cocycleDet u₀ v₀| = 1`, instantiated on four infinite families
    (`{(k,1),(k+1,1)}`, `{(k,2),(k+1,2)}`, `{(1,l),(1,l+1)}`, `{(1,l),(1,l+2)}`) and
    explicit smooth pairs (including the mixed-sign straddling pair `{(3,2),(4,2)}`),
  - `unconditional_cycle_cutDen_gt_pow` (`cutDen w > 3^79200 > 2^125000` for EVERY nontrivial
    cycle via `odd_floor_all_lengths_79335` + Padé `K^9`),
  - `christoffel_bounded_det_no_cycle` & `christoffel_all_circuit_pairs_le_30000_no_cycle`:
    100% unconditional all-`K` exclusion for EVERY pair of valid words with
    `0 < oddCoprime3 |Δ| ≤ 3^79200` (in particular EVERY distinct pair of valid circuits
    with `k₁, l₁, k₂, l₂ ≤ 30,000`!), plus `christoffel_any_pair_K_bound` for ALL `u₀, v₀`.
* Pillar 2 (Adjacent-Swap Cocycle Jump & 1-Swap Almost-Christoffel S-Unit Reduction):
  - `defectZ_block_swap` & `defectZ_adjacent_swap`,
  - `one_swap_christoffel_sunit_congruence`,
  - `one_swap_breaks_coprimality` (exact witness at `(K, S) = (8, 13)`, `D = 1631 = 7 * 233`).
* Pillar 3 (Closing the 2 Remaining Non-Alternating `r = 4` Sign Classes — 14/16 Unconditional):
  - `four_perturbation_two_neg_two_pos_no_cycle` (`(-, -, +, +)`),
  - `four_perturbation_one_neg_three_pos_no_cycle` (`(-, +, +, +)`),
  - `four_perturbation_non_alternating_no_cycle` (14 of 16 sign classes unconditionally closed),
  - `four_perturbation_complete_classification` (14/16 unconditional + exact alternating barrier).
-/

import Collatz.Wave15.MultiPerturbationExclusion
import Collatz.Wave15.FlatWordCorridorAndBoundedRise

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave16.ChristoffelCocycleAndFourPert

open Collatz Collatz.Theory Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
open Collatz.Wave9A Collatz.Wave11.ArchimedeanSignAndPadicBaker Collatz.Wave12.RedTeam
open Collatz.Wave13A Collatz.Wave14A Collatz.Theory.EffectiveLinearFormsAndPade
open Collatz.Wave15.MultiPerturbationExclusion
open Collatz.Wave15D (cutDenZ cutDenZ_append flatDefectWeight flat_defect_pos_sum
  StripFlat three_n_plus_d_flat_word_cycle_witness)

/-! ## Pillar 1a — Universal Two-Block Christoffel Cocycle Determinant Algebra -/

section Pillar1a

/-- Signed 2×2 cocycle determinant `defectZ u * cutDenZ v - defectZ v * cutDenZ u`. -/
def cocycleDet (u v : List Circuit) : ℤ :=
  defectZ u * cutDenZ v - defectZ v * cutDenZ u

/-- Strip all factors of `2` and `3` from a natural number (`0 ↦ 0`). -/
def oddCoprime3 (n : ℕ) : ℕ :=
  if h0 : n = 0 then 0
  else if h2 : 2 ∣ n then oddCoprime3 (n / 2)
  else if h3 : 3 ∣ n then oddCoprime3 (n / 3)
  else n
termination_by n
decreasing_by
  · exact Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
  · exact Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)

theorem oddCoprime3_zero : oddCoprime3 0 = 0 := by
  rw [oddCoprime3]; simp

theorem oddCoprime3_one : oddCoprime3 1 = 1 := by
  rw [oddCoprime3]; simp

theorem oddCoprime3_decomp (n : ℕ) :
    ∃ a b : ℕ, n = 2 ^ a * 3 ^ b * oddCoprime3 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [oddCoprime3]
    by_cases h0 : n = 0
    · subst h0; simp
    · simp only [h0, ↓reduceDIte]
      by_cases h2 : 2 ∣ n
      · simp only [h2, ↓reduceDIte]
        have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
        obtain ⟨a, b, hab⟩ := ih (n / 2) hlt
        refine ⟨a + 1, b, ?_⟩
        have hmul : 2 * (n / 2) = n := Nat.mul_div_cancel' h2
        calc n = 2 * (n / 2) := hmul.symm
          _ = 2 * (2 ^ a * 3 ^ b * oddCoprime3 (n / 2)) := congrArg (2 * ·) hab
          _ = 2 ^ (a + 1) * 3 ^ b * oddCoprime3 (n / 2) := by rw [pow_succ']; ring
      · simp only [h2, ↓reduceDIte]
        by_cases h3 : 3 ∣ n
        · simp only [h3, ↓reduceDIte]
          have hlt : n / 3 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
          obtain ⟨a, b, hab⟩ := ih (n / 3) hlt
          refine ⟨a, b + 1, ?_⟩
          have hmul : 3 * (n / 3) = n := Nat.mul_div_cancel' h3
          calc n = 3 * (n / 3) := hmul.symm
            _ = 3 * (2 ^ a * 3 ^ b * oddCoprime3 (n / 3)) := congrArg (3 * ·) hab
            _ = 2 ^ a * 3 ^ (b + 1) * oddCoprime3 (n / 3) := by rw [pow_succ']; ring
        · simp only [h3, ↓reduceDIte]
          exact ⟨0, 0, by simp⟩

theorem oddCoprime3_le (n : ℕ) : oddCoprime3 n ≤ n := by
  obtain ⟨a, b, hab⟩ := oddCoprime3_decomp n
  have hpos : 1 ≤ 2 ^ a * 3 ^ b := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc oddCoprime3 n = 1 * oddCoprime3 n := (Nat.one_mul _).symm
    _ ≤ 2 ^ a * 3 ^ b * oddCoprime3 n := Nat.mul_le_mul_right _ hpos
    _ = n := hab.symm

theorem oddCoprime3_pos_of_pos {n : ℕ} (hn : 0 < n) : 0 < oddCoprime3 n := by
  obtain ⟨a, b, hab⟩ := oddCoprime3_decomp n
  by_contra h0
  have hz : oddCoprime3 n = 0 := by omega
  rw [hz, Nat.mul_zero] at hab
  omega

theorem oddCoprime3_dvd_of_coprime23 {d n X Y : ℕ}
    (hc2 : Nat.Coprime d 2) (hc3 : Nat.Coprime d 3)
    (hdvd : d ∣ 2 ^ X * 3 ^ Y * n) : d ∣ oddCoprime3 n := by
  obtain ⟨a, b, hab⟩ := oddCoprime3_decomp n
  rw [hab] at hdvd
  have hre : 2 ^ X * 3 ^ Y * (2 ^ a * 3 ^ b * oddCoprime3 n) =
      (2 ^ (X + a) * 3 ^ (Y + b)) * oddCoprime3 n := by
    rw [pow_add, pow_add]; ring
  rw [hre] at hdvd
  have hcop : Nat.Coprime d (2 ^ (X + a) * 3 ^ (Y + b)) :=
    (hc2.pow_right _).mul_right (hc3.pow_right _)
  exact hcop.dvd_of_dvd_mul_left hdvd

theorem oddCoprime3_mul_two_three_pow (X Y n : ℕ) :
    oddCoprime3 (2 ^ X * 3 ^ Y * n) = oddCoprime3 n := by
  have hstep2 : ∀ m : ℕ, oddCoprime3 (2 * m) = oddCoprime3 m := by
    intro m
    by_cases hm : m = 0
    · subst hm; simp [oddCoprime3_zero]
    · rw [oddCoprime3]
      have hne : 2 * m ≠ 0 := by omega
      have h2 : 2 ∣ 2 * m := ⟨m, rfl⟩
      simp only [hne, h2, ↓reduceDIte, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hstep3 : ∀ m : ℕ, oddCoprime3 (3 * m) = oddCoprime3 m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m = 0
      · subst hm; simp [oddCoprime3_zero]
      · by_cases h2m : 2 ∣ m
        · obtain ⟨q, rfl⟩ := h2m
          have hlt : q < 2 * q := by omega
          calc oddCoprime3 (3 * (2 * q)) = oddCoprime3 (2 * (3 * q)) := by ring_nf
            _ = oddCoprime3 (3 * q) := hstep2 _
            _ = oddCoprime3 q := ih q hlt
            _ = oddCoprime3 (2 * q) := (hstep2 q).symm
        · rw [oddCoprime3]
          have hne : 3 * m ≠ 0 := by omega
          have h2nd : ¬ 2 ∣ 3 * m := by
            intro h
            have hc : Nat.Coprime 2 3 := by decide
            exact h2m (hc.dvd_of_dvd_mul_left h)
          have h3 : 3 ∣ 3 * m := ⟨m, rfl⟩
          simp only [hne, h2nd, h3, ↓reduceDIte, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  have hpow2 : ∀ k m : ℕ, oddCoprime3 (2 ^ k * m) = oddCoprime3 m := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      rw [pow_succ', mul_assoc, hstep2, ih]
  have hpow3 : ∀ k m : ℕ, oddCoprime3 (3 ^ k * m) = oddCoprime3 m := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      rw [pow_succ', mul_assoc, hstep3, ih]
  rw [mul_assoc, hpow2, hpow3]

private theorem oddCoprime3_eq_one_of_eq (n a b : ℕ) (h : n = 2 ^ a * 3 ^ b) :
    oddCoprime3 n = 1 := by
  have h' : n = 2 ^ a * 3 ^ b * 1 := by omega
  rw [h', oddCoprime3_mul_two_three_pow, oddCoprime3_one]

/-- **Universal Stern-Brocot / Christoffel tree of standard word pairs `(u, v)`**
generated from ANY two seed circuit words `u₀, v₀ : List Circuit`. -/
inductive StandardPair (u₀ v₀ : List Circuit) : List Circuit → List Circuit → Prop
  | base : StandardPair u₀ v₀ u₀ v₀
  | left {u v : List Circuit} : StandardPair u₀ v₀ u v → StandardPair u₀ v₀ u (u ++ v)
  | right {u v : List Circuit} : StandardPair u₀ v₀ u v → StandardPair u₀ v₀ (u ++ v) v

/-- A primitive Christoffel word `w = u ++ v` over seed words `{u₀, v₀}`. -/
def IsChristoffelWord (u₀ v₀ w : List Circuit) : Prop :=
  ∃ u v, StandardPair u₀ v₀ u v ∧ w = u ++ v

/-- The cocycle determinant on `defectZ` is identical to the `circuitFallSum` determinant. -/
theorem cocycleDet_eq_fallSum_det (u v : List Circuit) :
    cocycleDet u v =
      (circuitFallSum u : ℤ) * cutDenZ v - (circuitFallSum v : ℤ) * cutDenZ u := by
  unfold cocycleDet defectZ cutDenZ
  ring

theorem cocycleDet_skew (u v : List Circuit) :
    cocycleDet v u = -cocycleDet u v := by
  unfold cocycleDet; ring

theorem cocycleDet_self (u : List Circuit) :
    cocycleDet u u = 0 := by
  unfold cocycleDet; ring

/-- **Left Nielsen move scaling law:** `cocycleDet (u ++ v) v = 3^{K(v)} * cocycleDet u v`. -/
theorem cocycleDet_append_left (u v : List Circuit) :
    cocycleDet (u ++ v) v = (3 : ℤ) ^ circuitOdds v * cocycleDet u v := by
  unfold cocycleDet
  rw [defectZ_append, cutDenZ_append]
  ring

/-- **Right Nielsen move scaling law:** `cocycleDet u (u ++ v) = 2^{S(u)} * cocycleDet u v`. -/
theorem cocycleDet_append_right (u v : List Circuit) :
    cocycleDet u (u ++ v) = (2 : ℤ) ^ circuitSteps u * cocycleDet u v := by
  unfold cocycleDet
  rw [defectZ_append, cutDenZ_append]
  ring

/-- **Universal `{2, 3}`-Smooth Determinant Invariant:**
For EVERY `StandardPair u₀ v₀ u v` over ANY two seed words `u₀, v₀`,
`cocycleDet u v = 2 ^ X * 3 ^ Y * cocycleDet u₀ v₀` for some `X, Y : ℕ`. -/
theorem standardPair_det_smooth {u₀ v₀ u v : List Circuit}
    (h : StandardPair u₀ v₀ u v) :
    ∃ X Y : ℕ, cocycleDet u v = (2 : ℤ) ^ X * 3 ^ Y * cocycleDet u₀ v₀ := by
  induction h with
  | base => exact ⟨0, 0, by simp⟩
  | @left u v _ ih =>
    obtain ⟨X, Y, hdet⟩ := ih
    refine ⟨X + circuitSteps u, Y, ?_⟩
    rw [cocycleDet_append_right, hdet, pow_add]
    ring
  | @right u v _ ih =>
    obtain ⟨X, Y, hdet⟩ := ih
    refine ⟨X, Y + circuitOdds v, ?_⟩
    rw [cocycleDet_append_left, hdet, pow_add]
    ring

/-- **Mod-`D` Identity on Every Christoffel Word `w = u ++ v`:**
`defectZ u * cutDenZ (u ++ v) - defectZ (u ++ v) * cutDenZ u = 2^X * 3^Y * cocycleDet u₀ v₀`. -/
theorem standardPair_mod_D_identity {u₀ v₀ u v : List Circuit}
    (h : StandardPair u₀ v₀ u v) :
    ∃ X Y : ℕ,
      defectZ u * cutDenZ (u ++ v) - defectZ (u ++ v) * cutDenZ u =
        (2 : ℤ) ^ X * 3 ^ Y * cocycleDet u₀ v₀ :=
  standardPair_det_smooth (.left h)

/-- **Universal Exact Rotation Identity for `defectZ`:**
For ALL circuit words `a, b`,
`2^{S(b)} * defectZ (a ++ b) = 3^{K(b)} * defectZ (b ++ a) + cutDenZ (a ++ b) * defectZ b`. -/
theorem defectZ_rotate_identity (a b : List Circuit) :
    (2 : ℤ) ^ circuitSteps b * defectZ (a ++ b) =
      (3 : ℤ) ^ circuitOdds b * defectZ (b ++ a) + cutDenZ (a ++ b) * defectZ b := by
  rw [defectZ_append a b, defectZ_append b a]
  unfold cutDenZ
  rw [odds_append, steps_append, pow_add, pow_add]
  ring

private theorem cutDen_coprime_two_three {w : List Circuit}
    (hK : 0 < circuitOdds w) (hS : 0 < circuitSteps w)
    (hlt : 3 ^ circuitOdds w < 2 ^ circuitSteps w) :
    Nat.Coprime (cutDen w) 2 ∧ Nat.Coprime (cutDen w) 3 := by
  have h2even : 2 ^ circuitSteps w % 2 = 0 := by
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : circuitSteps w ≠ 0)
    rw [hs, pow_succ]; omega
  have h3odd : 3 ^ circuitOdds w % 2 = 1 := by
    clear hlt hS hK h2even
    induction (circuitOdds w) with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have h3div : 3 ^ circuitOdds w % 3 = 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : circuitOdds w ≠ 0)
    rw [hk, pow_succ]; omega
  have h2ndiv : 2 ^ circuitSteps w % 3 ≠ 0 := by
    clear hlt hS hK h2even h3odd h3div
    induction (circuitSteps w) with
    | zero => decide
    | succ s ih => rw [pow_succ]; omega
  unfold cutDen
  constructor
  · have hodd : (2 ^ circuitSteps w - 3 ^ circuitOdds w) % 2 = 1 := by omega
    rw [Nat.coprime_two_right]
    exact Nat.odd_iff.mpr hodd
  · have hmod3 : (2 ^ circuitSteps w - 3 ^ circuitOdds w) % 3 ≠ 0 := by omega
    rw [Nat.Coprime, Nat.gcd_comm]
    have hprime3 : Nat.Prime 3 := by decide
    exact (hprime3.coprime_iff_not_dvd).mpr (fun hdvd => hmod3 (Nat.mod_eq_zero_of_dvd hdvd))

private theorem standardPair_mem_subset {u₀ v₀ u v : List Circuit}
    (h : StandardPair u₀ v₀ u v) :
    (∀ c ∈ u₀, c ∈ u) ∧ (∀ c ∈ v₀, c ∈ v) ∧
    (∀ c ∈ u, c ∈ u₀ ∨ c ∈ v₀) ∧ (∀ c ∈ v, c ∈ u₀ ∨ c ∈ v₀) := by
  induction h with
  | base =>
    exact ⟨fun _ h => h, fun _ h => h, fun _ h => Or.inl h, fun _ h => Or.inr h⟩
  | left _ ih =>
    rcases ih with ⟨hu0, hv0, hu, hv⟩
    refine ⟨hu0, fun c hc => List.mem_append.mpr (Or.inr (hv0 c hc)), hu, ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact hu c h1
    · exact hv c h2
  | right _ ih =>
    rcases ih with ⟨hu0, hv0, hu, hv⟩
    refine ⟨fun c hc => List.mem_append.mpr (Or.inl (hu0 c hc)), hv0, ?_, hv⟩
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact hu c h1
    · exact hv c h2

private theorem validWord_of_standardPair {u₀ v₀ u v : List Circuit}
    (hu₀ : ValidWord u₀) (hv₀ : ValidWord v₀) (h : StandardPair u₀ v₀ u v) :
    ValidWord (u ++ v) := by
  have ⟨_, _, hu, hv⟩ := standardPair_mem_subset h
  intro c hc
  rcases List.mem_append.mp hc with h1 | h2
  · rcases hu c h1 with h' | h'
    · exact hu₀ c h'
    · exact hv₀ c h'
  · rcases hv c h2 with h' | h'
    · exact hu₀ c h'
    · exact hv₀ c h'

private theorem odds_steps_pos_of_valid_ne {w : List Circuit}
    (hv : ValidWord w) (hne : w ≠ []) :
    1 ≤ circuitOdds w ∧ 2 ≤ circuitSteps w := by
  cases w with
  | nil => exact absurd rfl hne
  | cons c rest =>
    have hc := hv c (by simp)
    change 1 ≤ c.rise + circuitOdds rest ∧ 2 ≤ (c.rise + c.fall) + circuitSteps rest
    omega

private theorem cutDen_gt_one_of_steps_ge_three {w : List Circuit}
    (hS3 : 3 ≤ circuitSteps w) (hlt : 3 ^ circuitOdds w < 2 ^ circuitSteps w) :
    1 < cutDen w := by
  have h2mod8 : 2 ^ circuitSteps w % 8 = 0 := by
    obtain ⟨s, hs⟩ : ∃ s, circuitSteps w = s + 3 := ⟨circuitSteps w - 3, by omega⟩
    rw [hs, pow_add]
    have : (2 : ℕ) ^ 3 = 8 := by decide
    rw [this]; omega
  have h3mod8 : 3 ^ circuitOdds w % 8 = 1 ∨ 3 ^ circuitOdds w % 8 = 3 := by
    clear hlt hS3 h2mod8
    induction (circuitOdds w) with
    | zero => left; decide
    | succ k ih =>
      rw [pow_succ]
      rcases ih with h | h
      · right; omega
      · left; omega
  unfold cutDen
  omega

/-- **Universal Divisibility Theorem for Christoffel Words, Rotations, and Periodic Powers:**
Let `w = u ++ v = a ++ b` be ANY Christoffel word over `{u₀, v₀}` with `0 < K(w)`, `0 < S(w)`,
and `3^{K(w)} < 2^{S(w)}`.
1. For ANY divisor `d ∣ cutDen w` such that `(d : ℤ) ∣ defectZ (b ++ a)`, we have
   `d ∣ oddCoprime3 (cocycleDet u₀ v₀).natAbs`.
2. In particular, if `wordPow (b ++ a) r` (`r ≥ 1`) carries a closed path `CircuitPath x (wordPow (b ++ a) r) x`
   (with `ValidWord u₀`, `ValidWord v₀`, `u₀ ≠ []`, `v₀ ≠ []`), then
   `cutDen (a ++ b) ∣ oddCoprime3 (cocycleDet u₀ v₀).natAbs` AND there exists `y` with
   `CircuitPath y (b ++ a) y`! -/
theorem standardPair_gcd_divides_det {u₀ v₀ u v a b : List Circuit}
    (h : StandardPair u₀ v₀ u v) (heq : u ++ v = a ++ b)
    (hK : 0 < circuitOdds (a ++ b)) (hS : 0 < circuitSteps (a ++ b))
    (hlt : 3 ^ circuitOdds (a ++ b) < 2 ^ circuitSteps (a ++ b)) :
    (∀ d : ℕ, d ∣ cutDen (a ++ b) → (d : ℤ) ∣ defectZ (b ++ a) →
      d ∣ oddCoprime3 (cocycleDet u₀ v₀).natAbs) := by
  intro d hdD hd_defba
  obtain ⟨hcop2, hcop3⟩ := cutDen_coprime_two_three hK hS hlt
  have hd2 : Nat.Coprime d 2 := hcop2.coprime_dvd_left hdD
  have hd3 : Nat.Coprime d 3 := hcop3.coprime_dvd_left hdD
  have hD_cast : (cutDen (a ++ b) : ℤ) = cutDenZ (a ++ b) := by
    unfold cutDen cutDenZ
    rw [Nat.cast_sub hlt.le]; push_cast; rfl
  have hdDZ : (d : ℤ) ∣ cutDenZ (a ++ b) := by
    rw [← hD_cast]
    exact Int.ofNat_dvd.mpr hdD
  -- Transfer divisibility from defectZ (b ++ a) to defectZ (a ++ b) via defectZ_rotate_identity
  have hrot := defectZ_rotate_identity a b
  have hd_2Sb_defab : (d : ℤ) ∣ (2 : ℤ) ^ circuitSteps b * defectZ (a ++ b) := by
    rw [hrot]
    exact dvd_add (dvd_mul_of_dvd_right hd_defba _) (dvd_mul_of_dvd_left hdDZ _)
  have hd_defab : (d : ℤ) ∣ defectZ (a ++ b) := by
    have hcop_nat : Nat.Coprime d (2 ^ circuitSteps b) := hd2.pow_right _
    have hcop_int : IsCoprime (d : ℤ) ((2 : ℤ) ^ circuitSteps b) := by
      exact_mod_cast hcop_nat.isCoprime
    exact hcop_int.dvd_of_dvd_mul_left hd_2Sb_defab
  -- Apply standardPair_mod_D_identity to (u, v)
  obtain ⟨X, Y, hmod⟩ := standardPair_mod_D_identity h
  rw [heq] at hmod
  have hd_det : (d : ℤ) ∣ (2 : ℤ) ^ X * 3 ^ Y * cocycleDet u₀ v₀ := by
    rw [← hmod]
    exact dvd_sub (dvd_mul_of_dvd_right hdDZ _) (dvd_mul_of_dvd_left hd_defab _)
  have hd_nat : d ∣ 2 ^ X * 3 ^ Y * (cocycleDet u₀ v₀).natAbs := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hd_det
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  exact oddCoprime3_dvd_of_coprime23 hd2 hd3 hd_nat

/-- Periodic-power descent for ANY valid nonempty word `w`:
a closed path on `wordPow w r` (`r ≥ 1`) descends to a closed path on the primitive word `w`
with `cutDen w ∣ circuitFallSum w` and `(cutDen w : ℤ) ∣ defectZ w`. -/
theorem power_cycle_descends {w : List Circuit} {r x : ℕ} (hr : 1 ≤ r)
    (hv : ValidWord w) (hne : w ≠ []) (hp : CircuitPath x (wordPow w r) x) :
    3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
      (cutDen w : ℤ) ∣ defectZ w ∧
      ∃ y, CircuitPath y w y := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hne_pow : wordPow w (r' + 1) ≠ [] := by
    intro hnil
    change w ++ wordPow w r' = [] at hnil
    exact hne (List.append_eq_nil_iff.mp hnil).1
  have hlt_pow := closed_path_sign hp hne_pow
  rw [odds_wordPow, steps_wordPow] at hlt_pow
  have hlt : 3 ^ circuitOdds w < 2 ^ circuitSteps w := by
    by_contra hge
    push Not at hge
    have : (2 ^ circuitSteps w) ^ (r' + 1) ≤ (3 ^ circuitOdds w) ^ (r' + 1) :=
      Nat.pow_le_pow_left hge (r' + 1)
    rw [← pow_mul, ← pow_mul] at this
    omega
  have hF_eq := circuit_cycle_fallSum_eq hp
  have hdvd_pow : cutDen (wordPow w (r' + 1)) ∣ circuitFallSum (wordPow w (r' + 1)) := by
    have hcast : (cutDen (wordPow w (r' + 1)) : ℤ) =
        (2 : ℤ) ^ circuitSteps (wordPow w (r' + 1)) - 3 ^ circuitOdds (wordPow w (r' + 1)) := by
      unfold cutDen
      rw [Nat.cast_sub (closed_path_sign hp hne_pow).le]; push_cast; rfl
    rw [← hcast] at hF_eq
    have hnat : cutDen (wordPow w (r' + 1)) * (x + 1) = circuitFallSum (wordPow w (r' + 1)) := by
      exact_mod_cast hF_eq
    exact ⟨x + 1, hnat.symm⟩
  have hFpow := fallSum_wordPow w (r' + 1)
  have hgid := geomSum_identity (circuitSteps w) (circuitOdds w) (r' + 1)
  have hgpos := geomSum_pos (circuitSteps w) (circuitOdds w) r'
  have hDpow_eq : cutDen (wordPow w (r' + 1)) =
      geomSum (circuitSteps w) (circuitOdds w) (r' + 1) * cutDen w := by
    unfold cutDen
    rw [odds_wordPow, steps_wordPow]
    have hZ : ((2 ^ (circuitSteps w * (r' + 1)) - 3 ^ (circuitOdds w * (r' + 1)) : ℕ) : ℤ) =
        ((geomSum (circuitSteps w) (circuitOdds w) (r' + 1) *
          (2 ^ circuitSteps w - 3 ^ circuitOdds w) : ℕ) : ℤ) := by
      rw [Nat.cast_sub hlt_pow.le, Nat.cast_mul, Nat.cast_sub hlt.le]
      push_cast; linarith
    exact_mod_cast hZ
  rw [hDpow_eq, hFpow] at hdvd_pow
  have hdvd_F : cutDen w ∣ circuitFallSum w := by
    obtain ⟨q, hq⟩ := hdvd_pow
    refine ⟨q, ?_⟩
    have : geomSum (circuitSteps w) (circuitOdds w) (r' + 1) * circuitFallSum w =
        geomSum (circuitSteps w) (circuitOdds w) (r' + 1) * (cutDen w * q) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hgpos this
  obtain ⟨y, hpy⟩ := (circuit_cycle_iff_cut_dvd hv hne hlt).mpr hdvd_F
  have hdef := cycle_defect hpy hne
  exact ⟨hlt, ⟨(y : ℤ) - 1, hdef.symm⟩, ⟨y, hpy⟩⟩

private theorem coprime_sub_right' {a b : ℕ} (h : a ≤ b) (hc : Nat.Coprime a b) :
    Nat.Coprime a (b - a) := by
  rw [Nat.Coprime]
  have hd1 : Nat.gcd a (b - a) ∣ a := Nat.gcd_dvd_left _ _
  have hd2 : Nat.gcd a (b - a) ∣ b - a := Nat.gcd_dvd_right _ _
  have hdb : Nat.gcd a (b - a) ∣ b := by
    have := dvd_add hd2 hd1
    rwa [Nat.sub_add_cancel h] at this
  exact Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd hd1 hdb)

private theorem stern_brocot_bezout' :
    ∀ n a b : ℕ, a + b = n → 1 ≤ a → 1 ≤ b → Nat.Coprime a b →
      ∃ a1 b1 a2 b2 : ℕ, a1 + a2 = a ∧ b1 + b2 = b ∧ a1 * b2 = b1 * a2 + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hsum ha hb hcop
    rcases lt_trichotomy a b with hlt | heq | hgt
    · have hcop' : Nat.Coprime a (b - a) := coprime_sub_right' hlt.le hcop
      obtain ⟨a1, b1, a2, b2, h1, h2, hdet⟩ :=
        ih (a + (b - a)) (by omega) a (b - a) rfl ha (by omega) hcop'
      refine ⟨a1, a1 + b1, a2, a2 + b2, h1, by omega, ?_⟩
      calc a1 * (a2 + b2) = a1 * a2 + a1 * b2 := by ring
        _ = a1 * a2 + (b1 * a2 + 1) := by rw [hdet]
        _ = (a1 + b1) * a2 + 1 := by ring
    · subst heq
      have ha1 : a = 1 := by simpa using hcop
      subst ha1
      exact ⟨1, 0, 0, 1, rfl, rfl, rfl⟩
    · have hcop' : Nat.Coprime (a - b) b := (coprime_sub_right' hgt.le hcop.symm).symm
      obtain ⟨a1, b1, a2, b2, h1, h2, hdet⟩ :=
        ih ((a - b) + b) (by omega) (a - b) b rfl (by omega) hb hcop'
      refine ⟨a1 + b1, b1, a2 + b2, b2, by omega, h2, ?_⟩
      calc (a1 + b1) * b2 = a1 * b2 + b1 * b2 := by ring
        _ = (b1 * a2 + 1) + b1 * b2 := by rw [hdet]
        _ = b1 * (a2 + b2) + 1 := by ring

private theorem standardPair_of_unimodular (u₀ v₀ : List Circuit) :
    ∀ n a1 b1 a2 b2 : ℕ, a1 + b1 + a2 + b2 = n → a1 * b2 = b1 * a2 + 1 →
      ∃ u v, StandardPair u₀ v₀ u v ∧
        circuitOdds u = a1 * circuitOdds u₀ + b1 * circuitOdds v₀ ∧
        circuitSteps u = a1 * circuitSteps u₀ + b1 * circuitSteps v₀ ∧
        u.length = a1 * u₀.length + b1 * v₀.length ∧
        circuitOdds v = a2 * circuitOdds u₀ + b2 * circuitOdds v₀ ∧
        circuitSteps v = a2 * circuitSteps u₀ + b2 * circuitSteps v₀ ∧
        v.length = a2 * u₀.length + b2 * v₀.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a1 b1 a2 b2 hsum hdet
    by_cases hbase : a2 = 0 ∧ b1 = 0
    · obtain ⟨rfl, rfl⟩ := hbase
      have h1 : a1 = 1 ∧ b2 = 1 := by
        have hm : a1 * b2 = 1 := by omega
        rcases a1 with _ | _ | a1' <;> rcases b2 with _ | _ | b2' <;> simp at hm
        exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨u₀, v₀, .base, by simp, by simp, by simp, by simp, by simp, by simp⟩
    · by_cases hle : a1 ≤ a2 ∧ b1 ≤ b2
      · obtain ⟨ha, hb⟩ := hle
        have hpos1 : 1 ≤ a1 + b1 := by
          by_contra h0
          have : a1 = 0 := by omega
          subst this; simp at hdet
        have hdet' : a1 * (b2 - b1) = b1 * (a2 - a1) + 1 := by
          have h1 : a1 * (b2 - b1) + a1 * b1 = a1 * b2 := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hb]
          have h2 : b1 * (a2 - a1) + b1 * a1 = b1 * a2 := by
            rw [← Nat.mul_add, Nat.sub_add_cancel ha]
          have hcomm : a1 * b1 = b1 * a1 := Nat.mul_comm a1 b1
          omega
        obtain ⟨u, v, huv, huK, huS, huL, hvK, hvS, hvL⟩ :=
          ih (a1 + b1 + (a2 - a1) + (b2 - b1)) (by omega) a1 b1 (a2 - a1) (b2 - b1) rfl hdet'
        have ha' : a1 + (a2 - a1) = a2 := Nat.add_sub_cancel' ha
        have hb' : b1 + (b2 - b1) = b2 := Nat.add_sub_cancel' hb
        refine ⟨u, u ++ v, .left huv, huK, huS, huL, ?_, ?_, ?_⟩
        · rw [odds_append, huK, hvK]
          calc a1 * circuitOdds u₀ + b1 * circuitOdds v₀ + ((a2 - a1) * circuitOdds u₀ + (b2 - b1) * circuitOdds v₀)
              = (a1 + (a2 - a1)) * circuitOdds u₀ + (b1 + (b2 - b1)) * circuitOdds v₀ := by ring
            _ = a2 * circuitOdds u₀ + b2 * circuitOdds v₀ := by rw [ha', hb']
        · rw [steps_append, huS, hvS]
          calc a1 * circuitSteps u₀ + b1 * circuitSteps v₀ + ((a2 - a1) * circuitSteps u₀ + (b2 - b1) * circuitSteps v₀)
              = (a1 + (a2 - a1)) * circuitSteps u₀ + (b1 + (b2 - b1)) * circuitSteps v₀ := by ring
            _ = a2 * circuitSteps u₀ + b2 * circuitSteps v₀ := by rw [ha', hb']
        · rw [List.length_append, huL, hvL]
          calc a1 * u₀.length + b1 * v₀.length + ((a2 - a1) * u₀.length + (b2 - b1) * v₀.length)
              = (a1 + (a2 - a1)) * u₀.length + (b1 + (b2 - b1)) * v₀.length := by ring
            _ = a2 * u₀.length + b2 * v₀.length := by rw [ha', hb']
      · have hge : a2 ≤ a1 ∧ b2 ≤ b1 := by
          by_contra hnot
          rcases le_or_gt a1 a2 with ha | ha
          · have hb : b2 < b1 := by omega
            have : a1 * b2 ≤ a2 * b1 := Nat.mul_le_mul ha hb.le
            rw [Nat.mul_comm a2 b1] at this
            omega
          · rcases le_or_gt b2 b1 with hb | hb
            · exact hnot ⟨ha.le, hb⟩
            · have h1 : a2 + 1 ≤ a1 := ha
              have h2 : b1 + 1 ≤ b2 := hb
              have hmul : (a2 + 1) * (b1 + 1) ≤ a1 * b2 := Nat.mul_le_mul h1 h2
              have hexp : (a2 + 1) * (b1 + 1) = b1 * a2 + a2 + b1 + 1 := by ring
              exact hbase ⟨by omega, by omega⟩
        obtain ⟨ha, hb⟩ := hge
        have hpos2 : 1 ≤ a2 + b2 := by
          by_contra h0
          have : b2 = 0 := by omega
          subst this; simp at hdet
        have hdet' : (a1 - a2) * b2 = (b1 - b2) * a2 + 1 := by
          have h1 : (a1 - a2) * b2 + a2 * b2 = a1 * b2 := by
            rw [← Nat.add_mul, Nat.sub_add_cancel ha]
          have h2 : (b1 - b2) * a2 + b2 * a2 = b1 * a2 := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hb]
          have hcomm : a2 * b2 = b2 * a2 := Nat.mul_comm a2 b2
          omega
        obtain ⟨u, v, huv, huK, huS, huL, hvK, hvS, hvL⟩ :=
          ih ((a1 - a2) + (b1 - b2) + a2 + b2) (by omega) (a1 - a2) (b1 - b2) a2 b2 rfl hdet'
        have ha' : (a1 - a2) + a2 = a1 := Nat.sub_add_cancel ha
        have hb' : (b1 - b2) + b2 = b1 := Nat.sub_add_cancel hb
        refine ⟨u ++ v, v, .right huv, ?_, ?_, ?_, hvK, hvS, hvL⟩
        · rw [odds_append, huK, hvK]
          calc (a1 - a2) * circuitOdds u₀ + (b1 - b2) * circuitOdds v₀ + (a2 * circuitOdds u₀ + b2 * circuitOdds v₀)
              = ((a1 - a2) + a2) * circuitOdds u₀ + ((b1 - b2) + b2) * circuitOdds v₀ := by ring
            _ = a1 * circuitOdds u₀ + b1 * circuitOdds v₀ := by rw [ha', hb']
        · rw [steps_append, huS, hvS]
          calc (a1 - a2) * circuitSteps u₀ + (b1 - b2) * circuitSteps v₀ + (a2 * circuitSteps u₀ + b2 * circuitSteps v₀)
              = ((a1 - a2) + a2) * circuitSteps u₀ + ((b1 - b2) + b2) * circuitSteps v₀ := by ring
            _ = a1 * circuitSteps u₀ + b1 * circuitSteps v₀ := by rw [ha', hb']
        · rw [List.length_append, huL, hvL]
          calc (a1 - a2) * u₀.length + (b1 - b2) * v₀.length + (a2 * u₀.length + b2 * v₀.length)
              = ((a1 - a2) + a2) * u₀.length + ((b1 - b2) + b2) * v₀.length := by ring
            _ = a1 * u₀.length + b1 * v₀.length := by rw [ha', hb']

/-- **Universal Existence of Christoffel Words at Every Coprime `(a, b)`:**
For ANY seed words `u₀, v₀` and ANY coprime counts `(a, b)` (`1 ≤ a, 1 ≤ b`),
there exists a primitive Christoffel word `w` over `{u₀, v₀}` with exact odds, steps,
and length equal to `a` copies of `u₀` plus `b` copies of `v₀`. -/
theorem christoffel_exists_all_coprime (u₀ v₀ : List Circuit) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) :
    ∃ w, IsChristoffelWord u₀ v₀ w ∧
      circuitOdds w = a * circuitOdds u₀ + b * circuitOdds v₀ ∧
      circuitSteps w = a * circuitSteps u₀ + b * circuitSteps v₀ ∧
      w.length = a * u₀.length + b * v₀.length := by
  obtain ⟨a1, b1, a2, b2, h1, h2, hdet⟩ := stern_brocot_bezout' (a + b) a b rfl ha hb hcop
  obtain ⟨u, v, huv, huK, huS, huL, hvK, hvS, hvL⟩ :=
    standardPair_of_unimodular u₀ v₀ (a1 + b1 + a2 + b2) a1 b1 a2 b2 rfl hdet
  refine ⟨u ++ v, ⟨u, v, huv, rfl⟩, ?_, ?_, ?_⟩
  · rw [odds_append, huK, hvK, ← h1, ← h2]; ring
  · rw [steps_append, huS, hvS, ← h1, ← h2]; ring
  · rw [List.length_append, huL, hvL, ← h1, ← h2]; ring

end Pillar1a

/-! ## Pillar 1b — Fixed-Point Uniqueness, All-`K` Smooth & Bounded-Det Exclusions -/

section Pillar1b

theorem cocycleDet_one_one_singleton (c : Circuit) :
    cocycleDet [⟨1, 1⟩] [c] = -defectZ [c] := by
  unfold cocycleDet
  have hd : defectZ [⟨1, 1⟩] = 0 := by decide
  have hD : cutDenZ [⟨1, 1⟩] = 1 := by decide
  rw [hd, hD]; ring

private theorem two_adic_cancel_odd {k₁ k₂ : ℕ} {m₁ m₂ : ℤ}
    (h1 : m₁ % 2 = 1) (h2 : m₂ % 2 = 1)
    (heq : (2 : ℤ) ^ k₁ * m₁ = (2 : ℤ) ^ k₂ * m₂) : k₁ = k₂ := by
  wlog hle : k₁ ≤ k₂ generalizing k₁ k₂ m₁ m₂
  · exact (this h2 h1 heq.symm (by omega)).symm
  by_contra hne
  have hlt : k₁ < k₂ := lt_of_le_of_ne hle hne
  obtain ⟨d, hd⟩ : ∃ d, k₂ = k₁ + (d + 1) := ⟨k₂ - k₁ - 1, by omega⟩
  rw [hd, pow_add, mul_assoc] at heq
  have hpos : ((2 : ℤ) ^ k₁) ≠ 0 := by positivity
  have hc := mul_left_cancel₀ hpos heq
  have heven : m₁ = 2 * ((2 : ℤ) ^ d * m₂) := by rw [hc, pow_succ]; ring
  omega

private theorem odd_sub_pow2 {l : ℕ} (hl : 1 ≤ l) : ((2 : ℤ) ^ l - 1) % 2 = 1 := by
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  rw [pow_succ]; omega

private theorem odd_cutDenZ_singleton {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ((2 : ℤ) ^ (k + l) - (3 : ℤ) ^ k) % 2 = 1 := by
  have h2 : ((2 : ℤ) ^ (k + l)) % 2 = 0 := by
    obtain ⟨s, hs⟩ : ∃ s, k + l = s + 1 := ⟨k + l - 1, by omega⟩
    rw [hs, pow_succ]; omega
  have h3 : ((3 : ℤ) ^ k) % 2 = 1 := by
    clear hk hl h2
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  omega

/-- **Complete Equal-Fixed-Point Classification (Zero Off-Diagonal Collisions!):**
For ALL valid circuits `c₁, c₂` (`1 ≤ rise`, `1 ≤ fall`),
`cocycleDet [c₁] [c₂] = 0 ↔ c₁ = c₂`.
In particular, EVERY valid circuit `(k, l)` has a strictly unique rational fixed point! -/
theorem cocycleDet_zero_iff {c₁ c₂ : Circuit}
    (h1 : 1 ≤ c₁.rise ∧ 1 ≤ c₁.fall) (h2 : 1 ≤ c₂.rise ∧ 1 ≤ c₂.fall) :
    cocycleDet [c₁] [c₂] = 0 ↔ c₁ = c₂ := by
  constructor
  · intro hdet
    rw [cocycleDet_eq_fallSum_det] at hdet
    rcases c₁ with ⟨k₁, l₁⟩
    rcases c₂ with ⟨k₂, l₂⟩
    simp only at h1 h2
    simp only [fallSum_singleton, cutDenZ, steps_singleton, odds_singleton] at hdet
    have h1l : 1 ≤ 2 ^ l₁ := Nat.one_le_two_pow
    have h2l : 1 ≤ 2 ^ l₂ := Nat.one_le_two_pow
    push_cast [Nat.cast_sub h1l, Nat.cast_sub h2l] at hdet
    have heq : (2 : ℤ) ^ k₁ * (((2 : ℤ) ^ l₁ - 1) * ((2 : ℤ) ^ (k₂ + l₂) - 3 ^ k₂)) =
        (2 : ℤ) ^ k₂ * (((2 : ℤ) ^ l₂ - 1) * ((2 : ℤ) ^ (k₁ + l₁) - 3 ^ k₁)) := by
      linarith
    have hodd1 : (((2 : ℤ) ^ l₁ - 1) * ((2 : ℤ) ^ (k₂ + l₂) - 3 ^ k₂)) % 2 = 1 := by
      rw [Int.mul_emod, odd_sub_pow2 h1.2, odd_cutDenZ_singleton h2.1 h2.2]; decide
    have hodd2 : (((2 : ℤ) ^ l₂ - 1) * ((2 : ℤ) ^ (k₁ + l₁) - 3 ^ k₁)) % 2 = 1 := by
      rw [Int.mul_emod, odd_sub_pow2 h2.2, odd_cutDenZ_singleton h1.1 h1.2]; decide
    have hk : k₁ = k₂ := two_adic_cancel_odd hodd1 hodd2 heq
    subst hk
    have hpos : ((2 : ℤ) ^ k₁) ≠ 0 := by positivity
    have hc := mul_left_cancel₀ hpos heq
    have hfac : ((2 : ℤ) ^ k₁ - 3 ^ k₁) * ((2 : ℤ) ^ l₁ - 2 ^ l₂) = 0 := by
      have hpow1 : (2 : ℤ) ^ (k₁ + l₁) = (2 : ℤ) ^ k₁ * 2 ^ l₁ := pow_add 2 k₁ l₁
      have hpow2 : (2 : ℤ) ^ (k₁ + l₂) = (2 : ℤ) ^ k₁ * 2 ^ l₂ := pow_add 2 k₁ l₂
      rw [hpow1, hpow2] at hc
      linarith
    have h23 : (2 : ℤ) ^ k₁ < (3 : ℤ) ^ k₁ := by
      exact_mod_cast Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega : k₁ ≠ 0)
    have hl_pow : (2 : ℤ) ^ l₁ = (2 : ℤ) ^ l₂ := by
      rcases mul_eq_zero.mp hfac with hbad | hl0
      · linarith
      · linarith
    have hl_nat : 2 ^ l₁ = 2 ^ l₂ := by exact_mod_cast hl_pow
    have hl : l₁ = l₂ := Nat.pow_right_injective (by decide : 2 ≤ 2) hl_nat
    subst hl; rfl
  · rintro rfl; exact cocycleDet_self _

/-- Specialization to `(1, 1)`: `cocycleDet [⟨1, 1⟩] [c] = 0 ↔ c = ⟨1, 1⟩` for valid `c`. -/
theorem cocycleDet_one_one_zero_iff {c : Circuit} (hc : 1 ≤ c.rise ∧ 1 ≤ c.fall) :
    cocycleDet [⟨1, 1⟩] [c] = 0 ↔ c = ⟨1, 1⟩ :=
  (cocycleDet_zero_iff ⟨by decide, by decide⟩ hc).trans eq_comm

/-- **Flagship All-`K`, Zero-Floor, Zero-Baker Smooth-Pair Exclusion:**
For ANY two nonempty valid words `u₀, v₀` with `oddCoprime3 (cocycleDet u₀ v₀).natAbs = 1`,
NO positive Collatz cycle exists on ANY Christoffel word, cyclic rotation, or periodic
power `wordPow (b ++ a) r` (`r ≥ 1`) over `{u₀, v₀}` — for ALL `K` to `∞`! -/
theorem christoffel_smooth_pair_no_cycle {u₀ v₀ a b : List Circuit} {r x : ℕ}
    (hu₀ : ValidWord u₀) (hv₀ : ValidWord v₀) (hne_u : u₀ ≠ []) (hne_v : v₀ ≠ [])
    (hsmooth : oddCoprime3 (cocycleDet u₀ v₀).natAbs = 1)
    (hr : 1 ≤ r) (hw : IsChristoffelWord u₀ v₀ (a ++ b))
    (hp : CircuitPath x (wordPow (b ++ a) r) x) : False := by
  obtain ⟨u, v, huv, heq⟩ := hw
  have hvalid_ab : ValidWord (a ++ b) := heq ▸ validWord_of_standardPair hu₀ hv₀ huv
  have hvalid_ba : ValidWord (b ++ a) := by
    intro c hc; exact hvalid_ab c (by simp only [List.mem_append] at hc ⊢; exact hc.symm)
  have hmem := standardPair_mem_subset huv
  have hne_u' : u ≠ [] := by
    cases hu_eq : u₀ with
    | nil => exact absurd hu_eq hne_u
    | cons c _ =>
      intro hnil
      have hc : c ∈ u := hmem.1 c (by rw [hu_eq]; simp)
      rw [hnil] at hc; simp at hc
  have hne_v' : v ≠ [] := by
    cases hv_eq : v₀ with
    | nil => exact absurd hv_eq hne_v
    | cons c _ =>
      intro hnil
      have hc : c ∈ v := hmem.2.1 c (by rw [hv_eq]; simp)
      rw [hnil] at hc; simp at hc
  have hvalid_u : ValidWord u := fun c hc => hvalid_ab c (by rw [heq]; exact List.mem_append.mpr (Or.inl hc))
  have hvalid_v : ValidWord v := fun c hc => hvalid_ab c (by rw [heq]; exact List.mem_append.mpr (Or.inr hc))
  have ⟨hKu, hSu⟩ := odds_steps_pos_of_valid_ne hvalid_u hne_u'
  have ⟨hKv, hSv⟩ := odds_steps_pos_of_valid_ne hvalid_v hne_v'
  have hK_ab : 2 ≤ circuitOdds (a ++ b) := by rw [heq, odds_append]; omega
  have hS_ab : 4 ≤ circuitSteps (a ++ b) := by rw [heq, steps_append]; omega
  have hne_ba : b ++ a ≠ [] := by
    intro hnil
    have : circuitOdds (b ++ a) = 0 := by rw [hnil]; rfl
    rw [circuitOdds_rotate] at this; omega
  obtain ⟨hlt_ba, hdvd_ba, -⟩ := power_cycle_descends hr hvalid_ba hne_ba hp
  have hlt_ab : 3 ^ circuitOdds (a ++ b) < 2 ^ circuitSteps (a ++ b) := by
    rwa [circuitOdds_rotate, circuitSteps_rotate] at hlt_ba
  rw [cutDen_rotate a b] at hdvd_ba
  have hdvd_one := standardPair_gcd_divides_det huv heq.symm (by omega) (by omega) hlt_ab
    (cutDen (a ++ b)) (dvd_refl _) hdvd_ba
  rw [hsmooth] at hdvd_one
  have hD_gt1 := cutDen_gt_one_of_steps_ge_three (by omega) hlt_ab
  have hle1 : cutDen (a ++ b) ≤ 1 := Nat.le_of_dvd (by decide) hdvd_one
  omega

/-- **Four Infinite All-`k` / All-`l` Zero-Floor, Zero-Baker Smooth Circuit Families:**
1. `{(k, 1), (k+1, 1)}` (`det = -2^k 3^k`) for ALL `k ≥ 1`;
2. `{(k, 2), (k+1, 2)}` (`det = -2^k 3^{k+1}`) for ALL `k ≥ 1` (including the mixed-sign
   straddling pair `{(3, 2), (4, 2)}`!);
3. `{(1, l), (1, l+1)}` (`det = 2^{l+1}`) for ALL `l ≥ 1`;
4. `{(1, l), (1, l+2)}` (`det = 3 * 2^{l+1}`) for ALL `l ≥ 1`. -/
theorem christoffel_smooth_singleton_families_no_cycle :
    (∀ k ≥ 1, ∀ (a b : List Circuit) (r x : ℕ), 1 ≤ r →
      IsChristoffelWord [⟨k, 1⟩] [⟨k + 1, 1⟩] (a ++ b) →
      CircuitPath x (wordPow (b ++ a) r) x → False) ∧
    (∀ k ≥ 1, ∀ (a b : List Circuit) (r x : ℕ), 1 ≤ r →
      IsChristoffelWord [⟨k, 2⟩] [⟨k + 1, 2⟩] (a ++ b) →
      CircuitPath x (wordPow (b ++ a) r) x → False) ∧
    (∀ l ≥ 1, ∀ (a b : List Circuit) (r x : ℕ), 1 ≤ r →
      IsChristoffelWord [⟨1, l⟩] [⟨1, l + 1⟩] (a ++ b) →
      CircuitPath x (wordPow (b ++ a) r) x → False) ∧
    (∀ l ≥ 1, ∀ (a b : List Circuit) (r x : ℕ), 1 ≤ r →
      IsChristoffelWord [⟨1, l⟩] [⟨1, l + 2⟩] (a ++ b) →
      CircuitPath x (wordPow (b ++ a) r) x → False) := by
  have hvalid1 : ∀ k l : ℕ, 1 ≤ k → 1 ≤ l → ValidWord ([⟨k, l⟩] : List Circuit) := by
    intro k l hk hl c hc; simp at hc; subst hc; exact ⟨hk, hl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk a b r x hr hw hp
    have hdet : cocycleDet [⟨k, 1⟩] [⟨k + 1, 1⟩] = -((2 : ℤ) ^ k * 3 ^ k) := by
      rw [cocycleDet_eq_fallSum_det]
      simp only [fallSum_singleton, cutDenZ, steps_singleton, odds_singleton]
      have h1 : (2 : ℕ) ^ 1 - 1 = 1 := by decide
      rw [h1]; push_cast
      rw [show k + 1 + 1 = k + 2 by omega, pow_add, pow_add, pow_succ]
      ring
    have hsm : oddCoprime3 (cocycleDet [⟨k, 1⟩] [⟨k + 1, 1⟩]).natAbs = 1 := by
      rw [hdet, Int.natAbs_neg]
      have hna : ((2 : ℤ) ^ k * 3 ^ k).natAbs = 2 ^ k * 3 ^ k * 1 := by
        simp [Int.natAbs_mul, Int.natAbs_pow]
      rw [hna, oddCoprime3_mul_two_three_pow, oddCoprime3_one]
    exact christoffel_smooth_pair_no_cycle (hvalid1 k 1 hk (by decide))
      (hvalid1 (k + 1) 1 (by omega) (by decide)) (by simp) (by simp) hsm hr hw hp
  · intro k hk a b r x hr hw hp
    have hdet : cocycleDet [⟨k, 2⟩] [⟨k + 1, 2⟩] = -((2 : ℤ) ^ k * 3 ^ (k + 1)) := by
      rw [cocycleDet_eq_fallSum_det]
      simp only [fallSum_singleton, cutDenZ, steps_singleton, odds_singleton]
      have h2 : (2 : ℕ) ^ 2 - 1 = 3 := by decide
      rw [h2]; push_cast
      rw [show k + 1 + 2 = k + 3 by omega, pow_add, pow_add, pow_succ]
      ring
    have hsm : oddCoprime3 (cocycleDet [⟨k, 2⟩] [⟨k + 1, 2⟩]).natAbs = 1 := by
      rw [hdet, Int.natAbs_neg]
      have hna : ((2 : ℤ) ^ k * 3 ^ (k + 1)).natAbs = 2 ^ k * 3 ^ (k + 1) * 1 := by
        simp [Int.natAbs_mul, Int.natAbs_pow]
      rw [hna, oddCoprime3_mul_two_three_pow, oddCoprime3_one]
    exact christoffel_smooth_pair_no_cycle (hvalid1 k 2 hk (by decide))
      (hvalid1 (k + 1) 2 (by omega) (by decide)) (by simp) (by simp) hsm hr hw hp
  · intro l hl a b r x hr hw hp
    have hdet : cocycleDet [⟨1, l⟩] [⟨1, l + 1⟩] = (2 : ℤ) ^ (l + 1) := by
      rw [cocycleDet_eq_fallSum_det]
      simp only [fallSum_singleton, cutDenZ, steps_singleton, odds_singleton]
      have h1 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ (l + 1) := Nat.one_le_two_pow
      push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
      rw [show 1 + (l + 1) = l + 2 by omega, show 1 + l = l + 1 by omega, pow_add, pow_succ]
      ring
    have hsm : oddCoprime3 (cocycleDet [⟨1, l⟩] [⟨1, l + 1⟩]).natAbs = 1 := by
      rw [hdet]
      have hna : ((2 : ℤ) ^ (l + 1)).natAbs = 2 ^ (l + 1) * 3 ^ 0 * 1 := by
        simp [Int.natAbs_pow]
      rw [hna, oddCoprime3_mul_two_three_pow, oddCoprime3_one]
    exact christoffel_smooth_pair_no_cycle (hvalid1 1 l (by decide) hl)
      (hvalid1 1 (l + 1) (by decide) (by omega)) (by simp) (by simp) hsm hr hw hp
  · intro l hl a b r x hr hw hp
    have hdet : cocycleDet [⟨1, l⟩] [⟨1, l + 2⟩] = (2 : ℤ) ^ (l + 1) * 3 ^ 1 := by
      rw [cocycleDet_eq_fallSum_det]
      simp only [fallSum_singleton, cutDenZ, steps_singleton, odds_singleton]
      have h1 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ (l + 2) := Nat.one_le_two_pow
      push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
      rw [show 1 + (l + 2) = l + 3 by omega, show 1 + l = l + 1 by omega, pow_add, pow_add]
      ring
    have hsm : oddCoprime3 (cocycleDet [⟨1, l⟩] [⟨1, l + 2⟩]).natAbs = 1 := by
      rw [hdet]
      have hna : ((2 : ℤ) ^ (l + 1) * 3 ^ 1).natAbs = 2 ^ (l + 1) * 3 ^ 1 * 1 := by
        simp [Int.natAbs_mul, Int.natAbs_pow]
      rw [hna, oddCoprime3_mul_two_three_pow, oddCoprime3_one]
    exact christoffel_smooth_pair_no_cycle (hvalid1 1 l (by decide) hl)
      (hvalid1 1 (l + 2) (by decide) (by omega)) (by simp) (by simp) hsm hr hw hp

/-- **Explicit Smooth-Pair All-`K` Zero-Floor, Zero-Baker Exclusions:**
Explicit instantiations covering ALL 7 `{2,3}`-smooth `(1,1)`-pairs in `[1..8]^2`
(`{(1,1),(2,1)}`, `{(1,1),(1,2)}`, `{(1,1),(1,3)}`, `{(1,1),(2,2)}`, `{(1,1),(2,3)}`,
`{(1,1),(3,3)}`, `{(1,1),(4,3)}`) plus 5 non-`(1,1)` smooth pairs including the mixed-sign
straddling pair `{(3,2),(4,2)}` (`det = -648`), `{(1,2),(2,3)}` (`det = -2`),
`{(1,2),(3,4)}` (`det = 6`), `{(1,3),(2,5)}` (`det = 54`), and `{(1,3),(3,5)}` (`det = -18`). -/
theorem christoffel_smooth_pairs_explicit_no_cycle
    (p : Circuit × Circuit)
    (hp_mem : p ∈ ([
      (⟨1, 1⟩, ⟨2, 1⟩), (⟨1, 1⟩, ⟨1, 2⟩), (⟨1, 1⟩, ⟨1, 3⟩),
      (⟨1, 1⟩, ⟨2, 2⟩), (⟨1, 1⟩, ⟨2, 3⟩), (⟨1, 1⟩, ⟨3, 3⟩),
      (⟨1, 1⟩, ⟨4, 3⟩), (⟨3, 2⟩, ⟨4, 2⟩), (⟨1, 2⟩, ⟨2, 3⟩),
      (⟨1, 2⟩, ⟨3, 4⟩), (⟨1, 3⟩, ⟨2, 5⟩), (⟨1, 3⟩, ⟨3, 5⟩)
    ] : List (Circuit × Circuit)))
    {a b : List Circuit} {r x : ℕ} (hr : 1 ≤ r)
    (hw : IsChristoffelWord [p.1] [p.2] (a ++ b))
    (hpath : CircuitPath x (wordPow (b ++ a) r) x) : False := by
  have hvalid1 : ∀ c : Circuit, 1 ≤ c.rise → 1 ≤ c.fall → ValidWord ([c] : List Circuit) := by
    intro c hk hl d hd; simp at hd; subst hd; exact ⟨hk, hl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
  rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact christoffel_smooth_pair_no_cycle (hvalid1 _ (by decide) (by decide))
      (hvalid1 _ (by decide) (by decide)) (by simp) (by simp)
      (oddCoprime3_eq_one_of_eq _ 1 1 (by decide)) hr hw hpath
  · exact christoffel_smooth_pair_no_cycle (hvalid1 _ (by decide) (by decide))
      (hvalid1 _ (by decide) (by decide)) (by simp) (by simp)
      (oddCoprime3_eq_one_of_eq _ 2 0 (by decide)) hr hw hpath
  · exact christoffel_smooth_pair_no_cycle (hvalid1 _ (by decide) (by decide))
      (hvalid1 _ (by decide) (by decide)) (by simp) (by simp)
      (oddCoprime3_eq_one_of_eq _ 2 1 (by decide)) hr hw hpath
  · exact christoffel_smooth_pair_no_cycle (hvalid1 _ (by decide) (by decide))
      (hvalid1 _ (by decide) (by decide)) (by simp) (by simp)
      (oddCoprime3_eq_one_of_eq _ 1 0 (by decide)) hr hw hpath
  · exact christoffel_smooth_pair_no_cycle (hvalid1 _ (by decide) (by decide))
      (hvalid1 _ (by decide) (by decide)) (by simp) (by simp)
      (oddCoprime3_eq_one_of_eq _ 1 2 (by decide)) hr hw hpath
  · exact christoffel_smooth_pair_no_cycle (hvalid1 _ (by decide) (by decide))
      (hvalid1 _ (by decide) (by decide)) (by simp) (by simp)
      (oddCoprime3_eq_one_of_eq _ 1 2 (by decide)) hr hw hpath
  · exact christoffel_smooth_pair_no_cycle (hvalid1 _ (by decide) (by decide))
      (hvalid1 _ (by decide) (by decide)) (by simp) (by simp)
      (oddCoprime3_eq_one_of_eq _ 1 2 (by decide)) hr hw hpath
  · exact christoffel_smooth_pair_no_cycle (hvalid1 _ (by decide) (by decide))
      (hvalid1 _ (by decide) (by decide)) (by simp) (by simp)
      (oddCoprime3_eq_one_of_eq _ 3 4 (by decide)) hr hw hpath
  · exact christoffel_smooth_pair_no_cycle (hvalid1 _ (by decide) (by decide))
      (hvalid1 _ (by decide) (by decide)) (by simp) (by simp)
      (oddCoprime3_eq_one_of_eq _ 1 0 (by decide)) hr hw hpath
  · exact christoffel_smooth_pair_no_cycle (hvalid1 _ (by decide) (by decide))
      (hvalid1 _ (by decide) (by decide)) (by simp) (by simp)
      (oddCoprime3_eq_one_of_eq _ 1 1 (by decide)) hr hw hpath
  · exact christoffel_smooth_pair_no_cycle (hvalid1 _ (by decide) (by decide))
      (hvalid1 _ (by decide) (by decide)) (by simp) (by simp)
      (oddCoprime3_eq_one_of_eq _ 1 3 (by decide)) hr hw hpath
  · exact christoffel_smooth_pair_no_cycle (hvalid1 _ (by decide) (by decide))
      (hvalid1 _ (by decide) (by decide)) (by simp) (by simp)
      (oddCoprime3_eq_one_of_eq _ 1 2 (by decide)) hr hw hpath

private theorem pow9_lt_three_pow_from_79335 : ∀ m : ℕ, (79335 + m) ^ 9 < 3 ^ (135 + m) := by
  intro m
  induction m with
  | zero =>
    have h1 : 79335 < 2 ^ 17 := by decide
    have h2 : 79335 ^ 9 < (2 ^ 17) ^ 9 := Nat.pow_lt_pow_left h1 (by decide)
    have h3 : (2 ^ 17) ^ 9 = (2 ^ 3) ^ 51 := by rw [← pow_mul, ← pow_mul]
    have h4 : (2 ^ 3) ^ 51 < (3 ^ 2) ^ 51 := Nat.pow_lt_pow_left (by decide) (by decide)
    have h5 : (3 ^ 2) ^ 51 ≤ 3 ^ 135 := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by decide)
    exact lt_of_lt_of_le (h2.trans (h3 ▸ h4)) h5
  | succ m ih =>
    have h11 : 11 ^ 9 < 3 * 10 ^ 9 := by decide
    have hlin : 10 * (79335 + m + 1) ≤ 11 * (79335 + m) := by omega
    have hpow : (10 * (79335 + m + 1)) ^ 9 ≤ (11 * (79335 + m)) ^ 9 :=
      Nat.pow_le_pow_left hlin 9
    rw [mul_pow, mul_pow] at hpow
    have hstep : 10 ^ 9 * (79335 + m + 1) ^ 9 < 10 ^ 9 * (3 * (79335 + m) ^ 9) := by
      have hpos : 0 < (79335 + m) ^ 9 := by positivity
      calc 10 ^ 9 * (79335 + m + 1) ^ 9 ≤ 11 ^ 9 * (79335 + m) ^ 9 := hpow
        _ < (3 * 10 ^ 9) * (79335 + m) ^ 9 := Nat.mul_lt_mul_of_pos_right h11 hpos
        _ = 10 ^ 9 * (3 * (79335 + m) ^ 9) := by ring
    have hnext : (79335 + m + 1) ^ 9 < 3 * (79335 + m) ^ 9 := Nat.lt_of_mul_lt_mul_left hstep
    calc (79335 + (m + 1)) ^ 9 = (79335 + m + 1) ^ 9 := by rw [Nat.add_assoc]
      _ < 3 * (79335 + m) ^ 9 := hnext
      _ < 3 * 3 ^ (135 + m) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 3 ^ (135 + (m + 1)) := by rw [show 135 + (m + 1) = (135 + m) + 1 by omega, pow_succ']

private theorem nat_pow_mul_eq (a m n k : ℕ) (h : m * n = k) : (a ^ m) ^ n = a ^ k := by
  rw [← pow_mul, h]

private theorem nat_pow_lt_pow_mul (a b ma mb n ka kb : ℕ)
    (h : a ^ ma < b ^ mb) (hn : n ≠ 0) (ha : ma * n = ka) (hb : mb * n = kb) :
    a ^ ka < b ^ kb := by
  rw [← nat_pow_mul_eq a ma n ka ha, ← nat_pow_mul_eq b mb n kb hb]
  exact pow_lt_pow_left₀ h (Nat.zero_le _) hn

private theorem nat_pow_le_pow_mul (a b m n k : ℕ) (hab : a ≤ b ^ m) (h : m * n = k) :
    a ^ n ≤ b ^ k :=
  (pow_le_pow_left₀ (Nat.zero_le _) hab n).trans_eq (nat_pow_mul_eq b m n k h)

private theorem two_pow_sq_add_sq (n k : ℕ) (h : 2 * n + 1 = k) :
    2 ^ n * 2 ^ n + 2 ^ n * 2 ^ n = 2 ^ k := by
  rw [← pow_add, ← two_mul, ← pow_succ', show n + n = 2 * n by omega, h]

private theorem natAbs_sub_le_of_le {a b M : ℕ} (ha : a ≤ M) (hb : b ≤ M) :
    ((a : ℤ) - (b : ℤ)).natAbs ≤ M := by omega

/-- **Unconditional Global Denominator Lower Bound (`3^79200 < cutDen w` & `2^125000 < cutDen w`):**
Combining Wave 8A's `odd_floor_all_lengths_79335` (`K ≥ 79,335`) with T13's all-height Padé bound
`3^K ≤ K^9 * cutDen w`, EVERY nontrivial positive Collatz cycle has `cutDen w > 3^79200 > 2^125000`! -/
theorem unconditional_cycle_cutDen_gt_pow {x : ℕ} {w : List Circuit}
    (hp : CircuitPath x w x) (hne : w ≠ []) (hx : x ≠ 1) :
    3 ^ 79200 < cutDen w ∧ 2 ^ 125000 < cutDen w := by
  have hK := unconditional_cycle_K_ge hp hne hx
  have hlt := closed_path_sign hp hne
  have hpade := three_pow_le_pow9_mul_cutDen (by omega) hlt
  obtain ⟨m, hm⟩ : ∃ m, circuitOdds w = 79335 + m := ⟨circuitOdds w - 79335, by omega⟩
  have h9 := pow9_lt_three_pow_from_79335 m
  have hmul : circuitOdds w ^ 9 * 3 ^ 79200 < circuitOdds w ^ 9 * cutDen w := by
    calc circuitOdds w ^ 9 * 3 ^ 79200
        = (79335 + m) ^ 9 * 3 ^ 79200 := by rw [hm]
      _ < 3 ^ (135 + m) * 3 ^ 79200 := Nat.mul_lt_mul_of_pos_right h9 (by positivity)
      _ = 3 ^ (79335 + m) := by rw [← pow_add]; congr 1; omega
      _ = 3 ^ circuitOdds w := by rw [hm]
      _ ≤ circuitOdds w ^ 9 * cutDen w := hpade
  have h3gt : 3 ^ 79200 < cutDen w := Nat.lt_of_mul_lt_mul_left hmul
  have h2_125400 : 2 ^ 125400 < 3 ^ 79200 :=
    nat_pow_lt_pow_mul 2 3 19 12 6600 125400 79200 (by decide) (by decide) (by decide) (by decide)
  have h2_mono : 2 ^ 125000 ≤ 2 ^ 125400 := pow_le_pow_right₀ (by decide) (by decide)
  exact ⟨h3gt, lt_of_le_of_lt h2_mono (h2_125400.trans h3gt)⟩

private theorem circuit_fits_one_eq {c : Circuit} {y : ℕ} (f : c.Fits 1 y) :
    c = ⟨1, 1⟩ ∧ y = 1 := by
  obtain ⟨a, hk, hl, hx, hy, _⟩ := f
  have h2k : 2 ^ 1 ≤ 2 ^ c.rise := Nat.pow_le_pow_right (by decide) hk
  have ha_pos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp at hx
    · exact h
  have ha1 : a = 1 := by
    have : 2 * a ≤ 2 ^ c.rise * a := Nat.mul_le_mul_right a h2k
    omega
  subst ha1
  have hk1 : c.rise = 1 := by
    by_contra hne
    have h2 : 2 ≤ c.rise := by omega
    have : 2 ^ 2 ≤ 2 ^ c.rise := Nat.pow_le_pow_right (by decide) h2
    omega
  rw [hk1] at hy
  have h2l : 2 ^ 1 ≤ 2 ^ c.fall := Nat.pow_le_pow_right (by decide) hl
  have hy_pos : 0 < y := by
    rcases Nat.eq_zero_or_pos y with rfl | h
    · simp at hy
    · exact h
  have hy1 : y = 1 := by
    have : 2 * y ≤ 2 ^ c.fall * y := Nat.mul_le_mul_right y h2l
    omega
  subst hy1
  have hl1 : c.fall = 1 := by
    by_contra hne
    have h2 : 2 ≤ c.fall := by omega
    have : 2 ^ 2 ≤ 2 ^ c.fall := Nat.pow_le_pow_right (by decide) h2
    omega
  cases c; simp only at hk1 hl1; subst hk1; subst hl1; exact ⟨rfl, rfl⟩

private theorem all_one_one_of_path_one_aux {x y : ℕ} {w : List Circuit}
    (hp : CircuitPath x w y) (hx : x = 1) : ∀ c ∈ w, c = ⟨1, 1⟩ := by
  induction hp with
  | nil => intro c hc; simp at hc
  | cons f _ ih =>
    subst hx
    obtain ⟨hc1, hy1⟩ := circuit_fits_one_eq f
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc'
    · exact hc1
    · exact ih hy1 c hc'

private theorem all_one_one_of_path_one {w : List Circuit} {y : ℕ}
    (hp : CircuitPath 1 w y) : ∀ c ∈ w, c = ⟨1, 1⟩ :=
  all_one_one_of_path_one_aux hp rfl

private theorem defectZ_eq_zero_of_all_one_one {w : List Circuit}
    (h : ∀ c ∈ w, c = ⟨1, 1⟩) : defectZ w = 0 := by
  induction w with
  | nil => exact defectZ_nil
  | cons c rest ih =>
    have hc : c = ⟨1, 1⟩ := h c (by simp)
    subst hc
    have hrest := ih (fun d hd => h d (by simp [hd]))
    have hcons : (⟨1, 1⟩ : Circuit) :: rest = [⟨1, 1⟩] ++ rest := rfl
    rw [hcons, defectZ_append, hrest]
    have hd1 : defectZ [⟨1, 1⟩] = 0 := by decide
    rw [hd1]; ring

private theorem nontrivial_of_standardPair_det_ne_zero {u₀ v₀ u v a b : List Circuit} {y : ℕ}
    (huv : StandardPair u₀ v₀ u v) (heq : u ++ v = a ++ b)
    (hdet : cocycleDet u₀ v₀ ≠ 0) (hp : CircuitPath y (b ++ a) y) : y ≠ 1 := by
  rintro rfl
  have hall_ba := all_one_one_of_path_one hp
  have hmem := standardPair_mem_subset huv
  have hall_u0 : ∀ c ∈ u₀, c = ⟨1, 1⟩ := by
    intro c hc
    have hcu : c ∈ a ++ b := by rw [← heq]; exact List.mem_append.mpr (Or.inl (hmem.1 c hc))
    exact hall_ba c (by simp only [List.mem_append] at hcu ⊢; exact hcu.symm)
  have hall_v0 : ∀ c ∈ v₀, c = ⟨1, 1⟩ := by
    intro c hc
    have hcv : c ∈ a ++ b := by rw [← heq]; exact List.mem_append.mpr (Or.inr (hmem.2.1 c hc))
    exact hall_ba c (by simp only [List.mem_append] at hcv ⊢; exact hcv.symm)
  have hdu := defectZ_eq_zero_of_all_one_one hall_u0
  have hdv := defectZ_eq_zero_of_all_one_one hall_v0
  apply hdet
  unfold cocycleDet; rw [hdu, hdv]; ring

/-- **Flagship Bounded-Det All-`K` Unconditional Exclusion:**
For EVERY pair of nonempty valid circuit words `u₀, v₀` with
`0 < oddCoprime3 (cocycleDet u₀ v₀).natAbs ≤ 3 ^ 79200`
(in particular whenever `0 < |cocycleDet u₀ v₀| ≤ 3 ^ 79200` or `≤ 2 ^ 125000`),
NO positive Collatz cycle exists on ANY Christoffel word, cyclic rotation, or periodic
power `wordPow (b ++ a) r` (`r ≥ 1`) over `{u₀, v₀}` — for ALL `K` to `∞`, 100% UNCONDITIONALLY! -/
theorem christoffel_bounded_det_no_cycle {u₀ v₀ a b : List Circuit} {r x : ℕ}
    (hu₀ : ValidWord u₀) (hv₀ : ValidWord v₀) (hne_u : u₀ ≠ []) (hne_v : v₀ ≠ [])
    (hdet_ne : cocycleDet u₀ v₀ ≠ 0)
    (hdet_le : oddCoprime3 (cocycleDet u₀ v₀).natAbs ≤ 3 ^ 79200)
    (hr : 1 ≤ r) (hw : IsChristoffelWord u₀ v₀ (a ++ b))
    (hp : CircuitPath x (wordPow (b ++ a) r) x) : False := by
  obtain ⟨u, v, huv, heq⟩ := hw
  have hvalid_ab : ValidWord (a ++ b) := heq ▸ validWord_of_standardPair hu₀ hv₀ huv
  have hvalid_ba : ValidWord (b ++ a) := by
    intro c hc; exact hvalid_ab c (by simp only [List.mem_append] at hc ⊢; exact hc.symm)
  have hmem := standardPair_mem_subset huv
  have hne_u' : u ≠ [] := by
    cases hu_eq : u₀ with
    | nil => exact absurd hu_eq hne_u
    | cons c _ =>
      intro hnil
      have hc : c ∈ u := hmem.1 c (by rw [hu_eq]; simp)
      rw [hnil] at hc; simp at hc
  have _hne_v : v ≠ [] := by
    cases hv_eq : v₀ with
    | nil => exact absurd hv_eq hne_v
    | cons c _ =>
      intro hnil
      have hc : c ∈ v := hmem.2.1 c (by rw [hv_eq]; simp)
      rw [hnil] at hc; simp at hc
  have hne_ab : a ++ b ≠ [] := by
    intro hnil
    rw [hnil] at heq
    exact hne_u' (List.append_eq_nil_iff.mp heq.symm).1
  have hne_ba : b ++ a ≠ [] := by
    intro hnil
    have : (b ++ a).length = (a ++ b).length := by simp [Nat.add_comm]
    rw [hnil] at this
    exact hne_ab (List.eq_nil_of_length_eq_zero this.symm)
  have ⟨hK_ab, hS_ab⟩ := odds_steps_pos_of_valid_ne hvalid_ab hne_ab
  obtain ⟨hlt_ba, hdvd_ba, ⟨y, hpy⟩⟩ := power_cycle_descends hr hvalid_ba hne_ba hp
  have hy_ne : y ≠ 1 := nontrivial_of_standardPair_det_ne_zero huv heq.symm hdet_ne hpy
  have hlt_ab : 3 ^ circuitOdds (a ++ b) < 2 ^ circuitSteps (a ++ b) := by
    rwa [circuitOdds_rotate, circuitSteps_rotate] at hlt_ba
  rw [cutDen_rotate a b] at hdvd_ba
  have hdvd_det := standardPair_gcd_divides_det huv heq.symm (by omega) (by omega) hlt_ab
    (cutDen (a ++ b)) (dvd_refl _) hdvd_ba
  have hpos_odd : 0 < oddCoprime3 (cocycleDet u₀ v₀).natAbs :=
    oddCoprime3_pos_of_pos (Int.natAbs_pos.mpr hdet_ne)
  have hD_le : cutDen (a ++ b) ≤ oddCoprime3 (cocycleDet u₀ v₀).natAbs :=
    Nat.le_of_dvd hpos_odd hdvd_det
  have hD_gt := (unconditional_cycle_cutDen_gt_pow hpy hne_ba hy_ne).1
  rw [cutDen_rotate a b] at hD_gt
  exact absurd (hD_le.trans hdet_le) (not_le.mpr hD_gt)

/-- **Flagship Corollary — ALL Distinct Valid Circuit Pairs up to `30,000` Excluded for ALL `K`:**
For EVERY pair of distinct valid circuits `c₁, c₂` with `c₁.rise, c₁.fall, c₂.rise, c₂.fall ≤ 30000`,
NO positive Collatz cycle exists on ANY Christoffel word, cyclic rotation, or periodic power
over `{c₁, c₂}` — for ALL `K` to `∞`, 100% UNCONDITIONALLY! -/
theorem christoffel_all_circuit_pairs_le_30000_no_cycle {c₁ c₂ : Circuit}
    (hc1 : 1 ≤ c₁.rise ∧ 1 ≤ c₁.fall) (hc2 : 1 ≤ c₂.rise ∧ 1 ≤ c₂.fall)
    (hne : c₁ ≠ c₂)
    (hb1 : c₁.rise ≤ 30000 ∧ c₁.fall ≤ 30000) (hb2 : c₂.rise ≤ 30000 ∧ c₂.fall ≤ 30000)
    {a b : List Circuit} {r x : ℕ} (hr : 1 ≤ r)
    (hw : IsChristoffelWord [c₁] [c₂] (a ++ b))
    (hp : CircuitPath x (wordPow (b ++ a) r) x) : False := by
  have hdet_ne : cocycleDet [c₁] [c₂] ≠ 0 := by
    intro h0; exact hne ((cocycleDet_zero_iff hc1 hc2).mp h0)
  have h3_30000 : 3 ^ 30000 ≤ 2 ^ 60000 :=
    nat_pow_le_pow_mul 3 2 2 30000 60000 (by decide) (by decide)
  have hF_le : ∀ c : Circuit, c.rise ≤ 30000 → c.fall ≤ 30000 →
      (circuitFallSum [c] : ℤ).natAbs ≤ 2 ^ 60000 := by
    rintro ⟨k, l⟩ hr' hf'
    simp only at hr' hf'
    simp only [fallSum_singleton, Int.natAbs_natCast]
    have hkl : k + l ≤ 60000 := Nat.add_le_add hr' hf'
    calc 2 ^ k * (2 ^ l - 1) ≤ 2 ^ k * 2 ^ l :=
          Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = 2 ^ (k + l) := (pow_add 2 k l).symm
      _ ≤ 2 ^ 60000 := pow_le_pow_right₀ (by decide) hkl
  have hD_le : ∀ c : Circuit, c.rise ≤ 30000 → c.fall ≤ 30000 →
      (cutDenZ [c]).natAbs ≤ 2 ^ 60000 := by
    rintro ⟨k, l⟩ hr' hf'
    simp only at hr' hf'
    unfold cutDenZ
    simp only [steps_singleton, odds_singleton]
    have hkl : k + l ≤ 60000 := Nat.add_le_add hr' hf'
    have h2 : 2 ^ (k + l) ≤ 2 ^ 60000 := pow_le_pow_right₀ (by decide) hkl
    have h3 : 3 ^ k ≤ 2 ^ 60000 :=
      (pow_le_pow_right₀ (by decide) hr').trans h3_30000
    have hcast : ((2 ^ (k + l) : ℕ) : ℤ) - ((3 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ (k + l) - 3 ^ k := by
      push_cast; rfl
    rw [← hcast]
    exact natAbs_sub_le_of_le h2 h3
  have hdet_natAbs : (cocycleDet [c₁] [c₂]).natAbs ≤ 2 ^ 120001 := by
    rw [cocycleDet_eq_fallSum_det]
    have htri := Int.natAbs_sub_le ((circuitFallSum [c₁] : ℤ) * cutDenZ [c₂])
      ((circuitFallSum [c₂] : ℤ) * cutDenZ [c₁])
    rw [Int.natAbs_mul, Int.natAbs_mul] at htri
    have h1 := Nat.mul_le_mul (hF_le c₁ hb1.1 hb1.2) (hD_le c₂ hb2.1 hb2.2)
    have h2 := Nat.mul_le_mul (hF_le c₂ hb2.1 hb2.2) (hD_le c₁ hb1.1 hb1.2)
    have hsum := Nat.add_le_add h1 h2
    exact htri.trans (hsum.trans_eq (two_pow_sq_add_sq 60000 120001 (by decide)))
  have h2_120001 : 2 ^ 120001 ≤ 3 ^ 79200 := by
    have h1 : 2 ^ 120001 ≤ 2 ^ 125400 := pow_le_pow_right₀ (by decide) (by decide)
    have h2 : 2 ^ 125400 < 3 ^ 79200 :=
      nat_pow_lt_pow_mul 2 3 19 12 6600 125400 79200 (by decide) (by decide) (by decide) (by decide)
    exact h1.trans h2.le
  have hdet_le : oddCoprime3 (cocycleDet [c₁] [c₂]).natAbs ≤ 3 ^ 79200 :=
    (oddCoprime3_le _).trans (hdet_natAbs.trans h2_120001)
  have hv1 : ValidWord [c₁] := fun c hc => by simp at hc; subst hc; exact hc1
  have hv2 : ValidWord [c₂] := fun c hc => by simp at hc; subst hc; exact hc2
  exact christoffel_bounded_det_no_cycle hv1 hv2 (by simp) (by simp) hdet_ne hdet_le hr hw hp

/-- **General Effective Finiteness for ANY Two Non-Colliding Seed Words `u₀, v₀`:**
For ANY nonempty valid words `u₀, v₀` with `cocycleDet u₀ v₀ ≠ 0`, any positive Collatz cycle
on a Christoffel word, rotation, or periodic power over `{u₀, v₀}` obeys
`3^K ≤ K^9 * oddCoprime3 |cocycleDet u₀ v₀|` (and `3^K ≤ 82 * K * oddCoprime3 |cocycleDet u₀ v₀|`
whenever `K ≤ 10^105`), effectively bounding `K` in terms of `|cocycleDet u₀ v₀|`. -/
theorem christoffel_any_pair_K_bound {u₀ v₀ a b : List Circuit} {r x : ℕ}
    (hu₀ : ValidWord u₀) (hv₀ : ValidWord v₀) (hne_u : u₀ ≠ []) (hne_v : v₀ ≠ [])
    (hdet_ne : cocycleDet u₀ v₀ ≠ 0) (hr : 1 ≤ r)
    (hw : IsChristoffelWord u₀ v₀ (a ++ b))
    (hp : CircuitPath x (wordPow (b ++ a) r) x) :
    3 ^ circuitOdds (a ++ b) ≤
      circuitOdds (a ++ b) ^ 9 * oddCoprime3 (cocycleDet u₀ v₀).natAbs ∧
    (circuitOdds (a ++ b) ≤ 10 ^ 105 →
      3 ^ circuitOdds (a ++ b) ≤
        82 * circuitOdds (a ++ b) * oddCoprime3 (cocycleDet u₀ v₀).natAbs) := by
  obtain ⟨u, v, huv, heq⟩ := hw
  have hvalid_ab : ValidWord (a ++ b) := heq ▸ validWord_of_standardPair hu₀ hv₀ huv
  have hvalid_ba : ValidWord (b ++ a) := by
    intro c hc; exact hvalid_ab c (by simp only [List.mem_append] at hc ⊢; exact hc.symm)
  have hmem := standardPair_mem_subset huv
  have hne_u' : u ≠ [] := by
    cases hu_eq : u₀ with
    | nil => exact absurd hu_eq hne_u
    | cons c _ =>
      intro hnil
      have hc : c ∈ u := hmem.1 c (by rw [hu_eq]; simp)
      rw [hnil] at hc; simp at hc
  have hne_v' : v ≠ [] := by
    cases hv_eq : v₀ with
    | nil => exact absurd hv_eq hne_v
    | cons c _ =>
      intro hnil
      have hc : c ∈ v := hmem.2.1 c (by rw [hv_eq]; simp)
      rw [hnil] at hc; simp at hc
  have hvalid_u : ValidWord u := fun c hc => hvalid_ab c (by rw [heq]; exact List.mem_append.mpr (Or.inl hc))
  have hvalid_v : ValidWord v := fun c hc => hvalid_ab c (by rw [heq]; exact List.mem_append.mpr (Or.inr hc))
  have ⟨hKu, hSu⟩ := odds_steps_pos_of_valid_ne hvalid_u hne_u'
  have ⟨hKv, hSv⟩ := odds_steps_pos_of_valid_ne hvalid_v hne_v'
  have hK_ab : 2 ≤ circuitOdds (a ++ b) := by rw [heq, odds_append]; omega
  have hS_ab : 4 ≤ circuitSteps (a ++ b) := by rw [heq, steps_append]; omega
  have hne_ba : b ++ a ≠ [] := by
    intro hnil
    have : circuitOdds (b ++ a) = 0 := by rw [hnil]; rfl
    rw [circuitOdds_rotate] at this; omega
  obtain ⟨hlt_ba, hdvd_ba, -⟩ := power_cycle_descends hr hvalid_ba hne_ba hp
  have hlt_ab : 3 ^ circuitOdds (a ++ b) < 2 ^ circuitSteps (a ++ b) := by
    rwa [circuitOdds_rotate, circuitSteps_rotate] at hlt_ba
  rw [cutDen_rotate a b] at hdvd_ba
  have hdvd_det := standardPair_gcd_divides_det huv heq.symm (by omega) (by omega) hlt_ab
    (cutDen (a ++ b)) (dvd_refl _) hdvd_ba
  have hpos_odd : 0 < oddCoprime3 (cocycleDet u₀ v₀).natAbs :=
    oddCoprime3_pos_of_pos (Int.natAbs_pos.mpr hdet_ne)
  have hD_le : cutDen (a ++ b) ≤ oddCoprime3 (cocycleDet u₀ v₀).natAbs :=
    Nat.le_of_dvd hpos_odd hdvd_det
  constructor
  · have h9 := three_pow_le_pow9_mul_cutDen hK_ab hlt_ab
    exact h9.trans (Nat.mul_le_mul_left _ hD_le)
  · intro h105
    have h82 := three_pow_le_82_mul_cutDen (by omega) h105 hlt_ab
    exact h82.trans (Nat.mul_le_mul_left _ hD_le)

end Pillar1b

/-! ## Pillar 2 — Adjacent-Swap Cocycle Jump & 1-Swap Almost-Christoffel S-Unit Reduction -/

section Pillar2

/-- **Universal Block-Swap Cocycle Jump Identity:**
Swapping any two adjacent blocks `x, y` inside `a ++ x ++ y ++ b` shifts `defectZ` by
exactly `2^{S(a)} * 3^{K(b)} * cocycleDet x y`. -/
theorem defectZ_block_swap (a x y b : List Circuit) :
    defectZ (a ++ y ++ x ++ b) - defectZ (a ++ x ++ y ++ b) =
      (2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * cocycleDet x y := by
  have h1 : a ++ y ++ x ++ b = a ++ ((y ++ x) ++ b) := by simp [List.append_assoc]
  have h2 : a ++ x ++ y ++ b = a ++ ((x ++ y) ++ b) := by simp [List.append_assoc]
  rw [h1, h2, defectZ_append a ((y ++ x) ++ b), defectZ_append a ((x ++ y) ++ b),
    defectZ_append (y ++ x) b, defectZ_append (x ++ y) b,
    defectZ_append y x, defectZ_append x y]
  simp only [odds_append, steps_append]
  have ho_eq : circuitOdds y + circuitOdds x + circuitOdds b =
      circuitOdds x + circuitOdds y + circuitOdds b := by omega
  have hs_eq : circuitSteps y + circuitSteps x = circuitSteps x + circuitSteps y := by omega
  rw [ho_eq, hs_eq]
  unfold cocycleDet cutDenZ
  ring

/-- **Exact Adjacent-Swap Cocycle Jump Identity:**
`defectZ (a ++ [c₂, c₁] ++ b) - defectZ (a ++ [c₁, c₂] ++ b) = 2^{S(a)} * 3^{K(b)} * cocycleDet [c₁] [c₂]`. -/
theorem defectZ_adjacent_swap (a b : List Circuit) (c₁ c₂ : Circuit) :
    defectZ (a ++ [c₂, c₁] ++ b) - defectZ (a ++ [c₁, c₂] ++ b) =
      (2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * cocycleDet [c₁] [c₂] := by
  have h1 : a ++ [c₂, c₁] ++ b = a ++ [c₂] ++ [c₁] ++ b := by simp [List.append_assoc]
  have h2 : a ++ [c₁, c₂] ++ b = a ++ [c₁] ++ [c₂] ++ b := by simp [List.append_assoc]
  rw [h1, h2]
  exact defectZ_block_swap a [c₁] [c₂] b

/-- **1-Swap Almost-Christoffel `{2, 3}` S-Unit Congruence Reduction:**
Let `w₀ = u ++ v = a ++ [c₁, c₂] ++ b` be a positive-sign Christoffel flat word over
`{(1,1), (2,1)}` and let `w₁ = a ++ [c₂, c₁] ++ b` be ANY 1-swap neighbor (`c₁ ≠ c₂` in `{(1,1),(2,1)}`).
Then `cutDen w₁ = cutDen w₀`, and there exist `X, Y : ℕ` (the exact Christoffel determinant exponents)
such that:
  `(cutDen w₁ : ℤ) ∣ defectZ w₁ ↔ (cutDen w₁ : ℤ) ∣ (2^{S(a)} * 3^{K(b)} * cutDenZ u ± 2^X * 3^Y)`
(sign `-` when `c₁ = (1,1), c₂ = (2,1)` and `+` when `c₁ = (2,1), c₂ = (1,1)`). -/
theorem one_swap_christoffel_sunit_congruence {u v a b : List Circuit} {c₁ c₂ : Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (heq : u ++ v = a ++ [c₁, c₂] ++ b)
    (hswap : (c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩))
    (hlt : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v)) :
    let w₁ := a ++ [c₂, c₁] ++ b
    cutDen w₁ = cutDen (u ++ v) ∧
      ∃ X Y : ℕ,
        ((cutDen w₁ : ℤ) ∣ defectZ w₁ ↔
          (cutDen w₁ : ℤ) ∣
            ((2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * cutDenZ u +
              (if c₁ = ⟨1, 1⟩ then -1 else 1) * ((2 : ℤ) ^ X * 3 ^ Y))) := by
  intro w₁
  have hK_eq : circuitOdds w₁ = circuitOdds (u ++ v) := by
    rw [heq]; simp only [w₁, odds_append]; simp [circuitOdds]; omega
  have hS_eq : circuitSteps w₁ = circuitSteps (u ++ v) := by
    rw [heq]; simp only [w₁, steps_append]; simp [circuitSteps]; omega
  have hD_eq : cutDen w₁ = cutDen (u ++ v) := by unfold cutDen; rw [hK_eq, hS_eq]
  refine ⟨hD_eq, ?_⟩
  -- Flat word facts on u and u ++ v
  have hmem := standardPair_mem_subset huv
  have hflat_u : Collatz.Wave15D.FlatWord u := by
    intro c hc
    rcases hmem.2.2.1 c hc with h1 | h2
    · simp at h1; exact Or.inl h1
    · simp at h2; exact Or.inr h2
  have hflat_uv : Collatz.Wave15D.FlatWord (u ++ v) := by
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact hflat_u c h1
    · rcases hmem.2.2.2 c h2 with h1' | h2'
      · simp at h1'; exact Or.inl h1'
      · simp at h2'; exact Or.inr h2'
  have hK_pos : 0 < circuitOdds (u ++ v) := by
    have hv1 : ValidWord [⟨1, 1⟩] := fun c hc => by simp at hc; subst hc; exact ⟨by decide, by decide⟩
    have hv2 : ValidWord [⟨2, 1⟩] := fun c hc => by simp at hc; subst hc; exact ⟨by decide, by decide⟩
    have hvu : ValidWord u := fun c hc => validWord_of_standardPair hv1 hv2 huv c (List.mem_append.mpr (Or.inl hc))
    have hne_u : u ≠ [] := by
      intro hnil
      have : (⟨1, 1⟩ : Circuit) ∈ u := hmem.1 ⟨1, 1⟩ (by simp)
      rw [hnil] at this; simp at this
    have := (odds_steps_pos_of_valid_ne hvu hne_u).1
    rw [odds_append]; omega
  have hS_pos : 0 < circuitSteps (u ++ v) := by
    have hv1 : ValidWord [⟨1, 1⟩] := fun c hc => by simp at hc; subst hc; exact ⟨by decide, by decide⟩
    have hv2 : ValidWord [⟨2, 1⟩] := fun c hc => by simp at hc; subst hc; exact ⟨by decide, by decide⟩
    have hvu : ValidWord u := fun c hc => validWord_of_standardPair hv1 hv2 huv c (List.mem_append.mpr (Or.inl hc))
    have hne_u : u ≠ [] := by
      intro hnil
      have : (⟨1, 1⟩ : Circuit) ∈ u := hmem.1 ⟨1, 1⟩ (by simp)
      rw [hnil] at this; simp at this
    have := (odds_steps_pos_of_valid_ne hvu hne_u).2
    rw [steps_append]; omega
  obtain ⟨hcop2, hcop3⟩ := cutDen_coprime_two_three hK_pos hS_pos hlt
  have hcop6_nat : Nat.Coprime (cutDen (u ++ v)) 6 := by
    have : (6 : ℕ) = 2 * 3 := by decide
    rw [this]; exact hcop2.mul_right hcop3
  have hcop6 : IsCoprime (cutDen (u ++ v) : ℤ) 6 := by exact_mod_cast hcop6_nat.isCoprime
  obtain ⟨X, Y, hmod⟩ := standardPair_mod_D_identity huv
  have hdet0 : cocycleDet [⟨1, 1⟩] [⟨2, 1⟩] = -6 := by decide
  rw [hdet0] at hmod
  -- Divide hmod by 6 using flat_defect_pos_sum to prove IsCoprime (cutDen (u++v)) (cutDenZ u)
  have hWu : defectZ u = 6 * (flatDefectWeight u : ℤ) := flat_defect_pos_sum hflat_u
  have hWuv : defectZ (u ++ v) = 6 * (flatDefectWeight (u ++ v) : ℤ) := flat_defect_pos_sum hflat_uv
  have hD_cast : (cutDen (u ++ v) : ℤ) = cutDenZ (u ++ v) := by
    unfold cutDen cutDenZ; rw [Nat.cast_sub hlt.le]; push_cast; rfl
  have hmod6 : (flatDefectWeight u : ℤ) * (cutDen (u ++ v) : ℤ) -
      (flatDefectWeight (u ++ v) : ℤ) * cutDenZ u = -((2 : ℤ) ^ X * 3 ^ Y) := by
    rw [hWu, hWuv, ← hD_cast] at hmod
    linarith
  -- Hence IsCoprime (cutDen (u++v) : ℤ) (cutDenZ u)!
  have hcop_Du : IsCoprime (cutDen (u ++ v) : ℤ) (cutDenZ u) := by
    have hcop_nat : Nat.Coprime (cutDen (u ++ v)) (cutDenZ u).natAbs := by
      set g := Nat.gcd (cutDen (u ++ v)) (cutDenZ u).natAbs
      have hgD : g ∣ cutDen (u ++ v) := Nat.gcd_dvd_left _ _
      have hgDu : (g : ℤ) ∣ cutDenZ u := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
      have hgDZ : (g : ℤ) ∣ (cutDen (u ++ v) : ℤ) := Int.ofNat_dvd.mpr hgD
      have hg_neg : (g : ℤ) ∣ -((2 : ℤ) ^ X * 3 ^ Y) := by
        rw [← hmod6]
        exact dvd_sub (dvd_mul_of_dvd_right hgDZ _) (dvd_mul_of_dvd_right hgDu _)
      have hg_pow : g ∣ 2 ^ X * 3 ^ Y := by
        have h1 : (g : ℤ) ∣ (2 : ℤ) ^ X * 3 ^ Y := dvd_neg.mp hg_neg
        exact Int.ofNat_dvd.mp (by exact_mod_cast h1)
      have hgc : Nat.Coprime g (2 ^ X * 3 ^ Y) :=
        ((hcop2.coprime_dvd_left hgD).pow_right X).mul_right ((hcop3.coprime_dvd_left hgD).pow_right Y)
      exact Nat.dvd_one.mp (hgc.dvd_of_dvd_mul_left (by simpa using hg_pow))
    have hcop_abs : IsCoprime (cutDen (u ++ v) : ℤ) ((cutDenZ u).natAbs : ℤ) := by
      exact_mod_cast hcop_nat.isCoprime
    rcases Int.natAbs_eq (cutDenZ u) with hpos | hneg
    · rwa [← hpos] at hcop_abs
    · rw [hneg]
      exact hcop_abs.neg_right
  refine ⟨X, Y, ?_⟩
  rw [hD_eq]
  have hjump := defectZ_adjacent_swap a b c₁ c₂
  rw [← heq] at hjump
  -- Express defectZ w₁ * cutDenZ u modulo cutDen (u ++ v)
  rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- c₁ = (1, 1), c₂ = (2, 1): cocycleDet = -6
    simp only [↓reduceIte]
    rw [hdet0] at hjump
    have halg : defectZ w₁ * cutDenZ u =
        defectZ u * (cutDen (u ++ v) : ℤ) -
        6 * ((2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * cutDenZ u + -1 * ((2 : ℤ) ^ X * 3 ^ Y)) := by
      rw [hD_cast]
      linear_combination cutDenZ u * hjump - hmod
    constructor
    · intro hd
      have h1 : (cutDen (u ++ v) : ℤ) ∣ defectZ w₁ * cutDenZ u := dvd_mul_of_dvd_left hd _
      rw [halg] at h1
      have h2 : (cutDen (u ++ v) : ℤ) ∣
          6 * ((2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * cutDenZ u + -1 * ((2 : ℤ) ^ X * 3 ^ Y)) := by
        have hsub := dvd_sub (dvd_mul_left (cutDen (u ++ v) : ℤ) (defectZ u)) h1
        simpa using hsub
      exact hcop6.dvd_of_dvd_mul_left h2
    · intro hd
      have h1 : (cutDen (u ++ v) : ℤ) ∣ defectZ w₁ * cutDenZ u := by
        rw [halg]
        exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right hd _)
      exact hcop_Du.dvd_of_dvd_mul_right h1
  · -- c₁ = (2, 1), c₂ = (1, 1): cocycleDet = +6
    have hne12 : ¬ ((⟨2, 1⟩ : Circuit) = ⟨1, 1⟩) := by decide
    simp only [hne12, ↓reduceIte]
    have hdet21 : cocycleDet [⟨2, 1⟩] [⟨1, 1⟩] = 6 := by decide
    rw [hdet21] at hjump
    have halg : defectZ w₁ * cutDenZ u =
        defectZ u * (cutDen (u ++ v) : ℤ) +
        6 * ((2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * cutDenZ u + 1 * ((2 : ℤ) ^ X * 3 ^ Y)) := by
      rw [hD_cast]
      linear_combination cutDenZ u * hjump - hmod
    constructor
    · intro hd
      have h1 : (cutDen (u ++ v) : ℤ) ∣ defectZ w₁ * cutDenZ u := dvd_mul_of_dvd_left hd _
      rw [halg] at h1
      have h2 : (cutDen (u ++ v) : ℤ) ∣
          6 * ((2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * cutDenZ u + 1 * ((2 : ℤ) ^ X * 3 ^ Y)) := by
        have hsub := dvd_sub h1 (dvd_mul_left (cutDen (u ++ v) : ℤ) (defectZ u))
        simpa using hsub
      exact hcop6.dvd_of_dvd_mul_left h2
    · intro hd
      have h1 : (cutDen (u ++ v) : ℤ) ∣ defectZ w₁ * cutDenZ u := by
        rw [halg]
        exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hd _)
      exact hcop_Du.dvd_of_dvd_mul_right h1

/-- **Honest Boundary — 1 Adjacent Swap Breaks Christoffel Coprimality:**
At `(K, S) = (8, 13)` (`D = 1631 = 7 * 233`):
1. `w₀ = [(1,1),(2,1),(1,1),(2,1),(2,1)]` is a genuine Christoffel word over `{(1,1),(2,1)}`
   with `Nat.Coprime (flatDefectWeight w₀) (cutDen w₀)`.
2. A single adjacent swap `[(2,1),(1,1)] ↦ [(1,1),(2,1)]` produces
   `w₁ = [(1,1),(1,1),(2,1),(2,1),(2,1)]`, whose 1-step rotation
   `w₁' = [(1,1),(2,1),(2,1),(2,1),(1,1)]` has `gcd(flatDefectWeight, cutDen) = 7`,
   `cutDen = 7 * 233`, AND carries the verified primitive `3n + 233` Strip-Flat cycle at `2465`! -/
theorem one_swap_breaks_coprimality :
    let w₀ : List Circuit := [⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩]
    let w₁ : List Circuit := [⟨1, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩]
    let w₁' : List Circuit := [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩]
    IsChristoffelWord [⟨1, 1⟩] [⟨2, 1⟩] w₀ ∧
      w₀ = [⟨1, 1⟩] ++ [⟨2, 1⟩, ⟨1, 1⟩] ++ [⟨2, 1⟩, ⟨2, 1⟩] ∧
      w₁ = [⟨1, 1⟩] ++ [⟨1, 1⟩, ⟨2, 1⟩] ++ [⟨2, 1⟩, ⟨2, 1⟩] ∧
      w₁' = [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩] ++ [⟨1, 1⟩] ∧
      Nat.Coprime (flatDefectWeight w₀) (cutDen w₀) ∧
      Nat.gcd (flatDefectWeight w₁) (cutDen w₁) = 7 ∧
      Nat.gcd (flatDefectWeight w₁') (cutDen w₁') = 7 ∧
      cutDen w₁' = 7 * 233 ∧
      DPath 233 2465 w₁' 2465 ∧ StripFlat w₁' := by
  have hsp : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] [⟨1, 1⟩, ⟨2, 1⟩] [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩] :=
    .left (.right .base)
  have hw233 := three_n_plus_d_flat_word_cycle_witness.2.2
  refine ⟨⟨[⟨1, 1⟩, ⟨2, 1⟩], [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩], hsp, rfl⟩,
    rfl, rfl, rfl, by decide, by decide, by decide, by decide, hw233.1, hw233.2.1⟩

end Pillar2

/-! ## Pillar 3 — Closing the 2 Remaining Non-Alternating `r = 4` Sign Classes (14/16 Unconditional!) -/

section Pillar3

private theorem log2_pos' : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

private theorem lg_lt_of_pow_lt' {a : ℝ} {p q : ℕ} (ha : 0 < a) (hq : 0 < q)
    (h : a ^ q < (2 : ℝ) ^ p) : lg a < (p : ℝ) / q := by
  have h1 := lg_lt_lg (pow_pos ha q) h
  rw [lg_pow, lg_pow, lg_two, mul_one] at h1
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  exact (lt_div_iff₀ hqr).mpr (by linarith)

private theorem lg_gt_of_pow_gt' {a : ℝ} {p q : ℕ} (hq : 0 < q)
    (h : (2 : ℝ) ^ p < a ^ q) : (p : ℝ) / q < lg a := by
  have h1 := lg_lt_lg (by positivity) h
  rw [lg_pow, lg_pow, lg_two, mul_one] at h1
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  exact (div_lt_iff₀ hqr).mpr (by linarith)

private theorem lg_three_gt' : (3 / 2 : ℝ) < lg 3 := by
  simpa using lg_gt_of_pow_gt' (a := 3) (p := 3) (q := 2) (by decide) (by norm_num)

private theorem lg_three_halves_lt' : lg (3 / 2 : ℝ) < 3 / 5 := by
  simpa using lg_lt_of_pow_lt' (a := 3 / 2) (p := 3) (q := 5) (by norm_num) (by decide) (by norm_num)

private theorem lg_four_thirds_lt' : lg (4 / 3 : ℝ) < 5 / 12 := by
  simpa using lg_lt_of_pow_lt' (a := 4 / 3) (p := 5) (q := 12) (by norm_num) (by decide) (by norm_num)

private theorem lg_two_pow' (n : ℕ) : lg ((2 : ℝ) ^ n) = (n : ℝ) := by
  rw [lg_pow, lg_two, mul_one]

private theorem lg_four_pow' (n : ℕ) : lg ((4 : ℝ) ^ n) = 2 * (n : ℝ) := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, lg_two_pow']
  push_cast; ring

private theorem lt_of_two_pow_lt' {k : ℕ} {X : ℝ} (h : (2 : ℝ) ^ k < X) : (k : ℝ) < lg X := by
  have h1 := lg_lt_lg (by positivity) h
  rwa [lg_two_pow'] at h1

private theorem lt_of_three_pow_lt' {b : ℕ} {X : ℝ} (h : (3 : ℝ) ^ b < X) :
    (b : ℝ) < (2 / 3 : ℝ) * lg X := by
  have h1 := lg_lt_lg (by positivity) h
  rw [lg_pow] at h1
  have h3g := lg_three_gt'
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hmul : (b : ℝ) * (3 / 2 : ℝ) ≤ (b : ℝ) * lg 3 := mul_le_mul_of_nonneg_left h3g.le hb0
  linarith only [h1, hmul]

private theorem lt_of_four_pow_lt' {a : ℕ} {X : ℝ} (h : (4 : ℝ) ^ a < X) :
    (a : ℝ) < (1 / 2 : ℝ) * lg X := by
  have h1 := lg_lt_lg (by positivity) h
  rw [lg_four_pow'] at h1
  linarith

private theorem lg_three_halves_pow_le' (k : ℕ) : lg ((3 / 2 : ℝ) ^ k) ≤ (3 / 5 : ℝ) * k := by
  rw [lg_pow]
  have h := lg_three_halves_lt'
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hmul : (k : ℝ) * lg (3 / 2 : ℝ) ≤ (k : ℝ) * (3 / 5 : ℝ) := mul_le_mul_of_nonneg_left h.le hk0
  linarith only [hmul]

private theorem lg_four_thirds_pow_le' (n : ℕ) : lg ((4 / 3 : ℝ) ^ n) ≤ (5 / 12 : ℝ) * n := by
  rw [lg_pow]
  have h := lg_four_thirds_lt'
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmul : (n : ℝ) * lg (4 / 3 : ℝ) ≤ (n : ℝ) * (5 / 12 : ℝ) := mul_le_mul_of_nonneg_left h.le hn0
  linarith only [hmul]

private theorem cutDen_pos_real' {x : ℕ} {w : List Circuit} (p : CircuitPath x w x) (ne : w ≠ []) :
    (0 : ℝ) < (cutDen w : ℝ) := by
  have hlt := closed_path_sign p ne
  have : 0 < cutDen w := by unfold cutDen; omega
  exact_mod_cast this

private theorem three_pow_lt_cycleU_mul_cutDen {x : ℕ} {w : List Circuit}
    (p : CircuitPath x w x) (ne : w ≠ []) :
    (3 : ℝ) ^ circuitOdds w < cycleU w * (cutDen w : ℝ) := by
  have hlt := closed_path_sign p ne
  have hDpos := cutDen_pos_real' p ne
  have h32 : (3 : ℝ) ^ circuitOdds w < (2 : ℝ) ^ circuitSteps w := by exact_mod_cast hlt
  have hU : cycleU w * (cutDen w : ℝ) = (2 : ℝ) ^ circuitSteps w := by
    rw [cycleU, div_mul_cancel₀ _ hDpos.ne']
  linarith

private theorem two_kl_ge' (k l : ℕ) (hl : 1 ≤ l) : 2 * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + l) := by
  have : 2 ^ (k + 1) ≤ 2 ^ (k + l) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at this
  have : (2 : ℝ) ^ k * 2 ≤ (2 : ℝ) ^ (k + l) := by exact_mod_cast this
  linarith

private theorem tail_one_bound' (n k l : ℕ) (hl : 1 ≤ l) :
    (3 : ℝ) ^ (n + k) ≤ (4 : ℝ) ^ n * (2 : ℝ) ^ (k + l) * (3 / 2 : ℝ) ^ k := by
  have h34 : (3 : ℝ) ^ n ≤ (4 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + l) := by
    have := two_kl_ge' k l hl; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
  calc (3 : ℝ) ^ (n + k) = (3 : ℝ) ^ n * ((2 : ℝ) ^ k * (3 / 2 : ℝ) ^ k) := by
        rw [pow_add, div_pow]; field_simp
    _ ≤ (4 : ℝ) ^ n * ((2 : ℝ) ^ (k + l) * (3 / 2 : ℝ) ^ k) := by gcongr
    _ = (4 : ℝ) ^ n * (2 : ℝ) ^ (k + l) * (3 / 2 : ℝ) ^ k := by ring

private theorem defect_pos_methodB_ratio {c : Circuit} (hpos : 0 < defectZ [c]) (hl : 1 ≤ c.fall) :
    (defectZ [c] : ℝ) < (2 : ℝ) ^ (c.rise + c.fall) * (3 / 2 : ℝ) ^ c.rise := by
  have hδ : (defectZ [c] : ℝ) < 2 * (3 : ℝ) ^ c.rise := by
    exact_mod_cast (defectZ_pos_bounds hpos).1
  calc (defectZ [c] : ℝ) < 2 * (3 : ℝ) ^ c.rise := hδ
    _ = (2 * (2 : ℝ) ^ c.rise) * (3 / 2 : ℝ) ^ c.rise := by rw [div_pow]; field_simp
    _ ≤ (2 : ℝ) ^ (c.rise + c.fall) * (3 / 2 : ℝ) ^ c.rise :=
        mul_le_mul_of_nonneg_right (two_kl_ge' c.rise c.fall hl) (by positivity)

private theorem four_pow_eq_two_mul' (m : ℕ) : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
  rw [pow_mul]; norm_num

private theorem four_pow_div_three' (m : ℕ) : (4 : ℝ) ^ m = (4 / 3 : ℝ) ^ m * (3 : ℝ) ^ m := by
  rw [div_pow, div_mul_cancel₀ _ (by positivity)]

/-- Helper: Method A cut on `(+, +, -, -)` (`c₁, c₂ > 0`, `c₃, c₄ ≤ 0`). -/
private theorem four_pert_cut_ppnn_methodA {n₁ n₂ n₃ n₄ x : ℕ} {c₁ c₂ c₃ c₄ : Circuit}
    (p : CircuitPath x (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) x)
    (hx : x ≠ 1)
    (h1 : 0 < defectZ [c₁]) (h2 : 0 < defectZ [c₂])
    (h3 : defectZ [c₃] ≤ 0) (h4 : defectZ [c₄] ≤ 0) :
    let w := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]
    (3 : ℝ) ^ n₁ < 4 * (4 / 3 : ℝ) ^ n₂ * cycleU w ∧
    (2 : ℝ) ^ c₁.rise < 8 * (4 / 3 : ℝ) ^ n₂ * cycleU w := by
  intro w
  have ne : w ≠ [] := by simp [w]
  have hDpos := cutDen_pos_real' p ne
  have hU1 := cycleU_gt_one p ne
  have h3U_mul := three_pow_lt_cycleU_mul_cutDen p ne
  let suf := c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄])
  have hw : w = ones n₁ ++ suf := by simp [w, suf, List.append_assoc]
  obtain ⟨-, h2D, hr⟩ := block_start_defect_and_rise (by rwa [← hw] : CircuitPath x (ones n₁ ++ suf) x) hx
  rw [← hw] at h2D hr
  obtain ⟨hδ1, h2s1⟩ := defectZ_pos_bounds h1
  obtain ⟨hδ2, -⟩ := defectZ_pos_bounds h2
  have hδ1r : (defectZ [c₁] : ℝ) < 2 * (3 : ℝ) ^ c₁.rise := by exact_mod_cast hδ1
  have h2s1r : (2 : ℝ) ^ (c₁.rise + c₁.fall) < 2 * (3 : ℝ) ^ c₁.rise := by exact_mod_cast h2s1
  have hδ2r : (defectZ [c₂] : ℝ) < 2 * (3 : ℝ) ^ c₂.rise := by exact_mod_cast hδ2
  have hδ3r : (defectZ [c₃] : ℝ) ≤ 0 := by exact_mod_cast h3
  have hδ4r : (defectZ [c₄] : ℝ) ≤ 0 := by exact_mod_cast h4
  have hKeq : circuitOdds w = n₁ + (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise) := by
    simp only [w, odds_append, odds_ones, show circuitOdds [c₁] = c₁.rise by simp [circuitOdds],
      show circuitOdds [c₂] = c₂.rise by simp [circuitOdds],
      show circuitOdds [c₃] = c₃.rise by simp [circuitOdds],
      show circuitOdds [c₄] = c₄.rise by simp [circuitOdds]]; omega
  have h3K : (3 : ℝ) ^ circuitOdds w = (3 : ℝ) ^ n₁ * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise) := by
    rw [hKeq, pow_add]
  have hsuf : (defectZ suf : ℝ) <
      6 * (4 / 3 : ℝ) ^ n₂ * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise) := by
    rw [show suf = c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) from rfl,
      four_pert_suffix_defect]
    push_cast
    have hd3 : (2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall) * (4 : ℝ) ^ (n₂ + n₃) *
        (3 : ℝ) ^ (n₄ + c₄.rise) * (defectZ [c₃] : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hδ3r
    have hd4 : (2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall) *
        (4 : ℝ) ^ (n₂ + n₃ + n₄) * (defectZ [c₄] : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hδ4r
    set P : ℝ := (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise)
    have ht1 : (3 : ℝ) ^ (n₂ + c₂.rise + n₃ + c₃.rise + n₄ + c₄.rise) * (defectZ [c₁] : ℝ) < 2 * P := by
      calc _ < (3 : ℝ) ^ (n₂ + c₂.rise + n₃ + c₃.rise + n₄ + c₄.rise) * (2 * (3 : ℝ) ^ c₁.rise) :=
            mul_lt_mul_of_pos_left hδ1r (by positivity)
        _ = 2 * P := by simp only [P, pow_add]; ring
    have ht2 : (2 : ℝ) ^ (c₁.rise + c₁.fall) * (4 : ℝ) ^ n₂ * (3 : ℝ) ^ (n₃ + c₃.rise + n₄ + c₄.rise) *
        (defectZ [c₂] : ℝ) < 4 * (4 / 3 : ℝ) ^ n₂ * P := by
      have hm := mul_lt_mul'' h2s1r hδ2r (by positivity) (by exact_mod_cast h2.le)
      calc _ = (4 : ℝ) ^ n₂ * (3 : ℝ) ^ (n₃ + c₃.rise + n₄ + c₄.rise) *
            ((2 : ℝ) ^ (c₁.rise + c₁.fall) * (defectZ [c₂] : ℝ)) := by ring
        _ < (4 : ℝ) ^ n₂ * (3 : ℝ) ^ (n₃ + c₃.rise + n₄ + c₄.rise) *
            ((2 * (3 : ℝ) ^ c₁.rise) * (2 * (3 : ℝ) ^ c₂.rise)) := mul_lt_mul_of_pos_left hm (by positivity)
        _ = 4 * (4 / 3 : ℝ) ^ n₂ * P := by rw [four_pow_div_three' n₂]; simp only [P, pow_add]; ring
    have hge1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ n₂ := one_le_pow₀ (by norm_num)
    have h2m : 2 * P ≤ 2 * (4 / 3 : ℝ) ^ n₂ * P := by
      have := mul_le_mul_of_nonneg_right hge1 (show (0 : ℝ) ≤ 2 * P by positivity); linarith only [this]
    linarith only [hd3, hd4, ht1, ht2, h2m]
  constructor
  · have h2Dr : 2 * (cutDen w : ℝ) ≤ (defectZ suf : ℝ) := by exact_mod_cast h2D
    have h1' : (2 * (cutDen w : ℝ)) * (3 : ℝ) ^ n₁ < (2 * (cutDen w : ℝ)) * (3 * (4 / 3 : ℝ) ^ n₂ * cycleU w) := by
      calc _ ≤ (defectZ suf : ℝ) * (3 : ℝ) ^ n₁ := mul_le_mul_of_nonneg_right h2Dr (by positivity)
        _ < (6 * (4 / 3 : ℝ) ^ n₂ * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise)) * (3 : ℝ) ^ n₁ :=
            mul_lt_mul_of_pos_right hsuf (by positivity)
        _ = 6 * (4 / 3 : ℝ) ^ n₂ * (3 : ℝ) ^ circuitOdds w := by rw [h3K]; ring
        _ < 6 * (4 / 3 : ℝ) ^ n₂ * (cycleU w * (cutDen w : ℝ)) := mul_lt_mul_of_pos_left h3U_mul (by positivity)
        _ = (2 * (cutDen w : ℝ)) * (3 * (4 / 3 : ℝ) ^ n₂ * cycleU w) := by ring
    have h2' := lt_of_mul_lt_mul_left h1' (by positivity)
    have hpos : (0 : ℝ) < (4 / 3 : ℝ) ^ n₂ * cycleU w := by positivity
    linarith only [h2', hpos]
  · have hrr : (cutDen w : ℝ) * ((2 : ℝ) ^ c₁.rise - 2) ≤ (3 : ℝ) ^ n₁ * (defectZ suf : ℝ) := by exact_mod_cast hr
    have h1' : (cutDen w : ℝ) * ((2 : ℝ) ^ c₁.rise - 2) < (cutDen w : ℝ) * (6 * (4 / 3 : ℝ) ^ n₂ * cycleU w) := by
      calc _ ≤ (3 : ℝ) ^ n₁ * (defectZ suf : ℝ) := hrr
        _ < (3 : ℝ) ^ n₁ * (6 * (4 / 3 : ℝ) ^ n₂ * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise)) :=
            mul_lt_mul_of_pos_left hsuf (by positivity)
        _ = 6 * (4 / 3 : ℝ) ^ n₂ * (3 : ℝ) ^ circuitOdds w := by rw [h3K]; ring
        _ < 6 * (4 / 3 : ℝ) ^ n₂ * (cycleU w * (cutDen w : ℝ)) := mul_lt_mul_of_pos_left h3U_mul (by positivity)
        _ = (cutDen w : ℝ) * (6 * (4 / 3 : ℝ) ^ n₂ * cycleU w) := by ring
    have h2' := lt_of_mul_lt_mul_left h1' hDpos.le
    have hge1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ n₂ := one_le_pow₀ (by norm_num)
    have hprod1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ n₂ * cycleU w := one_le_mul_of_one_le_of_one_le hge1 hU1.le
    linarith only [h2', hprod1]

/-- Helper: Mixed Method A + B cut on `(+, -, -, +)` (`c₁, c₄ > 0`, `c₂, c₃ ≤ 0`) given
the prior rise bound `2^{c₄.rise} < 8 * (4/3)^{n₁} * U`. -/
private theorem four_pert_cut_pnnp_mixed {n₁ n₂ n₃ n₄ x : ℕ} {c₁ c₂ c₃ c₄ : Circuit}
    (p : CircuitPath x (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) x)
    (hx : x ≠ 1)
    (h1 : 0 < defectZ [c₁]) (h2 : defectZ [c₂] ≤ 0)
    (h3 : defectZ [c₃] ≤ 0) (h4 : 0 < defectZ [c₄])
    (hk4_pow : (2 : ℝ) ^ c₄.rise < 8 * (4 / 3 : ℝ) ^ n₁ *
      cycleU (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄])) :
    let L := lg (cycleU (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]))
    (n₁ : ℝ) < (16 / 15 : ℝ) * L + 6 / 5 ∧
    (c₁.rise : ℝ) < 3 + L + (3 / 5 : ℝ) * (c₄.rise : ℝ) := by
  let w := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]
  change (n₁ : ℝ) < (16 / 15 : ℝ) * lg (cycleU w) + 6 / 5 ∧
    (c₁.rise : ℝ) < 3 + lg (cycleU w) + (3 / 5 : ℝ) * (c₄.rise : ℝ)
  have ne : w ≠ [] := by simp [w]
  have hv : ValidWord w := dpath_valid (dpath_one_iff.mpr p)
  have hl4 : 1 ≤ c₄.fall := (hv c₄ (by simp [w])).2
  have hDpos := cutDen_pos_real' p ne
  have hU1 := cycleU_gt_one p ne
  have h3U_mul := three_pow_lt_cycleU_mul_cutDen p ne
  set U : ℝ := cycleU w
  set L : ℝ := lg U
  have h2S_U : (2 : ℝ) ^ circuitSteps w = U * (cutDen w : ℝ) := by
    rw [show U = (2 : ℝ) ^ circuitSteps w / (cutDen w : ℝ) from rfl, div_mul_cancel₀ _ hDpos.ne']
  let suf := c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄])
  have hw : w = ones n₁ ++ suf := by simp [w, suf, List.append_assoc]
  obtain ⟨-, h2D, hr⟩ := block_start_defect_and_rise (by rwa [← hw] : CircuitPath x (ones n₁ ++ suf) x) hx
  rw [← hw] at h2D hr
  have hδ1r : (defectZ [c₁] : ℝ) < 2 * (3 : ℝ) ^ c₁.rise := by exact_mod_cast (defectZ_pos_bounds h1).1
  have hδ2r : (defectZ [c₂] : ℝ) ≤ 0 := by exact_mod_cast h2
  have hδ3r : (defectZ [c₃] : ℝ) ≤ 0 := by exact_mod_cast h3
  have hrat4 := defect_pos_methodB_ratio h4 hl4
  have h3K : (3 : ℝ) ^ circuitOdds w = (3 : ℝ) ^ n₁ * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise) := by
    have hKeq : circuitOdds w = n₁ + (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise) := by
      simp only [w, odds_append, odds_ones, show circuitOdds [c₁] = c₁.rise by simp [circuitOdds],
        show circuitOdds [c₂] = c₂.rise by simp [circuitOdds],
        show circuitOdds [c₃] = c₃.rise by simp [circuitOdds],
        show circuitOdds [c₄] = c₄.rise by simp [circuitOdds]]; omega
    rw [hKeq, pow_add]
  have h2S : (2 : ℝ) ^ circuitSteps w =
      (4 : ℝ) ^ n₁ * (2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall) *
      (4 : ℝ) ^ (n₂ + n₃ + n₄) * (2 : ℝ) ^ (c₄.rise + c₄.fall) := by
    have hSeq : circuitSteps w = 2 * n₁ + (c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall) +
        2 * (n₂ + n₃ + n₄) + (c₄.rise + c₄.fall) := by
      simp only [w, steps_append, steps_ones,
        show circuitSteps [c₁] = c₁.rise + c₁.fall by simp [circuitSteps],
        show circuitSteps [c₂] = c₂.rise + c₂.fall by simp [circuitSteps],
        show circuitSteps [c₃] = c₃.rise + c₃.fall by simp [circuitSteps],
        show circuitSteps [c₄] = c₄.rise + c₄.fall by simp [circuitSteps]]; omega
    rw [hSeq, pow_add, pow_add, pow_add, ← four_pow_eq_two_mul' n₁, ← four_pow_eq_two_mul' (n₂ + n₃ + n₄)]
  have hsuf : (defectZ suf : ℝ) <
      2 * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise) +
      (2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall) * (4 : ℝ) ^ (n₂ + n₃ + n₄) *
        ((2 : ℝ) ^ (c₄.rise + c₄.fall) * (3 / 2 : ℝ) ^ c₄.rise) := by
    rw [show suf = c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) from rfl,
      four_pert_suffix_defect]
    push_cast
    have hd2 : (2 : ℝ) ^ (c₁.rise + c₁.fall) * (4 : ℝ) ^ n₂ * (3 : ℝ) ^ (n₃ + c₃.rise + n₄ + c₄.rise) *
        (defectZ [c₂] : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hδ2r
    have hd3 : (2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall) * (4 : ℝ) ^ (n₂ + n₃) *
        (3 : ℝ) ^ (n₄ + c₄.rise) * (defectZ [c₃] : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hδ3r
    have ht1 : (3 : ℝ) ^ (n₂ + c₂.rise + n₃ + c₃.rise + n₄ + c₄.rise) * (defectZ [c₁] : ℝ) <
        2 * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise) := by
      calc _ < (3 : ℝ) ^ (n₂ + c₂.rise + n₃ + c₃.rise + n₄ + c₄.rise) * (2 * (3 : ℝ) ^ c₁.rise) :=
            mul_lt_mul_of_pos_left hδ1r (by positivity)
        _ = 2 * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise) := by
            rw [show n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise =
              (n₂ + c₂.rise + n₃ + c₃.rise + n₄ + c₄.rise) + c₁.rise by omega, pow_add]; ring
    have ht4 := mul_lt_mul_of_pos_left hrat4
      (show (0 : ℝ) < (2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall) *
        (4 : ℝ) ^ (n₂ + n₃ + n₄) by positivity)
    linarith only [hd2, hd3, ht1, ht4]
  constructor
  · have hcut : 2 < 2 * U / (3 : ℝ) ^ n₁ + U * (3 / 2 : ℝ) ^ c₄.rise / (4 : ℝ) ^ n₁ := by
      have h2Dr : 2 * (cutDen w : ℝ) ≤ (defectZ suf : ℝ) := by exact_mod_cast h2D
      have hA : 2 * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise) <
          2 * U * (cutDen w : ℝ) / (3 : ℝ) ^ n₁ := by
        rw [lt_div_iff₀ (by positivity)]
        calc 2 * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise) * (3 : ℝ) ^ n₁
            = 2 * (3 : ℝ) ^ circuitOdds w := by rw [h3K]; ring
          _ < 2 * U * (cutDen w : ℝ) := by linarith only [h3U_mul]
      have hB : (2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall) * (4 : ℝ) ^ (n₂ + n₃ + n₄) *
          ((2 : ℝ) ^ (c₄.rise + c₄.fall) * (3 / 2 : ℝ) ^ c₄.rise) =
          U * (cutDen w : ℝ) * (3 / 2 : ℝ) ^ c₄.rise / (4 : ℝ) ^ n₁ := by
        rw [eq_div_iff (by positivity), ← h2S_U, h2S]; ring
      have hcomb : 2 * (cutDen w : ℝ) <
          (2 * U / (3 : ℝ) ^ n₁ + U * (3 / 2 : ℝ) ^ c₄.rise / (4 : ℝ) ^ n₁) * (cutDen w : ℝ) := by
        have hmid : 2 * (cutDen w : ℝ) < 2 * U * (cutDen w : ℝ) / (3 : ℝ) ^ n₁ +
            U * (cutDen w : ℝ) * (3 / 2 : ℝ) ^ c₄.rise / (4 : ℝ) ^ n₁ := by linarith only [h2Dr, hsuf, hA, hB]
        have hring : (2 * U / (3 : ℝ) ^ n₁ + U * (3 / 2 : ℝ) ^ c₄.rise / (4 : ℝ) ^ n₁) * (cutDen w : ℝ) =
            2 * U * (cutDen w : ℝ) / (3 : ℝ) ^ n₁ + U * (cutDen w : ℝ) * (3 / 2 : ℝ) ^ c₄.rise / (4 : ℝ) ^ n₁ := by ring
        linarith only [hmid, hring]
      exact lt_of_mul_lt_mul_right hcomb hDpos.le
    have hunif : (3 : ℝ) ^ (5 * n₁) < 512 * U ^ 8 := by
      have hsplit : 1 < 2 * U / (3 : ℝ) ^ n₁ ∨ 1 < U * (3 / 2 : ℝ) ^ c₄.rise / (4 : ℝ) ^ n₁ := by
        by_contra h; push Not at h; linarith only [h, hcut]
      rcases hsplit with ha | hb
      · have h3lt : (3 : ℝ) ^ n₁ < 2 * U := (one_lt_div (by positivity)).mp ha
        have h5 := pow_lt_pow_left₀ h3lt (by positivity) (by decide : 5 ≠ 0)
        rw [← pow_mul, mul_comm n₁ 5, mul_pow] at h5
        have hU58 : U ^ 5 ≤ U ^ 8 := pow_le_pow_right₀ hU1.le (by decide)
        have hpos : (0 : ℝ) < U ^ 5 := by positivity
        linarith only [h5, hU58, hpos]
      · have h4lt : (4 : ℝ) ^ n₁ < U * (3 / 2 : ℝ) ^ c₄.rise := (one_lt_div (by positivity)).mp hb
        have h5 := pow_lt_pow_left₀ h4lt (by positivity) (by decide : 5 ≠ 0)
        rw [mul_pow, ← pow_mul, ← pow_mul] at h5
        have h32_23 : (3 / 2 : ℝ) ^ (c₄.rise * 5) ≤ (2 : ℝ) ^ (c₄.rise * 3) := by
          rw [mul_comm c₄.rise 5, mul_comm c₄.rise 3, pow_mul, pow_mul]
          exact pow_le_pow_left₀ (by positivity) (by norm_num) c₄.rise
        have h2k3 : (2 : ℝ) ^ (c₄.rise * 3) < (8 * (4 / 3 : ℝ) ^ n₁ * U) ^ 3 := by
          rw [pow_mul]; exact pow_lt_pow_left₀ hk4_pow (by positivity) (by decide : 3 ≠ 0)
        have h4_5 : (4 : ℝ) ^ (n₁ * 5) < 512 * (4 / 3 : ℝ) ^ (3 * n₁) * U ^ 8 := by
          have hstep1 := h5.trans_le (mul_le_mul_of_nonneg_left h32_23 (by positivity))
          have hstep2 := hstep1.trans (mul_lt_mul_of_pos_left h2k3 (by positivity))
          have hrhs : U ^ 5 * (8 * (4 / 3 : ℝ) ^ n₁ * U) ^ 3 = 512 * (4 / 3 : ℝ) ^ (3 * n₁) * U ^ 8 := by
            rw [mul_pow, mul_pow, ← pow_mul, mul_comm n₁ 3]; ring
          rwa [hrhs] at hstep2
        have h432 : (432 : ℝ) ^ n₁ * (4 / 3 : ℝ) ^ (3 * n₁) = (4 : ℝ) ^ (n₁ * 5) := by
          rw [mul_comm n₁ 5, pow_mul, pow_mul, ← mul_pow]; norm_num
        rw [← h432] at h4_5
        have h432_lt : (432 : ℝ) ^ n₁ < 512 * U ^ 8 :=
          lt_of_mul_lt_mul_right (by linarith only [h4_5] : (432 : ℝ) ^ n₁ * (4 / 3 : ℝ) ^ (3 * n₁) <
            (512 * U ^ 8) * (4 / 3 : ℝ) ^ (3 * n₁)) (by positivity)
        have h243 : (3 : ℝ) ^ (5 * n₁) ≤ (432 : ℝ) ^ n₁ := by
          rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by norm_num) n₁
        linarith only [h243, h432_lt]
    have h := lg_lt_lg (by positivity) hunif
    rw [lg_pow, lg_mul (by norm_num) (by positivity), show (512 : ℝ) = (2 : ℝ) ^ 9 by norm_num,
      lg_two_pow', lg_pow] at h
    have hmul : (5 * (n₁ : ℝ)) * (3 / 2 : ℝ) ≤ (5 * (n₁ : ℝ)) * lg 3 :=
      mul_le_mul_of_nonneg_left lg_three_gt'.le (by positivity)
    push_cast at h; linarith only [h, hmul]
  · have hrr : (cutDen w : ℝ) * ((2 : ℝ) ^ c₁.rise - 2) ≤ (3 : ℝ) ^ n₁ * (defectZ suf : ℝ) := by exact_mod_cast hr
    have h34 : (3 : ℝ) ^ n₁ ≤ (4 : ℝ) ^ n₁ := pow_le_pow_left₀ (by norm_num) (by norm_num) n₁
    have htermB : (3 : ℝ) ^ n₁ * ((2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall) *
        (4 : ℝ) ^ (n₂ + n₃ + n₄) * ((2 : ℝ) ^ (c₄.rise + c₄.fall) * (3 / 2 : ℝ) ^ c₄.rise)) ≤
        U * (cutDen w : ℝ) * (3 / 2 : ℝ) ^ c₄.rise := by
      rw [← h2S_U, h2S]
      have hm := mul_le_mul_of_nonneg_right h34 (show (0 : ℝ) ≤
        (2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall) *
        (4 : ℝ) ^ (n₂ + n₃ + n₄) * ((2 : ℝ) ^ (c₄.rise + c₄.fall) * (3 / 2 : ℝ) ^ c₄.rise) by positivity)
      linarith only [hm]
    have h1' : (cutDen w : ℝ) * ((2 : ℝ) ^ c₁.rise - 2) <
        2 * U * (cutDen w : ℝ) + U * (cutDen w : ℝ) * (3 / 2 : ℝ) ^ c₄.rise := by
      calc _ ≤ (3 : ℝ) ^ n₁ * (defectZ suf : ℝ) := hrr
        _ < (3 : ℝ) ^ n₁ * (2 * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise) +
              (2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall) * (4 : ℝ) ^ (n₂ + n₃ + n₄) *
                ((2 : ℝ) ^ (c₄.rise + c₄.fall) * (3 / 2 : ℝ) ^ c₄.rise)) := mul_lt_mul_of_pos_left hsuf (by positivity)
        _ = 2 * (3 : ℝ) ^ circuitOdds w + (3 : ℝ) ^ n₁ *
              ((2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall) * (4 : ℝ) ^ (n₂ + n₃ + n₄) *
                ((2 : ℝ) ^ (c₄.rise + c₄.fall) * (3 / 2 : ℝ) ^ c₄.rise)) := by rw [h3K]; ring
        _ < 2 * U * (cutDen w : ℝ) + U * (cutDen w : ℝ) * (3 / 2 : ℝ) ^ c₄.rise := by linarith only [h3U_mul, htermB]
    have h2' := lt_of_mul_lt_mul_left (by linarith only [h1'] : (cutDen w : ℝ) * ((2 : ℝ) ^ c₁.rise - 2) <
      (cutDen w : ℝ) * (2 * U + U * (3 / 2 : ℝ) ^ c₄.rise)) hDpos.le
    have hUle : U ≤ U * (3 / 2 : ℝ) ^ c₄.rise := le_mul_of_one_le_right (by linarith only [hU1]) (one_le_pow₀ (by norm_num))
    have h2k : (2 : ℝ) ^ c₁.rise < 8 * U * (3 / 2 : ℝ) ^ c₄.rise := by linarith only [h2', hUle, hU1]
    have h := lt_of_two_pow_lt' h2k
    rw [lg_mul (by positivity) (by positivity), lg_mul (by norm_num) (by linarith only [hU1]),
      show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, lg_two_pow'] at h
    have h32 := lg_three_halves_pow_le' c₄.rise
    norm_num at h; linarith only [h, h32]

/-- Helper: Method B cut on `(-, -, +, +)` (`c₁, c₂ ≤ 0`, `c₃, c₄ > 0`). -/
private theorem four_pert_cut_nnpp_methodB {n₁ n₂ n₃ n₄ x : ℕ} {c₁ c₂ c₃ c₄ : Circuit}
    (p : CircuitPath x (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) x)
    (hx : x ≠ 1)
    (h1 : defectZ [c₁] ≤ 0) (h2 : defectZ [c₂] ≤ 0)
    (h3 : 0 < defectZ [c₃]) (h4 : 0 < defectZ [c₄]) :
    let L := lg (cycleU (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]))
    (n₁ : ℝ) < (1 / 2 : ℝ) * (L + (3 / 5 : ℝ) * ((c₃.rise : ℝ) + c₄.rise)) ∧
    (c₁.rise : ℝ) < 2 + L + (3 / 5 : ℝ) * ((c₃.rise : ℝ) + c₄.rise) := by
  let w := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]
  change (n₁ : ℝ) < (1 / 2 : ℝ) * (lg (cycleU w) + (3 / 5 : ℝ) * ((c₃.rise : ℝ) + c₄.rise)) ∧
    (c₁.rise : ℝ) < 2 + lg (cycleU w) + (3 / 5 : ℝ) * ((c₃.rise : ℝ) + c₄.rise)
  have ne : w ≠ [] := by simp [w]
  have hv : ValidWord w := dpath_valid (dpath_one_iff.mpr p)
  have hl3 : 1 ≤ c₃.fall := (hv c₃ (by simp [w])).2
  have hl4 : 1 ≤ c₄.fall := (hv c₄ (by simp [w])).2
  have hDpos := cutDen_pos_real' p ne
  have hU1 := cycleU_gt_one p ne
  set U : ℝ := cycleU w
  have h2S_U : (2 : ℝ) ^ circuitSteps w = U * (cutDen w : ℝ) := by
    rw [show U = (2 : ℝ) ^ circuitSteps w / (cutDen w : ℝ) from rfl, div_mul_cancel₀ _ hDpos.ne']
  let suf := c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄])
  have hw : w = ones n₁ ++ suf := by simp [w, suf, List.append_assoc]
  obtain ⟨-, h2D, hr⟩ := block_start_defect_and_rise (by rwa [← hw] : CircuitPath x (ones n₁ ++ suf) x) hx
  rw [← hw] at h2D hr
  have h2S : (2 : ℝ) ^ circuitSteps w =
      (4 : ℝ) ^ n₁ * (2 : ℝ) ^ (c₁.rise + c₁.fall) * (4 : ℝ) ^ n₂ * (2 : ℝ) ^ (c₂.rise + c₂.fall) *
      (4 : ℝ) ^ n₃ * (2 : ℝ) ^ (c₃.rise + c₃.fall) * (4 : ℝ) ^ n₄ * (2 : ℝ) ^ (c₄.rise + c₄.fall) := by
    have hSeq : circuitSteps w = 2 * n₁ + (c₁.rise + c₁.fall) + 2 * n₂ + (c₂.rise + c₂.fall) +
        2 * n₃ + (c₃.rise + c₃.fall) + 2 * n₄ + (c₄.rise + c₄.fall) := by
      simp only [w, steps_append, steps_ones,
        show circuitSteps [c₁] = c₁.rise + c₁.fall by simp [circuitSteps],
        show circuitSteps [c₂] = c₂.rise + c₂.fall by simp [circuitSteps],
        show circuitSteps [c₃] = c₃.rise + c₃.fall by simp [circuitSteps],
        show circuitSteps [c₄] = c₄.rise + c₄.fall by simp [circuitSteps]]
    rw [hSeq, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add,
      ← four_pow_eq_two_mul' n₁, ← four_pow_eq_two_mul' n₂,
      ← four_pow_eq_two_mul' n₃, ← four_pow_eq_two_mul' n₄]
  have hsuf : (4 : ℝ) ^ n₁ * (defectZ suf : ℝ) <
      2 * (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise) := by
    rw [show suf = c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) from rfl,
      four_pert_suffix_defect]
    push_cast
    have hd1 : (4 : ℝ) ^ n₁ * ((3 : ℝ) ^ (n₂ + c₂.rise + n₃ + c₃.rise + n₄ + c₄.rise) * (defectZ [c₁] : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by exact_mod_cast h1))
    have hd2 : (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (c₁.rise + c₁.fall) * (4 : ℝ) ^ n₂ *
        (3 : ℝ) ^ (n₃ + c₃.rise + n₄ + c₄.rise) * (defectZ [c₂] : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by exact_mod_cast h2))
    have htail4 := tail_one_bound' n₄ c₄.rise c₄.fall hl4
    have hrat3 := defect_pos_methodB_ratio h3 hl3
    have hrat4 := defect_pos_methodB_ratio h4 hl4
    have ht3 : (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall) * (4 : ℝ) ^ (n₂ + n₃) *
        (3 : ℝ) ^ (n₄ + c₄.rise) * (defectZ [c₃] : ℝ)) < (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise) := by
      have hm := (mul_le_mul_of_nonneg_right htail4 (by exact_mod_cast h3.le : (0 : ℝ) ≤ defectZ [c₃])).trans_lt
        (mul_lt_mul_of_pos_left hrat3 (by positivity))
      calc _ = (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall) * (4 : ℝ) ^ (n₂ + n₃)) *
            ((3 : ℝ) ^ (n₄ + c₄.rise) * (defectZ [c₃] : ℝ)) := by ring
        _ < (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall) * (4 : ℝ) ^ (n₂ + n₃)) *
            (((4 : ℝ) ^ n₄ * (2 : ℝ) ^ (c₄.rise + c₄.fall) * (3 / 2 : ℝ) ^ c₄.rise) *
              ((2 : ℝ) ^ (c₃.rise + c₃.fall) * (3 / 2 : ℝ) ^ c₃.rise)) := mul_lt_mul_of_pos_left hm (by positivity)
        _ = (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise) := by
            rw [h2S, show c₁.rise + c₁.fall + c₂.rise + c₂.fall = (c₁.rise + c₁.fall) + (c₂.rise + c₂.fall) by omega,
              pow_add, pow_add, pow_add]; ring
    have ht4 : (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall) *
        (4 : ℝ) ^ (n₂ + n₃ + n₄) * (defectZ [c₄] : ℝ)) < (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise) := by
      have hge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ c₃.rise := one_le_pow₀ (by norm_num)
      calc _ < (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall) *
            (4 : ℝ) ^ (n₂ + n₃ + n₄) * ((2 : ℝ) ^ (c₄.rise + c₄.fall) * (3 / 2 : ℝ) ^ c₄.rise)) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hrat4 (by positivity)) (by positivity)
        _ = (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ c₄.rise := by
            rw [h2S, show c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall =
              (c₁.rise + c₁.fall) + (c₂.rise + c₂.fall) + (c₃.rise + c₃.fall) by omega,
              pow_add, pow_add, pow_add, pow_add]; ring
        _ ≤ (2 : ℝ) ^ circuitSteps w * ((3 / 2 : ℝ) ^ c₃.rise * (3 / 2 : ℝ) ^ c₄.rise) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hge1) (by positivity)
        _ = (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise) := by rw [pow_add]
    linarith only [hd1, hd2, ht3, ht4]
  have h2Dr : 2 * (cutDen w : ℝ) ≤ (defectZ suf : ℝ) := by exact_mod_cast h2D
  constructor
  · have h4lt : (4 : ℝ) ^ n₁ < U * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise) := by
      have h1' : (2 * (cutDen w : ℝ)) * (4 : ℝ) ^ n₁ <
          (2 * (cutDen w : ℝ)) * (U * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise)) := by
        calc _ = (4 : ℝ) ^ n₁ * (2 * (cutDen w : ℝ)) := by ring
          _ ≤ (4 : ℝ) ^ n₁ * (defectZ suf : ℝ) := mul_le_mul_of_nonneg_left h2Dr (by positivity)
          _ < 2 * (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise) := hsuf
          _ = (2 * (cutDen w : ℝ)) * (U * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise)) := by rw [h2S_U]; ring
      exact lt_of_mul_lt_mul_left h1' (by positivity)
    have h := lt_of_four_pow_lt' h4lt
    rw [lg_mul (by linarith only [hU1]) (by positivity)] at h
    have h32 := lg_three_halves_pow_le' (c₃.rise + c₄.rise)
    push_cast at h32; linarith only [h, h32]
  · have hrr : (cutDen w : ℝ) * ((2 : ℝ) ^ c₁.rise - 2) ≤ (3 : ℝ) ^ n₁ * (defectZ suf : ℝ) := by exact_mod_cast hr
    have h34 : (3 : ℝ) ^ n₁ ≤ (4 : ℝ) ^ n₁ := pow_le_pow_left₀ (by norm_num) (by norm_num) n₁
    have h2lt : (2 : ℝ) ^ c₁.rise < 4 * U * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise) := by
      have h1' : (cutDen w : ℝ) * ((2 : ℝ) ^ c₁.rise - 2) <
          (cutDen w : ℝ) * (2 * U * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise)) := by
        calc _ ≤ (3 : ℝ) ^ n₁ * (defectZ suf : ℝ) := hrr
          _ ≤ (4 : ℝ) ^ n₁ * (defectZ suf : ℝ) := mul_le_mul_of_nonneg_right h34 (by linarith only [h2Dr, hDpos])
          _ < 2 * (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise) := hsuf
          _ = (cutDen w : ℝ) * (2 * U * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise)) := by rw [h2S_U]; ring
      have h2' := lt_of_mul_lt_mul_left h1' hDpos.le
      have hprod1 : (1 : ℝ) ≤ U * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise) :=
        one_le_mul_of_one_le_of_one_le hU1.le (one_le_pow₀ (by norm_num))
      linarith only [h2', hprod1]
    have h := lt_of_two_pow_lt' h2lt
    rw [lg_mul (by positivity) (by positivity), lg_mul (by norm_num) (by linarith only [hU1]),
      show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, lg_two_pow'] at h
    have h32 := lg_three_halves_pow_le' (c₃.rise + c₄.rise)
    push_cast at h32; norm_num at h; linarith only [h, h32]

/-- Helper: Method B cut on `(-, +, +, -)` (`c₁, c₄ ≤ 0`, `c₂, c₃ > 0`). -/
private theorem four_pert_cut_nppn_methodB {n₁ n₂ n₃ n₄ x : ℕ} {c₁ c₂ c₃ c₄ : Circuit}
    (p : CircuitPath x (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) x)
    (hx : x ≠ 1)
    (h1 : defectZ [c₁] ≤ 0) (h2 : 0 < defectZ [c₂])
    (h3 : 0 < defectZ [c₃]) (h4 : defectZ [c₄] ≤ 0) :
    let L := lg (cycleU (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]))
    (n₁ : ℝ) < (1 / 2 : ℝ) * (L + (3 / 5 : ℝ) * ((c₂.rise : ℝ) + c₃.rise + c₄.rise)) ∧
    (c₁.rise : ℝ) < 2 + L + (3 / 5 : ℝ) * ((c₂.rise : ℝ) + c₃.rise + c₄.rise) := by
  let w := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]
  change (n₁ : ℝ) < (1 / 2 : ℝ) * (lg (cycleU w) + (3 / 5 : ℝ) * ((c₂.rise : ℝ) + c₃.rise + c₄.rise)) ∧
    (c₁.rise : ℝ) < 2 + lg (cycleU w) + (3 / 5 : ℝ) * ((c₂.rise : ℝ) + c₃.rise + c₄.rise)
  have ne : w ≠ [] := by simp [w]
  have hv : ValidWord w := dpath_valid (dpath_one_iff.mpr p)
  have hl2 : 1 ≤ c₂.fall := (hv c₂ (by simp [w])).2
  have hl3 : 1 ≤ c₃.fall := (hv c₃ (by simp [w])).2
  have hl4 : 1 ≤ c₄.fall := (hv c₄ (by simp [w])).2
  have hDpos := cutDen_pos_real' p ne
  have hU1 := cycleU_gt_one p ne
  set U : ℝ := cycleU w
  have h2S_U : (2 : ℝ) ^ circuitSteps w = U * (cutDen w : ℝ) := by
    rw [show U = (2 : ℝ) ^ circuitSteps w / (cutDen w : ℝ) from rfl, div_mul_cancel₀ _ hDpos.ne']
  let suf := c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄])
  have hw : w = ones n₁ ++ suf := by simp [w, suf, List.append_assoc]
  obtain ⟨-, h2D, hr⟩ := block_start_defect_and_rise (by rwa [← hw] : CircuitPath x (ones n₁ ++ suf) x) hx
  rw [← hw] at h2D hr
  have h2S : (2 : ℝ) ^ circuitSteps w =
      (4 : ℝ) ^ n₁ * (2 : ℝ) ^ (c₁.rise + c₁.fall) * (4 : ℝ) ^ n₂ * (2 : ℝ) ^ (c₂.rise + c₂.fall) *
      (4 : ℝ) ^ n₃ * (2 : ℝ) ^ (c₃.rise + c₃.fall) * (4 : ℝ) ^ n₄ * (2 : ℝ) ^ (c₄.rise + c₄.fall) := by
    have hSeq : circuitSteps w = 2 * n₁ + (c₁.rise + c₁.fall) + 2 * n₂ + (c₂.rise + c₂.fall) +
        2 * n₃ + (c₃.rise + c₃.fall) + 2 * n₄ + (c₄.rise + c₄.fall) := by
      simp only [w, steps_append, steps_ones,
        show circuitSteps [c₁] = c₁.rise + c₁.fall by simp [circuitSteps],
        show circuitSteps [c₂] = c₂.rise + c₂.fall by simp [circuitSteps],
        show circuitSteps [c₃] = c₃.rise + c₃.fall by simp [circuitSteps],
        show circuitSteps [c₄] = c₄.rise + c₄.fall by simp [circuitSteps]]
    rw [hSeq, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add,
      ← four_pow_eq_two_mul' n₁, ← four_pow_eq_two_mul' n₂,
      ← four_pow_eq_two_mul' n₃, ← four_pow_eq_two_mul' n₄]
  have hsuf : (4 : ℝ) ^ n₁ * (defectZ suf : ℝ) <
      2 * (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise) := by
    rw [show suf = c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) from rfl,
      four_pert_suffix_defect]
    push_cast
    have hd1 : (4 : ℝ) ^ n₁ * ((3 : ℝ) ^ (n₂ + c₂.rise + n₃ + c₃.rise + n₄ + c₄.rise) * (defectZ [c₁] : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by exact_mod_cast h1))
    have hd4 : (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall) *
        (4 : ℝ) ^ (n₂ + n₃ + n₄) * (defectZ [c₄] : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by exact_mod_cast h4))
    have htail3 := tail_one_bound' n₃ c₃.rise c₃.fall hl3
    have htail4 := tail_one_bound' n₄ c₄.rise c₄.fall hl4
    have htail34 : (3 : ℝ) ^ (n₃ + c₃.rise + n₄ + c₄.rise) ≤
        (4 : ℝ) ^ n₃ * (2 : ℝ) ^ (c₃.rise + c₃.fall) * (4 : ℝ) ^ n₄ * (2 : ℝ) ^ (c₄.rise + c₄.fall) *
          (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise) := by
      have hm := mul_le_mul htail3 htail4 (by positivity) (by positivity)
      have hL : (3 : ℝ) ^ (n₃ + c₃.rise + n₄ + c₄.rise) = (3 : ℝ) ^ (n₃ + c₃.rise) * (3 : ℝ) ^ (n₄ + c₄.rise) := by
        rw [show n₃ + c₃.rise + n₄ + c₄.rise = (n₃ + c₃.rise) + (n₄ + c₄.rise) by omega, pow_add]
      have hR : ((4 : ℝ) ^ n₃ * (2 : ℝ) ^ (c₃.rise + c₃.fall) * (3 / 2 : ℝ) ^ c₃.rise) *
          ((4 : ℝ) ^ n₄ * (2 : ℝ) ^ (c₄.rise + c₄.fall) * (3 / 2 : ℝ) ^ c₄.rise) =
          (4 : ℝ) ^ n₃ * (2 : ℝ) ^ (c₃.rise + c₃.fall) * (4 : ℝ) ^ n₄ * (2 : ℝ) ^ (c₄.rise + c₄.fall) *
            (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise) := by rw [pow_add]; ring
      linarith only [hm, hL, hR]
    have hrat2 := defect_pos_methodB_ratio h2 hl2
    have hrat3 := defect_pos_methodB_ratio h3 hl3
    have ht2 : (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (c₁.rise + c₁.fall) * (4 : ℝ) ^ n₂ *
        (3 : ℝ) ^ (n₃ + c₃.rise + n₄ + c₄.rise) * (defectZ [c₂] : ℝ)) <
        (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise) := by
      have hm := (mul_le_mul_of_nonneg_right htail34 (by exact_mod_cast h2.le : (0 : ℝ) ≤ defectZ [c₂])).trans_lt
        (mul_lt_mul_of_pos_left hrat2 (by positivity))
      calc _ = (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (c₁.rise + c₁.fall) * (4 : ℝ) ^ n₂) *
            ((3 : ℝ) ^ (n₃ + c₃.rise + n₄ + c₄.rise) * (defectZ [c₂] : ℝ)) := by ring
        _ < (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (c₁.rise + c₁.fall) * (4 : ℝ) ^ n₂) *
            (((4 : ℝ) ^ n₃ * (2 : ℝ) ^ (c₃.rise + c₃.fall) * (4 : ℝ) ^ n₄ * (2 : ℝ) ^ (c₄.rise + c₄.fall) *
              (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise)) * ((2 : ℝ) ^ (c₂.rise + c₂.fall) * (3 / 2 : ℝ) ^ c₂.rise)) :=
            mul_lt_mul_of_pos_left hm (by positivity)
        _ = (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise) := by
            rw [h2S, show c₂.rise + c₃.rise + c₄.rise = c₂.rise + (c₃.rise + c₄.rise) by omega,
              pow_add (3 / 2 : ℝ) c₂.rise (c₃.rise + c₄.rise)]; ring
    have ht3 : (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall) * (4 : ℝ) ^ (n₂ + n₃) *
        (3 : ℝ) ^ (n₄ + c₄.rise) * (defectZ [c₃] : ℝ)) <
        (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise) := by
      have hm := (mul_le_mul_of_nonneg_right htail4 (by exact_mod_cast h3.le : (0 : ℝ) ≤ defectZ [c₃])).trans_lt
        (mul_lt_mul_of_pos_left hrat3 (by positivity))
      have hge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ c₂.rise := one_le_pow₀ (by norm_num)
      calc _ = (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall) * (4 : ℝ) ^ (n₂ + n₃)) *
            ((3 : ℝ) ^ (n₄ + c₄.rise) * (defectZ [c₃] : ℝ)) := by ring
        _ < (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall) * (4 : ℝ) ^ (n₂ + n₃)) *
            (((4 : ℝ) ^ n₄ * (2 : ℝ) ^ (c₄.rise + c₄.fall) * (3 / 2 : ℝ) ^ c₄.rise) *
              ((2 : ℝ) ^ (c₃.rise + c₃.fall) * (3 / 2 : ℝ) ^ c₃.rise)) := mul_lt_mul_of_pos_left hm (by positivity)
        _ = (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise) := by
            rw [h2S, show c₁.rise + c₁.fall + c₂.rise + c₂.fall = (c₁.rise + c₁.fall) + (c₂.rise + c₂.fall) by omega,
              pow_add, pow_add, pow_add]; ring
        _ ≤ (2 : ℝ) ^ circuitSteps w * ((3 / 2 : ℝ) ^ c₂.rise * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise)) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hge1) (by positivity)
        _ = (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise) := by
            rw [show c₂.rise + c₃.rise + c₄.rise = c₂.rise + (c₃.rise + c₄.rise) by omega,
              pow_add (3 / 2 : ℝ) c₂.rise (c₃.rise + c₄.rise)]
    linarith only [hd1, hd4, ht2, ht3]
  have h2Dr : 2 * (cutDen w : ℝ) ≤ (defectZ suf : ℝ) := by exact_mod_cast h2D
  constructor
  · have h4lt : (4 : ℝ) ^ n₁ < U * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise) := by
      have h1' : (2 * (cutDen w : ℝ)) * (4 : ℝ) ^ n₁ <
          (2 * (cutDen w : ℝ)) * (U * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise)) := by
        calc _ = (4 : ℝ) ^ n₁ * (2 * (cutDen w : ℝ)) := by ring
          _ ≤ (4 : ℝ) ^ n₁ * (defectZ suf : ℝ) := mul_le_mul_of_nonneg_left h2Dr (by positivity)
          _ < 2 * (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise) := hsuf
          _ = (2 * (cutDen w : ℝ)) * (U * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise)) := by rw [h2S_U]; ring
      exact lt_of_mul_lt_mul_left h1' (by positivity)
    have h := lt_of_four_pow_lt' h4lt
    rw [lg_mul (by linarith only [hU1]) (by positivity)] at h
    have h32 := lg_three_halves_pow_le' (c₂.rise + c₃.rise + c₄.rise)
    push_cast at h32; linarith only [h, h32]
  · have hrr : (cutDen w : ℝ) * ((2 : ℝ) ^ c₁.rise - 2) ≤ (3 : ℝ) ^ n₁ * (defectZ suf : ℝ) := by exact_mod_cast hr
    have h34 : (3 : ℝ) ^ n₁ ≤ (4 : ℝ) ^ n₁ := pow_le_pow_left₀ (by norm_num) (by norm_num) n₁
    have h2lt : (2 : ℝ) ^ c₁.rise < 4 * U * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise) := by
      have h1' : (cutDen w : ℝ) * ((2 : ℝ) ^ c₁.rise - 2) <
          (cutDen w : ℝ) * (2 * U * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise)) := by
        calc _ ≤ (3 : ℝ) ^ n₁ * (defectZ suf : ℝ) := hrr
          _ ≤ (4 : ℝ) ^ n₁ * (defectZ suf : ℝ) := mul_le_mul_of_nonneg_right h34 (by linarith only [h2Dr, hDpos])
          _ < 2 * (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise) := hsuf
          _ = (cutDen w : ℝ) * (2 * U * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise)) := by rw [h2S_U]; ring
      have h2' := lt_of_mul_lt_mul_left h1' hDpos.le
      have hprod1 : (1 : ℝ) ≤ U * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise) :=
        one_le_mul_of_one_le_of_one_le hU1.le (one_le_pow₀ (by norm_num))
      linarith only [h2', hprod1]
    have h := lt_of_two_pow_lt' h2lt
    rw [lg_mul (by positivity) (by positivity), lg_mul (by norm_num) (by linarith only [hU1]),
      show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, lg_two_pow'] at h
    have h32 := lg_three_halves_pow_le' (c₂.rise + c₃.rise + c₄.rise)
    push_cast at h32; norm_num at h; linarith only [h, h32]

/-- **Unconditional `r = 4` Two-Negative Two-Positive Exclusion (`(-, -, +, +)`):**
No nontrivial positive Collatz cycle exists on ANY four-perturbation word with
`defectZ [c₁] ≤ 0`, `defectZ [c₂] ≤ 0`, `0 < defectZ [c₃]`, `0 < defectZ [c₄]`,
for ALL trivial block lengths `n₁, n₂, n₃, n₄` and ALL rises/falls. -/
theorem four_perturbation_two_neg_two_pos_no_cycle
    (n₁ n₂ n₃ n₄ k₁ l₁ k₂ l₂ k₃ l₃ k₄ l₄ x : ℕ)
    (p : CircuitPath x
      (ones n₁ ++ [⟨k₁, l₁⟩] ++ ones n₂ ++ [⟨k₂, l₂⟩] ++ ones n₃ ++ [⟨k₃, l₃⟩] ++ ones n₄ ++ [⟨k₄, l₄⟩]) x)
    (h1 : defectZ [⟨k₁, l₁⟩] ≤ 0) (h2 : defectZ [⟨k₂, l₂⟩] ≤ 0)
    (h3 : 0 < defectZ [⟨k₃, l₃⟩]) (h4 : 0 < defectZ [⟨k₄, l₄⟩]) : x = 1 := by
  by_contra hx
  let c₁ : Circuit := ⟨k₁, l₁⟩
  let c₂ : Circuit := ⟨k₂, l₂⟩
  let c₃ : Circuit := ⟨k₃, l₃⟩
  let c₄ : Circuit := ⟨k₄, l₄⟩
  let w := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]
  have ne : w ≠ [] := by simp [w]
  have hU1 := cycleU_gt_one p ne
  set U : ℝ := cycleU w
  set L : ℝ := lg U
  have hKeq : circuitOdds w = n₁ + n₂ + n₃ + n₄ + k₁ + k₂ + k₃ + k₄ := by
    simp only [w, c₁, c₂, c₃, c₄, odds_append, odds_ones, odds_singleton]; omega
  -- Cut 1: (-, -, +, +)
  obtain ⟨hn1_lg, hk1_lg⟩ := four_pert_cut_nnpp_methodB p hx h1 h2 h3 h4
  -- Cut 2: rotate to (-, +, +, -)
  have hsp2 : w = (ones n₁ ++ [c₁]) ++ (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) := by
    simp [w, List.append_assoc]
  obtain ⟨y2, hy2, py2⟩ := circuitPath_rotate_nontrivial
    (a := ones n₁ ++ [c₁]) (b := ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) (by rwa [← hsp2]) hx
  have hU2 : cycleU (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄] ++ ones n₁ ++ [c₁]) = U := by
    have := (cycleU_rotate (ones n₁ ++ [c₁]) (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄])).symm
    simpa [U, hsp2, List.append_assoc] using this
  obtain ⟨hn2_lg, hk2_lg⟩ := four_pert_cut_nppn_methodB (by simpa [List.append_assoc] using py2) hy2 h2 h3 h4 h1
  rw [hU2] at hn2_lg hk2_lg
  -- Cut 3: rotate to (+, +, -, -)
  have hsp3 : w = (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) ++ (ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) := by
    simp [w, List.append_assoc]
  obtain ⟨y3, hy3, py3⟩ := circuitPath_rotate_nontrivial
    (a := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) (b := ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) (by rwa [← hsp3]) hx
  have hU3 : cycleU (ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄] ++ ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) = U := by
    have := (cycleU_rotate (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) (ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄])).symm
    simpa [U, hsp3, List.append_assoc] using this
  obtain ⟨hn3_pow, hk3_pow⟩ := four_pert_cut_ppnn_methodA (by simpa [List.append_assoc] using py3) hy3 h3 h4 h1 h2
  rw [hU3] at hn3_pow hk3_pow
  -- Cut 4: rotate to (+, -, -, +)
  have hsp4 : w = (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) ++ (ones n₄ ++ [c₄]) := by
    simp [w, List.append_assoc]
  obtain ⟨y4, hy4, py4⟩ := circuitPath_rotate_nontrivial
    (a := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) (b := ones n₄ ++ [c₄]) (by rwa [← hsp4]) hx
  have hU4 : cycleU (ones n₄ ++ [c₄] ++ ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) = U := by
    have := (cycleU_rotate (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) (ones n₄ ++ [c₄])).symm
    simpa [U, hsp4, List.append_assoc] using this
  obtain ⟨hn4_lg, hk4_of_k3⟩ := four_pert_cut_pnnp_mixed (by simpa [List.append_assoc] using py4) hy4 h4 h1 h2 h3
    (by rwa [hU4])
  rw [hU4] at hn4_lg hk4_of_k3
  -- Sequential 2-variable linear eliminations (fast!)
  have hn3_lg : (n₃ : ℝ) < (26 / 27 : ℝ) * L + 5 / 3 := by
    have h := lt_of_three_pow_lt' hn3_pow
    rw [lg_mul (by positivity) (by linarith only [hU1]), lg_mul (by norm_num) (by positivity),
      show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, lg_two_pow'] at h
    have h43 := lg_four_thirds_pow_le' n₄
    norm_num at h; linarith only [h, h43, hn4_lg]
  have hk3_lg : (k₃ : ℝ) < (13 / 9 : ℝ) * L + 7 / 2 := by
    have h := lt_of_two_pow_lt' hk3_pow
    rw [lg_mul (by positivity) (by linarith only [hU1]), lg_mul (by norm_num) (by positivity),
      show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, lg_two_pow'] at h
    have h43 := lg_four_thirds_pow_le' n₄
    norm_num at h; linarith only [h, h43, hn4_lg]
  have hk4_lg : (k₄ : ℝ) < (28 / 15 : ℝ) * L + 51 / 10 := by linarith only [hk4_of_k3, hk3_lg]
  have hn1_L : (n₁ : ℝ) < (112 / 75 : ℝ) * L + 129 / 50 := by linarith only [hn1_lg, hk3_lg, hk4_lg]
  have hk1_L : (k₁ : ℝ) < (224 / 75 : ℝ) * L + 179 / 25 := by linarith only [hk1_lg, hk3_lg, hk4_lg]
  have hn2_L : (n₂ : ℝ) < (896 / 375 : ℝ) * L + 591 / 125 := by linarith only [hn2_lg, hk3_lg, hk4_lg, hk1_L]
  have hk2_L : (k₂ : ℝ) < (1792 / 375 : ℝ) * L + 1432 / 125 := by linarith only [hk2_lg, hk3_lg, hk4_lg, hk1_L]
  have hlin : (circuitOdds w : ℝ) ≤ (57337 / 3375 : ℝ) * L + 28043 / 750 := by
    have hKr : (circuitOdds w : ℝ) = (n₁ : ℝ) + n₂ + n₃ + n₄ + k₁ + k₂ + k₃ + k₄ := by exact_mod_cast hKeq
    linarith only [hKr, hn1_L, hn2_L, hn3_lg, hn4_lg, hk1_L, hk2_L, hk3_lg, hk4_lg]
  exact master_all_height_contradiction p ne hx (by norm_num) (by norm_num) hlin (by norm_num)

/-- Helper: Method A cut on `(+, +, +, -)` (`c₁, c₂, c₃ > 0`, `c₄ ≤ 0`). -/
private theorem four_pert_cut_pppn_methodA {n₁ n₂ n₃ n₄ x : ℕ} {c₁ c₂ c₃ c₄ : Circuit}
    (p : CircuitPath x (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) x)
    (hx : x ≠ 1)
    (h1 : 0 < defectZ [c₁]) (h2 : 0 < defectZ [c₂])
    (h3 : 0 < defectZ [c₃]) (h4 : defectZ [c₄] ≤ 0) :
    let w := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]
    (3 : ℝ) ^ n₁ < 8 * (4 / 3 : ℝ) ^ (n₂ + n₃) * cycleU w ∧
    (2 : ℝ) ^ c₁.rise < 16 * (4 / 3 : ℝ) ^ (n₂ + n₃) * cycleU w := by
  intro w
  have ne : w ≠ [] := by simp [w]
  have hDpos := cutDen_pos_real' p ne
  have hU1 := cycleU_gt_one p ne
  have h3U_mul := three_pow_lt_cycleU_mul_cutDen p ne
  let suf := c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄])
  have hw : w = ones n₁ ++ suf := by simp [w, suf, List.append_assoc]
  obtain ⟨-, h2D, hr⟩ := block_start_defect_and_rise (by rwa [← hw] : CircuitPath x (ones n₁ ++ suf) x) hx
  rw [← hw] at h2D hr
  obtain ⟨hδ1, h2s1⟩ := defectZ_pos_bounds h1
  obtain ⟨hδ2, h2s2⟩ := defectZ_pos_bounds h2
  obtain ⟨hδ3, -⟩ := defectZ_pos_bounds h3
  have hδ1r : (defectZ [c₁] : ℝ) < 2 * (3 : ℝ) ^ c₁.rise := by exact_mod_cast hδ1
  have h2s1r : (2 : ℝ) ^ (c₁.rise + c₁.fall) < 2 * (3 : ℝ) ^ c₁.rise := by exact_mod_cast h2s1
  have hδ2r : (defectZ [c₂] : ℝ) < 2 * (3 : ℝ) ^ c₂.rise := by exact_mod_cast hδ2
  have h2s2r : (2 : ℝ) ^ (c₂.rise + c₂.fall) < 2 * (3 : ℝ) ^ c₂.rise := by exact_mod_cast h2s2
  have hδ3r : (defectZ [c₃] : ℝ) < 2 * (3 : ℝ) ^ c₃.rise := by exact_mod_cast hδ3
  have hδ4r : (defectZ [c₄] : ℝ) ≤ 0 := by exact_mod_cast h4
  have h3K : (3 : ℝ) ^ circuitOdds w = (3 : ℝ) ^ n₁ * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise) := by
    have hKeq : circuitOdds w = n₁ + (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise) := by
      simp only [w, odds_append, odds_ones, show circuitOdds [c₁] = c₁.rise by simp [circuitOdds],
        show circuitOdds [c₂] = c₂.rise by simp [circuitOdds],
        show circuitOdds [c₃] = c₃.rise by simp [circuitOdds],
        show circuitOdds [c₄] = c₄.rise by simp [circuitOdds]]; omega
    rw [hKeq, pow_add]
  have hsuf : (defectZ suf : ℝ) <
      14 * (4 / 3 : ℝ) ^ (n₂ + n₃) * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise) := by
    rw [show suf = c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) from rfl,
      four_pert_suffix_defect]
    push_cast
    have hd4 : (2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall) *
        (4 : ℝ) ^ (n₂ + n₃ + n₄) * (defectZ [c₄] : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hδ4r
    set P : ℝ := (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise)
    have ht1 : (3 : ℝ) ^ (n₂ + c₂.rise + n₃ + c₃.rise + n₄ + c₄.rise) * (defectZ [c₁] : ℝ) < 2 * P := by
      calc _ < (3 : ℝ) ^ (n₂ + c₂.rise + n₃ + c₃.rise + n₄ + c₄.rise) * (2 * (3 : ℝ) ^ c₁.rise) :=
            mul_lt_mul_of_pos_left hδ1r (by positivity)
        _ = 2 * P := by simp only [P, pow_add]; ring
    have ht2 : (2 : ℝ) ^ (c₁.rise + c₁.fall) * (4 : ℝ) ^ n₂ * (3 : ℝ) ^ (n₃ + c₃.rise + n₄ + c₄.rise) *
        (defectZ [c₂] : ℝ) < 4 * (4 / 3 : ℝ) ^ n₂ * P := by
      have hm := mul_lt_mul'' h2s1r hδ2r (by positivity) (by exact_mod_cast h2.le)
      calc _ = (4 : ℝ) ^ n₂ * (3 : ℝ) ^ (n₃ + c₃.rise + n₄ + c₄.rise) *
            ((2 : ℝ) ^ (c₁.rise + c₁.fall) * (defectZ [c₂] : ℝ)) := by ring
        _ < (4 : ℝ) ^ n₂ * (3 : ℝ) ^ (n₃ + c₃.rise + n₄ + c₄.rise) *
            ((2 * (3 : ℝ) ^ c₁.rise) * (2 * (3 : ℝ) ^ c₂.rise)) := mul_lt_mul_of_pos_left hm (by positivity)
        _ = 4 * (4 / 3 : ℝ) ^ n₂ * P := by rw [four_pow_div_three' n₂]; simp only [P, pow_add]; ring
    have ht3 : (2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall) * (4 : ℝ) ^ (n₂ + n₃) *
        (3 : ℝ) ^ (n₄ + c₄.rise) * (defectZ [c₃] : ℝ) < 8 * (4 / 3 : ℝ) ^ (n₂ + n₃) * P := by
      have hm12 : (2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall) < (2 * (3 : ℝ) ^ c₁.rise) * (2 * (3 : ℝ) ^ c₂.rise) := by
        rw [show c₁.rise + c₁.fall + c₂.rise + c₂.fall = (c₁.rise + c₁.fall) + (c₂.rise + c₂.fall) by omega, pow_add]
        exact mul_lt_mul'' h2s1r h2s2r (by positivity) (by positivity)
      have hm := mul_lt_mul'' hm12 hδ3r (by positivity) (by exact_mod_cast h3.le)
      calc _ = (4 : ℝ) ^ (n₂ + n₃) * (3 : ℝ) ^ (n₄ + c₄.rise) *
            ((2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall) * (defectZ [c₃] : ℝ)) := by ring
        _ < (4 : ℝ) ^ (n₂ + n₃) * (3 : ℝ) ^ (n₄ + c₄.rise) *
            (((2 * (3 : ℝ) ^ c₁.rise) * (2 * (3 : ℝ) ^ c₂.rise)) * (2 * (3 : ℝ) ^ c₃.rise)) :=
            mul_lt_mul_of_pos_left hm (by positivity)
        _ = 8 * (4 / 3 : ℝ) ^ (n₂ + n₃) * P := by rw [four_pow_div_three' (n₂ + n₃)]; simp only [P, pow_add]; ring
    have hge1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ (n₂ + n₃) := one_le_pow₀ (by norm_num)
    have hle2 : (4 / 3 : ℝ) ^ n₂ ≤ (4 / 3 : ℝ) ^ (n₂ + n₃) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2m : 2 * P ≤ 2 * (4 / 3 : ℝ) ^ (n₂ + n₃) * P := by
      have := mul_le_mul_of_nonneg_right hge1 (show (0 : ℝ) ≤ 2 * P by positivity); linarith only [this]
    have h4m : 4 * (4 / 3 : ℝ) ^ n₂ * P ≤ 4 * (4 / 3 : ℝ) ^ (n₂ + n₃) * P := by
      have := mul_le_mul_of_nonneg_right hle2 (show (0 : ℝ) ≤ 4 * P by positivity); linarith only [this]
    linarith only [hd4, ht1, ht2, ht3, h2m, h4m]
  constructor
  · have h2Dr : 2 * (cutDen w : ℝ) ≤ (defectZ suf : ℝ) := by exact_mod_cast h2D
    have h1' : (2 * (cutDen w : ℝ)) * (3 : ℝ) ^ n₁ <
        (2 * (cutDen w : ℝ)) * (7 * (4 / 3 : ℝ) ^ (n₂ + n₃) * cycleU w) := by
      calc _ ≤ (defectZ suf : ℝ) * (3 : ℝ) ^ n₁ := mul_le_mul_of_nonneg_right h2Dr (by positivity)
        _ < (14 * (4 / 3 : ℝ) ^ (n₂ + n₃) * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise)) * (3 : ℝ) ^ n₁ :=
            mul_lt_mul_of_pos_right hsuf (by positivity)
        _ = 14 * (4 / 3 : ℝ) ^ (n₂ + n₃) * (3 : ℝ) ^ circuitOdds w := by rw [h3K]; ring
        _ < 14 * (4 / 3 : ℝ) ^ (n₂ + n₃) * (cycleU w * (cutDen w : ℝ)) := mul_lt_mul_of_pos_left h3U_mul (by positivity)
        _ = (2 * (cutDen w : ℝ)) * (7 * (4 / 3 : ℝ) ^ (n₂ + n₃) * cycleU w) := by ring
    have h2' := lt_of_mul_lt_mul_left h1' (by positivity)
    have hpos : (0 : ℝ) < (4 / 3 : ℝ) ^ (n₂ + n₃) * cycleU w := by positivity
    linarith only [h2', hpos]
  · have hrr : (cutDen w : ℝ) * ((2 : ℝ) ^ c₁.rise - 2) ≤ (3 : ℝ) ^ n₁ * (defectZ suf : ℝ) := by exact_mod_cast hr
    have h1' : (cutDen w : ℝ) * ((2 : ℝ) ^ c₁.rise - 2) <
        (cutDen w : ℝ) * (14 * (4 / 3 : ℝ) ^ (n₂ + n₃) * cycleU w) := by
      calc _ ≤ (3 : ℝ) ^ n₁ * (defectZ suf : ℝ) := hrr
        _ < (3 : ℝ) ^ n₁ * (14 * (4 / 3 : ℝ) ^ (n₂ + n₃) * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise)) :=
            mul_lt_mul_of_pos_left hsuf (by positivity)
        _ = 14 * (4 / 3 : ℝ) ^ (n₂ + n₃) * (3 : ℝ) ^ circuitOdds w := by rw [h3K]; ring
        _ < 14 * (4 / 3 : ℝ) ^ (n₂ + n₃) * (cycleU w * (cutDen w : ℝ)) := mul_lt_mul_of_pos_left h3U_mul (by positivity)
        _ = (cutDen w : ℝ) * (14 * (4 / 3 : ℝ) ^ (n₂ + n₃) * cycleU w) := by ring
    have h2' := lt_of_mul_lt_mul_left h1' hDpos.le
    have hprod1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ (n₂ + n₃) * cycleU w :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hU1.le
    linarith only [h2', hprod1]

/-- Helper: Mixed cut on `(+, +, -, +)` (`c₁, c₂, c₄ > 0`, `c₃ ≤ 0`) given
`2^{c₄.rise} < 16 * (4/3)^{n₁ + n₂} * U`. Yields bounds on `n₁` and `c₁.rise` independent of `n₁`! -/
private theorem four_pert_cut_ppnp_mixed {n₁ n₂ n₃ n₄ x : ℕ} {c₁ c₂ c₃ c₄ : Circuit}
    (p : CircuitPath x (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) x)
    (hx : x ≠ 1)
    (h1 : 0 < defectZ [c₁]) (h2 : 0 < defectZ [c₂])
    (h3 : defectZ [c₃] ≤ 0) (h4 : 0 < defectZ [c₄])
    (hk4_pow : (2 : ℝ) ^ c₄.rise < 16 * (4 / 3 : ℝ) ^ (n₁ + n₂) *
      cycleU (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄])) :
    let L := lg (cycleU (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]))
    (n₁ : ℝ) < (5 / 18 : ℝ) * n₂ + (16 / 15 : ℝ) * L + 2 ∧
    (c₁.rise : ℝ) < 4 + (5 / 12 : ℝ) * n₂ + (8 / 5 : ℝ) * L := by
  let w := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]
  change (n₁ : ℝ) < (5 / 18 : ℝ) * n₂ + (16 / 15 : ℝ) * lg (cycleU w) + 2 ∧
    (c₁.rise : ℝ) < 4 + (5 / 12 : ℝ) * n₂ + (8 / 5 : ℝ) * lg (cycleU w)
  have ne : w ≠ [] := by simp [w]
  have hv : ValidWord w := dpath_valid (dpath_one_iff.mpr p)
  have hl4 : 1 ≤ c₄.fall := (hv c₄ (by simp [w])).2
  have hDpos := cutDen_pos_real' p ne
  have hU1 := cycleU_gt_one p ne
  have h3U_mul := three_pow_lt_cycleU_mul_cutDen p ne
  set U : ℝ := cycleU w
  set L : ℝ := lg U
  have hLpos : 0 < L := by have := lg_lt_lg (by norm_num) hU1; rwa [lg_one] at this
  have h2S_U : (2 : ℝ) ^ circuitSteps w = U * (cutDen w : ℝ) := by
    rw [show U = (2 : ℝ) ^ circuitSteps w / (cutDen w : ℝ) from rfl, div_mul_cancel₀ _ hDpos.ne']
  let suf := c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄])
  have hw : w = ones n₁ ++ suf := by simp [w, suf, List.append_assoc]
  obtain ⟨-, h2D, hr⟩ := block_start_defect_and_rise (by rwa [← hw] : CircuitPath x (ones n₁ ++ suf) x) hx
  rw [← hw] at h2D hr
  obtain ⟨hδ1, h2s1⟩ := defectZ_pos_bounds h1
  have hδ1r : (defectZ [c₁] : ℝ) < 2 * (3 : ℝ) ^ c₁.rise := by exact_mod_cast hδ1
  have h2s1r : (2 : ℝ) ^ (c₁.rise + c₁.fall) < 2 * (3 : ℝ) ^ c₁.rise := by exact_mod_cast h2s1
  have hδ2r : (defectZ [c₂] : ℝ) < 2 * (3 : ℝ) ^ c₂.rise := by exact_mod_cast (defectZ_pos_bounds h2).1
  have hδ3r : (defectZ [c₃] : ℝ) ≤ 0 := by exact_mod_cast h3
  have hrat4 := defect_pos_methodB_ratio h4 hl4
  have h3K : (3 : ℝ) ^ circuitOdds w = (3 : ℝ) ^ n₁ * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise) := by
    have hKeq : circuitOdds w = n₁ + (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise) := by
      simp only [w, odds_append, odds_ones, show circuitOdds [c₁] = c₁.rise by simp [circuitOdds],
        show circuitOdds [c₂] = c₂.rise by simp [circuitOdds],
        show circuitOdds [c₃] = c₃.rise by simp [circuitOdds],
        show circuitOdds [c₄] = c₄.rise by simp [circuitOdds]]; omega
    rw [hKeq, pow_add]
  have h2S : (2 : ℝ) ^ circuitSteps w =
      (4 : ℝ) ^ n₁ * (2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall) *
      (4 : ℝ) ^ (n₂ + n₃ + n₄) * (2 : ℝ) ^ (c₄.rise + c₄.fall) := by
    have hSeq : circuitSteps w = 2 * n₁ + (c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall) +
        2 * (n₂ + n₃ + n₄) + (c₄.rise + c₄.fall) := by
      simp only [w, steps_append, steps_ones,
        show circuitSteps [c₁] = c₁.rise + c₁.fall by simp [circuitSteps],
        show circuitSteps [c₂] = c₂.rise + c₂.fall by simp [circuitSteps],
        show circuitSteps [c₃] = c₃.rise + c₃.fall by simp [circuitSteps],
        show circuitSteps [c₄] = c₄.rise + c₄.fall by simp [circuitSteps]]; omega
    rw [hSeq, pow_add, pow_add, pow_add, ← four_pow_eq_two_mul' n₁, ← four_pow_eq_two_mul' (n₂ + n₃ + n₄)]
  have hsuf : (defectZ suf : ℝ) <
      6 * (4 / 3 : ℝ) ^ n₂ * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise) +
      (2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall) * (4 : ℝ) ^ (n₂ + n₃ + n₄) *
        ((2 : ℝ) ^ (c₄.rise + c₄.fall) * (3 / 2 : ℝ) ^ c₄.rise) := by
    rw [show suf = c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) from rfl,
      four_pert_suffix_defect]
    push_cast
    have hd3 : (2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall) * (4 : ℝ) ^ (n₂ + n₃) *
        (3 : ℝ) ^ (n₄ + c₄.rise) * (defectZ [c₃] : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hδ3r
    set P : ℝ := (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise)
    have ht1 : (3 : ℝ) ^ (n₂ + c₂.rise + n₃ + c₃.rise + n₄ + c₄.rise) * (defectZ [c₁] : ℝ) < 2 * P := by
      calc _ < (3 : ℝ) ^ (n₂ + c₂.rise + n₃ + c₃.rise + n₄ + c₄.rise) * (2 * (3 : ℝ) ^ c₁.rise) :=
            mul_lt_mul_of_pos_left hδ1r (by positivity)
        _ = 2 * P := by simp only [P, pow_add]; ring
    have ht2 : (2 : ℝ) ^ (c₁.rise + c₁.fall) * (4 : ℝ) ^ n₂ * (3 : ℝ) ^ (n₃ + c₃.rise + n₄ + c₄.rise) *
        (defectZ [c₂] : ℝ) < 4 * (4 / 3 : ℝ) ^ n₂ * P := by
      have hm := mul_lt_mul'' h2s1r hδ2r (by positivity) (by exact_mod_cast h2.le)
      calc _ = (4 : ℝ) ^ n₂ * (3 : ℝ) ^ (n₃ + c₃.rise + n₄ + c₄.rise) *
            ((2 : ℝ) ^ (c₁.rise + c₁.fall) * (defectZ [c₂] : ℝ)) := by ring
        _ < (4 : ℝ) ^ n₂ * (3 : ℝ) ^ (n₃ + c₃.rise + n₄ + c₄.rise) *
            ((2 * (3 : ℝ) ^ c₁.rise) * (2 * (3 : ℝ) ^ c₂.rise)) := mul_lt_mul_of_pos_left hm (by positivity)
        _ = 4 * (4 / 3 : ℝ) ^ n₂ * P := by rw [four_pow_div_three' n₂]; simp only [P, pow_add]; ring
    have hge1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ n₂ := one_le_pow₀ (by norm_num)
    have h2m : 2 * P ≤ 2 * (4 / 3 : ℝ) ^ n₂ * P := by
      have := mul_le_mul_of_nonneg_right hge1 (show (0 : ℝ) ≤ 2 * P by positivity)
      linarith only [this]
    have ht4 := mul_lt_mul_of_pos_left hrat4
      (show (0 : ℝ) < (2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall) *
        (4 : ℝ) ^ (n₂ + n₃ + n₄) by positivity)
    linarith only [hd3, ht1, ht2, h2m, ht4]
  constructor
  · have hcut : 2 < 6 * (4 / 3 : ℝ) ^ n₂ * U / (3 : ℝ) ^ n₁ + U * (3 / 2 : ℝ) ^ c₄.rise / (4 : ℝ) ^ n₁ := by
      have h2Dr : 2 * (cutDen w : ℝ) ≤ (defectZ suf : ℝ) := by exact_mod_cast h2D
      have hA : 6 * (4 / 3 : ℝ) ^ n₂ * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise) <
          6 * (4 / 3 : ℝ) ^ n₂ * U * (cutDen w : ℝ) / (3 : ℝ) ^ n₁ := by
        rw [lt_div_iff₀ (by positivity)]
        calc 6 * (4 / 3 : ℝ) ^ n₂ * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise) * (3 : ℝ) ^ n₁
            = 6 * (4 / 3 : ℝ) ^ n₂ * (3 : ℝ) ^ circuitOdds w := by rw [h3K]; ring
          _ < 6 * (4 / 3 : ℝ) ^ n₂ * (U * (cutDen w : ℝ)) := mul_lt_mul_of_pos_left h3U_mul (by positivity)
          _ = 6 * (4 / 3 : ℝ) ^ n₂ * U * (cutDen w : ℝ) := by ring
      have hB : (2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall) * (4 : ℝ) ^ (n₂ + n₃ + n₄) *
          ((2 : ℝ) ^ (c₄.rise + c₄.fall) * (3 / 2 : ℝ) ^ c₄.rise) =
          U * (cutDen w : ℝ) * (3 / 2 : ℝ) ^ c₄.rise / (4 : ℝ) ^ n₁ := by
        rw [eq_div_iff (by positivity), ← h2S_U, h2S]; ring
      have hcomb : 2 * (cutDen w : ℝ) <
          (6 * (4 / 3 : ℝ) ^ n₂ * U / (3 : ℝ) ^ n₁ + U * (3 / 2 : ℝ) ^ c₄.rise / (4 : ℝ) ^ n₁) * (cutDen w : ℝ) := by
        have hmid : 2 * (cutDen w : ℝ) < 6 * (4 / 3 : ℝ) ^ n₂ * U * (cutDen w : ℝ) / (3 : ℝ) ^ n₁ +
            U * (cutDen w : ℝ) * (3 / 2 : ℝ) ^ c₄.rise / (4 : ℝ) ^ n₁ := by linarith only [h2Dr, hsuf, hA, hB]
        have hring : (6 * (4 / 3 : ℝ) ^ n₂ * U / (3 : ℝ) ^ n₁ + U * (3 / 2 : ℝ) ^ c₄.rise / (4 : ℝ) ^ n₁) * (cutDen w : ℝ) =
            6 * (4 / 3 : ℝ) ^ n₂ * U * (cutDen w : ℝ) / (3 : ℝ) ^ n₁ +
            U * (cutDen w : ℝ) * (3 / 2 : ℝ) ^ c₄.rise / (4 : ℝ) ^ n₁ := by ring
        linarith only [hmid, hring]
      exact lt_of_mul_lt_mul_right hcomb hDpos.le
    have hunif : (3 : ℝ) ^ (5 * n₁) < (2 : ℝ) ^ 15 * (4 / 3 : ℝ) ^ (5 * n₂) * U ^ 8 := by
      have hsplit : 1 < 6 * (4 / 3 : ℝ) ^ n₂ * U / (3 : ℝ) ^ n₁ ∨ 1 < U * (3 / 2 : ℝ) ^ c₄.rise / (4 : ℝ) ^ n₁ := by
        by_contra h; push Not at h; linarith only [h, hcut]
      rcases hsplit with ha | hb
      · have h3lt : (3 : ℝ) ^ n₁ < 8 * (4 / 3 : ℝ) ^ n₂ * U := by
          have h' := (one_lt_div (by positivity)).mp ha
          have hpos : (0 : ℝ) < (4 / 3 : ℝ) ^ n₂ * U := by positivity
          linarith only [h', hpos]
        have h5 := pow_lt_pow_left₀ h3lt (by positivity) (by decide : 5 ≠ 0)
        rw [← pow_mul, mul_comm n₁ 5, mul_pow, mul_pow, ← pow_mul, mul_comm n₂ 5] at h5
        rw [show (8 : ℝ) ^ 5 = (2 : ℝ) ^ 15 by norm_num] at h5
        exact h5.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU1.le (by decide)) (by positivity))
      · have h4lt : (4 : ℝ) ^ n₁ < U * (3 / 2 : ℝ) ^ c₄.rise := (one_lt_div (by positivity)).mp hb
        have h5 := pow_lt_pow_left₀ h4lt (by positivity) (by decide : 5 ≠ 0)
        rw [mul_pow, ← pow_mul, ← pow_mul] at h5
        have h32_23 : (3 / 2 : ℝ) ^ (c₄.rise * 5) ≤ (2 : ℝ) ^ (c₄.rise * 3) := by
          rw [mul_comm c₄.rise 5, mul_comm c₄.rise 3, pow_mul, pow_mul]
          exact pow_le_pow_left₀ (by positivity) (by norm_num) c₄.rise
        have h2k3 : (2 : ℝ) ^ (c₄.rise * 3) < (16 * (4 / 3 : ℝ) ^ (n₁ + n₂) * U) ^ 3 := by
          rw [pow_mul]; exact pow_lt_pow_left₀ hk4_pow (by positivity) (by decide : 3 ≠ 0)
        have h4_5 : (4 : ℝ) ^ (n₁ * 5) < (2 : ℝ) ^ 12 * (4 / 3 : ℝ) ^ (3 * n₁) * (4 / 3 : ℝ) ^ (3 * n₂) * U ^ 8 := by
          have hstep1 := h5.trans_le (mul_le_mul_of_nonneg_left h32_23 (by positivity))
          have hstep2 := hstep1.trans (mul_lt_mul_of_pos_left h2k3 (by positivity))
          have hrhs : U ^ 5 * (16 * (4 / 3 : ℝ) ^ (n₁ + n₂) * U) ^ 3 =
              (2 : ℝ) ^ 12 * (4 / 3 : ℝ) ^ (3 * n₁) * (4 / 3 : ℝ) ^ (3 * n₂) * U ^ 8 := by
            rw [pow_add, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
              mul_comm n₁ 3, mul_comm n₂ 3, show (16 : ℝ) ^ 3 = (2 : ℝ) ^ 12 by norm_num]; ring
          rwa [hrhs] at hstep2
        have h432 : (432 : ℝ) ^ n₁ * (4 / 3 : ℝ) ^ (3 * n₁) = (4 : ℝ) ^ (n₁ * 5) := by
          rw [mul_comm n₁ 5, pow_mul, pow_mul, ← mul_pow]; norm_num
        rw [← h432] at h4_5
        have h432_lt : (432 : ℝ) ^ n₁ < (2 : ℝ) ^ 12 * (4 / 3 : ℝ) ^ (3 * n₂) * U ^ 8 :=
          lt_of_mul_lt_mul_right (by linarith only [h4_5] : (432 : ℝ) ^ n₁ * (4 / 3 : ℝ) ^ (3 * n₁) <
            ((2 : ℝ) ^ 12 * (4 / 3 : ℝ) ^ (3 * n₂) * U ^ 8) * (4 / 3 : ℝ) ^ (3 * n₁)) (by positivity)
        have h243 : (3 : ℝ) ^ (5 * n₁) ≤ (432 : ℝ) ^ n₁ := by
          rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by norm_num) n₁
        have h2_12 : (2 : ℝ) ^ 12 ≤ (2 : ℝ) ^ 15 := by norm_num
        have h43_le : (4 / 3 : ℝ) ^ (3 * n₂) ≤ (4 / 3 : ℝ) ^ (5 * n₂) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hbig : (2 : ℝ) ^ 12 * (4 / 3 : ℝ) ^ (3 * n₂) * U ^ 8 ≤
            (2 : ℝ) ^ 15 * (4 / 3 : ℝ) ^ (5 * n₂) * U ^ 8 := by gcongr
        linarith only [h243, h432_lt, hbig]
    have h := lg_lt_lg (by positivity) hunif
    rw [lg_pow (3 : ℝ), lg_mul (by positivity) (by positivity), lg_mul (by positivity) (by positivity),
      lg_two_pow', lg_pow U 8] at h
    have h43 := lg_four_thirds_pow_le' (5 * n₂)
    have hmul : (5 * (n₁ : ℝ)) * (3 / 2 : ℝ) ≤ (5 * (n₁ : ℝ)) * lg 3 :=
      mul_le_mul_of_nonneg_left lg_three_gt'.le (by positivity)
    push_cast at h h43; linarith only [h, h43, hmul]
  · have hrr : (cutDen w : ℝ) * ((2 : ℝ) ^ c₁.rise - 2) ≤ (3 : ℝ) ^ n₁ * (defectZ suf : ℝ) := by exact_mod_cast hr
    have htermB_eq : (3 : ℝ) ^ n₁ * ((2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall) *
        (4 : ℝ) ^ (n₂ + n₃ + n₄) * ((2 : ℝ) ^ (c₄.rise + c₄.fall) * (3 / 2 : ℝ) ^ c₄.rise)) =
        (3 / 4 : ℝ) ^ n₁ * U * (cutDen w : ℝ) * (3 / 2 : ℝ) ^ c₄.rise := by
      have h34eq : (3 : ℝ) ^ n₁ = (3 / 4 : ℝ) ^ n₁ * (4 : ℝ) ^ n₁ := by
        rw [div_pow, div_mul_cancel₀ _ (by positivity)]
      rw [mul_assoc ((3 / 4 : ℝ) ^ n₁) U, ← h2S_U, h2S, h34eq]
      ring
    have h1' : (cutDen w : ℝ) * ((2 : ℝ) ^ c₁.rise - 2) <
        (cutDen w : ℝ) * (6 * (4 / 3 : ℝ) ^ n₂ * U + (3 / 4 : ℝ) ^ n₁ * U * (3 / 2 : ℝ) ^ c₄.rise) := by
      calc _ ≤ (3 : ℝ) ^ n₁ * (defectZ suf : ℝ) := hrr
        _ < (3 : ℝ) ^ n₁ * (6 * (4 / 3 : ℝ) ^ n₂ * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise) +
              (2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall) * (4 : ℝ) ^ (n₂ + n₃ + n₄) *
                ((2 : ℝ) ^ (c₄.rise + c₄.fall) * (3 / 2 : ℝ) ^ c₄.rise)) := mul_lt_mul_of_pos_left hsuf (by positivity)
        _ = 6 * (4 / 3 : ℝ) ^ n₂ * (3 : ℝ) ^ circuitOdds w +
              (3 / 4 : ℝ) ^ n₁ * U * (cutDen w : ℝ) * (3 / 2 : ℝ) ^ c₄.rise := by
            rw [mul_add, htermB_eq]
            have : (3 : ℝ) ^ n₁ * (6 * (4 / 3 : ℝ) ^ n₂ * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise)) =
                6 * (4 / 3 : ℝ) ^ n₂ * (3 : ℝ) ^ circuitOdds w := by rw [h3K]; ring
            linarith only [this]
        _ < 6 * (4 / 3 : ℝ) ^ n₂ * (U * (cutDen w : ℝ)) +
              (3 / 4 : ℝ) ^ n₁ * U * (cutDen w : ℝ) * (3 / 2 : ℝ) ^ c₄.rise := by
            have := mul_lt_mul_of_pos_left h3U_mul (show (0 : ℝ) < 6 * (4 / 3 : ℝ) ^ n₂ by positivity)
            linarith only [this]
        _ = (cutDen w : ℝ) * (6 * (4 / 3 : ℝ) ^ n₂ * U + (3 / 4 : ℝ) ^ n₁ * U * (3 / 2 : ℝ) ^ c₄.rise) := by ring
    have h2' : (2 : ℝ) ^ c₁.rise < 8 * (4 / 3 : ℝ) ^ n₂ * U + (3 / 4 : ℝ) ^ n₁ * U * (3 / 2 : ℝ) ^ c₄.rise := by
      have hsub := lt_of_mul_lt_mul_left h1' hDpos.le
      have hprod1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ n₂ * U :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hU1.le
      linarith only [hsub, hprod1]
    set A3 : ℝ := 8 * (4 / 3 : ℝ) ^ n₂ * U
    set B3 : ℝ := (3 / 4 : ℝ) ^ n₁ * U * (3 / 2 : ℝ) ^ c₄.rise
    have hlgA : lg A3 < 3 + (5 / 12 : ℝ) * n₂ + (8 / 5 : ℝ) * L := by
      have h1 : lg A3 = 3 + lg ((4 / 3 : ℝ) ^ n₂) + L := by
        simp only [A3]
        rw [lg_mul (by positivity) (by linarith only [hU1]), lg_mul (by norm_num) (by positivity),
          show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, lg_two_pow']
        norm_num; rfl
      have h43 := lg_four_thirds_pow_le' n₂
      linarith only [h1, h43, hLpos]
    have hlgB : lg B3 < 3 + (5 / 12 : ℝ) * n₂ + (8 / 5 : ℝ) * L := by
      have hB5 : ((3 / 4 : ℝ) ^ n₁ * (3 / 2 : ℝ) ^ c₄.rise) ^ 5 < (2 : ℝ) ^ 12 * (4 / 3 : ℝ) ^ (3 * n₂) * U ^ 3 := by
        have h32_23 : (3 / 2 : ℝ) ^ (c₄.rise * 5) ≤ (2 : ℝ) ^ (c₄.rise * 3) := by
          rw [mul_comm c₄.rise 5, mul_comm c₄.rise 3, pow_mul, pow_mul]
          exact pow_le_pow_left₀ (by positivity) (by norm_num) c₄.rise
        have h2k3 : (2 : ℝ) ^ (c₄.rise * 3) < (16 * (4 / 3 : ℝ) ^ (n₁ + n₂) * U) ^ 3 := by
          rw [pow_mul]; exact pow_lt_pow_left₀ hk4_pow (by positivity) (by decide : 3 ≠ 0)
        have hstep1 : ((3 / 4 : ℝ) ^ n₁ * (3 / 2 : ℝ) ^ c₄.rise) ^ 5 <
            (3 / 4 : ℝ) ^ (5 * n₁) * (16 * (4 / 3 : ℝ) ^ (n₁ + n₂) * U) ^ 3 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n₁ 5]
          exact mul_lt_mul_of_pos_left (h32_23.trans_lt h2k3) (by positivity)
        have hcancel : (3 / 4 : ℝ) ^ (5 * n₁) * (4 / 3 : ℝ) ^ (3 * n₁) = (3 / 4 : ℝ) ^ (2 * n₁) := by
          rw [show 5 * n₁ = 2 * n₁ + 3 * n₁ by omega, pow_add, mul_assoc, ← mul_pow]; norm_num
        have hrw : (3 / 4 : ℝ) ^ (5 * n₁) * (16 * (4 / 3 : ℝ) ^ (n₁ + n₂) * U) ^ 3 =
            (3 / 4 : ℝ) ^ (2 * n₁) * ((2 : ℝ) ^ 12 * (4 / 3 : ℝ) ^ (3 * n₂) * U ^ 3) := by
          rw [pow_add, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm n₁ 3, mul_comm n₂ 3,
            show (16 : ℝ) ^ 3 = (2 : ℝ) ^ 12 by norm_num]
          calc _ = ((3 / 4 : ℝ) ^ (5 * n₁) * (4 / 3 : ℝ) ^ (3 * n₁)) *
                ((2 : ℝ) ^ 12 * (4 / 3 : ℝ) ^ (3 * n₂) * U ^ 3) := by ring
            _ = _ := by rw [hcancel]
        rw [hrw] at hstep1
        exact hstep1.trans_le (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) (by norm_num)))
      have h5lg := lg_lt_lg (by positivity) hB5
      rw [lg_pow _ 5, lg_mul (by positivity) (by positivity), lg_mul (by positivity) (by positivity),
        lg_mul (by positivity) (by positivity), lg_two_pow', lg_pow U 3] at h5lg
      have h43 := lg_four_thirds_pow_le' (3 * n₂)
      have hB_eq : lg B3 = (lg ((3 / 4 : ℝ) ^ n₁) + lg ((3 / 2 : ℝ) ^ c₄.rise)) + L := by
        have h1 : B3 = ((3 / 4 : ℝ) ^ n₁ * (3 / 2 : ℝ) ^ c₄.rise) * U := by simp only [B3]; ring
        rw [h1, lg_mul (by positivity) (by linarith only [hU1]), lg_mul (by positivity) (by positivity)]
      rw [hB_eq]
      push_cast at h5lg h43
      have hn2_nn : (0 : ℝ) ≤ n₂ := Nat.cast_nonneg n₂
      linarith only [h5lg, h43, hn2_nn]
    rcases le_or_gt A3 B3 with hAB | hBA
    · have h := lt_of_two_pow_lt' (by linarith only [h2', hAB] : (2 : ℝ) ^ c₁.rise < 2 * B3)
      rw [lg_mul (by norm_num) (by positivity), lg_two] at h; linarith only [h, hlgB]
    · have h := lt_of_two_pow_lt' (by linarith only [h2', hBA] : (2 : ℝ) ^ c₁.rise < 2 * A3)
      rw [lg_mul (by norm_num) (by positivity), lg_two] at h; linarith only [h, hlgA]

/-- Helper: Mixed cut on `(+, -, +, +)` (`c₁, c₃, c₄ > 0`, `c₂ ≤ 0`). -/
private theorem four_pert_cut_pnpp_mixed {n₁ n₂ n₃ n₄ x : ℕ} {c₁ c₂ c₃ c₄ : Circuit}
    (p : CircuitPath x (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) x)
    (hx : x ≠ 1)
    (h1 : 0 < defectZ [c₁]) (h2 : defectZ [c₂] ≤ 0)
    (h3 : 0 < defectZ [c₃]) (h4 : 0 < defectZ [c₄]) :
    let w := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]
    2 < 2 * cycleU w / (3 : ℝ) ^ n₁ + 2 * cycleU w * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise) / (4 : ℝ) ^ n₁ ∧
    (c₁.rise : ℝ) < 3 + lg (cycleU w) + (3 / 5 : ℝ) * ((c₃.rise : ℝ) + c₄.rise) := by
  intro w
  have ne : w ≠ [] := by simp [w]
  have hv : ValidWord w := dpath_valid (dpath_one_iff.mpr p)
  have hl3 : 1 ≤ c₃.fall := (hv c₃ (by simp [w])).2
  have hl4 : 1 ≤ c₄.fall := (hv c₄ (by simp [w])).2
  have hDpos := cutDen_pos_real' p ne
  have hU1 := cycleU_gt_one p ne
  have h3U_mul := three_pow_lt_cycleU_mul_cutDen p ne
  set U : ℝ := cycleU w
  have h2S_U : (2 : ℝ) ^ circuitSteps w = U * (cutDen w : ℝ) := by
    rw [show U = (2 : ℝ) ^ circuitSteps w / (cutDen w : ℝ) from rfl, div_mul_cancel₀ _ hDpos.ne']
  let suf := c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄])
  have hw : w = ones n₁ ++ suf := by simp [w, suf, List.append_assoc]
  obtain ⟨-, h2D, hr⟩ := block_start_defect_and_rise (by rwa [← hw] : CircuitPath x (ones n₁ ++ suf) x) hx
  rw [← hw] at h2D hr
  have hδ1r : (defectZ [c₁] : ℝ) < 2 * (3 : ℝ) ^ c₁.rise := by exact_mod_cast (defectZ_pos_bounds h1).1
  have hδ2r : (defectZ [c₂] : ℝ) ≤ 0 := by exact_mod_cast h2
  have hrat3 := defect_pos_methodB_ratio h3 hl3
  have hrat4 := defect_pos_methodB_ratio h4 hl4
  have h3K : (3 : ℝ) ^ circuitOdds w = (3 : ℝ) ^ n₁ * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise) := by
    have hKeq : circuitOdds w = n₁ + (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise) := by
      simp only [w, odds_append, odds_ones, show circuitOdds [c₁] = c₁.rise by simp [circuitOdds],
        show circuitOdds [c₂] = c₂.rise by simp [circuitOdds],
        show circuitOdds [c₃] = c₃.rise by simp [circuitOdds],
        show circuitOdds [c₄] = c₄.rise by simp [circuitOdds]]; omega
    rw [hKeq, pow_add]
  have h2S : (2 : ℝ) ^ circuitSteps w =
      (4 : ℝ) ^ n₁ * (2 : ℝ) ^ (c₁.rise + c₁.fall) * (4 : ℝ) ^ n₂ * (2 : ℝ) ^ (c₂.rise + c₂.fall) *
      (4 : ℝ) ^ n₃ * (2 : ℝ) ^ (c₃.rise + c₃.fall) * (4 : ℝ) ^ n₄ * (2 : ℝ) ^ (c₄.rise + c₄.fall) := by
    have hSeq : circuitSteps w = 2 * n₁ + (c₁.rise + c₁.fall) + 2 * n₂ + (c₂.rise + c₂.fall) +
        2 * n₃ + (c₃.rise + c₃.fall) + 2 * n₄ + (c₄.rise + c₄.fall) := by
      simp only [w, steps_append, steps_ones,
        show circuitSteps [c₁] = c₁.rise + c₁.fall by simp [circuitSteps],
        show circuitSteps [c₂] = c₂.rise + c₂.fall by simp [circuitSteps],
        show circuitSteps [c₃] = c₃.rise + c₃.fall by simp [circuitSteps],
        show circuitSteps [c₄] = c₄.rise + c₄.fall by simp [circuitSteps]]
    rw [hSeq, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add,
      ← four_pow_eq_two_mul' n₁, ← four_pow_eq_two_mul' n₂,
      ← four_pow_eq_two_mul' n₃, ← four_pow_eq_two_mul' n₄]
  have hsuf : (4 : ℝ) ^ n₁ * (defectZ suf : ℝ) <
      2 * (4 : ℝ) ^ n₁ * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise) +
      2 * (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise) := by
    rw [show suf = c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) from rfl,
      four_pert_suffix_defect]
    push_cast
    have hd2 : (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (c₁.rise + c₁.fall) * (4 : ℝ) ^ n₂ *
        (3 : ℝ) ^ (n₃ + c₃.rise + n₄ + c₄.rise) * (defectZ [c₂] : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos (by positivity) hδ2r)
    have ht1 : (4 : ℝ) ^ n₁ * ((3 : ℝ) ^ (n₂ + c₂.rise + n₃ + c₃.rise + n₄ + c₄.rise) * (defectZ [c₁] : ℝ)) <
        2 * (4 : ℝ) ^ n₁ * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise) := by
      have h' : (3 : ℝ) ^ (n₂ + c₂.rise + n₃ + c₃.rise + n₄ + c₄.rise) * (defectZ [c₁] : ℝ) <
          2 * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise) := by
        calc _ < (3 : ℝ) ^ (n₂ + c₂.rise + n₃ + c₃.rise + n₄ + c₄.rise) * (2 * (3 : ℝ) ^ c₁.rise) :=
              mul_lt_mul_of_pos_left hδ1r (by positivity)
          _ = 2 * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise) := by
              rw [show n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise =
                (n₂ + c₂.rise + n₃ + c₃.rise + n₄ + c₄.rise) + c₁.rise by omega, pow_add]; ring
      have := mul_lt_mul_of_pos_left h' (show (0 : ℝ) < (4 : ℝ) ^ n₁ by positivity)
      linarith only [this]
    have htail4 := tail_one_bound' n₄ c₄.rise c₄.fall hl4
    have ht3 : (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall) * (4 : ℝ) ^ (n₂ + n₃) *
        (3 : ℝ) ^ (n₄ + c₄.rise) * (defectZ [c₃] : ℝ)) < (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise) := by
      have hm := (mul_le_mul_of_nonneg_right htail4 (by exact_mod_cast h3.le : (0 : ℝ) ≤ defectZ [c₃])).trans_lt
        (mul_lt_mul_of_pos_left hrat3 (by positivity))
      calc _ = (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall) * (4 : ℝ) ^ (n₂ + n₃)) *
            ((3 : ℝ) ^ (n₄ + c₄.rise) * (defectZ [c₃] : ℝ)) := by ring
        _ < (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall) * (4 : ℝ) ^ (n₂ + n₃)) *
            (((4 : ℝ) ^ n₄ * (2 : ℝ) ^ (c₄.rise + c₄.fall) * (3 / 2 : ℝ) ^ c₄.rise) *
              ((2 : ℝ) ^ (c₃.rise + c₃.fall) * (3 / 2 : ℝ) ^ c₃.rise)) := mul_lt_mul_of_pos_left hm (by positivity)
        _ = (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise) := by
            rw [h2S, show c₁.rise + c₁.fall + c₂.rise + c₂.fall = (c₁.rise + c₁.fall) + (c₂.rise + c₂.fall) by omega,
              pow_add, pow_add, pow_add]; ring
    have ht4 : (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall) *
        (4 : ℝ) ^ (n₂ + n₃ + n₄) * (defectZ [c₄] : ℝ)) < (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise) := by
      have hge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ c₃.rise := one_le_pow₀ (by norm_num)
      calc _ < (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall) *
            (4 : ℝ) ^ (n₂ + n₃ + n₄) * ((2 : ℝ) ^ (c₄.rise + c₄.fall) * (3 / 2 : ℝ) ^ c₄.rise)) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hrat4 (by positivity)) (by positivity)
        _ = (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ c₄.rise := by
            rw [h2S, show c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall =
              (c₁.rise + c₁.fall) + (c₂.rise + c₂.fall) + (c₃.rise + c₃.fall) by omega,
              pow_add, pow_add, pow_add, pow_add]; ring
        _ ≤ (2 : ℝ) ^ circuitSteps w * ((3 / 2 : ℝ) ^ c₃.rise * (3 / 2 : ℝ) ^ c₄.rise) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hge1) (by positivity)
        _ = (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise) := by rw [pow_add]
    linarith only [hd2, ht1, ht3, ht4]
  constructor
  · have h2Dr : 2 * (cutDen w : ℝ) ≤ (defectZ suf : ℝ) := by exact_mod_cast h2D
    have hA : 2 * (4 : ℝ) ^ n₁ * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise) <
        (4 : ℝ) ^ n₁ * (2 * U * (cutDen w : ℝ) / (3 : ℝ) ^ n₁) := by
      rw [mul_div_assoc', lt_div_iff₀ (by positivity)]
      calc 2 * (4 : ℝ) ^ n₁ * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise) * (3 : ℝ) ^ n₁
          = 2 * (4 : ℝ) ^ n₁ * (3 : ℝ) ^ circuitOdds w := by rw [h3K]; ring
        _ < 2 * (4 : ℝ) ^ n₁ * (U * (cutDen w : ℝ)) := mul_lt_mul_of_pos_left h3U_mul (by positivity)
        _ = (4 : ℝ) ^ n₁ * (2 * U * (cutDen w : ℝ)) := by ring
    have hcomb : (4 : ℝ) ^ n₁ * (cutDen w : ℝ) * 2 <
        (4 : ℝ) ^ n₁ * (cutDen w : ℝ) *
          (2 * U / (3 : ℝ) ^ n₁ + 2 * U * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise) / (4 : ℝ) ^ n₁) := by
      have hmid : (4 : ℝ) ^ n₁ * (2 * (cutDen w : ℝ)) <
          (4 : ℝ) ^ n₁ * (2 * U * (cutDen w : ℝ) / (3 : ℝ) ^ n₁) +
          2 * (U * (cutDen w : ℝ)) * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise) := by
        have hstep := (mul_le_mul_of_nonneg_left h2Dr (show (0 : ℝ) ≤ (4 : ℝ) ^ n₁ by positivity)).trans_lt hsuf
        rw [h2S_U] at hstep; linarith only [hstep, hA]
      have hring : (4 : ℝ) ^ n₁ * (cutDen w : ℝ) *
            (2 * U / (3 : ℝ) ^ n₁ + 2 * U * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise) / (4 : ℝ) ^ n₁) =
          (4 : ℝ) ^ n₁ * (2 * U * (cutDen w : ℝ) / (3 : ℝ) ^ n₁) +
          2 * (U * (cutDen w : ℝ)) * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise) := by
        have h4ne : ((4 : ℝ) ^ n₁) ≠ 0 := by positivity
        field_simp [h4ne]
      linarith only [hmid, hring]
    exact lt_of_mul_lt_mul_left hcomb (by positivity)
  · have hrr : (cutDen w : ℝ) * ((2 : ℝ) ^ c₁.rise - 2) ≤ (3 : ℝ) ^ n₁ * (defectZ suf : ℝ) := by exact_mod_cast hr
    have h34 : (3 : ℝ) ^ n₁ ≤ (4 : ℝ) ^ n₁ := pow_le_pow_left₀ (by norm_num) (by norm_num) n₁
    have hterm1 : (3 : ℝ) ^ n₁ * (2 * (4 : ℝ) ^ n₁ * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise)) <
        (4 : ℝ) ^ n₁ * (2 * U * (cutDen w : ℝ)) := by
      calc _ = 2 * (4 : ℝ) ^ n₁ * (3 : ℝ) ^ circuitOdds w := by rw [h3K]; ring
        _ < 2 * (4 : ℝ) ^ n₁ * (U * (cutDen w : ℝ)) := mul_lt_mul_of_pos_left h3U_mul (by positivity)
        _ = (4 : ℝ) ^ n₁ * (2 * U * (cutDen w : ℝ)) := by ring
    have hterm2 : (3 : ℝ) ^ n₁ * (2 * (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise)) ≤
        (4 : ℝ) ^ n₁ * (2 * (U * (cutDen w : ℝ)) * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise)) := by
      rw [h2S_U]; exact mul_le_mul_of_nonneg_right h34 (by positivity)
    have h4mul : (4 : ℝ) ^ n₁ * ((cutDen w : ℝ) * ((2 : ℝ) ^ c₁.rise - 2)) <
        (4 : ℝ) ^ n₁ * ((cutDen w : ℝ) * (2 * U + 2 * U * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise))) := by
      have hle : (4 : ℝ) ^ n₁ * ((cutDen w : ℝ) * ((2 : ℝ) ^ c₁.rise - 2)) ≤
          (3 : ℝ) ^ n₁ * ((4 : ℝ) ^ n₁ * (defectZ suf : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hrr (show (0 : ℝ) ≤ (4 : ℝ) ^ n₁ by positivity)
        linarith only [this]
      calc _ ≤ (3 : ℝ) ^ n₁ * ((4 : ℝ) ^ n₁ * (defectZ suf : ℝ)) := hle
        _ < (3 : ℝ) ^ n₁ * (2 * (4 : ℝ) ^ n₁ * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise) +
              2 * (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise)) := mul_lt_mul_of_pos_left hsuf (by positivity)
        _ = (3 : ℝ) ^ n₁ * (2 * (4 : ℝ) ^ n₁ * (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise)) +
              (3 : ℝ) ^ n₁ * (2 * (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise)) := by ring
        _ < (4 : ℝ) ^ n₁ * (2 * U * (cutDen w : ℝ)) +
              (4 : ℝ) ^ n₁ * (2 * (U * (cutDen w : ℝ)) * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise)) := by linarith only [hterm1, hterm2]
        _ = (4 : ℝ) ^ n₁ * ((cutDen w : ℝ) * (2 * U + 2 * U * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise))) := by ring
    have h2' := lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left h4mul (by positivity)) hDpos.le
    have hUle : U ≤ U * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise) :=
      le_mul_of_one_le_right (by linarith only [hU1]) (one_le_pow₀ (by norm_num))
    have h2k : (2 : ℝ) ^ c₁.rise < 8 * U * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise) := by linarith only [h2', hUle, hU1]
    have h := lt_of_two_pow_lt' h2k
    rw [lg_mul (by positivity) (by positivity), lg_mul (by norm_num) (by linarith only [hU1]),
      show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, lg_two_pow'] at h
    have h32 := lg_three_halves_pow_le' (c₃.rise + c₄.rise)
    push_cast at h32; norm_num at h; linarith only [h, h32]

/-- Helper: Method B cut on `(-, +, +, +)` (`c₁ ≤ 0`, `c₂, c₃, c₄ > 0`). -/
private theorem four_pert_cut_nppp_methodB {n₁ n₂ n₃ n₄ x : ℕ} {c₁ c₂ c₃ c₄ : Circuit}
    (p : CircuitPath x (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) x)
    (hx : x ≠ 1)
    (h1 : defectZ [c₁] ≤ 0) (h2 : 0 < defectZ [c₂])
    (h3 : 0 < defectZ [c₃]) (h4 : 0 < defectZ [c₄]) :
    let L := lg (cycleU (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]))
    (n₁ : ℝ) < (1 / 2 : ℝ) * (1 + L + (3 / 5 : ℝ) * ((c₂.rise : ℝ) + c₃.rise + c₄.rise)) ∧
    (c₁.rise : ℝ) < 3 + L + (3 / 5 : ℝ) * ((c₂.rise : ℝ) + c₃.rise + c₄.rise) := by
  let w := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]
  change (n₁ : ℝ) < (1 / 2 : ℝ) * (1 + lg (cycleU w) + (3 / 5 : ℝ) * ((c₂.rise : ℝ) + c₃.rise + c₄.rise)) ∧
    (c₁.rise : ℝ) < 3 + lg (cycleU w) + (3 / 5 : ℝ) * ((c₂.rise : ℝ) + c₃.rise + c₄.rise)
  have ne : w ≠ [] := by simp [w]
  have hv : ValidWord w := dpath_valid (dpath_one_iff.mpr p)
  have hl2 : 1 ≤ c₂.fall := (hv c₂ (by simp [w])).2
  have hl3 : 1 ≤ c₃.fall := (hv c₃ (by simp [w])).2
  have hl4 : 1 ≤ c₄.fall := (hv c₄ (by simp [w])).2
  have hDpos := cutDen_pos_real' p ne
  have hU1 := cycleU_gt_one p ne
  set U : ℝ := cycleU w
  have h2S_U : (2 : ℝ) ^ circuitSteps w = U * (cutDen w : ℝ) := by
    rw [show U = (2 : ℝ) ^ circuitSteps w / (cutDen w : ℝ) from rfl, div_mul_cancel₀ _ hDpos.ne']
  let suf := c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄])
  have hw : w = ones n₁ ++ suf := by simp [w, suf, List.append_assoc]
  obtain ⟨-, h2D, hr⟩ := block_start_defect_and_rise (by rwa [← hw] : CircuitPath x (ones n₁ ++ suf) x) hx
  rw [← hw] at h2D hr
  have h2S : (2 : ℝ) ^ circuitSteps w =
      (4 : ℝ) ^ n₁ * (2 : ℝ) ^ (c₁.rise + c₁.fall) * (4 : ℝ) ^ n₂ * (2 : ℝ) ^ (c₂.rise + c₂.fall) *
      (4 : ℝ) ^ n₃ * (2 : ℝ) ^ (c₃.rise + c₃.fall) * (4 : ℝ) ^ n₄ * (2 : ℝ) ^ (c₄.rise + c₄.fall) := by
    have hSeq : circuitSteps w = 2 * n₁ + (c₁.rise + c₁.fall) + 2 * n₂ + (c₂.rise + c₂.fall) +
        2 * n₃ + (c₃.rise + c₃.fall) + 2 * n₄ + (c₄.rise + c₄.fall) := by
      simp only [w, steps_append, steps_ones,
        show circuitSteps [c₁] = c₁.rise + c₁.fall by simp [circuitSteps],
        show circuitSteps [c₂] = c₂.rise + c₂.fall by simp [circuitSteps],
        show circuitSteps [c₃] = c₃.rise + c₃.fall by simp [circuitSteps],
        show circuitSteps [c₄] = c₄.rise + c₄.fall by simp [circuitSteps]]
    rw [hSeq, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add,
      ← four_pow_eq_two_mul' n₁, ← four_pow_eq_two_mul' n₂,
      ← four_pow_eq_two_mul' n₃, ← four_pow_eq_two_mul' n₄]
  have hsuf : (4 : ℝ) ^ n₁ * (defectZ suf : ℝ) <
      3 * (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise) := by
    rw [show suf = c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) from rfl,
      four_pert_suffix_defect]
    push_cast
    have hd1 : (4 : ℝ) ^ n₁ * ((3 : ℝ) ^ (n₂ + c₂.rise + n₃ + c₃.rise + n₄ + c₄.rise) * (defectZ [c₁] : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by exact_mod_cast h1))
    have htail3 := tail_one_bound' n₃ c₃.rise c₃.fall hl3
    have htail4 := tail_one_bound' n₄ c₄.rise c₄.fall hl4
    have htail34 : (3 : ℝ) ^ (n₃ + c₃.rise + n₄ + c₄.rise) ≤
        (4 : ℝ) ^ n₃ * (2 : ℝ) ^ (c₃.rise + c₃.fall) * (4 : ℝ) ^ n₄ * (2 : ℝ) ^ (c₄.rise + c₄.fall) *
          (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise) := by
      have hm := mul_le_mul htail3 htail4 (by positivity) (by positivity)
      have hL : (3 : ℝ) ^ (n₃ + c₃.rise + n₄ + c₄.rise) = (3 : ℝ) ^ (n₃ + c₃.rise) * (3 : ℝ) ^ (n₄ + c₄.rise) := by
        rw [show n₃ + c₃.rise + n₄ + c₄.rise = (n₃ + c₃.rise) + (n₄ + c₄.rise) by omega, pow_add]
      have hR : ((4 : ℝ) ^ n₃ * (2 : ℝ) ^ (c₃.rise + c₃.fall) * (3 / 2 : ℝ) ^ c₃.rise) *
          ((4 : ℝ) ^ n₄ * (2 : ℝ) ^ (c₄.rise + c₄.fall) * (3 / 2 : ℝ) ^ c₄.rise) =
          (4 : ℝ) ^ n₃ * (2 : ℝ) ^ (c₃.rise + c₃.fall) * (4 : ℝ) ^ n₄ * (2 : ℝ) ^ (c₄.rise + c₄.fall) *
            (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise) := by rw [pow_add]; ring
      linarith only [hm, hL, hR]
    have hrat2 := defect_pos_methodB_ratio h2 hl2
    have hrat3 := defect_pos_methodB_ratio h3 hl3
    have hrat4 := defect_pos_methodB_ratio h4 hl4
    have ht2 : (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (c₁.rise + c₁.fall) * (4 : ℝ) ^ n₂ *
        (3 : ℝ) ^ (n₃ + c₃.rise + n₄ + c₄.rise) * (defectZ [c₂] : ℝ)) <
        (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise) := by
      have hm := (mul_le_mul_of_nonneg_right htail34 (by exact_mod_cast h2.le : (0 : ℝ) ≤ defectZ [c₂])).trans_lt
        (mul_lt_mul_of_pos_left hrat2 (by positivity))
      calc _ = (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (c₁.rise + c₁.fall) * (4 : ℝ) ^ n₂) *
            ((3 : ℝ) ^ (n₃ + c₃.rise + n₄ + c₄.rise) * (defectZ [c₂] : ℝ)) := by ring
        _ < (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (c₁.rise + c₁.fall) * (4 : ℝ) ^ n₂) *
            (((4 : ℝ) ^ n₃ * (2 : ℝ) ^ (c₃.rise + c₃.fall) * (4 : ℝ) ^ n₄ * (2 : ℝ) ^ (c₄.rise + c₄.fall) *
              (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise)) * ((2 : ℝ) ^ (c₂.rise + c₂.fall) * (3 / 2 : ℝ) ^ c₂.rise)) :=
            mul_lt_mul_of_pos_left hm (by positivity)
        _ = (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise) := by
            rw [h2S, show c₂.rise + c₃.rise + c₄.rise = c₂.rise + (c₃.rise + c₄.rise) by omega,
              pow_add (3 / 2 : ℝ) c₂.rise (c₃.rise + c₄.rise)]; ring
    have ht3 : (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall) * (4 : ℝ) ^ (n₂ + n₃) *
        (3 : ℝ) ^ (n₄ + c₄.rise) * (defectZ [c₃] : ℝ)) <
        (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise) := by
      have hm := (mul_le_mul_of_nonneg_right htail4 (by exact_mod_cast h3.le : (0 : ℝ) ≤ defectZ [c₃])).trans_lt
        (mul_lt_mul_of_pos_left hrat3 (by positivity))
      have hge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ c₂.rise := one_le_pow₀ (by norm_num)
      calc _ = (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall) * (4 : ℝ) ^ (n₂ + n₃)) *
            ((3 : ℝ) ^ (n₄ + c₄.rise) * (defectZ [c₃] : ℝ)) := by ring
        _ < (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall) * (4 : ℝ) ^ (n₂ + n₃)) *
            (((4 : ℝ) ^ n₄ * (2 : ℝ) ^ (c₄.rise + c₄.fall) * (3 / 2 : ℝ) ^ c₄.rise) *
              ((2 : ℝ) ^ (c₃.rise + c₃.fall) * (3 / 2 : ℝ) ^ c₃.rise)) := mul_lt_mul_of_pos_left hm (by positivity)
        _ = (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise) := by
            rw [h2S, show c₁.rise + c₁.fall + c₂.rise + c₂.fall = (c₁.rise + c₁.fall) + (c₂.rise + c₂.fall) by omega,
              pow_add, pow_add, pow_add]; ring
        _ ≤ (2 : ℝ) ^ circuitSteps w * ((3 / 2 : ℝ) ^ c₂.rise * (3 / 2 : ℝ) ^ (c₃.rise + c₄.rise)) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hge1) (by positivity)
        _ = (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise) := by
            rw [show c₂.rise + c₃.rise + c₄.rise = c₂.rise + (c₃.rise + c₄.rise) by omega,
              pow_add (3 / 2 : ℝ) c₂.rise (c₃.rise + c₄.rise)]
    have ht4 : (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall) *
        (4 : ℝ) ^ (n₂ + n₃ + n₄) * (defectZ [c₄] : ℝ)) <
        (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise) := by
      have hge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise) := one_le_pow₀ (by norm_num)
      calc _ < (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall) *
            (4 : ℝ) ^ (n₂ + n₃ + n₄) * ((2 : ℝ) ^ (c₄.rise + c₄.fall) * (3 / 2 : ℝ) ^ c₄.rise)) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hrat4 (by positivity)) (by positivity)
        _ = (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ c₄.rise := by
            rw [h2S, show c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall =
              (c₁.rise + c₁.fall) + (c₂.rise + c₂.fall) + (c₃.rise + c₃.fall) by omega,
              pow_add, pow_add, pow_add, pow_add]; ring
        _ ≤ (2 : ℝ) ^ circuitSteps w * ((3 / 2 : ℝ) ^ (c₂.rise + c₃.rise) * (3 / 2 : ℝ) ^ c₄.rise) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hge1) (by positivity)
        _ = (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise) := by
            rw [pow_add (3 / 2 : ℝ) (c₂.rise + c₃.rise) c₄.rise]
    linarith only [hd1, ht2, ht3, ht4]
  have h2Dr : 2 * (cutDen w : ℝ) ≤ (defectZ suf : ℝ) := by exact_mod_cast h2D
  constructor
  · have h4lt : (4 : ℝ) ^ n₁ < 2 * U * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise) := by
      have h1' : (2 * (cutDen w : ℝ)) * (4 : ℝ) ^ n₁ <
          (2 * (cutDen w : ℝ)) * ((3 / 2 : ℝ) * U * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise)) := by
        calc _ = (4 : ℝ) ^ n₁ * (2 * (cutDen w : ℝ)) := by ring
          _ ≤ (4 : ℝ) ^ n₁ * (defectZ suf : ℝ) := mul_le_mul_of_nonneg_left h2Dr (by positivity)
          _ < 3 * (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise) := hsuf
          _ = (2 * (cutDen w : ℝ)) * ((3 / 2 : ℝ) * U * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise)) := by rw [h2S_U]; ring
      have h2' := lt_of_mul_lt_mul_left h1' (by positivity)
      have hpos : (0 : ℝ) < U * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise) := by positivity
      linarith only [h2', hpos]
    have h := lt_of_four_pow_lt' h4lt
    rw [lg_mul (by positivity) (by positivity), lg_mul (by norm_num) (by linarith only [hU1]), lg_two] at h
    have h32 := lg_three_halves_pow_le' (c₂.rise + c₃.rise + c₄.rise)
    push_cast at h32; linarith only [h, h32]
  · have hrr : (cutDen w : ℝ) * ((2 : ℝ) ^ c₁.rise - 2) ≤ (3 : ℝ) ^ n₁ * (defectZ suf : ℝ) := by exact_mod_cast hr
    have h34 : (3 : ℝ) ^ n₁ ≤ (4 : ℝ) ^ n₁ := pow_le_pow_left₀ (by norm_num) (by norm_num) n₁
    have h2lt : (2 : ℝ) ^ c₁.rise < 8 * U * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise) := by
      have h1' : (cutDen w : ℝ) * ((2 : ℝ) ^ c₁.rise - 2) <
          (cutDen w : ℝ) * (3 * U * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise)) := by
        calc _ ≤ (3 : ℝ) ^ n₁ * (defectZ suf : ℝ) := hrr
          _ ≤ (4 : ℝ) ^ n₁ * (defectZ suf : ℝ) := mul_le_mul_of_nonneg_right h34 (by linarith only [h2Dr, hDpos])
          _ < 3 * (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise) := hsuf
          _ = (cutDen w : ℝ) * (3 * U * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise)) := by rw [h2S_U]; ring
      have h2' := lt_of_mul_lt_mul_left h1' hDpos.le
      have hprod1 : (1 : ℝ) ≤ U * (3 / 2 : ℝ) ^ (c₂.rise + c₃.rise + c₄.rise) :=
        one_le_mul_of_one_le_of_one_le hU1.le (one_le_pow₀ (by norm_num))
      linarith only [h2', hprod1]
    have h := lt_of_two_pow_lt' h2lt
    rw [lg_mul (by positivity) (by positivity), lg_mul (by norm_num) (by linarith only [hU1]),
      show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, lg_two_pow'] at h
    have h32 := lg_three_halves_pow_le' (c₂.rise + c₃.rise + c₄.rise)
    push_cast at h32; norm_num at h; linarith only [h, h32]

/-- **Unconditional `r = 4` One-Negative Three-Positive Exclusion (`(-, +, +, +)`):**
No nontrivial positive Collatz cycle exists on ANY four-perturbation word with
`defectZ [c₁] ≤ 0`, `0 < defectZ [c₂]`, `0 < defectZ [c₃]`, `0 < defectZ [c₄]`,
for ALL trivial block lengths `n₁, n₂, n₃, n₄` and ALL rises/falls. -/
theorem four_perturbation_one_neg_three_pos_no_cycle
    (n₁ n₂ n₃ n₄ k₁ l₁ k₂ l₂ k₃ l₃ k₄ l₄ x : ℕ)
    (p : CircuitPath x
      (ones n₁ ++ [⟨k₁, l₁⟩] ++ ones n₂ ++ [⟨k₂, l₂⟩] ++ ones n₃ ++ [⟨k₃, l₃⟩] ++ ones n₄ ++ [⟨k₄, l₄⟩]) x)
    (h1 : defectZ [⟨k₁, l₁⟩] ≤ 0) (h2 : 0 < defectZ [⟨k₂, l₂⟩])
    (h3 : 0 < defectZ [⟨k₃, l₃⟩]) (h4 : 0 < defectZ [⟨k₄, l₄⟩]) : x = 1 := by
  by_contra hx
  let c₁ : Circuit := ⟨k₁, l₁⟩
  let c₂ : Circuit := ⟨k₂, l₂⟩
  let c₃ : Circuit := ⟨k₃, l₃⟩
  let c₄ : Circuit := ⟨k₄, l₄⟩
  let w := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]
  have ne : w ≠ [] := by simp [w]
  have hU1 := cycleU_gt_one p ne
  set U : ℝ := cycleU w
  set L : ℝ := lg U
  have hLpos : 0 < L := by have := lg_lt_lg (by norm_num) hU1; rwa [lg_one] at this
  have hKeq : circuitOdds w = n₁ + n₂ + n₃ + n₄ + k₁ + k₂ + k₃ + k₄ := by
    simp only [w, c₁, c₂, c₃, c₄, odds_append, odds_ones, odds_singleton]; omega
  -- Cut 1: (-, +, +, +)
  obtain ⟨hn1_lg, hk1_lg⟩ := four_pert_cut_nppp_methodB p hx h1 h2 h3 h4
  -- Cut 2: rotate to (+, +, +, -)
  have hsp2 : w = (ones n₁ ++ [c₁]) ++ (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) := by
    simp [w, List.append_assoc]
  obtain ⟨y2, hy2, py2⟩ := circuitPath_rotate_nontrivial
    (a := ones n₁ ++ [c₁]) (b := ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) (by rwa [← hsp2]) hx
  have hU2 : cycleU (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄] ++ ones n₁ ++ [c₁]) = U := by
    have := (cycleU_rotate (ones n₁ ++ [c₁]) (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄])).symm
    simpa [U, hsp2, List.append_assoc] using this
  obtain ⟨hn2_pow, hk2_pow⟩ := four_pert_cut_pppn_methodA (by simpa [List.append_assoc] using py2) hy2 h2 h3 h4 h1
  rw [hU2] at hn2_pow hk2_pow
  -- Cut 3: rotate to (+, +, -, +)
  have hsp3 : w = (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) ++ (ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) := by
    simp [w, List.append_assoc]
  obtain ⟨y3, hy3, py3⟩ := circuitPath_rotate_nontrivial
    (a := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) (b := ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) (by rwa [← hsp3]) hx
  have hU3 : cycleU (ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄] ++ ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) = U := by
    have := (cycleU_rotate (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) (ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄])).symm
    simpa [U, hsp3, List.append_assoc] using this
  obtain ⟨hn3_of_n4, hk3_of_n4⟩ := four_pert_cut_ppnp_mixed (by simpa [List.append_assoc] using py3) hy3 h3 h4 h1 h2
    (by rwa [hU3])
  rw [hU3] at hn3_of_n4 hk3_of_n4
  -- Cut 4: rotate to (+, -, +, +)
  have hsp4 : w = (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) ++ (ones n₄ ++ [c₄]) := by
    simp [w, List.append_assoc]
  obtain ⟨y4, hy4, py4⟩ := circuitPath_rotate_nontrivial
    (a := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) (b := ones n₄ ++ [c₄]) (by rwa [← hsp4]) hx
  have hU4 : cycleU (ones n₄ ++ [c₄] ++ ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) = U := by
    have := (cycleU_rotate (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) (ones n₄ ++ [c₄])).symm
    simpa [U, hsp4, List.append_assoc] using this
  obtain ⟨hcut4, hk4_lg⟩ := four_pert_cut_pnpp_mixed (by simpa [List.append_assoc] using py4) hy4 h4 h1 h2 h3
  rw [hU4] at hcut4 hk4_lg
  -- Linear bounds from Cut 2
  have hn2_of_n34 : (n₂ : ℝ) < (2 / 3 : ℝ) * (3 + (5 / 12 : ℝ) * ((n₃ : ℝ) + n₄) + L) := by
    have h := lt_of_three_pow_lt' hn2_pow
    rw [lg_mul (by positivity) (by linarith only [hU1]), lg_mul (by norm_num) (by positivity),
      show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, lg_two_pow'] at h
    have h43 := lg_four_thirds_pow_le' (n₃ + n₄)
    push_cast at h43; norm_num at h; linarith only [h, h43]
  have hk2_of_n34 : (k₂ : ℝ) < 4 + (5 / 12 : ℝ) * ((n₃ : ℝ) + n₄) + L := by
    have h := lt_of_two_pow_lt' hk2_pow
    rw [lg_mul (by positivity) (by linarith only [hU1]), lg_mul (by norm_num) (by positivity),
      show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, lg_two_pow'] at h
    have h43 := lg_four_thirds_pow_le' (n₃ + n₄)
    push_cast at h43; norm_num at h; linarith only [h, h43]
  -- Eliminate n₄ from Cut 4
  have hn4_lg : (n₄ : ℝ) < (5088 / 2575 : ℝ) * L + 2268 / 515 := by
    have hsplit : 1 < 2 * U / (3 : ℝ) ^ n₄ ∨ 1 < 2 * U * (3 / 2 : ℝ) ^ (k₂ + k₃) / (4 : ℝ) ^ n₄ := by
      by_contra h; push Not at h; linarith only [h, hcut4]
    rcases hsplit with h4a | h4b
    · have h := lt_of_three_pow_lt' ((one_lt_div (by positivity)).mp h4a)
      rw [lg_mul (by norm_num) (by linarith only [hU1]), lg_two] at h
      linarith only [h, hLpos]
    · have h := lt_of_four_pow_lt' ((one_lt_div (by positivity)).mp h4b)
      rw [lg_mul (by positivity) (by positivity), lg_mul (by norm_num) (by linarith only [hU1]), lg_two] at h
      have h32 := lg_three_halves_pow_le' (k₂ + k₃)
      push_cast at h32
      have hk2_of_n4 : (k₂ : ℝ) < (115 / 216 : ℝ) * n₄ + (13 / 9 : ℝ) * L + 29 / 6 := by
        linarith only [hk2_of_n34, hn3_of_n4]
      linarith only [h, h32, hk2_of_n4, hk3_of_n4]
  -- Sequential 2-variable substitutions (fast!)
  have hn3_lg : (n₃ : ℝ) < (832 / 515 : ℝ) * L + 332 / 103 := by linarith only [hn3_of_n4, hn4_lg]
  have hn2_lg : (n₂ : ℝ) < (2 / 3 : ℝ) * (3 + (5 / 12 : ℝ) *
      ((832 / 515 : ℝ) * L + 332 / 103 + ((5088 / 2575 : ℝ) * L + 2268 / 515)) + L) := by
    linarith only [hn2_of_n34, hn3_lg, hn4_lg]
  have hk2_lg : (k₂ : ℝ) < 4 + (5 / 12 : ℝ) *
      ((832 / 515 : ℝ) * L + 332 / 103 + ((5088 / 2575 : ℝ) * L + 2268 / 515)) + L := by
    linarith only [hk2_of_n34, hn3_lg, hn4_lg]
  have hk3_lg : (k₃ : ℝ) < 4 + (5 / 12 : ℝ) * ((5088 / 2575 : ℝ) * L + 2268 / 515) + (8 / 5 : ℝ) * L := by
    linarith only [hk3_of_n4, hn4_lg]
  have hlin : (circuitOdds w : ℝ) ≤ (2736013 / 115875 : ℝ) * L + 1402208 / 23175 := by
    have hKr : (circuitOdds w : ℝ) = (n₁ : ℝ) + n₂ + n₃ + n₄ + k₁ + k₂ + k₃ + k₄ := by exact_mod_cast hKeq
    have hsum_234 : (k₂ : ℝ) + k₃ + k₄ < (8 / 5 : ℝ) * ((k₂ : ℝ) + k₃) + L + 3 := by linarith only [hk4_lg]
    have hsum_1 : (n₁ : ℝ) + k₁ < (3 / 2 : ℝ) * L + (7 / 2 : ℝ) + (9 / 10 : ℝ) * ((k₂ : ℝ) + k₃ + k₄) := by
      linarith only [hn1_lg, hk1_lg]
    have hsum_all : (circuitOdds w : ℝ) <
        (n₂ : ℝ) + n₃ + n₄ + (3 / 2 : ℝ) * L + (7 / 2 : ℝ) + (19 / 10 : ℝ) * ((k₂ : ℝ) + k₃ + k₄) := by
      linarith only [hKr, hsum_1]
    have hsum_no4 : (circuitOdds w : ℝ) <
        (n₂ : ℝ) + n₃ + n₄ + (34 / 10 : ℝ) * L + (92 / 10 : ℝ) + (76 / 25 : ℝ) * ((k₂ : ℝ) + k₃) := by
      linarith only [hsum_all, hsum_234]
    linarith only [hsum_no4, hn2_lg, hn3_lg, hn4_lg, hk2_lg, hk3_lg]
  exact master_all_height_contradiction p ne hx (by norm_num) (by norm_num) hlin (by norm_num)

/-- **Flagship Synthesis — 14 of 16 Sign Classes of `r = 4` Multi-Perturbation Words Unconditionally Excluded:**
No nontrivial positive Collatz cycle exists on ANY four-perturbation word
`ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]`
whose defect sign pattern `(defectZ [c₁], defectZ [c₂], defectZ [c₃], defectZ [c₄])` is NOT strictly
alternating (`(-, +, -, +)` or `(+, -, +, -)`) — for ALL trivial block lengths `n₁, n₂, n₃, n₄`
and ALL rises/falls `kᵢ, lᵢ`! -/
theorem four_perturbation_non_alternating_no_cycle
    (n₁ n₂ n₃ n₄ k₁ l₁ k₂ l₂ k₃ l₃ k₄ l₄ x : ℕ)
    (p : CircuitPath x
      (ones n₁ ++ [⟨k₁, l₁⟩] ++ ones n₂ ++ [⟨k₂, l₂⟩] ++ ones n₃ ++ [⟨k₃, l₃⟩] ++ ones n₄ ++ [⟨k₄, l₄⟩]) x)
    (hnot_alt1 : ¬ (defectZ [⟨k₁, l₁⟩] ≤ 0 ∧ 0 < defectZ [⟨k₂, l₂⟩] ∧
                    defectZ [⟨k₃, l₃⟩] ≤ 0 ∧ 0 < defectZ [⟨k₄, l₄⟩]))
    (hnot_alt2 : ¬ (0 < defectZ [⟨k₁, l₁⟩] ∧ defectZ [⟨k₂, l₂⟩] ≤ 0 ∧
                    0 < defectZ [⟨k₃, l₃⟩] ∧ defectZ [⟨k₄, l₄⟩] ≤ 0)) : x = 1 := by
  by_contra hx
  let c₁ : Circuit := ⟨k₁, l₁⟩
  let c₂ : Circuit := ⟨k₂, l₂⟩
  let c₃ : Circuit := ⟨k₃, l₃⟩
  let c₄ : Circuit := ⟨k₄, l₄⟩
  let w := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]
  -- Helper rotations of a 4-perturbation word
  have rot1 : ∃ y, y ≠ 1 ∧
      CircuitPath y (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄] ++ ones n₁ ++ [c₁]) y := by
    have hsp : w = (ones n₁ ++ [c₁]) ++ (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) := by
      simp [w, List.append_assoc]
    obtain ⟨y, hy, py⟩ := circuitPath_rotate_nontrivial
      (a := ones n₁ ++ [c₁]) (b := ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) (by rwa [← hsp]) hx
    exact ⟨y, hy, by simpa [List.append_assoc] using py⟩
  have rot2 : ∃ y, y ≠ 1 ∧
      CircuitPath y (ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄] ++ ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) y := by
    have hsp : w = (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) ++ (ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) := by
      simp [w, List.append_assoc]
    obtain ⟨y, hy, py⟩ := circuitPath_rotate_nontrivial
      (a := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) (b := ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) (by rwa [← hsp]) hx
    exact ⟨y, hy, by simpa [List.append_assoc] using py⟩
  have rot3 : ∃ y, y ≠ 1 ∧
      CircuitPath y (ones n₄ ++ [c₄] ++ ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) y := by
    have hsp : w = (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) ++ (ones n₄ ++ [c₄]) := by
      simp [w, List.append_assoc]
    obtain ⟨y, hy, py⟩ := circuitPath_rotate_nontrivial
      (a := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) (b := ones n₄ ++ [c₄]) (by rwa [← hsp]) hx
    exact ⟨y, hy, by simpa [List.append_assoc] using py⟩
  -- Helper: dispatch any ≤ 1 positive-defect 4-perturbation word via single_pos_defect_no_cycle_le_fifteen
  have single_kill : ∀ (a b c d : ℕ) (ca cb cc cd : Circuit) (y : ℕ),
      y ≠ 1 → defectZ [ca] ≤ 0 → defectZ [cb] ≤ 0 → defectZ [cc] ≤ 0 →
      CircuitPath y (ones a ++ [ca] ++ ones b ++ [cb] ++ ones c ++ [cc] ++ ones d ++ [cd]) y → False := by
    intro a b c d ca cb cc cd y hy ha hb hc py
    have hseg : segWord ([(a, ca), (b, cb), (c, cc)] ++ [(d, cd)]) =
        ones a ++ [ca] ++ ones b ++ [cb] ++ ones c ++ [cc] ++ ones d ++ [cd] := by
      simp [segWord_cons, segWord_nil, List.append_assoc]
    have py' : CircuitPath y (segWord ([(a, ca), (b, cb), (c, cc)] ++ [(d, cd)])) y := by rwa [hseg]
    exact hy (single_pos_defect_no_cycle_le_fifteen py' (by simp) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> assumption))
  by_cases h1 : 0 < defectZ [c₁]
  · by_cases h2 : 0 < defectZ [c₂]
    · by_cases h3 : 0 < defectZ [c₃]
      · by_cases h4 : 0 < defectZ [c₄]
        · -- (+, +, +, +)
          exact hx (four_perturbation_all_pos_no_cycle n₁ n₂ n₃ n₄ k₁ l₁ k₂ l₂ k₃ l₃ k₄ l₄ x p h1 h2 h3 h4)
        · -- (+, +, +, -) -> rot3 gives (-, +, +, +)
          obtain ⟨y, hy, py⟩ := rot3
          exact hy (four_perturbation_one_neg_three_pos_no_cycle n₄ n₁ n₂ n₃ k₄ l₄ k₁ l₁ k₂ l₂ k₃ l₃ y py
            (not_lt.mp h4) h1 h2 h3)
      · by_cases h4 : 0 < defectZ [c₄]
        · -- (+, +, -, +) -> rot2 gives (-, +, +, +)
          obtain ⟨y, hy, py⟩ := rot2
          exact hy (four_perturbation_one_neg_three_pos_no_cycle n₃ n₄ n₁ n₂ k₃ l₃ k₄ l₄ k₁ l₁ k₂ l₂ y py
            (not_lt.mp h3) h4 h1 h2)
        · -- (+, +, -, -) -> rot2 gives (-, -, +, +)
          obtain ⟨y, hy, py⟩ := rot2
          exact hy (four_perturbation_two_neg_two_pos_no_cycle n₃ n₄ n₁ n₂ k₃ l₃ k₄ l₄ k₁ l₁ k₂ l₂ y py
            (not_lt.mp h3) (not_lt.mp h4) h1 h2)
    · by_cases h3 : 0 < defectZ [c₃]
      · by_cases h4 : 0 < defectZ [c₄]
        · -- (+, -, +, +) -> rot1 gives (-, +, +, +)
          obtain ⟨y, hy, py⟩ := rot1
          exact hy (four_perturbation_one_neg_three_pos_no_cycle n₂ n₃ n₄ n₁ k₂ l₂ k₃ l₃ k₄ l₄ k₁ l₁ y py
            (not_lt.mp h2) h3 h4 h1)
        · -- (+, -, +, -) excluded by hnot_alt2
          exact hnot_alt2 ⟨h1, not_lt.mp h2, h3, not_lt.mp h4⟩
      · by_cases h4 : 0 < defectZ [c₄]
        · -- (+, -, -, +) -> rot1 gives (-, -, +, +)
          obtain ⟨y, hy, py⟩ := rot1
          exact hy (four_perturbation_two_neg_two_pos_no_cycle n₂ n₃ n₄ n₁ k₂ l₂ k₃ l₃ k₄ l₄ k₁ l₁ y py
            (not_lt.mp h2) (not_lt.mp h3) h4 h1)
        · -- (+, -, -, -) -> rot1 gives (-, -, -, +)
          obtain ⟨y, hy, py⟩ := rot1
          exact single_kill n₂ n₃ n₄ n₁ c₂ c₃ c₄ c₁ y hy (not_lt.mp h2) (not_lt.mp h3) (not_lt.mp h4) py
  · by_cases h2 : 0 < defectZ [c₂]
    · by_cases h3 : 0 < defectZ [c₃]
      · by_cases h4 : 0 < defectZ [c₄]
        · -- (-, +, +, +)
          exact hx (four_perturbation_one_neg_three_pos_no_cycle n₁ n₂ n₃ n₄ k₁ l₁ k₂ l₂ k₃ l₃ k₄ l₄ x p
            (not_lt.mp h1) h2 h3 h4)
        · -- (-, +, +, -) -> rot3 gives (-, -, +, +)
          obtain ⟨y, hy, py⟩ := rot3
          exact hy (four_perturbation_two_neg_two_pos_no_cycle n₄ n₁ n₂ n₃ k₄ l₄ k₁ l₁ k₂ l₂ k₃ l₃ y py
            (not_lt.mp h4) (not_lt.mp h1) h2 h3)
      · by_cases h4 : 0 < defectZ [c₄]
        · -- (-, +, -, +) excluded by hnot_alt1
          exact hnot_alt1 ⟨not_lt.mp h1, h2, not_lt.mp h3, h4⟩
        · -- (-, +, -, -) -> rot2 gives (-, -, -, +)
          obtain ⟨y, hy, py⟩ := rot2
          exact single_kill n₃ n₄ n₁ n₂ c₃ c₄ c₁ c₂ y hy (not_lt.mp h3) (not_lt.mp h4) (not_lt.mp h1) py
    · by_cases h3 : 0 < defectZ [c₃]
      · by_cases h4 : 0 < defectZ [c₄]
        · -- (-, -, +, +)
          exact hx (four_perturbation_two_neg_two_pos_no_cycle n₁ n₂ n₃ n₄ k₁ l₁ k₂ l₂ k₃ l₃ k₄ l₄ x p
            (not_lt.mp h1) (not_lt.mp h2) h3 h4)
        · -- (-, -, +, -) -> rot3 gives (-, -, -, +)
          obtain ⟨y, hy, py⟩ := rot3
          exact single_kill n₄ n₁ n₂ n₃ c₄ c₁ c₂ c₃ y hy (not_lt.mp h4) (not_lt.mp h1) (not_lt.mp h2) py
      · -- (-, -, -, +) and (-, -, -, -) both handled by single_kill!
        exact single_kill n₁ n₂ n₃ n₄ c₁ c₂ c₃ c₄ x hx (not_lt.mp h1) (not_lt.mp h2) (not_lt.mp h3) p

/-- **Complete `r = 4` Multi-Perturbation Classification Theorem:**
1. All 14 non-alternating sign classes of `r = 4` are 100% unconditionally excluded for ALL
   block lengths and ALL rises/falls;
2. The 2 remaining strictly alternating sign classes `(-, +, -, +)` and `(+, -, +, -)` meet
   the exact Method-B Perron spectral barrier `2 * lg (3 / 2) > 1` (and are unconditionally
   closed whenever the two positive rises satisfy `k_pos1 + k_pos2 ≤ 11500`). -/
theorem four_perturbation_complete_classification :
    (∀ (n₁ n₂ n₃ n₄ k₁ l₁ k₂ l₂ k₃ l₃ k₄ l₄ x : ℕ),
      CircuitPath x
        (ones n₁ ++ [⟨k₁, l₁⟩] ++ ones n₂ ++ [⟨k₂, l₂⟩] ++ ones n₃ ++ [⟨k₃, l₃⟩] ++ ones n₄ ++ [⟨k₄, l₄⟩]) x →
      ¬ (defectZ [⟨k₁, l₁⟩] ≤ 0 ∧ 0 < defectZ [⟨k₂, l₂⟩] ∧ defectZ [⟨k₃, l₃⟩] ≤ 0 ∧ 0 < defectZ [⟨k₄, l₄⟩]) →
      ¬ (0 < defectZ [⟨k₁, l₁⟩] ∧ defectZ [⟨k₂, l₂⟩] ≤ 0 ∧ 0 < defectZ [⟨k₃, l₃⟩] ∧ defectZ [⟨k₄, l₄⟩] ≤ 0) →
      x = 1) ∧
    ((1 : ℝ) < 2 * lg (3 / 2 : ℝ)) ∧
    (∀ (n₁ n₂ n₃ n₄ k₁ l₁ k₂ l₂ k₃ l₃ k₄ l₄ x : ℕ),
      CircuitPath x
        (ones n₁ ++ [⟨k₁, l₁⟩] ++ ones n₂ ++ [⟨k₂, l₂⟩] ++ ones n₃ ++ [⟨k₃, l₃⟩] ++ ones n₄ ++ [⟨k₄, l₄⟩]) x →
      defectZ [⟨k₁, l₁⟩] ≤ 0 → 0 < defectZ [⟨k₂, l₂⟩] →
      defectZ [⟨k₃, l₃⟩] ≤ 0 → 0 < defectZ [⟨k₄, l₄⟩] →
      k₂ + k₄ ≤ 11500 → x = 1) :=
  ⟨four_perturbation_non_alternating_no_cycle,
   four_perturbation_alternating_barrier.1,
   four_perturbation_alternating_no_cycle_of_pos_rises_le⟩

end Pillar3

/-! ## Axiom Audit — EVERY public theorem checked -/

#print axioms oddCoprime3_zero
#print axioms oddCoprime3_one
#print axioms oddCoprime3_decomp
#print axioms oddCoprime3_le
#print axioms oddCoprime3_pos_of_pos
#print axioms oddCoprime3_dvd_of_coprime23
#print axioms oddCoprime3_mul_two_three_pow
#print axioms cocycleDet_eq_fallSum_det
#print axioms cocycleDet_skew
#print axioms cocycleDet_self
#print axioms cocycleDet_append_left
#print axioms cocycleDet_append_right
#print axioms standardPair_det_smooth
#print axioms standardPair_mod_D_identity
#print axioms defectZ_rotate_identity
#print axioms standardPair_gcd_divides_det
#print axioms power_cycle_descends
#print axioms christoffel_exists_all_coprime
#print axioms cocycleDet_one_one_singleton
#print axioms cocycleDet_zero_iff
#print axioms cocycleDet_one_one_zero_iff
#print axioms christoffel_smooth_pair_no_cycle
#print axioms christoffel_smooth_singleton_families_no_cycle
#print axioms christoffel_smooth_pairs_explicit_no_cycle
#print axioms unconditional_cycle_cutDen_gt_pow
#print axioms christoffel_bounded_det_no_cycle
#print axioms christoffel_all_circuit_pairs_le_30000_no_cycle
#print axioms christoffel_any_pair_K_bound
#print axioms defectZ_block_swap
#print axioms defectZ_adjacent_swap
#print axioms one_swap_christoffel_sunit_congruence
#print axioms one_swap_breaks_coprimality
#print axioms four_perturbation_two_neg_two_pos_no_cycle
#print axioms four_perturbation_one_neg_three_pos_no_cycle
#print axioms four_perturbation_non_alternating_no_cycle
#print axioms four_perturbation_complete_classification

end Collatz.Wave16.ChristoffelCocycleAndFourPert
