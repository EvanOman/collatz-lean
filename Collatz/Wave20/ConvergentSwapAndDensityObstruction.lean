import Collatz.Wave17.GlobalSixPertAndStripSwaps

/-!
# Wave 20B — Cycle-equation obstructions on window rewrites of Christoffel words

Wave 17F showed that the size bounds of 17C/17E on swap neighbours of Christoffel words are
implied by unimodularity and never use the cycle equation.  This module uses the cycle equation
`cutDen w ∣ defectZ w` itself.

## Mechanism

For a `StandardPair [⟨1,1⟩] [⟨2,1⟩] u v` write `w₀ = u ++ v = a ++ X ++ b` and let
`w₁ = a ++ X' ++ b` be any word obtained by rewriting the window `X` into a word `X'` of the
same signature `(K, S)`.  Then, exactly and with no cycle hypothesis,

  `defectZ w₁ * D(u) - defectZ u * D = 6 * 2^(S - 3) * 3^(K(u) - 1) + 2^S(a) * 3^K(b) * D(u) * Δ`

with `D = D(w₀) = D(w₁)` and `Δ = defectZ X' - defectZ X`
(`christoffel_window_exact_identity`).  Every common divisor of `D` and `defectZ w₁` therefore
divides the right-hand side, and — being prime to `6` — divides each of the three *reduced
residues* `redA`, `redB`, `redC` obtained by cancelling `{2,3}`-units and using `2^S ≡ 3^K`
(`window_reduced_dvd`).  The residues are non-zero and, by the Christoffel prefix-height bounds
(`christoffel_prefix_height`), far smaller than `D`.  A closed path needs `D` itself to divide
them: contradiction.

## Results

* `christoffel_one_swap_no_cycle` (Pillar 1): no one-swap neighbour of a Christoffel pair with
  `D(v) < 0` (the pairs on the Stern–Brocot path of `log₂ 3`: the convergent and
  intermediate-convergent pairs) carries a Collatz cycle — every `K`, every swap position.
* `christoffel_half_window_no_cycle` (Pillar 2): the same for every flat rewriting of a prefix
  window carrying at most half of the odd steps of `v`; `half_window_class_large` counts the
  class (`2^(c·K)` words with `c ≈ 0.05` at the corridor convergents).
* `one_swap_common_divisor_cap`, `window_common_divisor_cap`, `one_swap_dcycle_offset_bound`,
  `window_dcycle_offset_bound`: the quantitative form, valid for `3n + d`: a common divisor of
  `D` and `t * defectZ w₁` is bounded by a reduced residue.
* `straddling_pair_swap_size`: beyond `K = 79,334` the residues are smaller than `D` (two-log
  linear forms); below, the flat-word floor of Waves 15D/17C applies.
* Acceptance tests of Waves 16D/17F: sign-only non-vacuity and convergent witnesses at `q_5`,
  `q_13`, `q_19`, `q_21` (`convergent_one_swap_witnesses`, `one_swap_class_sign_nonvacuous`,
  `half_window_class_sign_nonvacuous`, `convergent_size_criterion_holds`), hypothesis deletion
  (`christoffel_anchor_deletion_witness`) and the `3n + d` control
  (`one_swap_control_cycle_3n_plus_1015513`).

Nothing here proves or refutes `Collatz.Conjecture`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

namespace Collatz.Wave20.ConvergentSwapAndDensityObstruction

open Collatz Collatz.Theory Collatz.Wave3.TwoSidedCycles
open Collatz.Wave11.ArchimedeanSignAndPadicBaker Collatz.Wave12.RedTeam
open Collatz.Wave13A Collatz.Wave14A
open Collatz.Theory.EffectiveLinearFormsAndPade
open Collatz.Wave15.MultiPerturbationExclusion
open Collatz.Wave15D (FlatWord countOneOne countTwoOne flatDefectWeight
  flat_defect_pos_sum cutDenZ flat_signature_bijection)
open Collatz.Wave16.ChristoffelCocycleAndFourPert
open Collatz.Wave17.GlobalSixPertAndStripSwaps

/-! ## Section 0: elementary helpers -/

section Helpers

private theorem standardPair_counts {u v : List Circuit}
    (h : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) :
    1 ≤ circuitOdds u ∧ 2 ≤ circuitSteps u ∧ 2 ≤ circuitOdds v ∧ 3 ≤ circuitSteps v := by
  induction h with
  | base => exact ⟨by decide, by decide, by decide, by decide⟩
  | @left u v _ ih => rw [odds_append, steps_append]; omega
  | @right u v _ ih => rw [odds_append, steps_append]; omega

private theorem standardPair_flat {u v : List Circuit}
    (h : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) : FlatWord u ∧ FlatWord v := by
  induction h with
  | base =>
    exact ⟨fun c hc => Or.inl (List.mem_singleton.mp hc),
      fun c hc => Or.inr (List.mem_singleton.mp hc)⟩
  | left _ ih => exact ⟨ih.1, Collatz.Wave15D.flat_append_iff.mpr ih⟩
  | right _ ih => exact ⟨Collatz.Wave15D.flat_append_iff.mpr ih, ih.2⟩

private theorem standardPair_twoOne {u v : List Circuit}
    (h : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) : 1 ≤ countTwoOne v := by
  induction h with
  | base => decide
  | left _ ih => rw [Collatz.Wave15D.countTwoOne_append]; omega
  | right _ ih => exact ih

private theorem cutDenZ_coprime_smooth {w : List Circuit} (hK : 0 < circuitOdds w)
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

private theorem cutDenZ_odd {w : List Circuit} (hS : 0 < circuitSteps w) : Odd (cutDenZ w) := by
  unfold cutDenZ
  exact Even.sub_odd ((Int.even_pow.mpr ⟨by decide, hS.ne'⟩)) (Odd.pow (by decide))

/-- A closed path forces `D ∣ defectZ` over `ℤ`. -/
private theorem cycle_dvd_defectZ {x : ℕ} {w : List Circuit} (hp : CircuitPath x w x)
    (hne : w ≠ []) : cutDenZ w ∣ defectZ w ∧ 0 < cutDenZ w := by
  have hlt := closed_path_sign hp hne
  have h := cycle_defect hp hne
  have hc : (cutDen w : ℤ) = cutDenZ w := by
    unfold cutDen cutDenZ
    rw [Nat.cast_sub hlt.le]
    push_cast
    rfl
  rw [hc] at h
  refine ⟨⟨_, h.symm⟩, ?_⟩
  unfold cutDenZ
  have : (3 : ℤ) ^ circuitOdds w < 2 ^ circuitSteps w := by exact_mod_cast hlt
  linarith

/-- A `3n + d` cycle forces `D ∣ d * defectZ` over `ℤ`. -/
private theorem dcycle_dvd_defectZ {d x : ℕ} {w : List Circuit} (hp : DPath d x w x) :
    cutDenZ w ∣ (d : ℤ) * defectZ w := by
  have h := dpath_cycle_identity hp
  refine ⟨(x : ℤ) - d, ?_⟩
  unfold defectZ cutDenZ
  linear_combination (-1 : ℤ) * h

private theorem abs_sub_mul_le {p q c M : ℤ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : 0 ≤ c)
    (h1 : p * c ≤ M) (h2 : q * c ≤ M) : |p - q| * c ≤ M := by
  rcases le_total p q with h | h
  · rw [abs_of_nonpos (by linarith)]
    nlinarith [mul_nonneg hp hc]
  · rw [abs_of_nonneg (by linarith)]
    nlinarith [mul_nonneg hq hc]

/-- Power comparison along a line of slope `S / K`. -/
private theorem pow_mix {S K s k h : ℕ} (hsign : 3 ^ K ≤ 2 ^ S) (hk : k ≤ K)
    (hh : s * K ≤ k * S + h) : (2 ^ s * 3 ^ (K - k)) ^ K ≤ 2 ^ h * (2 ^ S) ^ K := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  calc (2 ^ s * 3 ^ j) ^ (k + j) = 2 ^ (s * (k + j)) * (3 ^ (k + j)) ^ j := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm j (k + j)]
    _ ≤ 2 ^ (k * S + h) * (2 ^ S) ^ j :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hh) (Nat.pow_le_pow_left hsign j)
    _ = 2 ^ h * (2 ^ S) ^ (k + j) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        ring

private theorem mix_le0 {S K s k : ℕ} (hK : 0 < K) (hsign : 3 ^ K ≤ 2 ^ S) (hk : k ≤ K)
    (hh : s * K ≤ k * S) : 2 ^ s * 3 ^ (K - k) ≤ 2 ^ S := by
  have h := pow_mix (h := 0) hsign hk (by omega)
  rw [pow_zero, one_mul] at h
  exact (Nat.pow_le_pow_iff_left hK.ne').mp h

private theorem mix_le1 {S K s k : ℕ} (hK : 0 < K) (hsign : 3 ^ K ≤ 2 ^ S) (hk : k ≤ K)
    (hh : s * K ≤ k * S + K) : 2 ^ s * 3 ^ (K - k) ≤ 2 * 2 ^ S := by
  have h := pow_mix (h := K) hsign hk hh
  rw [← mul_pow] at h
  exact (Nat.pow_le_pow_iff_left hK.ne').mp h

end Helpers

/-! ## Section 1: the window identity and its three reduced residues -/

section WindowIdentity

/-- **Window jump.** Rewriting a window `X` into a word `X'` of the same signature changes the
defect by `2^S(a) * 3^K(b) * (defectZ X' - defectZ X)`.  No hypothesis on the words. -/
theorem window_defectZ_jump (a X X' b : List Circuit)
    (hK : circuitOdds X' = circuitOdds X) (hS : circuitSteps X' = circuitSteps X) :
    defectZ (a ++ X' ++ b) - defectZ (a ++ X ++ b) =
      (2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * (defectZ X' - defectZ X) := by
  rw [defectZ_append (a ++ X') b, defectZ_append (a ++ X) b, defectZ_append a X',
    defectZ_append a X, steps_append, steps_append, hK, hS]
  ring

/-- **Exact window identity on Christoffel words** (no cycle hypothesis, every `K`). -/
theorem christoffel_window_exact_identity {u v a X X' b : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = a ++ X ++ b)
    (hK : circuitOdds X' = circuitOdds X) (hS : circuitSteps X' = circuitSteps X) :
    defectZ (a ++ X' ++ b) * cutDenZ u - defectZ u * cutDenZ (u ++ v) =
      6 * (2 : ℤ) ^ (circuitSteps (u ++ v) - 3) * 3 ^ (circuitOdds u - 1) +
        (2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * cutDenZ u *
          (defectZ X' - defectZ X) := by
  have hj := window_defectZ_jump a X X' b hK hS
  rw [← heq] at hj
  have hd := standardFlatPair_det_u_exact huv
  unfold cocycleDet at hd
  linear_combination cutDenZ u * hj - hd

/-- Reduced residue for a window inside the last `K(u)` odd steps (`K(b) + 1 ≤ K(u)`). -/
def redA (u X X' b : List Circuit) : ℤ :=
  6 * (2 : ℤ) ^ (circuitSteps X + circuitSteps b - 3) * 3 ^ (circuitOdds u - 1 - circuitOdds b) +
    cutDenZ u * (defectZ X' - defectZ X)

/-- Reduced residue measured from the start of the word (always available). -/
def redB (u a X X' : List Circuit) : ℤ :=
  6 * (3 : ℤ) ^ (circuitOdds a + circuitOdds X + circuitOdds u - 1) +
    (2 : ℤ) ^ (circuitSteps a + 3) * cutDenZ u * (defectZ X' - defectZ X)

/-- Reduced residue for a window ending before the last `K(u)` odd steps
(`K(u) ≤ K(b) + 1`). -/
def redC (u X X' b : List Circuit) : ℤ :=
  6 * (2 : ℤ) ^ (circuitSteps X + circuitSteps b - 3) +
    (3 : ℤ) ^ (circuitOdds b + 1 - circuitOdds u) * cutDenZ u * (defectZ X' - defectZ X)

/-- **Reduction of the cycle equation.** Let `g` divide `D = D(u ++ v)` and `t * defectZ w₁` for
a window rewrite `w₁ = a ++ X' ++ b` of the Christoffel word `u ++ v = a ++ X ++ b`.  Then `g`
divides `t` times each reduced residue.  (`g = D`, `t = 1`: a Collatz cycle; `g = D`, `t = d`: a
cycle of `3n + d`; `t = 1`: any common divisor of `D` and the defect.) -/
theorem window_reduced_dvd {u v a X X' b : List Circuit} {g t : ℤ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = a ++ X ++ b)
    (hK : circuitOdds X' = circuitOdds X) (hS : circuitSteps X' = circuitSteps X)
    (hgD : g ∣ cutDenZ (u ++ v)) (hgW : g ∣ t * defectZ (a ++ X' ++ b)) :
    g ∣ t * redB u a X X' ∧
    (circuitOdds b + 1 ≤ circuitOdds u → 3 ≤ circuitSteps X + circuitSteps b →
      g ∣ t * redA u X X' b) ∧
    (circuitOdds u ≤ circuitOdds b + 1 → 3 ≤ circuitSteps X + circuitSteps b →
      g ∣ t * redC u X X' b) := by
  obtain ⟨hKu, hSu, hKv, hSv⟩ := standardPair_counts huv
  have hid := christoffel_window_exact_identity huv heq hK hS
  have hKw : circuitOdds (u ++ v) = circuitOdds a + circuitOdds X + circuitOdds b := by
    rw [heq, odds_append, odds_append]
  have hSw : circuitSteps (u ++ v) = circuitSteps a + circuitSteps X + circuitSteps b := by
    rw [heq, steps_append, steps_append]
  have hKw' : circuitOdds (u ++ v) = circuitOdds u + circuitOdds v := odds_append u v
  have hSw' : circuitSteps (u ++ v) = circuitSteps u + circuitSteps v := steps_append u v
  have hcop : ∀ i j : ℕ, IsCoprime g (2 ^ i * 3 ^ j) := fun i j =>
    IsCoprime.of_isCoprime_of_dvd_left
      (cutDenZ_coprime_smooth (by omega) (by omega) i j) hgD
  have hN : g ∣ t * (6 * (2 : ℤ) ^ (circuitSteps (u ++ v) - 3) * 3 ^ (circuitOdds u - 1) +
      (2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * cutDenZ u * (defectZ X' - defectZ X)) := by
    rw [← hid]
    have e : t * (defectZ (a ++ X' ++ b) * cutDenZ u - defectZ u * cutDenZ (u ++ v)) =
        t * defectZ (a ++ X' ++ b) * cutDenZ u - t * defectZ u * cutDenZ (u ++ v) := by ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_left hgW _) (dvd_mul_of_dvd_right hgD _)
  refine ⟨?_, ?_, ?_⟩
  · -- form B: multiply by `8` and use `2^S = D + 3^K`
    have h1 : (2 : ℤ) ^ circuitSteps (u ++ v) = 8 * 2 ^ (circuitSteps (u ++ v) - 3) := by
      obtain ⟨s, hs⟩ : ∃ s, circuitSteps (u ++ v) = s + 3 := ⟨circuitSteps (u ++ v) - 3, by omega⟩
      rw [hs, Nat.add_sub_cancel, pow_add]
      ring
    have h2 : (3 : ℤ) ^ circuitOdds (u ++ v) * 3 ^ (circuitOdds u - 1) =
        3 ^ circuitOdds b * 3 ^ (circuitOdds a + circuitOdds X + circuitOdds u - 1) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have h3 : (2 : ℤ) ^ (circuitSteps a + 3) = 8 * 2 ^ circuitSteps a := by
      rw [pow_add]
      ring
    have hD : cutDenZ (u ++ v) = 2 ^ circuitSteps (u ++ v) - 3 ^ circuitOdds (u ++ v) := rfl
    have e : (t * redB u a X X') * (2 ^ 0 * 3 ^ circuitOdds b) =
        8 * (t * (6 * (2 : ℤ) ^ (circuitSteps (u ++ v) - 3) * 3 ^ (circuitOdds u - 1) +
          (2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * cutDenZ u *
            (defectZ X' - defectZ X))) -
        t * 6 * 3 ^ (circuitOdds u - 1) * cutDenZ (u ++ v) := by
      unfold redB
      rw [hD, h3]
      linear_combination (6 * t * 3 ^ (circuitOdds u - 1)) * h1 + (-(6 * t)) * h2
    have hdvd : g ∣ (t * redB u a X X') * (2 ^ 0 * 3 ^ circuitOdds b) := by
      rw [e]
      exact dvd_sub (dvd_mul_of_dvd_right hN _) (dvd_mul_of_dvd_right hgD _)
    exact (hcop 0 (circuitOdds b)).dvd_of_dvd_mul_right hdvd
  · intro hb hs
    have h1 : (2 : ℤ) ^ (circuitSteps (u ++ v) - 3) =
        2 ^ circuitSteps a * 2 ^ (circuitSteps X + circuitSteps b - 3) := by
      rw [← pow_add]
      congr 1
      omega
    have h2 : (3 : ℤ) ^ (circuitOdds u - 1) =
        3 ^ circuitOdds b * 3 ^ (circuitOdds u - 1 - circuitOdds b) := by
      rw [← pow_add]
      congr 1
      omega
    have e : (t * redA u X X' b) * (2 ^ circuitSteps a * 3 ^ circuitOdds b) =
        t * (6 * (2 : ℤ) ^ (circuitSteps (u ++ v) - 3) * 3 ^ (circuitOdds u - 1) +
          (2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * cutDenZ u *
            (defectZ X' - defectZ X)) := by
      unfold redA
      rw [h1, h2]
      ring
    have hdvd : g ∣ (t * redA u X X' b) * (2 ^ circuitSteps a * 3 ^ circuitOdds b) := by
      rw [e]
      exact hN
    exact (hcop _ _).dvd_of_dvd_mul_right hdvd
  · intro hb hs
    have h1 : (2 : ℤ) ^ (circuitSteps (u ++ v) - 3) =
        2 ^ circuitSteps a * 2 ^ (circuitSteps X + circuitSteps b - 3) := by
      rw [← pow_add]
      congr 1
      omega
    have h2 : (3 : ℤ) ^ circuitOdds b =
        3 ^ (circuitOdds u - 1) * 3 ^ (circuitOdds b + 1 - circuitOdds u) := by
      rw [← pow_add]
      congr 1
      omega
    have e : (t * redC u X X' b) * (2 ^ circuitSteps a * 3 ^ (circuitOdds u - 1)) =
        t * (6 * (2 : ℤ) ^ (circuitSteps (u ++ v) - 3) * 3 ^ (circuitOdds u - 1) +
          (2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * cutDenZ u *
            (defectZ X' - defectZ X)) := by
      unfold redC
      rw [h1, h2]
      ring
    have hdvd : g ∣ (t * redC u X X' b) * (2 ^ circuitSteps a * 3 ^ (circuitOdds u - 1)) := by
      rw [e]
      exact hN
    exact (hcop _ _).dvd_of_dvd_mul_right hdvd

/-- The residue `redB` never vanishes: it is `2 (mod 4)`. -/
theorem redB_ne_zero (u a X X' : List Circuit) : redB u a X X' ≠ 0 := by
  unfold redB
  intro h0
  have h3 : (2 : ℤ) ^ (circuitSteps a + 3) = 8 * 2 ^ circuitSteps a := by
    rw [pow_add]
    ring
  rw [h3] at h0
  have hodd : Odd ((3 : ℤ) ^ (circuitOdds a + circuitOdds X + circuitOdds u - 1)) :=
    Odd.pow (by decide)
  obtain ⟨m, hm⟩ := hodd
  rw [hm] at h0
  have h1 : 6 * (2 * m + 1) +
      8 * ((2 : ℤ) ^ circuitSteps a * cutDenZ u * (defectZ X' - defectZ X)) = 0 := by
    linarith
  generalize (2 : ℤ) ^ circuitSteps a * cutDenZ u * (defectZ X' - defectZ X) = Y at h1
  omega

end WindowIdentity

/-! ## Section 2: Christoffel prefix heights and the size of the residues -/

section PrefixHeights

/-- Signature determinant `S(p) K(z) - K(p) S(z)` (the height of `p` above the line of `z`). -/
def kdet (p z : List Circuit) : ℤ :=
  (circuitSteps p : ℤ) * circuitOdds z - (circuitOdds p : ℤ) * circuitSteps z

private theorem kdet_append_left (p q z : List Circuit) :
    kdet (p ++ q) z = kdet p z + kdet q z := by
  unfold kdet
  rw [odds_append, steps_append]
  push_cast
  ring

private theorem kdet_append_right (p y z : List Circuit) :
    kdet p (y ++ z) = kdet p y + kdet p z := by
  unfold kdet
  rw [odds_append, steps_append]
  push_cast
  ring

private theorem kdet_self (p : List Circuit) : kdet p p = 0 := by
  unfold kdet
  ring

private theorem kdet_nil (z : List Circuit) : kdet [] z = 0 := by
  simp [kdet, circuitOdds, circuitSteps]

private theorem kdet_pair {u v : List Circuit} (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) :
    kdet u v = 1 := by
  have h := standardFlatPair_unimodular huv
  have hz : ((circuitSteps u * circuitOdds v : ℕ) : ℤ) =
      ((circuitOdds u * circuitSteps v + 1 : ℕ) : ℤ) := by rw [h]
  unfold kdet
  push_cast at hz
  linarith

private theorem singleton_split {c : Circuit} {p r : List Circuit} (h : [c] = p ++ r) :
    p = [] ∨ p = [c] := by
  cases p with
  | nil => exact Or.inl rfl
  | cons d p' =>
    right
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    have : p' = [] := (List.append_eq_nil_iff.mp h2.symm).1
    rw [this]

private theorem prefix_invariant {u v : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) :
    (∀ p r, u = p ++ r → 0 ≤ kdet p u ∧ kdet p u ≤ (circuitOdds u : ℤ) - 1 ∧
      0 ≤ kdet p v ∧ kdet p v ≤ (circuitOdds v : ℤ)) ∧
    (∀ p r, v = p ++ r → 0 ≤ kdet p v ∧ kdet p v ≤ (circuitOdds v : ℤ) - 1 ∧
      -1 ≤ kdet p u ∧ kdet p u ≤ (circuitOdds u : ℤ) - 1) := by
  induction huv with
  | base =>
    have e1 : kdet [(⟨1, 1⟩ : Circuit)] [(⟨2, 1⟩ : Circuit)] = 1 := by decide
    have e2 : kdet [(⟨2, 1⟩ : Circuit)] [(⟨1, 1⟩ : Circuit)] = -1 := by decide
    have k1 : ((circuitOdds [(⟨1, 1⟩ : Circuit)] : ℕ) : ℤ) = 1 := by decide
    have k2 : ((circuitOdds [(⟨2, 1⟩ : Circuit)] : ℕ) : ℤ) = 2 := by decide
    constructor
    · intro p r h
      rcases singleton_split h with rfl | rfl
      · rw [kdet_nil, kdet_nil, k1, k2]; norm_num
      · rw [kdet_self, e1, k1, k2]; norm_num
    · intro p r h
      rcases singleton_split h with rfl | rfl
      · rw [kdet_nil, kdet_nil, k1, k2]; norm_num
      · rw [kdet_self, e2, k1, k2]; norm_num
  | @left u v huv ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hpair := kdet_pair huv
    have hK : ((circuitOdds (u ++ v) : ℕ) : ℤ) = circuitOdds u + circuitOdds v := by
      rw [odds_append]; push_cast; rfl
    constructor
    · intro p r h
      obtain ⟨a1, a2, a3, a4⟩ := ih1 p r h
      rw [kdet_append_right, hK]
      exact ⟨a1, a2, by linarith, by linarith⟩
    · intro p r h
      rcases List.append_eq_append_iff.mp h with ⟨a', rfl, hv⟩ | ⟨c', hu, -⟩
      · obtain ⟨b1, b2, b3, b4⟩ := ih2 a' r hv
        rw [kdet_append_right, kdet_append_left, kdet_append_left, kdet_self, hpair, hK]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · obtain ⟨a1, a2, a3, a4⟩ := ih1 p c' hu
        rw [kdet_append_right, hK]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  | @right u v huv ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hpair := kdet_pair huv
    have hK : ((circuitOdds (u ++ v) : ℕ) : ℤ) = circuitOdds u + circuitOdds v := by
      rw [odds_append]; push_cast; rfl
    constructor
    · intro p r h
      rcases List.append_eq_append_iff.mp h with ⟨a', rfl, hv⟩ | ⟨c', hu, -⟩
      · obtain ⟨b1, b2, b3, b4⟩ := ih2 a' r hv
        rw [kdet_append_right, kdet_append_left, kdet_append_left, kdet_self, hpair, hK]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · obtain ⟨a1, a2, a3, a4⟩ := ih1 p c' hu
        rw [kdet_append_right, hK]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · intro p r h
      obtain ⟨b1, b2, b3, b4⟩ := ih2 p r h
      rw [kdet_append_right, hK]
      exact ⟨b1, b2, by linarith, by linarith⟩

/-- **Christoffel prefix heights.** Every prefix `p` of a Christoffel word `w = u ++ v` lies on
or above the line of `w` and less than `K(w)` above it:
`0 ≤ S(p) K(w) - K(p) S(w) ≤ K(w) - 1`.  (Induction along the Stern–Brocot tree; no sign
hypothesis.) -/
theorem christoffel_prefix_height {u v p r : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (h : u ++ v = p ++ r) :
    0 ≤ kdet p (u ++ v) ∧ kdet p (u ++ v) ≤ (circuitOdds (u ++ v) : ℤ) - 1 := by
  obtain ⟨b1, b2, -, -⟩ := (prefix_invariant (StandardPair.left huv)).2 p r h
  exact ⟨b1, b2⟩

/-- Prefixes and suffixes of a positive-sign Christoffel word against `2^S`:
`2^S(p) 3^K(r) ≤ 2 · 2^S` and `2^S(r) 3^K(p) ≤ 2^S` for every split `u ++ v = p ++ r`. -/
theorem christoffel_split_pow_le {u v p r : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (h : u ++ v = p ++ r)
    (hsign : 3 ^ circuitOdds (u ++ v) ≤ 2 ^ circuitSteps (u ++ v)) :
    2 ^ circuitSteps p * 3 ^ circuitOdds r ≤ 2 * 2 ^ circuitSteps (u ++ v) ∧
    2 ^ circuitSteps r * 3 ^ circuitOdds p ≤ 2 ^ circuitSteps (u ++ v) := by
  obtain ⟨hKu, -, -, -⟩ := standardPair_counts huv
  obtain ⟨h0, h1⟩ := christoffel_prefix_height huv h
  have hKw : circuitOdds (u ++ v) = circuitOdds p + circuitOdds r := by rw [h, odds_append]
  have hSw : circuitSteps (u ++ v) = circuitSteps p + circuitSteps r := by rw [h, steps_append]
  have hKpos : 0 < circuitOdds (u ++ v) := by rw [odds_append]; omega
  unfold kdet at h0 h1
  constructor
  · have hh : circuitSteps p * circuitOdds (u ++ v) ≤
        circuitOdds p * circuitSteps (u ++ v) + circuitOdds (u ++ v) := by
      have : ((circuitSteps p * circuitOdds (u ++ v) : ℕ) : ℤ) ≤
          ((circuitOdds p * circuitSteps (u ++ v) + circuitOdds (u ++ v) : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
    have := mix_le1 hKpos hsign (by omega : circuitOdds p ≤ circuitOdds (u ++ v)) hh
    rwa [show circuitOdds (u ++ v) - circuitOdds p = circuitOdds r by omega] at this
  · have hh : circuitSteps r * circuitOdds (u ++ v) ≤
        circuitOdds r * circuitSteps (u ++ v) := by
      have e : ((circuitSteps r : ℕ) : ℤ) * circuitOdds (u ++ v) -
          (circuitOdds r : ℤ) * circuitSteps (u ++ v) =
          -((circuitSteps p : ℤ) * circuitOdds (u ++ v) -
            (circuitOdds p : ℤ) * circuitSteps (u ++ v)) := by
        rw [hKw, hSw]; push_cast; ring
      have : ((circuitSteps r * circuitOdds (u ++ v) : ℕ) : ℤ) ≤
          ((circuitOdds r * circuitSteps (u ++ v) : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
    have := mix_le0 hKpos hsign (by omega : circuitOdds r ≤ circuitOdds (u ++ v)) hh
    rwa [show circuitOdds (u ++ v) - circuitOdds r = circuitOdds p by omega] at this

/-- `|D(u)| · 3^K(v) ≤ 2 · 2^S` on every positive-sign Christoffel pair. -/
theorem christoffel_cutDenZ_u_le {u v : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hsign : 3 ^ circuitOdds (u ++ v) ≤ 2 ^ circuitSteps (u ++ v)) :
    |cutDenZ u| * 3 ^ circuitOdds v ≤ 2 * (2 : ℤ) ^ circuitSteps (u ++ v) := by
  obtain ⟨h1, -⟩ := christoffel_split_pow_le huv rfl hsign
  have h1z : (2 : ℤ) ^ circuitSteps u * 3 ^ circuitOdds v ≤ 2 * 2 ^ circuitSteps (u ++ v) := by
    exact_mod_cast h1
  have h2z : (3 : ℤ) ^ circuitOdds u * 3 ^ circuitOdds v ≤ 2 * 2 ^ circuitSteps (u ++ v) := by
    have : (3 : ℤ) ^ circuitOdds (u ++ v) ≤ 2 ^ circuitSteps (u ++ v) := by exact_mod_cast hsign
    rw [← pow_add, ← odds_append]
    have hp : (0 : ℤ) < 2 ^ circuitSteps (u ++ v) := by positivity
    linarith
  unfold cutDenZ
  exact abs_sub_mul_le (by positivity) (by positivity) (by positivity) h1z h2z

/-- `2^S(p) · |D(u)| · 3^(K(v) - K(p)) ≤ 2 · 2^S` for a prefix `p` with `K(p) ≤ K(v)`. -/
theorem christoffel_prefix_cutDenZ_u_le {u v p r : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (h : u ++ v = p ++ r)
    (hsign : 3 ^ circuitOdds (u ++ v) ≤ 2 ^ circuitSteps (u ++ v))
    (hp : circuitOdds p ≤ circuitOdds v) :
    (2 : ℤ) ^ circuitSteps p * |cutDenZ u| * 3 ^ (circuitOdds v - circuitOdds p) ≤
      2 * (2 : ℤ) ^ circuitSteps (u ++ v) := by
  obtain ⟨hKu, -, -, -⟩ := standardPair_counts huv
  obtain ⟨-, h1⟩ := christoffel_prefix_height huv h
  have hpair := kdet_pair huv
  have hKw : circuitOdds (u ++ v) = circuitOdds p + circuitOdds r := by rw [h, odds_append]
  have hKw' : circuitOdds (u ++ v) = circuitOdds u + circuitOdds v := odds_append u v
  have hKpos : 0 < circuitOdds (u ++ v) := by omega
  obtain ⟨hpre, -⟩ := christoffel_split_pow_le huv h hsign
  -- the `2^S(u)` monomial
  have hA : 2 ^ (circuitSteps p + circuitSteps u) * 3 ^ (circuitOdds v - circuitOdds p) ≤
      2 * 2 ^ circuitSteps (u ++ v) := by
    have hu1 : kdet u (u ++ v) = 1 := by rw [kdet_append_right, kdet_self, hpair]; ring
    unfold kdet at h1 hu1
    have hh : (circuitSteps p + circuitSteps u) * circuitOdds (u ++ v) ≤
        (circuitOdds p + circuitOdds u) * circuitSteps (u ++ v) + circuitOdds (u ++ v) := by
      have : (((circuitSteps p + circuitSteps u) * circuitOdds (u ++ v) : ℕ) : ℤ) ≤
          (((circuitOdds p + circuitOdds u) * circuitSteps (u ++ v) +
            circuitOdds (u ++ v) : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
    have := mix_le1 hKpos hsign
      (by omega : circuitOdds p + circuitOdds u ≤ circuitOdds (u ++ v)) hh
    rwa [show circuitOdds (u ++ v) - (circuitOdds p + circuitOdds u) =
      circuitOdds v - circuitOdds p by omega] at this
  -- the `3^K(u)` monomial
  have hB : 2 ^ circuitSteps p * 3 ^ circuitOdds u * 3 ^ (circuitOdds v - circuitOdds p) ≤
      2 * 2 ^ circuitSteps (u ++ v) := by
    have e : 2 ^ circuitSteps p * 3 ^ circuitOdds u * 3 ^ (circuitOdds v - circuitOdds p) =
        2 ^ circuitSteps p * 3 ^ circuitOdds r := by
      rw [Nat.mul_assoc, ← pow_add]
      congr 2
      omega
    rw [e]
    exact hpre
  have hAz : (2 : ℤ) ^ circuitSteps u *
      ((2 : ℤ) ^ circuitSteps p * 3 ^ (circuitOdds v - circuitOdds p)) ≤
      2 * 2 ^ circuitSteps (u ++ v) := by
    have : ((2 ^ (circuitSteps p + circuitSteps u) * 3 ^ (circuitOdds v - circuitOdds p) : ℕ) : ℤ) ≤
        ((2 * 2 ^ circuitSteps (u ++ v) : ℕ) : ℤ) := by exact_mod_cast hA
    push_cast at this
    rw [pow_add] at this
    linarith
  have hBz : (3 : ℤ) ^ circuitOdds u *
      ((2 : ℤ) ^ circuitSteps p * 3 ^ (circuitOdds v - circuitOdds p)) ≤
      2 * 2 ^ circuitSteps (u ++ v) := by
    have : ((2 ^ circuitSteps p * 3 ^ circuitOdds u * 3 ^ (circuitOdds v - circuitOdds p) : ℕ) : ℤ) ≤
        ((2 * 2 ^ circuitSteps (u ++ v) : ℕ) : ℤ) := by exact_mod_cast hB
    push_cast at this
    linarith
  have := abs_sub_mul_le (p := (2 : ℤ) ^ circuitSteps u) (q := (3 : ℤ) ^ circuitOdds u)
    (c := (2 : ℤ) ^ circuitSteps p * 3 ^ (circuitOdds v - circuitOdds p))
    (by positivity) (by positivity) (by positivity) hAz hBz
  unfold cutDenZ
  linarith

end PrefixHeights

/-! ## Section 3: the common-divisor cap for window rewrites (form B) -/

section WindowCap

private theorem abs_le_of_dvd_ne_zero {g m : ℤ} (h : g ∣ m) (hm : m ≠ 0) : |g| ≤ |m| :=
  Int.le_of_dvd (abs_pos.mpr hm) ((abs_dvd_abs g m).mpr h)

/-- **Size of the residue `redB`.** For a window starting at `K(a) ≤ K(v)`:
`|redB| · 3^(K(v) - K(a)) ≤ 2^S · (2 · 3^K(X) + 16 · Bd)` whenever `|Δ| ≤ Bd`. -/
theorem redB_size {u v a X X' b : List Circuit} {Bd : ℤ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = a ++ X ++ b)
    (hsign : 3 ^ circuitOdds (u ++ v) ≤ 2 ^ circuitSteps (u ++ v))
    (hKa : circuitOdds a ≤ circuitOdds v)
    (hBd : |defectZ X' - defectZ X| ≤ Bd) :
    |redB u a X X'| * 3 ^ (circuitOdds v - circuitOdds a) ≤
      (2 : ℤ) ^ circuitSteps (u ++ v) * (2 * 3 ^ circuitOdds X + 16 * Bd) := by
  obtain ⟨hKu, -, -, -⟩ := standardPair_counts huv
  have hKw : circuitOdds (u ++ v) = circuitOdds a + circuitOdds X + circuitOdds b := by
    rw [heq, odds_append, odds_append]
  have hKw' : circuitOdds (u ++ v) = circuitOdds u + circuitOdds v := odds_append u v
  have hF4 := christoffel_prefix_cutDenZ_u_le huv
    (show u ++ v = a ++ (X ++ b) by rw [heq, List.append_assoc]) hsign hKa
  have hBd0 : 0 ≤ Bd := le_trans (abs_nonneg _) hBd
  have hsz : (3 : ℤ) ^ circuitOdds (u ++ v) ≤ 2 ^ circuitSteps (u ++ v) := by exact_mod_cast hsign
  set e := circuitOdds v - circuitOdds a with he
  set n := circuitOdds a + circuitOdds X + circuitOdds u - 1 with hn
  have hpow : (3 : ℤ) ^ n * 3 ^ e * 3 = 3 ^ circuitOdds X * 3 ^ circuitOdds (u ++ v) := by
    rw [← pow_add, ← pow_succ, ← pow_add]
    congr 1
    omega
  have h3 : (2 : ℤ) ^ (circuitSteps a + 3) = 8 * 2 ^ circuitSteps a := by
    rw [pow_add]; ring
  have habs : |redB u a X X'| ≤ 6 * 3 ^ n +
      8 * ((2 : ℤ) ^ circuitSteps a * |cutDenZ u|) * Bd := by
    unfold redB
    rw [h3]
    have hY : |cutDenZ u * (defectZ X' - defectZ X)| ≤ |cutDenZ u| * Bd := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hBd (abs_nonneg _)
    have h2p : (0 : ℤ) < 2 ^ circuitSteps a := by positivity
    calc |6 * (3 : ℤ) ^ n + 8 * 2 ^ circuitSteps a * cutDenZ u * (defectZ X' - defectZ X)|
        = |6 * (3 : ℤ) ^ n + 8 * 2 ^ circuitSteps a * (cutDenZ u * (defectZ X' - defectZ X))| := by
          congr 1; ring
      _ ≤ |6 * (3 : ℤ) ^ n| + |8 * 2 ^ circuitSteps a * (cutDenZ u * (defectZ X' - defectZ X))| :=
          abs_add_le _ _
      _ = 6 * 3 ^ n + 8 * 2 ^ circuitSteps a * |cutDenZ u * (defectZ X' - defectZ X)| := by
          rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ 6 * 3 ^ n), abs_mul,
            abs_of_nonneg (by positivity : (0 : ℤ) ≤ 8 * 2 ^ circuitSteps a)]
      _ ≤ 6 * 3 ^ n + 8 * 2 ^ circuitSteps a * (|cutDenZ u| * Bd) := by
          have := mul_le_mul_of_nonneg_left hY (by positivity : (0 : ℤ) ≤ 8 * 2 ^ circuitSteps a)
          linarith
      _ = 6 * 3 ^ n + 8 * ((2 : ℤ) ^ circuitSteps a * |cutDenZ u|) * Bd := by ring
  have he0 : (0 : ℤ) < 3 ^ e := by positivity
  have hX0 : (0 : ℤ) < 3 ^ circuitOdds X := by positivity
  calc |redB u a X X'| * 3 ^ e
      ≤ (6 * 3 ^ n + 8 * ((2 : ℤ) ^ circuitSteps a * |cutDenZ u|) * Bd) * 3 ^ e :=
        mul_le_mul_of_nonneg_right habs he0.le
    _ = 2 * ((3 : ℤ) ^ n * 3 ^ e * 3) +
        8 * Bd * ((2 : ℤ) ^ circuitSteps a * |cutDenZ u| * 3 ^ e) := by ring
    _ ≤ 2 * (3 ^ circuitOdds X * 2 ^ circuitSteps (u ++ v)) +
        8 * Bd * (2 * (2 : ℤ) ^ circuitSteps (u ++ v)) := by
        rw [hpow]
        have i1 := mul_le_mul_of_nonneg_left hsz hX0.le
        have i2 := mul_le_mul_of_nonneg_left hF4 (by linarith : (0 : ℤ) ≤ 8 * Bd)
        linarith
    _ = (2 : ℤ) ^ circuitSteps (u ++ v) * (2 * 3 ^ circuitOdds X + 16 * Bd) := by ring

/-- **Common-divisor cap for window rewrites of Christoffel words.**  Let
`w₁ = a ++ X' ++ b` rewrite a window of the positive-sign Christoffel word
`u ++ v = a ++ X ++ b` starting at `K(a) ≤ K(v)`, with `|defectZ X' - defectZ X| ≤ Bd`.  Every
`g` dividing both `D` and `t · defectZ w₁` (`t ≠ 0`) satisfies

  `|g| · 3^(K(v) - K(a)) ≤ |t| · 2^S · (2 · 3^K(X) + 16 · Bd)`.

No hypothesis on `X'` beyond its signature. -/
theorem window_common_divisor_cap {u v a X X' b : List Circuit} {g t Bd : ℤ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = a ++ X ++ b)
    (hK : circuitOdds X' = circuitOdds X) (hS : circuitSteps X' = circuitSteps X)
    (hsign : 3 ^ circuitOdds (u ++ v) ≤ 2 ^ circuitSteps (u ++ v))
    (hKa : circuitOdds a ≤ circuitOdds v)
    (hBd : |defectZ X' - defectZ X| ≤ Bd) (ht : t ≠ 0)
    (hgD : g ∣ cutDenZ (u ++ v)) (hgW : g ∣ t * defectZ (a ++ X' ++ b)) :
    |g| * 3 ^ (circuitOdds v - circuitOdds a) ≤
      |t| * ((2 : ℤ) ^ circuitSteps (u ++ v) * (2 * 3 ^ circuitOdds X + 16 * Bd)) := by
  obtain ⟨hB, -, -⟩ := window_reduced_dvd huv heq hK hS hgD hgW
  have hne : t * redB u a X X' ≠ 0 := mul_ne_zero ht (redB_ne_zero u a X X')
  have hle := abs_le_of_dvd_ne_zero hB hne
  rw [abs_mul] at hle
  have hsz := redB_size (X' := X') huv heq hsign hKa hBd
  have he0 : (0 : ℤ) ≤ 3 ^ (circuitOdds v - circuitOdds a) := by positivity
  calc |g| * 3 ^ (circuitOdds v - circuitOdds a)
      ≤ |t| * |redB u a X X'| * 3 ^ (circuitOdds v - circuitOdds a) :=
        mul_le_mul_of_nonneg_right hle he0
    _ = |t| * (|redB u a X X'| * 3 ^ (circuitOdds v - circuitOdds a)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsz (abs_nonneg t)

private theorem window_word_facts {u v a X X' b : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = a ++ X ++ b)
    (hK : circuitOdds X' = circuitOdds X) (hS : circuitSteps X' = circuitSteps X) :
    a ++ X' ++ b ≠ [] ∧ cutDenZ (a ++ X' ++ b) = cutDenZ (u ++ v) := by
  obtain ⟨hKu, -, -, -⟩ := standardPair_counts huv
  have hKe : circuitOdds (a ++ X' ++ b) = circuitOdds (u ++ v) := by
    rw [heq, odds_append, odds_append, odds_append, odds_append, hK]
  have hSe : circuitSteps (a ++ X' ++ b) = circuitSteps (u ++ v) := by
    rw [heq, steps_append, steps_append, steps_append, steps_append, hS]
  refine ⟨?_, ?_⟩
  · intro hnil
    rw [hnil, odds_append] at hKe
    have : circuitOdds ([] : List Circuit) = 0 := rfl
    omega
  · unfold cutDenZ
    rw [hKe, hSe]

/-- **Window exclusion by size (form B).**  If the residue bound is below `D`, the rewritten
word carries no Collatz cycle.  The hypothesis is an explicit integer inequality; the sign
`3^K < 2^S` is not assumed (it follows from the cycle). -/
theorem window_no_cycle_of_size {u v a X X' b : List Circuit} {x : ℕ} {Bd : ℤ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = a ++ X ++ b)
    (hK : circuitOdds X' = circuitOdds X) (hS : circuitSteps X' = circuitSteps X)
    (hKa : circuitOdds a ≤ circuitOdds v)
    (hBd : |defectZ X' - defectZ X| ≤ Bd)
    (hsize : (2 : ℤ) ^ circuitSteps (u ++ v) * (2 * 3 ^ circuitOdds X + 16 * Bd) <
      cutDenZ (u ++ v) * 3 ^ (circuitOdds v - circuitOdds a)) :
    ¬ CircuitPath x (a ++ X' ++ b) x := by
  intro hp
  obtain ⟨hne, hDe⟩ := window_word_facts huv heq hK hS
  obtain ⟨hdvd, hpos⟩ := cycle_dvd_defectZ hp hne
  rw [hDe] at hdvd hpos
  have hsign : 3 ^ circuitOdds (u ++ v) ≤ 2 ^ circuitSteps (u ++ v) := by
    have : (3 : ℤ) ^ circuitOdds (u ++ v) ≤ 2 ^ circuitSteps (u ++ v) := by
      unfold cutDenZ at hpos; linarith
    exact_mod_cast this
  have hcap := window_common_divisor_cap (g := cutDenZ (u ++ v)) (t := 1) huv heq hK hS hsign
    hKa hBd one_ne_zero dvd_rfl (by rwa [one_mul])
  rw [abs_of_pos hpos, abs_one, one_mul] at hcap
  linarith

/-- **`3n + d` form.**  A cycle of `3n + d` on the rewritten word forces
`D · 3^(K(v) - K(a)) ≤ d · 2^S · (2 · 3^K(X) + 16 · Bd)`: the offset `d` must be at least `D`
divided by the reduced residue.  The Collatz case is `d = 1`. -/
theorem window_dcycle_offset_bound {u v a X X' b : List Circuit} {d x : ℕ} {Bd : ℤ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = a ++ X ++ b)
    (hK : circuitOdds X' = circuitOdds X) (hS : circuitSteps X' = circuitSteps X)
    (hlt : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v))
    (hKa : circuitOdds a ≤ circuitOdds v)
    (hBd : |defectZ X' - defectZ X| ≤ Bd) (hd : 0 < d)
    (hp : DPath d x (a ++ X' ++ b) x) :
    cutDenZ (u ++ v) * 3 ^ (circuitOdds v - circuitOdds a) ≤
      (d : ℤ) * ((2 : ℤ) ^ circuitSteps (u ++ v) * (2 * 3 ^ circuitOdds X + 16 * Bd)) := by
  obtain ⟨-, hDe⟩ := window_word_facts huv heq hK hS
  have hdvd := dcycle_dvd_defectZ hp
  rw [hDe] at hdvd
  have hpos : 0 < cutDenZ (u ++ v) := by
    unfold cutDenZ
    have : (3 : ℤ) ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by exact_mod_cast hlt
    linarith
  have hcap := window_common_divisor_cap (g := cutDenZ (u ++ v)) (t := (d : ℤ)) huv heq hK hS
    hlt.le hKa hBd (by exact_mod_cast hd.ne') dvd_rfl hdvd
  rwa [abs_of_pos hpos, abs_of_nonneg (Int.natCast_nonneg d)] at hcap

end WindowCap

/-! ## Section 4: one-swap neighbours — all three residues -/

section OneSwap

private theorem swap_window_facts {c₁ c₂ : Circuit}
    (hswap : (c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩)) :
    circuitOdds [c₂, c₁] = circuitOdds [c₁, c₂] ∧
    circuitSteps [c₂, c₁] = circuitSteps [c₁, c₂] ∧
    circuitOdds [c₁, c₂] = 3 ∧ circuitSteps [c₁, c₂] = 5 ∧
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ defectZ [c₂, c₁] - defectZ [c₁, c₂] = 6 * ε := by
  rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨by decide, by decide, by decide, by decide, -1, Or.inr rfl, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, 1, Or.inl rfl, by decide⟩

/-- **Common-divisor cap on one-swap neighbours of Christoffel words.**  Let
`w₁ = a ++ [c₂, c₁] ++ b` be a one-swap neighbour of the positive-sign Christoffel word
`u ++ v = a ++ [c₁, c₂] ++ b`, and let `g` divide `D` and `t · defectZ w₁` (`t ≠ 0`).  Then,
according to the position `K(a)` of the swap:

* `K(v) ≤ K(a) + 2` : `|g| · 3^K(v) ≤ 20 |t| 2^S` (residue `redA`);
* `K(a) ≤ K(v)`     : `|g| · 3^(K(v) - K(a)) ≤ 150 |t| 2^S` (residue `redB`);
* `K(a) + 2 ≤ K(v)` : `|g| · 3^(K(a) + 3) ≤ 60 |t| 2^S` (residue `redC`).

The three ranges cover every position. -/
theorem one_swap_common_divisor_cap {u v a b : List Circuit} {c₁ c₂ : Circuit} {g t : ℤ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (heq : u ++ v = a ++ [c₁, c₂] ++ b)
    (hswap : (c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩))
    (hsign : 3 ^ circuitOdds (u ++ v) ≤ 2 ^ circuitSteps (u ++ v))
    (ht : t ≠ 0) (hgD : g ∣ cutDenZ (u ++ v))
    (hgW : g ∣ t * defectZ (a ++ [c₂, c₁] ++ b)) :
    (circuitOdds v ≤ circuitOdds a + 2 →
      |g| * 3 ^ circuitOdds v ≤ |t| * (20 * (2 : ℤ) ^ circuitSteps (u ++ v))) ∧
    (circuitOdds a ≤ circuitOdds v →
      |g| * 3 ^ (circuitOdds v - circuitOdds a) ≤
        |t| * (150 * (2 : ℤ) ^ circuitSteps (u ++ v))) ∧
    (circuitOdds a + 2 ≤ circuitOdds v →
      |g| * 3 ^ (circuitOdds a + 3) ≤ |t| * (60 * (2 : ℤ) ^ circuitSteps (u ++ v))) := by
  obtain ⟨hKX', hSX', hKX, hSX, ε, hε, hΔ⟩ := swap_window_facts hswap
  obtain ⟨hKu, hSu, hKv, hSv⟩ := standardPair_counts huv
  obtain ⟨hB, hA, hC⟩ := window_reduced_dvd huv heq hKX' hSX' hgD hgW
  have hKw : circuitOdds (u ++ v) = circuitOdds a + 3 + circuitOdds b := by
    rw [heq, odds_append, odds_append, hKX]
  have hKw' : circuitOdds (u ++ v) = circuitOdds u + circuitOdds v := odds_append u v
  have hDu := christoffel_cutDenZ_u_le huv hsign
  obtain ⟨-, hsuf⟩ := christoffel_split_pow_le huv heq hsign
  have hsufz : (2 : ℤ) ^ circuitSteps b * 3 ^ (circuitOdds a + 3) ≤
      2 ^ circuitSteps (u ++ v) := by
    have : circuitOdds (a ++ [c₁, c₂]) = circuitOdds a + 3 := by rw [odds_append, hKX]
    rw [this] at hsuf
    exact_mod_cast hsuf
  obtain ⟨m, hm⟩ := cutDenZ_odd (w := u) (by omega)
  have hεabs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  have h2S : (0 : ℤ) < 2 ^ circuitSteps (u ++ v) := by positivity
  have hpow4 : (2 : ℤ) ^ (circuitSteps [c₁, c₂] + circuitSteps b - 3) =
      4 * 2 ^ circuitSteps b := by
    rw [hSX, show 5 + circuitSteps b - 3 = circuitSteps b + 2 by omega, pow_add]
    ring
  refine ⟨?_, ?_, ?_⟩
  · -- residue A
    intro hpos
    have hdvd := hA (by omega) (by omega)
    set j := circuitOdds u - 1 - circuitOdds b with hj
    have hred : redA u [c₁, c₂] [c₂, c₁] b =
        6 * (4 * ((2 : ℤ) ^ circuitSteps b * 3 ^ j) + cutDenZ u * ε) := by
      unfold redA
      rw [hpow4, hΔ]
      ring
    have hne : t * redA u [c₁, c₂] [c₂, c₁] b ≠ 0 := by
      refine mul_ne_zero ht ?_
      rw [hred, hm]
      intro h0
      generalize (2 : ℤ) ^ circuitSteps b * 3 ^ j = Z at h0
      rcases hε with rfl | rfl <;> omega
    have hle := abs_le_of_dvd_ne_zero hdvd hne
    rw [abs_mul] at hle
    have hpw : (3 : ℤ) ^ j * 3 ^ circuitOdds v * 3 = 3 ^ (circuitOdds a + 3) := by
      rw [← pow_add, ← pow_succ]
      congr 1
      omega
    have habs : |redA u [c₁, c₂] [c₂, c₁] b| ≤
        24 * ((2 : ℤ) ^ circuitSteps b * 3 ^ j) + 6 * |cutDenZ u| := by
      rw [hred, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 6)]
      have h1 := abs_add_le (4 * ((2 : ℤ) ^ circuitSteps b * 3 ^ j)) (cutDenZ u * ε)
      rw [abs_mul (cutDenZ u) ε, hεabs, mul_one,
        abs_of_nonneg (by positivity : (0 : ℤ) ≤ 4 * (2 ^ circuitSteps b * 3 ^ j))] at h1
      linarith
    have hv0 : (0 : ℤ) < 3 ^ circuitOdds v := by positivity
    have hsz : |redA u [c₁, c₂] [c₂, c₁] b| * 3 ^ circuitOdds v ≤
        20 * (2 : ℤ) ^ circuitSteps (u ++ v) := by
      have h1 := mul_le_mul_of_nonneg_right habs hv0.le
      have h2 : (2 : ℤ) ^ circuitSteps b * 3 ^ j * 3 ^ circuitOdds v * 3 ≤
          2 ^ circuitSteps (u ++ v) := by
        calc (2 : ℤ) ^ circuitSteps b * 3 ^ j * 3 ^ circuitOdds v * 3
            = 2 ^ circuitSteps b * (3 ^ j * 3 ^ circuitOdds v * 3) := by ring
          _ = 2 ^ circuitSteps b * 3 ^ (circuitOdds a + 3) := by rw [hpw]
          _ ≤ _ := hsufz
      nlinarith
    calc |g| * 3 ^ circuitOdds v
        ≤ |t| * |redA u [c₁, c₂] [c₂, c₁] b| * 3 ^ circuitOdds v :=
          mul_le_mul_of_nonneg_right hle hv0.le
      _ = |t| * (|redA u [c₁, c₂] [c₂, c₁] b| * 3 ^ circuitOdds v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsz (abs_nonneg t)
  · -- residue B
    intro hpos
    have hBd : |defectZ [c₂, c₁] - defectZ [c₁, c₂]| ≤ 6 := by
      rw [hΔ, abs_mul, hεabs]; norm_num
    have h := window_common_divisor_cap huv heq hKX' hSX' hsign hpos hBd ht hgD hgW
    rw [hKX] at h
    have e : (2 : ℤ) ^ circuitSteps (u ++ v) * (2 * 3 ^ 3 + 16 * 6) =
        150 * 2 ^ circuitSteps (u ++ v) := by ring
    rwa [e] at h
  · -- residue C
    intro hpos
    have hdvd := hC (by omega) (by omega)
    set j := circuitOdds b + 1 - circuitOdds u with hj
    obtain ⟨n, hn⟩ : Odd ((3 : ℤ) ^ j * cutDenZ u) := (Odd.pow (by decide)).mul ⟨m, hm⟩
    have hred : redC u [c₁, c₂] [c₂, c₁] b =
        6 * (4 * (2 : ℤ) ^ circuitSteps b + (3 : ℤ) ^ j * cutDenZ u * ε) := by
      unfold redC
      rw [hpow4, hΔ]
      ring
    have hne : t * redC u [c₁, c₂] [c₂, c₁] b ≠ 0 := by
      refine mul_ne_zero ht ?_
      rw [hred, hn]
      intro h0
      generalize (2 : ℤ) ^ circuitSteps b = Z at h0
      rcases hε with rfl | rfl <;> omega
    have hle := abs_le_of_dvd_ne_zero hdvd hne
    rw [abs_mul] at hle
    have hpw : (3 : ℤ) ^ j * 3 ^ (circuitOdds a + 3) = 3 * 3 ^ circuitOdds v := by
      rw [← pow_add, ← pow_succ']
      congr 1
      omega
    have habs : |redC u [c₁, c₂] [c₂, c₁] b| ≤
        24 * (2 : ℤ) ^ circuitSteps b + 6 * ((3 : ℤ) ^ j * |cutDenZ u|) := by
      rw [hred, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 6)]
      have h1 := abs_add_le (4 * (2 : ℤ) ^ circuitSteps b) ((3 : ℤ) ^ j * cutDenZ u * ε)
      rw [abs_mul ((3 : ℤ) ^ j * cutDenZ u) ε, hεabs, mul_one, abs_mul ((3 : ℤ) ^ j),
        abs_of_nonneg (by positivity : (0 : ℤ) ≤ 3 ^ j),
        abs_of_nonneg (by positivity : (0 : ℤ) ≤ 4 * 2 ^ circuitSteps b)] at h1
      linarith
    have ha0 : (0 : ℤ) < 3 ^ (circuitOdds a + 3) := by positivity
    have hsz : |redC u [c₁, c₂] [c₂, c₁] b| * 3 ^ (circuitOdds a + 3) ≤
        60 * (2 : ℤ) ^ circuitSteps (u ++ v) := by
      have h1 := mul_le_mul_of_nonneg_right habs ha0.le
      have h2 : (3 : ℤ) ^ j * |cutDenZ u| * 3 ^ (circuitOdds a + 3) =
          3 * (|cutDenZ u| * 3 ^ circuitOdds v) := by
        calc (3 : ℤ) ^ j * |cutDenZ u| * 3 ^ (circuitOdds a + 3)
            = |cutDenZ u| * (3 ^ j * 3 ^ (circuitOdds a + 3)) := by ring
          _ = 3 * (|cutDenZ u| * 3 ^ circuitOdds v) := by rw [hpw]; ring
      nlinarith
    calc |g| * 3 ^ (circuitOdds a + 3)
        ≤ |t| * |redC u [c₁, c₂] [c₂, c₁] b| * 3 ^ (circuitOdds a + 3) :=
          mul_le_mul_of_nonneg_right hle ha0.le
      _ = |t| * (|redC u [c₁, c₂] [c₂, c₁] b| * 3 ^ (circuitOdds a + 3)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsz (abs_nonneg t)

/-- **One-swap exclusion by size, position by position.**  A one-swap neighbour of a
Christoffel word carries no Collatz cycle as soon as ONE of three explicit integer inequalities
holds.  Uses the cycle equation `D ∣ defectZ w₁`; the sign `3^K < 2^S` is not assumed. -/
theorem one_swap_no_cycle_of_size {u v a b : List Circuit} {c₁ c₂ : Circuit} {x : ℕ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (heq : u ++ v = a ++ [c₁, c₂] ++ b)
    (hswap : (c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩))
    (hsize :
      (circuitOdds v ≤ circuitOdds a + 2 ∧
        20 * (2 : ℤ) ^ circuitSteps (u ++ v) < cutDenZ (u ++ v) * 3 ^ circuitOdds v) ∨
      (circuitOdds a ≤ circuitOdds v ∧
        150 * (2 : ℤ) ^ circuitSteps (u ++ v) <
          cutDenZ (u ++ v) * 3 ^ (circuitOdds v - circuitOdds a)) ∨
      (circuitOdds a + 2 ≤ circuitOdds v ∧
        60 * (2 : ℤ) ^ circuitSteps (u ++ v) < cutDenZ (u ++ v) * 3 ^ (circuitOdds a + 3))) :
    ¬ CircuitPath x (a ++ [c₂, c₁] ++ b) x := by
  intro hp
  obtain ⟨hKX', hSX', -⟩ := swap_window_facts hswap
  obtain ⟨hne, hDe⟩ := window_word_facts huv heq hKX' hSX'
  obtain ⟨hdvd, hpos⟩ := cycle_dvd_defectZ hp hne
  rw [hDe] at hdvd hpos
  have hsign : 3 ^ circuitOdds (u ++ v) ≤ 2 ^ circuitSteps (u ++ v) := by
    have : (3 : ℤ) ^ circuitOdds (u ++ v) ≤ 2 ^ circuitSteps (u ++ v) := by
      unfold cutDenZ at hpos; linarith
    exact_mod_cast this
  obtain ⟨hA, hB, hC⟩ := one_swap_common_divisor_cap (g := cutDenZ (u ++ v)) (t := 1) huv heq
    hswap hsign one_ne_zero dvd_rfl (by rwa [one_mul])
  rw [abs_of_pos hpos, abs_one, one_mul] at hA hB hC
  rcases hsize with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := hA h1; linarith
  · have := hB h1; linarith
  · have := hC h1; linarith

/-- **One-swap exclusion, all positions at once.**  If `150 · 2^S < D · 3^L` for some
`L ≤ K(v) / 2`, then NO one-swap neighbour of the Christoffel word `u ++ v` carries a Collatz
cycle, wherever the swap sits. -/
theorem one_swap_no_cycle_of_gap {u v a b : List Circuit} {c₁ c₂ : Circuit} {x L : ℕ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (heq : u ++ v = a ++ [c₁, c₂] ++ b)
    (hswap : (c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩))
    (hL : 150 * (2 : ℤ) ^ circuitSteps (u ++ v) < cutDenZ (u ++ v) * 3 ^ L)
    (hLv : 2 * L ≤ circuitOdds v) :
    ¬ CircuitPath x (a ++ [c₂, c₁] ++ b) x := by
  have h2S : (0 : ℤ) < 2 ^ circuitSteps (u ++ v) := by positivity
  have hD : 0 < cutDenZ (u ++ v) := by
    by_contra hneg
    have : cutDenZ (u ++ v) * 3 ^ L ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  have hmono : ∀ e, L ≤ e → cutDenZ (u ++ v) * 3 ^ L ≤ cutDenZ (u ++ v) * 3 ^ e := fun e he =>
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) he) hD.le
  refine one_swap_no_cycle_of_size huv heq hswap ?_
  by_cases h1 : circuitOdds v ≤ circuitOdds a + 2
  · exact Or.inl ⟨h1, by have := hmono (circuitOdds v) (by omega); linarith⟩
  · by_cases h2 : L ≤ circuitOdds a + 3
    · exact Or.inr (Or.inr ⟨by omega, by have := hmono (circuitOdds a + 3) h2; linarith⟩)
    · exact Or.inr (Or.inl ⟨by omega,
        by have := hmono (circuitOdds v - circuitOdds a) (by omega); linarith⟩)

/-- **`3n + d` on one-swap neighbours.**  A cycle of `3n + d` through a one-swap neighbour of a
positive-sign Christoffel word forces `D · 3^J ≤ c · d · 2^S` with `(J, c)` as in
`one_swap_common_divisor_cap`.  With `d = 1` this is the exclusion; for general `d` it is a
lower bound on the offset. -/
theorem one_swap_dcycle_offset_bound {u v a b : List Circuit} {c₁ c₂ : Circuit} {d x : ℕ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (heq : u ++ v = a ++ [c₁, c₂] ++ b)
    (hswap : (c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩))
    (hlt : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v)) (hd : 0 < d)
    (hp : DPath d x (a ++ [c₂, c₁] ++ b) x) :
    (circuitOdds v ≤ circuitOdds a + 2 →
      cutDenZ (u ++ v) * 3 ^ circuitOdds v ≤ (d : ℤ) * (20 * (2 : ℤ) ^ circuitSteps (u ++ v))) ∧
    (circuitOdds a ≤ circuitOdds v →
      cutDenZ (u ++ v) * 3 ^ (circuitOdds v - circuitOdds a) ≤
        (d : ℤ) * (150 * (2 : ℤ) ^ circuitSteps (u ++ v))) ∧
    (circuitOdds a + 2 ≤ circuitOdds v →
      cutDenZ (u ++ v) * 3 ^ (circuitOdds a + 3) ≤
        (d : ℤ) * (60 * (2 : ℤ) ^ circuitSteps (u ++ v))) := by
  obtain ⟨hKX', hSX', -⟩ := swap_window_facts hswap
  obtain ⟨-, hDe⟩ := window_word_facts huv heq hKX' hSX'
  have hdvd := dcycle_dvd_defectZ hp
  rw [hDe] at hdvd
  have hpos : 0 < cutDenZ (u ++ v) := by
    unfold cutDenZ
    have : (3 : ℤ) ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by exact_mod_cast hlt
    linarith
  have h := one_swap_common_divisor_cap (g := cutDenZ (u ++ v)) (t := (d : ℤ)) huv heq hswap
    hlt.le (by exact_mod_cast hd.ne') dvd_rfl hdvd
  rwa [abs_of_pos hpos, abs_of_nonneg (Int.natCast_nonneg d)] at h

end OneSwap

/-! ## Section 5: all `K` — the pairs on the Stern–Brocot path of `log₂ 3` -/

section AllK

/-- **`D` is not small.**  For `3^K < 2^S` and `K ≥ 2`: `2^S ≤ (K^9 + 1) · (2^S - 3^K)`
(all-height Padé bound `|S log 2 - K log 3| ≥ K^(-9)` and `exp x ≥ 1 + x`). -/
theorem pos_sign_gap_bound {S K : ℕ} (hk : 2 ≤ K) (hlt : 3 ^ K < 2 ^ S) :
    (2 : ℤ) ^ S ≤ ((K : ℤ) ^ 9 + 1) * ((2 : ℤ) ^ S - 3 ^ K) := by
  have hltR : (3 : ℝ) ^ K < (2 : ℝ) ^ S := by exact_mod_cast hlt
  have hlog : (K : ℝ) * Real.log 3 < S * Real.log 2 := by
    have h : Real.log ((3 : ℝ) ^ K) < Real.log ((2 : ℝ) ^ S) :=
      Real.log_lt_log (by positivity) hltR
    rwa [Real.log_pow, Real.log_pow] at h
  have hexp : Real.exp ((S : ℝ) * Real.log 2 - K * Real.log 3) = (2 : ℝ) ^ S / (3 : ℝ) ^ K := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  have hT := two_log_power_bound_nine_of_two_le S K hk
  rw [abs_of_pos (by linarith)] at hT
  have hadd := Real.add_one_le_exp ((S : ℝ) * Real.log 2 - K * Real.log 3)
  rw [hexp] at hadd
  have h3 : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
  have hK9 : (0 : ℝ) < (K : ℝ) ^ 9 := by
    have : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    positivity
  have h1 : (1 + 1 / (K : ℝ) ^ 9) * (3 : ℝ) ^ K ≤ (2 : ℝ) ^ S := by
    rw [← le_div_iff₀ h3]
    linarith
  have e : (K : ℝ) ^ 9 * (1 + 1 / (K : ℝ) ^ 9) = (K : ℝ) ^ 9 + 1 := by
    field_simp
  have h2 : ((K : ℝ) ^ 9 + 1) * (3 : ℝ) ^ K ≤ (K : ℝ) ^ 9 * (2 : ℝ) ^ S := by
    calc ((K : ℝ) ^ 9 + 1) * (3 : ℝ) ^ K
        = (K : ℝ) ^ 9 * ((1 + 1 / (K : ℝ) ^ 9) * (3 : ℝ) ^ K) := by rw [← mul_assoc, e]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hK9.le
  have hR : (2 : ℝ) ^ S ≤ ((K : ℝ) ^ 9 + 1) * ((2 : ℝ) ^ S - (3 : ℝ) ^ K) := by
    have e2 : ((K : ℝ) ^ 9 + 1) * ((2 : ℝ) ^ S - (3 : ℝ) ^ K) =
        (K : ℝ) ^ 9 * (2 : ℝ) ^ S - ((K : ℝ) ^ 9 + 1) * (3 : ℝ) ^ K + (2 : ℝ) ^ S := by ring
    rw [e2]
    linarith
  exact_mod_cast hR

/-- **Balance of the pairs straddling `log₂ 3`** (after Wave 17F): a positive-sign Christoffel
pair with `D(v) < 0` has `K < 82 K(v)` in the T13 range and `K < K(v)^9` always. -/
theorem straddling_pair_balance {u v : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v))
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v) :
    (circuitOdds v ≤ 10 ^ 105 → circuitOdds (u ++ v) < 82 * circuitOdds v) ∧
    circuitOdds (u ++ v) < (circuitOdds v) ^ 9 := by
  obtain ⟨hKu, -, hKv, -⟩ := standardPair_counts huv
  have hKpos : 0 < circuitOdds (u ++ v) := by rw [odds_append]; omega
  have hKR : (0 : ℝ) < circuitOdds (u ++ v) := by exact_mod_cast hKpos
  have hKvR : (0 : ℝ) < circuitOdds v := by exact_mod_cast (by omega : 0 < circuitOdds v)
  have huni : (circuitSteps (u ++ v) : ℝ) * circuitOdds v =
      (circuitOdds (u ++ v) : ℝ) * circuitSteps v + 1 := by
    have h := standardFlatPair_unimodular huv
    have h' : circuitSteps (u ++ v) * circuitOdds v =
        circuitOdds (u ++ v) * circuitSteps v + 1 := by
      rw [odds_append, steps_append, Nat.add_mul, Nat.add_mul, h]; ring
    exact_mod_cast h'
  have hlw : (circuitOdds (u ++ v) : ℝ) * Real.log 3 < circuitSteps (u ++ v) * Real.log 2 := by
    have h : Real.log ((3 : ℝ) ^ circuitOdds (u ++ v)) <
        Real.log ((2 : ℝ) ^ circuitSteps (u ++ v)) :=
      Real.log_lt_log (by positivity) (by exact_mod_cast hlt_w)
    rwa [Real.log_pow, Real.log_pow] at h
  have hlv : (circuitSteps v : ℝ) * Real.log 2 < circuitOdds v * Real.log 3 := by
    have h : Real.log ((2 : ℝ) ^ circuitSteps v) < Real.log ((3 : ℝ) ^ circuitOdds v) :=
      Real.log_lt_log (by positivity) (by exact_mod_cast hlt_v)
    rwa [Real.log_pow, Real.log_pow] at h
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  have hprod : 0 < (circuitOdds v : ℝ) *
      ((circuitSteps (u ++ v) : ℝ) * Real.log 2 - circuitOdds (u ++ v) * Real.log 3) :=
    mul_pos hKvR (by linarith)
  have huni2 : (circuitSteps (u ++ v) : ℝ) * circuitOdds v * Real.log 2 =
      ((circuitOdds (u ++ v) : ℝ) * circuitSteps v + 1) * Real.log 2 := by rw [huni]
  have hlt : (circuitOdds v : ℝ) * Real.log 3 - circuitSteps v * Real.log 2 <
      1 / (circuitOdds (u ++ v) : ℝ) := by
    rw [lt_div_iff₀ hKR]
    nlinarith
  have habs : |(circuitSteps v : ℝ) * Real.log 2 - circuitOdds v * Real.log 3| =
      circuitOdds v * Real.log 3 - circuitSteps v * Real.log 2 := by
    rw [abs_of_neg (by linarith)]
    ring
  constructor
  · intro hmax
    have hT := two_log_window_sharp_nat (circuitSteps v) (circuitOdds v) (by omega) hmax
    rw [habs] at hT
    have h3 : 1 / (82 * (circuitOdds v : ℝ)) < 1 / (circuitOdds (u ++ v) : ℝ) :=
      lt_of_le_of_lt hT hlt
    have h4 : (circuitOdds (u ++ v) : ℝ) < 82 * circuitOdds v := by
      rwa [one_div_lt_one_div (by positivity) hKR] at h3
    exact_mod_cast h4
  · have hT := two_log_power_bound_nine_of_two_le (circuitSteps v) (circuitOdds v) hKv
    rw [habs] at hT
    have h3 : 1 / (circuitOdds v : ℝ) ^ 9 < 1 / (circuitOdds (u ++ v) : ℝ) :=
      lt_of_le_of_lt hT hlt
    have h4 : (circuitOdds (u ++ v) : ℝ) < (circuitOdds v : ℝ) ^ 9 := by
      rwa [one_div_lt_one_div (by positivity) hKR] at h3
    exact_mod_cast h4

private theorem K9_le_two_pow {K n : ℕ} (h105 : n ≤ 10 ^ 105 → K < 82 * n) (hpade : K < n ^ 9)
    (hK : 79335 ≤ K) : K ^ 9 + 1 ≤ 2 ^ (n / 3) ∧ 968 ≤ n := by
  by_cases hmax : n ≤ 10 ^ 105
  · have h82 := h105 hmax
    have hn : 968 ≤ n := by omega
    refine ⟨?_, hn⟩
    have hq : n / 64 + 1 ≤ 2 ^ (n / 64) := Nat.lt_two_pow_self
    have hK2 : K < 2 ^ (n / 64 + 13) := by
      have : K < 2 ^ 13 * (n / 64 + 1) := by norm_num; omega
      calc K < 2 ^ 13 * (n / 64 + 1) := this
        _ ≤ 2 ^ 13 * 2 ^ (n / 64) := Nat.mul_le_mul_left _ hq
        _ = 2 ^ (n / 64 + 13) := by rw [← pow_add, Nat.add_comm]
    have hK9 : K ^ 9 < 2 ^ ((n / 64 + 13) * 9) := by
      rw [pow_mul]
      exact Nat.pow_lt_pow_left hK2 (by norm_num)
    calc K ^ 9 + 1 ≤ 2 ^ ((n / 64 + 13) * 9) := hK9
      _ ≤ 2 ^ (n / 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · have hbig : 10 ^ 105 < n := by omega
    have hn : 100000 ≤ n := by
      have : (100000 : ℕ) ≤ 10 ^ 105 := by norm_num
      omega
    refine ⟨?_, by omega⟩
    have hq : n / 4096 + 1 ≤ 2 ^ (n / 4096) := Nat.lt_two_pow_self
    have hn2 : n < 2 ^ (n / 4096 + 12) := by
      have : n < 2 ^ 12 * (n / 4096 + 1) := by norm_num; omega
      calc n < 2 ^ 12 * (n / 4096 + 1) := this
        _ ≤ 2 ^ 12 * 2 ^ (n / 4096) := Nat.mul_le_mul_left _ hq
        _ = 2 ^ (n / 4096 + 12) := by rw [← pow_add, Nat.add_comm]
    have hn9 : n ^ 9 < 2 ^ ((n / 4096 + 12) * 9) := by
      rw [pow_mul]
      exact Nat.pow_lt_pow_left hn2 (by norm_num)
    have hK9 : K ^ 9 < 2 ^ ((n / 4096 + 12) * 9 * 9) := by
      rw [pow_mul _ _ 9]
      exact Nat.pow_lt_pow_left (lt_trans hpade hn9) (by norm_num)
    calc K ^ 9 + 1 ≤ 2 ^ ((n / 4096 + 12) * 9 * 9) := hK9
      _ ≤ 2 ^ (n / 3) := Nat.pow_le_pow_right (by norm_num) (by omega)

private theorem exp_beats_150 {n : ℕ} (hn : 24 ≤ n) : 150 * 2 ^ (n / 3) < 3 ^ (n / 2) := by
  have a : 2 ^ (n / 3) ≤ 2 ^ (2 * (n / 6) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have b : 3 ^ (3 * (n / 6)) ≤ 3 ^ (n / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have c : (2 : ℕ) ^ (2 * (n / 6) + 1) = 2 * 4 ^ (n / 6) := by
    rw [pow_succ, pow_mul]; norm_num; ring
  have d : (3 : ℕ) ^ (3 * (n / 6)) = 27 ^ (n / 6) := by rw [pow_mul]; norm_num
  have e : 1296 * 4 ^ (n / 6) ≤ 27 ^ (n / 6) := by
    calc 1296 * 4 ^ (n / 6) = 6 ^ 4 * 4 ^ (n / 6) := by norm_num
      _ ≤ 6 ^ (n / 6) * 4 ^ (n / 6) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = 24 ^ (n / 6) := by rw [← mul_pow]; norm_num
      _ ≤ 27 ^ (n / 6) := Nat.pow_le_pow_left (by norm_num) _
  have f : 0 < 4 ^ (n / 6) := by positivity
  rw [c] at a
  rw [d] at b
  omega

private theorem exp_beats_98 {n : ℕ} (hn : 36 ≤ n) : 98 * 2 ^ (n / 3) * 2 ^ n < 3 ^ n := by
  obtain ⟨j, hj⟩ : ∃ j, n / 3 = 12 + j := ⟨n / 3 - 12, by omega⟩
  have a : 2 ^ n ≤ 2 ^ (3 * (n / 3) + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have b : 3 ^ (3 * (n / 3)) ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have c : (2 : ℕ) ^ (n / 3) * 2 ^ (3 * (n / 3) + 2) = 4 * 16 ^ (n / 3) := by
    rw [← pow_add, show n / 3 + (3 * (n / 3) + 2) = 4 * (n / 3) + 2 by omega, pow_add, pow_mul]
    norm_num
    ring
  have d : (3 : ℕ) ^ (3 * (n / 3)) = 27 ^ (n / 3) := by rw [pow_mul]; norm_num
  have e : 393 * 16 ^ (n / 3) ≤ 27 ^ (n / 3) := by
    rw [hj, pow_add, pow_add]
    calc 393 * (16 ^ 12 * 16 ^ j) = 393 * 16 ^ 12 * 16 ^ j := by ring
      _ ≤ 27 ^ 12 * 27 ^ j :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by norm_num) j)
  have f : 0 < 16 ^ (n / 3) := by positivity
  have g : 98 * 2 ^ (n / 3) * 2 ^ n ≤ 98 * (2 ^ (n / 3) * 2 ^ (3 * (n / 3) + 2)) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a)
  rw [c] at g
  rw [d] at b
  omega

/-- Everything the size argument needs on a straddling pair with `K ≥ 79,335`:
`2^S ≤ 2^(K(v)/3) · D` and `K(v) ≥ 968`. -/
theorem straddling_pair_gap {u v : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v))
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v)
    (hK : 79335 ≤ circuitOdds (u ++ v)) :
    (2 : ℤ) ^ circuitSteps (u ++ v) ≤ 2 ^ (circuitOdds v / 3) * cutDenZ (u ++ v) ∧
    968 ≤ circuitOdds v ∧ 0 < cutDenZ (u ++ v) := by
  obtain ⟨h105, hpade⟩ := straddling_pair_balance huv hlt_w hlt_v
  obtain ⟨h9, hn⟩ := K9_le_two_pow h105 hpade hK
  have hgap := pos_sign_gap_bound (by omega : 2 ≤ circuitOdds (u ++ v)) hlt_w
  have hpos : 0 < cutDenZ (u ++ v) := by
    unfold cutDenZ
    have : (3 : ℤ) ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by exact_mod_cast hlt_w
    linarith
  have h9z : ((circuitOdds (u ++ v) : ℤ)) ^ 9 + 1 ≤ 2 ^ (circuitOdds v / 3) := by
    exact_mod_cast h9
  refine ⟨?_, hn, hpos⟩
  calc (2 : ℤ) ^ circuitSteps (u ++ v)
      ≤ ((circuitOdds (u ++ v) : ℤ) ^ 9 + 1) * cutDenZ (u ++ v) := hgap
    _ ≤ 2 ^ (circuitOdds v / 3) * cutDenZ (u ++ v) := mul_le_mul_of_nonneg_right h9z hpos.le

/-- **The reduced residues are smaller than `D` on every straddling pair beyond the floor.**
For `K ≥ 79,335`: `150 · 2^S < D · 3^(K(v)/2)`, the hypothesis of `one_swap_no_cycle_of_gap`.
This is where the linear forms in `log 2`, `log 3` enter. -/
theorem straddling_pair_swap_size {u v : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v))
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v)
    (hK : 79335 ≤ circuitOdds (u ++ v)) :
    150 * (2 : ℤ) ^ circuitSteps (u ++ v) < cutDenZ (u ++ v) * 3 ^ (circuitOdds v / 2) := by
  obtain ⟨hgap, hn, hpos⟩ := straddling_pair_gap huv hlt_w hlt_v hK
  have h150 : (150 : ℤ) * 2 ^ (circuitOdds v / 3) < 3 ^ (circuitOdds v / 2) := by
    exact_mod_cast exp_beats_150 (by omega : 24 ≤ circuitOdds v)
  calc 150 * (2 : ℤ) ^ circuitSteps (u ++ v)
      ≤ 150 * (2 ^ (circuitOdds v / 3) * cutDenZ (u ++ v)) := by linarith
    _ = (150 * 2 ^ (circuitOdds v / 3)) * cutDenZ (u ++ v) := by ring
    _ < 3 ^ (circuitOdds v / 2) * cutDenZ (u ++ v) := mul_lt_mul_of_pos_right h150 hpos
    _ = cutDenZ (u ++ v) * 3 ^ (circuitOdds v / 2) := by ring

/-- **Pillar 1 flagship — no Collatz cycle on any one-swap neighbour of a Christoffel word on
the path of `log₂ 3`, for every `K`.**

Let `(u, v)` be a `StandardPair [⟨1,1⟩] [⟨2,1⟩]` with `D(v) < 0` (together with the positive
sign forced by any cycle, these are exactly the pairs straddling `log₂ 3`: the convergent and
intermediate-convergent Christoffel pairs).  Swap ANY adjacent pair of distinct circuits of
`u ++ v`.  The resulting word is not the circuit word of a Collatz cycle.

Below `K = 79,335` this is the flat-word floor of Wave 15D/17C.  From `K = 79,335` on — where no
floor reaches — it is the cycle equation: `D` would have to divide a non-zero reduced residue
smaller than `D`.  No strip, band or prefix hypothesis. -/
theorem christoffel_one_swap_no_cycle {u v a b : List Circuit} {c₁ c₂ : Circuit} {x : ℕ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (heq : u ++ v = a ++ [c₁, c₂] ++ b)
    (hswap : (c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩))
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v) :
    ¬ CircuitPath x (a ++ [c₂, c₁] ++ b) x := by
  intro hp
  by_cases hK : circuitOdds (u ++ v) ≤ 79334
  · exact strip_one_swap_no_cycle_le_79334 (r := 1) (a' := a ++ [c₂, c₁] ++ b) (b' := [])
      huv heq hswap hK (List.append_nil _).symm le_rfl (by simpa [wordPow] using hp)
  · obtain ⟨hKX', hSX', -⟩ := swap_window_facts hswap
    obtain ⟨hne, hDe⟩ := window_word_facts huv heq hKX' hSX'
    obtain ⟨-, hpos⟩ := cycle_dvd_defectZ hp hne
    rw [hDe] at hpos
    have hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by
      have : (3 : ℤ) ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by
        unfold cutDenZ at hpos; linarith
      exact_mod_cast this
    exact one_swap_no_cycle_of_gap huv heq hswap
      (straddling_pair_swap_size huv hlt_w hlt_v (by omega)) (by omega) hp

end AllK

/-! ## Section 6: Pillar 2 — flat rewritings of a linear-size window -/

section FlatWindows

/-- Flat defect weights are bounded by the signature alone:
`flatDefectWeight X + 2^S(X) ≤ 4^#(1,1) · 9^#(2,1)`. -/
theorem flatDefectWeight_add_le {w : List Circuit} (hw : FlatWord w) :
    flatDefectWeight w + 2 ^ circuitSteps w ≤ 4 ^ countOneOne w * 9 ^ countTwoOne w := by
  induction w with
  | nil => simp [flatDefectWeight, circuitSteps, countOneOne, countTwoOne]
  | cons c rest ih =>
    have hrest : FlatWord rest := fun c' hc' => hw c' (by simp [hc'])
    have ih' := ih hrest
    have hKr := (flat_signature_bijection hrest).2.1
    rcases hw c (by simp) with rfl | rfl
    · have e1 : flatDefectWeight ((⟨1, 1⟩ : Circuit) :: rest) = 4 * flatDefectWeight rest := by
        simp [flatDefectWeight]
      have e2 : circuitSteps ((⟨1, 1⟩ : Circuit) :: rest) = circuitSteps rest + 2 := by
        simp [circuitSteps]; omega
      have e3 : countOneOne ((⟨1, 1⟩ : Circuit) :: rest) = countOneOne rest + 1 := by
        simp [countOneOne]
      have e4 : countTwoOne ((⟨1, 1⟩ : Circuit) :: rest) = countTwoOne rest := by
        simp [countTwoOne]
      have e5 : 2 ^ (circuitSteps rest + 2) = 4 * 2 ^ circuitSteps rest := by ring
      have e6 : 4 ^ (countOneOne rest + 1) * 9 ^ countTwoOne rest =
          4 * (4 ^ countOneOne rest * 9 ^ countTwoOne rest) := by ring
      rw [e1, e2, e3, e4, e5, e6]
      omega
    · have e1 : flatDefectWeight ((⟨2, 1⟩ : Circuit) :: rest) =
          3 ^ circuitOdds rest + 8 * flatDefectWeight rest := by
        simp [flatDefectWeight]
      have e2 : circuitSteps ((⟨2, 1⟩ : Circuit) :: rest) = circuitSteps rest + 3 := by
        simp [circuitSteps]; omega
      have e3 : countOneOne ((⟨2, 1⟩ : Circuit) :: rest) = countOneOne rest := by
        simp [countOneOne]
      have e4 : countTwoOne ((⟨2, 1⟩ : Circuit) :: rest) = countTwoOne rest + 1 := by
        simp [countTwoOne]
      have h3 : 3 ^ circuitOdds rest ≤ 4 ^ countOneOne rest * 9 ^ countTwoOne rest := by
        rw [hKr, pow_add, pow_mul]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _)
      have e5 : 2 ^ (circuitSteps rest + 3) = 8 * 2 ^ circuitSteps rest := by ring
      have e6 : 4 ^ countOneOne rest * 9 ^ (countTwoOne rest + 1) =
          9 * (4 ^ countOneOne rest * 9 ^ countTwoOne rest) := by ring
      rw [e1, e2, e3, e4, e5, e6]
      omega

private theorem flat_defectZ_eq {w : List Circuit} (hw : FlatWord w) :
    defectZ w = 6 * (flatDefectWeight w : ℤ) :=
  flat_defect_pos_sum hw

/-- Two flat words of the same signature have defects within `6 · 4^#(1,1) · 9^#(2,1)`. -/
theorem flat_window_defect_diff_le {X X' : List Circuit} (hX : FlatWord X) (hX' : FlatWord X')
    (hK : circuitOdds X' = circuitOdds X) (hS : circuitSteps X' = circuitSteps X) :
    |defectZ X' - defectZ X| ≤ 6 * ((4 : ℤ) ^ countOneOne X * 9 ^ countTwoOne X) := by
  have h1 := flat_signature_bijection hX
  have h2 := flat_signature_bijection hX'
  have ha : countOneOne X' = countOneOne X := by omega
  have hb : countTwoOne X' = countTwoOne X := by omega
  have b1 := flatDefectWeight_add_le hX
  have b2 := flatDefectWeight_add_le hX'
  rw [ha, hb] at b2
  have z1 : (flatDefectWeight X : ℤ) ≤ (4 : ℤ) ^ countOneOne X * 9 ^ countTwoOne X := by
    exact_mod_cast le_trans (Nat.le_add_right _ _) b1
  have z2 : (flatDefectWeight X' : ℤ) ≤ (4 : ℤ) ^ countOneOne X * 9 ^ countTwoOne X := by
    exact_mod_cast le_trans (Nat.le_add_right _ _) b2
  rw [flat_defectZ_eq hX, flat_defectZ_eq hX', abs_sub_le_iff]
  constructor <;> nlinarith [Int.natCast_nonneg (flatDefectWeight X),
    Int.natCast_nonneg (flatDefectWeight X')]

/-- **Flat window exclusion by size.**  Rewrite a window `X` of the Christoffel word
`u ++ v = a ++ X ++ b`, starting at `K(a) ≤ K(v)`, into ANY flat word `X'` of the same
signature (any rearrangement of its circuits, any number of swaps).  If

  `2^S · (2 · 3^K(X) + 96 · 4^#(1,1) · 9^#(2,1)) < D · 3^(K(v) - K(a))`

then `a ++ X' ++ b` carries no Collatz cycle. -/
theorem flat_window_no_cycle_of_size {u v a X X' b : List Circuit} {x : ℕ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = a ++ X ++ b)
    (hX' : FlatWord X')
    (hK : circuitOdds X' = circuitOdds X) (hS : circuitSteps X' = circuitSteps X)
    (hKa : circuitOdds a ≤ circuitOdds v)
    (hsize : (2 : ℤ) ^ circuitSteps (u ++ v) *
        (2 * 3 ^ circuitOdds X + 96 * ((4 : ℤ) ^ countOneOne X * 9 ^ countTwoOne X)) <
      cutDenZ (u ++ v) * 3 ^ (circuitOdds v - circuitOdds a)) :
    ¬ CircuitPath x (a ++ X' ++ b) x := by
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (standardPair_flat huv)
  rw [heq] at hflat
  have hX : FlatWord X :=
    (Collatz.Wave15D.flat_append_iff.mp (Collatz.Wave15D.flat_append_iff.mp hflat).1).2
  have hBd := flat_window_defect_diff_le hX hX' hK hS
  refine window_no_cycle_of_size huv heq hK hS hKa hBd ?_
  have e : (2 : ℤ) ^ circuitSteps (u ++ v) * (2 * 3 ^ circuitOdds X +
      16 * (6 * ((4 : ℤ) ^ countOneOne X * 9 ^ countTwoOne X))) =
      (2 : ℤ) ^ circuitSteps (u ++ v) *
        (2 * 3 ^ circuitOdds X + 96 * ((4 : ℤ) ^ countOneOne X * 9 ^ countTwoOne X)) := by ring
  rw [e]
  exact hsize

/-- **Pillar 2 flagship — a linear-density class with no Collatz cycle, for every `K`.**

Let `(u, v)` be a Christoffel pair on the path of `log₂ 3` (`D(v) < 0`) and let `X` be the
prefix of `u ++ v = X ++ b` carrying at most HALF of the odd steps of `v`:
`2 · K(X) ≤ K(v)`.  Replace `X` by ANY flat word `X'` with the same numbers of `(1,1)` and
`(2,1)` circuits — any permutation of the window, i.e. up to `K(v) / 2` odd steps' worth of
circuits moved.  Then `X' ++ b` is not the circuit word of a Collatz cycle.

Since `K < 82 · K(v)` whenever `K(v) ≤ 10^105` (`straddling_pair_balance`), the window may hold
a fraction `c = 1/164` of ALL odd steps: a hypothesis of the form `q ≤ c · K` with `c > 0`. -/
theorem christoffel_half_window_no_cycle {u v X X' b : List Circuit} {x : ℕ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v)
    (heq : u ++ v = X ++ b) (hX' : FlatWord X')
    (hK : circuitOdds X' = circuitOdds X) (hS : circuitSteps X' = circuitSteps X)
    (hwin : 2 * circuitOdds X ≤ circuitOdds v) :
    ¬ CircuitPath x (X' ++ b) x := by
  intro hp
  have heq' : u ++ v = [] ++ X ++ b := by rw [heq]; rfl
  have hp' : CircuitPath x ([] ++ X' ++ b) x := hp
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (standardPair_flat huv)
  have hXb := Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)
  have hsigX := flat_signature_bijection hXb.1
  have hsigX' := flat_signature_bijection hX'
  obtain ⟨hne, hDe⟩ := window_word_facts (a := []) huv heq' hK hS
  have hKe : circuitOdds (X' ++ b) = circuitOdds (u ++ v) := by
    rw [heq, odds_append, odds_append, hK]
  by_cases hKs : circuitOdds (u ++ v) ≤ 79334
  · -- below the flat-word floor
    have hfw : FlatWord (X' ++ b) := Collatz.Wave15D.flat_append_iff.mpr ⟨hX', hXb.2⟩
    have hb1 : 1 ≤ countTwoOne (X' ++ b) := by
      have h1 := standardPair_twoOne huv
      have h2 : countTwoOne (u ++ v) = countTwoOne X + countTwoOne b := by
        rw [heq, Collatz.Wave15D.countTwoOne_append]
      rw [Collatz.Wave15D.countTwoOne_append] at h2 ⊢
      omega
    have hne' : X' ++ b ≠ [] := hne
    have hlt := closed_path_sign hp hne'
    have hcyc := cycle_defect hp hne'
    exact (flat_word_not_dvd_defectZ_le_79334 hfw hb1 hlt (by omega)).1 ⟨_, hcyc.symm⟩
  · obtain ⟨-, hpos⟩ := cycle_dvd_defectZ hp' hne
    rw [hDe] at hpos
    have hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by
      have : (3 : ℤ) ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by
        unfold cutDenZ at hpos; linarith
      exact_mod_cast this
    obtain ⟨hgap, hn, -⟩ := straddling_pair_gap huv hlt_w hlt_v (by omega)
    refine flat_window_no_cycle_of_size (a := []) huv heq' hX' hK hS (Nat.zero_le _) ?_ hp'
    rw [show circuitOdds ([] : List Circuit) = 0 from rfl, Nat.sub_zero]
    -- `4^α 9^β ≤ 4^K(X) ≤ 2^K(v)` and `3^K(X) ≤ 2^K(v)`
    have hcap : 4 ^ countOneOne X * 9 ^ countTwoOne X ≤ 2 ^ circuitOdds v := by
      calc 4 ^ countOneOne X * 9 ^ countTwoOne X
          ≤ 4 ^ countOneOne X * 16 ^ countTwoOne X :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
        _ = 2 ^ (2 * circuitOdds X) := by
            rw [hsigX.2.1, show (4 : ℕ) = 2 ^ 2 from rfl, show (16 : ℕ) = 2 ^ 4 from rfl,
              ← pow_mul, ← pow_mul, ← pow_add]
            congr 1
            ring
        _ ≤ 2 ^ circuitOdds v := Nat.pow_le_pow_right (by norm_num) hwin
    have h3X : 3 ^ circuitOdds X ≤ 2 ^ circuitOdds v := by
      calc 3 ^ circuitOdds X ≤ 4 ^ circuitOdds X := Nat.pow_le_pow_left (by norm_num) _
        _ = 2 ^ (2 * circuitOdds X) := by rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
        _ ≤ 2 ^ circuitOdds v := Nat.pow_le_pow_right (by norm_num) hwin
    have hcapz : (4 : ℤ) ^ countOneOne X * 9 ^ countTwoOne X ≤ 2 ^ circuitOdds v := by
      exact_mod_cast hcap
    have h3Xz : (3 : ℤ) ^ circuitOdds X ≤ 2 ^ circuitOdds v := by exact_mod_cast h3X
    have h98 : (98 : ℤ) * 2 ^ (circuitOdds v / 3) * 2 ^ circuitOdds v < 3 ^ circuitOdds v := by
      exact_mod_cast exp_beats_98 (by omega : 36 ≤ circuitOdds v)
    have h2S : (0 : ℤ) < 2 ^ circuitSteps (u ++ v) := by positivity
    have hv3 : (0 : ℤ) < 2 ^ (circuitOdds v / 3) := by positivity
    calc (2 : ℤ) ^ circuitSteps (u ++ v) *
          (2 * 3 ^ circuitOdds X + 96 * ((4 : ℤ) ^ countOneOne X * 9 ^ countTwoOne X))
        ≤ (2 : ℤ) ^ circuitSteps (u ++ v) * (98 * 2 ^ circuitOdds v) :=
          mul_le_mul_of_nonneg_left (by linarith) h2S.le
      _ ≤ (2 ^ (circuitOdds v / 3) * cutDenZ (u ++ v)) * (98 * 2 ^ circuitOdds v) :=
          mul_le_mul_of_nonneg_right hgap (by positivity)
      _ = (98 * 2 ^ (circuitOdds v / 3) * 2 ^ circuitOdds v) * cutDenZ (u ++ v) := by ring
      _ < 3 ^ circuitOdds v * cutDenZ (u ++ v) := mul_lt_mul_of_pos_right h98 hpos
      _ = cutDenZ (u ++ v) * 3 ^ circuitOdds v := by ring

/-- The class of Pillar 1: one-swap neighbours of Christoffel words on the path of `log₂ 3`. -/
def OneSwapClass (w : List Circuit) : Prop :=
  ∃ (u v a b : List Circuit) (c₁ c₂ : Circuit),
    StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v ∧ u ++ v = a ++ [c₁, c₂] ++ b ∧
    ((c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩)) ∧
    2 ^ circuitSteps v < 3 ^ circuitOdds v ∧ w = a ++ [c₂, c₁] ++ b

/-- The class of Pillar 2: flat rewritings of a prefix window carrying at most half of the odd
steps of `v`, on Christoffel words on the path of `log₂ 3`. -/
def HalfWindowClass (w : List Circuit) : Prop :=
  ∃ (u v X X' b : List Circuit),
    StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v ∧ 2 ^ circuitSteps v < 3 ^ circuitOdds v ∧
    u ++ v = X ++ b ∧ FlatWord X' ∧ circuitOdds X' = circuitOdds X ∧
    circuitSteps X' = circuitSteps X ∧ 2 * circuitOdds X ≤ circuitOdds v ∧ w = X' ++ b

/-- No word of the one-swap class is the circuit word of a Collatz cycle. -/
theorem one_swap_class_no_cycle {w : List Circuit} {x : ℕ} (h : OneSwapClass w) :
    ¬ CircuitPath x w x := by
  obtain ⟨u, v, a, b, c₁, c₂, huv, heq, hswap, hlt_v, rfl⟩ := h
  exact christoffel_one_swap_no_cycle huv heq hswap hlt_v

/-- No word of the half-window class is the circuit word of a Collatz cycle. -/
theorem half_window_class_no_cycle {w : List Circuit} {x : ℕ} (h : HalfWindowClass w) :
    ¬ CircuitPath x w x := by
  obtain ⟨u, v, X, X', b, huv, hlt_v, heq, hX', hK, hS, hwin, rfl⟩ := h
  exact christoffel_half_window_no_cycle huv hlt_v heq hX' hK hS hwin

/-- Rotations and powers: if a non-empty flat word `w` carries no closed path, then neither
does any power of any rotation of `w`. -/
theorem no_cycle_rotation_power_closed {w a' b' : List Circuit} {r x : ℕ}
    (hw : FlatWord w) (hne : w ≠ []) (hno : ∀ y : ℕ, ¬ CircuitPath y w y)
    (hrot : w = a' ++ b') (hr : 1 ≤ r) :
    ¬ CircuitPath x (wordPow (b' ++ a') r) x := by
  intro hp
  have hfr : FlatWord (b' ++ a') := Collatz.Wave15D.flat_rotate (hrot ▸ hw)
  have hner : b' ++ a' ≠ [] := by
    intro h
    obtain ⟨hb, ha⟩ := List.append_eq_nil_iff.mp h
    exact hne (by rw [hrot, ha, hb]; rfl)
  obtain ⟨-, -, y, hy⟩ := power_cycle_descends hr (Collatz.Wave15D.flat_valid hfr) hner hp
  obtain ⟨z, h1, h2⟩ := Collatz.Wave15D.circuitPath_split_append hy
  exact hno z (hrot ▸ Collatz.Wave15D.circuitPath_rotate h1 h2)

/-- **Pillar 1, cyclic form.**  No Collatz cycle has, as its circuit word, a rotation of a word
of the one-swap class, nor a power of such a rotation. -/
theorem one_swap_class_no_cycle_rotations {w a' b' : List Circuit} {r x : ℕ}
    (h : OneSwapClass w) (hrot : w = a' ++ b') (hr : 1 ≤ r) :
    ¬ CircuitPath x (wordPow (b' ++ a') r) x := by
  have hno : ∀ y : ℕ, ¬ CircuitPath y w y := fun y => one_swap_class_no_cycle h
  obtain ⟨u, v, a, b, c₁, c₂, huv, heq, hswap, -, hwe⟩ := h
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (standardPair_flat huv)
  rw [heq] at hflat
  obtain ⟨hab, hb⟩ := Collatz.Wave15D.flat_append_iff.mp hflat
  obtain ⟨ha, -⟩ := Collatz.Wave15D.flat_append_iff.mp hab
  have hmid : FlatWord [c₂, c₁] := by
    intro c hc
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hc <;> rcases hc with rfl | rfl <;> simp
  have hw : FlatWord w := by
    rw [hwe]
    exact Collatz.Wave15D.flat_append_iff.mpr ⟨Collatz.Wave15D.flat_append_iff.mpr ⟨ha, hmid⟩, hb⟩
  have hne : w ≠ [] := by
    rw [hwe]; simp
  exact no_cycle_rotation_power_closed hw hne hno hrot hr

/-- **Pillar 2, cyclic form.**  No Collatz cycle has, as its circuit word, a rotation of a word
of the half-window class, nor a power of such a rotation. -/
theorem half_window_class_no_cycle_rotations {w a' b' : List Circuit} {r x : ℕ}
    (h : HalfWindowClass w) (hrot : w = a' ++ b') (hr : 1 ≤ r) :
    ¬ CircuitPath x (wordPow (b' ++ a') r) x := by
  have hno : ∀ y : ℕ, ¬ CircuitPath y w y := fun y => half_window_class_no_cycle h
  obtain ⟨u, v, X, X', b, huv, -, heq, hX', hK, hS, -, hwe⟩ := h
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (standardPair_flat huv)
  have hXb := Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)
  have hw : FlatWord w := by
    rw [hwe]
    exact Collatz.Wave15D.flat_append_iff.mpr ⟨hX', hXb.2⟩
  have hne : w ≠ [] := by
    rw [hwe]
    exact (window_word_facts (a := []) huv (by rw [heq]; rfl) hK hS).1
  exact no_cycle_rotation_power_closed hw hne hno hrot hr

/-- **The half-window class is exponentially large** (Wave 16D sparsity test).  For a flat
prefix `X` with `α` circuits `(1,1)` and `β` circuits `(2,1)`, the rewritten words `X' ++ b`
form a set of `choose (α + β) β ≥ 2^min(α, β)` distinct words, every one of them excluded by
`christoffel_half_window_no_cycle`. -/
theorem half_window_class_exponential {u v X b : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v)
    (heq : u ++ v = X ++ b) (hwin : 2 * circuitOdds X ≤ circuitOdds v) :
    ∃ W : Finset (List Circuit),
      W.card = Nat.choose (countOneOne X + countTwoOne X) (countTwoOne X) ∧
      2 ^ min (countOneOne X) (countTwoOne X) ≤ W.card ∧
      ∀ w ∈ W, HalfWindowClass w ∧ circuitOdds w = circuitOdds (u ++ v) ∧
        circuitSteps w = circuitSteps (u ++ v) ∧ ∀ x : ℕ, ¬ CircuitPath x w x := by
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (standardPair_flat huv)
  have hXb := Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)
  have hsigX := flat_signature_bijection hXb.1
  obtain ⟨W₀, hcard, hW₀⟩ :=
    Collatz.Wave16D.flat_words_with_signature (countOneOne X) (countTwoOne X)
  refine ⟨W₀.image (fun X' => X' ++ b), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun p q h => List.append_cancel_right h), hcard]
  · rw [Finset.card_image_of_injective _ (fun p q h => List.append_cancel_right h), hcard]
    exact Collatz.Wave16D.two_pow_min_le_choose _ _
  · intro w hw
    obtain ⟨X', hX'mem, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hfl, hK', hS'⟩ := hW₀ X' hX'mem
    have hK : circuitOdds X' = circuitOdds X := by omega
    have hS : circuitSteps X' = circuitSteps X := by omega
    refine ⟨⟨u, v, X, X', b, huv, hlt_v, heq, hfl, hK, hS, hwin, rfl⟩, ?_, ?_,
      fun x => christoffel_half_window_no_cycle huv hlt_v heq hfl hK hS hwin⟩
    · rw [heq, odds_append, odds_append, hK]
    · rw [heq, steps_append, steps_append, hS]

private theorem flat_prefix_with_odds {w : List Circuit} (hw : FlatWord w) :
    ∀ n, n ≤ circuitOdds w →
      ∃ X b, w = X ++ b ∧ circuitOdds X ≤ n ∧ n ≤ circuitOdds X + 1 := by
  induction w with
  | nil =>
    intro n hn
    exact ⟨[], [], rfl, Nat.zero_le _, le_trans hn (Nat.le_succ _)⟩
  | cons c rest ih =>
    intro n hn
    have hrest : FlatWord rest := fun c' hc' => hw c' (by simp [hc'])
    have hc : circuitOdds (c :: rest) = circuitOdds [c] + circuitOdds rest :=
      odds_append [c] rest
    by_cases h1 : n ≤ 1
    · exact ⟨[], c :: rest, rfl, Nat.zero_le _, h1⟩
    · have key : ∀ k, circuitOdds [c] = k → 1 ≤ k → k ≤ 2 →
          ∃ X b, c :: rest = X ++ b ∧ circuitOdds X ≤ n ∧ n ≤ circuitOdds X + 1 := by
        intro k hk hk1 hk2
        obtain ⟨X, b, hXb, h2, h3⟩ := ih hrest (n - k) (by omega)
        have hcX : circuitOdds (c :: X) = circuitOdds [c] + circuitOdds X := odds_append [c] X
        exact ⟨c :: X, b, by rw [hXb]; rfl, by omega, by omega⟩
      rcases hw c (by simp) with rfl | rfl
      · exact key 1 rfl (by norm_num) (by norm_num)
      · exact key 2 rfl (by norm_num) (by norm_num)

/-- **Linear density, quantitatively.**  On a Christoffel pair on the path of `log₂ 3`, take
the longest prefix window with `2 K(X) ≤ K(v)`.  With `q = (K(v) - 3) / 2`, every `m` with
`m K ≤ q (2S - 3K)` and `(m + 1) K ≤ q (2K - S)` gives `2^m` distinct words of the half-window
class — all with the signature `(K, S)` of the Christoffel word, none carrying a Collatz cycle.
(`2S - 3K` and `2K - S` are the numbers of `(1,1)` and `(2,1)` circuits; the prefix-height
bounds make every prefix carry its proportional share.) -/
theorem half_window_class_large {u v : List Circuit} {m : ℕ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v)
    (hα : m * circuitOdds (u ++ v) + 3 * ((circuitOdds v - 3) / 2) * circuitOdds (u ++ v) ≤
      2 * ((circuitOdds v - 3) / 2) * circuitSteps (u ++ v))
    (hβ : (m + 1) * circuitOdds (u ++ v) + ((circuitOdds v - 3) / 2) * circuitSteps (u ++ v) ≤
      2 * ((circuitOdds v - 3) / 2) * circuitOdds (u ++ v)) :
    ∃ W : Finset (List Circuit), 2 ^ m ≤ W.card ∧
      ∀ w ∈ W, HalfWindowClass w ∧ circuitOdds w = circuitOdds (u ++ v) ∧
        circuitSteps w = circuitSteps (u ++ v) ∧ ∀ x : ℕ, ¬ CircuitPath x w x := by
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (standardPair_flat huv)
  obtain ⟨hKu, -, hKv, -⟩ := standardPair_counts huv
  have hKvle : circuitOdds v / 2 ≤ circuitOdds (u ++ v) := by rw [odds_append]; omega
  obtain ⟨X, b, heq, hX1, hX2⟩ := flat_prefix_with_odds hflat (circuitOdds v / 2) hKvle
  have hwin : 2 * circuitOdds X ≤ circuitOdds v := by omega
  obtain ⟨W, -, hexp, hW⟩ := half_window_class_exponential huv hlt_v heq hwin
  refine ⟨W, le_trans (Nat.pow_le_pow_right (by norm_num) ?_) hexp, hW⟩
  have hXb := Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)
  have hsigX := flat_signature_bijection hXb.1
  have hsigw := flat_signature_bijection hflat
  obtain ⟨h0, h1⟩ := christoffel_prefix_height huv heq
  unfold kdet at h0 h1
  obtain ⟨q, hq⟩ : ∃ q, q = (circuitOdds v - 3) / 2 := ⟨_, rfl⟩
  rw [← hq] at hα hβ
  have hqX : (q : ℤ) ≤ circuitOdds X := by
    have : q ≤ circuitOdds X := by omega
    exact_mod_cast this
  have hKpos : (0 : ℤ) < circuitOdds (u ++ v) := by
    have : 0 < circuitOdds (u ++ v) := by rw [odds_append]; omega
    exact_mod_cast this
  have hkx : (circuitOdds X : ℤ) = countOneOne X + 2 * countTwoOne X := by
    exact_mod_cast hsigX.2.1
  have hsx : (circuitSteps X : ℤ) = 2 * countOneOne X + 3 * countTwoOne X := by
    exact_mod_cast hsigX.2.2.1
  have hkw : (circuitOdds (u ++ v) : ℤ) =
      countOneOne (u ++ v) + 2 * countTwoOne (u ++ v) := by exact_mod_cast hsigw.2.1
  have hsw : (circuitSteps (u ++ v) : ℤ) =
      2 * countOneOne (u ++ v) + 3 * countTwoOne (u ++ v) := by exact_mod_cast hsigw.2.2.1
  have hA : (0 : ℤ) ≤ 2 * circuitSteps (u ++ v) - 3 * circuitOdds (u ++ v) := by
    have := Int.natCast_nonneg (countOneOne (u ++ v)); linarith
  have hB : (0 : ℤ) ≤ 2 * circuitOdds (u ++ v) - circuitSteps (u ++ v) := by
    have := Int.natCast_nonneg (countTwoOne (u ++ v)); linarith
  have tA := mul_le_mul_of_nonneg_right hqX hA
  have tB := mul_le_mul_of_nonneg_right hqX hB
  have hαz : (m : ℤ) * circuitOdds (u ++ v) + 3 * q * circuitOdds (u ++ v) ≤
      2 * q * circuitSteps (u ++ v) := by exact_mod_cast hα
  have hβz : ((m : ℤ) + 1) * circuitOdds (u ++ v) + q * circuitSteps (u ++ v) ≤
      2 * q * circuitOdds (u ++ v) := by exact_mod_cast hβ
  have eα : (countOneOne X : ℤ) * circuitOdds (u ++ v) =
      2 * (circuitSteps X * circuitOdds (u ++ v)) - 3 * (circuitOdds X * circuitOdds (u ++ v)) := by
    have : (countOneOne X : ℤ) = 2 * circuitSteps X - 3 * circuitOdds X := by linarith
    rw [this]; ring
  have eβ : (countTwoOne X : ℤ) * circuitOdds (u ++ v) =
      2 * (circuitOdds X * circuitOdds (u ++ v)) - circuitSteps X * circuitOdds (u ++ v) := by
    have : (countTwoOne X : ℤ) = 2 * circuitOdds X - circuitSteps X := by linarith
    rw [this]; ring
  have rα : (m : ℤ) * circuitOdds (u ++ v) ≤ (countOneOne X : ℤ) * circuitOdds (u ++ v) := by
    rw [eα]; nlinarith
  have rβ : (m : ℤ) * circuitOdds (u ++ v) ≤ (countTwoOne X : ℤ) * circuitOdds (u ++ v) := by
    rw [eβ]; nlinarith
  have mα : (m : ℤ) ≤ countOneOne X := le_of_mul_le_mul_right rα hKpos
  have mβ : (m : ℤ) ≤ countTwoOne X := le_of_mul_le_mul_right rβ hKpos
  exact le_min (by exact_mod_cast mα) (by exact_mod_cast mβ)

end FlatWindows

/-! ## Section 7: the acceptance tests of Waves 16D and 17F -/

section Tests

/-- Thirty certified digits of `log 2` and `log 3`. -/
private theorem log23_enclosure_30 :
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

private theorem sign_pos_of_enclosure {S K : ℕ}
    (h : K * 1098612288668109691395245236923 < S * 693147180559945309417232121458) :
    3 ^ K < 2 ^ S := by
  obtain ⟨h2lo, -, -, h3hi⟩ := log23_enclosure_30
  have hR : (K : ℝ) * 1098612288668109691395245236923 <
      S * 693147180559945309417232121458 := by exact_mod_cast h
  have h1 := mul_le_mul_of_nonneg_left h3hi (Nat.cast_nonneg (α := ℝ) K)
  have h2 := mul_le_mul_of_nonneg_left h2lo (Nat.cast_nonneg (α := ℝ) S)
  have h3 : (10 : ℝ) ^ 30 * ((K : ℝ) * Real.log 3) < (10 : ℝ) ^ 30 * (S * Real.log 2) := by
    linarith
  have h4 : (K : ℝ) * Real.log 3 < S * Real.log 2 := lt_of_mul_lt_mul_left h3 (by positivity)
  have h5 : Real.log ((3 : ℝ) ^ K) < Real.log ((2 : ℝ) ^ S) := by
    rw [Real.log_pow, Real.log_pow]
    exact h4
  have h6 : (3 : ℝ) ^ K < (2 : ℝ) ^ S :=
    (Real.log_lt_log_iff (by positivity) (by positivity)).mp h5
  exact_mod_cast h6

private theorem sign_neg_of_enclosure {S K : ℕ}
    (h : S * 693147180559945309417232121459 < K * 1098612288668109691395245236922) :
    2 ^ S < 3 ^ K := by
  obtain ⟨-, h2hi, h3lo, -⟩ := log23_enclosure_30
  have hR : (S : ℝ) * 693147180559945309417232121459 <
      K * 1098612288668109691395245236922 := by exact_mod_cast h
  have h1 := mul_le_mul_of_nonneg_left h2hi (Nat.cast_nonneg (α := ℝ) S)
  have h2 := mul_le_mul_of_nonneg_left h3lo (Nat.cast_nonneg (α := ℝ) K)
  have h3 : (10 : ℝ) ^ 30 * ((S : ℝ) * Real.log 2) < (10 : ℝ) ^ 30 * (K * Real.log 3) := by
    linarith
  have h4 : (S : ℝ) * Real.log 2 < K * Real.log 3 := lt_of_mul_lt_mul_left h3 (by positivity)
  have h5 : Real.log ((2 : ℝ) ^ S) < Real.log ((3 : ℝ) ^ K) := by
    rw [Real.log_pow, Real.log_pow]
    exact h4
  have h6 : (2 : ℝ) ^ S < (3 : ℝ) ^ K :=
    (Real.log_lt_log_iff (by positivity) (by positivity)).mp h5
  exact_mod_cast h6

/-- Signatures `((K(u), S(u)), (K(v), S(v)))` along a Stern–Brocot path (`false` is
`(u, v) ↦ (u, u ++ v)`, `true` is `(u, v) ↦ (u ++ v, v)`). -/
private def sbSig : List Bool → ℕ × ℕ → ℕ × ℕ → (ℕ × ℕ) × (ℕ × ℕ)
  | [], a, b => (a, b)
  | false :: p, a, b => sbSig p a (a.1 + b.1, a.2 + b.2)
  | true :: p, a, b => sbSig p (a.1 + b.1, a.2 + b.2) b

private theorem sbPair_standard (p : List Bool) {u₀ v₀ u v : List Circuit}
    (h : StandardPair u₀ v₀ u v) :
    StandardPair u₀ v₀ (Collatz.Wave16D.sbPair p u v).1 (Collatz.Wave16D.sbPair p u v).2 := by
  induction p generalizing u v with
  | nil => exact h
  | cons m p ih =>
    cases m
    · exact ih (.left h)
    · exact ih (.right h)

private theorem sbPair_sig (p : List Bool) (u v : List Circuit) :
    sbSig p (circuitOdds u, circuitSteps u) (circuitOdds v, circuitSteps v) =
      ((circuitOdds (Collatz.Wave16D.sbPair p u v).1,
          circuitSteps (Collatz.Wave16D.sbPair p u v).1),
        (circuitOdds (Collatz.Wave16D.sbPair p u v).2,
          circuitSteps (Collatz.Wave16D.sbPair p u v).2)) := by
  induction p generalizing u v with
  | nil => rfl
  | cons m p ih =>
    cases m
    · simp only [sbSig, Collatz.Wave16D.sbPair]
      rw [← ih u (u ++ v), odds_append, steps_append]
    · simp only [sbSig, Collatz.Wave16D.sbPair]
      rw [← ih (u ++ v) v, odds_append, steps_append]

private theorem sbPair_fst_prefix (p : List Bool) (u v : List Circuit) :
    ∃ t, (Collatz.Wave16D.sbPair p u v).1 = u ++ t := by
  induction p generalizing u v with
  | nil => exact ⟨[], (List.append_nil u).symm⟩
  | cons m p ih =>
    cases m
    · exact ih u (u ++ v)
    · obtain ⟨t, ht⟩ := ih (u ++ v) v
      exact ⟨v ++ t, by rw [← List.append_assoc]; exact ht⟩

/-- Run-length encoded Stern–Brocot path. -/
private def rlPath (l : List (Bool × ℕ)) : List Bool :=
  l.flatMap (fun q => List.replicate q.2 q.1)

/-- The Christoffel pair at the end of a path starting with `true`: a standard pair whose word
begins with `(1,1)(2,1)`, with certified signs. -/
private theorem convergent_data (p : List Bool) {Ku Su Kv Sv : ℕ}
    (hsig : sbSig (true :: p) (1, 2) (2, 3) = ((Ku, Su), (Kv, Sv)))
    (hpos : (Ku + Kv) * 1098612288668109691395245236923 <
      (Su + Sv) * 693147180559945309417232121458)
    (hneg : Sv * 693147180559945309417232121459 < Kv * 1098612288668109691395245236922) :
    ∃ u v b : List Circuit, StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v ∧
      u ++ v = [⟨1, 1⟩, ⟨2, 1⟩] ++ b ∧
      circuitOdds (u ++ v) = Ku + Kv ∧ circuitSteps (u ++ v) = Su + Sv ∧
      circuitOdds v = Kv ∧
      3 ^ (Ku + Kv) < 2 ^ (Su + Sv) ∧ 2 ^ circuitSteps v < 3 ^ circuitOdds v := by
  have h := sbPair_sig (true :: p) [(⟨1, 1⟩ : Circuit)] [(⟨2, 1⟩ : Circuit)]
  have e1 : (circuitOdds [(⟨1, 1⟩ : Circuit)], circuitSteps [(⟨1, 1⟩ : Circuit)]) = (1, 2) := rfl
  have e2 : (circuitOdds [(⟨2, 1⟩ : Circuit)], circuitSteps [(⟨2, 1⟩ : Circuit)]) = (2, 3) := rfl
  rw [e1, e2, hsig] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  obtain ⟨t, ht⟩ := sbPair_fst_prefix p ([(⟨1, 1⟩ : Circuit)] ++ [⟨2, 1⟩]) [(⟨2, 1⟩ : Circuit)]
  have ht' : (Collatz.Wave16D.sbPair (true :: p) [⟨1, 1⟩] [⟨2, 1⟩]).1 =
      [(⟨1, 1⟩ : Circuit), ⟨2, 1⟩] ++ t := ht
  refine ⟨_, _, t ++ (Collatz.Wave16D.sbPair (true :: p) [⟨1, 1⟩] [⟨2, 1⟩]).2,
    sbPair_standard (true :: p) .base, ?_, ?_, ?_, h3.symm, sign_pos_of_enclosure hpos, ?_⟩
  · rw [ht', List.append_assoc]
  · rw [odds_append, ← h1, ← h3]
  · rw [steps_append, ← h2, ← h4]
  · rw [← h3, ← h4]
    exact sign_neg_of_enclosure hneg

/-- The one-swap witness of a path: swap the leading `(1,1)(2,1)` of the Christoffel word. -/
private theorem one_swap_witness (p : List Bool) {Ku Su Kv Sv : ℕ}
    (hsig : sbSig (true :: p) (1, 2) (2, 3) = ((Ku, Su), (Kv, Sv)))
    (hpos : (Ku + Kv) * 1098612288668109691395245236923 <
      (Su + Sv) * 693147180559945309417232121458)
    (hneg : Sv * 693147180559945309417232121459 < Kv * 1098612288668109691395245236922) :
    ∃ w : List Circuit, OneSwapClass w ∧ circuitOdds w = Ku + Kv ∧
      circuitSteps w = Su + Sv ∧ 3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
      ∀ x : ℕ, ¬ CircuitPath x w x := by
  obtain ⟨u, v, b, huv, heq, hK, hS, -, hsign, hlt_v⟩ := convergent_data p hsig hpos hneg
  have heq' : u ++ v = [] ++ [(⟨1, 1⟩ : Circuit), ⟨2, 1⟩] ++ b := heq
  have hcl : OneSwapClass ([] ++ [(⟨2, 1⟩ : Circuit), ⟨1, 1⟩] ++ b) :=
    ⟨u, v, [], b, ⟨1, 1⟩, ⟨2, 1⟩, huv, heq', Or.inl ⟨rfl, rfl⟩, hlt_v, rfl⟩
  have hKw : circuitOdds ([] ++ [(⟨2, 1⟩ : Circuit), ⟨1, 1⟩] ++ b) = Ku + Kv := by
    rw [← hK, heq', odds_append, odds_append, odds_append, odds_append]; rfl
  have hSw : circuitSteps ([] ++ [(⟨2, 1⟩ : Circuit), ⟨1, 1⟩] ++ b) = Su + Sv := by
    rw [← hS, heq', steps_append, steps_append, steps_append, steps_append]; rfl
  refine ⟨_, hcl, hKw, hSw, ?_, fun x => one_swap_class_no_cycle hcl⟩
  rw [hKw, hSw]
  exact hsign

/-- **Tests 8 and 10 for Pillar 1 — the one-swap class at `q_5`, `q_13`, `q_19`, `q_21`.**
At each of the convergents `(41, 65)`, `(190537, 301994)`, `(397573379, 630138897)` and
`(6586818670, 10439860591)` there is a word of the one-swap class with exactly that signature
and POSITIVE sign `3^K < 2^S` — a word the sign test cannot exclude — and it carries no
Collatz cycle.  The last three lie beyond every floor of Waves 15–17. -/
theorem convergent_one_swap_witnesses :
    (∃ w : List Circuit, OneSwapClass w ∧ circuitOdds w = 29 + 12 ∧
      circuitSteps w = 46 + 19 ∧ 3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
      ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ w : List Circuit, OneSwapClass w ∧ circuitOdds w = 79335 + 111202 ∧
      circuitSteps w = 125743 + 176251 ∧ 3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
      ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ w : List Circuit, OneSwapClass w ∧ circuitOdds w = 171928773 + 225644606 ∧
      circuitSteps w = 272500658 + 357638239 ∧ 3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
      ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ w : List Circuit, OneSwapClass w ∧ circuitOdds w = 397573379 + 6189245291 ∧
      circuitSteps w = 630138897 + 9809721694 ∧ 3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
      ∀ x : ℕ, ¬ CircuitPath x w x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact one_swap_witness (rlPath [(true, 1), (false, 2), (true, 2)])
      (by decide +kernel) (by norm_num) (by norm_num)
  · exact one_swap_witness
      (rlPath [(true, 1), (false, 2), (true, 3), (false, 1), (true, 5), (false, 2), (true, 23),
        (false, 2), (true, 2), (false, 1)])
      (by decide +kernel) (by norm_num) (by norm_num)
  · exact one_swap_witness
      (rlPath [(true, 1), (false, 2), (true, 3), (false, 1), (true, 5), (false, 2), (true, 23),
        (false, 2), (true, 2), (false, 1), (true, 1), (false, 55), (true, 1), (false, 4),
        (true, 3), (false, 1)])
      (by decide +kernel) (by norm_num) (by norm_num)
  · exact one_swap_witness
      (rlPath [(true, 1), (false, 2), (true, 3), (false, 1), (true, 5), (false, 2), (true, 23),
        (false, 2), (true, 2), (false, 1), (true, 1), (false, 55), (true, 1), (false, 4),
        (true, 3), (false, 1), (true, 1), (false, 15)])
      (by decide +kernel) (by norm_num) (by norm_num)

/-- **Test 8 for Pillar 1 (sign-only non-vacuity).**  Replacing `CircuitPath x w x` by
`3^K < 2^S` leaves the hypotheses of `christoffel_one_swap_no_cycle` satisfiable, beyond the
flat-word floor. -/
theorem one_swap_class_sign_nonvacuous :
    ∃ w : List Circuit, 3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ OneSwapClass w ∧
      79335 ≤ circuitOdds w := by
  obtain ⟨w, hcl, hK, -, hsign, -⟩ := convergent_one_swap_witnesses.2.1
  exact ⟨w, hsign, hcl, by omega⟩

/-- **Test 10 — the cycle equation, not a floor, excludes at `q_13`, `q_19`, `q_21`.**  On the
Christoffel pairs at the three corridor convergents the reduced residues are smaller than `D`:
`150 · 2^S < D · 3^(K(v)/2)`, the hypothesis of `one_swap_no_cycle_of_gap`. -/
theorem convergent_size_criterion_holds :
    (∃ u v : List Circuit, StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v ∧
      circuitOdds (u ++ v) = 79335 + 111202 ∧ circuitSteps (u ++ v) = 125743 + 176251 ∧
      150 * (2 : ℤ) ^ circuitSteps (u ++ v) < cutDenZ (u ++ v) * 3 ^ (circuitOdds v / 2)) ∧
    (∃ u v : List Circuit, StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v ∧
      circuitOdds (u ++ v) = 171928773 + 225644606 ∧
      circuitSteps (u ++ v) = 272500658 + 357638239 ∧
      150 * (2 : ℤ) ^ circuitSteps (u ++ v) < cutDenZ (u ++ v) * 3 ^ (circuitOdds v / 2)) ∧
    (∃ u v : List Circuit, StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v ∧
      circuitOdds (u ++ v) = 397573379 + 6189245291 ∧
      circuitSteps (u ++ v) = 630138897 + 9809721694 ∧
      150 * (2 : ℤ) ^ circuitSteps (u ++ v) < cutDenZ (u ++ v) * 3 ^ (circuitOdds v / 2)) := by
  have key : ∀ (p : List Bool) {Ku Su Kv Sv : ℕ},
      sbSig (true :: p) (1, 2) (2, 3) = ((Ku, Su), (Kv, Sv)) →
      (Ku + Kv) * 1098612288668109691395245236923 <
        (Su + Sv) * 693147180559945309417232121458 →
      Sv * 693147180559945309417232121459 < Kv * 1098612288668109691395245236922 →
      79335 ≤ Ku + Kv →
      ∃ u v : List Circuit, StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v ∧
        circuitOdds (u ++ v) = Ku + Kv ∧ circuitSteps (u ++ v) = Su + Sv ∧
        150 * (2 : ℤ) ^ circuitSteps (u ++ v) <
          cutDenZ (u ++ v) * 3 ^ (circuitOdds v / 2) := by
    intro p Ku Su Kv Sv hsig hpos hneg hbig
    obtain ⟨u, v, b, huv, -, hK, hS, -, hsign, hlt_v⟩ := convergent_data p hsig hpos hneg
    have hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by
      rw [hK, hS]; exact hsign
    exact ⟨u, v, huv, hK, hS, straddling_pair_swap_size huv hlt_w hlt_v (by rw [hK]; exact hbig)⟩
  refine ⟨?_, ?_, ?_⟩
  · exact key
      (rlPath [(true, 1), (false, 2), (true, 3), (false, 1), (true, 5), (false, 2), (true, 23),
        (false, 2), (true, 2), (false, 1)])
      (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
  · exact key
      (rlPath [(true, 1), (false, 2), (true, 3), (false, 1), (true, 5), (false, 2), (true, 23),
        (false, 2), (true, 2), (false, 1), (true, 1), (false, 55), (true, 1), (false, 4),
        (true, 3), (false, 1)])
      (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
  · exact key
      (rlPath [(true, 1), (false, 2), (true, 3), (false, 1), (true, 5), (false, 2), (true, 23),
        (false, 2), (true, 2), (false, 1), (true, 1), (false, 55), (true, 1), (false, 4),
        (true, 3), (false, 1), (true, 1), (false, 15)])
      (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

private theorem half_window_witness (p : List Bool) {Ku Su Kv Sv : ℕ} (m : ℕ)
    (hsig : sbSig (true :: p) (1, 2) (2, 3) = ((Ku, Su), (Kv, Sv)))
    (hpos : (Ku + Kv) * 1098612288668109691395245236923 <
      (Su + Sv) * 693147180559945309417232121458)
    (hneg : Sv * 693147180559945309417232121459 < Kv * 1098612288668109691395245236922)
    (hα : m * (Ku + Kv) + 3 * ((Kv - 3) / 2) * (Ku + Kv) ≤ 2 * ((Kv - 3) / 2) * (Su + Sv))
    (hβ : (m + 1) * (Ku + Kv) + ((Kv - 3) / 2) * (Su + Sv) ≤ 2 * ((Kv - 3) / 2) * (Ku + Kv)) :
    ∃ W : Finset (List Circuit), 2 ^ m ≤ W.card ∧
      ∀ w ∈ W, HalfWindowClass w ∧ circuitOdds w = Ku + Kv ∧ circuitSteps w = Su + Sv ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x := by
  obtain ⟨u, v, b, huv, -, hK, hS, hKv, hsign, hlt_v⟩ := convergent_data p hsig hpos hneg
  obtain ⟨W, hcard, hW⟩ := half_window_class_large (m := m) huv hlt_v
    (by rw [hK, hS, hKv]; exact hα) (by rw [hK, hS, hKv]; exact hβ)
  refine ⟨W, hcard, fun w hw => ?_⟩
  obtain ⟨hcl, hKw, hSw, hno⟩ := hW w hw
  refine ⟨hcl, hKw.trans hK, hSw.trans hS, ?_, hno⟩
  rw [hKw, hSw, hK, hS]
  exact hsign

/-- **Tests 3, 8 and 10 for Pillar 2 — the half-window class at `q_13`, `q_19`, `q_21`.**
At the three corridor convergents the half-window class contains at least `2^9447`,
`2^19171329` and `2^525853757` distinct words of the convergent's own signature — about
`2^(0.05·K)`, `2^(0.048·K)` and `2^(0.08·K)` — every one of POSITIVE sign `3^K < 2^S`, none the
circuit word of a Collatz cycle. -/
theorem half_window_class_sign_nonvacuous :
    (∃ W : Finset (List Circuit), 2 ^ 9447 ≤ W.card ∧
      ∀ w ∈ W, HalfWindowClass w ∧ circuitOdds w = 79335 + 111202 ∧
        circuitSteps w = 125743 + 176251 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 19171329 ≤ W.card ∧
      ∀ w ∈ W, HalfWindowClass w ∧ circuitOdds w = 171928773 + 225644606 ∧
        circuitSteps w = 272500658 + 357638239 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 525853757 ≤ W.card ∧
      ∀ w ∈ W, HalfWindowClass w ∧ circuitOdds w = 397573379 + 6189245291 ∧
        circuitSteps w = 630138897 + 9809721694 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) := by
  refine ⟨?_, ?_, ?_⟩
  · exact half_window_witness
      (rlPath [(true, 1), (false, 2), (true, 3), (false, 1), (true, 5), (false, 2), (true, 23),
        (false, 2), (true, 2), (false, 1)]) 9447
      (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact half_window_witness
      (rlPath [(true, 1), (false, 2), (true, 3), (false, 1), (true, 5), (false, 2), (true, 23),
        (false, 2), (true, 2), (false, 1), (true, 1), (false, 55), (true, 1), (false, 4),
        (true, 3), (false, 1)]) 19171329
      (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact half_window_witness
      (rlPath [(true, 1), (false, 2), (true, 3), (false, 1), (true, 5), (false, 2), (true, 23),
        (false, 2), (true, 2), (false, 1), (true, 1), (false, 55), (true, 1), (false, 4),
        (true, 3), (false, 1), (true, 1), (false, 15)]) 525853757
      (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem dfits_mk {d : ℕ} {c : Circuit} {x : ℕ} (y a : ℕ) (hr : 0 < c.rise)
    (hf : 0 < c.fall) (hx : x + d = 2 ^ c.rise * a) (hy : 2 ^ c.fall * y + d = 3 ^ c.rise * a)
    (hodd : y % 2 = 1) : DFits d c x y := ⟨a, hr, hf, hx, hy, hodd⟩

/-- **Tests 2 and 12 (control map) — `3n + 1015513` HAS a cycle on a word of the one-swap
class.**  The word `(1,1)(2,1)(2,1)(1,1)(2,1)·(1,1)(2,1)·(2,1)(2,1)(2,1)` is a one-swap
neighbour of the Christoffel word of signature `(17, 27)` (pair `u = (1,1)(2,1)(2,1)`,
`v = u u (2,1)`, `D(v) < 0`).  It is the circuit word of a cycle of `3n + 1015513` through
`165495313` (coprime to the offset), and of no Collatz cycle.  The divisibility structure of
the cycle equation is therefore satisfiable on the class; what excludes `d = 1` is the size
comparison `c · d · 2^S < D · 3^J`, which fails for `d = 1015513`
(`one_swap_dcycle_offset_bound`). -/
theorem one_swap_control_cycle_3n_plus_1015513 :
    ∃ w : List Circuit, OneSwapClass w ∧ 3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
      DPath 1015513 165495313 w 165495313 ∧ Nat.Coprime 165495313 1015513 ∧
      ∀ x : ℕ, ¬ CircuitPath x w x := by
  have huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] [(⟨1, 1⟩ : Circuit), ⟨2, 1⟩, ⟨2, 1⟩]
      [(⟨1, 1⟩ : Circuit), ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩] :=
    StandardPair.left (StandardPair.left (StandardPair.right (StandardPair.right .base)))
  have hcl : OneSwapClass ([(⟨1, 1⟩ : Circuit), ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩] ++
      [(⟨1, 1⟩ : Circuit), ⟨2, 1⟩] ++ [(⟨2, 1⟩ : Circuit), ⟨2, 1⟩, ⟨2, 1⟩]) :=
    ⟨_, _, [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩], [⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩], ⟨2, 1⟩, ⟨1, 1⟩,
      huv, rfl, Or.inr ⟨rfl, rfl⟩, by decide, rfl⟩
  refine ⟨_, hcl, by decide, ?_, by decide, fun x => one_swap_class_no_cycle hcl⟩
  exact .cons (dfits_mk 124375363 83255413 (by decide) (by decide) (by norm_num) (by norm_num)
      (by decide))
    (.cons (dfits_mk 140556979 31347719 (by decide) (by decide) (by norm_num) (by norm_num)
        (by decide))
      (.cons (dfits_mk 158761297 35393123 (by decide) (by decide) (by norm_num) (by norm_num)
          (by decide))
        (.cons (dfits_mk 119324851 79888405 (by decide) (by decide) (by norm_num)
            (by norm_num) (by decide))
          (.cons (dfits_mk 134875153 30085091 (by decide) (by decide) (by norm_num)
              (by norm_num) (by decide))
            (.cons (dfits_mk 101410243 67945333 (by decide) (by decide) (by norm_num)
                (by norm_num) (by decide))
              (.cons (dfits_mk 114721219 25606439 (by decide) (by decide) (by norm_num)
                  (by norm_num) (by decide))
                (.cons (dfits_mk 129696067 28934183 (by decide) (by decide) (by norm_num)
                    (by norm_num) (by decide))
                  (.cons (dfits_mk 146542771 32677895 (by decide) (by decide) (by norm_num)
                      (by norm_num) (by decide))
                    (.cons (dfits_mk 165495313 36889571 (by decide) (by decide)
                        (by norm_num) (by norm_num) (by decide))
                      (.nil 165495313))))))))))

/-- **Test 9 (hypothesis deletion) — the Christoffel anchor is necessary.**  Replace
`StandardPair` in `one_swap_dcycle_offset_bound` by mere flatness of `u` and `v`.  The flat
word `((1,1)(2,1))^4 = a ++ [c₂, c₁] ++ b` (`u = (2,1)`, `K(a) = 0`, `K(v) = 10`) has positive
sign and is the circuit word of a cycle of `3n + 5` through `29`, yet the offset bound
`D · 3^(K(v) - K(a)) ≤ 150 · d · 2^S` FAILS for it (`517135 · 3^10 > 750 · 2^20`). -/
theorem christoffel_anchor_deletion_witness :
    ∃ (u v a b : List Circuit) (c₁ c₂ : Circuit),
      FlatWord u ∧ FlatWord v ∧ u ++ v = a ++ [c₁, c₂] ++ b ∧
      ((c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩)) ∧
      3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) ∧
      DPath 5 29 (a ++ [c₂, c₁] ++ b) 29 ∧ Nat.Coprime 29 5 ∧
      circuitOdds a ≤ circuitOdds v ∧
      ¬ (cutDenZ (u ++ v) * 3 ^ (circuitOdds v - circuitOdds a) ≤
        (5 : ℤ) * (150 * (2 : ℤ) ^ circuitSteps (u ++ v))) := by
  refine ⟨[⟨2, 1⟩], [⟨1, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩], [],
    [⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩], ⟨2, 1⟩, ⟨1, 1⟩,
    by unfold FlatWord; decide, by unfold FlatWord; decide, rfl, Or.inr ⟨rfl, rfl⟩,
    by decide, ?_, by decide, by decide, by decide⟩
  exact .cons (dfits_mk 23 17 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
    (.cons (dfits_mk 29 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
      (.cons (dfits_mk 23 17 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
        (.cons (dfits_mk 29 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
          (.cons (dfits_mk 23 17 (by decide) (by decide) (by norm_num) (by norm_num)
              (by decide))
            (.cons (dfits_mk 29 7 (by decide) (by decide) (by norm_num) (by norm_num)
                (by decide))
              (.cons (dfits_mk 23 17 (by decide) (by decide) (by norm_num) (by norm_num)
                  (by decide))
                (.cons (dfits_mk 29 7 (by decide) (by decide) (by norm_num) (by norm_num)
                    (by decide))
                  (.nil 29))))))))

end Tests

end Collatz.Wave20.ConvergentSwapAndDensityObstruction

/-! ## Axiom audit: every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound` -/

#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.window_defectZ_jump
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.christoffel_window_exact_identity
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.window_reduced_dvd
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.redB_ne_zero
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.christoffel_prefix_height
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.christoffel_split_pow_le
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.christoffel_cutDenZ_u_le
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.christoffel_prefix_cutDenZ_u_le
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.redB_size
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.window_common_divisor_cap
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.window_no_cycle_of_size
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.window_dcycle_offset_bound
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.one_swap_common_divisor_cap
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.one_swap_no_cycle_of_size
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.one_swap_no_cycle_of_gap
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.one_swap_dcycle_offset_bound
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.pos_sign_gap_bound
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.straddling_pair_balance
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.straddling_pair_gap
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.straddling_pair_swap_size
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.christoffel_one_swap_no_cycle
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.flatDefectWeight_add_le
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.flat_window_defect_diff_le
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.flat_window_no_cycle_of_size
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.christoffel_half_window_no_cycle
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.one_swap_class_no_cycle
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.half_window_class_no_cycle
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.no_cycle_rotation_power_closed
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.one_swap_class_no_cycle_rotations
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.half_window_class_no_cycle_rotations
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.half_window_class_exponential
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.half_window_class_large
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.convergent_one_swap_witnesses
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.one_swap_class_sign_nonvacuous
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.convergent_size_criterion_holds
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.half_window_class_sign_nonvacuous
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.one_swap_control_cycle_3n_plus_1015513
#print axioms Collatz.Wave20.ConvergentSwapAndDensityObstruction.christoffel_anchor_deletion_witness
