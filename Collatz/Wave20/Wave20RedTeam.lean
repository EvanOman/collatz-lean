import Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes
import Collatz.Wave19.ReachOnePowerLowerBound
import Collatz.Wave19.TwoAdicConjugacyAndBohmSontacchi
import Collatz.Wave19.ConwayFractranAndStoppingBounds
import Collatz.Wave19.KrasikovLagariasLPAndReachOne81
import Collatz.Wave20.SyracusePushforwardAndSpectralGap

/-!
# Wave 20C — Adversarial Red-Team Audit of Waves 18A–18D and 19A–19G

Kernel-checked audit theorems for the Wave 18 and Wave 19 flagships: non-vacuity and vacuity
witnesses, hypothesis-deletion tests, control-map tests and sharp barrier statements. Nothing
here advances `Collatz.Conjecture`; each theorem either anchors an earlier result to the frozen
`Collatz.iter`, shows that a hypothesis or a conclusion carries no information, or states the
exact limit of a method. Report: `research/wave20/20c-redteam-waves18-19.md`; exact-arithmetic
cross-checks: `scripts/wave20_20c.py`.

## Strike 1 — Waves 18A–18D

* `frozen_definitions_pinned` — drift guard on `Collatz.step`, `Collatz.iter`,
  `Collatz.Conjecture`.
* `trivial_cycle_periodic_points_above_one`, `periodic_point_reaching_one_is_trivial` — the
  periodic points `2` and `4` exceed `1` and lie on the one-circuit trivial cycle; the correct
  exclusion set for the 18B flagship is `{1, 2, 4}`, not `{1}`.
* `seventy_three_anchored_to_frozen_iter`, `frozen_short_period_is_trivial`,
  `seventy_three_flagship_hypotheses_nonvacuous` — 18A/18B/18D anchored to `Collatz.iter` with
  no edge-case gap: a positive periodic point is `1`, `2`, `4` or has at least `74` circuits,
  `190,537` odd steps, period at least `492,531` and no element below `6,174,023,680`.
* `standardPair_32_42_det_two`, `nonflat_32_42_neg_v_gap_lt`, `bandWord_forces_unit_band`,
  `nonflat_32_42_size_bound_holds_unconditionally`,
  `mixed_sign_32_42_band_strip_bound_is_silent`,
  `nonflat_32_42_sign_only_class_nonempty_and_reaches_convergent` — the 18C non-flat
  `{(3,2), (4,2)}` band-strip size bound follows from the sign of the pair alone (determinant
  `2` plus a quadratic Bernoulli estimate), so it excludes nothing; the hypothesis class itself
  is non-empty and reaches convergent signatures.
* `syrShortCount_multiplier_blind`, `chernoff_separation_is_a_threshold_not_a_map`,
  `chernoff_threshold_constants` — the 18D residue count does not depend on the odd multiplier;
  the `3n + 1` versus `5n + 1` contrast is a contrast between the thresholds
  `log₂ 3 < 1.5849625008 < 2 < log₂ 5`.
* `escaping_integers_outside_every_nondecreasing_cylinder` — the cylinder of 18D's
  `escaping_set_zero_upper_density` never contains the escaping set unless that set is empty.

## Strike 2 — Wave 19A

* `one_is_always_terras_and_korec_bad`, `terras_and_korec_bad_counts_eq_one_below_floor`,
  `terrasBadCount_eq_one_iff_conjecture`, `terras_korec_bounds_are_trivial_below_thresholds` —
  the exceptional counts are anchored to `Collatz.iter`, equal `1` below the floor, equal `1`
  for all `N` exactly when the conjecture holds, and the certified power savings are weaker
  than the trivial bound for `N ≤ 3^24` (Terras) and `N ≤ 2^75000` (Korec).
* `korec_exponent_wall` — the wall at `log₂ 3 / 2` together with the density (above one half)
  of the residue class on which it applies.
* `doubling_gap_forces_odds_gt_1e10`, `envelope_families_are_signature_only`,
  `envelope_family_sign_only_witness_and_convergent_member` — the concrete envelope families of
  19A are decided by the signature `(K, S)` alone through the 18A pin, with far larger ranges.

## Strike 3 — Waves 19B, 19C, 19D, 19F

* `reachOneCount_eq_self_below_floor`, `reachOneCount_eq_self_iff_conjecture`,
  `duplicate_reach_one_counts_agree` — the reach-`1` count is `N` below the floor and for all
  `N` exactly when the conjecture holds; the 19B and 19F counts are one function.
* `two_adic_congruences_cannot_separate_rational_cycles`, `bohm_sontacchi_trivial_instance`,
  `compressed_cycle_period_ge_246266` — the `2`-adic density obstruction as a usable
  corollary, and the compressed period bound that supersedes `L ≤ 5`.
* `conway_compiled_maps_are_never_the_frozen_map` — every Conway-compiled map fixes `1` and is
  homogeneous; the frozen map is neither.
* `krasikov_dual_cert_mass_inequality`, `krasikov_lp_saturates_below_exponent_one`,
  `krasikov_cert11_mass_margin` — the integer mass inequality `3·D < A + 3·B` forced by any
  `3^k` dual certificate, its incompatibility with the exponent-`1` scalar constraints, and the
  margin of the `k = 11` certificate.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace Collatz.Wave20C

open Collatz
open Collatz.Theory hiding syrIter
open Collatz.Wave13A (cutDen)
open Collatz.Wave14A (closed_path_sign odds_append steps_append)
open Collatz.Wave15D (cutDenZ)
open Collatz.Wave16.ChristoffelCocycleAndFourPert
open Collatz.Wave17.OddFloor190537AndSeventyThree
open Collatz.Wave17.MultiSwapCorridorAndEscapeDensity
open Collatz.Wave18.SeventyThreeCorridorAndDensity
open Collatz.Wave18.SeventyThreeExcluded
open Collatz.Wave18.EscapeDriftAndUniversalMultiSwap
open Collatz.Wave18.SeventyFourPinningAndEscapeDecay
open Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes
open Collatz.Wave20.SyracusePushforwardAndSpectralGap (korec_cylinder_entropy_wall)

/-! ## Strike 1 — Waves 18A–18D against the frozen statement -/

section Strike1

private theorem iter_add (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => simpa [Nat.succ_add, Collatz.iter] using ih (Collatz.step n)

private theorem iter_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < Collatz.iter k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    apply ih
    unfold Collatz.step
    split <;> omega

private theorem iter_periodic {p n : ℕ} (h : Collatz.iter p n = n) (q : ℕ) :
    Collatz.iter (p * q) n = n := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ, iter_add, ih, h]

private theorem trivial_orbit_closed (t : ℕ) : ∀ x : ℕ, (x = 1 ∨ x = 2 ∨ x = 4) →
    (Collatz.iter t x = 1 ∨ Collatz.iter t x = 2 ∨ Collatz.iter t x = 4) := by
  induction t with
  | zero => intro x hx; exact hx
  | succ t ih =>
    intro x hx
    refine ih (Collatz.step x) ?_
    rcases hx with rfl | rfl | rfl
    · right; right; decide
    · left; decide
    · right; left; decide

/-- **Drift guard.** The three frozen definitions, by `rfl`. -/
theorem frozen_definitions_pinned :
    (∀ n, Collatz.step n = if n % 2 = 0 then n / 2 else 3 * n + 1) ∧
    (∀ n, Collatz.iter 0 n = n) ∧
    (∀ k n, Collatz.iter (k + 1) n = Collatz.iter k (Collatz.step n)) ∧
    (Collatz.Conjecture ↔ ∀ n : ℕ, 0 < n → ∃ k : ℕ, Collatz.iter k n = 1) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, Iff.rfl⟩

/-- **The trivial cycle has three periodic points, two of them above `1`.** The points `2`
and `4` are periodic points `> 1` of `Collatz.iter` whose orbit is a single `(1, 1)` circuit.
Any statement of the form "every periodic point `n > 1` has at least 74 circuits" is false as
written; the correct exclusion set is `{1, 2, 4}`. -/
theorem trivial_cycle_periodic_points_above_one :
    Collatz.iter 3 2 = 2 ∧ Collatz.iter 3 4 = 4 ∧ Collatz.iter 1 2 = 1 ∧ Collatz.iter 2 4 = 1 ∧
      CircuitPath 1 [⟨1, 1⟩] 1 ∧ circuitTicks [⟨1, 1⟩] = 3 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, rfl⟩
  exact Collatz.Wave16D.trivial_word_path (fun c hc => List.mem_singleton.mp hc)

/-- A periodic point of `Collatz.iter` whose orbit meets `1` is one of `1`, `2`, `4`. -/
theorem periodic_point_reaching_one_is_trivial {n p : ℕ} (hp : 0 < p)
    (hcyc : Collatz.iter p n = n) (h1 : ∃ k, Collatz.iter k n = 1) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  obtain ⟨k, hk⟩ := h1
  have hper := iter_periodic hcyc (k + 1)
  have hle : k + 1 ≤ p * (k + 1) := Nat.le_mul_of_pos_left (k + 1) hp
  have hsplit : Collatz.iter (p * (k + 1)) n =
      Collatz.iter (p * (k + 1) - k) (Collatz.iter k n) := by
    rw [← iter_add]
    congr 1
    omega
  rw [hsplit, hk] at hper
  have h := trivial_orbit_closed (p * (k + 1) - k) 1 (Or.inl rfl)
  rwa [hper] at h

/-- **Anchoring of 18A/18B/18D to the frozen clock, with no edge-case gap.** A positive periodic
point of `Collatz.iter` is `1`, `2` or `4`, or else its orbit, read from its minimum, is a closed
circuit path with at least `74` circuits, at least `190,537` odd steps, at least `301,994`
halvings, period at least `492,531`, period exactly `1,027,712,276` if it has exactly `74`
circuits, and no element below `6,174,023,680`. -/
theorem seventy_three_anchored_to_frozen_iter {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (hcyc : Collatz.iter p n = n) :
    (n = 1 ∨ n = 2 ∨ n = 4) ∨
    (∃ i v cs, i < p ∧ v = Collatz.iter i n ∧ (∀ j, v ≤ Collatz.iter j n) ∧
      CircuitPath v cs v ∧ circuitTicks cs = p ∧
      74 ≤ cs.length ∧ 190537 ≤ circuitOdds cs ∧ 301994 ≤ circuitSteps cs ∧ 492531 ≤ p ∧
      (cs.length ≤ 74 → p = 1027712276) ∧
      ∀ j, 6174023680 ≤ Collatz.iter j n) := by
  by_cases h : ∃ k, Collatz.iter k n = 1
  · exact Or.inl (periodic_point_reaching_one_is_trivial hp hcyc h)
  · right
    have hnon : ∀ k, Collatz.iter k n ≠ 1 := fun k hk => h ⟨k, hk⟩
    obtain ⟨i, v, cs, hi, hv, hmin, hpath, hticks, hlen⟩ :=
      collatz_no_nontrivial_cycle_le_73_circuits hn hp hcyc hnon
    have hne : cs ≠ [] := by
      rintro rfl
      simp at hlen
    have hv1 : v ≠ 1 := by
      rw [hv]
      exact hnon i
    have hK := unconditional_min_odds_ge_190537 hpath hne hv1
    have hpin := (cycle_step_ratio_tight_pinning hpath hne hv1).1
    have ht := circuitTicks_eq cs
    have hS : 301994 ≤ circuitSteps cs := by omega
    refine ⟨i, v, cs, hi, hv, hmin, hpath, hticks, hlen, hK, hS, by omega, ?_, ?_⟩
    · intro h74
      obtain ⟨_, hK', hS'⟩ := seventy_four_exponents_pinned hpath hne h74 hv1
      omega
    · intro j
      by_contra hlt
      obtain ⟨t, ht'⟩ := raw_floor_6174023680 (iter_pos hn j) (by omega)
      exact hnon (j + t) (by rw [iter_add, ht'])

/-- Every positive periodic point with period below `492,531` is `1`, `2` or `4`. -/
theorem frozen_short_period_is_trivial {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (hcyc : Collatz.iter p n = n) (hlt : p < 492531) : n = 1 ∨ n = 2 ∨ n = 4 := by
  rcases seventy_three_anchored_to_frozen_iter hn hp hcyc with h | ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩
  · exact h
  · omega

/-- **Non-vacuity of the 18B flagship at every length.** The all-`(1, 1)` word of any length
`m ≥ 1` is a nonempty closed circuit path at `1`, so the hypotheses of
`seventy_three_circuits_excluded` are met for every `m ≤ 73` and its conclusion `x = 1` is
attained. -/
theorem seventy_three_flagship_hypotheses_nonvacuous (m : ℕ) (hm : 1 ≤ m) :
    ∃ cs : List Circuit, cs.length = m ∧ cs ≠ [] ∧ CircuitPath 1 cs 1 ∧
      Collatz.iter (circuitTicks cs) 1 = 1 := by
  have hp : CircuitPath 1 (List.replicate m (⟨1, 1⟩ : Circuit)) 1 :=
    Collatz.Wave16D.trivial_word_path (fun c hc => List.eq_of_mem_replicate hc)
  refine ⟨List.replicate m ⟨1, 1⟩, List.length_replicate, ?_, hp, hp.iter_eq⟩
  intro h
  have := congrArg List.length h
  simp at this
  omega

/-! ### 18C: the non-flat `{(3,2), (4,2)}` multi-swap size bound -/

private theorem standardPair_32_42_data {u v : List Circuit}
    (h : StandardPair [⟨3, 2⟩] [⟨4, 2⟩] u v) :
    circuitSteps u * circuitOdds v = circuitOdds u * circuitSteps v + 2 ∧
    3 * u.length ≤ circuitOdds u ∧ 3 * v.length ≤ circuitOdds v ∧
    3 ≤ circuitOdds u ∧ 4 ≤ circuitOdds v := by
  induction h with
  | base => exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  | left _ ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    refine ⟨?_, h2, ?_, h4, ?_⟩
    · rw [odds_append, steps_append]
      nlinarith
    · rw [odds_append, List.length_append]
      omega
    · rw [odds_append]
      omega
  | right _ ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    refine ⟨?_, ?_, h3, ?_, h5⟩
    · rw [odds_append, steps_append]
      nlinarith
    · rw [odds_append, List.length_append]
      omega
    · rw [odds_append]
      omega

/-- **Determinant `2`.** Every standard pair over the seeds `(3,2)`, `(4,2)` satisfies
`S(u ++ v) · K(v) = K(u ++ v) · S(v) + 2`, and each circuit contributes at least three odd
steps. -/
theorem standardPair_32_42_det_two {u v : List Circuit}
    (h : StandardPair [⟨3, 2⟩] [⟨4, 2⟩] u v) :
    circuitSteps (u ++ v) * circuitOdds v = circuitOdds (u ++ v) * circuitSteps v + 2 ∧
    3 * (u ++ v).length ≤ circuitOdds (u ++ v) ∧ 7 ≤ circuitOdds (u ++ v) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := standardPair_32_42_data h
  refine ⟨?_, ?_, ?_⟩
  · rw [odds_append, steps_append]
    nlinarith
  · rw [odds_append, List.length_append]
    omega
  · rw [odds_append]
    omega

private theorem bernoulli_quadratic (x : ℝ) (hx : 0 ≤ x) (K : ℕ) :
    1 + (K : ℝ) * x + (K : ℝ) * ((K : ℝ) - 1) / 2 * x ^ 2 ≤ (1 + x) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    have e : (1 + x) ^ (K + 1) = (1 + x) ^ K * (1 + x) := pow_succ _ _
    rw [e]
    push_cast
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have h1 : (1 + (K : ℝ) * x + (K : ℝ) * ((K : ℝ) - 1) / 2 * x ^ 2) * (1 + x) ≤
        (1 + x) ^ K * (1 + x) := mul_le_mul_of_nonneg_right ih (by linarith)
    have h3 : 0 ≤ (K : ℝ) * ((K : ℝ) - 1) / 2 * x ^ 3 := by
      rcases Nat.eq_zero_or_pos K with rfl | hpos
      · simp
      · have h1K : (1 : ℝ) ≤ K := by exact_mod_cast hpos
        have h2K : 0 ≤ (K : ℝ) * ((K : ℝ) - 1) := mul_nonneg hK (by linarith)
        exact mul_nonneg (div_nonneg h2K (by norm_num)) (pow_nonneg hx 3)
    nlinarith [h1, h3]

/-- **The free bound from determinant `2`.** On every positive-sign standard pair over
`(3,2)`, `(4,2)`, with no cycle, band or prefix hypothesis,
`112 · K(u ++ v) · (3^{K(v)} − 2^{S(v)}) < 243 · 2^{S(v)}`. -/
theorem nonflat_32_42_neg_v_gap_lt {u v : List Circuit}
    (h : StandardPair [⟨3, 2⟩] [⟨4, 2⟩] u v)
    (hpos : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v)) :
    (112 : ℤ) * (circuitOdds (u ++ v) : ℤ) *
        ((3 : ℤ) ^ circuitOdds v - (2 : ℤ) ^ circuitSteps v) < 243 * (2 : ℤ) ^ circuitSteps v := by
  obtain ⟨huni, _, hK7⟩ := standardPair_32_42_det_two h
  set K := circuitOdds (u ++ v) with hKdef
  set S := circuitSteps (u ++ v) with hSdef
  set Kv := circuitOdds v with hKvdef
  set Sv := circuitSteps v with hSvdef
  have hpowN : (3 ^ Kv) ^ K < 4 * (2 ^ Sv) ^ K := by
    have h1 : (3 ^ K) ^ Kv < (2 ^ S) ^ Kv := by
      have hKv : Kv ≠ 0 := by
        have := (standardPair_32_42_data h).2.2.2.2
        omega
      exact Nat.pow_lt_pow_left hpos hKv
    have h2 : (2 ^ S) ^ Kv = 4 * (2 ^ Sv) ^ K := by
      rw [← pow_mul, huni, pow_add, ← pow_mul, Nat.mul_comm Sv K, Nat.mul_comm]
      norm_num
    have h3 : (3 ^ K) ^ Kv = (3 ^ Kv) ^ K := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    omega
  have hpowR : ((3 : ℝ) ^ Kv) ^ K < 4 * ((2 : ℝ) ^ Sv) ^ K := by exact_mod_cast hpowN
  have hB : (0 : ℝ) < (2 : ℝ) ^ Sv := by positivity
  have hreal : (112 : ℝ) * (K : ℝ) * ((3 : ℝ) ^ Kv - (2 : ℝ) ^ Sv) < 243 * (2 : ℝ) ^ Sv := by
    by_cases hle : (3 : ℝ) ^ Kv ≤ (2 : ℝ) ^ Sv
    · have hKnn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have : (112 : ℝ) * (K : ℝ) * ((3 : ℝ) ^ Kv - (2 : ℝ) ^ Sv) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      linarith
    · have hgt : (2 : ℝ) ^ Sv < (3 : ℝ) ^ Kv := lt_of_not_ge hle
      set x : ℝ := (3 : ℝ) ^ Kv / (2 : ℝ) ^ Sv - 1 with hx
      have hx0 : 0 < x := by
        rw [hx, sub_pos, one_lt_div hB]
        exact hgt
      have hratio : (1 + x) ^ K < 4 := by
        have e : 1 + x = (3 : ℝ) ^ Kv / (2 : ℝ) ^ Sv := by rw [hx]; ring
        rw [e, div_pow, div_lt_iff₀ (by positivity)]
        exact hpowR
      have hbq := bernoulli_quadratic x hx0.le K
      have hK7R : (7 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK7
      set y : ℝ := (K : ℝ) * x with hy
      have hy0 : 0 < y := mul_pos (by linarith) hx0
      have h7 : 7 * x ≤ y := by rw [hy]; nlinarith
      have hyx : y * x ≤ y * y / 7 := by nlinarith
      have hquad : (K : ℝ) * ((K : ℝ) - 1) / 2 * x ^ 2 = (y * y - y * x) / 2 := by
        rw [hy]; ring
      have hy_lt : y < 243 / 112 := by
        by_contra hge
        have hge' : 243 / 112 ≤ y := not_lt.mp hge
        have hsq : (243 / 112 : ℝ) * (243 / 112) ≤ y * y := by nlinarith
        have : (1 : ℝ) + y + (y * y - y * x) / 2 < 4 := by
          have := lt_of_le_of_lt hbq hratio
          rw [hquad] at this
          linarith
        nlinarith
      have hxe : (3 : ℝ) ^ Kv - (2 : ℝ) ^ Sv = x * (2 : ℝ) ^ Sv := by
        rw [hx]; field_simp
      rw [hxe]
      have : (112 : ℝ) * (K : ℝ) * (x * (2 : ℝ) ^ Sv) = 112 * y * (2 : ℝ) ^ Sv := by
        rw [hy]; ring
      rw [this]
      have : 112 * y < 243 := by linarith
      exact mul_lt_mul_of_pos_right this hB
  exact_mod_cast hreal

/-- The band hypothesis of 18C forces `l_n ≤ l_d` and `u_d ≤ u_n` (empty prefix). -/
theorem bandWord_forces_unit_band {l_n l_d u_n u_d : ℕ} {w : List Circuit}
    (h : BandWord l_n l_d u_n u_d w) : l_n ≤ l_d ∧ u_d ≤ u_n := by
  have h0 := h [] w rfl
  simpa [BandSig, circuitOdds, circuitSteps] using h0

/-- **Test 9 on 18C (`mixed_sign_smooth_32_42_multi_swap_obstruction`, third part).** The
first conclusion of the all-`K` band-strip `t`-swap size bound holds strictly on every
positive-sign standard pair over `(3,2)`, `(4,2)` and every swap chain, for every `t`, with
`BandWord` replaced by its trivial consequence `l_n ≤ l_d` and `UnivBandSwapPrefixes` deleted. -/
theorem nonflat_32_42_size_bound_holds_unconditionally {l_n l_d u_n u_d : ℕ}
    (hl : l_n ≤ l_d) (hld : 0 < l_d) (hud : 0 < u_d)
    {u v w : List Circuit} {steps : List UnivSwapStep}
    (huv : StandardPair [⟨3, 2⟩] [⟨4, 2⟩] u v)
    (hch : UnivSwapChain ⟨3, 2⟩ ⟨4, 2⟩ steps (u ++ v) w)
    (hpos : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v))
    (hneg : 2 ^ circuitSteps v < 3 ^ circuitOdds v) :
    (112 * (l_n : ℤ) * (u_d : ℤ) * (w.length : ℤ) -
        64 * (u_n : ℤ) * (l_d : ℤ) * (steps.length : ℤ)) *
      ((3 : ℤ) ^ circuitOdds v - (2 : ℤ) ^ circuitSteps v) <
        81 * (l_d : ℤ) * (u_d : ℤ) * (2 : ℤ) ^ circuitSteps v := by
  obtain ⟨_, hlen3, _⟩ := standardPair_32_42_det_two huv
  have hgap := nonflat_32_42_neg_v_gap_lt huv hpos
  have hlen : w.length = (u ++ v).length := (universal_multi_swap_invariants hch).2.1
  set G : ℤ := (3 : ℤ) ^ circuitOdds v - (2 : ℤ) ^ circuitSteps v with hG
  set B : ℤ := (2 : ℤ) ^ circuitSteps v with hB
  have hGpos : 0 < G := by
    have : (2 : ℤ) ^ circuitSteps v < (3 : ℤ) ^ circuitOdds v := by exact_mod_cast hneg
    rw [hG]; linarith
  have hL3 : 3 * (w.length : ℤ) ≤ (circuitOdds (u ++ v) : ℤ) := by
    rw [hlen]; exact_mod_cast hlen3
  have h1 : 112 * (w.length : ℤ) * G < 81 * B := by
    have := mul_le_mul_of_nonneg_right hL3 hGpos.le
    nlinarith
  have hlZ : (l_n : ℤ) ≤ (l_d : ℤ) := by exact_mod_cast hl
  have hldZ : (0 : ℤ) < (l_d : ℤ) := by exact_mod_cast hld
  have hudZ : (0 : ℤ) < (u_d : ℤ) := by exact_mod_cast hud
  have hLnn : (0 : ℤ) ≤ (w.length : ℤ) := Int.natCast_nonneg _
  have hinner : 112 * (l_n : ℤ) * (u_d : ℤ) * (w.length : ℤ) -
      64 * (u_n : ℤ) * (l_d : ℤ) * (steps.length : ℤ) ≤
      112 * (l_d : ℤ) * (u_d : ℤ) * (w.length : ℤ) := by
    have h64 : (0 : ℤ) ≤ 64 * (u_n : ℤ) * (l_d : ℤ) * (steps.length : ℤ) := by positivity
    have hmono : (l_n : ℤ) * ((u_d : ℤ) * (w.length : ℤ)) ≤
        (l_d : ℤ) * ((u_d : ℤ) * (w.length : ℤ)) :=
      mul_le_mul_of_nonneg_right hlZ (mul_nonneg hudZ.le hLnn)
    nlinarith
  calc (112 * (l_n : ℤ) * (u_d : ℤ) * (w.length : ℤ) -
          64 * (u_n : ℤ) * (l_d : ℤ) * (steps.length : ℤ)) * G
      ≤ (112 * (l_d : ℤ) * (u_d : ℤ) * (w.length : ℤ)) * G :=
        mul_le_mul_of_nonneg_right hinner hGpos.le
    _ = ((l_d : ℤ) * (u_d : ℤ)) * (112 * (w.length : ℤ) * G) := by ring
    _ < ((l_d : ℤ) * (u_d : ℤ)) * (81 * B) :=
        mul_lt_mul_of_pos_left h1 (mul_pos hldZ hudZ)
    _ = 81 * (l_d : ℤ) * (u_d : ℤ) * B := by ring

/-- **18C's own hypothesis set, restated.** Under exactly the hypotheses of the third part of
`mixed_sign_smooth_32_42_multi_swap_obstruction`, its first conclusion holds with strict
inequality; `BandWord` enters only through `l_n ≤ l_d`. -/
theorem mixed_sign_32_42_band_strip_bound_is_silent {l_n l_d u_n u_d : ℕ}
    (hld : 0 < l_d) (hud : 0 < u_d)
    {u v w : List Circuit} {steps : List UnivSwapStep}
    (huv : StandardPair [⟨3, 2⟩] [⟨4, 2⟩] u v)
    (hch : UnivSwapChain ⟨3, 2⟩ ⟨4, 2⟩ steps (u ++ v) w)
    (hband : BandWord l_n l_d u_n u_d w)
    (hpos : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v))
    (hneg : 2 ^ circuitSteps v < 3 ^ circuitOdds v) :
    (112 * (l_n : ℤ) * (u_d : ℤ) * (w.length : ℤ) -
        64 * (u_n : ℤ) * (l_d : ℤ) * (steps.length : ℤ)) *
      ((3 : ℤ) ^ circuitOdds v - (2 : ℤ) ^ circuitSteps v) <
        81 * (l_d : ℤ) * (u_d : ℤ) * (2 : ℤ) ^ circuitSteps v :=
  nonflat_32_42_size_bound_holds_unconditionally (bandWord_forces_unit_band hband).1 hld hud
    huv hch hpos hneg

/-- **Test 8 and Test 10 on the `{(3,2), (4,2)}` alphabet.** The sign-only hypothesis class of
18C's `q_v`-pinning is non-empty (the pair `u = (3,2)`, `v = (3,2)(4,2)` has `3^10 < 2^16` and
`2^11 < 3^7`), and the alphabet reaches the convergent signature `(397,573,379, 630,138,897)`
with `67,557,657` copies of `(3,2)` and `48,725,102` copies of `(4,2)`. -/
theorem nonflat_32_42_sign_only_class_nonempty_and_reaches_convergent :
    StandardPair [⟨3, 2⟩] [⟨4, 2⟩] [⟨3, 2⟩] ([⟨3, 2⟩] ++ [⟨4, 2⟩]) ∧
    3 ^ circuitOdds (([⟨3, 2⟩] : List Circuit) ++ ([⟨3, 2⟩] ++ [⟨4, 2⟩])) <
      2 ^ circuitSteps (([⟨3, 2⟩] : List Circuit) ++ ([⟨3, 2⟩] ++ [⟨4, 2⟩])) ∧
    2 ^ circuitSteps (([⟨3, 2⟩] : List Circuit) ++ [⟨4, 2⟩]) <
      3 ^ circuitOdds (([⟨3, 2⟩] : List Circuit) ++ [⟨4, 2⟩]) ∧
    (3 * 67557657 + 4 * 48725102 = 397573379 ∧ 5 * 67557657 + 6 * 48725102 = 630138897) :=
  ⟨StandardPair.left StandardPair.base, by decide, by decide, by decide, by decide⟩

/-! ### 18D: the Chernoff separation and the "zero upper density" statement -/

/-- **The residue count of 18D does not see the multiplier.** For odd `c`, `c'` the number of
odd classes mod `2^{M+1}` with `syrCValSum ≤ M` after `K` steps is the same. -/
theorem syrShortCount_multiplier_blind {c c' K M : ℕ} (hc : c % 2 = 1) (hc' : c' % 2 = 1)
    (hK : 1 ≤ K) (hKM : K ≤ M) : syrShortCount c K M = syrShortCount c' K M := by
  rw [(syracuse_short_sum_exact_binomial hc hK hKM).1,
    (syracuse_short_sum_exact_binomial hc' hK hKM).1]

/-- **Test 12 on `five_n_plus_one_no_chernoff_decay`.** At the threshold
`M = ⌊1.5849625008 K⌋` the `5n + 1` count decays like `(19/20)^K` exactly as the `3n + 1`
count does, and at the threshold `2K` the `3n + 1` count exceeds one half exactly as the
`5n + 1` count does. The separation in 18D compares two thresholds, not two maps. -/
theorem chernoff_separation_is_a_threshold_not_a_map :
    (∀ K : ℕ, 1 ≤ K →
      (syrShortCount 5 K ((15849625008 * K) / 10000000000) : ℝ) /
        (2 : ℝ) ^ ((15849625008 * K) / 10000000000) ≤ (19 / 20 : ℝ) ^ K) ∧
    (∀ K : ℕ, 1 ≤ K →
      (1 / 2 : ℝ) < (syrShortCount 3 K (2 * K) : ℝ) / (2 : ℝ) ^ (2 * K)) := by
  refine ⟨fun K hK => ?_, fun K hK => ?_⟩
  · have hKM : K ≤ (15849625008 * K) / 10000000000 := by omega
    rw [syrShortCount_multiplier_blind (c := 5) (c' := 3) (by decide) (by decide) hK hKM]
    exact (escaping_and_cycle_prefix_exp_decay K hK).1
  · rw [syrShortCount_multiplier_blind (c := 3) (c' := 5) (by decide) (by decide) hK (by omega)]
    exact (five_n_plus_one_no_chernoff_decay.1 K hK).2

private theorem log_ratio_lt_of_pow_lt {K S : ℕ} (hK : 0 < K) (h : 3 ^ K < 2 ^ S) :
    Real.log 3 / Real.log 2 < (S : ℝ) / (K : ℝ) := by
  have hR : (3 : ℝ) ^ K < (2 : ℝ) ^ S := by exact_mod_cast h
  have hlog := Real.log_lt_log (by positivity) hR
  rw [Real.log_pow, Real.log_pow] at hlog
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  rw [div_lt_div_iff₀ h2 hKR]
  linarith

private theorem pow_190537_lt : 3 ^ 190537 < 2 ^ 301994 := by decide +kernel

/-- **The named constants of the 18C/18D separation.** The threshold `1.5849625008` lies
strictly above `log₂ 3` (not below it), below the mean valuation `2`, and `2 < log₂ 5`. -/
theorem chernoff_threshold_constants :
    Real.log 3 / Real.log 2 < (15849625008 : ℝ) / 10000000000 ∧
    (15849625008 : ℝ) / 10000000000 < 2 ∧ 2 < Real.log 5 / Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, by norm_num, ?_⟩
  · have h := log_ratio_lt_of_pow_lt (K := 190537) (S := 301994) (by decide) pow_190537_lt
    have hle : ((301994 : ℕ) : ℝ) / ((190537 : ℕ) : ℝ) ≤ (15849625008 : ℝ) / 10000000000 := by
      norm_num
    linarith
  · rw [lt_div_iff₀ h2]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_lt_log (by norm_num : (0 : ℝ) < 4) (by norm_num : (4 : ℝ) < 5)
    linarith

private theorem twoVal_two_mul' {m : ℕ} (hm : 0 < m) : twoVal (2 * m) = twoVal m + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, 2 * m = j + 1 := ⟨2 * m - 1, by omega⟩
  rw [hj]
  conv_lhs => unfold twoVal
  have hev : (j + 1) % 2 = 0 := by omega
  have hdiv : (j + 1) / 2 = m := by omega
  simp [hev, hdiv]

private theorem syrC_four_mul_add_one (n : ℕ) : syrC 3 (4 * n + 1) = syrC 3 n := by
  have e : 3 * (4 * n + 1) + 1 = 2 * (2 * (3 * n + 1)) := by ring
  have t : twoVal (2 * (2 * (3 * n + 1))) = twoVal (3 * n + 1) + 2 := by
    rw [twoVal_two_mul' (by omega), twoVal_two_mul' (by omega)]
  show (3 * (4 * n + 1) + 1) / 2 ^ twoVal (3 * (4 * n + 1) + 1) =
    (3 * n + 1) / 2 ^ twoVal (3 * n + 1)
  rw [e, t, pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num,
    show 2 * (2 * (3 * n + 1)) = (3 * n + 1) * 4 by ring,
    Nat.mul_div_mul_right _ _ (by norm_num)]

/-- `n ↦ 4n + 1` iterated `j` times. -/
def lift4 : ℕ → ℕ → ℕ
  | 0, x => x
  | j + 1, x => 4 * lift4 j x + 1

private theorem escapes_four_mul_add_one {n : ℕ} (hn : n % 2 = 1) (h : Escapes n) :
    Escapes (4 * n + 1) := by
  have h1 : Collatz.step (4 * n + 1) = 12 * n + 4 := by
    unfold Collatz.step; split <;> omega
  have h2 : Collatz.step (12 * n + 4) = 6 * n + 2 := by
    unfold Collatz.step; split <;> omega
  have h3 : Collatz.step (6 * n + 2) = 3 * n + 1 := by
    unfold Collatz.step; split <;> omega
  have h4 : Collatz.step n = 3 * n + 1 := by
    unfold Collatz.step; split <;> omega
  have hmerge : Collatz.iter 3 (4 * n + 1) = Collatz.iter 1 n := by
    show Collatz.step (Collatz.step (Collatz.step (4 * n + 1))) = Collatz.step n
    rw [h1, h2, h3, h4]
  intro B
  obtain ⟨k, hk⟩ := h B
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · exact ⟨0, by
      have : Collatz.iter 0 n = n := rfl
      show B < 4 * n + 1
      omega⟩
  · refine ⟨3 + (k - 1), ?_⟩
    rw [iter_add, hmerge, ← iter_add]
    have : 1 + (k - 1) = k := by omega
    rwa [this]

/-- **What `escaping_set_zero_upper_density` does not bound.** If one odd integer has an
unbounded orbit, then for every `K ≥ 1` there is an odd integer with an unbounded orbit and the
same Syracuse iterates from step `1` on that violates the membership hypothesis
`n ≤ syrIter K n` of the 18D theorem. The cylinder of 18D therefore never contains the escaping
set unless that set is empty; it contains the starting points that have not dropped by step
`K`. -/
theorem escaping_integers_outside_every_nondecreasing_cylinder {x : ℕ} (hx : x % 2 = 1)
    (hesc : Escapes x) (K : ℕ) (hK : 1 ≤ K) :
    ∃ n : ℕ, n % 2 = 1 ∧ Escapes n ∧ syrIter K n = syrIter K x ∧ syrIter K n < n := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have hall : ∀ j : ℕ, lift4 j x % 2 = 1 ∧ Escapes (lift4 j x) ∧
      syrIter (K' + 1) (lift4 j x) = syrIter (K' + 1) x ∧ x + j ≤ lift4 j x := by
    intro j
    induction j with
    | zero => exact ⟨hx, hesc, rfl, le_refl _⟩
    | succ j ih =>
      obtain ⟨ho, he, hs, hg⟩ := ih
      refine ⟨?_, escapes_four_mul_add_one ho he, ?_, ?_⟩
      · show (4 * lift4 j x + 1) % 2 = 1
        omega
      · rw [← hs]
        show syrCIter 3 K' (syrC 3 (4 * lift4 j x + 1)) = syrCIter 3 K' (syrC 3 (lift4 j x))
        rw [syrC_four_mul_add_one]
      · show x + (j + 1) ≤ 4 * lift4 j x + 1
        omega
  obtain ⟨ho, he, hs, hg⟩ := hall (syrIter (K' + 1) x + 1)
  exact ⟨_, ho, he, hs, by rw [hs]; omega⟩

end Strike1

/-! ## Strike 2 — Wave 19A: Terras/Korec counts, the exponent wall, the envelope families -/

section Strike2

private theorem card_filter_Icc_eq_one {N : ℕ} (hN : 1 ≤ N) (P : ℕ → Prop) [DecidablePred P]
    (h1 : P 1) (h : ∀ n, 2 ≤ n → n ≤ N → ¬ P n) : ((Finset.Icc 1 N).filter P).card = 1 := by
  have he : (Finset.Icc 1 N).filter P = {1} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1n, hnN⟩, hP⟩
      by_contra hne
      exact h n (by omega) hnN hP
    · rintro rfl
      exact ⟨⟨le_refl _, hN⟩, h1⟩
  rw [he, Finset.card_singleton]

private theorem one_lt_card_filter_Icc {N n : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (h1 : P 1) (hn : P n) (h2 : 2 ≤ n) (hnN : n ≤ N) :
    1 < ((Finset.Icc 1 N).filter P).card := by
  rw [Finset.one_lt_card]
  refine ⟨1, ?_, n, ?_, by omega⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩, h1⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hnN⟩, hn⟩

/-- **`1` is always counted.** The starting point `1` has no finite stopping time and never
drops below any power of itself, so both 19A exceptional counts are at least `1` for every
`N ≥ 1` with no cycle or escape present. -/
theorem one_is_always_terras_and_korec_bad :
    ¬ HasFiniteStoppingTime 1 ∧ ∀ p q : ℕ, ¬ DropsBelowPower p q 1 := by
  refine ⟨?_, fun p q => ?_⟩
  · rintro ⟨k, hk⟩
    have := iter_pos (n := 1) (by decide) k
    omega
  · rintro ⟨k, hk⟩
    have hpos := iter_pos (n := 1) (by decide) k
    have h1 : 1 ≤ (Collatz.iter k 1) ^ q := Nat.one_le_pow _ _ hpos
    rw [one_pow] at hk
    omega

/-- **Exact values below the unconditional floor.** For `1 ≤ N < 6,174,023,680` the Terras
exceptional count and every Korec exceptional count with `p ≥ 1` equal exactly `1`. -/
theorem terras_and_korec_bad_counts_eq_one_below_floor {N : ℕ} (hN : 1 ≤ N)
    (hfloor : N < 6174023680) :
    terrasBadCount N = 1 ∧ ∀ p q : ℕ, 1 ≤ p → korecBadCount p q N = 1 := by
  classical
  have hreach : ∀ n, 2 ≤ n → n ≤ N → ∃ k, Collatz.iter k n = 1 := fun n h2 hn =>
    raw_floor_6174023680 (by omega) (by omega)
  refine ⟨?_, fun p q hp => ?_⟩
  · unfold terrasBadCount
    refine @card_filter_Icc_eq_one N hN _ _ one_is_always_terras_and_korec_bad.1 ?_
    intro n h2 hn hbad
    obtain ⟨k, hk⟩ := hreach n h2 hn
    exact hbad ⟨k, by omega⟩
  · unfold korecBadCount
    refine @card_filter_Icc_eq_one N hN _ _ (one_is_always_terras_and_korec_bad.2 p q) ?_
    intro n h2 hn hbad
    obtain ⟨k, hk⟩ := hreach n h2 hn
    refine hbad ⟨k, ?_⟩
    rw [hk, one_pow]
    exact Nat.one_lt_pow (by omega) (by omega)

/-- **The Terras count is `1` for every `N` exactly when the conjecture holds.** The 19A
density bounds therefore sit strictly between the trivial bound and the conjecture. -/
theorem terrasBadCount_eq_one_iff_conjecture :
    (∀ N : ℕ, 1 ≤ N → terrasBadCount N = 1) ↔ Collatz.Conjecture := by
  classical
  constructor
  · intro h
    have hstop : ∀ n, 2 ≤ n → HasFiniteStoppingTime n := by
      intro n h2
      by_contra hbad
      have hcard := h n (by omega)
      unfold terrasBadCount at hcard
      exact absurd hcard (Nat.ne_of_gt
        (@one_lt_card_filter_Icc n n _ _ one_is_always_terras_and_korec_bad.1 hbad h2 (le_refl n)))
    intro n hn
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.lt_or_ge n 2 with h2 | h2
      · exact ⟨0, by show n = 1; omega⟩
      · obtain ⟨k, hk⟩ := hstop n h2
        obtain ⟨t, ht⟩ := ih (Collatz.iter k n) hk (iter_pos hn k)
        exact ⟨k + t, by rw [iter_add, ht]⟩
  · intro hC N hN
    unfold terrasBadCount
    refine @card_filter_Icc_eq_one N hN _ _ one_is_always_terras_and_korec_bad.1 ?_
    intro n h2 _ hbad
    obtain ⟨k, hk⟩ := hC n (by omega)
    exact hbad ⟨k, by omega⟩

private theorem self_le_mul_rpow_of_le_pow {a : ℝ} (ha : 0 ≤ a) {m : ℕ} (hm : 1 ≤ m) {N : ℝ}
    (hN : 0 < N) (h : N ≤ a ^ m) : N ≤ a * N ^ (((m : ℝ) - 1) / (m : ℝ)) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h1 : N ^ ((1 : ℝ) / (m : ℝ)) ≤ a := by
    calc N ^ ((1 : ℝ) / (m : ℝ)) ≤ (a ^ m) ^ ((1 : ℝ) / (m : ℝ)) :=
          Real.rpow_le_rpow hN.le h (by positivity)
      _ = a := by
          rw [← Real.rpow_natCast a m, ← Real.rpow_mul ha, mul_one_div_cancel hm0.ne',
            Real.rpow_one]
  have hsum : (1 : ℝ) / (m : ℝ) + ((m : ℝ) - 1) / (m : ℝ) = 1 := by
    field_simp
    ring
  calc N = N ^ ((1 : ℝ) / (m : ℝ) + ((m : ℝ) - 1) / (m : ℝ)) := by
        rw [hsum, Real.rpow_one]
    _ = N ^ ((1 : ℝ) / (m : ℝ)) * N ^ (((m : ℝ) - 1) / (m : ℝ)) := Real.rpow_add hN _ _
    _ ≤ a * N ^ (((m : ℝ) - 1) / (m : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN.le _)

/-- **Where the 19A power savings are weaker than counting.** Both exceptional counts are at
most `N`; the Terras bound `3 · N^{23/24}` is at least `N` for every `N ≤ 3^24`, and the Korec
bound `8 · N^{24999/25000}` is at least `N` for every `N ≤ 8^25000 = 2^75000`. -/
theorem terras_korec_bounds_are_trivial_below_thresholds :
    (∀ N : ℕ, terrasBadCount N ≤ N ∧ korecBadCount 4 5 N ≤ N) ∧
    (∀ N : ℕ, 1 ≤ N → N ≤ 3 ^ 24 → (N : ℝ) ≤ 3 * (N : ℝ) ^ ((23 : ℝ) / 24)) ∧
    (∀ N : ℕ, 1 ≤ N → N ≤ 8 ^ 25000 → (N : ℝ) ≤ 8 * (N : ℝ) ^ ((24999 : ℝ) / 25000)) := by
  classical
  refine ⟨fun N => ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold terrasBadCount
    calc _ ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
      _ = N := by simp
  · unfold korecBadCount
    calc _ ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
      _ = N := by simp
  · intro N hN h
    have hR : (N : ℝ) ≤ (3 : ℝ) ^ (24 : ℕ) := by
      have h' : ((N : ℕ) : ℝ) ≤ ((3 ^ 24 : ℕ) : ℝ) := Nat.cast_le.mpr h
      rwa [Nat.cast_pow, Nat.cast_ofNat] at h'
    have hpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have key := self_le_mul_rpow_of_le_pow (a := 3) (by norm_num) (m := 24) (by norm_num) hpos hR
    have he : (((24 : ℕ) : ℝ) - 1) / ((24 : ℕ) : ℝ) = (23 : ℝ) / 24 := by norm_num
    rwa [he] at key
  · intro N hN h
    have hR : (N : ℝ) ≤ (8 : ℝ) ^ (25000 : ℕ) := by
      have h' : ((N : ℕ) : ℝ) ≤ ((8 ^ 25000 : ℕ) : ℝ) := Nat.cast_le.mpr h
      rwa [Nat.cast_pow, Nat.cast_ofNat] at h'
    have hpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have key := self_le_mul_rpow_of_le_pow (a := 8) (by norm_num) (m := 25000) (by norm_num)
      hpos hR
    have he : (((25000 : ℕ) : ℝ) - 1) / ((25000 : ℕ) : ℝ) = (24999 : ℝ) / 25000 := by norm_num
    rwa [he] at key

/-- **Korec's exponent wall at `log₂ 3 / 2`, with the measure of the wall class.** For every
`K ≥ 1` more than half of the odd residue classes modulo `2^{2K+1}` have Syracuse valuation sum
at most `2K`, and for every exponent `p/q` with `2^{2p} ≤ 3^q` (that is `p/q ≤ log₂ 3 / 2`)
every odd `n ≥ 4^K` in such a class satisfies `n^p < (syrIter K n)^q`. A `K`-step cylinder
count therefore certifies no drop below `n^{p/q}` on a set of density above one half. The
second part is Wave 20D's `korec_cylinder_entropy_wall`; the first part supplies the density of
the class it applies to. This is a wall for the cylinder-counting method, not for the
statement. -/
theorem korec_exponent_wall {K p q : ℕ} (hK : 1 ≤ K) (hq : 1 ≤ q)
    (hpq : 2 ^ (2 * p) ≤ 3 ^ q) :
    (1 / 2 : ℝ) < (syrShortCount 3 K (2 * K) : ℝ) / (2 : ℝ) ^ (2 * K) ∧
    ∀ n : ℕ, n % 2 = 1 → 4 ^ K ≤ n → syrValSum n K ≤ 2 * K →
      n ^ p < (syrIter K n) ^ q := by
  refine ⟨chernoff_separation_is_a_threshold_not_a_map.2 K hK, fun n hodd hle hs => ?_⟩
  have h1 : 1 ≤ 4 ^ K := Nat.one_le_pow _ _ (by decide)
  have h2 : 2 ^ syrValSum n K ≤ 4 ^ K := by
    calc 2 ^ syrValSum n K ≤ 2 ^ (2 * K) := Nat.pow_le_pow_right (by decide) hs
      _ = 4 ^ K := by rw [pow_mul]; norm_num
  exact korec_cylinder_entropy_wall.2.2 h1 hK hq hodd hle h2 hs hpq

/-- **A doubling gap forces more than `10^10` odd steps.** Any nontrivial closed circuit path
with `2 · 3^K ≤ 2^S` has `K > 10^10`: the 18A pin `S/K < log₂ 3 + 10⁻¹⁰` is incompatible with
`S/K ≥ log₂ 3 + 1/K` below that size. -/
theorem doubling_gap_forces_odds_gt_1e10 {x : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (ne : cs ≠ []) (nx : x ≠ 1)
    (hdbl : 2 * 3 ^ circuitOdds cs ≤ 2 ^ circuitSteps cs) :
    10000000000 < circuitOdds cs := by
  obtain ⟨_, _, _, _, hup⟩ := cycle_step_ratio_tight_pinning p ne nx
  have hK190 := unconditional_min_odds_ge_190537 p ne nx
  have hKR : (0 : ℝ) < (circuitOdds cs : ℝ) := by
    have : 0 < circuitOdds cs := by omega
    exact_mod_cast this
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR : (2 : ℝ) * (3 : ℝ) ^ circuitOdds cs ≤ (2 : ℝ) ^ circuitSteps cs := by
    exact_mod_cast hdbl
  have hlog := Real.log_le_log (by positivity) hR
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at hlog
  have e10 : (10 : ℝ) ^ 10 = 10000000000 := by norm_num
  rw [e10, div_lt_iff₀ hKR] at hup
  have hmul := mul_lt_mul_of_pos_right hup h2
  have hexp : (Real.log 3 / Real.log 2 + 1 / 10000000000) * (circuitOdds cs : ℝ) * Real.log 2 =
      Real.log 3 * (circuitOdds cs : ℝ) +
        (circuitOdds cs : ℝ) * Real.log 2 / 10000000000 := by
    field_simp
  have hfin : (10000000000 : ℝ) < (circuitOdds cs : ℝ) := by
    by_contra hle
    have hle' : (circuitOdds cs : ℝ) ≤ 10000000000 := not_lt.mp hle
    have : (circuitOdds cs : ℝ) * Real.log 2 / 10000000000 ≤ Real.log 2 := by
      rw [div_le_iff₀ (by norm_num)]
      nlinarith
    linarith
  exact_mod_cast hfin

/-- **Test 8 / Test 10 on 19A's concrete envelope families.** The two infinite families of
`two_circuit_all_words_concrete_infinite_families` are decided by the signature `(K, S)` alone:
for *every* nontrivial closed circuit path (no alphabet, permutation or envelope hypothesis)

* with `(K, S) = (2a + b, 3a + 2b)` the 18A pin forces
  `1,699,250,014 · a < 4,150,374,993 · b` and `4,150,374,992 · b < 1,699,250,016 · a`, so
  `a ≠ 1`, and the family condition `2 · 9^a · 3^b ≤ 8^a · 4^b` forces `a > 4 · 10^9`
  (19A proves the range `a ≤ 170`);
* with `(K, S) = (4a + 3b, 6a + 5b)` the pin forces
  `3,398,500,028 · a < 2,451,124,979 · b` and `2,451,124,976 · b < 3,398,500,032 · a`, so
  `a ≠ 1`, and `2 · 81^a · 27^b ≤ 64^a · 32^b` forces `a > 1.2 · 10^9` (19A: `a ≤ 84`).

The family conditions say `2^S / 3^K ≥ 2`, a class disjoint from the convergent corridor. -/
theorem envelope_families_are_signature_only {x : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (ne : cs ≠ []) (nx : x ≠ 1) (a b : ℕ) :
    (circuitOdds cs = 2 * a + b → circuitSteps cs = 3 * a + 2 * b →
      1699250014 * a < 4150374993 * b ∧ 4150374992 * b < 1699250016 * a ∧ a ≠ 1 ∧
      (2 * 9 ^ a * 3 ^ b ≤ 8 ^ a * 4 ^ b → 4000000000 < a)) ∧
    (circuitOdds cs = 4 * a + 3 * b → circuitSteps cs = 6 * a + 5 * b →
      3398500028 * a < 2451124979 * b ∧ 2451124976 * b < 3398500032 * a ∧ a ≠ 1 ∧
      (2 * 81 ^ a * 27 ^ b ≤ 64 ^ a * 32 ^ b → 1200000000 < a)) := by
  obtain ⟨hlo, hhi, _⟩ := cycle_step_ratio_tight_pinning p ne nx
  refine ⟨fun hK hS => ?_, fun hK hS => ?_⟩
  · rw [hK, hS] at hlo hhi
    refine ⟨by omega, by omega, by omega, fun henv => ?_⟩
    have hdbl : 2 * 3 ^ circuitOdds cs ≤ 2 ^ circuitSteps cs := by
      have e3 : 3 ^ (2 * a + b) = 9 ^ a * 3 ^ b := by
        rw [pow_add, pow_mul]; norm_num
      have e2 : 2 ^ (3 * a + 2 * b) = 8 ^ a * 4 ^ b := by
        rw [pow_add, pow_mul, pow_mul]; norm_num
      rw [hK, hS, e3, e2, ← Nat.mul_assoc]
      exact henv
    have h10 := doubling_gap_forces_odds_gt_1e10 p ne nx hdbl
    omega
  · rw [hK, hS] at hlo hhi
    refine ⟨by omega, by omega, by omega, fun henv => ?_⟩
    have hdbl : 2 * 3 ^ circuitOdds cs ≤ 2 ^ circuitSteps cs := by
      have e3 : 3 ^ (4 * a + 3 * b) = 81 ^ a * 27 ^ b := by
        rw [pow_add, pow_mul, pow_mul]; norm_num
      have e2 : 2 ^ (6 * a + 5 * b) = 64 ^ a * 32 ^ b := by
        rw [pow_add, pow_mul, pow_mul]; norm_num
      rw [hK, hS, e3, e2, ← Nat.mul_assoc]
      exact henv
    have h10 := doubling_gap_forces_odds_gt_1e10 p ne nx hdbl
    omega

/-- The sign-only class of the 19A family conditions is non-empty (`a = 1`, `b = 3` in the flat
family: `3^5 < 2^9` and `2 · 9 · 27 ≤ 8 · 64`), so the 19A exclusions are not vacuous; and the
convergent signature `(397,573,379, 630,138,897)` is a member of the flat signature family
(`a = 165,007,861`, `b = 67,557,657`) that violates the doubling condition by the pin. -/
theorem envelope_family_sign_only_witness_and_convergent_member :
    3 ^ (2 * 1 + 3) < 2 ^ (3 * 1 + 2 * 3) ∧ 2 * 9 ^ 1 * 3 ^ 3 ≤ 8 ^ 1 * 4 ^ 3 ∧
    2 * 165007861 + 67557657 = 397573379 ∧ 3 * 165007861 + 2 * 67557657 = 630138897 := by
  decide

end Strike2

/-! ## Strike 3 — Waves 19B, 19C, 19D and the 19F certificate -/

section Strike3

/-- **Exact value of the reach-`1` count below the floor.** For `N < 6,174,023,680` the 19B
count equals `N`; the certified power bounds say nothing there. -/
theorem reachOneCount_eq_self_below_floor {N : ℕ} (hN : N < 6174023680) :
    Collatz.Wave19.ReachOnePowerLowerBound.reachOneCount N = N := by
  classical
  unfold Collatz.Wave19.ReachOnePowerLowerBound.reachOneCount
  rw [Finset.filter_true_of_mem]
  · simp
  · intro n hn
    rw [Finset.mem_Icc] at hn
    exact raw_floor_6174023680 (by omega) (by omega)

/-- **The reach-`1` count is `N` for every `N` exactly when the conjecture holds.** A lower
bound `c · N^α` with `α < 1` is separated from the conjecture by the full gap between
`N^α` and `N`. -/
theorem reachOneCount_eq_self_iff_conjecture :
    (∀ N : ℕ, Collatz.Wave19.ReachOnePowerLowerBound.reachOneCount N = N) ↔
      Collatz.Conjecture := by
  classical
  constructor
  · intro h n hn
    have hc := h n
    unfold Collatz.Wave19.ReachOnePowerLowerBound.reachOneCount at hc
    have hc' := hc.trans (by simp : n = (Finset.Icc 1 n).card)
    exact Finset.filter_card_eq hc' n (Finset.mem_Icc.mpr ⟨hn, le_refl n⟩)
  · intro hC N
    unfold Collatz.Wave19.ReachOnePowerLowerBound.reachOneCount
    rw [Finset.filter_true_of_mem]
    · simp
    · intro n hn
      rw [Finset.mem_Icc] at hn
      exact hC n (by omega)

/-- 19B and 19F each define `ReachesOne` / `reachOneCount`; the two counts are the same
function, so the `0.78` and `0.84` flagships are statements about one quantity. -/
theorem duplicate_reach_one_counts_agree (N : ℕ) :
    Collatz.Wave19.ReachOnePowerLowerBound.reachOneCount N =
      Collatz.Wave19.KrasikovLagariasLPAndReachOne81.reachOneCount N := rfl

open Collatz.Wave19.TwoAdicConjugacyAndBohmSontacchi
  (T_iter onesCount terras_compressed_bridge every_nat_two_adic_limit_of_rational_cycles
   wordDen bernsteinRat TRat_iter wordBohmNum bohmNum) in
/-- **No congruence modulo a power of two separates integers from positive rational cycles.**
For every natural `n` and every `K ≥ 1` there is a parity word whose Bernstein rational is a
positive periodic point of the compressed map on `ℤ_(2)` with odd positive denominator and
agrees with `n` modulo `2^K`. Any argument that reads only finitely many binary digits, or
only a parity-vector prefix, applies verbatim to a rational cycle. -/
theorem two_adic_congruences_cannot_separate_rational_cycles (n K : ℕ) (hK : 1 ≤ K) :
    ∃ w : List Bool, 1 ≤ w.length ∧ 0 < wordDen w ∧ wordDen w % 2 ≠ 0 ∧ 0 < bernsteinRat w ∧
      TRat_iter w.length (bernsteinRat w) = bernsteinRat w ∧
      Int.ModEq ((2 : ℤ) ^ K) (wordDen w * (n : ℤ)) (wordBohmNum w : ℤ) := by
  obtain ⟨_, w, h1, _, h3, h4, h5, h6, h7, _⟩ :=
    every_nat_two_adic_limit_of_rational_cycles n K hK
  exact ⟨w, h1, h3, h4, h5, h6, h7⟩

open Collatz.Wave19.TwoAdicConjugacyAndBohmSontacchi (bohmNum) in
/-- The Böhm–Sontacchi right-hand side at `n = 1` is met by `L = 2`, `k = 1`, `d = 0`
(`(2^2 − 3) · 1 = 3^0 · 2^0`): the equivalence does not exclude the trivial cycle, and its
oddness hypothesis leaves the periodic points `2` and `4` outside its scope. -/
theorem bohm_sontacchi_trivial_instance :
    (2 ^ 2 - 3 ^ 1) * 1 = bohmNum 1 (fun _ => 0) ∧ 3 ^ 1 < 2 ^ 2 ∧
      Collatz.iter 3 1 = 1 := by
  refine ⟨by simp [bohmNum], by decide, by decide⟩

open Collatz.Wave19.TwoAdicConjugacyAndBohmSontacchi
  (T_iter onesCount terras_compressed_bridge) in
/-- **Compressed periods.** A positive periodic point of the compressed map `T` is `1`, `2` or
`4`, or has compressed period at least `246,266`. This supersedes the range `L ≤ 5` of 19C's
`no_nontrivial_cycle_period_le_five`. -/
theorem compressed_cycle_period_ge_246266 {n L : ℕ} (hn : 0 < n) (hL : 1 ≤ L)
    (hcyc : T_iter L n = n) : (n = 1 ∨ n = 2 ∨ n = 4) ∨ 246266 ≤ L := by
  have hbridge := (terras_compressed_bridge L n).1
  have hones : onesCount L n ≤ L := by
    unfold onesCount
    calc ∑ i ∈ Finset.range L, T_iter i n % 2 ≤ ∑ _i ∈ Finset.range L, 1 :=
          Finset.sum_le_sum (fun i _ => by omega)
      _ = L := by simp
  rw [hcyc] at hbridge
  rcases seventy_three_anchored_to_frozen_iter hn (by omega : 0 < L + onesCount L n)
    hbridge.symm with h | ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩
  · exact Or.inl h
  · exact Or.inr (by omega)

open Collatz.Wave19.ConwayFractranAndStoppingBounds
  (CounterMachine CMWellFormed genCollatzStep conwayCollatz standardCollatz compileCM
   conway_counter_machine_to_fractran fractran_is_generalized_collatz) in
/-- **The epistemic boundary of 19D.** Every map compiled from a well-formed counter machine
fixes `1` and is homogeneous (`b ≡ 0`), whereas the frozen map sends `1` to `4` and has
`b₁ = 2`; so no Conway-compiled map equals `Collatz.step` as a function. The 19D theorem is a
reduction from counter-machine halting to reach-`1` for *homogeneous* generalized Collatz maps
and transfers nothing to the frozen map. -/
theorem conway_compiled_maps_are_never_the_frozen_map {M : CounterMachine}
    (hM : CMWellFormed M) :
    genCollatzStep (conwayCollatz M) 1 = 1 ∧ (∀ r : ℕ, (conwayCollatz M).b r = 0) ∧
    Collatz.step 1 = 4 ∧ standardCollatz.b 1 = 2 ∧
    ¬ (∀ n : ℕ, genCollatzStep (conwayCollatz M) n = Collatz.step n) := by
  have h1 : genCollatzStep (conwayCollatz M) 1 = 1 :=
    ((conway_counter_machine_to_fractran hM).2.2.2 1).2
  refine ⟨h1, (fractran_is_generalized_collatz (compileCM M)).2.1, by decide, rfl, ?_⟩
  intro h
  have h4 := h 1
  rw [h1] at h4
  exact absurd h4 (by decide)

/-! ### 19F: the mass inequality behind the `3^k` LP ceiling -/

open Collatz.Wave19.KrasikovLagariasLPAndReachOne81
  (nonMult3Set dualM dualMin getQ11 krasikov_lagarias_cert11_verified)

private theorem double_mod_injOn (k : ℕ) :
    ∀ a ∈ nonMult3Set k, ∀ b ∈ nonMult3Set k, 2 * a % 3 ^ k = 2 * b % 3 ^ k → a = b := by
  intro a ha b hb hab
  simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha hb
  have hcop : Nat.gcd (3 ^ k) 2 = 1 := Nat.Coprime.pow_left k (by decide)
  have hmod : a ≡ b [MOD 3 ^ k] := Nat.ModEq.cancel_left_of_coprime hcop hab
  unfold Nat.ModEq at hmod
  rwa [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at hmod

private theorem nonMult3_double_sum (k : ℕ) (hk : 1 ≤ k) (Q : ℕ → ℕ) :
    ∑ a ∈ nonMult3Set k, Q (2 * a % 3 ^ k) = ∑ a ∈ nonMult3Set k, Q a := by
  have hinj := double_mod_injOn k
  have himg : (nonMult3Set k).image (fun a => 2 * a % 3 ^ k) = nonMult3Set k := by
    apply Finset.eq_of_subset_of_card_le
    · intro c hc
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
      simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha ⊢
      refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
      have h3 : 2 * a % 3 ^ k % 3 = 2 * a % 3 := Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))
      omega
    · rw [Finset.card_image_of_injOn (fun x hx y hy h => hinj x hx y hy h)]
  calc ∑ a ∈ nonMult3Set k, Q (2 * a % 3 ^ k)
      = ∑ c ∈ (nonMult3Set k).image (fun a => 2 * a % 3 ^ k), Q c :=
        (Finset.sum_image (fun x hx y hy h => hinj x hx y hy h)).symm
    _ = ∑ a ∈ nonMult3Set k, Q a := by rw [himg]

private theorem three_mul_sum_dualM_le (k : ℕ) (hk : 2 ≤ k) (Q : ℕ → ℕ) :
    3 * ∑ a ∈ nonMult3Set k, dualM k Q a ≤ ∑ c ∈ nonMult3Set k, Q c := by
  obtain ⟨m, hm⟩ : ∃ m, 3 ^ (k - 1) = m := ⟨_, rfl⟩
  have hpow : 3 ^ k = 3 * m := by
    rw [← hm]
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hm3 : m % 3 = 0 := by
    rw [← hm, show k - 1 = (k - 2) + 1 by omega, pow_succ']
    omega
  have hσlt : ∀ a : ℕ, 2 * a % 3 ^ k < 3 * m := fun a => by
    rw [← hpow]
    exact Nat.mod_lt _ (by positivity)
  have hstep : ∀ a ∈ nonMult3Set k, 3 * dualM k Q a ≤
      if (2 * a % 3 ^ k) % 3 = 1 ∧ ((2 * a % 3 ^ k - 1) / 3) % 3 ≠ 0 then
        ∑ j ∈ Finset.range 3, Q ((2 * a % 3 ^ k - 1) / 3 + j * m) else 0 := by
    intro a _
    unfold dualM dualMin
    by_cases h : (2 * a % 3 ^ k) % 3 = 1 ∧ ((2 * a % 3 ^ k - 1) / 3) % 3 ≠ 0
    · rw [ite_eq_left h, ite_eq_left h, hm]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_mul, one_mul, add_zero,
        zero_add]
      omega
    · rw [ite_eq_right h, ite_eq_right h]
  have hsum1 : 3 * ∑ a ∈ nonMult3Set k, dualM k Q a ≤
      ∑ x ∈ ((nonMult3Set k).filter
          (fun a => (2 * a % 3 ^ k) % 3 = 1 ∧ ((2 * a % 3 ^ k - 1) / 3) % 3 ≠ 0)) ×ˢ
            Finset.range 3,
        Q ((2 * x.1 % 3 ^ k - 1) / 3 + x.2 * m) := by
    rw [Finset.mul_sum, Finset.sum_product, Finset.sum_filter]
    exact Finset.sum_le_sum hstep
  have hg : ∀ x ∈ ((nonMult3Set k).filter
        (fun a => (2 * a % 3 ^ k) % 3 = 1 ∧ ((2 * a % 3 ^ k - 1) / 3) % 3 ≠ 0)) ×ˢ
          Finset.range 3,
      ∀ y ∈ ((nonMult3Set k).filter
        (fun a => (2 * a % 3 ^ k) % 3 = 1 ∧ ((2 * a % 3 ^ k - 1) / 3) % 3 ≠ 0)) ×ˢ
          Finset.range 3,
      (2 * x.1 % 3 ^ k - 1) / 3 + x.2 * m = (2 * y.1 % 3 ^ k - 1) / 3 + y.2 * m → x = y := by
    rintro ⟨a, i⟩ ha ⟨b, j⟩ hb hab
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at ha hb
    obtain ⟨⟨haR, ha1, _⟩, hi⟩ := ha
    obtain ⟨⟨hbR, hb1, _⟩, hj⟩ := hb
    have hsa := hσlt a
    have hsb := hσlt b
    have hab' : (2 * a % 3 ^ k - 1) / 3 + i * m = (2 * b % 3 ^ k - 1) / 3 + j * m := hab
    have key : i = j ∧ 2 * a % 3 ^ k = 2 * b % 3 ^ k := by
      interval_cases i <;> interval_cases j <;> omega
    obtain ⟨rfl, hs⟩ := key
    rw [double_mod_injOn k a haR b hbR hs]
  have himg : (((nonMult3Set k).filter
        (fun a => (2 * a % 3 ^ k) % 3 = 1 ∧ ((2 * a % 3 ^ k - 1) / 3) % 3 ≠ 0)) ×ˢ
          Finset.range 3).image (fun x : ℕ × ℕ => (2 * x.1 % 3 ^ k - 1) / 3 + x.2 * m) ⊆
      nonMult3Set k := by
    intro c hc
    obtain ⟨⟨a, i⟩, hx, rfl⟩ := Finset.mem_image.mp hc
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨⟨_, ha1, ha2⟩, hi⟩ := hx
    have hsa := hσlt a
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
    show (2 * a % 3 ^ k - 1) / 3 + i * m < 3 ^ k ∧ ((2 * a % 3 ^ k - 1) / 3 + i * m) % 3 ≠ 0
    interval_cases i <;> omega
  calc 3 * ∑ a ∈ nonMult3Set k, dualM k Q a ≤ _ := hsum1
    _ = ∑ c ∈ (((nonMult3Set k).filter
          (fun a => (2 * a % 3 ^ k) % 3 = 1 ∧ ((2 * a % 3 ^ k - 1) / 3) % 3 ≠ 0)) ×ˢ
            Finset.range 3).image (fun x : ℕ × ℕ => (2 * x.1 % 3 ^ k - 1) / 3 + x.2 * m),
          Q c := (Finset.sum_image (fun x hx y hy h => hg x hx y hy h)).symm
    _ ≤ ∑ c ∈ nonMult3Set k, Q c := Finset.sum_le_sum_of_subset himg

/-- **The mass inequality of the Krasikov–Lagarias `3^k` dual system.** Summing the dual
inequalities `D·Q(a) + E ≤ A·M(a) + B·Q(2a)` of 19F over all residues prime to `3`, with
`a ↦ 2a` a bijection of those residues and each `M` a minimum over three disjoint lifts, gives
`3·D·ΣQ + 3·E·|R| ≤ (A + 3·B)·ΣQ` for every level `k ≥ 2`, every weight vector and every
multiplier choice. -/
theorem krasikov_dual_cert_mass_inequality {k D A B E : ℕ} {Q : ℕ → ℕ} (hk : 2 ≤ k)
    (hdual : ∀ a ∈ nonMult3Set k,
      D * Q a + E ≤ A * dualM k Q a + B * Q ((2 * a) % 3 ^ k)) :
    3 * D * (∑ a ∈ nonMult3Set k, Q a) + 3 * E * (nonMult3Set k).card ≤
      (A + 3 * B) * ∑ a ∈ nonMult3Set k, Q a := by
  have hs := Finset.sum_le_sum hdual
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, nonMult3_double_sum k (by omega) Q] at hs
  have hM := Nat.mul_le_mul_left A (three_mul_sum_dualM_le k hk Q)
  nlinarith [hs, hM]

/-- **Why the `3^k` LP saturates strictly below exponent `1`.** A dual certificate with `E > 0`
forces `3·D < A + 3·B`, and its additive constant is bounded by the excess:
`3·E·|R| ≤ (A + 3·B − 3·D)·ΣQ`. At exponent `1` the scalar constraints are `2·A ≤ 3·D` and
`2·B ≤ D`, which give `A + 3·B ≤ 3·D`: no certificate exists at any level. In terms of the
exponent `α` the excess is `(3/2)^α + 3·2^{−α} − 3`, which vanishes at `α = 1` (and again at
`α = 2`). Wave 21A's `krasikov_lp_all_k_strictly_below_one` proves the full ceiling for all
rational `α ≥ 1`; this is the integer form of its core step. -/
theorem krasikov_lp_saturates_below_exponent_one {k D A B E : ℕ} {Q : ℕ → ℕ} (hk : 2 ≤ k)
    (hE : 0 < E)
    (hdual : ∀ a ∈ nonMult3Set k,
      D * Q a + E ≤ A * dualM k Q a + B * Q ((2 * a) % 3 ^ k)) :
    3 * D < A + 3 * B ∧
    3 * E * (nonMult3Set k).card ≤ (A + 3 * B - 3 * D) * ∑ a ∈ nonMult3Set k, Q a ∧
    ¬ (2 * A ≤ 3 * D ∧ 2 * B ≤ D) := by
  have hmass := krasikov_dual_cert_mass_inequality hk hdual
  have hmem : 1 ∈ nonMult3Set k := by
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.one_lt_pow (by omega) (by decide), by decide⟩
  have hc : 0 < (nonMult3Set k).card := Finset.card_pos.mpr ⟨1, hmem⟩
  have hEc : 0 < 3 * E * (nonMult3Set k).card := by positivity
  have hlt : 3 * D < A + 3 * B := by
    by_contra hle
    have hle' : A + 3 * B ≤ 3 * D := not_lt.mp hle
    have := Nat.mul_le_mul_right (∑ a ∈ nonMult3Set k, Q a) hle'
    omega
  refine ⟨hlt, ?_, fun h => by omega⟩
  rw [Nat.sub_mul]
  omega

/-- **The `k = 11` certificate against the mass inequality.** The 19F multipliers satisfy
`3·D = 3,000,000 < 3,081,706 = A + 3·B`, an excess of `81,706` parts per `3,000,000`, and the
certified table obeys `3 · 55,327 · |R| ≤ 81,706 · ΣQ`. -/
theorem krasikov_cert11_mass_margin :
    3 * 1000000 < 1405777 + 3 * 558643 ∧ 1405777 + 3 * 558643 - 3 * 1000000 = 81706 ∧
    3 * 55327 * (nonMult3Set 11).card ≤ 81706 * ∑ a ∈ nonMult3Set 11, getQ11 a := by
  have h := (krasikov_lp_saturates_below_exponent_one (k := 11) (D := 1000000) (A := 1405777)
    (B := 558643) (E := 55327) (Q := getQ11) (by norm_num) (by norm_num)
    krasikov_lagarias_cert11_verified.2.2.2).2.1
  have e : 1405777 + 3 * 558643 - 3 * 1000000 = 81706 := by norm_num
  rw [e] at h
  exact ⟨by norm_num, e, h⟩

end Strike3

end Collatz.Wave20C

#print axioms Collatz.Wave20C.frozen_definitions_pinned
#print axioms Collatz.Wave20C.trivial_cycle_periodic_points_above_one
#print axioms Collatz.Wave20C.periodic_point_reaching_one_is_trivial
#print axioms Collatz.Wave20C.seventy_three_anchored_to_frozen_iter
#print axioms Collatz.Wave20C.frozen_short_period_is_trivial
#print axioms Collatz.Wave20C.seventy_three_flagship_hypotheses_nonvacuous
#print axioms Collatz.Wave20C.standardPair_32_42_det_two
#print axioms Collatz.Wave20C.nonflat_32_42_neg_v_gap_lt
#print axioms Collatz.Wave20C.bandWord_forces_unit_band
#print axioms Collatz.Wave20C.nonflat_32_42_size_bound_holds_unconditionally
#print axioms Collatz.Wave20C.mixed_sign_32_42_band_strip_bound_is_silent
#print axioms Collatz.Wave20C.nonflat_32_42_sign_only_class_nonempty_and_reaches_convergent
#print axioms Collatz.Wave20C.syrShortCount_multiplier_blind
#print axioms Collatz.Wave20C.chernoff_separation_is_a_threshold_not_a_map
#print axioms Collatz.Wave20C.chernoff_threshold_constants
#print axioms Collatz.Wave20C.escaping_integers_outside_every_nondecreasing_cylinder
#print axioms Collatz.Wave20C.one_is_always_terras_and_korec_bad
#print axioms Collatz.Wave20C.terras_and_korec_bad_counts_eq_one_below_floor
#print axioms Collatz.Wave20C.terrasBadCount_eq_one_iff_conjecture
#print axioms Collatz.Wave20C.terras_korec_bounds_are_trivial_below_thresholds
#print axioms Collatz.Wave20C.korec_exponent_wall
#print axioms Collatz.Wave20C.doubling_gap_forces_odds_gt_1e10
#print axioms Collatz.Wave20C.envelope_families_are_signature_only
#print axioms Collatz.Wave20C.envelope_family_sign_only_witness_and_convergent_member
#print axioms Collatz.Wave20C.reachOneCount_eq_self_below_floor
#print axioms Collatz.Wave20C.reachOneCount_eq_self_iff_conjecture
#print axioms Collatz.Wave20C.duplicate_reach_one_counts_agree
#print axioms Collatz.Wave20C.two_adic_congruences_cannot_separate_rational_cycles
#print axioms Collatz.Wave20C.bohm_sontacchi_trivial_instance
#print axioms Collatz.Wave20C.compressed_cycle_period_ge_246266
#print axioms Collatz.Wave20C.conway_compiled_maps_are_never_the_frozen_map
#print axioms Collatz.Wave20C.krasikov_dual_cert_mass_inequality
#print axioms Collatz.Wave20C.krasikov_lp_saturates_below_exponent_one
#print axioms Collatz.Wave20C.krasikov_cert11_mass_margin
