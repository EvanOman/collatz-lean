import Collatz.Wave12.SimonsDeWegerAndT11Wiring
import Collatz.Theory.RhinWuTwoLogAndHermitePade
import Collatz.Wave12.SignSensitiveTaoAndThinClass
import Collatz.Wave12.UnbalancedBlockAndExactForcing

/-!
# Wave 12D (Red-Team): three strikes on Wave 12

## Strike 1 — multi-circuit Ideal Waring and the circuit-ceiling scaling wall

* `pow_gap_ge_two_pow`: for every `K ∉ {0, 1, 3, 5}` and every `S` with `3^K < 2^S`,
  `3^K + 2^K ≤ 2^S` (a kernel table below `K = 256`, T8's two-log bound above).
  `idealWaring_denominator_unconditional`: the denominator bound that Ideal Waring gives,
  `2^S - 3^K ≥ ⌊(3/2)^K⌋`, holds for every `K ≥ 1` with no hypothesis.
* `multi_circuit_waring_valley_ceiling_unconditional`: the conclusion of Wave 12A's
  `multi_circuit_waring_valley_ceiling` with its Ideal Waring hypothesis removed.
  `strong_valley_ceiling`, `carry_gap_ge_two`: outside `K ∈ {1, 3, 5}` the ceiling holds
  with `2^K` in place of `⌊(3/2)^K⌋` and the carry gap is at least two.
  `t8_valley_ceiling`, `t12_valley_ceiling`: the ceilings T8 and T12 give.
* `DFits`, `DPath`: maximal circuits of `3n+d`. `dpath_cycle_identity`,
  `dpath_waring_ceiling_unconditional`, `dpath_carry_gap_pos`: the same identity, ceiling
  and carry-gap sign for every positive `d`.
* `one_circuit_cofactor_le`: with one circuit, Ideal Waring caps the cofactor by `d`, for
  every `d`. `two_circuit_cofactor_exceeds`: with two circuits the cap fails.
  `waring_blind_countermodels`, `two_circuit_sign_shared`: closed positive paths of `3n+5`
  and `3n+13` with 2, 3 and 6 circuits at which Ideal Waring holds and every fractional
  part is at most `19/32`.
* `Closes`, `closes_fails_of_large`, `closes_implies_lt`, `circuit_ceiling_finite`,
  `closes_of_succ`, `closes_mono_exponent`: the closing inequality of a fixed-base
  exclusion fails for every `m ≥ log(cX)/(ν log B)`, for every exponent `ν > 0`.
  `roth_wall_at_two_pow_71`, `t12_wall_at_two_pow_71`, `t12_actual_constant_closes_nothing`:
  the thresholds 92, 2 and 0 at the floor `2^71`. `scalar_pseudo_cycle`: genuine signatures
  `3^K < 2^S` that pass the reciprocal-valley and height-budget constraints for every
  large `m`.

## Strike 2 — `3n+d` basins and residue filters

* `stepD`, `basinD`; `stepD_gcd`, `basinD_gcd`, `basinD_avoids_bad_primes`: `gcd(n, d)` is an
  orbit invariant. `stepD_mul`, `basinD_root_iff`: multiples of `d` carry a scaled copy of
  the frozen map.
* `resEdge_stepD_iff`, `stepD_closed_contains`: at every modulus prime to `d`, the residue
  graph of `3n+d` is the residue graph of the frozen map relabelled by `r ↦ d r`.
* `tw_count_rules`, `plusD_class_domination`, `plusD_tree_growth`,
  `plusD_basin_class_growth`: every basin of `3n+d` with an odd target `t` prime to 3
  satisfies `2^k ≤ N (count + C)` for its members below `C (2^(log₂ d + 6))^k t` in **every**
  residue class of **every** modulus prime to `d`.
* `plus5_two_basins`, `plus13_two_basins`, `plus11_two_basins`, `plus7_basin`,
  `frozen_root_basin_growth`, `multi_basin_family`: the instances, with disjointness.
* `no_residue_filter_separates`, `plus5_plus13_filter_blind`,
  `plus5_three_properties_not_universal`: no union of residue classes of a modulus prime
  to `d` contains one basin and misses another.
* `stepD23_square_invariant`, `plus23_filter_separates`: for `d = 23` the quadratic
  character modulo 23 is an orbit invariant and separates the cycle through 41 from the
  cycles through 5 and 7, so the coprimality hypothesis cannot be dropped.

## Strike 3 — shadow chaining and multi-switch rigidity

* `shadow_class`, `shadow_lift`, `post_horizon_fair`, `chain_start_unique`,
  `shadow_growth_cap`: a word of length `L` is followed by exactly one residue class modulo
  `2^L`; the first unforced parity alternates over the lifts.
* `ghostSum_replicate`, `periodic_shadow_law`, `periodic_shadow_bit_cost`,
  `periodic_shadow_horizon`, `no_infinite_periodic_shadow`, `periodic_shadow_poly_cap`:
  along `j` periods of a climbing word the affine distance
  `Q(n) = (3^K - 2^L) n + q C(w)` is divisible by `2^(jL)`, is multiplied by exactly
  `3^(jK)/2^(jL)`, and satisfies `Q(y)^5 ≤ Q(n)^8`.
* `mersenne_shadow`, `neg_five_shadow`: equality cases of the bit cost.
* `ghostSum_injective`, `general_rigidity`, `two_site_identity`, `two_site_collision_iff`,
  `two_site_rigidity`, `double_switch_collision`, `switching_rigidity_fails_for_two`,
  `two_switch_witness_reduced`: what survives of Wave 12E's `switching_rigidity` for two
  switches.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

namespace Collatz.Wave12.RedTeam

open Collatz.Theory Collatz.Wave11.ArchimedeanSignAndPadicBaker Collatz.Wave12A

/-! ## Strike 1a. The carry gap is at least two outside `K ∈ {1, 3, 5}` -/

section CarryGap

/-- The least `S` with `3^K < 2^S`, for `K < 256`. -/
def ceilExp (K : ℕ) : ℕ :=
  if 3^K < 2^(K*485/306+1) then K*485/306+1 else K*485/306+2

private theorem small_gap_table : ∀ K < 256, K = 0 ∨ K = 1 ∨ K = 3 ∨ K = 5 ∨
    (2^(ceilExp K - 1) ≤ 3^K ∧ 3^K + 2^K ≤ 2^ceilExp K) := by decide +kernel

private theorem pow_gap_small {K S : ℕ} (hK : K < 256) (h0 : 0 < K) (h1 : K ≠ 1) (h3 : K ≠ 3)
    (h5 : K ≠ 5) (h : 3^K < 2^S) : 3^K + 2^K ≤ 2^S := by
  rcases small_gap_table K hK with e | e | e | e | ⟨lo, hi⟩
  · omega
  · omega
  · omega
  · omega
  · have le : ceilExp K ≤ S := by
      by_contra! hlt
      have : 2^S ≤ 2^(ceilExp K - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact hi.trans (Nat.pow_le_pow_right (by decide) le)

private theorem exp_beats_poly : ∀ K : ℕ, 256 ≤ K → 4 * K^18 * 2^K ≤ 3^K := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => decide +kernel
  | succ K hK ih =>
    have step : 2 * (K+1)^18 ≤ 3 * K^18 := by
      have h1 : (256*(K+1))^18 ≤ (257*K)^18 := Nat.pow_le_pow_left (by omega) 18
      rw [Nat.mul_pow, Nat.mul_pow] at h1
      have h2 : 2 * 257^18 ≤ 3 * 256^18 := by norm_num
      have h3 : 256^18 * (2 * (K+1)^18) ≤ 256^18 * (3 * K^18) :=
        calc 256^18 * (2 * (K+1)^18) = 2 * (256^18 * (K+1)^18) := by ring
          _ ≤ 2 * (257^18 * K^18) := Nat.mul_le_mul_left 2 h1
          _ = (2 * 257^18) * K^18 := by ring
          _ ≤ (3 * 256^18) * K^18 := Nat.mul_le_mul_right _ h2
          _ = 256^18 * (3 * K^18) := by ring
      exact Nat.le_of_mul_le_mul_left h3 (by positivity)
    calc 4 * (K+1)^18 * 2^(K+1) = (2 * (K+1)^18) * (4 * 2^K) := by ring
      _ ≤ (3 * K^18) * (4 * 2^K) := Nat.mul_le_mul_right _ step
      _ = 3 * (4 * K^18 * 2^K) := by ring
      _ ≤ 3 * 3^K := Nat.mul_le_mul_left 3 ih
      _ = 3^(K+1) := by ring

/-- Any lower bound `G` for the two-log gap gives the lower bound `3^K G` for `2^S - 3^K`. -/
theorem denominator_of_gap {K S : ℕ} {G : ℝ} (h : 3^K < 2^S)
    (hG : G ≤ |(S:ℝ) * Real.log 2 - K * Real.log 3|) : (3:ℝ)^K * G ≤ (2:ℝ)^S - 3^K := by
  have hlt : (K:ℝ) * Real.log 3 < S * Real.log 2 := by
    have h' : ((3:ℝ))^K < 2^S := by exact_mod_cast h
    have := Real.log_lt_log (by positivity) h'
    rwa [Real.log_pow, Real.log_pow] at this
  rw [abs_of_pos (by linarith)] at hG
  have e2 : (2:ℝ)^S = Real.exp (S * Real.log 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
  have e3 : (3:ℝ)^K = Real.exp (K * Real.log 3) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
  have hexp : (2:ℝ)^S = 3^K * Real.exp ((S:ℝ) * Real.log 2 - K * Real.log 3) := by
    rw [e2, e3, ← Real.exp_add]
    congr 1
    ring
  have h3K : (0:ℝ) < (3:ℝ)^K := by positivity
  have hge := Real.add_one_le_exp ((S:ℝ) * Real.log 2 - K * Real.log 3)
  have hD : (3:ℝ)^K * ((S:ℝ) * Real.log 2 - K * Real.log 3) ≤ (2:ℝ)^S - 3^K := by
    rw [hexp]
    nlinarith
  exact (mul_le_mul_of_nonneg_left hG h3K.le).trans hD

/-- **T8 as a denominator bound.** For `K ≥ 1` and `3^K < 2^S`,
`3^K log(4/3) ≤ K^18 (2^S - 3^K)`. -/
theorem denominator_t8 {K S : ℕ} (hk : 0 < K) (h : 3^K < 2^S) :
    (3:ℝ)^K * Real.log (4/3) ≤ (K:ℝ)^18 * ((2:ℝ)^S - 3^K) := by
  have g := denominator_of_gap h
    (Collatz.Theory.ChebyshevAndSharpPade.two_log_power_bound_eighteen S K hk)
  have hK18 : (0:ℝ) < (K:ℝ)^18 := by positivity
  calc (3:ℝ)^K * Real.log (4/3) = (K:ℝ)^18 * ((3:ℝ)^K * (Real.log (4/3) / (K:ℝ)^18)) := by
        field_simp
    _ ≤ (K:ℝ)^18 * ((2:ℝ)^S - 3^K) := mul_le_mul_of_nonneg_left g hK18.le

/-- **T12 as a denominator bound.** For `K ≥ 1` and `3^K < 2^S`,
`3^K ≤ e^(3·10^12) K^8.84 (2^S - 3^K)`. -/
theorem denominator_t12 {K S : ℕ} (hk : 0 < K) (h : 3^K < 2^S) :
    (3:ℝ)^K ≤ Real.exp (3 * 10^12) * (K:ℝ)^(221/25 : ℝ) * ((2:ℝ)^S - 3^K) := by
  have g := denominator_of_gap h
    (Collatz.Theory.RhinWuTwoLogAndHermitePade.two_log_power_bound_effective_sub_nine S K hk)
  have hE : 0 < Real.exp (3 * 10^12) * (K:ℝ)^(221/25 : ℝ) :=
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by exact_mod_cast hk) _)
  calc (3:ℝ)^K = Real.exp (3 * 10^12) * (K:ℝ)^(221/25 : ℝ) *
        ((3:ℝ)^K * (1 / (Real.exp (3 * 10^12) * (K:ℝ)^(221/25 : ℝ)))) := by
        field_simp
    _ ≤ Real.exp (3 * 10^12) * (K:ℝ)^(221/25 : ℝ) * ((2:ℝ)^S - 3^K) :=
        mul_le_mul_of_nonneg_left g hE.le

private theorem pow_gap_large {K S : ℕ} (hK : 256 ≤ K) (h : 3^K < 2^S) : 3^K + 2^K ≤ 2^S := by
  have hk : 0 < K := by omega
  have d := denominator_t8 hk h
  have hq : (1:ℝ)/4 ≤ Real.log (4/3) := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 4/3)
    norm_num at this ⊢
    linarith
  have big : (4:ℝ) * (K:ℝ)^18 * 2^K ≤ 3^K := by exact_mod_cast exp_beats_poly K hK
  have hK18 : (0:ℝ) < (K:ℝ)^18 := by positivity
  have h3K : (0:ℝ) < (3:ℝ)^K := by positivity
  have key : (K:ℝ)^18 * (2:ℝ)^K ≤ (K:ℝ)^18 * ((2:ℝ)^S - 3^K) := by
    have : (3:ℝ)^K * (1/4) ≤ (3:ℝ)^K * Real.log (4/3) := mul_le_mul_of_nonneg_left hq h3K.le
    nlinarith
  have fin : (2:ℝ)^K ≤ (2:ℝ)^S - 3^K := le_of_mul_le_mul_left key hK18
  have : ((3^K + 2^K : ℕ) : ℝ) ≤ ((2^S : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast this

/-- **No power of two lies in `(3^K, 3^K + 2^K)` unless `K ∈ {1, 3, 5}`.** -/
theorem pow_gap_ge_two_pow {K S : ℕ} (h0 : 0 < K) (h1 : K ≠ 1) (h3 : K ≠ 3) (h5 : K ≠ 5)
    (h : 3^K < 2^S) : 3^K + 2^K ≤ 2^S := by
  rcases Nat.lt_or_ge K 256 with hK | hK
  · exact pow_gap_small hK h0 h1 h3 h5 h
  · exact pow_gap_large hK h

/-- The three exceptions are genuine: `2^2 - 3`, `2^5 - 3^3` and `2^8 - 3^5` are below
`2`, `2^3` and `2^5`. -/
theorem pow_gap_exceptions :
    3^1 < 2^2 ∧ 2^2 < 3^1 + 2^1 ∧ 3^3 < 2^5 ∧ 2^5 < 3^3 + 2^3 ∧ 3^5 < 2^8 ∧ 2^8 < 3^5 + 2^5 := by
  decide

/-- What Ideal Waring says about a denominator: `2^S - 3^K ≥ ⌊(3/2)^K⌋`. -/
theorem idealWaring_denominator {K S : ℕ} (hw : IdealWaring K) (h : 3^K < 2^S) :
    3^K + 3^K/2^K ≤ 2^S := by
  unfold IdealWaring at hw
  have hdm := Nat.div_add_mod (3^K) (2^K)
  have hKS : K ≤ S := by
    by_contra! hlt
    have a := Nat.pow_le_pow_right (by decide : 0 < 2) hlt.le
    have b := Nat.pow_le_pow_left (by decide : 2 ≤ 3) K
    omega
  have split : 2^S = 2^K * 2^(S-K) := by rw [← pow_add, Nat.add_sub_cancel' hKS]
  have ql : 3^K/2^K < 2^(S-K) := Nat.div_lt_of_lt_mul (split ▸ h)
  have : 2^K * (3^K/2^K + 1) ≤ 2^K * 2^(S-K) := Nat.mul_le_mul_left _ ql
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

/-- The denominator bound of `pow_gap_ge_two_pow` is stronger than the one Ideal Waring
gives, and Ideal Waring holds at the three exceptions. Every use of Ideal Waring as a
denominator bound is therefore unconditional. -/
theorem idealWaring_denominator_unconditional {K S : ℕ} (h0 : 0 < K) (h : 3^K < 2^S) :
    3^K + 3^K/2^K ≤ 2^S := by
  by_cases h1 : K = 1
  · subst h1; exact idealWaring_denominator (by unfold IdealWaring; decide) h
  by_cases h3 : K = 3
  · subst h3; exact idealWaring_denominator (by unfold IdealWaring; decide) h
  by_cases h5 : K = 5
  · subst h5; exact idealWaring_denominator (by unfold IdealWaring; decide) h
  have g := pow_gap_ge_two_pow h0 h1 h3 h5 h
  have q : 3^K/2^K ≤ 2^K := by
    apply Nat.div_le_of_le_mul
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) K
  omega

end CarryGap

/-! ## Strike 1b. Circuits of `3n+d` and the unconditional ceiling -/

section DCircuits

/-- A maximal circuit of the shortcut `3n+d` map from the valley `x` to the valley `y`:
`x + d = 2^rise a` and `2^fall y + d = 3^rise a`. -/
def DFits (d : ℕ) (c : Circuit) (x y : ℕ) : Prop :=
  ∃ a : ℕ, 0 < c.rise ∧ 0 < c.fall ∧ x + d = 2^c.rise * a ∧
    2^c.fall * y + d = 3^c.rise * a ∧ y % 2 = 1

/-- Consecutive circuits of `3n+d`. -/
inductive DPath (d : ℕ) : ℕ → List Circuit → ℕ → Prop
  | nil (n : ℕ) : DPath d n [] n
  | cons {x y z : ℕ} {c : Circuit} {cs : List Circuit} :
      DFits d c x y → DPath d y cs z → DPath d x (c :: cs) z

theorem dfits_one_iff {c : Circuit} {x y : ℕ} : DFits 1 c x y ↔ c.Fits x y := Iff.rfl

theorem dpath_one_iff {x y : ℕ} {cs : List Circuit} : DPath 1 x cs y ↔ CircuitPath x cs y := by
  constructor
  · intro h
    induction h with
    | nil n => exact .nil n
    | cons f _ ih => exact .cons (dfits_one_iff.mp f) ih
  · intro h
    induction h with
    | nil n => exact .nil n
    | cons f _ ih => exact .cons (dfits_one_iff.mpr f) ih

theorem DFits.affine {d : ℕ} {c : Circuit} {x y : ℕ} (h : DFits d c x y) :
    (2:ℤ)^(c.rise + c.fall) * ((y:ℤ) + d) =
      3^c.rise * ((x:ℤ) + d) + d * (2^c.rise * (2^c.fall - 1)) := by
  obtain ⟨a, _, _, hx, hy, _⟩ := h
  have hx' : (x:ℤ) + d = 2^c.rise * a := by exact_mod_cast hx
  have hy' : (2:ℤ)^c.fall * y + d = 3^c.rise * a := by exact_mod_cast hy
  rw [pow_add]
  linear_combination (2:ℤ)^c.rise * hy' - (3:ℤ)^c.rise * hx'

/-- The open-path identity: `2^S (y+d) = 3^K (x+d) + d F(cs)`. -/
theorem DPath.identity {d x y : ℕ} {cs : List Circuit} (h : DPath d x cs y) :
    (2:ℤ)^circuitSteps cs * ((y:ℤ) + d) =
      3^circuitOdds cs * ((x:ℤ) + d) + d * (circuitFallSum cs : ℤ) := by
  induction h with
  | nil n => simp [circuitSteps, circuitOdds, circuitFallSum]
  | @cons x y z c cs f _ ih =>
    have he := f.affine
    have hsteps : circuitSteps (c :: cs) = (c.rise + c.fall) + circuitSteps cs := rfl
    have hodds : circuitOdds (c :: cs) = c.rise + circuitOdds cs := rfl
    have h1f : 1 ≤ 2^c.fall := Nat.one_le_two_pow
    rw [hsteps, hodds]
    simp only [circuitFallSum]
    push_cast [Nat.cast_sub h1f]
    rw [pow_add (2:ℤ) (c.rise + c.fall), pow_add (3:ℤ) c.rise]
    linear_combination (2:ℤ)^(c.rise + c.fall) * ih + (3:ℤ)^circuitOdds cs * he

/-- **Cycle identity for `3n+d`:** `(2^S - 3^K)(x + d) = d F(cs)`. -/
theorem dpath_cycle_identity {d x : ℕ} {cs : List Circuit} (h : DPath d x cs x) :
    ((2:ℤ)^circuitSteps cs - 3^circuitOdds cs) * ((x:ℤ) + d) = d * (circuitFallSum cs : ℤ) := by
  linear_combination h.identity

theorem dpath_fallSum_pos {d x y : ℕ} {cs : List Circuit} (h : DPath d x cs y) (ne : cs ≠ []) :
    0 < circuitFallSum cs ∧ 0 < circuitOdds cs := by
  cases h with
  | nil => exact absurd rfl ne
  | @cons x y z c cs f _ =>
    obtain ⟨_, hk, hl, _⟩ := f
    have two : 2 ≤ 2^c.fall := Nat.pow_le_pow_right (by decide : 0 < 2) hl
    have hodds : circuitOdds (c :: cs) = c.rise + circuitOdds cs := rfl
    refine ⟨?_, by omega⟩
    simp only [circuitFallSum]
    have : 0 < 3^circuitOdds cs * 2^c.rise * (2^c.fall - 1) :=
      Nat.mul_pos (by positivity) (by omega)
    omega

/-- A closed positive path of `3n+d` has `3^K < 2^S`. -/
theorem dpath_sign {d x : ℕ} {cs : List Circuit} (hd : 0 < d) (h : DPath d x cs x)
    (ne : cs ≠ []) : 3^circuitOdds cs < 2^circuitSteps cs := by
  have id := dpath_cycle_identity h
  have F := (dpath_fallSum_pos h ne).1
  have rhs : (0:ℤ) < d * (circuitFallSum cs : ℤ) := by positivity
  have xd : (0:ℤ) < (x:ℤ) + d := by positivity
  have : (0:ℤ) < (2:ℤ)^circuitSteps cs - 3^circuitOdds cs := by
    by_contra! hle
    nlinarith
  have : ((3^circuitOdds cs : ℕ) : ℤ) < ((2^circuitSteps cs : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast this

/-- **The Waring ceiling without Ideal Waring, for every `d`.** On a nonempty closed path
of `3n+d`, `⌊(3/2)^K⌋ (x + d) ≤ d F(cs)`. -/
theorem dpath_waring_ceiling_unconditional {d x : ℕ} {cs : List Circuit} (hd : 0 < d)
    (h : DPath d x cs x) (ne : cs ≠ []) :
    3^circuitOdds cs/2^circuitOdds cs * (x + d) ≤ d * circuitFallSum cs := by
  have lt := dpath_sign hd h ne
  have den := idealWaring_denominator_unconditional (dpath_fallSum_pos h ne).2 lt
  have id := dpath_cycle_identity h
  generalize 3^circuitOdds cs/2^circuitOdds cs = q at den ⊢
  have den' : (q : ℤ) ≤ (2:ℤ)^circuitSteps cs - 3^circuitOdds cs := by
    have : ((3^circuitOdds cs + q : ℕ) : ℤ) ≤ ((2^circuitSteps cs : ℕ) : ℤ) := by
      exact_mod_cast den
    push_cast at this
    linarith
  have xd : (0:ℤ) ≤ (x:ℤ) + d := by positivity
  have := mul_le_mul_of_nonneg_right den' xd
  zify
  linarith

/-- **The strong ceiling.** Outside `K ∈ {1, 3, 5}`, `2^K (x + d) ≤ d F(cs)`. -/
theorem dpath_strong_ceiling {d x : ℕ} {cs : List Circuit} (hd : 0 < d)
    (h : DPath d x cs x) (ne : cs ≠ []) (h1 : circuitOdds cs ≠ 1) (h3 : circuitOdds cs ≠ 3)
    (h5 : circuitOdds cs ≠ 5) :
    2^circuitOdds cs * (x + d) ≤ d * circuitFallSum cs := by
  have lt := dpath_sign hd h ne
  have den := pow_gap_ge_two_pow (dpath_fallSum_pos h ne).2 h1 h3 h5 lt
  have id := dpath_cycle_identity h
  have den' : (2:ℤ)^circuitOdds cs ≤ (2:ℤ)^circuitSteps cs - 3^circuitOdds cs := by
    have : ((3^circuitOdds cs + 2^circuitOdds cs : ℕ) : ℤ) ≤
        ((2^circuitSteps cs : ℕ) : ℤ) := by exact_mod_cast den
    push_cast at this
    linarith
  have xd : (0:ℤ) ≤ (x:ℤ) + d := by positivity
  have := mul_le_mul_of_nonneg_right den' xd
  zify
  linarith

/-- **Wave 12A's `multi_circuit_waring_valley_ceiling` with its hypothesis removed.** -/
theorem multi_circuit_waring_valley_ceiling_unconditional {x : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (ne : cs ≠ []) :
    3^circuitOdds cs/2^circuitOdds cs*(x+1) ≤ circuitFallSum cs := by
  simpa using dpath_waring_ceiling_unconditional (by decide : 0 < 1) (dpath_one_iff.mpr p) ne

/-- The frozen-map form of the strong ceiling. -/
theorem strong_valley_ceiling {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (h1 : circuitOdds cs ≠ 1) (h3 : circuitOdds cs ≠ 3)
    (h5 : circuitOdds cs ≠ 5) :
    2^circuitOdds cs*(x+1) ≤ circuitFallSum cs := by
  simpa using dpath_strong_ceiling (by decide : 0 < 1) (dpath_one_iff.mpr p) ne h1 h3 h5

/-- The carry gap `g = 2^(S-K) - ⌊(3/2)^K⌋` of Wave 12A is at least two outside
`K ∈ {1, 3, 5}`; Ideal Waring is only consulted when `g = 1`. -/
theorem carry_gap_ge_two {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (h1 : circuitOdds cs ≠ 1) (h3 : circuitOdds cs ≠ 3) (h5 : circuitOdds cs ≠ 5) :
    2 ≤ 2^(circuitSteps cs-circuitOdds cs) - 3^circuitOdds cs/2^circuitOdds cs := by
  obtain ⟨ks, ql, _⟩ := multi_circuit_carry_gap p ne
  have dp := dpath_one_iff.mpr p
  have lt := dpath_sign (by decide : 0 < 1) dp ne
  have den := pow_gap_ge_two_pow (dpath_fallSum_pos dp ne).2 h1 h3 h5 lt
  have split : 2^circuitSteps cs = 2^circuitOdds cs*2^(circuitSteps cs-circuitOdds cs) := by
    rw [← pow_add, Nat.add_sub_cancel' ks]
  have hdm := Nat.div_add_mod (3^circuitOdds cs) (2^circuitOdds cs)
  have rpos : 0 < 3^circuitOdds cs % 2^circuitOdds cs := by
    have hK := (dpath_fallSum_pos dp ne).2
    have odd3 : 3^circuitOdds cs % 2 = 1 := by
      rw [Nat.pow_mod]; simp
    by_contra! z
    have z0 : 3^circuitOdds cs % 2^circuitOdds cs = 0 := by omega
    have dv : 2 ∣ 3^circuitOdds cs :=
      (dvd_pow_self 2 hK.ne').trans (Nat.dvd_of_mod_eq_zero z0)
    omega
  by_contra! hlt
  have le : 2^(circuitSteps cs-circuitOdds cs) ≤ 3^circuitOdds cs/2^circuitOdds cs + 1 := by
    omega
  have := Nat.mul_le_mul_left (2^circuitOdds cs) le
  rw [Nat.mul_add, Nat.mul_one, ← split] at this
  omega

/-- **T8 valley ceiling.** `3^K log(4/3) (x + d) ≤ K^18 d F(cs)`: sharper than the Waring
ceiling by the factor `2^K log(4/3) / K^18`. -/
theorem t8_valley_ceiling {d x : ℕ} {cs : List Circuit} (hd : 0 < d) (h : DPath d x cs x)
    (ne : cs ≠ []) :
    (3:ℝ)^circuitOdds cs * Real.log (4/3) * ((x:ℝ) + d) ≤
      (circuitOdds cs : ℝ)^18 * (d * (circuitFallSum cs : ℝ)) := by
  have lt := dpath_sign hd h ne
  have den := denominator_t8 (dpath_fallSum_pos h ne).2 lt
  have id := dpath_cycle_identity h
  have idR : ((2:ℝ)^circuitSteps cs - 3^circuitOdds cs) * ((x:ℝ) + d) =
      d * (circuitFallSum cs : ℝ) := by exact_mod_cast id
  have xd : (0:ℝ) ≤ (x:ℝ) + d := by positivity
  have := mul_le_mul_of_nonneg_right den xd
  calc (3:ℝ)^circuitOdds cs * Real.log (4/3) * ((x:ℝ) + d)
      ≤ (circuitOdds cs : ℝ)^18 * ((2:ℝ)^circuitSteps cs - 3^circuitOdds cs) * ((x:ℝ) + d) := this
    _ = (circuitOdds cs : ℝ)^18 * (d * (circuitFallSum cs : ℝ)) := by rw [mul_assoc, idR]

/-- **T12 valley ceiling.** `3^K (x + d) ≤ e^(3·10^12) K^8.84 d F(cs)`. -/
theorem t12_valley_ceiling {d x : ℕ} {cs : List Circuit} (hd : 0 < d) (h : DPath d x cs x)
    (ne : cs ≠ []) :
    (3:ℝ)^circuitOdds cs * ((x:ℝ) + d) ≤
      Real.exp (3 * 10^12) * (circuitOdds cs : ℝ)^(221/25 : ℝ) *
        (d * (circuitFallSum cs : ℝ)) := by
  have lt := dpath_sign hd h ne
  have den := denominator_t12 (dpath_fallSum_pos h ne).2 lt
  have id := dpath_cycle_identity h
  have idR : ((2:ℝ)^circuitSteps cs - 3^circuitOdds cs) * ((x:ℝ) + d) =
      d * (circuitFallSum cs : ℝ) := by exact_mod_cast id
  have xd : (0:ℝ) ≤ (x:ℝ) + d := by positivity
  calc (3:ℝ)^circuitOdds cs * ((x:ℝ) + d)
      ≤ Real.exp (3 * 10^12) * (circuitOdds cs : ℝ)^(221/25 : ℝ) *
          ((2:ℝ)^circuitSteps cs - 3^circuitOdds cs) * ((x:ℝ) + d) :=
        mul_le_mul_of_nonneg_right den xd
    _ = Real.exp (3 * 10^12) * (circuitOdds cs : ℝ)^(221/25 : ℝ) *
          (d * (circuitFallSum cs : ℝ)) := by rw [mul_assoc, idR]

/-- **The carry-gap sign is shared by every positive `d`.** On a closed path of `3n+d` the
power `2^(S-K)` lies strictly above `⌊(3/2)^K⌋`, exactly as Wave 12A proves for `d = 1`.
The sign separates `3n+1` from `3n-1`, not from `3n+d`. -/
theorem dpath_carry_gap_pos {d x : ℕ} {cs : List Circuit} (hd : 0 < d) (h : DPath d x cs x)
    (ne : cs ≠ []) :
    circuitOdds cs ≤ circuitSteps cs ∧
    3^circuitOdds cs/2^circuitOdds cs < 2^(circuitSteps cs - circuitOdds cs) := by
  have lt := dpath_sign hd h ne
  have ks : circuitOdds cs ≤ circuitSteps cs := by
    by_contra! hlt
    have a := Nat.pow_le_pow_right (by decide : 0 < 2) hlt.le
    have b := Nat.pow_le_pow_left (by decide : 2 ≤ 3) (circuitOdds cs)
    omega
  refine ⟨ks, Nat.div_lt_of_lt_mul ?_⟩
  rw [← pow_add, Nat.add_sub_cancel' ks]
  exact lt

end DCircuits

/-! ## Strike 1c. One circuit against two: where the Waring cap stops -/

section Countermodels

/-- **One circuit, any `d`.** Ideal Waring at the rise caps the cofactor of a one-circuit
cycle of `3n+d` by `d`: `x + d ≤ 2^rise d`. For `d = 1` this is the trivial cycle. -/
theorem one_circuit_cofactor_le {d : ℕ} {c : Circuit} {x : ℕ} (hd : 0 < d)
    (f : DFits d c x x) (hw : IdealWaring c.rise) : x + d ≤ 2^c.rise * d := by
  obtain ⟨a, hk, hl, hx, hy, _⟩ := f
  unfold IdealWaring at hw
  have hdm := Nat.div_add_mod (3^c.rise) (2^c.rise)
  by_contra! hgt
  have da : d < a := by
    rw [hx] at hgt
    exact Nat.lt_of_mul_lt_mul_left hgt
  have two : 2 ≤ 2^c.fall := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  generalize 3^c.rise / 2^c.rise = q at hw hdm
  generalize 3^c.rise % 2^c.rise = r at hw hdm
  generalize 3^c.rise = T at hy hdm
  generalize 2^c.rise = A at hx hw hdm
  generalize 2^c.fall = L at hy two
  have hxZ : (x:ℤ) + d = A * a := by exact_mod_cast hx
  have hyZ : (L:ℤ) * x + d = T * a := by exact_mod_cast hy
  have hdmZ : (A:ℤ) * q + r = T := by exact_mod_cast hdm
  have hwZ : (r:ℤ) + q ≤ A := by exact_mod_cast hw
  have daZ : (d:ℤ) + 1 ≤ a := by exact_mod_cast da
  have twoZ : (2:ℤ) ≤ L := by exact_mod_cast two
  have dZ : (1:ℤ) ≤ d := by exact_mod_cast hd
  have rZ : (0:ℤ) ≤ r := by positivity
  have qZ : (0:ℤ) ≤ q := by positivity
  have key : (A:ℤ) * L * a + d = T * a + L * d := by linear_combination hyZ - (L:ℤ) * hxZ
  have E1 : (A:ℤ) * L + 1 < T + L := by
    by_contra! h
    have h1 : ((L:ℤ) - 1) * a ≤ ((A:ℤ) * L - T) * a :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : ((L:ℤ) - 1) * d < ((L:ℤ) - 1) * a :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    nlinarith
  have TL : (T:ℤ) < A * L := by
    by_contra! h
    have h1 : ((A:ℤ) * L - T) * a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have h2 : (0:ℤ) < ((L:ℤ) - 1) * d := mul_pos (by linarith) (by linarith)
    nlinarith
  have A1 : (1:ℤ) ≤ A := by nlinarith
  have qL : (q:ℤ) + 1 ≤ L := by
    by_contra! h
    have : (A:ℤ) * L ≤ A * q := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have : ((q:ℤ) + 1) * (A - 1) ≤ L * (A - 1) := mul_le_mul_of_nonneg_right qL (by linarith)
  nlinarith

private theorem dfits_of (d : ℕ) (c : Circuit) (x y a : ℕ) (hk : 0 < c.rise)
    (hl : 0 < c.fall) (hx : x + d = 2^c.rise * a) (hy : 2^c.fall * y + d = 3^c.rise * a)
    (ho : y % 2 = 1) : DFits d c x y := ⟨a, hk, hl, hx, hy, ho⟩

local macro "fit% " d:term:max c:term:max x:term:max y:term:max a:term:max : term =>
  `(dfits_of $d $c $x $y $a (by decide) (by decide) (by decide) (by decide) (by decide))

/-- `3n+5`, two circuits: `23 → 29 → 23`. -/
theorem plus5_two_circuit_cycle : DPath 5 23 [⟨2,1⟩, ⟨1,1⟩] 23 :=
  .cons (fit% 5 ⟨2,1⟩ 23 29 7) (.cons (fit% 5 ⟨1,1⟩ 29 23 17) (.nil 23))

/-- `3n+13`, two circuits: `251 → 439 → 251`, first cofactor `33 > 13`. -/
theorem plus13_two_circuit_cycle : DPath 13 251 [⟨3,1⟩, ⟨2,2⟩] 251 :=
  .cons (fit% 13 ⟨3,1⟩ 251 439 33) (.cons (fit% 13 ⟨2,2⟩ 439 251 113) (.nil 251))

/-- `3n+13`, two circuits: `341 → 259 → 341`, first cofactor `177 > 13²`. -/
theorem plus13_two_circuit_cycle' : DPath 13 341 [⟨1,1⟩, ⟨4,2⟩] 341 :=
  .cons (fit% 13 ⟨1,1⟩ 341 259 177) (.cons (fit% 13 ⟨4,2⟩ 259 341 17) (.nil 341))

/-- `3n+13`, three circuits: `283 → 493 → 373 → 283`. -/
theorem plus13_three_circuit_cycle : DPath 13 283 [⟨3,1⟩, ⟨1,1⟩, ⟨1,1⟩] 283 :=
  .cons (fit% 13 ⟨3,1⟩ 283 493 37) (.cons (fit% 13 ⟨1,1⟩ 493 373 253)
    (.cons (fit% 13 ⟨1,1⟩ 373 283 193) (.nil 283)))

/-- `3n+5`, six circuits: the cycle through `187`. -/
theorem plus5_six_circuit_cycle :
    DPath 5 187 [⟨6,1⟩, ⟨3,1⟩, ⟨2,1⟩, ⟨1,2⟩, ⟨1,1⟩, ⟨4,4⟩] 187 :=
  .cons (fit% 5 ⟨6,1⟩ 187 1091 3) (.cons (fit% 5 ⟨3,1⟩ 1091 1847 137)
    (.cons (fit% 5 ⟨2,1⟩ 1847 2081 463) (.cons (fit% 5 ⟨1,2⟩ 2081 781 1043)
      (.cons (fit% 5 ⟨1,1⟩ 781 587 393) (.cons (fit% 5 ⟨4,4⟩ 587 187 37) (.nil 187))))))

/-- **Two circuits break the cap.** In `3n+13` the two-circuit cycle through `341` has
`341 + 13 = 2 · 177` with cofactor `177 > 13`, while Ideal Waring holds at `K = 5` and at
both rises. No statement "Ideal Waring caps the first cofactor by `d`" survives `m = 2`. -/
theorem two_circuit_cofactor_exceeds :
    DPath 13 341 [⟨1,1⟩, ⟨4,2⟩] 341 ∧ 341 + 13 = 2^1 * 177 ∧ 13 * 13 < 177 ∧
    IdealWaring 5 ∧ IdealWaring 1 ∧ IdealWaring 4 := by
  refine ⟨plus13_two_circuit_cycle', by decide, by decide, ?_, ?_, ?_⟩ <;>
    (unfold IdealWaring; decide)

private theorem fract_val (K r : ℕ) (h : 3^K % 2^K = r) :
    Int.fract ((3/2:ℝ)^K) = (r:ℝ)/2^K := by
  rw [fract_three_halves_pow, h]

/-- **Countermodels with every fractional part far from 1.** Closed positive paths with
2, 3 and 6 circuits in `3n+5` and `3n+13`. Ideal Waring holds at each total `K`
(3, 5, 17), the fractional parts of `(3/2)^K` are `3/8`, `19/32`, `34243/131072`, and the
fractional part of `(3/2)^k` at every rise `k ∈ {1, 2, 3, 4, 6}` is at most `1/2`. -/
theorem waring_blind_countermodels :
    (DPath 5 23 [⟨2,1⟩, ⟨1,1⟩] 23 ∧ IdealWaring 3 ∧ Int.fract ((3/2:ℝ)^3) = 3/8) ∧
    (DPath 13 251 [⟨3,1⟩, ⟨2,2⟩] 251 ∧ DPath 13 283 [⟨3,1⟩, ⟨1,1⟩, ⟨1,1⟩] 283 ∧
      IdealWaring 5 ∧ Int.fract ((3/2:ℝ)^5) = 19/32) ∧
    (DPath 5 187 [⟨6,1⟩, ⟨3,1⟩, ⟨2,1⟩, ⟨1,2⟩, ⟨1,1⟩, ⟨4,4⟩] 187 ∧ IdealWaring 17 ∧
      Int.fract ((3/2:ℝ)^17) = 34243/131072) ∧
    (Int.fract ((3/2:ℝ)^1) = 1/2 ∧ Int.fract ((3/2:ℝ)^2) = 1/4 ∧
      Int.fract ((3/2:ℝ)^4) = 1/16 ∧ Int.fract ((3/2:ℝ)^6) = 25/64) := by
  refine ⟨⟨plus5_two_circuit_cycle, by unfold IdealWaring; decide, ?_⟩,
    ⟨plus13_two_circuit_cycle, plus13_three_circuit_cycle, by unfold IdealWaring; decide, ?_⟩,
    ⟨plus5_six_circuit_cycle, by unfold IdealWaring; decide, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [fract_val 3 3 (by decide)]; norm_num
  · rw [fract_val 5 19 (by decide)]; norm_num
  · rw [fract_val 17 34243 (by decide)]; norm_num
  · rw [fract_val 1 1 (by decide)]; norm_num
  · rw [fract_val 2 1 (by decide)]; norm_num
  · rw [fract_val 4 1 (by decide)]; norm_num
  · rw [fract_val 6 25 (by decide)]; norm_num

/-- The unconditional ceiling is consistent with all of these cycles, so it excludes none
of them: on each, `⌊(3/2)^K⌋ (x + d) ≤ d F(cs)` holds as it must. -/
theorem ceiling_holds_on_countermodels :
    3^3/2^3 * (23 + 5) ≤ 5 * circuitFallSum [⟨2,1⟩, ⟨1,1⟩] ∧
    3^5/2^5 * (251 + 13) ≤ 13 * circuitFallSum [⟨3,1⟩, ⟨2,2⟩] ∧
    3^5/2^5 * (283 + 13) ≤ 13 * circuitFallSum [⟨3,1⟩, ⟨1,1⟩, ⟨1,1⟩] :=
  ⟨dpath_waring_ceiling_unconditional (by decide) plus5_two_circuit_cycle (by simp),
   dpath_waring_ceiling_unconditional (by decide) plus13_two_circuit_cycle (by simp),
   dpath_waring_ceiling_unconditional (by decide) plus13_three_circuit_cycle (by simp)⟩

/-- The two-circuit cycles of `3n+5` and `3n+13` have carry gap `+1`, on the same side as
the positive branch of Wave 12A's `two_circuit_sign_breaking`. -/
theorem two_circuit_sign_shared :
    (DPath 5 23 [⟨2,1⟩, ⟨1,1⟩] 23 ∧ 2^(1+1) - 3^3/2^3 = 1) ∧
    (DPath 13 251 [⟨3,1⟩, ⟨2,2⟩] 251 ∧ 2^(1+2) - 3^5/2^5 = 1) :=
  ⟨⟨plus5_two_circuit_cycle, by decide⟩, ⟨plus13_two_circuit_cycle, by decide⟩⟩

end Countermodels

/-! ## Strike 1d. The scaling wall of fixed-base circuit exclusions -/

section ScalingWall

/-- The closing inequality of a fixed-base `m`-circuit exclusion at valley floor `X`.
Inputs: a two-log bound `c / K^ν ≤ S log 2 - K log 3`, the reciprocal-valley bound
`S log 2 - K log 3 < m / X`, and an open-path budget `K ≤ B^m log₂ X`. The three combine
to a contradiction exactly when `m (B^m log₂ X)^ν < c X`. -/
def Closes (ν c B X : ℝ) (m : ℕ) : Prop := (m:ℝ) * (B^m * Real.logb 2 X)^ν < c * X

private theorem one_le_logb {X : ℝ} (hX : 2 ≤ X) : 1 ≤ Real.logb 2 X := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
  simpa using hX

/-- **The wall.** For every exponent `ν > 0`, constant `c > 0`, base `B > 1` and floor
`X ≥ 2`, the closing inequality fails at every `m ≥ log(cX) / (ν log B)`. -/
theorem closes_fails_of_large {ν c B X : ℝ} (hν : 0 < ν) (hc : 0 < c) (hB : 1 < B)
    (hX : 2 ≤ X) {m : ℕ} (hm : 1 ≤ m) (h : Real.log (c*X) / (ν * Real.log B) ≤ m) :
    ¬ Closes ν c B X m := by
  unfold Closes
  rw [not_lt]
  have hlogB : 0 < Real.log B := Real.log_pos hB
  have h1 : Real.log (c*X) ≤ m * (ν * Real.log B) := (div_le_iff₀ (by positivity)).mp h
  have hb := one_le_logb hX
  have hBm : 0 < B^m := by positivity
  have hcX : 0 < c * X := by positivity
  have h2 : (B^m)^ν ≤ (B^m * Real.logb 2 X)^ν :=
    Real.rpow_le_rpow hBm.le (le_mul_of_one_le_right hBm.le hb) hν.le
  have h3 : c * X ≤ (B^m)^ν := by
    rw [← Real.exp_log hcX, ← Real.exp_log (Real.rpow_pos_of_pos hBm ν), Real.log_rpow hBm,
      Real.log_pow]
    exact Real.exp_le_exp.mpr (by linarith)
  have hpos : 0 ≤ (B^m * Real.logb 2 X)^ν := Real.rpow_nonneg (by positivity) _
  calc c * X ≤ (B^m)^ν := h3
    _ ≤ (B^m * Real.logb 2 X)^ν := h2
    _ ≤ m * (B^m * Real.logb 2 X)^ν := le_mul_of_one_le_left hpos (by exact_mod_cast hm)

/-- Every closing `m ≥ 1` lies strictly below `log(cX) / (ν log B)`. -/
theorem closes_implies_lt {ν c B X : ℝ} (hν : 0 < ν) (hc : 0 < c) (hB : 1 < B)
    (hX : 2 ≤ X) {m : ℕ} (hm : 1 ≤ m) (h : Closes ν c B X m) :
    (m:ℝ) < Real.log (c*X) / (ν * Real.log B) := by
  by_contra! hle
  exact closes_fails_of_large hν hc hB hX hm hle h

/-- **A finite circuit ceiling for every exponent.** -/
theorem circuit_ceiling_finite {ν c B X : ℝ} (hν : 0 < ν) (hc : 0 < c) (hB : 1 < B)
    (hX : 2 ≤ X) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ¬ Closes ν c B X m := by
  refine ⟨max 1 ⌈Real.log (c*X) / (ν * Real.log B)⌉₊, fun m hm => ?_⟩
  refine closes_fails_of_large hν hc hB hX (le_trans (le_max_left _ _) hm) ?_
  exact (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hm)

/-- The closing set is an initial segment: closing at `m + 1` implies closing at `m`. -/
theorem closes_of_succ {ν c B X : ℝ} (hν : 0 < ν) (hB : 1 < B) (hX : 2 ≤ X) {m : ℕ}
    (h : Closes ν c B X (m+1)) : Closes ν c B X m := by
  unfold Closes at h ⊢
  have hb := one_le_logb hX
  have hBm : 0 < B^m := by positivity
  have hle : B^m * Real.logb 2 X ≤ B^(m+1) * Real.logb 2 X := by
    have : B^m ≤ B^(m+1) := pow_le_pow_right₀ hB.le (Nat.le_succ m)
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have hr : (B^m * Real.logb 2 X)^ν ≤ (B^(m+1) * Real.logb 2 X)^ν :=
    Real.rpow_le_rpow (by positivity) hle hν.le
  have hp : 0 ≤ (B^m * Real.logb 2 X)^ν := Real.rpow_nonneg (by positivity) _
  have hm : (m:ℝ) ≤ ((m+1 : ℕ) : ℝ) := by push_cast; linarith
  calc (m:ℝ) * (B^m * Real.logb 2 X)^ν
      ≤ ((m+1 : ℕ) : ℝ) * (B^(m+1) * Real.logb 2 X)^ν :=
        mul_le_mul hm hr hp (by positivity)
    _ < c * X := h

/-- A better two-log exponent can only enlarge the closing set; by `closes_implies_lt`
the set still ends before `log(cX) / (ν log B)`. -/
theorem closes_mono_exponent {ν ν' c B X : ℝ} (hνν : ν ≤ ν') (hB : 1 < B) (hX : 2 ≤ X)
    {m : ℕ} (h : Closes ν' c B X m) : Closes ν c B X m := by
  unfold Closes at h ⊢
  have hb := one_le_logb hX
  have hBm : 1 ≤ B^m := one_le_pow₀ hB.le
  have h1 : 1 ≤ B^m * Real.logb 2 X := by nlinarith
  have := Real.rpow_le_rpow_of_exponent_le h1 hνν
  have hm : (0:ℝ) ≤ m := by positivity
  nlinarith

private theorem logb_two_pow (n : ℕ) : Real.logb 2 ((2:ℝ)^n) = n := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  ring

private theorem rpow_div_lt {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) {p q : ℕ} (hq : 0 < q)
    (h : t^p < s^q) : t^((p:ℝ)/q) < s := by
  have e1 : t^((p:ℝ)/q) = (t^p)^((q:ℝ)⁻¹) := by
    rw [div_eq_mul_inv, Real.rpow_mul ht, Real.rpow_natCast]
  rw [e1, ← Real.pow_rpow_inv_natCast hs hq.ne']
  exact Real.rpow_lt_rpow (by positivity) h (by positivity)

private theorem rpow_div_ge {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) {p q : ℕ} (hq : 0 < q)
    (h : s^q ≤ t^p) : s ≤ t^((p:ℝ)/q) := by
  have e1 : t^((p:ℝ)/q) = (t^p)^((q:ℝ)⁻¹) := by
    rw [div_eq_mul_inv, Real.rpow_mul ht, Real.rpow_natCast]
  rw [e1, ← Real.pow_rpow_inv_natCast hs hq.ne']
  exact Real.rpow_le_rpow (by positivity) h (by positivity)

/-- **Roth-type exponent at the `2^71` floor.** With exponent `ν = 1`, unit constant and
Wave 12A's base `1.54812`, the closing inequality holds at `m = 92` and fails at `m = 93`. -/
theorem roth_wall_at_two_pow_71 :
    Closes 1 1 (154812/100000) (2^71) 92 ∧ ¬ Closes 1 1 (154812/100000) (2^71) 93 := by
  unfold Closes
  rw [logb_two_pow]
  simp only [Real.rpow_one]
  constructor <;> norm_num

/-- **T12's exponent at the `2^71` floor.** With `ν = 8.84`, unit constant and base
`1.54812`, the closing inequality holds at `m = 2` and fails at `m = 3`. -/
theorem t12_wall_at_two_pow_71 :
    Closes (221/25) 1 (154812/100000) (2^71) 2 ∧
    ¬ Closes (221/25) 1 (154812/100000) (2^71) 3 := by
  unfold Closes
  rw [logb_two_pow]
  have e : (221/25:ℝ) = ((221:ℕ):ℝ)/((25:ℕ):ℝ) := by norm_num
  rw [e]
  constructor
  · have := rpow_div_lt (t := (154812/100000:ℝ)^2 * (71:ℕ)) (s := 2^70) (by positivity)
      (by positivity) (p := 221) (q := 25) (by decide) (by norm_num)
    norm_num at this ⊢
    linarith
  · have := rpow_div_ge (t := (154812/100000:ℝ)^3 * (71:ℕ)) (s := 2^71/3) (by positivity)
      (by positivity) (p := 221) (q := 25) (by decide) (by norm_num)
    norm_num at this ⊢
    linarith

/-- **T12 with its own constant.** With `ν = 8.84` and T12's constant `e^(-3·10^12)`, the
closing inequality fails at the `2^71` floor for every `m ≥ 1`. -/
theorem t12_actual_constant_closes_nothing {m : ℕ} (hm : 1 ≤ m) :
    ¬ Closes (221/25) (1 / Real.exp (3 * 10^12)) (154812/100000) (2^71) m := by
  unfold Closes
  rw [not_lt, logb_two_pow]
  have h1 : (1:ℝ) ≤ (154812/100000:ℝ)^m * ((71:ℕ):ℝ) := by
    have : (1:ℝ) ≤ (154812/100000:ℝ)^m := one_le_pow₀ (by norm_num)
    push_cast
    nlinarith
  have h2 : (1:ℝ) ≤ ((154812/100000:ℝ)^m * ((71:ℕ):ℝ))^(221/25:ℝ) :=
    Real.one_le_rpow h1 (by norm_num)
  have h3 : (2:ℝ)^71 ≤ Real.exp (3 * 10^12) := by
    have he : (2:ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1:ℝ)
      linarith
    calc (2:ℝ)^71 ≤ (Real.exp 1)^71 := pow_le_pow_left₀ (by norm_num) he 71
      _ = Real.exp 71 := by
        rw [← Real.exp_nat_mul]
        norm_num
      _ ≤ Real.exp (3 * 10^12) := Real.exp_le_exp.mpr (by norm_num)
  have h4 : 1 / Real.exp (3 * 10^12) * 2^71 ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one (Real.exp_pos _)]
    exact h3
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  nlinarith

/-- **Pseudo-cycles for every measure.** For every base `B > 1` and floor `X ≥ 2` there is
`m₀` such that every `m ≥ m₀` admits a genuine signature `3^K < 2^S` with `m ≤ K`,
`K + m ≤ S`, the reciprocal-valley bound `S log 2 - K log 3 < m / X` and the height budget
`K ≤ B^m log₂ X`. A two-log measure constrains only `(K, S)`, which is genuine here, so
no measure removes these signatures. -/
theorem scalar_pseudo_cycle {B X : ℝ} (hB : 1 < B) (hX : 2 ≤ X) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∃ K S : ℕ, m ≤ K ∧ K + m ≤ S ∧ 3^K < 2^S ∧
      (S:ℝ) * Real.log 2 - K * Real.log 3 < m / X ∧ (K:ℝ) ≤ B^m * Real.logb 2 X := by
  obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt 1 hB).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  refine ⟨max m₁ ⌈X⌉₊, fun m hm => ?_⟩
  have hm1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
  have hmX : X ≤ m := (Nat.le_ceil X).trans (by exact_mod_cast le_trans (le_max_right _ _) hm)
  have hlog := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3^(2*m))
  have hlog2 := Nat.pow_log_le_self 2 (show 3^(2*m) ≠ 0 by positivity)
  generalize Nat.log 2 (3^(2*m)) = L at hlog hlog2
  refine ⟨2*m, L+1, by omega, ?_, hlog, ?_, ?_⟩
  · have h8 : 2^(3*m) ≤ 3^(2*m) := by
      rw [pow_mul, pow_mul]
      exact Nat.pow_le_pow_left (by decide) m
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h8 hlog)
    omega
  · have h1 : (L:ℝ) * Real.log 2 ≤ ((2*m : ℕ) : ℝ) * Real.log 3 := by
      have h' : ((2:ℝ))^L ≤ 3^(2*m) := by exact_mod_cast hlog2
      have := Real.log_le_log (by positivity) h'
      rwa [Real.log_pow, Real.log_pow] at this
    have hl2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    have : (1:ℝ) ≤ m / X := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    push_cast at h1 ⊢
    linarith
  · have hb := one_le_logb hX
    have h2 := hm₁ m hm1
    have hBm : 0 < B^m := by positivity
    rw [pow_one, div_lt_iff₀ hBm] at h2
    push_cast
    nlinarith

end ScalingWall

/-! ## Strike 2a. The `3n+d` map, its gcd invariant and its root copy -/

section Basins

open Finset Collatz.Wave10.Irreducibility Collatz.Wave10.ShellDecay

/-- The `3n+d` map in the convention of the frozen statement. -/
def stepD (d n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + d

theorem stepD_one : stepD 1 = Collatz.step := rfl

/-- Positive starts whose `3n+d` orbit reaches `t`. -/
def basinD (d t : ℕ) : Set ℕ := {n | 0 < n ∧ ∃ k : ℕ, (stepD d)^[k] n = t}

theorem stepD_two_mul (d n : ℕ) : stepD d (2 * n) = n := by simp [stepD]

theorem stepD_odd {d n : ℕ} (h : n % 2 = 1) : stepD d n = 3 * n + d := by simp [stepD, h]

theorem mem_basinD_self {d t : ℕ} (ht : 0 < t) : t ∈ basinD d t := ⟨ht, 0, rfl⟩

/-- **Root copy.** On multiples of `d` the map `3n+d` is the frozen map scaled by `d`. -/
theorem stepD_mul {d : ℕ} (hd : d % 2 = 1) (n : ℕ) : stepD d (d * n) = d * Collatz.step n := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    rw [show d * (2 * m) = 2 * (d * m) by ring, stepD_two_mul]
    simp [Collatz.step]
  · have hodd : (d * n) % 2 = 1 := by rw [Nat.mul_mod, hd, h]
    rw [stepD_odd hodd]
    simp [Collatz.step, h]
    ring

theorem stepD_iterate_mul {d : ℕ} (hd : d % 2 = 1) (k n : ℕ) :
    (stepD d)^[k] (d * n) = d * Collatz.step^[k] n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, stepD_mul hd, ih, Function.iterate_succ_apply]

/-- The root basin of `3n+d` restricted to multiples of `d` is `d` times the root basin of
the frozen map. -/
theorem basinD_root_iff {d : ℕ} (hd : d % 2 = 1) (m : ℕ) :
    d * m ∈ basinD d d ↔ 0 < m ∧ ∃ k : ℕ, Collatz.step^[k] m = 1 := by
  have hd0 : 0 < d := by omega
  constructor
  · rintro ⟨hpos, k, hk⟩
    rw [stepD_iterate_mul hd] at hk
    exact ⟨Nat.pos_of_mul_pos_left hpos, k, Nat.eq_of_mul_eq_mul_left hd0 (by simpa using hk)⟩
  · rintro ⟨hm, k, hk⟩
    exact ⟨Nat.mul_pos hd0 hm, k, by rw [stepD_iterate_mul hd, hk, mul_one]⟩

/-- **The gcd with `d` is an orbit invariant.** -/
theorem stepD_gcd {d : ℕ} (hd : d % 2 = 1) (hd3 : ¬ 3 ∣ d) (n : ℕ) :
    Nat.gcd (stepD d n) d = Nat.gcd n d := by
  have c2 : Nat.Coprime 2 d := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
  have c3 : Nat.Coprime 3 d := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hd3
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    rw [stepD_two_mul, Nat.Coprime.gcd_mul_left_cancel m c2]
  · rw [stepD_odd h, Nat.gcd_add_self_left, Nat.Coprime.gcd_mul_left_cancel n c3]

theorem stepD_iterate_gcd {d : ℕ} (hd : d % 2 = 1) (hd3 : ¬ 3 ∣ d) (k n : ℕ) :
    Nat.gcd ((stepD d)^[k] n) d = Nat.gcd n d := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, stepD_gcd hd hd3]

theorem basinD_gcd {d t n : ℕ} (hd : d % 2 = 1) (hd3 : ¬ 3 ∣ d) (h : n ∈ basinD d t) :
    Nat.gcd n d = Nat.gcd t d := by
  obtain ⟨_, k, rfl⟩ := h
  exact (stepD_iterate_gcd hd hd3 k n).symm

/-- A basin whose target is prime to `d` misses every multiple of every prime of `d`: the
residue filter "class `0` modulo `p`" with `p ∣ d` does see such a basin. -/
theorem basinD_avoids_bad_primes {d t n p : ℕ} (hd : d % 2 = 1) (hd3 : ¬ 3 ∣ d)
    (hp : p.Prime) (hpd : p ∣ d) (ht : Nat.Coprime t d) (h : n ∈ basinD d t) : ¬ p ∣ n := by
  intro hpn
  have hg := basinD_gcd hd hd3 h
  have : p ∣ Nat.gcd n d := Nat.dvd_gcd hpn hpd
  rw [hg, Nat.Coprime.gcd_eq_one ht] at this
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

/-- Closed under doubling and under the odd inverse branch of `3n+d`. -/
def DBackClosed (d : ℕ) (B : Set ℕ) : Prop :=
  (∀ n, n ∈ B → 2 * n ∈ B) ∧ (∀ w, w % 2 = 1 → 3 * w + d ∈ B → w ∈ B)

theorem basinD_backClosed (d t : ℕ) : DBackClosed d (basinD d t) := by
  constructor
  · rintro n ⟨hn, k, hk⟩
    exact ⟨by omega, k + 1, by rw [Function.iterate_succ_apply, stepD_two_mul, hk]⟩
  · rintro w hw ⟨-, k, hk⟩
    exact ⟨by omega, k + 1, by rw [Function.iterate_succ_apply, stepD_odd hw, hk]⟩

theorem DBackClosed.pow_two_mul {d : ℕ} {B : Set ℕ} (hB : DBackClosed d B) {n : ℕ}
    (hn : n ∈ B) (a : ℕ) : 2^a * n ∈ B := by
  induction a with
  | zero => simpa using hn
  | succ a ih =>
    rw [pow_succ', mul_assoc]
    exact hB.1 _ ih

/-! ## Strike 2b. Residue graphs at moduli prime to `d` -/

/-- **Residue-graph isomorphism.** At a modulus prime to `d`, multiplication by `d` carries
the residue graph of the frozen map onto the residue graph of `3n+d`. -/
theorem resEdge_stepD_iff {d M : ℕ} (hd : d % 2 = 1) (hM : 0 < M) (hco : Nat.Coprime d M)
    (r r' : ZMod M) :
    ResEdge (stepD d) M ((d : ZMod M) * r) ((d : ZMod M) * r') ↔ ResEdge Collatz.step M r r' := by
  have hu : IsUnit (d : ZMod M) := (ZMod.isUnit_iff_coprime d M).mpr hco
  constructor
  · rintro ⟨n, hn, h1, h2⟩
    have hco2 : Nat.Coprime d (2 * M) :=
      Nat.Coprime.mul_right
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm hco
    have hφ : 0 < Nat.totient (2 * M) := Nat.totient_pos.mpr (by omega)
    have hinv : d * (d^(Nat.totient (2 * M) - 1) * n) ≡ n [MOD 2 * M] := by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hφ]
      simpa using (Nat.ModEq.pow_totient hco2).mul_right n
    set n' := d^(Nat.totient (2 * M) - 1) * n with hn'
    have hd0 : 0 < d := by omega
    have hn'pos : 0 < n' := Nat.mul_pos (by positivity) hn
    have hinvM : d * n' ≡ n [MOD M] := hinv.of_dvd (Dvd.intro_left 2 rfl)
    have hpar : n' % 2 = n % 2 := by
      have h2' : d * n' ≡ n [MOD 2] := hinv.of_dvd (Dvd.intro M rfl)
      have : (d * n') % 2 = n' % 2 := by rw [Nat.mul_mod, hd]; simp
      unfold Nat.ModEq at h2'
      omega
    refine ⟨n', hn'pos, ?_, ?_⟩
    · apply hu.mul_left_cancel
      rw [← h1]
      exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr hinvM
    · apply hu.mul_left_cancel
      rw [← h2]
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · obtain ⟨a, rfl⟩ : ∃ a, n = 2 * a := ⟨n / 2, by omega⟩
        obtain ⟨a', ha'⟩ : ∃ a', n' = 2 * a' := ⟨n' / 2, by omega⟩
        rw [ha'] at hinv
        rw [ha', stepD_two_mul]
        have hstep : Collatz.step (2 * a') = a' := by simp [Collatz.step]
        rw [hstep]
        have : d * a' ≡ a [MOD M] := by
          apply Nat.ModEq.mul_left_cancel' (c := 2) (by norm_num)
          rw [show 2 * (d * a') = d * (2 * a') by ring]
          exact hinv
        exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr this
      · rw [stepD_odd h]
        have hstep : Collatz.step n' = 3 * n' + 1 := by simp [Collatz.step, hpar, h]
        rw [hstep]
        have : d * (3 * n' + 1) ≡ 3 * n + d [MOD M] := by
          rw [show d * (3 * n' + 1) = 3 * (d * n') + d by ring]
          exact (hinvM.mul_left 3).add_right d
        exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr this
  · rintro ⟨n, hn, h1, h2⟩
    have hd0 : 0 < d := by omega
    refine ⟨d * n, Nat.mul_pos hd0 hn, by rw [← h1]; push_cast; rfl, ?_⟩
    rw [stepD_mul hd, ← h2]
    push_cast
    rfl

/-- **No closed residue filter at a modulus prime to `d`.** Every nonempty set of residues
closed under the residue graph of `3n+d` contains the class of `d t` for every `t` prime
to 3, exactly as for the frozen map with `d = 1`. -/
theorem stepD_closed_contains {d M : ℕ} (hd : d % 2 = 1) (hM : 0 < M) (hco : Nat.Coprime d M)
    {R : Set (ZMod M)} (hne : R.Nonempty) (hR : ResClosed (stepD d) M R) {t : ℕ}
    (ht : ¬ 3 ∣ t) : ((d * t : ℕ) : ZMod M) ∈ R := by
  have hu : IsUnit (d : ZMod M) := (ZMod.isUnit_iff_coprime d M).mpr hco
  obtain ⟨u, hu'⟩ := hu
  let R' : Set (ZMod M) := {r | (d : ZMod M) * r ∈ R}
  have hne' : R'.Nonempty := by
    obtain ⟨s, hs⟩ := hne
    refine ⟨(↑u⁻¹ : ZMod M) * s, ?_⟩
    change (d : ZMod M) * ((↑u⁻¹ : ZMod M) * s) ∈ R
    rw [← hu', ← mul_assoc, Units.mul_inv, one_mul]
    exact hs
  have hR' : ResClosed Collatz.step M R' := fun r r' hr he =>
    hR _ _ hr ((resEdge_stepD_iff hd hM hco r r').mpr he)
  have := collatz_closed_contains_units hM hne' hR' ht
  change (d : ZMod M) * (t : ZMod M) ∈ R at this
  simpa using this

/-! ## Strike 2c. Domination by any one class of a modulus prime to `d` -/

open scoped Classical in
/-- Members of `B` up to `X` in the class of `d x` modulo `N`. -/
noncomputable def twCount (B : Set ℕ) (d x N X : ℕ) : ℕ :=
  ((Ioc 0 X).filter (fun n => n ∈ B ∧ n ≡ d * x [MOD N])).card

private theorem tw_core {y N' n A K Q d : ℕ}
    (hc : ∀ m, m ≡ y [MOD N'] → A * m ≡ K [MOD Q]) (hn : n ≡ d * y [MOD N']) :
    A * n ≡ d * K [MOD Q] := by
  have h0 : A * y ≡ K [MOD Q] := hc y (Nat.ModEq.refl y)
  have h1 : A * (y + N') ≡ K [MOD Q] := hc _ (by simp [Nat.ModEq])
  have hQ : (Q:ℤ) ∣ (A:ℤ) * N' := by
    have h := Nat.modEq_iff_dvd.mp (h1.trans h0.symm)
    have e : ((A * y : ℕ) : ℤ) - ((A * (y + N') : ℕ) : ℤ) = -((A:ℤ) * N') := by
      push_cast
      ring
    rw [e] at h
    exact (dvd_neg.mp h)
  obtain ⟨u, hu⟩ := Nat.modEq_iff_dvd.mp hn
  obtain ⟨v, hv⟩ := Nat.modEq_iff_dvd.mp h0
  obtain ⟨w, hw⟩ := hQ
  apply Nat.modEq_iff_dvd.mpr
  refine ⟨d * v + w * u, ?_⟩
  push_cast at hu hv ⊢
  linear_combination (d:ℤ) * hv + (A:ℤ) * hu + (u:ℤ) * hw

/-- **Twisted class rules.** For a set closed under the inverse moves of `3n+d`, count
domination of the classes `d x` obeys the class rules of the frozen map, up to an additive
constant that absorbs the finitely many starts below `d/2`. -/
theorem tw_count_rules {d : ℕ} (hd : d % 2 = 1) {B : Set ℕ} (hB : DBackClosed d B)
    (c0 M0 : ℕ) :
    ClassRules (fun x N => ∃ C : ℕ, ∀ X, twCount B d x N X ≤ classCount B c0 M0 (C * X) + C) where
  restrict := fun {x N x' N'} ⟨C, hC⟩ hc => ⟨C, fun X => le_trans (by
    classical
    refine card_le_card fun n hn => ?_
    simp only [mem_filter] at hn ⊢
    have h := tw_core (A := 1) (K := x) (Q := N) (d := d)
      (fun m hm => by simpa using hc m hm) hn.2.2
    exact ⟨hn.1, hn.2.1, by simpa using h⟩) (hC X)⟩
  half := fun {x N y N'} ⟨C, hC⟩ hc => ⟨2 * C, fun X => by
    classical
    have h1 : twCount B d y N' X ≤ twCount B d x N (2 * X) := by
      refine card_le_card_of_injOn (fun n => 2 * n) (fun n hn => ?_)
        (fun a _ b _ hab => by simpa using hab)
      simp only [mem_coe, mem_filter, mem_Ioc] at hn ⊢
      exact ⟨⟨by omega, by omega⟩, hB.1 n hn.2.1, tw_core hc hn.2.2⟩
    have h2 := hC (2 * X)
    rw [show C * (2 * X) = 2 * C * X by ring] at h2
    omega⟩
  odd := fun {x N y N'} ⟨C, hC⟩ hc => ⟨C + d, fun X => by
    classical
    have pull : ∀ n, n ≡ d * y [MOD N'] →
        2 * n ≡ d * (3 * x + 1) [MOD 3 * N] ∧ (2 * n) % 3 = d % 3 := by
      intro n hn
      have h2 : 2 * n ≡ d * (3 * x + 1) [MOD 3 * N] := tw_core hc hn
      have h3 := h2.of_dvd (Dvd.intro N rfl)
      have e : d * (3 * x + 1) % 3 = d % 3 := by
        rw [show d * (3 * x + 1) = d + 3 * (d * x) by ring]
        simp
      unfold Nat.ModEq at h3
      exact ⟨h2, by omega⟩
    have hsplit := card_filter_add_card_filter_not
      (s := (Ioc 0 X).filter (fun n => n ∈ B ∧ n ≡ d * y [MOD N'])) (fun n => 2 * n < d)
    have hsmall : (((Ioc 0 X).filter (fun n => n ∈ B ∧ n ≡ d * y [MOD N'])).filter
        (fun n => 2 * n < d)).card ≤ d := by
      calc _ ≤ (Ioc 0 d).card := card_le_card fun n hn => by
              simp only [mem_filter, mem_Ioc] at hn ⊢
              omega
        _ = d := by simp
    have hbig : (((Ioc 0 X).filter (fun n => n ∈ B ∧ n ≡ d * y [MOD N'])).filter
        (fun n => ¬ 2 * n < d)).card ≤ twCount B d x N X := by
      refine card_le_card_of_injOn (fun n => (2 * n - d) / 3) (fun n hn => ?_) ?_
      · simp only [mem_coe, mem_filter, mem_Ioc] at hn ⊢
        obtain ⟨⟨⟨hpos, hle⟩, hnB, hcl⟩, hge⟩ := hn
        obtain ⟨h2, h3⟩ := pull n hcl
        obtain ⟨w, hw⟩ : ∃ w, 2 * n = 3 * w + d := ⟨(2 * n - d) / 3, by omega⟩
        have hwdiv : (2 * n - d) / 3 = w := by omega
        rw [hwdiv]
        refine ⟨⟨by omega, by omega⟩, hB.2 w (by omega) ?_, ?_⟩
        · rw [← hw]
          exact hB.1 n hnB
        · have h4 : 3 * w + d ≡ 3 * (d * x) + d [MOD 3 * N] := by
            rw [← hw, show 3 * (d * x) + d = d * (3 * x + 1) by ring]
            exact h2
          exact Nat.ModEq.mul_left_cancel' (by norm_num) (Nat.ModEq.add_right_cancel' d h4)
      · intro a ha b hb hab
        simp only [mem_coe, mem_filter, mem_Ioc] at ha hb
        have h3a := (pull a ha.1.2.2).2
        have h3b := (pull b hb.1.2.2).2
        simp only at hab
        omega
    have h3 := hC X
    have h4 := classCount_mono B c0 M0
      (show C * X ≤ (C + d) * X from Nat.mul_le_mul_right X (Nat.le_add_right C d))
    have h5 : twCount B d y N' X =
        ((Ioc 0 X).filter (fun n => n ∈ B ∧ n ≡ d * y [MOD N'])).card := rfl
    omega⟩

/-- The binary part of a modulus is removed along a path whose modulus is explicit. -/
theorem strip_explicit {P : ℕ → ℕ → Prop} (R : ClassRules P) (e : ℕ) :
    ∀ c N : ℕ, P c (2^e * N) → ∃ c' j : ℕ, P c' (3^j * N) := by
  induction e with
  | zero => intro c N h; exact ⟨c, 0, by simpa using h⟩
  | succ e ih =>
    intro c N h
    rcases Nat.even_or_odd c with hc | hc
    · have hc2 : 2 * (c / 2) = c := Nat.mul_div_cancel' hc.two_dvd
      refine ih (c / 2) N (R.half h fun n hn => ?_)
      have := hn.mul_left' 2
      rwa [hc2, show 2 * (2^e * N) = 2^(e+1) * N by ring] at this
    · have hy : 2 * ((3 * c + 1) / 2) = 3 * c + 1 := by
        obtain ⟨k, rfl⟩ := hc
        omega
      have h' : P ((3 * c + 1) / 2) (2^e * (3 * N)) := R.odd h fun n hn => by
        have := hn.mul_left' 2
        rwa [hy, show 2 * (2^e * (3 * N)) = 3 * (2^(e+1) * N) by ring] at this
      obtain ⟨c', j, hp⟩ := ih _ _ h'
      exact ⟨c', j + 1, by rwa [pow_succ, mul_assoc]⟩

open scoped Classical in
/-- **Domination by any one class, for `3n+d`.** For a set closed under the inverse moves
of `3n+d` and any residue class of any modulus prime to `d`, the members prime to three up
to `X` number at most a constant times the members of that one class up to a constant
multiple of `X`, plus a constant. -/
theorem plusD_class_domination {d : ℕ} (hd : d % 2 = 1) (hd3 : ¬ 3 ∣ d) {B : Set ℕ}
    (hB : DBackClosed d B) (c0 : ℕ) {M0 : ℕ} (hM : 0 < M0) (hco : Nat.Coprime d M0) :
    ∃ Ns C : ℕ, 0 < Ns ∧ ∀ X, ((Ioc 0 X).filter (fun n => n ∈ B ∧ ¬ 3 ∣ n)).card ≤
      Ns * (classCount B c0 M0 (C * X) + C) := by
  have R := tw_count_rules hd hB c0 M0
  have hφ : 0 < Nat.totient M0 := Nat.totient_pos.mpr hM
  have hinv : d * d^(Nat.totient M0 - 1) ≡ 1 [MOD M0] := by
    rw [← pow_succ', Nat.sub_add_cancel hφ]
    exact Nat.ModEq.pow_totient hco
  have hsrc : ∃ C : ℕ, ∀ X, twCount B d (d^(Nat.totient M0 - 1) * c0) M0 X ≤
      classCount B c0 M0 (C * X) + C :=
    ⟨1, fun X => by
      rw [one_mul]
      refine le_trans (card_le_card fun n hn => ?_) (Nat.le_add_right _ 1)
      simp only [mem_filter] at hn ⊢
      refine ⟨hn.1, hn.2.1, hn.2.2.trans ?_⟩
      have := hinv.mul_right c0
      rwa [one_mul, mul_assoc] at this⟩
  generalize d^(Nat.totient M0 - 1) * c0 = x0 at hsrc
  obtain ⟨e, N0, hodd, hMe⟩ := Nat.exists_eq_two_pow_mul_odd hM.ne'
  have hsrc' : ∃ C : ℕ, ∀ X, twCount B d x0 (2^e * N0) X ≤ classCount B c0 M0 (C * X) + C := by
    rw [← hMe]
    exact hsrc
  obtain ⟨c', j, hp⟩ := strip_explicit R e x0 N0 hsrc'
  have hoddj : Odd (3^j * N0) := (Odd.pow (by decide)).mul hodd
  obtain ⟨Rs, hR⟩ := R.saturate_odd hoddj hp
  have hcoN : Nat.Coprime d N0 := by
    rw [hMe] at hco
    exact Nat.Coprime.coprime_mul_left_right hco
  have hco3 : Nat.Coprime d 3 :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hd3)
  generalize hNs0 : 3^Rs * (3^j * N0) = Ns0 at hR
  have hcoNs : Nat.Coprime d (3 * Ns0) := by
    rw [← hNs0]
    exact Nat.Coprime.mul_right hco3
      (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ hco3)
        (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ hco3) hcoN))
  have hNs0pos : 0 < Ns0 := by
    rw [← hNs0]
    exact Nat.mul_pos (by positivity) (Nat.mul_pos (by positivity) hodd.pos)
  have hNs : 0 < 3 * Ns0 := by omega
  have hφ' : 0 < Nat.totient (3 * Ns0) := Nat.totient_pos.mpr hNs
  have hinv' : d * d^(Nat.totient (3 * Ns0) - 1) ≡ 1 [MOD 3 * Ns0] := by
    rw [← pow_succ', Nat.sub_add_cancel hφ']
    exact Nat.ModEq.pow_totient hcoNs
  generalize d^(Nat.totient (3 * Ns0) - 1) = dinv at hinv'
  have hN : ∀ t, ¬ 3 ∣ t →
      ∃ C : ℕ, ∀ X, twCount B d t (3 * Ns0) X ≤ classCount B c0 M0 (C * X) + C :=
    fun t ht => R.refine (hR t ht) (Dvd.intro_left 3 rfl)
  have key : ∀ r : ℕ, ∃ C : ℕ, ¬ 3 ∣ r →
      ∀ X, twCount B d (dinv * r) (3 * Ns0) X ≤ classCount B c0 M0 (C * X) + C := by
    intro r
    by_cases hr : 3 ∣ r
    · exact ⟨0, fun h => absurd hr h⟩
    · have ht : ¬ 3 ∣ dinv * r := by
        intro hdv
        rcases (Nat.Prime.dvd_mul Nat.prime_three).mp hdv with h | h
        · have h1 : d * dinv ≡ 1 [MOD 3] := hinv'.of_dvd (Dvd.intro Ns0 rfl)
          have h0 : (d * dinv) % 3 = 0 := Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left h d)
          unfold Nat.ModEq at h1
          omega
        · exact hr h
      obtain ⟨C, hC⟩ := hN _ ht
      exact ⟨C, fun _ => hC⟩
  choose Cf hCf using key
  refine ⟨3 * Ns0, (range (3 * Ns0)).sup Cf, hNs, fun X => ?_⟩
  rw [card_eq_sum_card_fiberwise (f := fun n => n % (3 * Ns0)) (t := range (3 * Ns0))
    (fun n _ => mem_range.mpr (Nat.mod_lt n hNs))]
  calc _ ≤ ∑ _r ∈ range (3 * Ns0),
        (classCount B c0 M0 ((range (3 * Ns0)).sup Cf * X) + (range (3 * Ns0)).sup Cf) := by
        refine sum_le_sum fun r hr => ?_
        by_cases h3 : 3 ∣ r
        · have he : (((Ioc 0 X).filter (fun n => n ∈ B ∧ ¬ 3 ∣ n)).filter
              (fun n => n % (3 * Ns0) = r)) = ∅ := by
            refine filter_eq_empty_iff.mpr fun n hn hnr => ?_
            simp only [mem_filter] at hn
            apply hn.2.2
            have hdecomp := Nat.mod_add_div n (3 * Ns0)
            obtain ⟨q, hq⟩ := h3
            refine ⟨q + Ns0 * (n / (3 * Ns0)), ?_⟩
            linarith [hdecomp, hnr, hq]
          rw [he]
          simp
        · have h1 := hCf r h3 X
          have h2 := classCount_mono B c0 M0 (Nat.mul_le_mul_right X (le_sup (f := Cf) hr))
          have h4 := le_sup (f := Cf) hr
          refine le_trans (le_trans (card_le_card fun m hm => ?_) h1) (by omega)
          simp only [mem_filter] at hm ⊢
          refine ⟨hm.1.1, hm.1.2.1, ?_⟩
          have hmr : m ≡ r [MOD 3 * Ns0] := by
            unfold Nat.ModEq
            rw [hm.2]
            exact (Nat.mod_eq_of_lt (mem_range.mp hr)).symm
          have h5 := hinv'.mul_right r
          rw [one_mul, mul_assoc] at h5
          exact hmr.trans h5.symm
    _ = 3 * Ns0 * (classCount B c0 M0 ((range (3 * Ns0)).sup Cf * X) +
          (range (3 * Ns0)).sup Cf) := by
        rw [sum_const, card_range, smul_eq_mul]

/-! ## Strike 2d. Exponential growth of every basin -/

private theorem child_table : ∀ u δ : Fin 9, (u:ℕ) % 3 ≠ 0 → (δ:ℕ) % 3 ≠ 0 →
    ∃ i j : Fin 7, 1 ≤ (i:ℕ) ∧ (i:ℕ) < (j:ℕ) ∧ ((2^(i:ℕ)*(u:ℕ))%9)%3 = (δ:ℕ)%3 ∧
      (2^(i:ℕ)*(u:ℕ))%9 ≠ (δ:ℕ) ∧ ((2^(j:ℕ)*(u:ℕ))%9)%3 = (δ:ℕ)%3 ∧
      (2^(j:ℕ)*(u:ℕ))%9 ≠ (δ:ℕ) := by decide

private theorem pow_two_mul_odd_inj {a b x y : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (h : 2^a * x = 2^b * y) : a = b ∧ x = y := by
  wlog hab : a ≤ b generalizing a b x y
  · obtain ⟨h1, h2⟩ := this hy hx h.symm (by omega)
    exact ⟨h1.symm, h2.symm⟩
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add, mul_assoc] at h
  have h' : x = 2^c * y := Nat.eq_of_mul_eq_mul_left (by positivity) h
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · exact ⟨rfl, by simpa using h'⟩
  · exfalso
    have : 2 ∣ x := h' ▸ (dvd_mul_of_dvd_left (dvd_pow_self 2 hc.ne') y)
    omega

/-- Every odd `n` prime to 3 has two odd inverse-branch predecessors prime to 3, reached
with exponents in a window of six above `E` whenever `d < 2^E`. -/
private theorem two_children {d E n : ℕ} (hd : d % 2 = 1) (hd3 : d % 3 ≠ 0) (hE : d < 2^E)
    (hn : n % 2 = 1) (hn3 : n % 3 ≠ 0) :
    ∃ w₁ w₂ a₁ a₂ : ℕ, a₁ < a₂ ∧ a₂ ≤ E + 6 ∧ 3 * w₁ + d = 2^a₁ * n ∧
      3 * w₂ + d = 2^a₂ * n ∧ w₁ % 2 = 1 ∧ w₂ % 2 = 1 ∧ w₁ % 3 ≠ 0 ∧ w₂ % 3 ≠ 0 := by
  have hu3 : (2^E * n) % 9 % 3 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 9)]
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp (Nat.dvd_of_mod_eq_zero h) with h | h
    · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
      omega
    · omega
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, h1i, hij, a3, a9, b3, b9⟩ :=
    child_table ⟨(2^E * n) % 9, Nat.mod_lt _ (by norm_num)⟩ ⟨d % 9, Nat.mod_lt _ (by norm_num)⟩
      hu3 (by simp only; omega)
  simp only at h1i hij a3 a9 b3 b9
  have red : ∀ i, (2^(E+i) * n) % 9 = (2^i * ((2^E * n) % 9)) % 9 := by
    intro i
    rw [Nat.mul_mod_mod, pow_add]
    congr 1
    ring
  have mk : ∀ i, 1 ≤ i → ((2^i*((2^E*n)%9))%9)%3 = (d%9)%3 → (2^i*((2^E*n)%9))%9 ≠ d%9 →
      ∃ w, 3 * w + d = 2^(E+i) * n ∧ w % 2 = 1 ∧ w % 3 ≠ 0 := by
    intro i hi h3 h9
    rw [← red] at h3 h9
    have hbig : 2 * d < 2^(E+i) * n := by
      have h1 : 2^(E+1) ≤ 2^(E+i) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2^(E+i) * 1 ≤ 2^(E+i) * n := Nat.mul_le_mul_left _ (by omega)
      rw [pow_succ] at h1
      omega
    obtain ⟨p, hp⟩ : ∃ p, 2^(E+i) * n = 2 * p :=
      ⟨2^(E+i-1) * n, by
        rw [← mul_assoc, ← pow_succ']
        congr 2
        omega⟩
    generalize 2^(E+i) * n = m at h3 h9 hbig hp ⊢
    exact ⟨(m - d) / 3, by omega, by omega, by omega⟩
  obtain ⟨w₁, e1, o1, t1⟩ := mk i h1i a3 a9
  obtain ⟨w₂, e2, o2, t2⟩ := mk j (by omega) b3 b9
  exact ⟨w₁, w₂, E + i, E + j, by omega, by omega, e1, e2, o1, o2, t1, t2⟩

open scoped Classical in
/-- **Exponential growth.** A set closed under the inverse moves of `3n+d` that contains an
odd `t` prime to 3 has at least `2^k` members prime to 3 below `(2^(log₂ d + 6))^k t`. -/
theorem plusD_tree_growth {d t : ℕ} (hd : d % 2 = 1) (hd3 : ¬ 3 ∣ d) (ht : t % 2 = 1)
    (ht3 : ¬ 3 ∣ t) {B : Set ℕ} (hB : DBackClosed d B) (htB : t ∈ B) (k : ℕ) :
    2^k ≤ ((Ioc 0 ((2^(Nat.log 2 d + 6))^k * t)).filter (fun n => n ∈ B ∧ ¬ 3 ∣ n)).card := by
  have hdE : d < 2^(Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by decide) d
  rw [show Nat.log 2 d + 6 = Nat.log 2 d + 1 + 5 from rfl]
  generalize Nat.log 2 d + 1 = E at hdE ⊢
  choose! c₁ c₂ a₁ a₂ hc using fun n (hn : n % 2 = 1) (hn3 : n % 3 ≠ 0) =>
    two_children hd (by omega) hdE hn hn3
  have size : ∀ {n w a k : ℕ}, a ≤ E + 6 → 3 * w + d = 2^a * n → n ≤ (2^(E+5))^k * t →
      w ≤ (2^(E+5))^(k+1) * t := by
    intro n w a k ha e hn
    have h1 : 2^a * n ≤ 2^(E+6) * n :=
      Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide) ha)
    have h2 : 2^(E+6) * n = 2 * (2^(E+5) * n) := by ring
    have h3 : 2^(E+5) * n ≤ 2^(E+5) * ((2^(E+5))^k * t) := Nat.mul_le_mul_left _ hn
    have h4 : 2^(E+5) * ((2^(E+5))^k * t) = (2^(E+5))^(k+1) * t := by ring
    omega
  have main : ∀ k, ∃ S : Finset ℕ, S.card = 2^k ∧
      ∀ w ∈ S, w % 2 = 1 ∧ w % 3 ≠ 0 ∧ w ∈ B ∧ w ≤ (2^(E+5))^k * t := by
    intro k
    induction k with
    | zero =>
      refine ⟨{t}, by simp, fun w hw => ?_⟩
      obtain rfl := mem_singleton.mp hw
      exact ⟨ht, by omega, htB, by simp⟩
    | succ k ih =>
      obtain ⟨S, hcard, hS⟩ := ih
      have inj₁ : Set.InjOn c₁ S := by
        intro x hx y hy hxy
        obtain ⟨hx2, hx3, -, -⟩ := hS x hx
        obtain ⟨hy2, hy3, -, -⟩ := hS y hy
        obtain ⟨-, -, ex, -⟩ := hc x hx2 hx3
        obtain ⟨-, -, ey, -⟩ := hc y hy2 hy3
        rw [hxy] at ex
        exact (pow_two_mul_odd_inj hx2 hy2 (ex.symm.trans ey)).2
      have inj₂ : Set.InjOn c₂ S := by
        intro x hx y hy hxy
        obtain ⟨hx2, hx3, -, -⟩ := hS x hx
        obtain ⟨hy2, hy3, -, -⟩ := hS y hy
        obtain ⟨-, -, -, ex, -⟩ := hc x hx2 hx3
        obtain ⟨-, -, -, ey, -⟩ := hc y hy2 hy3
        rw [hxy] at ex
        exact (pow_two_mul_odd_inj hx2 hy2 (ex.symm.trans ey)).2
      have disj : Disjoint (S.image c₁) (S.image c₂) := by
        rw [disjoint_left]
        intro w h1 h2
        obtain ⟨x, hx, rfl⟩ := mem_image.mp h1
        obtain ⟨y, hy, hxy⟩ := mem_image.mp h2
        obtain ⟨hx2, hx3, -, -⟩ := hS x hx
        obtain ⟨hy2, hy3, -, -⟩ := hS y hy
        obtain ⟨hlt, -, ex, -⟩ := hc x hx2 hx3
        obtain ⟨-, -, -, ey, -⟩ := hc y hy2 hy3
        rw [hxy] at ey
        obtain ⟨ha, hxy'⟩ := pow_two_mul_odd_inj hx2 hy2 (ex.symm.trans ey)
        subst hxy'
        omega
      refine ⟨S.image c₁ ∪ S.image c₂, ?_, fun w hw => ?_⟩
      · rw [card_union_of_disjoint disj, card_image_of_injOn inj₁, card_image_of_injOn inj₂,
          hcard]
        ring
      · rcases mem_union.mp hw with h | h
        · obtain ⟨n, hn, rfl⟩ := mem_image.mp h
          obtain ⟨hn2, hn3, hnB, hnle⟩ := hS n hn
          obtain ⟨h12, h2le, e1, e2, o1, o2, t1, t2⟩ := hc n hn2 hn3
          exact ⟨o1, t1, hB.2 _ o1 (e1 ▸ hB.pow_two_mul hnB _), size (by omega) e1 hnle⟩
        · obtain ⟨n, hn, rfl⟩ := mem_image.mp h
          obtain ⟨hn2, hn3, hnB, hnle⟩ := hS n hn
          obtain ⟨h12, h2le, e1, e2, o1, o2, t1, t2⟩ := hc n hn2 hn3
          exact ⟨o2, t2, hB.2 _ o2 (e2 ▸ hB.pow_two_mul hnB _), size h2le e2 hnle⟩
  obtain ⟨S, hcard, hS⟩ := main k
  rw [← hcard]
  refine card_le_card fun w hw => ?_
  obtain ⟨h2, h3, hwB, hle⟩ := hS w hw
  simp only [mem_filter, mem_Ioc]
  exact ⟨⟨by omega, hle⟩, hwB, by omega⟩

end Basins

/-! ## Strike 2e. Every basin meets every class of every modulus prime to `d` -/

section BasinInstances

open Finset Collatz.Wave10.Irreducibility Collatz.Wave10.ShellDecay
open Collatz.Wave12.SignSensitive

/-- Exponential class growth of `B` in the class of `c` modulo `M`: for constants `N`, `C`
and every `k`, at least `2^k / N - C` members below `C (2^(log₂ d + 6))^k t`. -/
def ClassGrowth (B : Set ℕ) (d t c M : ℕ) : Prop :=
  ∃ Ns C : ℕ, 0 < Ns ∧ ∀ k : ℕ,
    2^k ≤ Ns * (classCount B c M (C * ((2^(Nat.log 2 d + 6))^k * t)) + C)

/-- **Every basin of `3n+d` grows exponentially inside every residue class of every
modulus prime to `d`.** The target `t` is odd and prime to 3; `d` is prime to 6. -/
theorem plusD_basin_class_growth {d t : ℕ} (hd : d % 2 = 1) (hd3 : ¬ 3 ∣ d) (ht : t % 2 = 1)
    (ht3 : ¬ 3 ∣ t) {M : ℕ} (hM : 0 < M) (hco : Nat.Coprime d M) (c : ℕ) :
    ClassGrowth (basinD d t) d t c M := by
  classical
  obtain ⟨Ns, C, hNs, hdom⟩ := plusD_class_domination hd hd3 (basinD_backClosed d t) c hM hco
  refine ⟨Ns, C, hNs, fun k => ?_⟩
  have g := plusD_tree_growth hd hd3 ht ht3 (basinD_backClosed d t)
    (mem_basinD_self (by omega)) k
  exact g.trans (hdom _)

/-- Class growth gives members of the class above every bound. -/
theorem ClassGrowth.unbounded {B : Set ℕ} {d t c M : ℕ} (h : ClassGrowth B d t c M) (N : ℕ) :
    ∃ n, N < n ∧ n ∈ B ∧ n ≡ c [MOD M] := by
  classical
  obtain ⟨Ns, C, hNs, hg⟩ := h
  have hk := hg (Ns * (N + C + 1))
  have hlt : Ns * (N + C + 1) < 2^(Ns * (N + C + 1)) := Nat.lt_two_pow_self
  generalize C * ((2^(Nat.log 2 d + 6))^(Ns * (N + C + 1)) * t) = X at hk
  have hcount : N < classCount B c M X := by
    by_contra! hle
    have h1 : Ns * (classCount B c M X + C) ≤ Ns * (N + C) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : Ns * (N + C) < Ns * (N + C + 1) := Nat.mul_lt_mul_of_pos_left (by omega) hNs
    omega
  by_contra! hall
  have : classCount B c M X ≤ N := by
    unfold classCount
    calc _ ≤ (Ioc 0 N).card := card_le_card fun n hn => by
            simp only [mem_filter, mem_Ioc] at hn ⊢
            refine ⟨hn.1.1, ?_⟩
            by_contra! hgt
            exact hall n hgt hn.2.1 hn.2.2
      _ = N := by simp
  omega

/-- **No residue filter of a modulus prime to `d` separates two basins.** There is no set
`R` of residues modulo `M` that contains the first basin and misses the second. -/
theorem no_residue_filter_separates {d t₁ t₂ : ℕ} (hd : d % 2 = 1) (hd3 : ¬ 3 ∣ d)
    (ht₁ : 0 < t₁) (ht₂ : t₂ % 2 = 1) (ht₂3 : ¬ 3 ∣ t₂) {M : ℕ} (hM : 0 < M)
    (hco : Nat.Coprime d M) (R : Set (ZMod M)) :
    ¬ ((∀ n ∈ basinD d t₁, (n : ZMod M) ∈ R) ∧ (∀ n ∈ basinD d t₂, (n : ZMod M) ∉ R)) := by
  rintro ⟨h1, h2⟩
  obtain ⟨n, -, hn, hc⟩ :=
    (plusD_basin_class_growth hd hd3 ht₂ ht₂3 hM hco t₁).unbounded 0
  have e : (n : ZMod M) = (t₁ : ZMod M) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hc
  exact h2 n hn (e ▸ h1 t₁ (mem_basinD_self ht₁))

/-- Two basins whose targets lie on different finite closed orbits are disjoint. -/
theorem basinD_disjoint_of_cycles {d t₁ t₂ : ℕ} (L₁ L₂ : List ℕ) (h₁ : t₁ ∈ L₁)
    (c₁ : ∀ x ∈ L₁, stepD d x ∈ L₁) (h₂ : t₂ ∈ L₂) (c₂ : ∀ x ∈ L₂, stepD d x ∈ L₂)
    (n₁ : t₂ ∉ L₁) (n₂ : t₁ ∉ L₂) : Disjoint (basinD d t₁) (basinD d t₂) := by
  rw [Set.disjoint_left]
  rintro n ⟨_, k₁, hk₁⟩ ⟨_, k₂, hk₂⟩
  have it : ∀ (L : List ℕ), (∀ x ∈ L, stepD d x ∈ L) → ∀ j x, x ∈ L → (stepD d)^[j] x ∈ L := by
    intro L hL j
    induction j with
    | zero => intro x hx; exact hx
    | succ j ih => intro x hx; rw [Function.iterate_succ_apply]; exact ih _ (hL x hx)
  rcases le_total k₁ k₂ with h | h
  · apply n₁
    have : (stepD d)^[k₂ - k₁] t₁ = t₂ := by
      rw [← hk₁, ← Function.iterate_add_apply, Nat.sub_add_cancel h, hk₂]
    rw [← this]
    exact it L₁ c₁ _ _ h₁
  · apply n₂
    have : (stepD d)^[k₁ - k₂] t₂ = t₁ := by
      rw [← hk₂, ← Function.iterate_add_apply, Nat.sub_add_cancel h, hk₁]
    rw [← this]
    exact it L₂ c₂ _ _ h₂

/-- **`3n+5`: the cycles through 19 and 23.** Both basins grow exponentially in every class
of every modulus prime to 5, and they are disjoint. -/
theorem plus5_two_basins {M : ℕ} (hM : 0 < M) (hco : Nat.Coprime 5 M) (c : ℕ) :
    ClassGrowth (basinD 5 19) 5 19 c M ∧ ClassGrowth (basinD 5 23) 5 23 c M ∧
    Disjoint (basinD 5 19) (basinD 5 23) ∧
    (stepD 5)^[8] 19 = 19 ∧ (stepD 5)^[8] 23 = 23 :=
  ⟨plusD_basin_class_growth (by decide) (by decide) (by decide) (by decide) hM hco c,
   plusD_basin_class_growth (by decide) (by decide) (by decide) (by decide) hM hco c,
   basinD_disjoint_of_cycles [19, 62, 31, 98, 49, 152, 76, 38] [23, 74, 37, 116, 58, 29, 92, 46]
     (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   by decide, by decide⟩

/-- **`3n+13`: the cycles through 211 and 251.** -/
theorem plus13_two_basins {M : ℕ} (hM : 0 < M) (hco : Nat.Coprime 13 M) (c : ℕ) :
    ClassGrowth (basinD 13 211) 13 211 c M ∧ ClassGrowth (basinD 13 251) 13 251 c M ∧
    Disjoint (basinD 13 211) (basinD 13 251) ∧
    (stepD 13)^[13] 211 = 211 ∧ (stepD 13)^[13] 251 = 251 :=
  ⟨plusD_basin_class_growth (by decide) (by decide) (by decide) (by decide) hM hco c,
   plusD_basin_class_growth (by decide) (by decide) (by decide) (by decide) hM hco c,
   basinD_disjoint_of_cycles
     [211, 646, 323, 982, 491, 1486, 743, 2242, 1121, 3376, 1688, 844, 422]
     [251, 766, 383, 1162, 581, 1756, 878, 439, 1330, 665, 2008, 1004, 502]
     (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   by decide, by decide⟩

/-- **`3n+11`: the cycles through 1 and 13.** -/
theorem plus11_two_basins {M : ℕ} (hM : 0 < M) (hco : Nat.Coprime 11 M) (c : ℕ) :
    ClassGrowth (basinD 11 1) 11 1 c M ∧ ClassGrowth (basinD 11 13) 11 13 c M ∧
    Disjoint (basinD 11 1) (basinD 11 13) ∧
    (stepD 11)^[8] 1 = 1 ∧ (stepD 11)^[22] 13 = 13 :=
  ⟨plusD_basin_class_growth (by decide) (by decide) (by decide) (by decide) hM hco c,
   plusD_basin_class_growth (by decide) (by decide) (by decide) (by decide) hM hco c,
   basinD_disjoint_of_cycles [1, 14, 7, 32, 16, 8, 4, 2]
     [13, 50, 25, 86, 43, 140, 70, 35, 116, 58, 29, 98, 49, 158, 79, 248, 124, 62, 31, 104,
       52, 26]
     (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   by decide, by decide⟩

/-- **`3n+7`: the cycle through 5.** Its basin grows exponentially in every class of every
modulus prime to 7 and contains no multiple of 7; the root basin of 7 is a scaled copy of
the frozen root basin inside the class `0` modulo 7. -/
theorem plus7_basin {M : ℕ} (hM : 0 < M) (hco : Nat.Coprime 7 M) (c : ℕ) :
    ClassGrowth (basinD 7 5) 7 5 c M ∧ (∀ n ∈ basinD 7 5, ¬ 7 ∣ n) ∧
    (∀ m, 7 * m ∈ basinD 7 7 ↔ 0 < m ∧ ∃ k : ℕ, Collatz.step^[k] m = 1) ∧
    (stepD 7)^[6] 5 = 5 :=
  ⟨plusD_basin_class_growth (by decide) (by decide) (by decide) (by decide) hM hco c,
   fun _ h => basinD_avoids_bad_primes (by decide) (by decide) (by norm_num) (dvd_refl 7)
     (by decide) h,
   fun m => basinD_root_iff (by decide) m, by decide⟩

/-- **The frozen map.** The same theorem at `d = 1`, `t = 1`: the root basin of the frozen
map in every class of every modulus. The statement has the same shape as for each
basin of `3n+5`, `3n+11`, `3n+13`. -/
theorem frozen_root_basin_growth {M : ℕ} (hM : 0 < M) (c : ℕ) :
    ClassGrowth {n | 0 < n ∧ ∃ k : ℕ, Collatz.step^[k] n = 1} 1 1 c M :=
  plusD_basin_class_growth (d := 1) (t := 1) (by decide) (by decide) (by decide) (by decide)
    hM (Nat.coprime_one_left M) c

/-- **No residue filter separates the two `3n+5` basins, nor the two `3n+13` basins.** -/
theorem plus5_plus13_filter_blind {M : ℕ} (hM : 0 < M) :
    (Nat.Coprime 5 M → ∀ R : Set (ZMod M),
      ¬ ((∀ n ∈ basinD 5 19, (n : ZMod M) ∈ R) ∧ (∀ n ∈ basinD 5 23, (n : ZMod M) ∉ R))) ∧
    (Nat.Coprime 13 M → ∀ R : Set (ZMod M),
      ¬ ((∀ n ∈ basinD 13 211, (n : ZMod M) ∈ R) ∧
        (∀ n ∈ basinD 13 251, (n : ZMod M) ∉ R))) :=
  ⟨fun hco R => no_residue_filter_separates (by decide) (by decide) (by decide) (by decide)
      (by decide) hM hco R,
   fun hco R => no_residue_filter_separates (by decide) (by decide) (by decide) (by decide)
      (by decide) hM hco R⟩

/-- **The multi-basin family.** Wave 12B's `3n-1` statement together with the `3n+5` and
`3n+13` statements of this file: three maps, each with two disjoint non-root basins that
populate every residue class of every admissible modulus. -/
theorem multi_basin_family {M : ℕ} (hM : 0 < M) (hco5 : Nat.Coprime 5 M)
    (hco13 : Nat.Coprime 13 M) (c : ℕ) :
    ((∃ κ : ℝ, 0 < κ ∧ ∃ Y0 : ℕ, ∀ Y : ℕ, Y0 ≤ Y →
        κ * (Y : ℝ) ^ klHighExponent ≤ classCount (minusBasin 5) c M Y) ∧
      (∃ κ : ℝ, 0 < κ ∧ ∃ Y0 : ℕ, ∀ Y : ℕ, Y0 ≤ Y →
        κ * (Y : ℝ) ^ klHighExponent ≤ classCount (minusBasin 17) c M Y) ∧
      Disjoint (minusBasin 5) (minusBasin 17)) ∧
    (ClassGrowth (basinD 5 19) 5 19 c M ∧ ClassGrowth (basinD 5 23) 5 23 c M ∧
      Disjoint (basinD 5 19) (basinD 5 23)) ∧
    (ClassGrowth (basinD 13 211) 13 211 c M ∧ ClassGrowth (basinD 13 251) 13 251 c M ∧
      Disjoint (basinD 13 211) (basinD 13 251)) := by
  obtain ⟨a, b, -, -, e⟩ := minus_five_and_seventeen_class_growth hM c
  obtain ⟨f, g, h, -, -⟩ := plus5_two_basins hM hco5 c
  obtain ⟨i, j, k, -, -⟩ := plus13_two_basins hM hco13 c
  exact ⟨⟨a, b, e⟩, ⟨f, g, h⟩, ⟨i, j, k⟩⟩

/-- **`3n+5` has the residue-level properties of the frozen map and is not universal.**
Positivity; at every modulus prime to 5 every nonempty closed residue set contains the
class of the root; the basin of 1 grows exponentially in every class of every modulus prime
to 5; and the start 19, prime to 5, never reaches 1. Tao's Theorem 1.3 for `3n+5` is not
formalised here. -/
theorem plus5_three_properties_not_universal :
    (∀ n, 0 < n → 0 < stepD 5 n) ∧
    (∀ M : ℕ, 0 < M → Nat.Coprime 5 M → ∀ R : Set (ZMod M), R.Nonempty →
      ResClosed (stepD 5) M R → ((5 * 1 : ℕ) : ZMod M) ∈ R) ∧
    (∀ M : ℕ, 0 < M → Nat.Coprime 5 M → ∀ c, ClassGrowth (basinD 5 1) 5 1 c M) ∧
    Nat.Coprime 19 5 ∧ 19 ∉ basinD 5 1 := by
  refine ⟨fun n hn => ?_, fun M hM hco R hne hR =>
      stepD_closed_contains (by decide) hM hco hne hR (by decide),
    fun M hM hco c =>
      plusD_basin_class_growth (by decide) (by decide) (by decide) (by decide) hM hco c,
    by decide, fun h => ?_⟩
  · unfold stepD
    split <;> omega
  · have disj := basinD_disjoint_of_cycles (d := 5) (t₁ := 19) (t₂ := 1)
      [19, 62, 31, 98, 49, 152, 76, 38] [1, 8, 4, 2]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact Set.disjoint_left.mp disj (mem_basinD_self (by decide)) h

/-! ## Strike 2f. Where a residue filter does separate: `d = 23` -/

private theorem sq_two : ∀ x : ZMod 23,
    (∃ y : ZMod 23, 2 * x = y * y) ↔ ∃ y : ZMod 23, x = y * y := by decide

private theorem sq_three : ∀ x : ZMod 23,
    (∃ y : ZMod 23, 3 * x = y * y) ↔ ∃ y : ZMod 23, x = y * y := by decide

/-- The squares modulo 23, as a residue filter. -/
def squares23 : Set (ZMod 23) := {r | ∃ y : ZMod 23, r = y * y}

/-- **For `d = 23` the quadratic character modulo 23 is an orbit invariant**, because 2 and
3 are both squares modulo 23. -/
theorem stepD23_square_invariant (n : ℕ) :
    ((stepD 23 n : ℕ) : ZMod 23) ∈ squares23 ↔ (n : ZMod 23) ∈ squares23 := by
  unfold squares23
  simp only [Set.mem_ofPred_eq]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    rw [stepD_two_mul]
    push_cast
    exact (sq_two _).symm
  · rw [stepD_odd h]
    push_cast
    rw [show (23 : ZMod 23) = 0 by decide, add_zero]
    exact sq_three _

theorem stepD23_iterate_square (k n : ℕ) :
    (((stepD 23)^[k] n : ℕ) : ZMod 23) ∈ squares23 ↔ (n : ZMod 23) ∈ squares23 := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, stepD23_square_invariant]

theorem basinD23_square {t n : ℕ} (h : n ∈ basinD 23 t) :
    (n : ZMod 23) ∈ squares23 ↔ (t : ZMod 23) ∈ squares23 := by
  obtain ⟨_, k, rfl⟩ := h
  exact (stepD23_iterate_square k n).symm

/-- **A residue filter that separates basins.** In `3n+23` the squares modulo 23 contain
the whole basin of the cycle through 41 and miss the basins of the cycles through 5 and 7.
The hypothesis `Nat.Coprime d M` of `no_residue_filter_separates` cannot be dropped. The
separating modulus is a prime of `d`, and the frozen map has `d = 1`. -/
theorem plus23_filter_separates :
    (∀ n ∈ basinD 23 41, (n : ZMod 23) ∈ squares23) ∧
    (∀ n ∈ basinD 23 5, (n : ZMod 23) ∉ squares23) ∧
    (∀ n ∈ basinD 23 7, (n : ZMod 23) ∉ squares23) ∧
    (stepD 23)^[69] 41 = 41 ∧ (stepD 23)^[7] 5 = 5 ∧ (stepD 23)^[7] 7 = 7 := by
  have h41 : ((41 : ℕ) : ZMod 23) ∈ squares23 := ⟨8, by decide⟩
  have h5 : ((5 : ℕ) : ZMod 23) ∉ squares23 := by
    unfold squares23
    simp only [Set.mem_ofPred_eq]
    decide
  have h7 : ((7 : ℕ) : ZMod 23) ∉ squares23 := by
    unfold squares23
    simp only [Set.mem_ofPred_eq]
    decide
  exact ⟨fun n hn => (basinD23_square hn).mpr h41, fun n hn h => h5 ((basinD23_square hn).mp h),
    fun n hn h => h7 ((basinD23_square hn).mp h), by decide, by decide, by decide⟩

end BasinInstances

/-! ## Strike 3a. Shadow chaining: one bit per forced step -/

section Shadow

open Collatz.Wave1.AdversarialBarriers Collatz.Wave12E

/-- **A word is followed by one residue class.** Two starts that follow the same word of
length `L` under `T_q` are congruent modulo `2^L`. -/
theorem shadow_class (q : ℕ) (hq : q % 2 = 1) (w : List Bool) {x y x' y' : ℕ}
    (h : ghostTrace q w x y) (h' : ghostTrace q w x' y') : x ≡ x' [MOD 2^w.length] := by
  have e := ghostTrace_equation q hq w x y h
  have e' := ghostTrace_equation q hq w x' y' h'
  apply (Nat.modEq_iff_dvd).mpr
  have hco : IsCoprime ((2:ℤ)^w.length) ((3:ℤ)^(w.count true)) :=
    IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.mpr (by decide))
  have eZ : (2:ℤ)^w.length * y = 3^(w.count true) * x + ghostSum w * q := by exact_mod_cast e
  have eZ' : (2:ℤ)^w.length * y' = 3^(w.count true) * x' + ghostSum w * q := by
    exact_mod_cast e'
  have hd : ((2:ℤ)^w.length) ∣ ((x':ℤ) - x) * (3:ℤ)^(w.count true) :=
    ⟨(y':ℤ) - y, by linear_combination eZ - eZ'⟩
  have := hco.dvd_of_dvd_mul_right hd
  exact_mod_cast this

/-- **Lifts.** If `x` follows `w` to `y`, then `x + 2^L m` follows `w` to `y + 3^K m`. -/
theorem shadow_lift (q : ℕ) (hq : q % 2 = 1) (w : List Bool) {x y : ℕ}
    (h : ghostTrace q w x y) (m : ℕ) :
    ghostTrace q w (x + 2^w.length * m) (y + 3^(w.count true) * m) := by
  apply ghostTrace_of_count_equation q hq
  have e := ghostTrace_equation q hq w x y h
  rw [Nat.mul_add, Nat.mul_add, e]
  ring

/-- **The first unforced step is a fair coin.** Over the lifts `x + 2^L m` of a start that
follows `w`, the state after the word is `y + 3^K m`, whose parity is that of `y + m`:
it alternates with `m`. No congruence on the first `L` bits biases step `L + 1`. -/
theorem post_horizon_fair (q : ℕ) (hq : q % 2 = 1) (w : List Bool) {x y : ℕ}
    (h : ghostTrace q w x y) (m : ℕ) :
    ghostTrace q w (x + 2^w.length * m) (y + 3^(w.count true) * m) ∧
    (y + 3^(w.count true) * m) % 2 = (y + m) % 2 := by
  refine ⟨shadow_lift q hq w h m, ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, 3^(w.count true) = 2 * j + 1 := by
    have : 3^(w.count true) % 2 = 1 := by rw [Nat.pow_mod]; simp
    exact ⟨3^(w.count true) / 2, by omega⟩
  rw [hj, show y + (2 * j + 1) * m = (y + m) + 2 * (j * m) by ring]
  omega

/-- **No freedom beyond the horizon.** A start below `2^L` that follows a word of length
`L` is the only such start: a chain of total length at least the bit length of its start
leaves no bit to choose. -/
theorem chain_start_unique (q : ℕ) (hq : q % 2 = 1) (w : List Bool) {x y x' y' : ℕ}
    (h : ghostTrace q w x y) (h' : ghostTrace q w x' y') (hx : x < 2^w.length)
    (hx' : x' < 2^w.length) : x = x' :=
  Nat.ModEq.eq_of_lt_of_lt (shadow_class q hq w h h') hx hx'

/-- The general growth cap: `L` forced steps multiply `x + q` by at most `(3/2)^L`. -/
theorem shadow_growth_cap (q : ℕ) (hq : q % 2 = 1) (w : List Bool) {x y : ℕ}
    (h : ghostTrace q w x y) : 2^w.length * (y + q) ≤ 3^w.length * (x + q) := by
  induction w generalizing x with
  | nil =>
    have : x = y := h
    simp [this]
  | cons b t ih =>
    obtain ⟨hb, ht⟩ := h
    have hrec := ih ht
    have hstep : 2 * (ghostStep q x + q) ≤ 3 * (x + q) := by
      unfold ghostStep
      split <;> omega
    calc 2^(b :: t).length * (y + q) = 2 * (2^t.length * (y + q)) := by
          rw [List.length_cons, pow_succ]; ring
      _ ≤ 2 * (3^t.length * (ghostStep q x + q)) := Nat.mul_le_mul_left 2 hrec
      _ = 3^t.length * (2 * (ghostStep q x + q)) := by ring
      _ ≤ 3^t.length * (3 * (x + q)) := Nat.mul_le_mul_left _ hstep
      _ = 3^(b :: t).length * (x + q) := by rw [List.length_cons, pow_succ]; ring

private theorem rep_length (w : List Bool) (j : ℕ) :
    (List.replicate j w).flatten.length = j * w.length := by
  induction j with
  | zero => simp
  | succ j ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

private theorem rep_count (w : List Bool) (j : ℕ) :
    (List.replicate j w).flatten.count true = j * w.count true := by
  induction j with
  | zero => simp
  | succ j ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

/-- **Numerator of a repeated word.** `(3^K - 2^L) C(w^j) = (3^(jK) - 2^(jL)) C(w)`,
written without subtraction. -/
theorem ghostSum_replicate (w : List Bool) (j : ℕ) :
    ghostSum (List.replicate j w).flatten * 3^(w.count true) + ghostSum w * 2^(j * w.length) =
      ghostSum (List.replicate j w).flatten * 2^w.length + ghostSum w * 3^(j * w.count true) := by
  induction j with
  | zero => simp [ghostSum]
  | succ j ih =>
    rw [List.replicate_succ, List.flatten_cons, ghostSum_append, rep_count,
      Nat.succ_mul, Nat.succ_mul, pow_add, pow_add]
    zify at ih ⊢
    linear_combination (2:ℤ)^w.length * ih

/-- **The exact shadow law.** Let `w` be a climbing word (`2^L < 3^K`) and
`Q(x) = (3^K - 2^L) x + q C(w)`, the scaled distance from `x` to the negative periodic
point of `w`. If `n` follows `w^j` to `y`, then `2^(jL) Q(y) = 3^(jK) Q(n)`. -/
theorem periodic_shadow_law (q : ℕ) (hq : q % 2 = 1) (w : List Bool) (j : ℕ) {n y : ℕ}
    (hgrow : 2^w.length < 3^(w.count true))
    (h : ghostTrace q (List.replicate j w).flatten n y) :
    2^(j * w.length) * ((3^(w.count true) - 2^w.length) * y + q * ghostSum w) =
      3^(j * w.count true) * ((3^(w.count true) - 2^w.length) * n + q * ghostSum w) := by
  have e := ghostTrace_equation q hq _ n y h
  rw [rep_length, rep_count] at e
  have r := ghostSum_replicate w j
  zify [hgrow.le] at e r ⊢
  linear_combination ((3:ℤ)^(w.count true) - 2^w.length) * e + (q:ℤ) * r

/-- **Bit cost.** Along `j` periods of a climbing word, `2^(jL)` divides `Q(n)`; for a
positive start, `2^(jL) ≤ Q(n)`. Every forced step of a periodic climbing shadow costs
one bit of `Q(n)`, with no renewal inside the stage. -/
theorem periodic_shadow_bit_cost (q : ℕ) (hq : q % 2 = 1) (w : List Bool) (j : ℕ) {n y : ℕ}
    (hgrow : 2^w.length < 3^(w.count true)) (hn : 0 < n)
    (h : ghostTrace q (List.replicate j w).flatten n y) :
    2^(j * w.length) ∣ (3^(w.count true) - 2^w.length) * n + q * ghostSum w ∧
    2^(j * w.length) ≤ (3^(w.count true) - 2^w.length) * n + q * ghostSum w := by
  have law := periodic_shadow_law q hq w j hgrow h
  have hco : Nat.Coprime (2^(j * w.length)) (3^(j * w.count true)) :=
    Nat.Coprime.pow _ _ (by decide)
  have hdvd : 2^(j * w.length) ∣
      3^(j * w.count true) * ((3^(w.count true) - 2^w.length) * n + q * ghostSum w) :=
    ⟨_, law.symm⟩
  have hd := hco.dvd_of_dvd_mul_left hdvd
  refine ⟨hd, Nat.le_of_dvd ?_ hd⟩
  have : 0 < (3^(w.count true) - 2^w.length) * n := Nat.mul_pos (by omega) hn
  omega

/-- **Horizon.** The number of forced steps of a periodic climbing shadow is at most the
bit length of `Q(n)`. -/
theorem periodic_shadow_horizon (q : ℕ) (hq : q % 2 = 1) (w : List Bool) (j : ℕ) {n y : ℕ}
    (hgrow : 2^w.length < 3^(w.count true)) (hn : 0 < n)
    (h : ghostTrace q (List.replicate j w).flatten n y) :
    j * w.length ≤ Nat.log 2 ((3^(w.count true) - 2^w.length) * n + q * ghostSum w) :=
  Nat.le_log_of_pow_le (by decide) (periodic_shadow_bit_cost q hq w j hgrow hn h).2

/-- **No positive integer shadows a climbing periodic word forever.** -/
theorem no_infinite_periodic_shadow (q : ℕ) (hq : q % 2 = 1) (w : List Bool)
    (hgrow : 2^w.length < 3^(w.count true)) {n : ℕ} (hn : 0 < n) :
    ∃ j : ℕ, ∀ y : ℕ, ¬ ghostTrace q (List.replicate j w).flatten n y := by
  refine ⟨Nat.log 2 ((3^(w.count true) - 2^w.length) * n + q * ghostSum w) + 1,
    fun y h => ?_⟩
  have hb := periodic_shadow_horizon q hq w _ hgrow hn h
  have hL : 0 < w.length := by
    rcases Nat.eq_zero_or_pos w.length with h0 | h0
    · have : w = [] := List.length_eq_zero_iff.mp h0
      subst this
      simp at hgrow
    · exact h0
  have := Nat.le_mul_of_pos_right
    (Nat.log 2 ((3^(w.count true) - 2^w.length) * n + q * ghostSum w) + 1) hL
  omega

/-- **Polynomial excursion cap.** `Q(y)^5 ≤ Q(n)^8`: a periodic climbing shadow of any
length lifts a start to at most the power `8/5` of its own scaled size. -/
theorem periodic_shadow_poly_cap (q : ℕ) (hq : q % 2 = 1) (w : List Bool) (j : ℕ) {n y : ℕ}
    (hgrow : 2^w.length < 3^(w.count true)) (hn : 0 < n)
    (h : ghostTrace q (List.replicate j w).flatten n y) :
    ((3^(w.count true) - 2^w.length) * y + q * ghostSum w)^5 ≤
      ((3^(w.count true) - 2^w.length) * n + q * ghostSum w)^8 := by
  have law := periodic_shadow_law q hq w j hgrow h
  have cost := (periodic_shadow_bit_cost q hq w j hgrow hn h).2
  generalize (3^(w.count true) - 2^w.length) * y + q * ghostSum w = Qy at law
  generalize (3^(w.count true) - 2^w.length) * n + q * ghostSum w = Qn at law cost
  have hT : (3^(j * w.count true))^5 ≤ (2^(j * w.length))^8 := by
    have hKL : j * w.count true ≤ j * w.length := Nat.mul_le_mul_left j List.count_le_length
    calc (3^(j * w.count true))^5 ≤ (3^(j * w.length))^5 :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hKL) 5
      _ = (3^5)^(j * w.length) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ (2^8)^(j * w.length) := Nat.pow_le_pow_left (by decide) _
      _ = (2^(j * w.length))^8 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hP : 0 < 2^(j * w.length) := by positivity
  generalize 2^(j * w.length) = P at law cost hT hP
  generalize 3^(j * w.count true) = T at law hT
  have h1 : P^5 * Qy^5 = T^5 * Qn^5 := by rw [← Nat.mul_pow, ← Nat.mul_pow, law]
  have h2 : P^5 * Qy^5 ≤ P^5 * (P^3 * Qn^5) := by
    rw [h1, ← mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_right _ hT
  have h3 : Qy^5 ≤ P^3 * Qn^5 := Nat.le_of_mul_le_mul_left h2 (by positivity)
  calc Qy^5 ≤ P^3 * Qn^5 := h3
    _ ≤ Qn^3 * Qn^5 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cost 3)
    _ = Qn^8 := by ring

/-- **Equality case: Mersenne starts.** `2^N - 1` follows `1^N` to `3^N - 1`, and for the
word `1` the scaled distance is `Q(x) = x + 1`, so `Q(2^N - 1) = 2^N` exactly. -/
theorem mersenne_shadow (N : ℕ) :
    ghostTrace 1 (List.replicate N [true]).flatten (2^N - 1) (3^N - 1) ∧
    (3^([true].count true) - 2^([true].length)) * (2^N - 1) + 1 * ghostSum [true] =
      2^(N * [true].length) := by
  have r := ghostSum_replicate [true] N
  have c1 : ghostSum [true] = 1 := by decide
  have p2 : 1 ≤ 2^N := Nat.one_le_two_pow
  have p3 : 1 ≤ 3^N := Nat.one_le_pow _ _ (by decide)
  simp only [List.count_cons_self, List.count_nil, List.length_cons, List.length_nil, c1,
    Nat.mul_one, Nat.one_mul, zero_add, pow_one] at r ⊢
  refine ⟨?_, by omega⟩
  apply ghostTrace_of_count_equation 1 (by decide)
  rw [rep_length, rep_count]
  simp only [List.count_cons_self, List.count_nil, List.length_cons, List.length_nil,
    Nat.mul_one, zero_add]
  zify [p2, p3] at r ⊢
  linear_combination -r

/-- **Equality case: the shadow of `-5`.** For `j ≥ 1`, `2^(3j) - 5` follows `(110)^j` to
`3^(2j) - 5`; here `Q(x) = x + 5` and `Q(2^(3j) - 5) = 2^(3j)` exactly. -/
theorem neg_five_shadow (j : ℕ) (hj : 0 < j) :
    ghostTrace 1 (List.replicate j [true, true, false]).flatten (2^(3*j) - 5) (3^(2*j) - 5) ∧
    (3^([true, true, false].count true) - 2^([true, true, false].length)) * (2^(3*j) - 5) +
      1 * ghostSum [true, true, false] = 2^(j * [true, true, false].length) := by
  have r := ghostSum_replicate [true, true, false] j
  have c1 : ghostSum [true, true, false] = 5 := by decide
  have cnt : [true, true, false].count true = 2 := by decide
  have len : [true, true, false].length = 3 := by decide
  have p2 : 5 ≤ 2^(3*j) := by
    calc 5 ≤ 2^3 := by decide
      _ ≤ 2^(3*j) := Nat.pow_le_pow_right (by decide) (by omega)
  have p3 : 5 ≤ 3^(2*j) := by
    calc 5 ≤ 3^2 := by decide
      _ ≤ 3^(2*j) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [c1, cnt, len] at r ⊢
  rw [Nat.mul_comm j 3, Nat.mul_comm j 2] at r
  rw [Nat.mul_comm j 3]
  refine ⟨?_, by omega⟩
  apply ghostTrace_of_count_equation 1 (by decide)
  rw [rep_length, rep_count, cnt, len, Nat.mul_comm j 3, Nat.mul_comm j 2]
  zify [p2, p3] at r ⊢
  linear_combination -r

/-! ## Strike 3b. Multi-switch perturbations -/

/-- **The numerator is injective on a signature.** Two words with the same length, the
same number of odd steps and the same numerator are equal. -/
theorem ghostSum_injective : ∀ (w w' : List Bool), w.length = w'.length →
    w.count true = w'.count true → ghostSum w = ghostSum w' → w = w' := by
  intro w
  induction w with
  | nil =>
    intro w' hl _ _
    exact (List.length_eq_zero_iff.mp hl.symm).symm
  | cons b t ih =>
    intro w' hl hc hs
    cases w' with
    | nil => simp at hl
    | cons b' t' =>
      have hl' : t.length = t'.length := by simpa using hl
      have odd3 : ∀ k : ℕ, 3^k % 2 = 1 := fun k => by rw [Nat.pow_mod]; simp
      cases b <;> cases b'
      · have hc' : t.count true = t'.count true := by simpa using hc
        have hs' : ghostSum t = ghostSum t' := by
          simp only [ghostSum] at hs
          omega
        rw [ih t' hl' hc' hs']
      · exfalso
        simp only [ghostSum, ghostMul_eq] at hs
        have := odd3 (t'.count true)
        omega
      · exfalso
        simp only [ghostSum, ghostMul_eq] at hs
        have := odd3 (t.count true)
        omega
      · have hc' : t.count true = t'.count true := by simpa using hc
        have hs' : ghostSum t = ghostSum t' := by
          simp only [ghostSum, ghostMul_eq, hc'] at hs
          omega
        rw [ih t' hl' hc' hs']

/-- **General rigidity.** Two distinct words of one signature whose numerators are both
divisible by `D` have numerators at least `D` apart. Wave 12E's `switching_rigidity` is
the case of one switch, after the unit `2^|p| 3^(k_t)` is cancelled. -/
theorem general_rigidity (D : ℕ) (w w' : List Bool) (hl : w.length = w'.length)
    (hc : w.count true = w'.count true) (hne : w ≠ w') (h1 : D ∣ ghostSum w)
    (h2 : D ∣ ghostSum w') : (D:ℤ) ≤ |(ghostSum w' : ℤ) - ghostSum w| := by
  have hneq : (ghostSum w' : ℤ) - ghostSum w ≠ 0 := by
    intro h
    apply hne
    apply ghostSum_injective w w' hl hc
    have : (ghostSum w : ℤ) = ghostSum w' := by linarith
    exact_mod_cast this
  have hd : (D:ℤ) ∣ (ghostSum w' : ℤ) - ghostSum w :=
    dvd_sub (Int.natCast_dvd_natCast.mpr h2) (Int.natCast_dvd_natCast.mpr h1)
  exact Int.le_of_dvd (abs_pos.mpr hneq) ((dvd_abs _ _).mpr hd)

/-- **Two-site perturbation identity.** Replacing the blocks `a`, `b` by blocks `a'`, `b'`
of the same weights changes the numerator by
`2^|p| 3^(k_t) (3^(k_m + k_b) (C(a') - C(a)) + 2^(|a| + |m|) (C(b') - C(b)))`. -/
theorem two_site_identity (p a a' m b b' t : List Bool) (hla : a'.length = a.length)
    (hca : a'.count true = a.count true) (hlb : b'.length = b.length)
    (hcb : b'.count true = b.count true) :
    (ghostSum (p ++ a' ++ m ++ b' ++ t) : ℤ) - ghostSum (p ++ a ++ m ++ b ++ t) =
      2^p.length * 3^(t.count true) *
        (3^(m.count true + b.count true) * ((ghostSum a' : ℤ) - ghostSum a) +
          2^(a.length + m.length) * ((ghostSum b' : ℤ) - ghostSum b)) := by
  simp only [ghostSum_append, List.length_append, hla, hca, hlb, hcb]
  push_cast
  ring

/-- **Two-site collision criterion.** For `M` prime to 6 and a word whose numerator is
divisible by `M`, the two-site perturbation is again divisible by `M` exactly when `M`
divides the reduced difference `3^(k_m + k_b) ΔC_a + 2^(|a| + |m|) ΔC_b`. -/
theorem two_site_collision_iff (M : ℕ) (hM2 : Nat.Coprime M 2) (hM3 : Nat.Coprime M 3)
    (p a a' m b b' t : List Bool) (hla : a'.length = a.length)
    (hca : a'.count true = a.count true) (hlb : b'.length = b.length)
    (hcb : b'.count true = b.count true) (h1 : M ∣ ghostSum (p ++ a ++ m ++ b ++ t)) :
    M ∣ ghostSum (p ++ a' ++ m ++ b' ++ t) ↔
      (M:ℤ) ∣ 3^(m.count true + b.count true) * ((ghostSum a' : ℤ) - ghostSum a) +
        2^(a.length + m.length) * ((ghostSum b' : ℤ) - ghostSum b) := by
  have id := two_site_identity p a a' m b b' t hla hca hlb hcb
  have h1Z : (M:ℤ) ∣ (ghostSum (p ++ a ++ m ++ b ++ t) : ℤ) := Int.natCast_dvd_natCast.mpr h1
  have hco : IsCoprime (M:ℤ) ((2:ℤ)^p.length * 3^(t.count true)) := by
    have : Nat.Coprime M (2^p.length * 3^(t.count true)) :=
      Nat.Coprime.mul_right (Nat.Coprime.pow_right _ hM2) (Nat.Coprime.pow_right _ hM3)
    have := Nat.isCoprime_iff_coprime.mpr this
    push_cast at this
    exact this
  constructor
  · intro h2
    have h2Z : (M:ℤ) ∣ (ghostSum (p ++ a' ++ m ++ b' ++ t) : ℤ) :=
      Int.natCast_dvd_natCast.mpr h2
    have hd := dvd_sub h2Z h1Z
    rw [id] at hd
    exact hco.dvd_of_dvd_mul_left hd
  · intro hred
    have hd : (M:ℤ) ∣ (ghostSum (p ++ a' ++ m ++ b' ++ t) : ℤ) -
        ghostSum (p ++ a ++ m ++ b ++ t) := by
      rw [id]
      exact Dvd.dvd.mul_left hred _
    have := (dvd_sub_left h1Z).mp hd
    exact Int.natCast_dvd_natCast.mp this

/-- **Two-site rigidity window.** If both words are divisible by `M` and they differ, then
`M` is at most the absolute value of the reduced difference. Two switches can collide
modulo `M` only when the sites are far enough apart for the reduced difference to reach
`M`. -/
theorem two_site_rigidity (M : ℕ) (hM2 : Nat.Coprime M 2) (hM3 : Nat.Coprime M 3)
    (p a a' m b b' t : List Bool) (hla : a'.length = a.length)
    (hca : a'.count true = a.count true) (hlb : b'.length = b.length)
    (hcb : b'.count true = b.count true)
    (hne : p ++ a ++ m ++ b ++ t ≠ p ++ a' ++ m ++ b' ++ t)
    (h1 : M ∣ ghostSum (p ++ a ++ m ++ b ++ t)) (h2 : M ∣ ghostSum (p ++ a' ++ m ++ b' ++ t)) :
    (M:ℤ) ≤ |3^(m.count true + b.count true) * ((ghostSum a' : ℤ) - ghostSum a) +
        2^(a.length + m.length) * ((ghostSum b' : ℤ) - ghostSum b)| := by
  have hd := (two_site_collision_iff M hM2 hM3 p a a' m b b' t hla hca hlb hcb h1).mp h2
  have id := two_site_identity p a a' m b b' t hla hca hlb hcb
  have hneq : 3^(m.count true + b.count true) * ((ghostSum a' : ℤ) - ghostSum a) +
        2^(a.length + m.length) * ((ghostSum b' : ℤ) - ghostSum b) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at id
    apply hne
    apply ghostSum_injective
    · simp only [List.length_append, hla, hlb]
    · simp only [List.count_append, hca, hcb]
    · have : (ghostSum (p ++ a ++ m ++ b ++ t) : ℤ) = ghostSum (p ++ a' ++ m ++ b' ++ t) := by
        linarith
      exact_mod_cast this
  exact Int.le_of_dvd (abs_pos.mpr hneq) ((dvd_abs _ _).mpr hd)

/-- **Double switches always collide somewhere.** For any blocks `u`, `v` of joint
signature `(k, s)`, both `(uv)(uv)` and `(vu)(vu)` have numerators divisible by
`2^s + 3^k`. -/
theorem double_switch_collision (u v : List Bool) :
    (2^(u.length + v.length) + 3^(u.count true + v.count true)) ∣
      ghostSum ((u ++ v) ++ (u ++ v)) ∧
    (2^(u.length + v.length) + 3^(u.count true + v.count true)) ∣
      ghostSum ((v ++ u) ++ (v ++ u)) := by
  constructor
  · rw [ghostSum_append (u ++ v) (u ++ v), List.length_append, List.count_append]
    exact ⟨ghostSum (u ++ v), by ring⟩
  · rw [ghostSum_append (v ++ u) (v ++ u), List.length_append, List.count_append,
      Nat.add_comm v.length, Nat.add_comm (v.count true)]
    exact ⟨ghostSum (v ++ u), by ring⟩

/-- **`switching_rigidity` does not extend to two switches.** With `u = 1`, `v = 0` and
`D = 7`: the words `1010` and `0101` differ by two climb/fall switches, both numerators
are divisible by 7, 7 is prime to 6, and 7 exceeds the commutator `C(vu) - C(uv) = 1`.
The same holds for the non-rotation pair `11010010`, `10101010` (the cycle of `3n+25`
through 19 against its root cycle) and, modulo 25, for `11001100`, `10101010` (the two
cycles of `3n+7`). -/
theorem switching_rigidity_fails_for_two :
    (7 ∣ ghostSum ([] ++ [true, false] ++ [] ++ [true, false] ++ []) ∧
      7 ∣ ghostSum ([] ++ [false, true] ++ [] ++ [false, true] ++ []) ∧
      ghostSum ([false] ++ [true]) - ghostSum ([true] ++ [false]) = 1) ∧
    (7 ∣ ghostSum ([true] ++ [true, false] ++ [] ++ [true, false] ++ [false, true, false]) ∧
      7 ∣ ghostSum ([true] ++ [false, true] ++ [] ++ [false, true] ++ [false, true, false]) ∧
      ghostSum [true, true, false, true, false, false, true, false] = 19 * 7 ∧
      ghostSum [true, false, true, false, true, false, true, false] = 25 * 7) ∧
    (25 ∣ ghostSum ([true] ++ [true, false] ++ [false, true] ++ [true, false] ++ [false]) ∧
      25 ∣ ghostSum ([true] ++ [false, true] ++ [false, true] ++ [false, true] ++ [false]) ∧
      ghostSum [true, true, false, false, true, true, false, false] = 5 * 25 ∧
      ghostSum [true, false, true, false, true, false, true, false] = 7 * 25) ∧
    Nat.Coprime 7 2 ∧ Nat.Coprime 7 3 ∧ Nat.Coprime 25 2 ∧ Nat.Coprime 25 3 := by
  decide

/-- The reduced differences of the three witnesses are exactly `7`, `7` and `25`: each
sits on the boundary of `two_site_rigidity`. -/
theorem two_switch_witness_reduced :
    (3:ℤ)^(([] : List Bool).count true + [true, false].count true) *
        ((ghostSum [false, true] : ℤ) - ghostSum [true, false]) +
      2^([true, false].length + ([] : List Bool).length) *
        ((ghostSum [false, true] : ℤ) - ghostSum [true, false]) = 7 ∧
    (3:ℤ)^([false, true].count true + [true, false].count true) *
        ((ghostSum [false, true] : ℤ) - ghostSum [true, false]) +
      2^([true, false].length + [false, true].length) *
        ((ghostSum [false, true] : ℤ) - ghostSum [true, false]) = 25 := by
  decide

end Shadow

/-! ## Axiom audit -/

#print axioms denominator_of_gap
#print axioms denominator_t8
#print axioms denominator_t12
#print axioms pow_gap_ge_two_pow
#print axioms pow_gap_exceptions
#print axioms idealWaring_denominator
#print axioms idealWaring_denominator_unconditional
#print axioms dfits_one_iff
#print axioms dpath_one_iff
#print axioms DFits.affine
#print axioms DPath.identity
#print axioms dpath_cycle_identity
#print axioms dpath_fallSum_pos
#print axioms dpath_sign
#print axioms dpath_waring_ceiling_unconditional
#print axioms dpath_strong_ceiling
#print axioms multi_circuit_waring_valley_ceiling_unconditional
#print axioms strong_valley_ceiling
#print axioms carry_gap_ge_two
#print axioms t8_valley_ceiling
#print axioms t12_valley_ceiling
#print axioms dpath_carry_gap_pos
#print axioms one_circuit_cofactor_le
#print axioms plus5_two_circuit_cycle
#print axioms plus13_two_circuit_cycle
#print axioms plus13_two_circuit_cycle'
#print axioms plus13_three_circuit_cycle
#print axioms plus5_six_circuit_cycle
#print axioms two_circuit_cofactor_exceeds
#print axioms waring_blind_countermodels
#print axioms ceiling_holds_on_countermodels
#print axioms two_circuit_sign_shared
#print axioms closes_fails_of_large
#print axioms closes_implies_lt
#print axioms circuit_ceiling_finite
#print axioms closes_of_succ
#print axioms closes_mono_exponent
#print axioms roth_wall_at_two_pow_71
#print axioms t12_wall_at_two_pow_71
#print axioms t12_actual_constant_closes_nothing
#print axioms scalar_pseudo_cycle
#print axioms stepD_one
#print axioms stepD_two_mul
#print axioms stepD_odd
#print axioms mem_basinD_self
#print axioms stepD_mul
#print axioms stepD_iterate_mul
#print axioms basinD_root_iff
#print axioms stepD_gcd
#print axioms stepD_iterate_gcd
#print axioms basinD_gcd
#print axioms basinD_avoids_bad_primes
#print axioms basinD_backClosed
#print axioms DBackClosed.pow_two_mul
#print axioms resEdge_stepD_iff
#print axioms stepD_closed_contains
#print axioms tw_count_rules
#print axioms strip_explicit
#print axioms plusD_class_domination
#print axioms plusD_tree_growth
#print axioms plusD_basin_class_growth
#print axioms ClassGrowth.unbounded
#print axioms no_residue_filter_separates
#print axioms basinD_disjoint_of_cycles
#print axioms plus5_two_basins
#print axioms plus13_two_basins
#print axioms plus11_two_basins
#print axioms plus7_basin
#print axioms frozen_root_basin_growth
#print axioms plus5_plus13_filter_blind
#print axioms multi_basin_family
#print axioms plus5_three_properties_not_universal
#print axioms stepD23_square_invariant
#print axioms stepD23_iterate_square
#print axioms basinD23_square
#print axioms plus23_filter_separates
#print axioms shadow_class
#print axioms shadow_lift
#print axioms post_horizon_fair
#print axioms chain_start_unique
#print axioms shadow_growth_cap
#print axioms ghostSum_replicate
#print axioms periodic_shadow_law
#print axioms periodic_shadow_bit_cost
#print axioms periodic_shadow_horizon
#print axioms no_infinite_periodic_shadow
#print axioms periodic_shadow_poly_cap
#print axioms mersenne_shadow
#print axioms neg_five_shadow
#print axioms ghostSum_injective
#print axioms general_rigidity
#print axioms two_site_identity
#print axioms two_site_collision_iff
#print axioms two_site_rigidity
#print axioms double_switch_collision
#print axioms switching_rigidity_fails_for_two
#print axioms two_switch_witness_reduced

end Collatz.Wave12.RedTeam
