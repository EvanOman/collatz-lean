import Collatz.Wave13.GlobalCutCouplingAndSignAsymmetry
import Collatz.Wave13.MersenneCoalescenceAndCarryRenewal
import Collatz.Wave13.TwoSwitchCollisionsAndValleyForcing
import Collatz.Theory.EffectiveLinearFormsAndPade

/-!
# Wave 13D (Red-Team): three strikes on Wave 13

## Strike 1 — how far valleys spread, and what T13's window closes

* `dfits_exponent`, `dfits_valley_exponent`, `dpath_valley_exponent`: one circuit of `3n+d`
  raises the valley exponent by at most `8/5`, so `m` circuits give
  `(z + d)^(5^m) ≤ (x + d)^(8^m)`. `mersenne_circuit_saturates`: on the frozen map the
  one-circuit bound is attained with exponent `log₂ 3` exactly.
* `dpath_drift_le`, `window_forces_flat_arcs`: the valley ratio dominates the drift
  `3^K / 2^S` of every arc, so a valley window `[N, 2^T)` is a flatness condition on the
  parity word.
* `two_circuit_rational_cycle` (`famD`, `famX`, `famY`): every two-circuit signature with first
  fall one is an explicit cycle of `3n + D`. `square_window_escape_41_65`,
  `square_window_escape_306_485`: rational valleys with floor `86` and exponent four, floor
  `977` and exponent eighteen. `balanced_signature_exists`, `rational_no_polynomial_ceiling`:
  for every `C` a two-circuit rational cycle with `2 ≤ x/D ≤ 8` and `y/D ≥ (x/D)^(C+1)`.
* `dRun_sound`, `plus439_escapes_square_window`, `plus13_escapes_rational_square_window`:
  a primitive 48-circuit integer cycle of `3n + 439` with least valley `4513 > 10 · 439` and a
  valley above `4513^2`; a five-circuit cycle of `3n + 13` outside the rational square window.
* `t13_sharp_valley_test`, `t13_window_chain`, `closesLin`, `budgetLe`, `closesPow9`,
  `closesLin_sound`, `budgetLe_sound`, `closesLin_mono`, `budgetLe_anti`,
  `t13_window_excludes_shell`, `t13_window_ceiling_71`: the chain `1/(82 K)` ∘ `M^7` budget
  with T13's proved constants, as a decidable closing inequality with soundness.
  `t13_exact_ceilings`: it closes 64 circuits at `2^71` and 106 at `2^100`.
  `t13_cutoff_slack`, `t13_cutoff_crossover`, `t13_large_cutoff_crossover`,
  `t13_power_bound_ceilings`: the `10^105` cutoff first binds at the floor `2^365`
  (fallback `1/(12000 K)`: 499 circuits); the `10^3500` cutoff binds at `2^11655`, where the
  exponent-nine measure closes 1974 circuits against 18113.

## Strike 2 — word collapse is blind to the sign, to `d`, and to the target

* `oddCountZ`, `FollowsZ`, `shadowZ`, `followsZ_shadow`, `exists_followerZ`,
  `exists_scaled_two_pow_cong`, `every_word_hits_target`: for every `d` prime to `6` of either
  sign, every `c` prime to `3` and every finite parity word `w`, a positive follower of `w`
  under `3n + d` lands exactly on `c · 2^N` and reaches `c`.
* `every_word_hits_cycle_minus`, `no_prefix_classifier_minus`, `every_word_hits_cycle_plus5`,
  `every_word_hits_target_plus`: under `3n - 1` every word has followers ending in each of the
  cycles through `1`, `5`, `17`, pairwise separated; the same for three cycles of `3n + 5`;
  on `3n + 1` every word is compatible with every target `c` prime to `3`.
* `follows_all_odd`, `all_odd_collapse_lower`, `three_pow_dvd_two_pow_add_one`,
  `all_odd_collapse_attained`, `all_odd_collapse_lower_minus`: a follower of `1^L` that sits
  on `2^N` has `N ≥ 3^(L-1)`, with equality attained.
* `oddCountZ_minus_eq`, `card_oddCountZ_minus_eq`, `card_coefficientSurvivorsMinus`,
  `coefficient_survivors_minus_exp_decay`, `growthZ_minus`, `terras_survivors_minus_exp_decay`,
  `minus_cycle_survivors`: the binomial law of odd-step counts and Wave 13B's decay
  `0.96891^B` hold verbatim for `3n - 1`, whose survivor sets contain `5` and `17` at every
  horizon.

## Strike 3 — what the switch count bounds, and what it does not

* `switchPath_pos`, `switch_count_bound_of_window`, `switch_count_lower_bound_vacuous`,
  `denominator_switch_clause_vacuous`, `barina_n27_switch_clause_vacuous`: the inequality
  asserted by Wave 13E's `switch_count_lower_bound` is strictly weaker than the third clause of
  `window_rigidity`; it never forces `r · B ≥ 2`.
* `WSwitchPath`, `WSwitchPath.diff_le`, `weighted_switch_bound`: the bound that does bind,
  `D ≤ Σ 2^|p| 3^(k_t) |commutator|`.
* `ghostSum_square`, `unit_switch_collision`, `unit_switch_weight`: two adjacent
  transpositions of commutator one, a half-period apart, collide modulo `2^x + 3^y` for every
  `x, y`; the weighted bound is attained up to a unit.
* `half_period_double_switch`, `half_period_collision_iff`: a double switch at half-period
  distance collides modulo `2^(2s) - 3^(2k)` iff `2^s - 3^k` divides the commutator of one
  block.

Nothing here proves or refutes `Collatz.Conjecture`.
-/

set_option maxRecDepth 100000

namespace Collatz.Wave13D

open Collatz.Theory Collatz.Wave12.RedTeam Collatz.Wave1.AdversarialBarriers
open Collatz.Wave11.ArchimedeanSignAndPadicBaker
open Collatz.Wave13B (Tz T oddCount Follows)

/-! ## Strike 1. How far valleys can spread, and what T13's window closes -/

section ValleySpread

/-- **One circuit raises the valley exponent by at most `8/5`.** For every `d`,
`(2^fall · y + d)^5 ≤ (x + d)^8`: since `3^5 < 2^8`, `log(y + d) ≤ 1.6 · log(x + d)`. -/
theorem dfits_exponent {d : ℕ} {c : Circuit} {x y : ℕ} (h : DFits d c x y) :
    (2 ^ c.fall * y + d) ^ 5 ≤ (x + d) ^ 8 := by
  obtain ⟨a, _, _, hx, hy, ho⟩ := h
  have ha : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0, Nat.mul_zero] at hy
    have h2 : 2 ^ c.fall * y = 0 := by omega
    rcases Nat.mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 (by positivity)
    · omega
  have h35 : (3 ^ c.rise) ^ 5 ≤ (2 ^ c.rise) ^ 8 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm c.rise 5, Nat.mul_comm c.rise 8, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) _
  rw [hy, hx]
  calc (3 ^ c.rise * a) ^ 5 = (3 ^ c.rise) ^ 5 * a ^ 5 := mul_pow _ _ _
    _ ≤ (2 ^ c.rise) ^ 8 * a ^ 8 :=
      Nat.mul_le_mul h35 (Nat.pow_le_pow_right ha (by decide))
    _ = (2 ^ c.rise * a) ^ 8 := (mul_pow _ _ _).symm

theorem dfits_valley_exponent {d : ℕ} {c : Circuit} {x y : ℕ} (h : DFits d c x y) :
    (y + d) ^ 5 ≤ (x + d) ^ 8 := by
  refine le_trans (Nat.pow_le_pow_left ?_ 5) (dfits_exponent h)
  have : y ≤ 2 ^ c.fall * y := Nat.le_mul_of_pos_left _ (by positivity)
  omega

/-- **The a-priori spread ceiling.** Across `m` circuits of `3n+d`,
`(z + d)^(5^m) ≤ (x + d)^(8^m)`: the valley exponent is at most `1.6^m`. This is the
exponential budget `K ≤ B^m log₂ X` of Wave 12D; a polynomial valley ceiling is a different
statement, not a consequence. -/
theorem dpath_valley_exponent {d x z : ℕ} {cs : List Circuit} (h : DPath d x cs z) :
    (z + d) ^ 5 ^ cs.length ≤ (x + d) ^ 8 ^ cs.length := by
  induction h with
  | nil n => simp
  | @cons x y z c cs f _ ih =>
    rw [List.length_cons]
    calc (z + d) ^ 5 ^ (cs.length + 1) = ((z + d) ^ 5 ^ cs.length) ^ 5 := by
          rw [← pow_mul, pow_succ]
      _ ≤ ((y + d) ^ 8 ^ cs.length) ^ 5 := Nat.pow_le_pow_left ih 5
      _ = ((y + d) ^ 5) ^ 8 ^ cs.length := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ ((x + d) ^ 8) ^ 8 ^ cs.length := Nat.pow_le_pow_left (dfits_valley_exponent f) _
      _ = (x + d) ^ 8 ^ (cs.length + 1) := by rw [← pow_mul, pow_succ, Nat.mul_comm]

/-- **The one-circuit bound is attained on the frozen map.** For odd `k` the Mersenne valley
`2^k - 1` makes the circuit `(k, 1)` to `(3^k - 1)/2`: here `x + 1 = 2^k` and
`2 y + 1 = 3^k`, so `log(2y + 1) / log(x + 1) = log₂ 3` exactly. -/
theorem mersenne_circuit_saturates (k : ℕ) (hk : k % 2 = 1) :
    (⟨k, 1⟩ : Circuit).Fits (2 ^ k - 1) ((3 ^ k - 1) / 2) ∧
      2 ^ k - 1 + 1 = 2 ^ k ∧ 2 * ((3 ^ k - 1) / 2) + 1 = 3 ^ k := by
  have h8 := Collatz.Wave13B.three_pow_odd_mod_eight k hk
  have h2 : 0 < 2 ^ k := by positivity
  have h3 : 0 < 3 ^ k := by positivity
  refine ⟨⟨1, ?_, ?_, ?_, ?_, ?_⟩, by omega, by omega⟩
  · show 0 < k
    omega
  · show 0 < 1
    decide
  · show 2 ^ k - 1 + 1 = 2 ^ k * 1
    omega
  · show 2 ^ 1 * ((3 ^ k - 1) / 2) + 1 = 3 ^ k * 1
    omega
  · show (3 ^ k - 1) / 2 % 2 = 1
    omega

/-- **The valley ratio dominates the drift.** Along every path of `3n+d`,
`3^K (x + d) ≤ 2^S (z + d)`. -/
theorem dpath_drift_le {d x z : ℕ} {cs : List Circuit} (h : DPath d x cs z) :
    3 ^ circuitOdds cs * (x + d) ≤ 2 ^ circuitSteps cs * (z + d) := by
  have id := h.identity
  have hF : (0 : ℤ) ≤ d * (circuitFallSum cs : ℤ) := by positivity
  have : ((3 ^ circuitOdds cs * (x + d) : ℕ) : ℤ) ≤ ((2 ^ circuitSteps cs * (z + d) : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast this

/-- **A valley window is a flatness condition on the word.** If an arc starts at a valley
`x ≥ N` and ends at a valley `z` with `z + d ≤ 2^T`, its drift obeys `3^K N ≤ 2^(S + T)`.
Under the square window `[2^(50e), 2^(100e))` every arc of the cycle has
`3^K / 2^S ≤ 2^(50e)`. -/
theorem window_forces_flat_arcs {d x z N T : ℕ} {cs : List Circuit} (h : DPath d x cs z)
    (floor : N ≤ x) (ceil : z + d ≤ 2 ^ T) :
    3 ^ circuitOdds cs * N ≤ 2 ^ (circuitSteps cs + T) := by
  calc 3 ^ circuitOdds cs * N ≤ 3 ^ circuitOdds cs * (x + d) :=
        Nat.mul_le_mul_left _ (by omega)
    _ ≤ 2 ^ circuitSteps cs * (z + d) := dpath_drift_le h
    _ ≤ 2 ^ circuitSteps cs * 2 ^ T := Nat.mul_le_mul_left _ ceil
    _ = 2 ^ (circuitSteps cs + T) := (pow_add _ _ _).symm

/-! ### The two-circuit rational family `1^k₁ 0 1^k₂ 0^l` -/

private theorem two_circuit_core (A B L T₁ T₂ D : ℕ) (hA : A ≤ T₁) (hB : B ≤ T₂) (hL : 2 ≤ L)
    (hAe : A % 2 = 0) (hBe : B % 2 = 0) (hT1 : T₁ % 2 = 1) (hT2 : T₂ % 2 = 1)
    (hD : D + T₁ * T₂ = 2 * A * B * L) :
    D ≤ A * (T₂ + 2 * B * (L - 1)) ∧ D ≤ B * (A * L + T₁ * (L - 1)) ∧
      2 * (B * (A * L + T₁ * (L - 1)) - D) + D = T₁ * (T₂ + 2 * B * (L - 1)) ∧
      L * (A * (T₂ + 2 * B * (L - 1)) - D) + D = T₂ * (A * L + T₁ * (L - 1)) ∧
      (A * (T₂ + 2 * B * (L - 1)) - D) % 2 = 1 ∧ (B * (A * L + T₁ * (L - 1)) - D) % 2 = 1 := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 2 := ⟨L - 2, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, T₁ = A + u := ⟨T₁ - A, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, T₂ = B + v := ⟨T₂ - B, by omega⟩
  have hL1 : L' + 2 - 1 = L' + 1 := by omega
  rw [hL1]
  have hDa : D ≤ A * (B + v + 2 * B * (L' + 1)) := by
    nlinarith [Nat.zero_le (A * v), Nat.zero_le (u * B), Nat.zero_le (u * v)]
  have hDb : D ≤ B * (A * (L' + 2) + (A + u) * (L' + 1)) := by
    nlinarith [Nat.zero_le (A * v), Nat.zero_le (u * B), Nat.zero_le (u * v),
      Nat.zero_le (u * B * L')]
  have hDz : (D : ℤ) + ((A : ℤ) + u) * ((B : ℤ) + v) = 2 * A * B * ((L' : ℤ) + 2) := by
    exact_mod_cast hD
  have hDodd : D % 2 = 1 := by
    have h1 : (D + (A + u) * (B + v)) % 2 = 0 := by
      rw [hD, Nat.mul_assoc, Nat.mul_assoc]
      exact Nat.mul_mod_right 2 _
    have h2 : ((A + u) * (B + v)) % 2 = 1 := by rw [Nat.mul_mod, hT1, hT2]
    omega
  have hAa : (A * (B + v + 2 * B * (L' + 1))) % 2 = 0 := by rw [Nat.mul_mod, hAe]; simp
  have hBb : (B * (A * (L' + 2) + (A + u) * (L' + 1))) % 2 = 0 := by
    rw [Nat.mul_mod, hBe]; simp
  refine ⟨hDa, hDb, ?_, ?_, by omega, by omega⟩
  · zify [hDb]
    linear_combination (-1 : ℤ) * hDz
  · zify [hDa]
    linear_combination (-((L' : ℤ) + 1)) * hDz

/-- Denominator, first valley and second valley of the rational cycle of the word
`1^k₁ 0 1^k₂ 0^l`, as an integer cycle of `3n + D`. -/
def famD (k₁ k₂ l : ℕ) : ℕ := 2 ^ (k₁ + k₂ + l + 1) - 3 ^ (k₁ + k₂)
def famX (k₁ k₂ l : ℕ) : ℕ := 2 ^ k₁ * (3 ^ k₂ + 2 * 2 ^ k₂ * (2 ^ l - 1)) - famD k₁ k₂ l
def famY (k₁ k₂ l : ℕ) : ℕ := 2 ^ k₂ * (2 ^ k₁ * 2 ^ l + 3 ^ k₁ * (2 ^ l - 1)) - famD k₁ k₂ l

private theorem fam_core (k₁ k₂ l : ℕ) (h₁ : 0 < k₁) (h₂ : 0 < k₂) (hl : 0 < l)
    (hD : 3 ^ (k₁ + k₂) < 2 ^ (k₁ + k₂ + l + 1)) :
    famD k₁ k₂ l ≤ 2 ^ k₁ * (3 ^ k₂ + 2 * 2 ^ k₂ * (2 ^ l - 1)) ∧
      famD k₁ k₂ l ≤ 2 ^ k₂ * (2 ^ k₁ * 2 ^ l + 3 ^ k₁ * (2 ^ l - 1)) ∧
      2 * famY k₁ k₂ l + famD k₁ k₂ l = 3 ^ k₁ * (3 ^ k₂ + 2 * 2 ^ k₂ * (2 ^ l - 1)) ∧
      2 ^ l * famX k₁ k₂ l + famD k₁ k₂ l =
        3 ^ k₂ * (2 ^ k₁ * 2 ^ l + 3 ^ k₁ * (2 ^ l - 1)) ∧
      famX k₁ k₂ l % 2 = 1 ∧ famY k₁ k₂ l % 2 = 1 :=
  two_circuit_core (2 ^ k₁) (2 ^ k₂) (2 ^ l) (3 ^ k₁) (3 ^ k₂) (famD k₁ k₂ l)
    (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
    (by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hl)
    (by
      obtain ⟨j, rfl⟩ : ∃ j, k₁ = j + 1 := ⟨k₁ - 1, by omega⟩
      rw [pow_succ]; omega)
    (by
      obtain ⟨j, rfl⟩ : ∃ j, k₂ = j + 1 := ⟨k₂ - 1, by omega⟩
      rw [pow_succ]; omega)
    (by rw [Nat.pow_mod]; simp) (by rw [Nat.pow_mod]; simp)
    (by
      unfold famD
      rw [← pow_add, Nat.sub_add_cancel hD.le]
      ring)

/-- **Every two-circuit signature with first fall one is a rational cycle.** For all
`k₁, k₂, l ≥ 1` with `3^(k₁+k₂) < 2^(k₁+k₂+l+1)`, the circuits `(k₁, 1)`, `(k₂, l)` close up in
`3n + D` at the explicit valleys `famX`, `famY`. -/
theorem two_circuit_rational_cycle (k₁ k₂ l : ℕ) (h₁ : 0 < k₁) (h₂ : 0 < k₂) (hl : 0 < l)
    (hD : 3 ^ (k₁ + k₂) < 2 ^ (k₁ + k₂ + l + 1)) :
    DFits (famD k₁ k₂ l) ⟨k₁, 1⟩ (famX k₁ k₂ l) (famY k₁ k₂ l) ∧
      DFits (famD k₁ k₂ l) ⟨k₂, l⟩ (famY k₁ k₂ l) (famX k₁ k₂ l) ∧
      DPath (famD k₁ k₂ l) (famX k₁ k₂ l) [⟨k₁, 1⟩, ⟨k₂, l⟩] (famX k₁ k₂ l) := by
  obtain ⟨hDa, hDb, e3, e4, ox, oy⟩ := fam_core k₁ k₂ l h₁ h₂ hl hD
  have f1 : DFits (famD k₁ k₂ l) ⟨k₁, 1⟩ (famX k₁ k₂ l) (famY k₁ k₂ l) :=
    ⟨3 ^ k₂ + 2 * 2 ^ k₂ * (2 ^ l - 1), h₁, Nat.one_pos, Nat.sub_add_cancel hDa,
      by rw [pow_one]; exact e3, oy⟩
  have f2 : DFits (famD k₁ k₂ l) ⟨k₂, l⟩ (famY k₁ k₂ l) (famX k₁ k₂ l) :=
    ⟨2 ^ k₁ * 2 ^ l + 3 ^ k₁ * (2 ^ l - 1), h₂, hl, Nat.sub_add_cancel hDb, e4, ox⟩
  exact ⟨f1, f2, .cons f1 (.cons f2 (.nil _))⟩

/-- **A rational cycle outside the square window at floor `86`.** The word
`1^40 0 1 0^23` (signature `(41, 65)`, the convergent `65/41`) is a two-circuit cycle of
`3n + D`, `D = 2^65 - 3^41`, primitive, whose rational valleys `x/D`, `y/D` satisfy
`86 ≤ x/D < 87` and `y/D ≥ (x/D)^4`. -/
theorem square_window_escape_41_65 :
    DPath (famD 40 1 23) (famX 40 1 23) [⟨40, 1⟩, ⟨1, 23⟩] (famX 40 1 23) ∧
      DFits (famD 40 1 23) ⟨40, 1⟩ (famX 40 1 23) (famY 40 1 23) ∧
      famD 40 1 23 = 2 ^ 65 - 3 ^ 41 ∧ Nat.Coprime (famX 40 1 23) (famD 40 1 23) ∧
      86 * famD 40 1 23 ≤ famX 40 1 23 ∧ famX 40 1 23 < 87 * famD 40 1 23 ∧
      famX 40 1 23 ^ 4 ≤ famY 40 1 23 * famD 40 1 23 ^ 3 := by
  obtain ⟨f1, _, pth⟩ := two_circuit_rational_cycle 40 1 23 (by decide) (by decide) (by decide)
    (by decide)
  refine ⟨pth, f1, rfl, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The same at floor `977`, exponent eighteen.** The word `1^305 0 1 0^178` (signature
`(306, 485)`) has rational valleys with `977 ≤ x/D < 978` and `y/D ≥ (x/D)^18`. -/
theorem square_window_escape_306_485 :
    DPath (famD 305 1 178) (famX 305 1 178) [⟨305, 1⟩, ⟨1, 178⟩] (famX 305 1 178) ∧
      famD 305 1 178 = 2 ^ 485 - 3 ^ 306 ∧
      977 * famD 305 1 178 ≤ famX 305 1 178 ∧ famX 305 1 178 < 978 * famD 305 1 178 ∧
      famX 305 1 178 ^ 18 ≤ famY 305 1 178 * famD 305 1 178 ^ 17 := by
  obtain ⟨_, _, pth⟩ := two_circuit_rational_cycle 305 1 178 (by decide) (by decide)
    (by decide) (by decide +kernel)
  refine ⟨pth, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Signatures with `9/8 ≤ 2^S / 3^K ≤ 4/3` exist with `K` as large as we please. -/
theorem balanced_signature_exists : ∀ n : ℕ, ∃ K S : ℕ, n ≤ K ∧ 3 ≤ K ∧
    9 * 3 ^ K ≤ 8 * 2 ^ S ∧ 3 * 2 ^ S ≤ 4 * 3 ^ K
  | 0 => ⟨3, 5, by decide, by decide, by decide, by decide⟩
  | n + 1 => by
    obtain ⟨K, S, hn, h3, lo, hi⟩ := balanced_signature_exists n
    by_cases h : 81 * 3 ^ K ≤ 64 * 2 ^ S
    · refine ⟨K + 2, S + 3, by omega, by omega, ?_, ?_⟩ <;>
        (rw [pow_add, pow_add]; norm_num; omega)
    · refine ⟨K + 5, S + 8, by omega, by omega, ?_, ?_⟩ <;>
        (rw [pow_add, pow_add]; norm_num; omega)

private theorem three_pow_ge (j K : ℕ) (h : 2 * j ≤ K) : 2 ^ (K + j) ≤ 3 ^ K := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  calc 2 ^ (2 * j + e + j) = 8 ^ j * 2 ^ e := by
        rw [show 2 * j + e + j = 3 * j + e by omega, pow_add, pow_mul]
        norm_num
    _ ≤ 9 ^ j * 3 ^ e :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
    _ = 3 ^ (2 * j + e) := by
        rw [pow_add, pow_mul]
        norm_num

private theorem ceiling_core (A T L D X Y G : ℕ) (hL : 2 ≤ L) (hD : D + 3 * T = 4 * A * L)
    (hX : X + D = A * (3 + 2 * 2 * (L - 1))) (hY : Y + D = 2 * (A * L + T * (L - 1)))
    (lo : 9 * (3 * T) ≤ 8 * (4 * A * L)) (hi : 3 * (4 * A * L) ≤ 4 * (3 * T))
    (hG : 8 * G * A ≤ T) (hG1 : 1 ≤ G) : 2 * D ≤ X ∧ X ≤ 8 * D ∧ G * D ≤ Y := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 2 := ⟨L - 2, by omega⟩
  have hL1 : L' + 2 - 1 = L' + 1 := by omega
  rw [hL1] at hX hY
  have e1 : A * (3 + 2 * 2 * (L' + 1)) = 4 * (A * (L' + 2)) - A := by
    have : A * (3 + 2 * 2 * (L' + 1)) + A = 4 * (A * (L' + 2)) := by ring
    omega
  have e2 : 4 * A * (L' + 2) = 4 * (A * (L' + 2)) := by ring
  rw [e2] at hD lo hi
  rw [e1] at hX
  have hApos : A ≤ A * (L' + 2) := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨by omega, by omega, ?_⟩
  -- `(G + 1) D ≤ 4 G · 2 A L ≤ T L ≤ 2 T (L - 1)`
  have hDle : D ≤ 4 * (A * (L' + 2)) := by omega
  have h1 : (G + 1) * D ≤ 8 * G * (A * (L' + 2)) := by
    calc (G + 1) * D ≤ (G + 1) * (4 * (A * (L' + 2))) := Nat.mul_le_mul_left _ hDle
      _ ≤ (2 * G) * (4 * (A * (L' + 2))) := Nat.mul_le_mul_right _ (by omega)
      _ = 8 * G * (A * (L' + 2)) := by ring
  have h2 : 8 * G * (A * (L' + 2)) ≤ T * (L' + 2) := by
    calc 8 * G * (A * (L' + 2)) = 8 * G * A * (L' + 2) := by ring
      _ ≤ T * (L' + 2) := Nat.mul_le_mul_right _ hG
  have h3 : T * (L' + 2) ≤ 2 * (T * (L' + 1)) := by
    have : T * (L' + 2) = T * L' + 2 * T := by ring
    have : 2 * (T * (L' + 1)) = 2 * (T * L') + 2 * T := by ring
    have : 0 ≤ T * L' := Nat.zero_le _
    omega
  have h4 : (G + 1) * D = G * D + D := by ring
  have h5 : 2 * (A * (L' + 2) + T * (L' + 1)) = 2 * (A * (L' + 2)) + 2 * (T * (L' + 1)) := by
    ring
  omega

/-- **No polynomial valley ceiling holds for rational cycles, for any exponent.** For every
`C` there is a two-circuit cycle of some `3n + D` whose rational valleys `x/D`, `y/D` satisfy
`2 ≤ x/D ≤ 8` and `y/D ≥ (x/D)^(C+1)`. The cycle identities, valuation locking and cut
congruences of Wave 13A all hold on these cycles; `max ≤ min^C` does not follow from them. -/
theorem rational_no_polynomial_ceiling (C : ℕ) :
    ∃ k₁ l : ℕ, 0 < k₁ ∧ 0 < l ∧
      DPath (famD k₁ 1 l) (famX k₁ 1 l) [⟨k₁, 1⟩, ⟨1, l⟩] (famX k₁ 1 l) ∧
      DFits (famD k₁ 1 l) ⟨k₁, 1⟩ (famX k₁ 1 l) (famY k₁ 1 l) ∧
      2 * famD k₁ 1 l ≤ famX k₁ 1 l ∧ famX k₁ 1 l ≤ 8 * famD k₁ 1 l ∧
      famX k₁ 1 l ^ (C + 1) ≤ famY k₁ 1 l * famD k₁ 1 l ^ C := by
  obtain ⟨K, S, hK, hK3, lo, hi⟩ := balanced_signature_exists (6 * C + 16)
  -- `S ≥ K + 2`
  have hSK : K + 2 ≤ S := by
    by_contra hlt
    have h1 : 2 ^ S ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (K + 1) ≤ 3 ^ K := three_pow_ge 1 K (by omega)
    have h3 : 0 < 3 ^ K := by positivity
    omega
  obtain ⟨k₁, rfl⟩ : ∃ k₁, K = k₁ + 1 := ⟨K - 1, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, S = k₁ + 1 + l + 1 := ⟨S - k₁ - 2, by omega⟩
  have hl : 0 < l := by omega
  have hk₁ : 0 < k₁ := by omega
  have hlt : 3 ^ (k₁ + 1) < 2 ^ (k₁ + 1 + l + 1) := by
    have : 0 < 3 ^ (k₁ + 1) := by positivity
    omega
  obtain ⟨f1, _, pth⟩ := two_circuit_rational_cycle k₁ 1 l hk₁ (by decide) hl hlt
  obtain ⟨hDa, hDb, -, -, -, -⟩ := fam_core k₁ 1 l hk₁ (by decide) hl hlt
  have e2S : 2 ^ (k₁ + 1 + l + 1) = 4 * 2 ^ k₁ * 2 ^ l := by
    rw [show k₁ + 1 + l + 1 = 2 + k₁ + l by omega, pow_add, pow_add]
    norm_num
  have e3K : 3 ^ (k₁ + 1) = 3 * 3 ^ k₁ := by rw [pow_succ]; ring
  have hD : famD k₁ 1 l + 3 * 3 ^ k₁ = 4 * 2 ^ k₁ * 2 ^ l := by
    unfold famD
    rw [← e3K, ← e2S, Nat.sub_add_cancel hlt.le]
  have hX : famX k₁ 1 l + famD k₁ 1 l = 2 ^ k₁ * (3 + 2 * 2 * (2 ^ l - 1)) := by
    unfold famX
    rw [pow_one, pow_one] at hDa ⊢
    exact Nat.sub_add_cancel hDa
  have hY : famY k₁ 1 l + famD k₁ 1 l = 2 * (2 ^ k₁ * 2 ^ l + 3 ^ k₁ * (2 ^ l - 1)) := by
    unfold famY
    rw [pow_one] at hDb ⊢
    exact Nat.sub_add_cancel hDb
  have hG : 8 * 8 ^ (C + 1) * 2 ^ k₁ ≤ 3 ^ k₁ := by
    have h := three_pow_ge (3 * C + 6) k₁ (by omega)
    calc 8 * 8 ^ (C + 1) * 2 ^ k₁ = 2 ^ (k₁ + (3 * C + 6)) := by
          rw [show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_mul, ← pow_add, ← pow_add]
          congr 1
          omega
      _ ≤ 3 ^ k₁ := h
  rw [e3K, e2S] at lo hi
  obtain ⟨c1, c2, c3⟩ := ceiling_core (2 ^ k₁) (3 ^ k₁) (2 ^ l) (famD k₁ 1 l) (famX k₁ 1 l)
    (famY k₁ 1 l) (8 ^ (C + 1))
    (by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hl)
    hD hX hY lo hi hG (Nat.one_le_pow _ _ (by decide))
  refine ⟨k₁, l, hk₁, hl, pth, f1, c1, c2, ?_⟩
  calc famX k₁ 1 l ^ (C + 1) ≤ (8 * famD k₁ 1 l) ^ (C + 1) := Nat.pow_le_pow_left c2 _
    _ = 8 ^ (C + 1) * famD k₁ 1 l * famD k₁ 1 l ^ C := by rw [mul_pow, pow_succ (famD k₁ 1 l)]; ring
    _ ≤ famY k₁ 1 l * famD k₁ 1 l ^ C := Nat.mul_le_mul_right _ c3

/-! ### Kernel-checked cycles of `3n+d` with small `d` outside the square window -/

/-- The valley reached from `x` by the circuit `c` of `3n+d`, when the circuit fits. -/
def dNextVal (d : ℕ) (c : Circuit) (x : ℕ) : ℕ :=
  (3 ^ c.rise * ((x + d) / 2 ^ c.rise) - d) / 2 ^ c.fall

/-- Decidable form of `DFits d c x (dNextVal d c x)`. -/
def dFitsCheck (d : ℕ) (c : Circuit) (x : ℕ) : Bool :=
  decide (0 < c.rise) && decide (0 < c.fall) &&
    decide (x + d = 2 ^ c.rise * ((x + d) / 2 ^ c.rise)) &&
    decide (2 ^ c.fall * dNextVal d c x + d = 3 ^ c.rise * ((x + d) / 2 ^ c.rise)) &&
    decide (dNextVal d c x % 2 = 1)

/-- Run a list of circuits forwards, checking every one; the result is the final valley. -/
def dRun (d : ℕ) : ℕ → List Circuit → Option ℕ
  | x, [] => some x
  | x, c :: cs => if dFitsCheck d c x then dRun d (dNextVal d c x) cs else none

/-- The valleys visited by `dRun`. -/
def dValleys (d : ℕ) : ℕ → List Circuit → List ℕ
  | _, [] => []
  | x, c :: cs => x :: dValleys d (dNextVal d c x) cs

theorem dRun_sound (d : ℕ) : ∀ (cs : List Circuit) (x z : ℕ), dRun d x cs = some z →
    DPath d x cs z
  | [], x, z, h => by
    simp only [dRun, Option.some.injEq] at h
    subst h
    exact .nil x
  | c :: cs, x, z, h => by
    simp only [dRun] at h
    split at h
    · rename_i hc
      simp only [dFitsCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
      exact .cons ⟨_, h1, h2, h3, h4, h5⟩ (dRun_sound d cs _ z h)
    · exact absurd h (by simp)

/-- The 48 circuits of the primitive cycle of `3n + 439` through `4513`. -/
def cs439 : List Circuit :=
  [⟨3,1⟩, ⟨7,1⟩, ⟨2,2⟩, ⟨6,2⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,1⟩, ⟨6,1⟩, ⟨5,2⟩, ⟨3,1⟩, ⟨8,1⟩, ⟨1,1⟩,
   ⟨3,1⟩, ⟨3,1⟩, ⟨4,2⟩, ⟨1,1⟩, ⟨5,2⟩, ⟨1,1⟩, ⟨1,1⟩, ⟨2,1⟩, ⟨1,2⟩, ⟨2,2⟩, ⟨4,1⟩, ⟨4,1⟩,
   ⟨1,1⟩, ⟨7,2⟩, ⟨1,1⟩, ⟨2,1⟩, ⟨1,1⟩, ⟨2,1⟩, ⟨1,1⟩, ⟨2,1⟩, ⟨2,1⟩, ⟨1,1⟩, ⟨4,2⟩, ⟨1,1⟩,
   ⟨1,1⟩, ⟨1,1⟩, ⟨2,2⟩, ⟨3,1⟩, ⟨2,3⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨1,1⟩, ⟨3,1⟩, ⟨2,3⟩, ⟨3,1⟩, ⟨3,5⟩]

/-- **An integer cycle of `3n + 439` outside the square window.** The primitive 48-circuit
cycle through `4513` has every valley `≥ 4513 > 10 · 439` and reaches the valley
`48355007 > 4513^2`: its valleys do not fit in any window `[N, N^2)`. -/
theorem plus439_escapes_square_window :
    DPath 439 4513 cs439 4513 ∧ cs439.length = 48 ∧ circuitOdds cs439 = 126 ∧
      circuitSteps cs439 = 200 ∧ Nat.Coprime 4513 439 ∧ 10 * 439 < 4513 ∧
      (∀ v ∈ dValleys 439 4513 cs439, 4513 ≤ v) ∧ 48355007 ∈ dValleys 439 4513 cs439 ∧
      4513 ^ 2 < 48355007 := by
  refine ⟨dRun_sound 439 cs439 4513 4513 (by decide +kernel), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    decide +kernel

/-- **The same in `3n + 13`, in rational units.** The five-circuit cycle through `131` has
valleys `131, 179, 1087, 1231, 1393`; in units of `d = 13` the least is `≈ 10.08` and the
greatest `≈ 107.2 > 10.08^2`. -/
theorem plus13_escapes_rational_square_window :
    DPath 13 131 [⟨4,2⟩, ⟨6,1⟩, ⟨2,1⟩, ⟨2,1⟩, ⟨1,4⟩] 131 ∧
      dValleys 13 131 [⟨4,2⟩, ⟨6,1⟩, ⟨2,1⟩, ⟨2,1⟩, ⟨1,4⟩] = [131, 179, 1087, 1231, 1393] ∧
      10 * 13 < 131 ∧ 131 ^ 2 < 1393 * 13 := by
  refine ⟨dRun_sound 13 _ 131 131 (by decide +kernel), ?_, ?_, ?_⟩ <;> decide +kernel

end ValleySpread

/-! ### What T13's exponent-one window and `M^7` budget close -/

section T13Ceiling

open Collatz.Wave3.TwoSidedCycles Collatz.Wave5A Collatz.Theory.EffectiveLinearFormsAndPade

/-- T13's window `1/(82 K)` as an integer valley test: a cycle with `m` circuits, all valleys
`≥ N` and `K ≤ 10^105` odd steps has `N < 82 m K`. -/
theorem t13_sharp_valley_test {x N : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (hN : 0 < N) (floor : ∀ v ∈ circuitValleys x cs, N ≤ v)
    (hK : circuitOdds cs ≤ 10 ^ 105) : N < 82 * cs.length * circuitOdds cs := by
  obtain ⟨pos, _, high⟩ := circuit_log_gap p ne hN floor
  have hlen : 0 < cs.length := List.length_pos_of_ne_nil ne
  have hk : 0 < circuitOdds cs := lt_of_lt_of_le hlen p.count_bounds.1
  have low := two_log_window_sharp_nat (circuitSteps cs) (circuitOdds cs) hk hK
  change _ ≤ |logGap _ _| at low
  rw [abs_of_pos pos] at low
  have hKr : (0 : ℝ) < circuitOdds cs := by exact_mod_cast hk
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have gap := low.trans_lt high
  rw [div_lt_div_iff₀ (by positivity) hNr] at gap
  have : (N : ℝ) < ((82 * cs.length * circuitOdds cs : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast this

/-- **The T13 chain.** Window `1/(82 K)` composed with the `M^7` budget
`K ≤ 41 m h (√2.4286)^m`: a cycle with `m` circuits whose least valley `x` has bit height `h`
satisfies `x < 82 m · 41 m h (√2.4286)^m`, provided the budget stays inside the window. -/
theorem t13_window_chain {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (hx : 0 < x) (minv : ∀ v ∈ circuitValleys x cs, x ≤ v)
    (hcut : 41 * cs.length * bitHeight x * Real.sqrt (24286 / 10000) ^ cs.length ≤ 10 ^ 105) :
    (x : ℝ) < 82 * cs.length *
      (41 * cs.length * bitHeight x * Real.sqrt (24286 / 10000) ^ cs.length) := by
  have bud := multiCircuit_effective_sub_delta_seven p hx
  have hKr : (circuitOdds cs : ℝ) ≤ 10 ^ 105 := bud.trans hcut
  have hK : circuitOdds cs ≤ 10 ^ 105 := by exact_mod_cast hKr
  have test := t13_sharp_valley_test p ne hx minv hK
  have testr : (x : ℝ) < 82 * cs.length * circuitOdds cs := by exact_mod_cast test
  exact testr.trans_le (mul_le_mul_of_nonneg_left bud (by positivity))

/-- The closing inequality `c m · 41 m (F+1) (√2.4286)^m ≤ 2^F` of the chain at the dyadic
shell `[2^F, 2^(F+1))`, squared and cleared of denominators. -/
def closesLin (c m F : ℕ) : Bool :=
  decide ((c * m * (41 * m * (F + 1))) ^ 2 * 24286 ^ m ≤ 4 ^ F * 10000 ^ m)

/-- The budget `41 m (F+1) (√2.4286)^m ≤ Kmax`: the window of height `Kmax` applies. -/
def budgetLe (m F Kmax : ℕ) : Bool :=
  decide ((41 * m * (F + 1)) ^ 2 * 24286 ^ m ≤ Kmax ^ 2 * 10000 ^ m)

/-- The closing inequality `m (41 m (F+1) (√2.4286)^m)^9 ≤ 2^F` of the unit-constant
exponent-nine measure (`two_log_power_bound_nine_of_two_le`). -/
def closesPow9 (m F : ℕ) : Bool :=
  decide (m ^ 2 * (41 * m * (F + 1)) ^ 18 * 24286 ^ (9 * m) ≤ 4 ^ F * 10000 ^ (9 * m))

private theorem sqrt_form {a b : ℝ} {m : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 * (24286 / 10000 : ℝ) ^ m ≤ b ^ 2) :
    a * Real.sqrt (24286 / 10000) ^ m ≤ b := by
  have hs : Real.sqrt (24286 / 10000) ^ 2 = 24286 / 10000 := Real.sq_sqrt (by norm_num)
  have h2 : (a * Real.sqrt (24286 / 10000) ^ m) ^ 2 ≤ b ^ 2 := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, hs]
    exact h
  exact (pow_le_pow_iff_left₀ (by positivity) hb (by norm_num)).mp h2

theorem closesLin_sound {c m F : ℕ} (h : closesLin c m F = true) :
    (c : ℝ) * m * (41 * m * (F + 1) * Real.sqrt (24286 / 10000) ^ m) ≤ 2 ^ F := by
  have hn : (c * m * (41 * m * (F + 1))) ^ 2 * 24286 ^ m ≤ 4 ^ F * 10000 ^ m := by
    simpa [closesLin] using h
  have hr : ((c : ℝ) * m * (41 * m * (F + 1))) ^ 2 * 24286 ^ m ≤ 4 ^ F * 10000 ^ m := by
    exact_mod_cast hn
  have h1 : ((c : ℝ) * m * (41 * m * (F + 1))) ^ 2 * (24286 / 10000) ^ m ≤ (2 ^ F) ^ 2 := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have e : ((2 : ℝ) ^ F) ^ 2 = 4 ^ F := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    rw [e]
    exact hr
  have := sqrt_form (by positivity) (by positivity) h1
  calc (c : ℝ) * m * (41 * m * (F + 1) * Real.sqrt (24286 / 10000) ^ m)
      = (c : ℝ) * m * (41 * m * (F + 1)) * Real.sqrt (24286 / 10000) ^ m := by ring
    _ ≤ 2 ^ F := this

theorem budgetLe_sound {m F Kmax : ℕ} (h : budgetLe m F Kmax = true) :
    41 * (m : ℝ) * (F + 1) * Real.sqrt (24286 / 10000) ^ m ≤ Kmax := by
  have hn : (41 * m * (F + 1)) ^ 2 * 24286 ^ m ≤ Kmax ^ 2 * 10000 ^ m := by
    simpa [budgetLe] using h
  have hr : (41 * (m : ℝ) * (F + 1)) ^ 2 * 24286 ^ m ≤ (Kmax : ℝ) ^ 2 * 10000 ^ m := by
    exact_mod_cast hn
  have h1 : (41 * (m : ℝ) * (F + 1)) ^ 2 * (24286 / 10000) ^ m ≤ (Kmax : ℝ) ^ 2 := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    exact hr
  exact sqrt_form (by positivity) (by positivity) h1

theorem closesLin_succ {c m F : ℕ} (h : closesLin c m F = true) :
    closesLin c m (F + 1) = true := by
  simp only [closesLin, decide_eq_true_eq] at h ⊢
  have h1 : c * m * (41 * m * (F + 1 + 1)) ≤ 2 * (c * m * (41 * m * (F + 1))) := by
    have e1 : c * m * (41 * m * (F + 1 + 1)) = c * m * (41 * m * (F + 1)) + c * m * (41 * m) := by
      ring
    have e2 : c * m * (41 * m) ≤ c * m * (41 * m * (F + 1)) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
    omega
  calc (c * m * (41 * m * (F + 1 + 1))) ^ 2 * 24286 ^ m
      ≤ (2 * (c * m * (41 * m * (F + 1)))) ^ 2 * 24286 ^ m :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 2)
    _ = 4 * ((c * m * (41 * m * (F + 1))) ^ 2 * 24286 ^ m) := by ring
    _ ≤ 4 * (4 ^ F * 10000 ^ m) := Nat.mul_le_mul_left _ h
    _ = 4 ^ (F + 1) * 10000 ^ m := by ring

/-- The closing inequality persists to every higher shell. -/
theorem closesLin_mono {c m F F' : ℕ} (h : closesLin c m F = true) (hF : F ≤ F') :
    closesLin c m F' = true := by
  induction hF with
  | refl => exact h
  | step _ ih => exact closesLin_succ ih

/-- The budget condition persists to every lower shell. -/
theorem budgetLe_anti {m F F' Kmax : ℕ} (h : budgetLe m F' Kmax = true) (hF : F ≤ F') :
    budgetLe m F Kmax = true := by
  simp only [budgetLe, decide_eq_true_eq] at h ⊢
  refine le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ?_ 2)) h
  exact Nat.mul_le_mul_left _ (by omega)

theorem bitHeight_le_of_lt {x F : ℕ} (h : x < 2 ^ (F + 1)) : bitHeight x ≤ F + 1 := by
  unfold bitHeight
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ h2]
  have hx : (x : ℝ) + 1 ≤ 2 ^ (F + 1) := by exact_mod_cast h
  calc Real.log ((x : ℝ) + 1) ≤ Real.log (2 ^ (F + 1)) := Real.log_le_log (by positivity) hx
    _ = ((F : ℝ) + 1) * Real.log 2 := by
      rw [Real.log_pow]
      push_cast
      ring

/-- **Soundness of the closing predicate.** If the chain closes at the shell `F` and the budget
is inside the `10^105` window, no cycle with `m` circuits has its least valley in
`[2^F, 2^(F+1))`. -/
theorem t13_window_excludes_shell {m F x : ℕ} {cs : List Circuit}
    (hc : closesLin 82 m F = true) (hb : budgetLe m F (10 ^ 105) = true)
    (p : CircuitPath x cs x) (ne : cs ≠ []) (len : cs.length = m)
    (minv : ∀ v ∈ circuitValleys x cs, x ≤ v) (lo : 2 ^ F ≤ x) (hi : x < 2 ^ (F + 1)) :
    False := by
  subst len
  have hx : 0 < x := lt_of_lt_of_le (by positivity) lo
  have hbh := bitHeight_le_of_lt hi
  have hbh0 : 0 ≤ bitHeight x := by
    unfold bitHeight
    exact div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) x]))
      (Real.log_nonneg (by norm_num))
  have hs : (0 : ℝ) ≤ Real.sqrt (24286 / 10000) ^ cs.length := by positivity
  have hmono : 41 * (cs.length : ℝ) * bitHeight x * Real.sqrt (24286 / 10000) ^ cs.length ≤
      41 * (cs.length : ℝ) * (F + 1) * Real.sqrt (24286 / 10000) ^ cs.length :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbh (by positivity)) hs
  have hbud := budgetLe_sound hb
  rw [Nat.cast_pow, Nat.cast_ofNat] at hbud
  have chain := t13_window_chain p ne hx minv (hmono.trans hbud)
  have hcl := closesLin_sound hc
  push_cast at hcl
  have lo' : (2 : ℝ) ^ F ≤ x := by exact_mod_cast lo
  have h82 : 82 * (cs.length : ℝ) *
      (41 * cs.length * bitHeight x * Real.sqrt (24286 / 10000) ^ cs.length) ≤
      82 * (cs.length : ℝ) *
        (41 * cs.length * (F + 1) * Real.sqrt (24286 / 10000) ^ cs.length) :=
    mul_le_mul_of_nonneg_left hmono (by positivity)
  linarith

/-- **T13's own ceiling at the floor `2^71`: 64 circuits.** With T13's proved constants (window
`1/(82 K)`, budget `41 m h (√2.4286)^m`), no cycle with at most 64 circuits has its least
valley in `[2^71, 2^H)`, for any `H ≤ 10^80`. Wave 13A's `seventy_one_circuit_exclusion` already excludes 71
circuits with no floor at all. -/
theorem t13_window_ceiling_71 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 64) (minv : ∀ v ∈ circuitValleys x cs, x ≤ v)
    (lo : 2 ^ 71 ≤ x) {H : ℕ} (hH : H ≤ 10 ^ 80) (hi : x < 2 ^ H) : False := by
  have tab : (List.range 65).all
      (fun m => closesLin 82 m 71 && budgetLe m (10 ^ 80) (10 ^ 105)) = true := by
    decide +kernel
  rw [List.all_eq_true] at tab
  have hm := tab cs.length (List.mem_range.2 (by omega))
  rw [Bool.and_eq_true] at hm
  have hx : x ≠ 0 := by
    have : 0 < 2 ^ 71 := by positivity
    omega
  have hF1 : 71 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) lo
  have hF2 : Nat.log 2 x < H := Nat.log_lt_of_lt_pow hx hi
  exact t13_window_excludes_shell (closesLin_mono hm.1 hF1)
    (budgetLe_anti hm.2 (hF2.le.trans hH)) p ne rfl
    minv (Nat.pow_log_le_self 2 hx) (Nat.lt_pow_succ_log_self (by decide) x)

/-- **Exact ceilings of the T13 chain.** At the floor `2^71` the closing inequality holds for
`m = 64` and fails for `m = 65`; at `2^100` it holds for `m = 106` and fails for `m = 107`.
(T13's `window_closes_at_two_pow_71` reports 82 with Wave 12A's base `1.54812` and no
prefactor.) -/
theorem t13_exact_ceilings :
    (closesLin 82 64 71 = true ∧ closesLin 82 65 71 = false) ∧
    (closesLin 82 106 100 = true ∧ closesLin 82 107 100 = false) := by
  decide +kernel

/-- At `2^71` and `2^100` the `10^105` cutoff is far away: the budget stays inside the window
up to `m = 512`. -/
theorem t13_cutoff_slack :
    (budgetLe 512 71 (10 ^ 105) = true ∧ budgetLe 513 71 (10 ^ 105) = false) ∧
    budgetLe 107 100 (10 ^ 105) = true := by
  decide +kernel

/-- **Where the `10^105` cutoff binds.** At the floor `2^364` the inequality stops (at
`m = 508`) before the budget leaves the window (`m = 509` is still inside). At `2^365` the
inequality would close `m = 510`, whose budget exceeds `10^105`: the window `1/(82 K)` no
longer applies and the chain falls back to `1/(12000 K)`, which closes `m ≤ 499` there. -/
theorem t13_cutoff_crossover :
    (closesLin 82 508 364 = true ∧ closesLin 82 509 364 = false ∧
      budgetLe 509 364 (10 ^ 105) = true) ∧
    (closesLin 82 510 365 = true ∧ budgetLe 510 365 (10 ^ 105) = false ∧
      budgetLe 509 365 (10 ^ 105) = true) ∧
    (closesLin 12000 499 365 = true ∧ closesLin 12000 500 365 = false) := by
  decide +kernel

/-- **Where the jump back to the power bound happens.** At the floor `2^11655` the window
`1/(12000 K)` would close `m = 18114`, whose budget exceeds `10^3500`; beyond the windows only
the exponent-nine measure is left, and it closes `m ≤ 1974`. -/
theorem t13_large_cutoff_crossover :
    closesLin 12000 18114 11655 = true ∧ budgetLe 18114 11655 (10 ^ 3500) = false ∧
      budgetLe 18113 11655 (10 ^ 3500) = true ∧
      closesPow9 1974 11655 = true ∧ closesPow9 1975 11655 = false := by
  decide +kernel

/-- With the same budget, the exponent-nine measure closes no circuit at `2^71` or `2^100`,
and `m ≤ 32` at `2^365`. -/
theorem t13_power_bound_ceilings :
    closesPow9 1 71 = false ∧ closesPow9 1 100 = false ∧
      closesPow9 32 365 = true ∧ closesPow9 33 365 = false := by
  decide +kernel

end T13Ceiling

/-! ## Strike 2. Word collapse is blind to the sign, to `d`, and to the target -/

section WordCollapse

/-- Odd-step counter of the integer shortcut map of `3n + d`. -/
def oddCountZ (d : ℤ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | t + 1, n => (if n % 2 = 0 then 0 else 1) + oddCountZ d t (Tz d n)

/-- `FollowsZ d w n`: the first `w.length` parities of the `3n + d` shortcut orbit of the
integer `n` are `w` (`true` = odd). -/
def FollowsZ (d : ℤ) : List Bool → ℤ → Prop
  | [], _ => True
  | b :: w, n => (n % 2 = 1 ↔ b = true) ∧ FollowsZ d w (Tz d n)

/-- One-step difference law for every `d`. -/
theorem Tz_add_two_mul (d r m : ℤ) :
    Tz d (r + 2 * m) = Tz d r + (if r % 2 = 0 then 1 else 3) * m := by
  unfold Tz
  have h : (r + 2 * m) % 2 = r % 2 := by omega
  rw [h]
  split_ifs <;> omega

/-- **Shadow tracking for `3n + d`**: `T_d^t (r + 2^t m) = T_d^t r + 3^K m`, for every
integer `d` and every integer `r`, `m`. -/
theorem shadowZ (d : ℤ) : ∀ (t : ℕ) (r m : ℤ),
    (Tz d)^[t] (r + 2 ^ t * m) = (Tz d)^[t] r + 3 ^ oddCountZ d t r * m
  | 0, r, m => by simp [oddCountZ]
  | t + 1, r, m => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show r + 2 ^ (t + 1) * m = r + 2 * (2 ^ t * m) by ring, Tz_add_two_mul]
    by_cases h : r % 2 = 0
    · simp only [h, ↓reduceIte, one_mul, oddCountZ, zero_add]
      exact shadowZ d t (Tz d r) m
    · simp only [h, ↓reduceIte, oddCountZ]
      rw [show (3 : ℤ) * (2 ^ t * m) = 2 ^ t * (3 * m) by ring, shadowZ d t]
      ring

theorem oddCountZ_shadow (d : ℤ) : ∀ (t : ℕ) (r m : ℤ),
    oddCountZ d t (r + 2 ^ t * m) = oddCountZ d t r
  | 0, _, _ => rfl
  | t + 1, r, m => by
    have e : r + 2 ^ (t + 1) * m = r + 2 * (2 ^ t * m) := by ring
    have h : (r + 2 * (2 ^ t * m)) % 2 = r % 2 := by omega
    simp only [oddCountZ]
    rw [e, h, Tz_add_two_mul]
    by_cases h0 : r % 2 = 0
    · simp only [h0, ↓reduceIte, one_mul]
      rw [oddCountZ_shadow d t]
    · simp only [h0, ↓reduceIte]
      rw [show (3 : ℤ) * (2 ^ t * m) = 2 ^ t * (3 * m) by ring, oddCountZ_shadow d t]

theorem oddCountZ_le (d : ℤ) : ∀ (t : ℕ) (n : ℤ), oddCountZ d t n ≤ t
  | 0, _ => le_rfl
  | t + 1, n => by
    have h := oddCountZ_le d t (Tz d n)
    simp only [oddCountZ]
    split_ifs <;> omega

/-- Followers of a word form a union of classes modulo `2^length`, for every `d`. -/
theorem followsZ_shadow (d : ℤ) : ∀ (w : List Bool) (n m : ℤ),
    FollowsZ d w n → FollowsZ d w (n + 2 ^ w.length * m)
  | [], _, _, _ => trivial
  | b :: w, n, m, h => by
    have e : n + 2 ^ (b :: w).length * m = n + 2 * (2 ^ w.length * m) := by
      rw [List.length_cons]
      ring
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [show (n + 2 * (2 ^ w.length * m)) % 2 = n % 2 by omega]
      exact h.1
    · rw [Tz_add_two_mul]
      by_cases h0 : n % 2 = 0
      · simp only [h0, ↓reduceIte, one_mul]
        exact followsZ_shadow d w (Tz d n) _ h.2
      · simp only [h0, ↓reduceIte]
        rw [show (3 : ℤ) * (2 ^ w.length * m) = 2 ^ w.length * (3 * m) by ring]
        exact followsZ_shadow d w (Tz d n) _ h.2

/-- A follower of `w` makes exactly `w.count true` odd steps. -/
theorem oddCountZ_of_follows (d : ℤ) : ∀ (w : List Bool) (n : ℤ),
    FollowsZ d w n → oddCountZ d w.length n = w.count true
  | [], _, _ => rfl
  | b :: w, n, h => by
    have ih := oddCountZ_of_follows d w (Tz d n) h.2
    have hb := h.1
    simp only [List.length_cons, oddCountZ, ih]
    cases b
    · have h0 : n % 2 = 0 := by
        rcases Int.emod_two_eq_zero_or_one n with h0 | h1
        · exact h0
        · exact absurd (hb.1 h1) (by decide)
      simp [h0]
    · have h1 : n % 2 = 1 := hb.2 rfl
      have h0 : ¬ n % 2 = 0 := by omega
      simp [h0]
      omega

private theorem Tz_odd_form (d j : ℤ) (hd : d % 2 = 1) :
    Tz d (2 * j + 1) = 3 * j + (3 + d) / 2 := by
  unfold Tz
  split_ifs <;> omega

private theorem Tz_double (d y : ℤ) : Tz d (2 * y) = y := by
  unfold Tz
  split_ifs <;> omega

/-- **Terras for every odd `d`.** Every finite parity word is followed by some integer under
`3n + d`. -/
theorem exists_followerZ (d : ℤ) (hd : d % 2 = 1) : ∀ w : List Bool, ∃ c, FollowsZ d w c
  | [] => ⟨0, trivial⟩
  | false :: w => by
    obtain ⟨c, hc⟩ := exists_followerZ d hd w
    refine ⟨2 * c, ⟨fun h => by omega, fun h => Bool.noConfusion h⟩, ?_⟩
    rw [Tz_double]
    exact hc
  | true :: w => by
    obtain ⟨c, hc⟩ := exists_followerZ d hd w
    obtain ⟨t, ht⟩ := Collatz.Wave13B.four_pow_mod_three w.length
    have h4 : ((2 : ℤ) ^ w.length * 2 ^ w.length) = 3 * (t : ℤ) + 1 := by
      have : ((4 ^ w.length : ℕ) : ℤ) = ((3 * t + 1 : ℕ) : ℤ) := by rw [ht]
      push_cast at this
      rw [← this, ← mul_pow]
      norm_num
    set e : ℤ := (3 + d) / 2 with he
    have hT : Tz d (2 * (c - e + t * (2 * c - 2 * e)) + 1) =
        c + 2 ^ w.length * (2 ^ w.length * (2 * c - 2 * e)) := by
      rw [Tz_odd_form d _ hd, ← he]
      linear_combination (-(2 * c - 2 * e)) * h4
    refine ⟨2 * (c - e + t * (2 * c - 2 * e)) + 1, ⟨fun _ => rfl, fun _ => by omega⟩, ?_⟩
    rw [hT]
    exact followsZ_shadow d w c _ hc

theorem Tz_mod_three (d n : ℤ) (hd2 : d % 2 = 1) (hd3 : d % 3 ≠ 0)
    (h : n % 3 ≠ 0 ∨ n % 2 = 1) : Tz d n % 3 ≠ 0 := by
  unfold Tz
  split_ifs <;> omega

theorem iterateZ_mod_three (d : ℤ) (hd2 : d % 2 = 1) (hd3 : d % 3 ≠ 0) :
    ∀ (t : ℕ) (n : ℤ), n % 3 ≠ 0 → (Tz d)^[t] n % 3 ≠ 0
  | 0, _, h => h
  | t + 1, n, h => by
    rw [Function.iterate_succ_apply]
    exact iterateZ_mod_three d hd2 hd3 t (Tz d n) (Tz_mod_three d n hd2 hd3 (Or.inl h))

/-- After at least one odd step of `3n + d` (`d` prime to `6`) the state is prime to `3`. -/
theorem iterateZ_mod_three_of_oddCount (d : ℤ) (hd2 : d % 2 = 1) (hd3 : d % 3 ≠ 0) :
    ∀ (t : ℕ) (n : ℤ), 0 < oddCountZ d t n → (Tz d)^[t] n % 3 ≠ 0
  | 0, _, h => by simp [oddCountZ] at h
  | t + 1, n, h => by
    rw [Function.iterate_succ_apply]
    by_cases h2 : n % 2 = 0
    · apply iterateZ_mod_three_of_oddCount d hd2 hd3 t (Tz d n)
      simp only [oddCountZ, h2, ↓reduceIte, zero_add] at h
      exact h
    · exact iterateZ_mod_three d hd2 hd3 t (Tz d n)
        (Tz_mod_three d n hd2 hd3 (Or.inr (by omega)))

/-- **Scaled powers of two hit every admissible class modulo `3^K`.** For `c` prime to `3`
and `y` prime to `3` (or `K = 0`), some `c · 2^N` equals `y + 3^K m` with `m` as large as we
please. For `c = 1` this is Wave 13B's `exists_two_pow_cong`. -/
theorem exists_scaled_two_pow_cong (K y c B : ℕ) (hc : c % 3 ≠ 0) (hy : 0 < K → y % 3 ≠ 0) :
    ∃ N m, c * 2 ^ N = y + 3 ^ K * m ∧ B ≤ m := by
  have hc1 : 1 ≤ c := by omega
  rcases Nat.eq_zero_or_pos K with h0 | hK
  · subst h0
    have h := Nat.lt_two_pow_self (n := y + B)
    have h2 : 2 ^ (y + B) ≤ c * 2 ^ (y + B) := Nat.le_mul_of_pos_left _ hc1
    exact ⟨y + B, c * 2 ^ (y + B) - y, by omega, by omega⟩
  · have gcd3 : ∀ z : ℕ, z % 3 ≠ 0 → Nat.gcd z 3 = 1 := by
      intro z hz
      have h3 : z % 3 = 1 ∨ z % 3 = 2 := by omega
      rw [Nat.gcd_comm, Nat.gcd_rec]
      rcases h3 with h | h <;> rw [h] <;> decide
    obtain ⟨e₁, -, he₁⟩ :=
      Collatz.Theory.two_generates_mod_pow_three (k := K) (c := y) hK (gcd3 y (hy hK))
    obtain ⟨e₂, he₂lt, he₂⟩ :=
      Collatz.Theory.two_generates_mod_pow_three (k := K) (c := c) hK (gcd3 c hc)
    have hper : 2 ^ (2 * 3 ^ (K - 1)) % 3 ^ K = 1 :=
      (Collatz.Theory.two_pow_mod_pow_three_eq_one_iff hK).2 (Nat.dvd_refl _)
    have hd : 1 ≤ 2 * 3 ^ (K - 1) := by
      have : 0 < 3 ^ (K - 1) := by positivity
      omega
    have hM : 1 < 3 ^ K := Nat.one_lt_pow (by omega) (by omega)
    set ord := 2 * 3 ^ (K - 1) with hord
    set J := y + 3 ^ K * B with hJ
    have h1 : (2 ^ ord) ^ (1 + J) % 3 ^ K = 1 := by
      rw [Nat.pow_mod, hper, one_pow, Nat.mod_eq_of_lt hM]
    have hexp' : ∀ J' : ℕ, e₂ + (e₁ + (ord - e₂) + ord * J') = e₁ + ord * (1 + J') := by
      intro J'
      have h' : ord * (1 + J') = ord + ord * J' := by ring
      omega
    have hexp := hexp' J
    have hmod : c * 2 ^ (e₁ + (ord - e₂) + ord * J) % 3 ^ K = y % 3 ^ K := by
      rw [Nat.mul_mod, ← he₂, ← Nat.mul_mod, ← pow_add, hexp, pow_add, pow_mul, Nat.mul_mod, h1,
        mul_one, Nat.mod_mod, he₁]
    have hbig : y + 3 ^ K * B < c * 2 ^ (e₁ + (ord - e₂) + ord * J) := by
      calc y + 3 ^ K * B = J := rfl
        _ < 2 ^ J := Nat.lt_two_pow_self
        _ ≤ 2 ^ (e₁ + (ord - e₂) + ord * J) :=
          Nat.pow_le_pow_right (by omega)
            (le_trans (Nat.le_mul_of_pos_left _ hd) (Nat.le_add_left _ _))
        _ ≤ c * 2 ^ (e₁ + (ord - e₂) + ord * J) := Nat.le_mul_of_pos_left _ hc1
    obtain ⟨m, hm⟩ : 3 ^ K ∣ c * 2 ^ (e₁ + (ord - e₂) + ord * J) - y :=
      Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod)
    refine ⟨e₁ + (ord - e₂) + ord * J, m, by omega, ?_⟩
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left (a := 3 ^ K) (by omega))

/-- Integer form of `exists_scaled_two_pow_cong`. -/
theorem exists_target_cong (K : ℕ) (y : ℤ) (c B : ℕ) (hc : c % 3 ≠ 0)
    (hy : 0 < K → y % 3 ≠ 0) :
    ∃ (N : ℕ) (m : ℤ), (c : ℤ) * 2 ^ N = y + 3 ^ K * m ∧ (B : ℤ) ≤ m := by
  have hMpos : (0 : ℤ) < 3 ^ K := by positivity
  have hnn : 0 ≤ y % (3 : ℤ) ^ K := Int.emod_nonneg _ hMpos.ne'
  obtain ⟨y₀, hy₀⟩ := Int.eq_ofNat_of_zero_le hnn
  have hdecomp : y = 3 ^ K * (y / 3 ^ K) + y₀ := by
    rw [← hy₀]
    exact (Int.mul_ediv_add_emod y (3 ^ K)).symm
  have hy₀3 : 0 < K → y₀ % 3 ≠ 0 := by
    intro hK h0
    apply hy hK
    have hdvd : (3 : ℤ) ∣ 3 ^ K := dvd_pow_self 3 (by omega)
    have h1 : (y % 3 ^ K) % 3 = y % 3 := Int.emod_emod_of_dvd y hdvd
    rw [← h1, hy₀]
    omega
  obtain ⟨N, m₀, hN, hm₀⟩ :=
    exists_scaled_two_pow_cong K y₀ c (B + (y / 3 ^ K).natAbs) hc hy₀3
  refine ⟨N, m₀ - y / 3 ^ K, ?_, ?_⟩
  · have hNz : (c : ℤ) * 2 ^ N = y₀ + 3 ^ K * m₀ := by exact_mod_cast hN
    rw [hNz]
    linear_combination -hdecomp
  · have hmz : (B : ℤ) + ((y / 3 ^ K).natAbs : ℤ) ≤ m₀ := by exact_mod_cast hm₀
    have := Int.le_natAbs (a := y / 3 ^ K)
    omega

theorem Tz_iterate_two_pow_mul (d : ℤ) : ∀ (j : ℕ) (x : ℤ), (Tz d)^[j] (2 ^ j * x) = x
  | 0, x => by simp
  | j + 1, x => by
    rw [Function.iterate_succ_apply, show (2 : ℤ) ^ (j + 1) * x = 2 * (2 ^ j * x) by ring,
      Tz_double]
    exact Tz_iterate_two_pow_mul d j x

/-- **Word collapse onto any target, for every `3n + d`.** Let `d` be prime to `6` (of either
sign) and `c > 0` prime to `3`. For every finite parity word `w` and every bound `M` there is a
positive integer `n₀ ≥ M` whose first `|w|` shortcut steps under `3n + d` follow `w`, which
then sits exactly on `c · 2^N`, and which therefore reaches `c`. -/
theorem every_word_hits_target (d : ℤ) (hd2 : d % 2 = 1) (hd3 : d % 3 ≠ 0) (c : ℕ)
    (hc : c % 3 ≠ 0) (w : List Bool) (M : ℤ) :
    ∃ (n₀ : ℤ) (N : ℕ), M ≤ n₀ ∧ 0 < n₀ ∧ FollowsZ d w n₀ ∧
      (Tz d)^[w.length] n₀ = c * 2 ^ N ∧ (Tz d)^[w.length + N] n₀ = c := by
  obtain ⟨c₀, hc₀⟩ := exists_followerZ d hd2 w
  obtain ⟨B, hB⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ |M| + |c₀| + 1 by positivity)
  obtain ⟨N, m, hN, hm⟩ := exists_target_cong (oddCountZ d w.length c₀)
    ((Tz d)^[w.length] c₀) c B hc (iterateZ_mod_three_of_oddCount d hd2 hd3 _ _)
  have hT : (Tz d)^[w.length] (c₀ + 2 ^ w.length * m) = c * 2 ^ N := by rw [shadowZ, hN]
  have hpow : (1 : ℤ) ≤ 2 ^ w.length := one_le_pow₀ (by norm_num)
  have hm0 : 0 ≤ m := by
    have : (0 : ℤ) ≤ B := Int.natCast_nonneg B
    omega
  have hge : m ≤ 2 ^ w.length * m := le_mul_of_one_le_left hm0 hpow
  have h1 := le_abs_self M
  have h2 := neg_abs_le c₀
  have h3 := abs_nonneg M
  refine ⟨c₀ + 2 ^ w.length * m, N, by omega, by omega, followsZ_shadow d w c₀ m hc₀, hT, ?_⟩
  rw [Nat.add_comm, Function.iterate_add_apply, hT, mul_comm]
  exact Tz_iterate_two_pow_mul d N c

/-- `n` reaches `c` under the shortcut map of `3n + d`. -/
def ReachesZ (d n c : ℤ) : Prop := ∃ k : ℕ, (Tz d)^[k] n = c

theorem iterate_closed {d : ℤ} {P : ℤ → Prop} (hP : ∀ x, P x → P (Tz d x)) {a : ℤ}
    (ha : P a) : ∀ k : ℕ, P ((Tz d)^[k] a)
  | 0 => ha
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact hP _ (iterate_closed hP ha k)

/-- Two forward-closed sets separate basins: no orbit reaches a point of each unless one set
contains the other point. -/
theorem reaches_separated {d : ℤ} {P Q : ℤ → Prop} (hP : ∀ x, P x → P (Tz d x))
    (hQ : ∀ x, Q x → Q (Tz d x)) {n a b : ℤ} (ha : P a) (hb : Q b) (hab : ¬ Q a)
    (hba : ¬ P b) (h1 : ReachesZ d n a) : ¬ ReachesZ d n b := by
  rintro ⟨j, hj⟩
  obtain ⟨k, hk⟩ := h1
  rcases le_total k j with hkj | hjk
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hkj
    rw [Nat.add_comm, Function.iterate_add_apply, hk] at hj
    exact hba (hj ▸ iterate_closed hP ha e)
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hjk
    rw [Nat.add_comm, Function.iterate_add_apply, hj] at hk
    exact hab (hk ▸ iterate_closed hQ hb e)

/-- The three positive cycles of `3n - 1`, as forward-closed sets. -/
def Minus1 (x : ℤ) : Prop := x = 1
def Minus5 (x : ℤ) : Prop := x = 5 ∨ x = 7 ∨ x = 10
def Minus17 (x : ℤ) : Prop :=
  x = 17 ∨ x = 25 ∨ x = 37 ∨ x = 55 ∨ x = 82 ∨ x = 41 ∨ x = 61 ∨ x = 91 ∨ x = 136 ∨ x = 68 ∨
    x = 34

theorem minus1_closed : ∀ x, Minus1 x → Minus1 (Tz (-1) x) := by
  rintro x rfl
  unfold Minus1
  decide

theorem minus5_closed : ∀ x, Minus5 x → Minus5 (Tz (-1) x) := by
  unfold Minus5
  rintro x (rfl | rfl | rfl) <;> decide

theorem minus17_closed : ∀ x, Minus17 x → Minus17 (Tz (-1) x) := by
  unfold Minus17
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

/-- **`every_word_reaches_one_above` is sign-blind.** For EVERY finite parity word `w` of
`3n - 1` there are three positive integers following the same `w`: one reaches `1` and never
`5` or `17`, one reaches `5` and never `1` or `17`, one reaches `17` and never `1` or `5`. -/
theorem every_word_hits_cycle_minus (w : List Bool) :
    (∃ n : ℤ, 0 < n ∧ FollowsZ (-1) w n ∧ ReachesZ (-1) n 1 ∧ ¬ ReachesZ (-1) n 5 ∧
      ¬ ReachesZ (-1) n 17) ∧
    (∃ n : ℤ, 0 < n ∧ FollowsZ (-1) w n ∧ ReachesZ (-1) n 5 ∧ ¬ ReachesZ (-1) n 1 ∧
      ¬ ReachesZ (-1) n 17) ∧
    (∃ n : ℤ, 0 < n ∧ FollowsZ (-1) w n ∧ ReachesZ (-1) n 17 ∧ ¬ ReachesZ (-1) n 1 ∧
      ¬ ReachesZ (-1) n 5) := by
  have p1 : Minus1 1 := rfl
  have p5 : Minus5 5 := Or.inl rfl
  have p17 : Minus17 17 := Or.inl rfl
  have n15 : ¬ Minus1 5 := by unfold Minus1; decide
  have n117 : ¬ Minus1 17 := by unfold Minus1; decide
  have n51 : ¬ Minus5 1 := by unfold Minus5; decide
  have n517 : ¬ Minus5 17 := by unfold Minus5; decide
  have n171 : ¬ Minus17 1 := by unfold Minus17; decide
  have n175 : ¬ Minus17 5 := by unfold Minus17; decide
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨n, N, -, hpos, hf, -, hr⟩ :=
      every_word_hits_target (-1) (by decide) (by decide) 1 (by decide) w 0
    have r : ReachesZ (-1) n 1 := ⟨_, hr⟩
    exact ⟨n, hpos, hf, r, reaches_separated minus1_closed minus5_closed p1 p5 n51 n15 r,
      reaches_separated minus1_closed minus17_closed p1 p17 n171 n117 r⟩
  · obtain ⟨n, N, -, hpos, hf, -, hr⟩ :=
      every_word_hits_target (-1) (by decide) (by decide) 5 (by decide) w 0
    have r : ReachesZ (-1) n 5 := ⟨_, hr⟩
    exact ⟨n, hpos, hf, r, reaches_separated minus5_closed minus1_closed p5 p1 n15 n51 r,
      reaches_separated minus5_closed minus17_closed p5 p17 n175 n517 r⟩
  · obtain ⟨n, N, -, hpos, hf, -, hr⟩ :=
      every_word_hits_target (-1) (by decide) (by decide) 17 (by decide) w 0
    have r : ReachesZ (-1) n 17 := ⟨_, hr⟩
    exact ⟨n, hpos, hf, r, reaches_separated minus17_closed minus1_closed p17 p1 n117 n171 r,
      reaches_separated minus17_closed minus5_closed p17 p5 n517 n175 r⟩

/-- **No finite parity prefix determines the basin of `3n - 1`.** Whatever value a classifier
`f` assigns to a word `w`, some positive follower of `w` ends in a different cycle. -/
theorem no_prefix_classifier_minus (f : List Bool → ℤ) (w : List Bool) :
    ∃ n : ℤ, 0 < n ∧ FollowsZ (-1) w n ∧
      ∃ c : ℤ, (c = 1 ∨ c = 5 ∨ c = 17) ∧ ReachesZ (-1) n c ∧ f w ≠ c := by
  obtain ⟨⟨n₁, h₁, f₁, r₁, -, -⟩, ⟨n₅, h₅, f₅, r₅, -, -⟩, -⟩ := every_word_hits_cycle_minus w
  by_cases h : f w = 1
  · exact ⟨n₅, h₅, f₅, 5, Or.inr (Or.inl rfl), r₅, by rw [h]; decide⟩
  · exact ⟨n₁, h₁, f₁, 1, Or.inl rfl, r₁, h⟩

/-- The cycles of `3n + 5` through `1`, `19` and `23`, as forward-closed sets. -/
def Plus5a (x : ℤ) : Prop := x = 1 ∨ x = 4 ∨ x = 2
def Plus5b (x : ℤ) : Prop := x = 19 ∨ x = 31 ∨ x = 49 ∨ x = 76 ∨ x = 38
def Plus5c (x : ℤ) : Prop := x = 23 ∨ x = 37 ∨ x = 58 ∨ x = 29 ∨ x = 46

theorem plus5a_closed : ∀ x, Plus5a x → Plus5a (Tz 5 x) := by
  unfold Plus5a
  rintro x (rfl | rfl | rfl) <;> decide

theorem plus5b_closed : ∀ x, Plus5b x → Plus5b (Tz 5 x) := by
  unfold Plus5b
  rintro x (rfl | rfl | rfl | rfl | rfl) <;> decide

theorem plus5c_closed : ∀ x, Plus5c x → Plus5c (Tz 5 x) := by
  unfold Plus5c
  rintro x (rfl | rfl | rfl | rfl | rfl) <;> decide

/-- The same for `3n + 5`: every word has positive followers ending in the cycles through
`1`, `19` and `23`, pairwise separated. -/
theorem every_word_hits_cycle_plus5 (w : List Bool) :
    (∃ n : ℤ, 0 < n ∧ FollowsZ 5 w n ∧ ReachesZ 5 n 1 ∧ ¬ ReachesZ 5 n 19 ∧
      ¬ ReachesZ 5 n 23) ∧
    (∃ n : ℤ, 0 < n ∧ FollowsZ 5 w n ∧ ReachesZ 5 n 19 ∧ ¬ ReachesZ 5 n 1 ∧
      ¬ ReachesZ 5 n 23) ∧
    (∃ n : ℤ, 0 < n ∧ FollowsZ 5 w n ∧ ReachesZ 5 n 23 ∧ ¬ ReachesZ 5 n 1 ∧
      ¬ ReachesZ 5 n 19) := by
  have pa : Plus5a 1 := Or.inl rfl
  have pb : Plus5b 19 := Or.inl rfl
  have pc : Plus5c 23 := Or.inl rfl
  have nab : ¬ Plus5a 19 := by unfold Plus5a; decide
  have nac : ¬ Plus5a 23 := by unfold Plus5a; decide
  have nba : ¬ Plus5b 1 := by unfold Plus5b; decide
  have nbc : ¬ Plus5b 23 := by unfold Plus5b; decide
  have nca : ¬ Plus5c 1 := by unfold Plus5c; decide
  have ncb : ¬ Plus5c 19 := by unfold Plus5c; decide
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨n, N, -, hpos, hf, -, hr⟩ :=
      every_word_hits_target 5 (by decide) (by decide) 1 (by decide) w 0
    have r : ReachesZ 5 n 1 := ⟨_, hr⟩
    exact ⟨n, hpos, hf, r, reaches_separated plus5a_closed plus5b_closed pa pb nba nab r,
      reaches_separated plus5a_closed plus5c_closed pa pc nca nac r⟩
  · obtain ⟨n, N, -, hpos, hf, -, hr⟩ :=
      every_word_hits_target 5 (by decide) (by decide) 19 (by decide) w 0
    have r : ReachesZ 5 n 19 := ⟨_, hr⟩
    exact ⟨n, hpos, hf, r, reaches_separated plus5b_closed plus5a_closed pb pa nab nba r,
      reaches_separated plus5b_closed plus5c_closed pb pc ncb nbc r⟩
  · obtain ⟨n, N, -, hpos, hf, -, hr⟩ :=
      every_word_hits_target 5 (by decide) (by decide) 23 (by decide) w 0
    have r : ReachesZ 5 n 23 := ⟨_, hr⟩
    exact ⟨n, hpos, hf, r, reaches_separated plus5c_closed plus5a_closed pc pa nac nca r,
      reaches_separated plus5c_closed plus5b_closed pc pb nbc ncb r⟩

theorem followsZ_natCast : ∀ (w : List Bool) (n : ℕ), FollowsZ 1 w (n : ℤ) ↔ Follows w n
  | [], _ => Iff.rfl
  | b :: w, n => by
    simp only [FollowsZ, Follows, Collatz.Wave13B.Tz_natCast, followsZ_natCast w (T n)]
    have : ((n : ℤ) % 2 = 1) ↔ (n % 2 = 1) := by omega
    rw [this]

/-- **On `3n + 1` itself the target is free.** For every finite parity word `w` and every
`c` prime to `3` there is a positive `n₀` following `w` (Wave 13B's `Follows`) whose orbit sits
on `c · 2^N` after `|w|` steps and passes through `c`. With `c = 1` this is
`every_word_reaches_one`; the same word is equally compatible with every other `c`. -/
theorem every_word_hits_target_plus (c : ℕ) (hc : c % 3 ≠ 0) (w : List Bool) :
    ∃ n₀ N : ℕ, 0 < n₀ ∧ Follows w n₀ ∧ T^[w.length] n₀ = c * 2 ^ N ∧
      T^[w.length + N] n₀ = c := by
  obtain ⟨n, N, -, hpos, hf, hT, hr⟩ :=
    every_word_hits_target 1 (by decide) (by decide) c hc w 0
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hpos.le
  rw [Collatz.Wave13B.Tz_iterate_natCast] at hT hr
  exact ⟨k, N, by exact_mod_cast hpos, (followsZ_natCast w k).1 hf, by exact_mod_cast hT,
    by exact_mod_cast hr⟩

/-! ### The size of a collapsing realizer -/

/-- Followers of the all-odd word `1^L` are exactly the `n ≡ -1 (mod 2^L)`. -/
theorem follows_all_odd : ∀ (L n : ℕ), Follows (List.replicate L true) n → 2 ^ L ∣ n + 1
  | 0, _, _ => by simp
  | L + 1, n, h => by
    rw [List.replicate_succ] at h
    have hodd : n % 2 = 1 := h.1.2 rfl
    obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 1 := ⟨n / 2, by omega⟩
    have hT : T (2 * j + 1) + 1 = (j + 1) * 3 := by
      rw [Collatz.Wave13B.T_odd hodd]
      omega
    have ih := follows_all_odd L _ h.2
    rw [hT] at ih
    have hj : 2 ^ L ∣ j + 1 :=
      (Nat.Coprime.pow_left L (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_right ih
    obtain ⟨q, hq⟩ := hj
    refine ⟨q, ?_⟩
    calc 2 * j + 1 + 1 = 2 * (j + 1) := by ring
      _ = 2 * (2 ^ L * q) := by rw [hq]
      _ = 2 ^ (L + 1) * q := by ring

theorem follows_all_odd_of_eq : ∀ (L n m : ℕ), n + 1 = 2 ^ L * m →
    Follows (List.replicate L true) n
  | 0, _, _, _ => trivial
  | L + 1, n, m, h => by
    rw [List.replicate_succ]
    have h' : n + 1 = 2 * (2 ^ L * m) := by rw [h, pow_succ]; ring
    have hodd : n % 2 = 1 := by omega
    refine ⟨⟨fun _ => rfl, fun _ => hodd⟩, follows_all_odd_of_eq L (T n) (3 * m) ?_⟩
    rw [Collatz.Wave13B.T_odd hodd]
    have e : 2 ^ L * (3 * m) = 3 * (2 ^ L * m) := by ring
    omega

/-- **Worst-case size of a collapsing realizer.** If `n` follows the all-odd word `1^L`
(`L ≥ 1`) and then sits exactly on `2^N`, then `N ≥ 3^(L-1)` and
`3^L (n + 1) = 2^L (2^N + 1) > 2^(L + 3^(L-1))`: the realizer has more than
`3^(L-1) - 0.585 L` bits, against the `L` bits of the smallest follower `2^L - 1`. -/
theorem all_odd_collapse_lower (L n N : ℕ) (hL : 0 < L)
    (hf : Follows (List.replicate L true) n) (hT : T^[L] n = 2 ^ N) :
    3 ^ (L - 1) ≤ N ∧ 3 ^ L * (n + 1) = 2 ^ L * (2 ^ N + 1) ∧
      2 ^ (L + 3 ^ (L - 1)) < 3 ^ L * (n + 1) := by
  obtain ⟨m, hm⟩ := follows_all_odd L n hf
  have hs := Collatz.Wave13B.mersenne_shadow L n m hm
  rw [hT] at hs
  have hM : 1 < 3 ^ L := Nat.one_lt_pow (by omega) (by omega)
  have h3 : 3 ∣ 2 ^ N + 1 := by
    rw [hs]
    exact Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) m
  have hN0 : N ≠ 0 := by
    rintro rfl
    omega
  obtain ⟨P, hP⟩ : ∃ P, 2 ^ N = P + 1 := ⟨2 ^ N - 1, by
    have : 0 < 2 ^ N := by positivity
    omega⟩
  have hsq : 2 ^ (2 * N) = 3 ^ L * (m * P) + 1 := by
    have e : 3 ^ L * (m * P) = (3 ^ L * m) * P := by ring
    rw [two_mul, pow_add, e, ← hs, hP]
    ring
  have hmod : 2 ^ (2 * N) % 3 ^ L = 1 := by
    rw [hsq, Nat.mul_add_mod, Nat.mod_eq_of_lt hM]
  have hdvd := (Collatz.Theory.two_pow_mod_pow_three_eq_one_iff hL).1 hmod
  have hdvd' : 3 ^ (L - 1) ∣ N := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdvd
  have hle : 3 ^ (L - 1) ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hdvd'
  have heq : 3 ^ L * (n + 1) = 2 ^ L * (2 ^ N + 1) := by
    rw [hm, hs]
    ring
  refine ⟨hle, heq, ?_⟩
  rw [heq, pow_add]
  have h1 : 2 ^ 3 ^ (L - 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) hle
  have h2 : 2 ^ 3 ^ (L - 1) < 2 ^ N + 1 := by omega
  exact Nat.mul_lt_mul_of_pos_left h2 (by positivity)

/-- `3^(L+1)` divides `2^(3^L) + 1` (lifting the exponent, by hand). -/
theorem three_pow_dvd_two_pow_add_one : ∀ L : ℕ, 3 ^ (L + 1) ∣ 2 ^ 3 ^ L + 1
  | 0 => by decide
  | L + 1 => by
    obtain ⟨q, hq⟩ := three_pow_dvd_two_pow_add_one L
    have hz : ((2 : ℤ) ^ 3 ^ L) = 3 ^ (L + 1) * q - 1 := by
      have : ((2 ^ 3 ^ L + 1 : ℕ) : ℤ) = ((3 ^ (L + 1) * q : ℕ) : ℤ) := by rw [hq]
      push_cast at this
      linarith
    have key : ((2 : ℤ) ^ 3 ^ (L + 1) + 1) =
        3 ^ (L + 1 + 1) * (q * (3 * (3 ^ L * q) ^ 2 - 3 * (3 ^ L * q) + 1)) := by
      rw [pow_succ 3 L, pow_mul, hz]
      ring
    have hd : ((3 ^ (L + 1 + 1) : ℕ) : ℤ) ∣ ((2 ^ 3 ^ (L + 1) + 1 : ℕ) : ℤ) := by
      push_cast
      exact ⟨_, key⟩
    exact Int.natCast_dvd_natCast.mp hd

/-- **The bound is attained.** For every `L ≥ 1` there is a follower of `1^L` that sits on
`2^N` with `N = 3^(L-1)` exactly. Wave 13B's upper bound `N ≤ 2 · 3^(K-1)` is therefore sharp
up to the factor two, and the smallest collapsing realizer of `1^L` is doubly exponential. -/
theorem all_odd_collapse_attained (L : ℕ) (hL : 0 < L) :
    ∃ n : ℕ, Follows (List.replicate L true) n ∧ T^[L] n = 2 ^ 3 ^ (L - 1) ∧
      3 ^ L * (n + 1) = 2 ^ L * (2 ^ 3 ^ (L - 1) + 1) := by
  obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
  obtain ⟨m, hm⟩ := three_pow_dvd_two_pow_add_one l
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hm
      simp at hm
    · exact h
  have hpos : 0 < 2 ^ (l + 1) * m := Nat.mul_pos (by positivity) hmpos
  have hn : 2 ^ (l + 1) * m - 1 + 1 = 2 ^ (l + 1) * m := by omega
  have hs := Collatz.Wave13B.mersenne_shadow (l + 1) _ m hn
  refine ⟨2 ^ (l + 1) * m - 1, follows_all_odd_of_eq _ _ m hn, ?_, ?_⟩
  · rw [Nat.add_sub_cancel]
    omega
  · rw [hn, Nat.add_sub_cancel, hm]
    ring

/-- The `3n - 1` control: under `3n - 1` the all-odd word is followed by the fixed point `1`
for ever, and every *other* positive follower `1 + 2^L m` that lands on a power of two `2^N`
has `N ≥ 2 · 3^(L-1)`. -/
theorem all_odd_collapse_lower_minus (L N : ℕ) (m : ℤ) (hL : 0 < L) (hm : 0 < m)
    (hT : (Tz (-1))^[L] (1 + 2 ^ L * m) = 2 ^ N) : 2 * 3 ^ (L - 1) ≤ N := by
  have hfix : ∀ t : ℕ, (Tz (-1))^[t] 1 = 1 ∧ oddCountZ (-1) t 1 = t := by
    intro t
    induction t with
    | zero => exact ⟨rfl, rfl⟩
    | succ t ih =>
      have h1 : Tz (-1) 1 = 1 := by decide
      refine ⟨by rw [Function.iterate_succ_apply, h1]; exact ih.1, ?_⟩
      simp only [oddCountZ, h1, ih.2]
      have : ¬ ((1 : ℤ) % 2 = 0) := by decide
      simp only [this, ↓reduceIte]
      omega
  rw [shadowZ, (hfix L).1, (hfix L).2] at hT
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
  have hk : 0 < k := by exact_mod_cast hm
  have hnat : 1 + 3 ^ L * k = 2 ^ N := by exact_mod_cast hT
  have hM : 1 < 3 ^ L := Nat.one_lt_pow (by omega) (by omega)
  have hmod : 2 ^ N % 3 ^ L = 1 := by
    rw [← hnat, Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hM]
  have hdvd := (Collatz.Theory.two_pow_mod_pow_three_eq_one_iff hL).1 hmod
  have hN0 : N ≠ 0 := by
    rintro rfl
    have : 0 < 3 ^ L * k := Nat.mul_pos (by positivity) hk
    omega
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hdvd

/-! ### Terras–Everett counting is sign-blind -/

theorem oddCountZ_neg (d : ℤ) (hd : d % 2 = 1) :
    ∀ (t : ℕ) (n : ℤ), oddCountZ (-d) t (-n) = oddCountZ d t n
  | 0, _ => rfl
  | t + 1, n => by
    simp only [oddCountZ]
    rw [Collatz.Wave13B.Tz_neg d n hd, oddCountZ_neg d hd t]
    have : (-n) % 2 = 0 ↔ n % 2 = 0 := by omega
    simp only [this]

theorem oddCountZ_natCast : ∀ (t n : ℕ), oddCountZ 1 t (n : ℤ) = oddCount t n
  | 0, _ => rfl
  | t + 1, n => by
    simp only [oddCountZ, oddCount]
    rw [Collatz.Wave13B.Tz_natCast, oddCountZ_natCast t]
    split_ifs <;> omega

/-- The reflection `n ↦ -n` on residues modulo `2^B`. -/
def reflect (B n : ℕ) : ℕ := (2 ^ B - n) % 2 ^ B

theorem reflect_lt (B n : ℕ) : reflect B n < 2 ^ B := Nat.mod_lt _ (by positivity)

theorem reflect_reflect (B n : ℕ) (h : n < 2 ^ B) : reflect B (reflect B n) = n := by
  unfold reflect
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    simp
  · rw [Nat.mod_eq_of_lt (a := 2 ^ B - n) (by omega), Nat.sub_sub_self h.le,
      Nat.mod_eq_of_lt h]

/-- **Exact sign conjugacy of odd-step counts.** For `n < 2^B`, the number of odd steps among
the first `B` steps of `n` under `3n - 1` equals that of `2^B - n` under `3n + 1`. -/
theorem oddCountZ_minus_eq (B n : ℕ) (h : n < 2 ^ B) :
    oddCountZ (-1) B (n : ℤ) = oddCount B (reflect B n) := by
  have h1 := oddCountZ_neg 1 (by decide) B (-(n : ℤ))
  rw [neg_neg] at h1
  rw [h1, ← oddCountZ_natCast]
  unfold reflect
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    simp
  · rw [Nat.mod_eq_of_lt (a := 2 ^ B - n) (by omega), ← oddCountZ_shadow 1 B (-(n : ℤ)) 1]
    congr 1
    push_cast [Nat.cast_sub h.le]
    ring

theorem card_filter_comp_invol (N : ℕ) (σ : ℕ → ℕ) (hσ : ∀ n < N, σ n < N)
    (hσσ : ∀ n < N, σ (σ n) = n) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range N).filter fun n => P (σ n)).card = ((Finset.range N).filter P).card := by
  apply Finset.card_nbij' σ σ
  · intro n hn
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn ⊢
    exact ⟨hσ n hn.1, hn.2⟩
  · intro n hn
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn ⊢
    exact ⟨hσ n hn.1, by rw [hσσ n hn.1]; exact hn.2⟩
  · intro n hn
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn
    exact hσσ n hn.1
  · intro n hn
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn
    exact hσσ n hn.1

/-- **Terras' theorem for `3n - 1`, counting form.** Exactly `C(B, k)` of the `n < 2^B` make
`k` odd steps among their first `B` steps under `3n - 1`: the same law as
`Wave13B.card_oddCount_eq`. -/
theorem card_oddCountZ_minus_eq (B k : ℕ) :
    ((Finset.range (2 ^ B)).filter fun n : ℕ => oddCountZ (-1) B (n : ℤ) = k).card =
      B.choose k := by
  rw [← Collatz.Wave13B.card_oddCount_eq B k,
    ← card_filter_comp_invol (2 ^ B) (reflect B) (fun n _ => reflect_lt B n)
      (fun n hn => reflect_reflect B n hn) (fun n => oddCount B n = k)]
  congr 1
  apply Finset.filter_congr
  intro n hn
  rw [oddCountZ_minus_eq B n (Finset.mem_range.1 hn)]

/-- Coefficient survivors of `3n - 1`: the `n < 2^B` with multiplier `3^K / 2^B ≥ 1`. -/
def coefficientSurvivorsMinus (B : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ B)).filter fun n : ℕ => 2 ^ B ≤ 3 ^ oddCountZ (-1) B (n : ℤ)

/-- The two signs have the same number of coefficient survivors at every horizon. -/
theorem card_coefficientSurvivorsMinus (B : ℕ) :
    (coefficientSurvivorsMinus B).card = (Collatz.Wave13B.coefficientSurvivors B).card := by
  unfold coefficientSurvivorsMinus Collatz.Wave13B.coefficientSurvivors
  rw [← card_filter_comp_invol (2 ^ B) (reflect B) (fun n _ => reflect_lt B n)
      (fun n hn => reflect_reflect B n hn) (fun n => 2 ^ B ≤ 3 ^ oddCount B n)]
  congr 1
  apply Finset.filter_congr
  intro n hn
  rw [oddCountZ_minus_eq B n (Finset.mem_range.1 hn)]

/-- Wave 13B's decay `0.96891^B` holds verbatim for `3n - 1`. -/
theorem coefficient_survivors_minus_exp_decay (B : ℕ) :
    (coefficientSurvivorsMinus B).card ^ 8 * 84375 ^ B ≤ 16777216 ^ B := by
  rw [card_coefficientSurvivorsMinus]
  exact Collatz.Wave13B.coefficient_survivors_exp_decay B

/-- Under `3n - 1` every step satisfies `2 T(n) ≤ 3^(odd) n`, with no floor. -/
theorem growthZ_minus : ∀ (t : ℕ) (n : ℤ),
    2 ^ t * (Tz (-1))^[t] n ≤ 3 ^ oddCountZ (-1) t n * n
  | 0, n => by simp [oddCountZ]
  | t + 1, n => by
    have ih := growthZ_minus t (Tz (-1) n)
    rw [Function.iterate_succ_apply]
    simp only [oddCountZ]
    have hpos : (0 : ℤ) < 3 ^ oddCountZ (-1) t (Tz (-1) n) := by positivity
    by_cases h : n % 2 = 0
    · simp only [h, ↓reduceIte, zero_add]
      have hT : 2 * Tz (-1) n = n := by
        unfold Tz
        split_ifs
        omega
      calc 2 ^ (t + 1) * (Tz (-1))^[t] (Tz (-1) n)
          = 2 * (2 ^ t * (Tz (-1))^[t] (Tz (-1) n)) := by ring
        _ ≤ 2 * (3 ^ oddCountZ (-1) t (Tz (-1) n) * Tz (-1) n) := by linarith
        _ = 3 ^ oddCountZ (-1) t (Tz (-1) n) * (2 * Tz (-1) n) := by ring
        _ = 3 ^ oddCountZ (-1) t (Tz (-1) n) * n := by rw [hT]
    · simp only [h, ↓reduceIte]
      have hT : 2 * Tz (-1) n ≤ 3 * n := by
        unfold Tz
        split_ifs
        omega
      calc 2 ^ (t + 1) * (Tz (-1))^[t] (Tz (-1) n)
          = 2 * (2 ^ t * (Tz (-1))^[t] (Tz (-1) n)) := by ring
        _ ≤ 2 * (3 ^ oddCountZ (-1) t (Tz (-1) n) * Tz (-1) n) := by linarith
        _ = 3 ^ oddCountZ (-1) t (Tz (-1) n) * (2 * Tz (-1) n) := by ring
        _ ≤ 3 ^ oddCountZ (-1) t (Tz (-1) n) * (3 * n) := mul_le_mul_of_nonneg_left hT hpos.le
        _ = 3 ^ (1 + oddCountZ (-1) t (Tz (-1) n)) * n := by ring

/-- Terras survivors of `3n - 1`: the `2 ≤ n < 2^B` whose first `B` shortcut steps never go
below `n` (`n = 1` is the fixed point). -/
def survivorsMinus (B : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ B)).filter fun n : ℕ => 2 ≤ n ∧ ∀ t ≤ B, (n : ℤ) ≤ (Tz (-1))^[t] (n : ℤ)

theorem survivorsMinus_subset (B : ℕ) : survivorsMinus B ⊆ coefficientSurvivorsMinus B := by
  intro n hn
  obtain ⟨hr, h2, hs⟩ := Finset.mem_filter.1 hn
  refine Finset.mem_filter.2 ⟨hr, ?_⟩
  have g := growthZ_minus B (n : ℤ)
  have hB := hs B le_rfl
  have hnpos : (0 : ℤ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : (2 : ℤ) ^ B * n ≤ 3 ^ oddCountZ (-1) B (n : ℤ) * n :=
    le_trans (mul_le_mul_of_nonneg_left hB (by positivity)) g
  have h2' : (2 : ℤ) ^ B ≤ 3 ^ oddCountZ (-1) B (n : ℤ) := le_of_mul_le_mul_right h1 hnpos
  exact_mod_cast h2'

/-- **Terras–Everett is sign-blind.** The true survivors of `3n - 1` obey the same counting
bound: `#survivors⁻(B)^8 · 84375^B ≤ 16777216^B`, i.e. a proportion at most `0.96891^B`. -/
theorem terras_survivors_minus_exp_decay (B : ℕ) :
    (survivorsMinus B).card ^ 8 * 84375 ^ B ≤ 16777216 ^ B :=
  le_trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Finset.card_le_card (survivorsMinus_subset B)) 8))
    (coefficient_survivors_minus_exp_decay B)

/-- **The decay never reaches zero on `3n - 1`.** The cycle minima `5` and `17` survive every
horizon `B ≥ 5`: a counting bound that holds for both signs cannot empty the survivor set. -/
theorem minus_cycle_survivors (B : ℕ) (hB : 5 ≤ B) :
    5 ∈ survivorsMinus B ∧ 17 ∈ survivorsMinus B := by
  have hpow : 2 ^ 5 ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hB
  have h5 : ∀ t : ℕ, (5 : ℤ) ≤ (Tz (-1))^[t] 5 := by
    intro t
    have := iterate_closed minus5_closed (Or.inl rfl : Minus5 5) t
    rcases this with h | h | h <;> rw [h] <;> decide
  have h17 : ∀ t : ℕ, (17 : ℤ) ≤ (Tz (-1))^[t] 17 := by
    intro t
    have := iterate_closed minus17_closed (Or.inl rfl : Minus17 17) t
    rcases this with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  constructor
  · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by decide, fun t _ => h5 t⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by decide, fun t _ => h17 t⟩

end WordCollapse

/-! ## Strike 3. What the switch count bounds, and what it does not -/

section Switches

open Collatz.Wave13E Collatz.Wave12E

/-- A switch path between two distinct words has at least one switch and a positive
commutator bound: a switch of commutator zero does not change the word. -/
theorem switchPath_pos {B r : ℕ} {m m' : List Bool} (h : SwitchPath B r m m') (hne : m ≠ m') :
    1 ≤ r ∧ 1 ≤ B := by
  induction h with
  | refl m => exact absurd rfl hne
  | step r p u v t m' hB hpath ih =>
    refine ⟨by omega, ?_⟩
    by_contra hB0
    have hB0' : (B : ℤ) ≤ 0 := by exact_mod_cast (show B ≤ 0 by omega)
    have h0 : (ghostSum (v ++ u) : ℤ) - ghostSum (u ++ v) = 0 :=
      abs_eq_zero.mp (le_antisymm (hB.trans hB0') (abs_nonneg _))
    have hz : ghostSum (v ++ u) = ghostSum (u ++ v) := by
      have : (ghostSum (v ++ u) : ℤ) = ghostSum (u ++ v) := by linarith
      exact_mod_cast this
    have heq : v ++ u = u ++ v :=
      ghostSum_injective _ _ (by simp only [List.length_append]; omega)
        (by simp only [List.count_append]; omega) hz
    rw [heq] at ih
    exact hB0 (ih hne).2

/-- **`switch_count_lower_bound` never binds.** Under the hypotheses of Wave 13E's
`window_rigidity` alone (no switch path), the conclusion of `switch_count_lower_bound` holds
strictly for every `r ≥ 1` and `B ≥ 1`. -/
theorem switch_count_bound_of_window (D : ℕ) (hD2 : Nat.Coprime D 2) (hD3 : Nat.Coprime D 3)
    (p₀ m m' t₀ : List Bool) (hl : m'.length = m.length) (hc : m'.count true = m.count true)
    (hne : m ≠ m') (h1 : D ∣ ghostSum (p₀ ++ m ++ t₀)) (h2 : D ∣ ghostSum (p₀ ++ m' ++ t₀))
    (r B : ℕ) (hr : 1 ≤ r) (hB : 1 ≤ B) :
    D * 2 ^ m.count true < r * B * (2 ^ m.length * 3 ^ m.count true) := by
  obtain ⟨_, _, hlt⟩ := window_rigidity D hD2 hD3 p₀ m m' t₀ hl hc hne h1 h2
  calc D * 2 ^ m.count true < 2 ^ m.length * 3 ^ m.count true := hlt
    _ = 1 * (2 ^ m.length * 3 ^ m.count true) := (Nat.one_mul _).symm
    _ ≤ r * B * (2 ^ m.length * 3 ^ m.count true) :=
      Nat.mul_le_mul_right _ (Nat.mul_pos hr hB)

/-- **The switch-count bound is vacuous.** Under exactly the hypotheses of
`Wave13E.switch_count_lower_bound`, one has `D · 2^κ < 2^ℓ 3^κ ≤ r · B · 2^ℓ 3^κ`: the
inequality it asserts is strictly weaker than the window inequality that already holds, so it
never forces `r · B ≥ 2`. -/
theorem switch_count_lower_bound_vacuous (D B r : ℕ) (hD2 : Nat.Coprime D 2)
    (hD3 : Nat.Coprime D 3) (p₀ m m' t₀ : List Bool) (hpath : SwitchPath B r m m')
    (hne : m ≠ m') (h1 : D ∣ ghostSum (p₀ ++ m ++ t₀)) (h2 : D ∣ ghostSum (p₀ ++ m' ++ t₀)) :
    D * 2 ^ m.count true < 2 ^ m.length * 3 ^ m.count true ∧
      2 ^ m.length * 3 ^ m.count true ≤ r * B * (2 ^ m.length * 3 ^ m.count true) := by
  obtain ⟨_, _, hlt⟩ := window_rigidity D hD2 hD3 p₀ m m' t₀ hpath.length_eq hpath.count_eq
    hne h1 h2
  obtain ⟨hr, hB⟩ := switchPath_pos hpath hne
  exact ⟨hlt, Nat.le_mul_of_pos_left _ (Nat.mul_pos hr hB)⟩

/-- The second clause of `denominator_rigidity_of_gap` holds with `r = B = 1` and without
any switch path. -/
theorem denominator_switch_clause_vacuous (S K e : ℕ) (hS : 0 < S) (hK : 0 < K)
    (hgap : 2 ^ (S - e) + 3 ^ K ≤ 2 ^ S) (p m m' t : List Bool)
    (hl : m'.length = m.length) (hc : m'.count true = m.count true) (hne : m ≠ m')
    (h1 : (2 ^ S - 3 ^ K) ∣ ghostSum (p ++ m ++ t))
    (h2 : (2 ^ S - 3 ^ K) ∣ ghostSum (p ++ m' ++ t)) :
    2 ^ (S - e) * 2 ^ m.count true < 2 ^ m.length * 3 ^ m.count true := by
  have hpos : 0 < 2 ^ (S - e) := Nat.pos_of_ne_zero (by positivity)
  have hlt : 3 ^ K < 2 ^ S := by omega
  have hDlow : 2 ^ (S - e) ≤ 2 ^ S - 3 ^ K := Nat.le_sub_of_add_le hgap
  obtain ⟨hD2, hD3⟩ := coprime_denominator S K hS hK hlt
  obtain ⟨_, _, hw⟩ := window_rigidity _ hD2 hD3 p m m' t hl hc hne h1 h2
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hDlow) hw

/-- At the Bařina signature `n = 27` the switch clause of `barina_n27_switch_rigidity` holds
for every pair of distinct windows of one signature, with `r = B = 1`. -/
theorem barina_n27_switch_clause_vacuous (p m m' t : List Bool)
    (hl : m'.length = m.length) (hc : m'.count true = m.count true) (hne : m ≠ m')
    (h1 : (2 ^ 18340740190704 - 3 ^ 11571718688839) ∣ ghostSum (p ++ m ++ t))
    (h2 : (2 ^ 18340740190704 - 3 ^ 11571718688839) ∣ ghostSum (p ++ m' ++ t)) :
    2 ^ (18340740190704 - 47) * 2 ^ m.count true < 2 ^ m.length * 3 ^ m.count true :=
  denominator_switch_clause_vacuous 18340740190704 11571718688839 47 (by decide) (by decide)
    barina_denominator_enclosures.2.2.1 p m m' t hl hc hne h1 h2

/-- `WSwitchPath s m m'`: `m'` is reached from `m` by block switches
`p ++ u ++ v ++ t ↦ p ++ v ++ u ++ t` whose *weighted* commutators
`2^|p| · 3^(k_t) · |C(vu) - C(uv)|` add up to `s`. -/
inductive WSwitchPath : ℕ → List Bool → List Bool → Prop
  | refl (m : List Bool) : WSwitchPath 0 m m
  | step (s : ℕ) (p u v t m' : List Bool) :
      WSwitchPath s (p ++ (v ++ u) ++ t) m' →
      WSwitchPath (s + 2 ^ p.length * 3 ^ t.count true *
        ((ghostSum (v ++ u) : ℤ) - ghostSum (u ++ v)).natAbs) (p ++ (u ++ v) ++ t) m'

theorem WSwitchPath.length_eq {s : ℕ} {m m' : List Bool} (h : WSwitchPath s m m') :
    m'.length = m.length := by
  induction h with
  | refl m => rfl
  | step s p u v t m' _ ih =>
    rw [ih]
    simp only [List.length_append]
    omega

theorem WSwitchPath.count_eq {s : ℕ} {m m' : List Bool} (h : WSwitchPath s m m') :
    m'.count true = m.count true := by
  induction h with
  | refl m => rfl
  | step s p u v t m' _ ih =>
    rw [ih]
    simp only [List.count_append]
    omega

/-- **Exact weighted displacement.** A weighted switch path moves the numerator by at most its
weight. -/
theorem WSwitchPath.diff_le {s : ℕ} {m m' : List Bool} (h : WSwitchPath s m m') :
    |(ghostSum m' : ℤ) - ghostSum m| ≤ s := by
  induction h with
  | refl m => simp
  | step s p u v t m' _ ih =>
    have id := window_identity p (u ++ v) (v ++ u) t
      (by simp only [List.length_append]; omega) (by simp only [List.count_append]; omega)
    have hstep : |(ghostSum (p ++ (v ++ u) ++ t) : ℤ) - ghostSum (p ++ (u ++ v) ++ t)| =
        2 ^ p.length * 3 ^ t.count true * |(ghostSum (v ++ u) : ℤ) - ghostSum (u ++ v)| := by
      rw [id, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ p.length * 3 ^ t.count true)]
    have htri := abs_add_le ((ghostSum m' : ℤ) - ghostSum (p ++ (v ++ u) ++ t))
      ((ghostSum (p ++ (v ++ u) ++ t) : ℤ) - ghostSum (p ++ (u ++ v) ++ t))
    rw [sub_add_sub_cancel] at htri
    push_cast
    linarith

/-- **The bound that does bind.** Two distinct words whose numerators are divisible by `D`
and which are joined by a weighted switch path of weight `s` satisfy `D ≤ s`: the sum of
`2^|p| 3^(k_t) |commutator|` over the switches is at least the modulus. -/
theorem weighted_switch_bound (D s : ℕ) (w w' : List Bool) (hpath : WSwitchPath s w w')
    (hne : w ≠ w') (h1 : D ∣ ghostSum w) (h2 : D ∣ ghostSum w') : D ≤ s := by
  have h := general_rigidity D w w' hpath.length_eq.symm hpath.count_eq.symm hne h1 h2
  have := h.trans hpath.diff_le
  exact_mod_cast this

/-- `C(w w) = (3^k + 2^ℓ) C(w)`. -/
theorem ghostSum_square (w : List Bool) :
    ghostSum (w ++ w) = (3 ^ w.count true + 2 ^ w.length) * ghostSum w := by
  rw [ghostSum_append]
  ring

private theorem coprime_two_pow_add_three_pow (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    Nat.Coprime (2 ^ x + 3 ^ y) 2 ∧ Nat.Coprime (2 ^ x + 3 ^ y) 3 := by
  have h2 : (2 ^ x) % 2 = 0 := by
    obtain ⟨s, rfl⟩ : ∃ s, x = s + 1 := ⟨x - 1, by omega⟩
    rw [pow_succ]
    omega
  have h3 : (3 ^ y) % 2 = 1 := by rw [Nat.pow_mod]; simp
  have h3' : (3 ^ y) % 3 = 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, y = k + 1 := ⟨y - 1, by omega⟩
    rw [pow_succ]
    omega
  have h2' : (2 ^ x) % 3 ≠ 0 := by
    intro h
    have hdvd : 3 ∣ 2 ^ x := Nat.dvd_of_mod_eq_zero h
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd
    omega
  constructor
  · apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    omega
  · apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    omega

/-- **Two unit switches collide at every scale.** For every word `mid`, put
`x = |mid| + 2`, `y = k(mid) + 1` and `M = 2^x + 3^y` (prime to `6`). The words
`(10·mid)(10·mid)` and `(01·mid)(01·mid)` are distinct, both numerators are divisible by `M`,
and they are joined by `r = 2` adjacent transpositions of commutator `B = 1`, one half-period
apart. No lower bound on `r · B` that grows with the modulus holds for moduli prime to `6`. -/
theorem unit_switch_collision (mid : List Bool) :
    let w := ([true, false] ++ mid) ++ ([true, false] ++ mid)
    let w' := ([false, true] ++ mid) ++ ([false, true] ++ mid)
    let M := 2 ^ (mid.length + 2) + 3 ^ (mid.count true + 1)
    w ≠ w' ∧ M ∣ ghostSum w ∧ M ∣ ghostSum w' ∧ SwitchPath 1 2 w w' ∧
      Nat.Coprime M 2 ∧ Nat.Coprime M 3 := by
  intro w w' M
  have hc1 : ([true, false] ++ mid).count true = mid.count true + 1 := by
    simp
  have hc2 : ([false, true] ++ mid).count true = mid.count true + 1 := by
    simp
  have hl1 : ([true, false] ++ mid).length = mid.length + 2 := by simp
  have hl2 : ([false, true] ++ mid).length = mid.length + 2 := by simp
  have hcomm : |(ghostSum ([false] ++ [true]) : ℤ) - ghostSum ([true] ++ [false])| ≤ (1 : ℕ) := by
    decide
  refine ⟨by simp [w, w'], ?_, ?_, ?_, coprime_two_pow_add_three_pow _ _ (by omega) (by omega)⟩
  · refine ⟨ghostSum ([true, false] ++ mid), ?_⟩
    show ghostSum (([true, false] ++ mid) ++ ([true, false] ++ mid)) = _
    rw [ghostSum_square, hc1, hl1]
    ring
  · refine ⟨ghostSum ([false, true] ++ mid), ?_⟩
    show ghostSum (([false, true] ++ mid) ++ ([false, true] ++ mid)) = _
    rw [ghostSum_square, hc2, hl2]
    ring
  · have e0 : w = [] ++ ([true] ++ [false]) ++ (mid ++ ([true, false] ++ mid)) := by simp [w]
    have e1 : [] ++ ([false] ++ [true]) ++ (mid ++ ([true, false] ++ mid)) =
        ([false, true] ++ mid) ++ ([true] ++ [false]) ++ mid := by simp
    have e2 : ([false, true] ++ mid) ++ ([false] ++ [true]) ++ mid = w' := by simp [w']
    rw [e0]
    refine SwitchPath.step 1 [] [true] [false] _ w' hcomm ?_
    rw [e1]
    refine SwitchPath.step 0 ([false, true] ++ mid) [true] [false] mid w' hcomm ?_
    rw [e2]
    exact SwitchPath.refl w'

private theorem wswitch_refl_of_eq {a b : List Bool} (h : a = b) : WSwitchPath 0 a b :=
  h ▸ WSwitchPath.refl a

private theorem wswitch_step_of_eq {s s' : ℕ} {a b m' : List Bool} (p u v t : List Bool)
    (ha : a = p ++ (u ++ v) ++ t) (hb : b = p ++ (v ++ u) ++ t) (h : WSwitchPath s b m')
    (hs : s' = s + 2 ^ p.length * 3 ^ t.count true *
      ((ghostSum (v ++ u) : ℤ) - ghostSum (u ++ v)).natAbs) : WSwitchPath s' a m' := by
  subst ha hb hs
  exact .step s p u v t m' h

/-- **The weighted bound is attained up to a unit.** On the family of `unit_switch_collision`
the two transpositions have total weight `3^k(mid) · M`, where `M = 2^x + 3^y` is the modulus
and `3^k(mid)` is invertible modulo `M`. -/
theorem unit_switch_weight (mid : List Bool) :
    WSwitchPath (3 ^ mid.count true * (2 ^ (mid.length + 2) + 3 ^ (mid.count true + 1)))
      (([true, false] ++ mid) ++ ([true, false] ++ mid))
      (([false, true] ++ mid) ++ ([false, true] ++ mid)) := by
  have hc : ((ghostSum ([false] ++ [true]) : ℤ) - ghostSum ([true] ++ [false])).natAbs = 1 := by
    decide
  refine wswitch_step_of_eq (s := 2 ^ (mid.length + 2) * 3 ^ mid.count true) []
    [true] [false] (mid ++ ([true, false] ++ mid)) (by simp) rfl
    (wswitch_step_of_eq (s := 0) ([false, true] ++ mid) [true] [false] mid (by simp) rfl
      (wswitch_refl_of_eq (by simp)) ?_) ?_
  · rw [hc]
    simp only [List.length_append, List.length_cons, List.length_nil]
    ring
  · have h1 : ([true, false] : List Bool).count true = 1 := by decide
    rw [hc]
    simp only [List.length_nil, List.count_append, h1]
    ring

/-- **Half-period double switches are invisible to `2^s + 3^k`.** Replace a block `a` by a
block `a'` of the same signature at two sites exactly one half-period `(s, k)` apart. The
numerator moves by `2^|p| 3^(k_t) (3^k + 2^s) (C(a') - C(a))`, for every word. -/
theorem half_period_double_switch (p a a' m t : List Bool) (hla : a'.length = a.length)
    (hca : a'.count true = a.count true) :
    (ghostSum (p ++ a' ++ m ++ a' ++ t) : ℤ) - ghostSum (p ++ a ++ m ++ a ++ t) =
      2 ^ p.length * 3 ^ t.count true *
        ((3 ^ (m.count true + a.count true) + 2 ^ (a.length + m.length)) *
          ((ghostSum a' : ℤ) - ghostSum a)) := by
  rw [two_site_identity p a a' m a a' t hla hca hla hca]
  ring

/-- **Exact collision threshold of the non-local double switch.** Let the two sites be a
half-period apart, `|a| + |m| = s`, `k(m) + k(a) = k`, `3^k < 2^s`, so the full denominator is
`D = 2^(2s) - 3^(2k) = (2^s - 3^k)(2^s + 3^k)`. If `D` divides the numerator of the word, it
divides the numerator of the doubly switched word **iff** the half denominator `2^s - 3^k`
divides the single commutator `C(a') - C(a)`. -/
theorem half_period_collision_iff (p a a' m t : List Bool) (hla : a'.length = a.length)
    (hca : a'.count true = a.count true) (hk : 0 < m.count true + a.count true)
    (hlt : 3 ^ (m.count true + a.count true) < 2 ^ (a.length + m.length))
    (h1 : (2 ^ (2 * (a.length + m.length)) - 3 ^ (2 * (m.count true + a.count true))) ∣
      ghostSum (p ++ a ++ m ++ a ++ t)) :
    (2 ^ (2 * (a.length + m.length)) - 3 ^ (2 * (m.count true + a.count true))) ∣
        ghostSum (p ++ a' ++ m ++ a' ++ t) ↔
      (((2 ^ (a.length + m.length) - 3 ^ (m.count true + a.count true) : ℕ) : ℤ) ∣
        (ghostSum a' : ℤ) - ghostSum a) := by
  set s := a.length + m.length with hs
  set k := m.count true + a.count true with hk'
  have hs0 : 0 < s := by
    by_contra h0
    have : s = 0 := by omega
    rw [this] at hlt
    have : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by decide)
    omega
  have hsq : 3 ^ (2 * k) < 2 ^ (2 * s) := by
    rw [Nat.mul_comm 2 k, Nat.mul_comm 2 s, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left hlt (by decide)
  obtain ⟨hD2, hD3⟩ := coprime_denominator (2 * s) (2 * k) (by omega) (by omega) hsq
  have hfac : ((2 ^ (2 * s) - 3 ^ (2 * k) : ℕ) : ℤ) =
      ((2 ^ s - 3 ^ k : ℕ) : ℤ) * ((3 : ℤ) ^ k + 2 ^ s) := by
    push_cast [Nat.cast_sub hsq.le, Nat.cast_sub hlt.le]
    ring
  rw [two_site_collision_iff _ hD2 hD3 p a a' m a a' t hla hca hla hca h1, hfac]
  have hpos : (0 : ℤ) < (3 : ℤ) ^ k + 2 ^ s := by positivity
  rw [show (3 : ℤ) ^ k * ((ghostSum a' : ℤ) - ghostSum a) +
      2 ^ s * ((ghostSum a' : ℤ) - ghostSum a) =
      ((ghostSum a' : ℤ) - ghostSum a) * ((3 : ℤ) ^ k + 2 ^ s) by ring]
  exact mul_dvd_mul_iff_right hpos.ne'

end Switches

end Collatz.Wave13D

/-! ## Axiom audit -/

#print axioms Collatz.Wave13D.dfits_exponent
#print axioms Collatz.Wave13D.dfits_valley_exponent
#print axioms Collatz.Wave13D.dpath_valley_exponent
#print axioms Collatz.Wave13D.mersenne_circuit_saturates
#print axioms Collatz.Wave13D.dpath_drift_le
#print axioms Collatz.Wave13D.window_forces_flat_arcs
#print axioms Collatz.Wave13D.two_circuit_rational_cycle
#print axioms Collatz.Wave13D.square_window_escape_41_65
#print axioms Collatz.Wave13D.square_window_escape_306_485
#print axioms Collatz.Wave13D.balanced_signature_exists
#print axioms Collatz.Wave13D.rational_no_polynomial_ceiling
#print axioms Collatz.Wave13D.dRun_sound
#print axioms Collatz.Wave13D.plus439_escapes_square_window
#print axioms Collatz.Wave13D.plus13_escapes_rational_square_window
#print axioms Collatz.Wave13D.t13_sharp_valley_test
#print axioms Collatz.Wave13D.t13_window_chain
#print axioms Collatz.Wave13D.closesLin_sound
#print axioms Collatz.Wave13D.budgetLe_sound
#print axioms Collatz.Wave13D.closesLin_succ
#print axioms Collatz.Wave13D.closesLin_mono
#print axioms Collatz.Wave13D.budgetLe_anti
#print axioms Collatz.Wave13D.bitHeight_le_of_lt
#print axioms Collatz.Wave13D.t13_window_excludes_shell
#print axioms Collatz.Wave13D.t13_window_ceiling_71
#print axioms Collatz.Wave13D.t13_exact_ceilings
#print axioms Collatz.Wave13D.t13_cutoff_slack
#print axioms Collatz.Wave13D.t13_cutoff_crossover
#print axioms Collatz.Wave13D.t13_large_cutoff_crossover
#print axioms Collatz.Wave13D.t13_power_bound_ceilings
#print axioms Collatz.Wave13D.Tz_add_two_mul
#print axioms Collatz.Wave13D.shadowZ
#print axioms Collatz.Wave13D.oddCountZ_shadow
#print axioms Collatz.Wave13D.oddCountZ_le
#print axioms Collatz.Wave13D.followsZ_shadow
#print axioms Collatz.Wave13D.oddCountZ_of_follows
#print axioms Collatz.Wave13D.exists_followerZ
#print axioms Collatz.Wave13D.Tz_mod_three
#print axioms Collatz.Wave13D.iterateZ_mod_three
#print axioms Collatz.Wave13D.iterateZ_mod_three_of_oddCount
#print axioms Collatz.Wave13D.exists_scaled_two_pow_cong
#print axioms Collatz.Wave13D.exists_target_cong
#print axioms Collatz.Wave13D.Tz_iterate_two_pow_mul
#print axioms Collatz.Wave13D.every_word_hits_target
#print axioms Collatz.Wave13D.iterate_closed
#print axioms Collatz.Wave13D.reaches_separated
#print axioms Collatz.Wave13D.minus1_closed
#print axioms Collatz.Wave13D.minus5_closed
#print axioms Collatz.Wave13D.minus17_closed
#print axioms Collatz.Wave13D.every_word_hits_cycle_minus
#print axioms Collatz.Wave13D.no_prefix_classifier_minus
#print axioms Collatz.Wave13D.plus5a_closed
#print axioms Collatz.Wave13D.plus5b_closed
#print axioms Collatz.Wave13D.plus5c_closed
#print axioms Collatz.Wave13D.every_word_hits_cycle_plus5
#print axioms Collatz.Wave13D.followsZ_natCast
#print axioms Collatz.Wave13D.every_word_hits_target_plus
#print axioms Collatz.Wave13D.follows_all_odd
#print axioms Collatz.Wave13D.follows_all_odd_of_eq
#print axioms Collatz.Wave13D.all_odd_collapse_lower
#print axioms Collatz.Wave13D.three_pow_dvd_two_pow_add_one
#print axioms Collatz.Wave13D.all_odd_collapse_attained
#print axioms Collatz.Wave13D.all_odd_collapse_lower_minus
#print axioms Collatz.Wave13D.oddCountZ_neg
#print axioms Collatz.Wave13D.oddCountZ_natCast
#print axioms Collatz.Wave13D.reflect_lt
#print axioms Collatz.Wave13D.reflect_reflect
#print axioms Collatz.Wave13D.oddCountZ_minus_eq
#print axioms Collatz.Wave13D.card_filter_comp_invol
#print axioms Collatz.Wave13D.card_oddCountZ_minus_eq
#print axioms Collatz.Wave13D.card_coefficientSurvivorsMinus
#print axioms Collatz.Wave13D.coefficient_survivors_minus_exp_decay
#print axioms Collatz.Wave13D.growthZ_minus
#print axioms Collatz.Wave13D.survivorsMinus_subset
#print axioms Collatz.Wave13D.terras_survivors_minus_exp_decay
#print axioms Collatz.Wave13D.minus_cycle_survivors
#print axioms Collatz.Wave13D.switchPath_pos
#print axioms Collatz.Wave13D.switch_count_bound_of_window
#print axioms Collatz.Wave13D.switch_count_lower_bound_vacuous
#print axioms Collatz.Wave13D.denominator_switch_clause_vacuous
#print axioms Collatz.Wave13D.barina_n27_switch_clause_vacuous
#print axioms Collatz.Wave13D.WSwitchPath.length_eq
#print axioms Collatz.Wave13D.WSwitchPath.count_eq
#print axioms Collatz.Wave13D.WSwitchPath.diff_le
#print axioms Collatz.Wave13D.weighted_switch_bound
#print axioms Collatz.Wave13D.ghostSum_square
#print axioms Collatz.Wave13D.unit_switch_collision
#print axioms Collatz.Wave13D.unit_switch_weight
#print axioms Collatz.Wave13D.half_period_double_switch
#print axioms Collatz.Wave13D.half_period_collision_iff
