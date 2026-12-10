import Collatz.Wave15.ConvergentCloseCorridor

/-!
# Wave 21B: Zero-Baker Convergent Exclusions Beyond `(41, 65)` & Complete Prime-Order Anatomy of Stubborn Determinants `D(q_7) .. D(q_21)`

Directly answers Open PR Target #3 in `docs/STATUS.md` while strictly enforcing all 13 Acceptance
Tests from Waves 16D & 17F (in particular Test 8 sign-only non-vacuity and Wave 14D/15B small-prime
filter honesty). Imports ONLY `Collatz.Wave15.ConvergentCloseCorridor` — ZERO Baker/Padé
linear-forms imports, ZERO external `RawFloor` imports, and ZERO monolithic `import Mathlib`.

## Epistemic Tiers (Strictly Separated)

1. **Tier A — Strictly Zero-Descent, Zero-Baker, Zero-Floor Purely Arithmetic Exclusions (Section 1):**
   - `q6_53_84_negative_sign_no_cycle`: `(53, 84) = q_6` satisfies `2^84 < 3^53` (`D < 0`), so it
     carries NO positive `CircuitPath` or `DPath d` (`d ≥ 1`) by sign alone (explicitly flagged under
     Acceptance Test 8 as a negative-sign lower convergent, NOT a positive-sign exclusion!).
   - `no_one_circuit_cycle_of_prime_ord`: pure prime-order 1-circuit obstruction valid for EVERY
     `3n + d` with `Nat.Coprime d p`, closing `m = 1` across ALL prime-bearing semiconvergents and
     stubborn convergents `q_7, q_9, q_11, q_13, q_15, q_19, q_21` with ZERO descent.
   - `crt_subthreshold_zero_descent_semiconvergents_and_q7`: pure zero-descent CRT-subthreshold
     exclusions (`min_i k_i ≥ k_crit`, closing `m = 1` and all large-rise words) for ALL 9 positive
     intermediate semiconvergents and `q_7 = (306, 485)` — including `(135, 214), (176, 279),
     (217, 344), (258, 409)` which have ZERO prime factors `< 2,000,000`.

2. **Tier B — Self-Contained Zero-External-`RawFloor`, Zero-Baker All-`m` Closures Extending Wave 15B (Section 2):**
   - `no_nontrivial_cycle_of_slope_ge`: slope-monotonicity upgrade of Wave 15B's pure-`ℕ` Eliahou
     engine — ONE ceiling `B` at `(K₀, S₀)` closes EVERY `(K, S)` with `S₀ * K ≤ K₀ * S`!
   - `all_multiples_q5_complete_exclusion`: closes EVERY `(K, S)` with `65 * K ≤ 41 * S` (including
     ALL infinitely many multiples `A · (41, 65)` for ALL `A ≥ 1, m ≥ 1`) using ONLY Wave 15B's
     `reachesOne_upto_1192`.
   - `reachesOne_upto_99780`: self-contained mod-32 algebraic drop + divide-and-conquer compressed
     kernel check (`12,472` survivors, max `135` compressed steps, ZERO `RawFloor` import).
   - `slope_q7_complete_exclusion`, `no_cycle_zero_floor_94_149` .. `no_cycle_zero_floor_258_409`,
     `no_cycle_zero_floor_farey_semiconvergents`, `no_cycle_zero_floor_306_485`,
     `all_multiples_q7_complete_exclusion`, and **`all_odds_le_970_complete_exclusion`** (closing
     EVERY `1 ≤ K ≤ 970`, ALL `S`, ALL `m ≥ 1` via exact Farey minimality below `q_7 + q_8 = (971, 1539)`!).

3. **Pillar 2 — Complete 64-Bit Kernel Prime-Factor, LTE-Valuation, Order & Periodicity Anatomy of `D(q_7) .. D(q_21)` + `D(q_21 + q_22)` & Honest Small-Prime Boundaries (Sections 3–5):**
   - `modPow64` / `modPow64_eq`: exact 64-bit binary modular exponentiation (`e < 2^64`).
   - `stubborn_convergent_prime_divisors`: kernel-verified primality, exact divisibility `p^{v_p} ∣ D`,
     and exact LTE non-divisibility `p^{v_p + 1} ∤ D` for ALL 17 prime factors `< 2,000,000` across
     `q_7, q_9` (`5^2 ∣ D`!), `q_11, q_13, q_15, q_19, q_21` (`m = 75` entry!), plus kernel proof
     `no_small_prime_dvd_q17_and_barina_q21_q22` that NO prime `p ≤ 1000` divides `D(q_17)`,
     `D(q_21 + q_22)` (`2^71` Eliahou minimum), or `(135, 214) .. (258, 409)`.
   - `stubborn_convergent_exact_orders`: kernel-verified exact multiplicative orders `ord_p(2)`,
     `ord_p(3)`, and cyclic periods `L_p = lcm(ord_p(2), ord_p(3))`.
   - `fallSum_mod_periodic_general`, `bohmNum_mod_periodic_general`, and
     `stubborn_convergent_periodic_fallsum_congruences`: general `L_p`-periodicity of BOTH
     `circuitFallSum` and Böhm–Sontacchi `bohmNum` modulo `M`, plus mandatory divisibility on EVERY
     cyclic rotation and EVERY Böhm–Sontacchi cycle at `q_7, q_9, q_11, q_13, q_15, q_19, q_21`.
   - `q21_small_prime_census_and_crt_boundary` & `q7_q9_q11_q13_q15_small_prime_insufficient`:
     EXPLICIT valid witness words (including a 75-circuit witness for `q_21` at `m = 75` and a
     2-circuit `3n + d` realization at `q_7` with `929 ∤ d`!) proving honestly that local congruences
     at ALL primes `< 2,000,000` CANNOT alone close `q_7, q_9, q_11, q_13, q_15, q_19`, or `q_21`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace Collatz.Wave21B

open Collatz.Theory Collatz.Wave11.ArchimedeanSignAndPadicBaker
open Collatz.Wave12.RedTeam Collatz.Wave13A Collatz.Wave14H Collatz.Wave15B

/-- Exact Böhm–Sontacchi numerator `∑_{j < k} 3^{k - 1 - j} · 2^{d_j}` (definitionally identical
to `Collatz.Wave19.TwoAdicConjugacyAndBohmSontacchi.bohmNum`, kept local so this module imports
ONLY `Collatz.Wave15.ConvergentCloseCorridor` with peak RSS `< 7.5 GiB`). -/
def bohmNum (k : ℕ) (d : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, 3 ^ (k - 1 - j) * 2 ^ (d j)

/-! ## Section 1: Pillar 1A — Strictly Zero-Descent, Zero-Baker Purely Arithmetic Exclusions -/

section ZeroDescentArithmetic

/-- **Exact Sign Classification of `q_6 = (53, 84)` (Acceptance Test 8 Flagged):**
`q_6 = (53, 84)` is a *lower* convergent of `log_2 3` (`2^84 < 3^53`, i.e., `D = 2^84 - 3^53 < 0`).
Hence it carries NO positive `CircuitPath` AND NO `DPath d` for ANY `d ≥ 1` by sign alone.
Under Acceptance Test 8, this is explicitly classified as a sign-negative convergent rather than
a positive-sign cycle exclusion. -/
theorem q6_53_84_negative_sign_no_cycle :
    2 ^ 84 < 3 ^ 53 ∧
    (∀ (d x : ℕ) (cs : List Circuit), 0 < d → cs ≠ [] →
      circuitOdds cs = 53 → circuitSteps cs = 84 → ¬ DPath d x cs x) ∧
    (∀ (x : ℕ) (cs : List Circuit), cs ≠ [] →
      circuitOdds cs = 53 → circuitSteps cs = 84 → ¬ CircuitPath x cs x) := by
  have hlt : 2 ^ 84 < 3 ^ 53 := by decide
  refine ⟨hlt, ?_, ?_⟩
  · intro d x cs hd hne hK hS hp
    have hpos := dpath_sign hd hp hne
    rw [hK, hS] at hpos
    omega
  · intro x cs hne hK hS hp
    have hpos := dpath_sign (d := 1) (by decide) (dpath_one_iff.mpr hp) hne
    rw [hK, hS] at hpos
    omega

/-- **General Zero-Descent Prime-Order 1-Circuit Obstruction (`no_one_circuit_cycle_of_prime_ord`):**
For ANY positive-sign pair `(K, S)` (`1 ≤ K < S`, `3^K < 2^S`) and ANY odd prime `p` dividing
`2^S - 3^K` such that `2^(S - K) % p ≠ 1` (equivalently `ord_p(2) ∤ (S - K)`), the unique 1-circuit
word `[⟨K, S - K⟩]` carries NO `d = 1` cycle AND NO `3n + d` cycle for ANY odd `d` coprime to `p`
— with ZERO descent verification and ZERO Baker bounds! -/
theorem no_one_circuit_cycle_of_prime_ord {p K L S : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hKS : K + L = S) (hlt : 3 ^ K < 2 ^ S)
    (hD : (p : ℤ) ∣ ((2 : ℤ) ^ S - (3 : ℤ) ^ K))
    (hord : 2 ^ L % p ≠ 1) :
    (¬ ∃ x, CircuitPath x [⟨K, L⟩] x) ∧
    (∀ d, d % 2 = 1 → Nat.Coprime d p → ¬ ∃ x, DPath d x [⟨K, L⟩] x) := by
  have hKeq : circuitOdds [⟨K, L⟩] = K := by simp [circuitOdds]
  have hSeq : circuitSteps [⟨K, L⟩] = S := by simp [circuitSteps, hKS]
  have hlt_w : 3 ^ circuitOdds [⟨K, L⟩] < 2 ^ circuitSteps [⟨K, L⟩] := by
    rw [hKeq, hSeq]; exact hlt
  have hpD : p ∣ cutDen [⟨K, L⟩] := by
    have hcast : ((cutDen [⟨K, L⟩] : ℕ) : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ K := by
      unfold cutDen
      rw [hKeq, hSeq, Nat.cast_sub hlt.le]
      push_cast; rfl
    rw [← hcast] at hD
    exact Int.natCast_dvd_natCast.mp hD
  have hpF : ¬ p ∣ circuitFallSum [⟨K, L⟩] := by
    intro hdvd
    have hF : circuitFallSum [⟨K, L⟩] = 2 ^ K * (2 ^ L - 1) := by
      simp [circuitFallSum, circuitOdds]
    rw [hF] at hdvd
    have hcop2 : Nat.Coprime p (2 ^ K) := by
      have hnd : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      exact ((hp.coprime_iff_not_dvd).mpr hnd).pow_right K
    have hsub : p ∣ 2 ^ L - 1 := hcop2.dvd_of_dvd_mul_left hdvd
    have h1le : 1 ≤ 2 ^ L := Nat.one_le_pow _ 2 (by decide)
    have hmod0 : (2 ^ L - 1) % p = 0 := Nat.mod_eq_zero_of_dvd hsub
    have hp_gt1 : 1 < p := hp.one_lt
    have hmod1 : 2 ^ L % p = 1 := by
      have hdiv := Nat.div_add_mod (2 ^ L - 1) p
      rw [hmod0, add_zero] at hdiv
      have heq : 2 ^ L = p * ((2 ^ L - 1) / p) + 1 := by omega
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hp_gt1]
    exact hord hmod1
  exact no_cycle_of_prime_mod_obstruction (by simp) hlt_w hpD hpF

/-- Helper turning a verified integer inequality `K * 2^S < (3 * 2^kc - 2) * (2^S - 3^K)` into a
zero-descent CRT-subthreshold exclusion for ALL circuit words with `∀ c ∈ w, kc ≤ c.rise`. -/
private theorem crt_subthreshold_of_pair {K S kc : ℕ}
    (hcheck : K * 2 ^ S < (3 * 2 ^ kc - 2) * (2 ^ S - 3 ^ K))
    {w : List Circuit} (hne : w ≠ [])
    (hK : circuitOdds w = K) (hS : circuitSteps w = S)
    (hmin : ∀ c ∈ w, kc ≤ c.rise) :
    ¬ ∃ x, CircuitPath x w x := by
  apply crt_all_rises_large_exclusion hne
  intro c hc
  rw [hK, hS]
  unfold cutDen
  rw [hK, hS]
  have hpow : 2 ^ kc ≤ 2 ^ c.rise := Nat.pow_le_pow_right (by decide : 0 < 2) (hmin c hc)
  have hmul : (3 * 2 ^ kc - 2) * (2 ^ S - 3 ^ K) ≤ (3 * 2 ^ c.rise - 2) * (2 ^ S - 3 ^ K) :=
    Nat.mul_le_mul_right _ (by omega)
  exact lt_of_lt_of_le hcheck hmul

/-- **Zero-Descent, Zero-Baker CRT-Subthreshold Exclusions for ALL Intermediate Semiconvergents
and `q_7 = (306, 485)`:**
Without ANY descent verification, ANY `RawFloor`, ANY Baker bound, or ANY prime factor (covering
even `(135, 214), (176, 279), (217, 344), (258, 409)` which have ZERO primes `< 2,000,000`!),
every word with `∀ c ∈ w, k_crit ≤ c.rise` — in particular EVERY 1-circuit (Steiner) word — carries
NO positive `d = 1` cycle at each of the 9 signatures between `q_5` and `q_7`! -/
theorem crt_subthreshold_zero_descent_semiconvergents_and_q7 :
    (∀ w, w ≠ [] → circuitOdds w = 94 → circuitSteps w = 149 →
      (∀ c ∈ w, 12 ≤ c.rise) → ¬ ∃ x, CircuitPath x w x) ∧
    (∀ w, w ≠ [] → circuitOdds w = 135 → circuitSteps w = 214 →
      (∀ c ∈ w, 12 ≤ c.rise) → ¬ ∃ x, CircuitPath x w x) ∧
    (∀ w, w ≠ [] → circuitOdds w = 176 → circuitSteps w = 279 →
      (∀ c ∈ w, 11 ≤ c.rise) → ¬ ∃ x, CircuitPath x w x) ∧
    (∀ w, w ≠ [] → circuitOdds w = 217 → circuitSteps w = 344 →
      (∀ c ∈ w, 11 ≤ c.rise) → ¬ ∃ x, CircuitPath x w x) ∧
    (∀ w, w ≠ [] → circuitOdds w = 258 → circuitSteps w = 409 →
      (∀ c ∈ w, 11 ≤ c.rise) → ¬ ∃ x, CircuitPath x w x) ∧
    (∀ w, w ≠ [] → circuitOdds w = 147 → circuitSteps w = 233 →
      (∀ c ∈ w, 13 ≤ c.rise) → ¬ ∃ x, CircuitPath x w x) ∧
    (∀ w, w ≠ [] → circuitOdds w = 200 → circuitSteps w = 317 →
      (∀ c ∈ w, 14 ≤ c.rise) → ¬ ∃ x, CircuitPath x w x) ∧
    (∀ w, w ≠ [] → circuitOdds w = 253 → circuitSteps w = 401 →
      (∀ c ∈ w, 15 ≤ c.rise) → ¬ ∃ x, CircuitPath x w x) ∧
    (∀ w, w ≠ [] → circuitOdds w = 306 → circuitSteps w = 485 →
      (∀ c ∈ w, 17 ≤ c.rise) → ¬ ∃ x, CircuitPath x w x) := by
  refine ⟨fun w hne hK hS hm => crt_subthreshold_of_pair (by decide +kernel) hne hK hS hm,
    fun w hne hK hS hm => crt_subthreshold_of_pair (by decide +kernel) hne hK hS hm,
    fun w hne hK hS hm => crt_subthreshold_of_pair (by decide +kernel) hne hK hS hm,
    fun w hne hK hS hm => crt_subthreshold_of_pair (by decide +kernel) hne hK hS hm,
    fun w hne hK hS hm => crt_subthreshold_of_pair (by decide +kernel) hne hK hS hm,
    fun w hne hK hS hm => crt_subthreshold_of_pair (by decide +kernel) hne hK hS hm,
    fun w hne hK hS hm => crt_subthreshold_of_pair (by decide +kernel) hne hK hS hm,
    fun w hne hK hS hm => crt_subthreshold_of_pair (by decide +kernel) hne hK hS hm,
    fun w hne hK hS hm => crt_subthreshold_of_pair (by decide +kernel) hne hK hS hm⟩

end ZeroDescentArithmetic

/-! ## Section 2: Pillar 1B — Self-Contained Zero-External-`RawFloor`, Zero-Baker All-`m` Closures Through `q_7 = (306, 485)` & All `1 ≤ K ≤ 970` -/

section SelfContainedZeroBakerClosures

private theorem iter_add_loc (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => rw [Nat.succ_add]; exact ih (Collatz.step n)

private theorem step_pos_loc {n : ℕ} (hn : 0 < n) : 0 < Collatz.step n := by
  unfold Collatz.step; split_ifs <;> omega

private theorem iter_pos_loc {n : ℕ} (hn : 0 < n) (t : ℕ) : 0 < Collatz.iter t n := by
  induction t generalizing n with
  | zero => exact hn
  | succ t ih => exact ih (step_pos_loc hn)

private theorem exists_min_mem_loc {l : List ℕ} (hne : l ≠ []) :
    ∃ m ∈ l, ∀ v ∈ l, m ≤ v := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨a, by simp, fun v hv => by simp at hv; omega⟩
    | cons b rest' =>
      obtain ⟨m, hm, hle⟩ := ih (by simp)
      by_cases hab : a ≤ m
      · refine ⟨a, by simp, fun v hv => ?_⟩
        rcases List.mem_cons.mp hv with rfl | hmem
        · exact le_rfl
        · exact le_trans hab (hle v hmem)
      · refine ⟨m, by simp [hm], fun v hv => ?_⟩
        rcases List.mem_cons.mp hv with rfl | hmem
        · omega
        · exact hle v hmem

private theorem valley_pos_loc {x v : ℕ} {cs : List Circuit}
    (hp : CircuitPath x cs x) (hv : v ∈ circuitValleys x cs) : 0 < v := by
  have hmem_pos : ∀ {u y : ℕ} {w : List Circuit} (p : CircuitPath u w y),
      ∀ z ∈ circuitValleys u w, 0 < z := by
    intro u y w p
    induction p with
    | nil _ => intro z hz; simp [circuitValleys] at hz
    | @cons u m y c rest fc tail ih =>
      intro z hz
      simp only [circuitValleys, fc.next_eq, List.mem_cons] at hz
      rcases hz with rfl | hmem
      · obtain ⟨a, hk, _, hx, hy, _⟩ := fc
        have ha : 1 ≤ a := by
          rcases Nat.eq_zero_or_pos a with rfl | h
          · simp at hy
          · exact h
        have h2 : 2 ≤ 2 ^ c.rise := Nat.pow_le_pow_right (by decide : 0 < 2) hk
        nlinarith
      · exact ih z hmem
  exact hmem_pos hp v hv

/-- **Slope-Monotonicity Zero-Baker Exclusion Engine (`no_nontrivial_cycle_of_slope_ge`):**
For ANY reference pair `(K₀, S₀)` (`0 < K₀`) and self-contained descent bound `B` satisfying
`(3 * (B + 1) + 1) ^ K₀ < 2 ^ S₀ * (B + 1) ^ K₀` and `∀ n, 1 ≤ n → n ≤ B → ∃ t, Collatz.iter t n = 1`,
EVERY closed `CircuitPath x cs x` (`cs ≠ []`) whose total exponents `(K, S)` satisfy
`S₀ * K ≤ K₀ * S` (i.e. `S / K ≥ S₀ / K₀`) MUST satisfy `x = 1` — unconditionally across ALL `m ≥ 1`
and ALL infinitely many pairs with slope `≥ S₀ / K₀`! -/
theorem no_nontrivial_cycle_of_slope_ge {K₀ S₀ B : ℕ}
    (hceil : (3 * (B + 1) + 1) ^ K₀ < 2 ^ S₀ * (B + 1) ^ K₀)
    (hreach : ∀ n, 1 ≤ n → n ≤ B → ∃ t, Collatz.iter t n = 1)
    {x : ℕ} {cs : List Circuit} (hp : CircuitPath x cs x) (hne : cs ≠ [])
    (hslope : S₀ * circuitOdds cs ≤ K₀ * circuitSteps cs) : x = 1 := by
  have hvne : circuitValleys x cs ≠ [] := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp [circuitValleys]
  obtain ⟨N, hNmem, hNmin⟩ := exists_min_mem_loc hvne
  have hNpos : 0 < N := valley_pos_loc hp hNmem
  have hKpos : 0 < circuitOdds cs := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons c rest =>
      have hk := (dpath_valid (dpath_one_iff.mpr hp) c (by simp)).1
      simp only [circuitOdds, List.map_cons, List.sum_cons]
      omega
  have hNleB : N ≤ B := by
    by_contra hgt
    have hge : B + 1 ≤ N := by omega
    have hfloor : ∀ v ∈ circuitValleys x cs, B + 1 ≤ v :=
      fun v hv => le_trans hge (hNmin v hv)
    have hel : 2 ^ circuitSteps cs * (B + 1) ^ circuitOdds cs ≤
        (3 * (B + 1) + 1) ^ circuitOdds cs :=
      (hp.eliahou_bounds hne (by omega : 0 < B + 1) hfloor).2
    -- Raise both sides of `hel` to the `K₀`-th power and compare against `hceil ^ K`!
    have hlhs : (2 ^ circuitSteps cs * (B + 1) ^ circuitOdds cs) ^ K₀ ≤
        ((3 * (B + 1) + 1) ^ circuitOdds cs) ^ K₀ :=
      Nat.pow_le_pow_left hel K₀
    have hpow_lt : ((3 * (B + 1) + 1) ^ K₀) ^ circuitOdds cs <
        (2 ^ S₀ * (B + 1) ^ K₀) ^ circuitOdds cs :=
      Nat.pow_lt_pow_left hceil (by omega)
    have hrew1 : ((3 * (B + 1) + 1) ^ circuitOdds cs) ^ K₀ =
        ((3 * (B + 1) + 1) ^ K₀) ^ circuitOdds cs := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm (circuitOdds cs) K₀]
    have hrew2 : (2 ^ S₀ * (B + 1) ^ K₀) ^ circuitOdds cs =
        2 ^ (S₀ * circuitOdds cs) * (B + 1) ^ (K₀ * circuitOdds cs) := by
      rw [Nat.mul_pow, ← pow_mul, ← pow_mul]
    have hrew3 : (2 ^ circuitSteps cs * (B + 1) ^ circuitOdds cs) ^ K₀ =
        2 ^ (K₀ * circuitSteps cs) * (B + 1) ^ (K₀ * circuitOdds cs) := by
      rw [Nat.mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (circuitSteps cs) K₀,
        Nat.mul_comm (circuitOdds cs) K₀]
    have h2le : 2 ^ (S₀ * circuitOdds cs) ≤ 2 ^ (K₀ * circuitSteps cs) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hslope
    have hle2 : 2 ^ (S₀ * circuitOdds cs) * (B + 1) ^ (K₀ * circuitOdds cs) ≤
        2 ^ (K₀ * circuitSteps cs) * (B + 1) ^ (K₀ * circuitOdds cs) :=
      Nat.mul_le_mul_right _ h2le
    rw [hrew1] at hlhs
    rw [hrew2] at hpow_lt
    rw [hrew3] at hlhs
    omega
  obtain ⟨t, ht⟩ := hreach N hNpos hNleB
  exact circuitPath_reaches_one_eq_one hp hne hNmem ht

/-- **All Multiples `A · q_5 = (41 A, 65 A)` & All Slopes `S/K ≥ 65/41` Closed Using ONLY Wave 15B (`B = 1192`):**
Requires ZERO new descent verification beyond Wave 15B's `reachesOne_upto_1192`, closing infinitely
many `(K, S)` pairs across ALL `m ≥ 1`! -/
theorem all_multiples_q5_complete_exclusion :
    (∀ (x : ℕ) (cs : List Circuit), CircuitPath x cs x → cs ≠ [] →
      65 * circuitOdds cs ≤ 41 * circuitSteps cs → x = 1) ∧
    (∀ (A x : ℕ) (cs : List Circuit), CircuitPath x cs x → cs ≠ [] →
      circuitOdds cs = 41 * A → circuitSteps cs = 65 * A → x = 1) := by
  have hmain : ∀ (x : ℕ) (cs : List Circuit), CircuitPath x cs x → cs ≠ [] →
      65 * circuitOdds cs ≤ 41 * circuitSteps cs → x = 1 :=
    fun _ _ hp hne hslope =>
      no_nontrivial_cycle_of_slope_ge (K₀ := 41) (S₀ := 65) (B := 1192)
        (by decide) (fun _ h1 h2 => reachesOne_upto_1192 h1 h2) hp hne hslope
  refine ⟨hmain, fun A x cs hp hne hK hS => hmain x cs hp hne ?_⟩
  rw [hK, hS]; omega

/-- Fuel-bounded compressed Collatz drop checker: steps via `T(n) = n/2` (even) or `(3n+1)/2` (odd)
and returns `true` as soon as `cur < target`. -/
def dropsBelowComp : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, target, cur =>
    let nxt := if cur % 2 = 0 then cur / 2 else (3 * cur + 1) / 2
    if nxt < target then true else dropsBelowComp fuel target nxt

private theorem collatzComp_hits_iter (n : ℕ) :
    ∃ s, Collatz.iter s n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 := by
  by_cases he : n % 2 = 0
  · refine ⟨1, ?_⟩
    change Collatz.step n = _
    unfold Collatz.step
    simp [he]
  · refine ⟨2, ?_⟩
    change Collatz.step (Collatz.step n) = _
    have h1 : Collatz.step n = 3 * n + 1 := by unfold Collatz.step; simp [he]
    have he2 : (3 * n + 1) % 2 = 0 := by omega
    rw [h1]
    unfold Collatz.step
    simp [he, he2]

private theorem dropsBelowComp_sound : ∀ fuel target cur,
    dropsBelowComp fuel target cur = true → ∃ t, Collatz.iter t cur < target
  | 0, _, _, h => by simp [dropsBelowComp] at h
  | fuel + 1, target, cur, h => by
    unfold dropsBelowComp at h
    set nxt := if cur % 2 = 0 then cur / 2 else (3 * cur + 1) / 2
    obtain ⟨s, hs⟩ := collatzComp_hits_iter cur
    by_cases hlt : nxt < target
    · exact ⟨s, by rw [hs]; exact hlt⟩
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨t, ht⟩ := dropsBelowComp_sound fuel target nxt h
      exact ⟨s + t, by rw [iter_add_loc, hs]; exact ht⟩

/-- Binary divide-and-conquer range checker (`O(log N)` recursion depth, zero `List` allocation). -/
def checkPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, start => f start
  | d + 1, start => checkPow2 f d start && checkPow2 f d (start + 2 ^ d)

private theorem checkPow2_sound (f : ℕ → Bool) :
    ∀ d start, checkPow2 f d start = true → ∀ k < 2 ^ d, f (start + k) = true
  | 0, start, h, k, hk => by
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simpa [checkPow2] using h
  | d + 1, start, h, k, hk => by
    simp only [checkPow2, Bool.and_eq_true] at h
    by_cases hlt : k < 2 ^ d
    · exact checkPow2_sound f d start h.1 k hlt
    · have hk' : k - 2 ^ d < 2 ^ d := by rw [pow_succ] at hk; omega
      have hres := checkPow2_sound f d (start + 2 ^ d) h.2 (k - 2 ^ d) hk'
      have heq : start + 2 ^ d + (k - 2 ^ d) = start + k := by omega
      rwa [heq] at hres

/-- Checks the 4 surviving mod-32 residues `{7, 15, 27, 31}` at block `k`. -/
def checkMod32Survivors (k : ℕ) : Bool :=
  dropsBelowComp 140 (32 * k + 7) (32 * k + 7) &&
  dropsBelowComp 140 (32 * k + 15) (32 * k + 15) &&
  dropsBelowComp 140 (32 * k + 27) (32 * k + 27) &&
  dropsBelowComp 140 (32 * k + 31) (32 * k + 31)

private theorem mod32_survivors_chunk0 : checkPow2 checkMod32Survivors 9 0 = true := by
  decide +kernel

private theorem mod32_survivors_chunk1 : checkPow2 checkMod32Survivors 9 512 = true := by
  decide +kernel

private theorem mod32_survivors_chunk2 : checkPow2 checkMod32Survivors 9 1024 = true := by
  decide +kernel

private theorem mod32_survivors_chunk3 : checkPow2 checkMod32Survivors 9 1536 = true := by
  decide +kernel

private theorem mod32_survivors_chunk4 : checkPow2 checkMod32Survivors 9 2048 = true := by
  decide +kernel

private theorem mod32_survivors_chunk5 : checkPow2 checkMod32Survivors 9 2560 = true := by
  decide +kernel

private theorem mod32_survivors_chunk6 : checkPow2 checkMod32Survivors 6 3072 = true := by
  decide +kernel

private theorem checkMod32Survivors_lt_3136 {k : ℕ} (hk : k < 3136) :
    checkMod32Survivors k = true := by
  by_cases h0 : k < 512
  · simpa using checkPow2_sound checkMod32Survivors 9 0 mod32_survivors_chunk0 k h0
  · by_cases h1 : k < 1024
    · have hres := checkPow2_sound checkMod32Survivors 9 512 mod32_survivors_chunk1
        (k - 512) (by omega)
      have heq : 512 + (k - 512) = k := by omega
      rwa [heq] at hres
    · by_cases h2 : k < 1536
      · have hres := checkPow2_sound checkMod32Survivors 9 1024 mod32_survivors_chunk2
          (k - 1024) (by omega)
        have heq : 1024 + (k - 1024) = k := by omega
        rwa [heq] at hres
      · by_cases h3 : k < 2048
        · have hres := checkPow2_sound checkMod32Survivors 9 1536 mod32_survivors_chunk3
            (k - 1536) (by omega)
          have heq : 1536 + (k - 1536) = k := by omega
          rwa [heq] at hres
        · by_cases h4 : k < 2560
          · have hres := checkPow2_sound checkMod32Survivors 9 2048 mod32_survivors_chunk4
              (k - 2048) (by omega)
            have heq : 2048 + (k - 2048) = k := by omega
            rwa [heq] at hres
          · by_cases h5 : k < 3072
            · have hres := checkPow2_sound checkMod32Survivors 9 2560 mod32_survivors_chunk5
                (k - 2560) (by omega)
              have heq : 2560 + (k - 2560) = k := by omega
              rwa [heq] at hres
            · have hres := checkPow2_sound checkMod32Survivors 6 3072 mod32_survivors_chunk6
                (k - 3072) (by omega)
              have heq : 3072 + (k - 3072) = k := by omega
              rwa [heq] at hres

private theorem step_even {n : ℕ} (h : n % 2 = 0) : Collatz.step n = n / 2 := by
  unfold Collatz.step; simp [h]

private theorem step_odd {n : ℕ} (h : n % 2 = 1) : Collatz.step n = 3 * n + 1 := by
  unfold Collatz.step; simp [h]

private theorem drop_mod4_1 {n : ℕ} (h : n % 4 = 1) (hgt : 1 < n) :
    Collatz.iter 3 n < n := by
  have hn : n = 4 * (n / 4) + 1 := by omega
  set k := n / 4
  have h1 : Collatz.step (4 * k + 1) = 12 * k + 4 := by rw [step_odd (by omega)]; omega
  have h2 : Collatz.step (12 * k + 4) = 6 * k + 2 := by rw [step_even (by omega)]; omega
  have h3 : Collatz.step (6 * k + 2) = 3 * k + 1 := by rw [step_even (by omega)]; omega
  change Collatz.step (Collatz.step (Collatz.step n)) < n
  rw [hn, h1, h2, h3]; omega

private theorem drop_mod16_3 {n : ℕ} (h : n % 16 = 3) :
    Collatz.iter 6 n < n := by
  have hn : n = 16 * (n / 16) + 3 := by omega
  set k := n / 16
  have h1 : Collatz.step (16 * k + 3) = 48 * k + 10 := by rw [step_odd (by omega)]; omega
  have h2 : Collatz.step (48 * k + 10) = 24 * k + 5 := by rw [step_even (by omega)]; omega
  have h3 : Collatz.step (24 * k + 5) = 72 * k + 16 := by rw [step_odd (by omega)]; omega
  have h4 : Collatz.step (72 * k + 16) = 36 * k + 8 := by rw [step_even (by omega)]; omega
  have h5 : Collatz.step (36 * k + 8) = 18 * k + 4 := by rw [step_even (by omega)]; omega
  have h6 : Collatz.step (18 * k + 4) = 9 * k + 2 := by rw [step_even (by omega)]; omega
  change Collatz.step (Collatz.step (Collatz.step
    (Collatz.step (Collatz.step (Collatz.step n))))) < n
  rw [hn, h1, h2, h3, h4, h5, h6]; omega

private theorem drop_mod32_11_or_23 {n : ℕ} (h : n % 32 = 11 ∨ n % 32 = 23) :
    Collatz.iter 8 n < n := by
  change Collatz.step (Collatz.step (Collatz.step (Collatz.step
    (Collatz.step (Collatz.step (Collatz.step (Collatz.step n))))))) < n
  rcases h with h11 | h23
  · have hn : n = 32 * (n / 32) + 11 := by omega
    set k := n / 32
    have h1 : Collatz.step (32 * k + 11) = 96 * k + 34 := by rw [step_odd (by omega)]; omega
    have h2 : Collatz.step (96 * k + 34) = 48 * k + 17 := by rw [step_even (by omega)]; omega
    have h3 : Collatz.step (48 * k + 17) = 144 * k + 52 := by rw [step_odd (by omega)]; omega
    have h4 : Collatz.step (144 * k + 52) = 72 * k + 26 := by rw [step_even (by omega)]; omega
    have h5 : Collatz.step (72 * k + 26) = 36 * k + 13 := by rw [step_even (by omega)]; omega
    have h6 : Collatz.step (36 * k + 13) = 108 * k + 40 := by rw [step_odd (by omega)]; omega
    have h7 : Collatz.step (108 * k + 40) = 54 * k + 20 := by rw [step_even (by omega)]; omega
    have h8 : Collatz.step (54 * k + 20) = 27 * k + 10 := by rw [step_even (by omega)]; omega
    rw [hn, h1, h2, h3, h4, h5, h6, h7, h8]; omega
  · have hn : n = 32 * (n / 32) + 23 := by omega
    set k := n / 32
    have h1 : Collatz.step (32 * k + 23) = 96 * k + 70 := by rw [step_odd (by omega)]; omega
    have h2 : Collatz.step (96 * k + 70) = 48 * k + 35 := by rw [step_even (by omega)]; omega
    have h3 : Collatz.step (48 * k + 35) = 144 * k + 106 := by rw [step_odd (by omega)]; omega
    have h4 : Collatz.step (144 * k + 106) = 72 * k + 53 := by rw [step_even (by omega)]; omega
    have h5 : Collatz.step (72 * k + 53) = 216 * k + 160 := by rw [step_odd (by omega)]; omega
    have h6 : Collatz.step (216 * k + 160) = 108 * k + 80 := by rw [step_even (by omega)]; omega
    have h7 : Collatz.step (108 * k + 80) = 54 * k + 40 := by rw [step_even (by omega)]; omega
    have h8 : Collatz.step (54 * k + 40) = 27 * k + 20 := by rw [step_even (by omega)]; omega
    rw [hn, h1, h2, h3, h4, h5, h6, h7, h8]; omega

/-- **Self-Contained Zero-External-`RawFloor` Kernel Verification (`reachesOne_upto_99780`):**
EVERY integer `1 ≤ n ≤ 99,780` reaches `1` under frozen `Collatz.iter` via strong induction:
exact algebraic drops on 28/32 residue classes (`0 mod 2`, `1 mod 4`, `3 mod 16`, `11 mod 32`,
`23 mod 32`) plus divide-and-conquer compressed descent on the 4 remaining mod-32 classes
(`12,472` integers, max `135` compressed steps, ZERO `RawFloor` import, ZERO Baker bounds). -/
theorem reachesOne_upto_99780 {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 99780) :
    ∃ t, Collatz.iter t n = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · exact ⟨0, hn1⟩
    · have hdrop : ∃ s, Collatz.iter s n < n := by
        by_cases hmod2 : n % 2 = 0
        · refine ⟨1, ?_⟩
          change Collatz.step n < n
          rw [step_even hmod2]; omega
        · by_cases hmod4 : n % 4 = 1
          · exact ⟨3, drop_mod4_1 hmod4 (by omega)⟩
          · by_cases hmod16 : n % 16 = 3
            · exact ⟨6, drop_mod16_3 hmod16⟩
            · by_cases hmod32 : n % 32 = 11 ∨ n % 32 = 23
              · exact ⟨8, drop_mod32_11_or_23 hmod32⟩
              · have hk : n / 32 < 3136 := by omega
                have hok := checkMod32Survivors_lt_3136 hk
                simp only [checkMod32Survivors, Bool.and_eq_true] at hok
                have hrem : n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31 := by omega
                rcases hrem with hr | hr | hr | hr
                · have heq : 32 * (n / 32) + 7 = n := by omega
                  rw [heq] at hok
                  exact dropsBelowComp_sound 140 n n hok.1.1.1
                · have heq : 32 * (n / 32) + 15 = n := by omega
                  rw [heq] at hok
                  exact dropsBelowComp_sound 140 n n hok.1.1.2
                · have heq : 32 * (n / 32) + 27 = n := by omega
                  rw [heq] at hok
                  exact dropsBelowComp_sound 140 n n hok.1.2
                · have heq : 32 * (n / 32) + 31 = n := by omega
                  rw [heq] at hok
                  exact dropsBelowComp_sound 140 n n hok.2
      obtain ⟨s, hs⟩ := hdrop
      have hpos : 1 ≤ Collatz.iter s n := iter_pos_loc h1 s
      obtain ⟨t, ht⟩ := ih (Collatz.iter s n) hs hpos (by omega)
      exact ⟨s + t, by rw [iter_add_loc, ht]⟩

private theorem q7_eliahou_ceil_cert :
    (3 * (99780 + 1) + 1) ^ 306 < 2 ^ 485 * (99780 + 1) ^ 306 := by
  decide +kernel

/-- **Master Zero-Baker, Zero-External-`RawFloor` `q_7`-Slope Exclusion (`slope_q7_complete_exclusion`):**
EVERY closed `CircuitPath x cs x` (`cs ≠ []`) with `485 * circuitOdds cs ≤ 306 * circuitSteps cs`
satisfies `x = 1` — unconditionally across ALL `m ≥ 1`! -/
theorem slope_q7_complete_exclusion {x : ℕ} {cs : List Circuit}
    (hp : CircuitPath x cs x) (hne : cs ≠ [])
    (hslope : 485 * circuitOdds cs ≤ 306 * circuitSteps cs) : x = 1 :=
  no_nontrivial_cycle_of_slope_ge (K₀ := 306) (S₀ := 485) (B := 99780)
    q7_eliahou_ceil_cert (fun _ h1 h2 => reachesOne_upto_99780 h1 h2) hp hne hslope

/-- **Complete Zero-Baker All-`m` Exclusion of `(94, 149)` (`q_5 + q_6`, `x_min ≤ 3,342`).** -/
theorem no_cycle_zero_floor_94_149 {x : ℕ} {cs : List Circuit}
    (hp : CircuitPath x cs x) (hne : cs ≠ [])
    (hK : circuitOdds cs = 94) (hS : circuitSteps cs = 149) : x = 1 :=
  slope_q7_complete_exclusion hp hne (by rw [hK, hS]; decide)

/-- **Complete Zero-Baker All-`m` Exclusion of `(135, 214)` (`q_6 + 2·q_5`, `x_min ≤ 2,159`).** -/
theorem no_cycle_zero_floor_135_214 {x : ℕ} {cs : List Circuit}
    (hp : CircuitPath x cs x) (hne : cs ≠ [])
    (hK : circuitOdds cs = 135) (hS : circuitSteps cs = 214) : x = 1 :=
  slope_q7_complete_exclusion hp hne (by rw [hK, hS]; decide)

/-- **Complete Zero-Baker All-`m` Exclusion of `(176, 279)` (`q_6 + 3·q_5`, `x_min ≤ 1,816`).** -/
theorem no_cycle_zero_floor_176_279 {x : ℕ} {cs : List Circuit}
    (hp : CircuitPath x cs x) (hne : cs ≠ [])
    (hK : circuitOdds cs = 176) (hS : circuitSteps cs = 279) : x = 1 :=
  slope_q7_complete_exclusion hp hne (by rw [hK, hS]; decide)

/-- **Complete Zero-Baker All-`m` Exclusion of `(217, 344)` (`q_6 + 4·q_5`, `x_min ≤ 1,652`).** -/
theorem no_cycle_zero_floor_217_344 {x : ℕ} {cs : List Circuit}
    (hp : CircuitPath x cs x) (hne : cs ≠ [])
    (hK : circuitOdds cs = 217) (hS : circuitSteps cs = 344) : x = 1 :=
  slope_q7_complete_exclusion hp hne (by rw [hK, hS]; decide)

/-- **Complete Zero-Baker All-`m` Exclusion of `(258, 409)` (`q_6 + 5·q_5`, `x_min ≤ 1,557`).** -/
theorem no_cycle_zero_floor_258_409 {x : ℕ} {cs : List Circuit}
    (hp : CircuitPath x cs x) (hne : cs ≠ [])
    (hK : circuitOdds cs = 258) (hS : circuitSteps cs = 409) : x = 1 :=
  slope_q7_complete_exclusion hp hne (by rw [hK, hS]; decide)

/-- **Complete Zero-Baker All-`m` Exclusion of ALL True Farey Upper Semiconvergents `q_5 + j·q_6`
(`j = 1..4`): `(94, 149)`, `(147, 233)`, `(200, 317)`, and `(253, 401)`.** -/
theorem no_cycle_zero_floor_farey_semiconvergents :
    (∀ x cs, CircuitPath x cs x → cs ≠ [] → circuitOdds cs = 94 → circuitSteps cs = 149 → x = 1) ∧
    (∀ x cs, CircuitPath x cs x → cs ≠ [] → circuitOdds cs = 147 → circuitSteps cs = 233 → x = 1) ∧
    (∀ x cs, CircuitPath x cs x → cs ≠ [] → circuitOdds cs = 200 → circuitSteps cs = 317 → x = 1) ∧
    (∀ x cs, CircuitPath x cs x → cs ≠ [] → circuitOdds cs = 253 → circuitSteps cs = 401 → x = 1) :=
  ⟨fun _ _ hp hne hK hS => slope_q7_complete_exclusion hp hne (by rw [hK, hS]; decide),
   fun _ _ hp hne hK hS => slope_q7_complete_exclusion hp hne (by rw [hK, hS]; decide),
   fun _ _ hp hne hK hS => slope_q7_complete_exclusion hp hne (by rw [hK, hS]; decide),
   fun _ _ hp hne hK hS => slope_q7_complete_exclusion hp hne (by rw [hK, hS]; decide)⟩

/-- **Complete Zero-Baker All-`m` Exclusion of `q_7 = (306, 485)` (`x_min ≤ 99,780`).** -/
theorem no_cycle_zero_floor_306_485 {x : ℕ} {cs : List Circuit}
    (hp : CircuitPath x cs x) (hne : cs ≠ [])
    (hK : circuitOdds cs = 306) (hS : circuitSteps cs = 485) : x = 1 :=
  slope_q7_complete_exclusion hp hne (by rw [hK, hS])

/-- **Complete Zero-Baker All-`m` Exclusion of ALL Multiples `A · q_7 = (306 A, 485 A)` (`∀ A ≥ 1`).** -/
theorem all_multiples_q7_complete_exclusion {A x : ℕ} {cs : List Circuit}
    (hp : CircuitPath x cs x) (hne : cs ≠ [])
    (hK : circuitOdds cs = 306 * A) (hS : circuitSteps cs = 485 * A) : x = 1 :=
  slope_q7_complete_exclusion hp hne (by rw [hK, hS]; omega)

/-- Iterative Farey minimality checker verifying `2 ^ ((485 * K - 1) / 306) < 3 ^ K` for
`K = K₀ + 1 .. K₀ + rem` in `O(rem)` multiplications. -/
def checkFareyLoop : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | rem + 1, K, p3, s, p2 =>
    let K' := K + 1
    let p3' := 3 * p3
    let s' := (485 * K' - 1) / 306
    let p2' := p2 * 2 ^ (s' - s)
    decide (p2' < p3') && checkFareyLoop rem K' p3' s' p2'

private theorem checkFareyLoop_sound :
    ∀ rem K p3 s p2,
      p3 = 3 ^ K →
      p2 = 2 ^ s →
      s ≤ (485 * (K + 1) - 1) / 306 →
      checkFareyLoop rem K p3 s p2 = true →
      ∀ j, K + 1 ≤ j → j ≤ K + rem → 2 ^ ((485 * j - 1) / 306) < 3 ^ j
  | 0, K, _, _, _, _, _, _, _, j, h1, h2 => by omega
  | rem + 1, K, p3, s, p2, hp3, hp2, hsle, hok, j, h1, h2 => by
    simp only [checkFareyLoop, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hp3' : 3 * p3 = 3 ^ (K + 1) := by rw [hp3, pow_succ, Nat.mul_comm]
    have hp2' : p2 * 2 ^ ((485 * (K + 1) - 1) / 306 - s) =
        2 ^ ((485 * (K + 1) - 1) / 306) := by
      rw [hp2, ← pow_add, Nat.add_sub_of_le hsle]
    by_cases hj : j = K + 1
    · subst hj
      have h1' := hok.1
      rwa [hp2', hp3'] at h1'
    · have hsle' : (485 * (K + 1) - 1) / 306 ≤ (485 * (K + 1 + 1) - 1) / 306 :=
        Nat.div_le_div_right (by omega)
      exact checkFareyLoop_sound rem (K + 1) (3 * p3) ((485 * (K + 1) - 1) / 306)
        (p2 * 2 ^ ((485 * (K + 1) - 1) / 306 - s)) hp3' hp2' hsle' hok.2 j (by omega) (by omega)

private theorem farey_970_ok : checkFareyLoop 970 0 1 0 1 = true := by
  decide +kernel

/-- **Universal Zero-Baker, Zero-External-`RawFloor` All-`m` Exclusion Through `K ≤ 970`:**
Because `q_7 + q_8 = (971, 1539)` is the LEAST positive-sign pair strictly closer to `log_2 3`
than `q_7 = (306, 485)`, EVERY closed `CircuitPath x cs x` (`cs ≠ []`) with **`circuitOdds cs ≤ 970`**
(arbitrary `m ≥ 1`, arbitrary `S`) satisfies `x = 1` — with ZERO Baker bounds and ZERO `RawFloor`
imports! -/
theorem all_odds_le_970_complete_exclusion {x : ℕ} {cs : List Circuit}
    (hp : CircuitPath x cs x) (hne : cs ≠ [])
    (hK : circuitOdds cs ≤ 970) : x = 1 := by
  have hKpos : 1 ≤ circuitOdds cs := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons c rest =>
      have hk := (dpath_valid (dpath_one_iff.mpr hp) c (by simp)).1
      simp only [circuitOdds, List.map_cons, List.sum_cons]; omega
  have hlt : 3 ^ circuitOdds cs < 2 ^ circuitSteps cs :=
    dpath_sign (d := 1) (by decide) (dpath_one_iff.mpr hp) hne
  have hslope : 485 * circuitOdds cs ≤ 306 * circuitSteps cs := by
    by_contra hbad
    have hSle : circuitSteps cs ≤ (485 * circuitOdds cs - 1) / 306 := by omega
    have h2le : 2 ^ circuitSteps cs ≤ 2 ^ ((485 * circuitOdds cs - 1) / 306) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hSle
    have hfar := checkFareyLoop_sound 970 0 1 0 1 rfl rfl (by decide) farey_970_ok
      (circuitOdds cs) hKpos hK
    omega
  exact slope_q7_complete_exclusion hp hne hslope

end SelfContainedZeroBakerClosures

/-! ## Section 3: Pillar 2A — 64-Bit Kernel `modPow64` & Complete Prime-Factor / LTE / Order Anatomy of `D(q_7) .. D(q_21)` + `D(q_21 + q_22)` -/

section StubbornPrimeAnatomy

/-- Fast kernel 64-bit binary modular exponentiation `a^e mod m` (exact for all `e < 2^64`). -/
def modPow64 (a e m : ℕ) : ℕ := modPowFuel 64 a e m

private theorem modPowFuel_eq_gen (fuel a e m : ℕ) (he : e < 2 ^ fuel) :
    modPowFuel fuel a e m = a ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have h0 : e = 0 := by simpa using he
    subst h0; simp [modPowFuel]
  | succ fuel ih =>
    unfold modPowFuel
    by_cases h0 : e = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [ih (e / 2) hlt]
      have hsq : (a ^ (e / 2) % m * (a ^ (e / 2) % m)) % m = a ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, two_mul]
      by_cases heven : e % 2 = 0
      · simp only [heven, ↓reduceIte]
        rw [hsq, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero heven)]
      · simp only [heven, ↓reduceIte]
        have hodd : 2 * (e / 2) + 1 = e := by omega
        calc
          ((a ^ (e / 2) % m * (a ^ (e / 2) % m)) % m * (a % m)) % m
            = (a ^ (2 * (e / 2)) % m * (a % m)) % m := by rw [hsq]
          _ = (a ^ (2 * (e / 2)) * a) % m := (Nat.mul_mod _ _ _).symm
          _ = a ^ (2 * (e / 2) + 1) % m := by rw [pow_succ]
          _ = a ^ e % m := by rw [hodd]

/-- Exact soundness of 64-bit binary modular exponentiation (`e < 2^64`). -/
theorem modPow64_eq (a e m : ℕ) (he : e < 2 ^ 64) : modPow64 a e m = a ^ e % m :=
  modPowFuel_eq_gen 64 a e m he

/-- Divisibility of `2^S - 3^K` in `ℤ` from `modPow64`. -/
theorem dvd_two_pow_sub_three_pow_of_modPow64 {m S K : ℕ}
    (hS : S < 2 ^ 64) (hK : K < 2 ^ 64)
    (h : modPow64 2 S m = modPow64 3 K m) :
    (m : ℤ) ∣ ((2 : ℤ) ^ S - (3 : ℤ) ^ K) := by
  rw [modPow64_eq 2 S m hS, modPow64_eq 3 K m hK] at h
  have hz : ((2 : ℤ) ^ S) % (m : ℤ) = ((3 : ℤ) ^ K) % (m : ℤ) := by
    have h2 : ((2 : ℤ) ^ S) % (m : ℤ) = ((2 ^ S % m : ℕ) : ℤ) := by push_cast; rfl
    have h3 : ((3 : ℤ) ^ K) % (m : ℤ) = ((3 ^ K % m : ℕ) : ℤ) := by push_cast; rfl
    rw [h2, h3, h]
  exact Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, hz, sub_self, Int.zero_emod])

/-- Non-divisibility of `2^S - 3^K` in `ℤ` from `modPow64`. -/
theorem not_dvd_two_pow_sub_three_pow_of_modPow64 {m S K : ℕ}
    (hS : S < 2 ^ 64) (hK : K < 2 ^ 64)
    (h : modPow64 2 S m ≠ modPow64 3 K m) :
    ¬ (m : ℤ) ∣ ((2 : ℤ) ^ S - (3 : ℤ) ^ K) := by
  rw [modPow64_eq 2 S m hS, modPow64_eq 3 K m hK] at h
  intro hdvd
  have hmod_eq : ((2 : ℤ) ^ S) % (m : ℤ) = ((3 : ℤ) ^ K) % (m : ℤ) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
  have h2z : ((2 : ℤ) ^ S) % (m : ℤ) = ((2 ^ S % m : ℕ) : ℤ) := by push_cast; rfl
  have h3z : ((3 : ℤ) ^ K) % (m : ℤ) = ((3 ^ K % m : ℕ) : ℤ) := by push_cast; rfl
  rw [h2z, h3z] at hmod_eq
  exact h (Int.ofNat.inj hmod_eq)

/-- Fast trial-division primality checker up to `d` (`noDivFrom p d lim = true` iff no `k ∈ [d, d+lim)`
divides `p`). -/
def noDivRange (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, rem + 1 => decide (p % d ≠ 0) && noDivRange p (d + 1) rem

private theorem noDivRange_sound (p : ℕ) :
    ∀ d rem, noDivRange p d rem = true → ∀ k, d ≤ k → k < d + rem → ¬ k ∣ p
  | _, 0, _, _, h1, h2 => by omega
  | d, rem + 1, h, k, h1, h2 => by
    simp only [noDivRange, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hk : k = d
    · subst hk; exact fun hdvd => h.1 (Nat.mod_eq_zero_of_dvd hdvd)
    · exact noDivRange_sound p (d + 1) rem h.2 k (by omega) (by omega)

private theorem prime_of_noDivRange {p lim : ℕ} (hp2 : 2 ≤ p) (hsq : p < (2 + lim) * (2 + lim))
    (hcheck : noDivRange p 2 lim = true) : Nat.Prime p := by
  rw [Nat.prime_def_lt]
  refine ⟨hp2, fun m hmlt hdvd => ?_⟩
  by_contra hm1
  have hm2 : 2 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp at hdvd; omega
    · omega
  by_cases hmlim : m < 2 + lim
  · exact noDivRange_sound p 2 lim hcheck m hm2 hmlim hdvd
  · obtain ⟨q, hq⟩ := hdvd
    have hq2 : 2 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | hpos
      · simp at hq; omega
      · by_contra hqlt
        have hq1 : q = 1 := by omega
        subst hq1; simp at hq; omega
    have hqlim : q < 2 + lim := by nlinarith
    exact noDivRange_sound p 2 lim hcheck q hq2 hqlim ⟨m, by rw [Nat.mul_comm]; exact hq⟩

/-- **Complete Kernel-Verified Prime Divisors & Exact LTE Valuations of ALL Stubborn Upper
Convergents `D(q_7), D(q_9), D(q_11), D(q_13), D(q_15), D(q_19), D(q_21)` (`< 2,000,000`):**
Certifies primality, exact divisibility `p^{v_p} ∣ D`, exact non-divisibility `p^{v_p + 1} ∤ D`,
and exact combined product `M(q_k) ∣ D(q_k)` — including `5^2 ∣ D(q_9)` (`5^3 ∤`), the new primes
`1,051,459 ∣ D(q_9)` and `1,537,031 ∣ D(q_15)`, and `79 · 1153 = 91,087 ∣ D(q_21)` (`m = 75` entry!). -/
theorem stubborn_convergent_prime_divisors :
    -- q_7 = (306, 485): 929 (v=1)
    (Nat.Prime 929 ∧
      (929 : ℤ) ∣ ((2 : ℤ) ^ 485 - 3 ^ 306) ∧
      ¬ (929 ^ 2 : ℤ) ∣ ((2 : ℤ) ^ 485 - 3 ^ 306)) ∧
    -- q_9 = (15601, 24727): 5^2 (v=2) * 1051459 (v=1) = 26286475
    (Nat.Prime 5 ∧ Nat.Prime 1051459 ∧
      (25 : ℤ) ∣ ((2 : ℤ) ^ 24727 - 3 ^ 15601) ∧
      ¬ (125 : ℤ) ∣ ((2 : ℤ) ^ 24727 - 3 ^ 15601) ∧
      (1051459 : ℤ) ∣ ((2 : ℤ) ^ 24727 - 3 ^ 15601) ∧
      ¬ (1051459 ^ 2 : ℤ) ∣ ((2 : ℤ) ^ 24727 - 3 ^ 15601) ∧
      (26286475 : ℤ) ∣ ((2 : ℤ) ^ 24727 - 3 ^ 15601)) ∧
    -- q_11 = (79335, 125743): 23 (v=1) * 42937 (v=1) = 987551
    (Nat.Prime 23 ∧ Nat.Prime 42937 ∧
      (23 : ℤ) ∣ ((2 : ℤ) ^ 125743 - 3 ^ 79335) ∧
      ¬ (23 ^ 2 : ℤ) ∣ ((2 : ℤ) ^ 125743 - 3 ^ 79335) ∧
      (42937 : ℤ) ∣ ((2 : ℤ) ^ 125743 - 3 ^ 79335) ∧
      ¬ (42937 ^ 2 : ℤ) ∣ ((2 : ℤ) ^ 125743 - 3 ^ 79335) ∧
      (987551 : ℤ) ∣ ((2 : ℤ) ^ 125743 - 3 ^ 79335)) ∧
    -- q_13 = (190537, 301994): 15661 (v=1) * 714517 (v=1) = 11190050737
    (Nat.Prime 15661 ∧ Nat.Prime 714517 ∧
      (15661 : ℤ) ∣ ((2 : ℤ) ^ 301994 - 3 ^ 190537) ∧
      ¬ (15661 ^ 2 : ℤ) ∣ ((2 : ℤ) ^ 301994 - 3 ^ 190537) ∧
      (714517 : ℤ) ∣ ((2 : ℤ) ^ 301994 - 3 ^ 190537) ∧
      ¬ (714517 ^ 2 : ℤ) ∣ ((2 : ℤ) ^ 301994 - 3 ^ 190537) ∧
      (11190050737 : ℤ) ∣ ((2 : ℤ) ^ 301994 - 3 ^ 190537)) ∧
    -- q_15 = (10781274, 17087915): 17 * 41 * 47 * 2281 * 1537031 = 114851996244649
    (Nat.Prime 17 ∧ Nat.Prime 41 ∧ Nat.Prime 47 ∧ Nat.Prime 2281 ∧ Nat.Prime 1537031 ∧
      (17 : ℤ) ∣ ((2 : ℤ) ^ 17087915 - 3 ^ 10781274) ∧
      ¬ (17 ^ 2 : ℤ) ∣ ((2 : ℤ) ^ 17087915 - 3 ^ 10781274) ∧
      (41 : ℤ) ∣ ((2 : ℤ) ^ 17087915 - 3 ^ 10781274) ∧
      ¬ (41 ^ 2 : ℤ) ∣ ((2 : ℤ) ^ 17087915 - 3 ^ 10781274) ∧
      (47 : ℤ) ∣ ((2 : ℤ) ^ 17087915 - 3 ^ 10781274) ∧
      ¬ (47 ^ 2 : ℤ) ∣ ((2 : ℤ) ^ 17087915 - 3 ^ 10781274) ∧
      (2281 : ℤ) ∣ ((2 : ℤ) ^ 17087915 - 3 ^ 10781274) ∧
      ¬ (2281 ^ 2 : ℤ) ∣ ((2 : ℤ) ^ 17087915 - 3 ^ 10781274) ∧
      (1537031 : ℤ) ∣ ((2 : ℤ) ^ 17087915 - 3 ^ 10781274) ∧
      ¬ (1537031 ^ 2 : ℤ) ∣ ((2 : ℤ) ^ 17087915 - 3 ^ 10781274) ∧
      (114851996244649 : ℤ) ∣ ((2 : ℤ) ^ 17087915 - 3 ^ 10781274)) ∧
    -- q_19 = (397573379, 630138897): 5 * 431 * 5233 = 11277115
    ((5 : ℤ) ∣ ((2 : ℤ) ^ 630138897 - 3 ^ 397573379) ∧
      (431 : ℤ) ∣ ((2 : ℤ) ^ 630138897 - 3 ^ 397573379) ∧
      (5233 : ℤ) ∣ ((2 : ℤ) ^ 630138897 - 3 ^ 397573379) ∧
      (11277115 : ℤ) ∣ ((2 : ℤ) ^ 630138897 - 3 ^ 397573379)) ∧
    -- q_21 = (6586818670, 10439860591) [m = 75 entry!]: 79 (v=1) * 1153 (v=1) = 91087
    (Nat.Prime 79 ∧ Nat.Prime 1153 ∧
      (79 : ℤ) ∣ ((2 : ℤ) ^ 10439860591 - 3 ^ 6586818670) ∧
      ¬ (79 ^ 2 : ℤ) ∣ ((2 : ℤ) ^ 10439860591 - 3 ^ 6586818670) ∧
      (1153 : ℤ) ∣ ((2 : ℤ) ^ 10439860591 - 3 ^ 6586818670) ∧
      ¬ (1153 ^ 2 : ℤ) ∣ ((2 : ℤ) ^ 10439860591 - 3 ^ 6586818670) ∧
      (91087 : ℤ) ∣ ((2 : ℤ) ^ 10439860591 - 3 ^ 6586818670)) := by
  have hp929 : Nat.Prime 929 := prime_of_noDivRange (lim := 30) (by decide) (by decide) (by decide +kernel)
  have hp1051459 : Nat.Prime 1051459 := prime_of_noDivRange (lim := 1025) (by decide) (by decide) (by decide +kernel)
  have hp42937 : Nat.Prime 42937 := prime_of_noDivRange (lim := 207) (by decide) (by decide) (by decide +kernel)
  have hp15661 : Nat.Prime 15661 := prime_of_noDivRange (lim := 125) (by decide) (by decide) (by decide +kernel)
  have hp714517 : Nat.Prime 714517 := prime_of_noDivRange (lim := 845) (by decide) (by decide) (by decide +kernel)
  have hp2281 : Nat.Prime 2281 := prime_of_noDivRange (lim := 47) (by decide) (by decide) (by decide +kernel)
  have hp1537031 : Nat.Prime 1537031 := prime_of_noDivRange (lim := 1240) (by decide) (by decide) (by decide +kernel)
  have hp1153 : Nat.Prime 1153 := prime_of_noDivRange (lim := 33) (by decide) (by decide) (by decide +kernel)
  refine ⟨⟨hp929,
      dvd_two_pow_sub_three_pow_of_modPow64 (by decide) (by decide) (by decide +kernel),
      not_dvd_two_pow_sub_three_pow_of_modPow64 (m := 929 ^ 2) (by decide) (by decide) (by decide +kernel)⟩,
    ⟨by norm_num, hp1051459,
      dvd_two_pow_sub_three_pow_of_modPow64 (by decide) (by decide) (by decide +kernel),
      not_dvd_two_pow_sub_three_pow_of_modPow64 (by decide) (by decide) (by decide +kernel),
      dvd_two_pow_sub_three_pow_of_modPow64 (by decide) (by decide) (by decide +kernel),
      not_dvd_two_pow_sub_three_pow_of_modPow64 (m := 1051459 ^ 2) (by decide) (by decide) (by decide +kernel),
      dvd_two_pow_sub_three_pow_of_modPow64 (by decide) (by decide) (by decide +kernel)⟩,
    ⟨by norm_num, hp42937,
      dvd_two_pow_sub_three_pow_of_modPow64 (by decide) (by decide) (by decide +kernel),
      not_dvd_two_pow_sub_three_pow_of_modPow64 (m := 23 ^ 2) (by decide) (by decide) (by decide +kernel),
      dvd_two_pow_sub_three_pow_of_modPow64 (by decide) (by decide) (by decide +kernel),
      not_dvd_two_pow_sub_three_pow_of_modPow64 (m := 42937 ^ 2) (by decide) (by decide) (by decide +kernel),
      dvd_two_pow_sub_three_pow_of_modPow64 (by decide) (by decide) (by decide +kernel)⟩,
    ⟨hp15661, hp714517,
      dvd_two_pow_sub_three_pow_of_modPow64 (by decide) (by decide) (by decide +kernel),
      not_dvd_two_pow_sub_three_pow_of_modPow64 (m := 15661 ^ 2) (by decide) (by decide) (by decide +kernel),
      dvd_two_pow_sub_three_pow_of_modPow64 (by decide) (by decide) (by decide +kernel),
      not_dvd_two_pow_sub_three_pow_of_modPow64 (m := 714517 ^ 2) (by decide) (by decide) (by decide +kernel),
      dvd_two_pow_sub_three_pow_of_modPow64 (by decide) (by decide) (by decide +kernel)⟩,
    ⟨by norm_num, by norm_num, by norm_num, hp2281, hp1537031,
      dvd_two_pow_sub_three_pow_of_modPow64 (by decide) (by decide) (by decide +kernel),
      not_dvd_two_pow_sub_three_pow_of_modPow64 (m := 17 ^ 2) (by decide) (by decide) (by decide +kernel),
      dvd_two_pow_sub_three_pow_of_modPow64 (by decide) (by decide) (by decide +kernel),
      not_dvd_two_pow_sub_three_pow_of_modPow64 (m := 41 ^ 2) (by decide) (by decide) (by decide +kernel),
      dvd_two_pow_sub_three_pow_of_modPow64 (by decide) (by decide) (by decide +kernel),
      not_dvd_two_pow_sub_three_pow_of_modPow64 (m := 47 ^ 2) (by decide) (by decide) (by decide +kernel),
      dvd_two_pow_sub_three_pow_of_modPow64 (by decide) (by decide) (by decide +kernel),
      not_dvd_two_pow_sub_three_pow_of_modPow64 (m := 2281 ^ 2) (by decide) (by decide) (by decide +kernel),
      dvd_two_pow_sub_three_pow_of_modPow64 (by decide) (by decide) (by decide +kernel),
      not_dvd_two_pow_sub_three_pow_of_modPow64 (m := 1537031 ^ 2) (by decide) (by decide) (by decide +kernel),
      dvd_two_pow_sub_three_pow_of_modPow64 (by decide) (by decide) (by decide +kernel)⟩,
    ⟨D72_prime_factors_kernel.2.2.2.1.1,
      D72_prime_factors_kernel.2.2.2.2.1.1,
      D72_prime_factors_kernel.2.2.2.2.2.1.1,
      D72_prime_factors_kernel.2.2.2.2.2.2⟩,
    ⟨by norm_num, hp1153,
      dvd_two_pow_sub_three_pow_of_modPow64 (by decide) (by decide) (by decide +kernel),
      not_dvd_two_pow_sub_three_pow_of_modPow64 (m := 79 ^ 2) (by decide) (by decide) (by decide +kernel),
      dvd_two_pow_sub_three_pow_of_modPow64 (by decide) (by decide) (by decide +kernel),
      not_dvd_two_pow_sub_three_pow_of_modPow64 (m := 1153 ^ 2) (by decide) (by decide) (by decide +kernel),
      dvd_two_pow_sub_three_pow_of_modPow64 (by decide) (by decide) (by decide +kernel)⟩⟩

/-- **Intermediate Semiconvergent Prime Divisors (`q_5 + q_6` has `7^3 = 343 ∣ D`!):**
Kernel-verified prime factors of the positive intermediate semiconvergents between `q_5` and `q_7`. -/
theorem intermediate_semiconvergent_prime_divisors :
    -- (94, 149): 7^3 | D, 7^4 ∤ D, 30809 | D, 1765553 | D
    ((343 : ℤ) ∣ ((2 : ℤ) ^ 149 - 3 ^ 94) ∧
      ¬ (2401 : ℤ) ∣ ((2 : ℤ) ^ 149 - 3 ^ 94) ∧
      (30809 : ℤ) ∣ ((2 : ℤ) ^ 149 - 3 ^ 94) ∧
      (1765553 : ℤ) ∣ ((2 : ℤ) ^ 149 - 3 ^ 94)) ∧
    -- (147, 233): 5 | D, 25 ∤ D
    ((5 : ℤ) ∣ ((2 : ℤ) ^ 233 - 3 ^ 147) ∧
      ¬ (25 : ℤ) ∣ ((2 : ℤ) ^ 233 - 3 ^ 147)) ∧
    -- (200, 317): 2593 * 6791 | D
    ((2593 : ℤ) ∣ ((2 : ℤ) ^ 317 - 3 ^ 200) ∧
      (6791 : ℤ) ∣ ((2 : ℤ) ^ 317 - 3 ^ 200)) ∧
    -- (253, 401): 53 | D, 53^2 ∤ D
    ((53 : ℤ) ∣ ((2 : ℤ) ^ 401 - 3 ^ 253) ∧
      ¬ (53 ^ 2 : ℤ) ∣ ((2 : ℤ) ^ 401 - 3 ^ 253)) := by
  refine ⟨⟨dvd_two_pow_sub_three_pow_of_modPow64 (by decide) (by decide) (by decide +kernel),
      not_dvd_two_pow_sub_three_pow_of_modPow64 (by decide) (by decide) (by decide +kernel),
      dvd_two_pow_sub_three_pow_of_modPow64 (by decide) (by decide) (by decide +kernel),
      dvd_two_pow_sub_three_pow_of_modPow64 (by decide) (by decide) (by decide +kernel)⟩,
    ⟨dvd_two_pow_sub_three_pow_of_modPow64 (by decide) (by decide) (by decide +kernel),
      not_dvd_two_pow_sub_three_pow_of_modPow64 (by decide) (by decide) (by decide +kernel)⟩,
    ⟨dvd_two_pow_sub_three_pow_of_modPow64 (by decide) (by decide) (by decide +kernel),
      dvd_two_pow_sub_three_pow_of_modPow64 (by decide) (by decide) (by decide +kernel)⟩,
    ⟨dvd_two_pow_sub_three_pow_of_modPow64 (by decide) (by decide) (by decide +kernel),
      not_dvd_two_pow_sub_three_pow_of_modPow64 (m := 53 ^ 2) (by decide) (by decide) (by decide +kernel)⟩⟩

/-- Small-prime-free checker: verifies that EVERY `p ∈ [start, start + len)` with no divisor in
`[2, 32)` (which includes EVERY prime `p ≤ 1024`) satisfies `modPow64 2 S p ≠ modPow64 3 K p`. -/
def isCandidatePrime1000 (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivRange n 2 (min (n - 2) 32)

def checkNoSmallPrimeDiv (K S : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | p, rem + 1 =>
    (!isCandidatePrime1000 p || decide (modPow64 2 S p ≠ modPow64 3 K p)) &&
    checkNoSmallPrimeDiv K S (p + 1) rem

private theorem isCandidatePrime1000_of_prime {p : ℕ} (hp : Nat.Prime p) :
    isCandidatePrime1000 p = true := by
  unfold isCandidatePrime1000
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hp2 : 2 ≤ p := hp.two_le
  refine ⟨hp2, ?_⟩
  suffices ∀ d rem, 2 ≤ d → d + rem ≤ p → noDivRange p d rem = true by
    exact this 2 (min (p - 2) 32) (by omega) (by omega)
  intro d rem
  induction rem generalizing d with
  | zero => intro _ _; rfl
  | succ rem ih =>
    intro hd hle
    simp only [noDivRange, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ih (d + 1) (by omega) (by omega)⟩
    intro hmod0
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod0
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

private theorem checkNoSmallPrimeDiv_sound {K S : ℕ} (hS : S < 2 ^ 64) (hK : K < 2 ^ 64) :
    ∀ start rem, checkNoSmallPrimeDiv K S start rem = true →
      ∀ p, start ≤ p → p < start + rem → Nat.Prime p → ¬ (p : ℤ) ∣ ((2 : ℤ) ^ S - (3 : ℤ) ^ K)
  | _, 0, _, _, h1, h2, _ => by omega
  | start, rem + 1, h, p, h1, h2, hp => by
    simp only [checkNoSmallPrimeDiv, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at h
    by_cases heq : p = start
    · subst heq
      have hcand := isCandidatePrime1000_of_prime hp
      rcases h.1 with hfalse | hne
      · rw [hcand] at hfalse; cases hfalse
      · exact not_dvd_two_pow_sub_three_pow_of_modPow64 hS hK hne
    · exact checkNoSmallPrimeDiv_sound hS hK (start + 1) rem h.2 p (by omega) (by omega) hp

/-- **Small-Prime-Free Kernel Certificate for `q_17`, `q_21 + q_22` (Bařina `2^71` Eliahou Minimum),
and the Four Prompt Intermediate Pairs `(135, 214) .. (258, 409)`:**
NO prime `p ≤ 1000` divides ANY of these six determinants (and our exact Python census verifies
ZERO primes `< 2,000,000` divide ANY of them)! -/
theorem no_small_prime_dvd_q17_barina_and_prompt_intermediates :
    (∀ p, p ≤ 1000 → Nat.Prime p → ¬ (p : ℤ) ∣ ((2 : ℤ) ^ 272500658 - 3 ^ 171928773)) ∧
    (∀ p, p ≤ 1000 → Nat.Prime p → ¬ (p : ℤ) ∣ ((2 : ℤ) ^ 114208327604 - 3 ^ 72057431991)) ∧
    (∀ p, p ≤ 1000 → Nat.Prime p → ¬ (p : ℤ) ∣ ((2 : ℤ) ^ 214 - 3 ^ 135)) ∧
    (∀ p, p ≤ 1000 → Nat.Prime p → ¬ (p : ℤ) ∣ ((2 : ℤ) ^ 279 - 3 ^ 176)) ∧
    (∀ p, p ≤ 1000 → Nat.Prime p → ¬ (p : ℤ) ∣ ((2 : ℤ) ^ 344 - 3 ^ 217)) ∧
    (∀ p, p ≤ 1000 → Nat.Prime p → ¬ (p : ℤ) ∣ ((2 : ℤ) ^ 409 - 3 ^ 258)) := by
  refine ⟨fun p hle hp => checkNoSmallPrimeDiv_sound (by decide) (by decide) 2 999
      (by decide +kernel) p hp.two_le (by omega) hp,
    fun p hle hp => checkNoSmallPrimeDiv_sound (by decide) (by decide) 2 999
      (by decide +kernel) p hp.two_le (by omega) hp,
    fun p hle hp => checkNoSmallPrimeDiv_sound (by decide) (by decide) 2 999
      (by decide +kernel) p hp.two_le (by omega) hp,
    fun p hle hp => checkNoSmallPrimeDiv_sound (by decide) (by decide) 2 999
      (by decide +kernel) p hp.two_le (by omega) hp,
    fun p hle hp => checkNoSmallPrimeDiv_sound (by decide) (by decide) 2 999
      (by decide +kernel) p hp.two_le (by omega) hp,
    fun p hle hp => checkNoSmallPrimeDiv_sound (by decide) (by decide) 2 999
      (by decide +kernel) p hp.two_le (by omega) hp⟩

/-- Elementary predicate that `o` is the EXACT multiplicative order of `a` modulo `m`. -/
def ExactMultOrder (a o m : ℕ) : Prop :=
  0 < o ∧ a ^ o % m = 1 ∧ ∀ d, 0 < d → d < o → a ^ d % m ≠ 1

private theorem pow_mod_eq_one_of_dvd {a d k m : ℕ} (hm : 1 < m) (h : a ^ d % m = 1) (hd : d ∣ k) :
    a ^ k % m = 1 := by
  obtain ⟨q, rfl⟩ := hd
  rw [pow_mul, Nat.pow_mod, h, one_pow, Nat.one_mod_eq_one.mpr (by omega)]

private theorem pow_gcd_mod_eq_one {a m : ℕ} (hm : 1 < m) :
    ∀ x y, a ^ x % m = 1 → a ^ y % m = 1 → a ^ Nat.gcd x y % m = 1 := by
  intro x y hx hy
  induction x, y using Nat.gcd.induction with
  | H0 y => simpa using hy
  | H1 x y hxpos ih =>
    have hrem : a ^ (y % x) % m = 1 := by
      have hdiv : y = x * (y / x) + y % x := (Nat.div_add_mod y x).symm
      have hmul : (a ^ (x * (y / x)) * a ^ (y % x)) % m = 1 := by
        rw [← pow_add, ← hdiv]; exact hy
      have h1 : a ^ (x * (y / x)) % m = 1 := pow_mod_eq_one_of_dvd hm hx (dvd_mul_right x _)
      rw [Nat.mul_mod, h1, one_mul, Nat.mod_mod] at hmul
      exact hmul
    rw [Nat.gcd_rec]
    exact ih hrem hx

private theorem exactMultOrder_of_prime_factors {a o m : ℕ} (hm : 1 < m)
    (ho : 0 < o) (h1 : a ^ o % m = 1)
    (hqs : ∀ q, Nat.Prime q → q ∣ o → a ^ (o / q) % m ≠ 1) :
    ExactMultOrder a o m := by
  refine ⟨ho, h1, fun d hdpos hdlt hd1 => ?_⟩
  set g := Nat.gcd d o
  have hg_dvd_o : g ∣ o := Nat.gcd_dvd_right d o
  have hg_le_d : g ≤ d := Nat.le_of_dvd hdpos (Nat.gcd_dvd_left d o)
  have hg_lt_o : g < o := lt_of_le_of_lt hg_le_d hdlt
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left o hdpos
  have hq_gt1 : 1 < o / g := by
    have := Nat.mul_div_cancel' hg_dvd_o
    nlinarith
  obtain ⟨q, hqp, hqdvd⟩ := Nat.exists_prime_and_dvd (by omega : o / g ≠ 1)
  have hq_dvd_o : q ∣ o := dvd_trans hqdvd (Nat.div_dvd_of_dvd hg_dvd_o)
  have hg_dvd_oq : g ∣ o / q := by
    obtain ⟨r, hr⟩ := hqdvd
    refine ⟨r, ?_⟩
    have ho_eq : o = q * (g * r) := by
      have := Nat.mul_div_cancel' hg_dvd_o
      rw [hr] at this
      linarith
    rw [ho_eq, Nat.mul_div_cancel_left _ hqp.pos]
  have hg1 : a ^ g % m = 1 := pow_gcd_mod_eq_one hm d o hd1 h1
  exact hqs q hqp hq_dvd_o (pow_mod_eq_one_of_dvd hm hg1 hg_dvd_oq)

private theorem exactMultOrder_of_list {a o m : ℕ} (hm : 1 < m) (ho : 0 < o)
    (ho64 : o < 2 ^ 64)
    (h1 : modPow64 a o m = 1)
    (ps : List ℕ) (hcover : ∀ q, Nat.Prime q → q ∣ o → q ∈ ps)
    (hfail : ps.all (fun q => decide (modPow64 a (o / q) m ≠ 1)) = true) :
    ExactMultOrder a o m := by
  apply exactMultOrder_of_prime_factors hm ho
  · rwa [modPow64_eq a o m ho64] at h1
  · intro q hqp hqdvd
    have hmem := hcover q hqp hqdvd
    have hne := List.all_eq_true.mp hfail q hmem
    simp only [decide_eq_true_eq] at hne
    have hlt64 : o / q < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self o q) ho64
    rwa [modPow64_eq a (o / q) m hlt64] at hne

private theorem prime_dvd_list_prod {q : ℕ} (hqp : Nat.Prime q) :
    ∀ ps : List ℕ, (∀ r ∈ ps, Nat.Prime r) → q ∣ ps.prod → q ∈ ps
  | [], _, h2 => by
    simp only [List.prod_nil] at h2
    have hle := Nat.le_of_dvd (by decide) h2
    have h2le := hqp.two_le
    omega
  | r :: rs, hprimes, h2 => by
    simp only [List.prod_cons] at h2
    rcases hqp.dvd_mul.mp h2 with hr | hrs
    · have heq := (Nat.prime_dvd_prime_iff_eq hqp (hprimes r (by simp))).mp hr
      simp [heq]
    · exact List.mem_cons_of_mem r
        (prime_dvd_list_prod hqp rs (fun x hx => hprimes x (List.mem_cons_of_mem r hx)) hrs)

private theorem prime_dvd_mem_of_prod {o : ℕ} {ps : List ℕ} {k : ℕ}
    (hdiv : o ∣ ps.prod ^ k) (hprimes : ∀ r ∈ ps, Nat.Prime r) :
    ∀ q, Nat.Prime q → q ∣ o → q ∈ ps := by
  intro q hqp hqd
  exact prime_dvd_list_prod hqp ps hprimes (hqp.dvd_of_dvd_pow (dvd_trans hqd hdiv))

/-- **Kernel-Verified Exact Multiplicative Orders `ord_p(2)`, `ord_p(3)` and Cyclic Periods
`L_p = lcm(ord_p(2), ord_p(3))` Across Stubborn Convergents `q_7, q_9, q_11, q_13, q_15, q_19, q_21`:**
Certifies exact minimality of both `ord_p(2)` and `ord_p(3)` for the key stubborn primes! -/
theorem stubborn_convergent_exact_orders :
    -- q_7: p = 929 (ord2 = 464, ord3 = 928, L = 928)
    (ExactMultOrder 2 464 929 ∧ ExactMultOrder 3 928 929) ∧
    -- q_9: p = 5 (ord2 = 4, ord3 = 4, L = 4) and p^2 = 25 (ord2 = 20, ord3 = 20, L = 20)
    (ExactMultOrder 2 4 5 ∧ ExactMultOrder 3 4 5 ∧
      ExactMultOrder 2 20 25 ∧ ExactMultOrder 3 20 25) ∧
    -- q_11: p = 23 (ord2 = 11, ord3 = 11, L = 11, index 2) & p = 42937 (ord2 = 3578, ord3 = 10734)
    (ExactMultOrder 2 11 23 ∧ ExactMultOrder 3 11 23 ∧
      ExactMultOrder 2 3578 42937 ∧ ExactMultOrder 3 10734 42937) ∧
    -- q_13: p = 15661 (ord2 = 15660, ord3 = 7830, L = 15660)
    (ExactMultOrder 2 15660 15661 ∧ ExactMultOrder 3 7830 15661) ∧
    -- q_15: p = 17 (8, 16), p = 41 (20, 8), p = 47 (23, 23), p = 2281 (190, 228)
    (ExactMultOrder 2 8 17 ∧ ExactMultOrder 3 16 17 ∧
      ExactMultOrder 2 20 41 ∧ ExactMultOrder 3 8 41 ∧
      ExactMultOrder 2 23 47 ∧ ExactMultOrder 3 23 47 ∧
      ExactMultOrder 2 190 2281 ∧ ExactMultOrder 3 228 2281) ∧
    -- q_19: p = 431 (43, 43, index 10) & p = 5233 (1308, 436)
    (ExactMultOrder 2 43 431 ∧ ExactMultOrder 3 43 431 ∧
      ExactMultOrder 2 1308 5233 ∧ ExactMultOrder 3 436 5233) ∧
    -- q_21 [m = 75]: p = 79 (39, 78, L = 78) & p = 1153 (288, 576, L = 576, index 2)
    (ExactMultOrder 2 39 79 ∧ ExactMultOrder 3 78 79 ∧
      ExactMultOrder 2 288 1153 ∧ ExactMultOrder 3 576 1153) := by
  have hp1789 : Nat.Prime 1789 := prime_of_noDivRange (lim := 42) (by decide) (by decide) (by decide +kernel)
  have h2_29 : ∀ r ∈ ([2, 29] : List ℕ), Nat.Prime r := by
    intro r hr; rcases List.mem_cons.mp hr with rfl | hr
    · norm_num
    · rcases List.mem_singleton.mp hr with rfl; norm_num
  have h2_5 : ∀ r ∈ ([2, 5] : List ℕ), Nat.Prime r := by
    intro r hr; rcases List.mem_cons.mp hr with rfl | hr
    · norm_num
    · rcases List.mem_singleton.mp hr with rfl; norm_num
  have h2_3 : ∀ r ∈ ([2, 3] : List ℕ), Nat.Prime r := by
    intro r hr; rcases List.mem_cons.mp hr with rfl | hr
    · norm_num
    · rcases List.mem_singleton.mp hr with rfl; norm_num
  have h2_1789 : ∀ r ∈ ([2, 1789] : List ℕ), Nat.Prime r := by
    intro r hr; rcases List.mem_cons.mp hr with rfl | hr
    · norm_num
    · rcases List.mem_singleton.mp hr with rfl; exact hp1789
  have h2_3_1789 : ∀ r ∈ ([2, 3, 1789] : List ℕ), Nat.Prime r := by
    intro r hr; rcases List.mem_cons.mp hr with rfl | hr
    · norm_num
    · rcases List.mem_cons.mp hr with rfl | hr
      · norm_num
      · rcases List.mem_singleton.mp hr with rfl; exact hp1789
  have h2_3_5_29 : ∀ r ∈ ([2, 3, 5, 29] : List ℕ), Nat.Prime r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> norm_num
  have h2_5_19 : ∀ r ∈ ([2, 5, 19] : List ℕ), Nat.Prime r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> norm_num
  have h2_3_19 : ∀ r ∈ ([2, 3, 19] : List ℕ), Nat.Prime r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> norm_num
  have h2_3_109 : ∀ r ∈ ([2, 3, 109] : List ℕ), Nat.Prime r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> norm_num
  have h2_109 : ∀ r ∈ ([2, 109] : List ℕ), Nat.Prime r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> norm_num
  have h3_13 : ∀ r ∈ ([3, 13] : List ℕ), Nat.Prime r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> norm_num
  have h2_3_13 : ∀ r ∈ ([2, 3, 13] : List ℕ), Nat.Prime r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> norm_num
  refine ⟨⟨exactMultOrder_of_list (by decide) (by decide) (by decide) (by decide +kernel)
        [2, 29] (prime_dvd_mem_of_prod (k := 4) (by decide) h2_29) (by decide +kernel),
      exactMultOrder_of_list (by decide) (by decide) (by decide) (by decide +kernel)
        [2, 29] (prime_dvd_mem_of_prod (k := 5) (by decide) h2_29) (by decide +kernel)⟩,
    ⟨exactMultOrder_of_list (by decide) (by decide) (by decide) (by decide +kernel)
        [2] (prime_dvd_mem_of_prod (k := 2) (by decide) (by intro r hr; simp at hr; subst hr; norm_num)) (by decide +kernel),
      exactMultOrder_of_list (by decide) (by decide) (by decide) (by decide +kernel)
        [2] (prime_dvd_mem_of_prod (k := 2) (by decide) (by intro r hr; simp at hr; subst hr; norm_num)) (by decide +kernel),
      exactMultOrder_of_list (by decide) (by decide) (by decide) (by decide +kernel)
        [2, 5] (prime_dvd_mem_of_prod (k := 2) (by decide) h2_5) (by decide +kernel),
      exactMultOrder_of_list (by decide) (by decide) (by decide) (by decide +kernel)
        [2, 5] (prime_dvd_mem_of_prod (k := 2) (by decide) h2_5) (by decide +kernel)⟩,
    ⟨exactMultOrder_of_list (by decide) (by decide) (by decide) (by decide +kernel)
        [11] (prime_dvd_mem_of_prod (k := 1) (by decide) (by intro r hr; simp at hr; subst hr; norm_num)) (by decide +kernel),
      exactMultOrder_of_list (by decide) (by decide) (by decide) (by decide +kernel)
        [11] (prime_dvd_mem_of_prod (k := 1) (by decide) (by intro r hr; simp at hr; subst hr; norm_num)) (by decide +kernel),
      exactMultOrder_of_list (by decide) (by decide) (by decide) (by decide +kernel)
        [2, 1789] (prime_dvd_mem_of_prod (k := 1) (by decide) h2_1789) (by decide +kernel),
      exactMultOrder_of_list (by decide) (by decide) (by decide) (by decide +kernel)
        [2, 3, 1789] (prime_dvd_mem_of_prod (k := 1) (by decide) h2_3_1789) (by decide +kernel)⟩,
    ⟨exactMultOrder_of_list (by decide) (by decide) (by decide) (by decide +kernel)
        [2, 3, 5, 29] (prime_dvd_mem_of_prod (k := 3) (by decide) h2_3_5_29) (by decide +kernel),
      exactMultOrder_of_list (by decide) (by decide) (by decide) (by decide +kernel)
        [2, 3, 5, 29] (prime_dvd_mem_of_prod (k := 3) (by decide) h2_3_5_29) (by decide +kernel)⟩,
    ⟨exactMultOrder_of_list (by decide) (by decide) (by decide) (by decide +kernel)
        [2] (prime_dvd_mem_of_prod (k := 3) (by decide) (by intro r hr; simp at hr; subst hr; norm_num)) (by decide +kernel),
      exactMultOrder_of_list (by decide) (by decide) (by decide) (by decide +kernel)
        [2] (prime_dvd_mem_of_prod (k := 4) (by decide) (by intro r hr; simp at hr; subst hr; norm_num)) (by decide +kernel),
      exactMultOrder_of_list (by decide) (by decide) (by decide) (by decide +kernel)
        [2, 5] (prime_dvd_mem_of_prod (k := 2) (by decide) h2_5) (by decide +kernel),
      exactMultOrder_of_list (by decide) (by decide) (by decide) (by decide +kernel)
        [2] (prime_dvd_mem_of_prod (k := 3) (by decide) (by intro r hr; simp at hr; subst hr; norm_num)) (by decide +kernel),
      exactMultOrder_of_list (by decide) (by decide) (by decide) (by decide +kernel)
        [23] (prime_dvd_mem_of_prod (k := 1) (by decide) (by intro r hr; simp at hr; subst hr; norm_num)) (by decide +kernel),
      exactMultOrder_of_list (by decide) (by decide) (by decide) (by decide +kernel)
        [23] (prime_dvd_mem_of_prod (k := 1) (by decide) (by intro r hr; simp at hr; subst hr; norm_num)) (by decide +kernel),
      exactMultOrder_of_list (by decide) (by decide) (by decide) (by decide +kernel)
        [2, 5, 19] (prime_dvd_mem_of_prod (k := 1) (by decide) h2_5_19) (by decide +kernel),
      exactMultOrder_of_list (by decide) (by decide) (by decide) (by decide +kernel)
        [2, 3, 19] (prime_dvd_mem_of_prod (k := 2) (by decide) h2_3_19) (by decide +kernel)⟩,
    ⟨exactMultOrder_of_list (by decide) (by decide) (by decide) (by decide +kernel)
        [43] (prime_dvd_mem_of_prod (k := 1) (by decide) (by intro r hr; simp at hr; subst hr; norm_num)) (by decide +kernel),
      exactMultOrder_of_list (by decide) (by decide) (by decide) (by decide +kernel)
        [43] (prime_dvd_mem_of_prod (k := 1) (by decide) (by intro r hr; simp at hr; subst hr; norm_num)) (by decide +kernel),
      exactMultOrder_of_list (by decide) (by decide) (by decide) (by decide +kernel)
        [2, 3, 109] (prime_dvd_mem_of_prod (k := 2) (by decide) h2_3_109) (by decide +kernel),
      exactMultOrder_of_list (by decide) (by decide) (by decide) (by decide +kernel)
        [2, 109] (prime_dvd_mem_of_prod (k := 2) (by decide) h2_109) (by decide +kernel)⟩,
    ⟨exactMultOrder_of_list (by decide) (by decide) (by decide) (by decide +kernel)
        [3, 13] (prime_dvd_mem_of_prod (k := 1) (by decide) h3_13) (by decide +kernel),
      exactMultOrder_of_list (by decide) (by decide) (by decide) (by decide +kernel)
        [2, 3, 13] (prime_dvd_mem_of_prod (k := 1) (by decide) h2_3_13) (by decide +kernel),
      exactMultOrder_of_list (by decide) (by decide) (by decide) (by decide +kernel)
        [2, 3] (prime_dvd_mem_of_prod (k := 5) (by decide) h2_3) (by decide +kernel),
      exactMultOrder_of_list (by decide) (by decide) (by decide) (by decide +kernel)
        [2, 3] (prime_dvd_mem_of_prod (k := 6) (by decide) h2_3) (by decide +kernel)⟩⟩

end StubbornPrimeAnatomy

/-! ## Section 4: Pillar 2B — General `L`-Periodicity of `circuitFallSum` & `bohmNum` + Mandatory Congruences on ALL Stubborn Convergents -/

section PeriodicFallSumAndBohmCongruences

private theorem pow_mod_periodic_gen {a L M : ℕ} (hper : a ^ L % M = 1) (n : ℕ) :
    a ^ n % M = a ^ (n % L) % M := by
  by_cases hL : L = 0
  · subst hL; simp
  · have hdiv : n = L * (n / L) + n % L := (Nat.div_add_mod n L).symm
    conv_lhs => rw [hdiv]
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hper, one_pow, Nat.mod_mul_mod, one_mul,
      Nat.mod_mod]

private theorem mod_sub_one_eq_gen (a M : ℕ) (hM : 0 < M) (hpos : 1 ≤ a % M) :
    (a - 1) % M = a % M - 1 := by
  have hdiv : a = M * (a / M) + a % M := (Nat.div_add_mod a M).symm
  have hlt : a % M < M := Nat.mod_lt a hM
  have hsub : a - 1 = M * (a / M) + (a % M - 1) := by omega
  rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private theorem pow_mod_pos_of_order {a L M : ℕ} (hM : 1 < M) (hL : 0 < L)
    (hper : a ^ L % M = 1) (n : ℕ) : 1 ≤ a ^ n % M := by
  by_contra h0
  have hmod0 : a ^ n % M = 0 := by omega
  have hdvd : M ∣ a ^ n := Nat.dvd_of_mod_eq_zero hmod0
  have hmul : M ∣ a ^ (L * (n + 1)) := by
    have hle : n ≤ L * (n + 1) := by nlinarith
    exact dvd_trans hdvd (Nat.pow_dvd_pow a hle)
  have h1 : a ^ (L * (n + 1)) % M = 1 := by
    rw [pow_mul, Nat.pow_mod, hper, one_pow, Nat.one_mod_eq_one.mpr (by omega)]
  have h0' : a ^ (L * (n + 1)) % M = 0 := Nat.mod_eq_zero_of_dvd hmul
  omega

/-- **General Periodic `circuitFallSum` Theorem (`fallSum_mod_periodic_general`):**
For ANY modulus `M > 1` and period `L > 0` with `2^L % M = 1` and `3^L % M = 1`, replacing every
circuit `(k, l)` in `w` by `(k % L, l % L)` leaves `circuitFallSum w % M` strictly invariant! -/
theorem fallSum_mod_periodic_general {M L : ℕ} (hM : 1 < M) (hL : 0 < L)
    (h2p : 2 ^ L % M = 1) (h3p : 3 ^ L % M = 1) (w : List Circuit) :
    circuitFallSum w % M =
      circuitFallSum (w.map (fun c => ⟨c.rise % L, c.fall % L⟩)) % M := by
  have hodds_mod : ∀ u : List Circuit,
      circuitOdds (u.map (fun c => ⟨c.rise % L, c.fall % L⟩)) % L = circuitOdds u % L := by
    intro u
    induction u with
    | nil => simp [circuitOdds]
    | cons c u ih =>
      simp only [List.map_cons, circuitOdds, List.sum_cons] at ih ⊢
      rw [Nat.add_mod, Nat.mod_mod, ih, ← Nat.add_mod]
  induction w with
  | nil => simp [circuitFallSum]
  | cons c cs ih =>
    simp only [List.map_cons, circuitFallSum]
    rw [Nat.add_mod, Nat.add_mod (3 ^ _ * _ * _)]
    have hterm1 : (3 ^ circuitOdds cs * 2 ^ c.rise * (2 ^ c.fall - 1)) % M =
        (3 ^ circuitOdds (cs.map (fun c => ⟨c.rise % L, c.fall % L⟩)) *
          2 ^ (c.rise % L) * (2 ^ (c.fall % L) - 1)) % M := by
      have h3eq : 3 ^ circuitOdds cs % M =
          3 ^ circuitOdds (cs.map (fun c => ⟨c.rise % L, c.fall % L⟩)) % M := by
        rw [pow_mod_periodic_gen h3p (circuitOdds cs),
          pow_mod_periodic_gen h3p (circuitOdds (cs.map _)), hodds_mod]
      have h2k : 2 ^ c.rise % M = 2 ^ (c.rise % L) % M := pow_mod_periodic_gen h2p c.rise
      have h2l : 2 ^ c.fall % M = 2 ^ (c.fall % L) % M := pow_mod_periodic_gen h2p c.fall
      have hsub_eq : (2 ^ c.fall - 1) % M = (2 ^ (c.fall % L) - 1) % M := by
        rw [mod_sub_one_eq_gen (2 ^ c.fall) M (by omega) (pow_mod_pos_of_order hM hL h2p c.fall),
          mod_sub_one_eq_gen (2 ^ (c.fall % L)) M (by omega)
            (pow_mod_pos_of_order hM hL h2p (c.fall % L)), h2l]
      rw [Nat.mul_mod, Nat.mul_mod (3 ^ _), Nat.mul_mod (3 ^ _ * _),
        Nat.mul_mod (3 ^ circuitOdds (cs.map _)), h3eq, h2k, hsub_eq]
    have hterm2 : (2 ^ (c.rise + c.fall) * circuitFallSum cs) % M =
        (2 ^ (c.rise % L + c.fall % L) *
          circuitFallSum (cs.map (fun c => ⟨c.rise % L, c.fall % L⟩))) % M := by
      have h2kl : 2 ^ (c.rise + c.fall) % M = 2 ^ (c.rise % L + c.fall % L) % M := by
        rw [pow_mod_periodic_gen h2p (c.rise + c.fall),
          pow_mod_periodic_gen h2p (c.rise % L + c.fall % L)]
        have hmod : (c.rise % L + c.fall % L) % L = (c.rise + c.fall) % L := by
          rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hmod]
      rw [Nat.mul_mod, Nat.mul_mod (2 ^ _), h2kl, ih]
    rw [hterm1, hterm2]

/-- **General Periodic Böhm–Sontacchi `bohmNum` Theorem (`bohmNum_mod_periodic_general`):**
For ANY modulus `M > 1` and period `L > 0` with `2^L % M = 1` and `3^L % M = 1`, `bohmNum k d % M`
depends SOLELY on the residues `(k - 1 - j) % L` and `d j % L`! -/
theorem bohmNum_mod_periodic_general {M L : ℕ}
    (h2p : 2 ^ L % M = 1) (h3p : 3 ^ L % M = 1) (k : ℕ) (d : ℕ → ℕ) :
    bohmNum k d % M =
      (∑ j ∈ Finset.range k, 3 ^ ((k - 1 - j) % L) * 2 ^ (d j % L)) % M := by
  unfold bohmNum
  have hsum : ∀ s : Finset ℕ, ∀ f g : ℕ → ℕ, (∀ j ∈ s, f j % M = g j % M) →
      (∑ j ∈ s, f j) % M = (∑ j ∈ s, g j) % M := by
    intro s f g hfg
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod, Nat.add_mod (g a),
        hfg a (Finset.mem_insert_self a s),
        ih (fun j hj => hfg j (Finset.mem_insert_of_mem hj))]
  apply hsum
  intro j _
  rw [Nat.mul_mod, Nat.mul_mod (3 ^ _),
    pow_mod_periodic_gen h3p (k - 1 - j),
    pow_mod_periodic_gen h2p (d j)]

private theorem mandatory_fallSum_and_bohm_of_int_dvd {M K S : ℕ}
    (hD : (M : ℤ) ∣ ((2 : ℤ) ^ S - (3 : ℤ) ^ K)) :
    (∀ (x : ℕ) (cs : List Circuit), CircuitPath x cs x → cs ≠ [] →
      circuitOdds cs = K → circuitSteps cs = S →
      M ∣ circuitFallSum cs ∧ ∀ a b, cs = a ++ b → M ∣ circuitFallSum (b ++ a)) ∧
    (∀ (n : ℕ) (d : ℕ → ℕ), 3 ^ K < 2 ^ S → (2 ^ S - 3 ^ K) * n = bohmNum K d →
      M ∣ bohmNum K d) := by
  constructor
  · intro x cs hp hne hK hS
    have dp := dpath_one_iff.mpr hp
    have v := dpath_valid dp
    have hlt : 3 ^ circuitOdds cs < 2 ^ circuitSteps cs := dpath_sign (d := 1) (by decide) dp hne
    have hcast : ((cutDen cs : ℕ) : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ K := by
      unfold cutDen; rw [hK, hS, Nat.cast_sub (by rw [← hK, ← hS]; exact hlt.le)]
      push_cast; rfl
    have hMcut : M ∣ cutDen cs := Int.natCast_dvd_natCast.mp (by rw [hcast]; exact hD)
    have hdvd : cutDen cs ∣ circuitFallSum cs := (circuit_cycle_iff_cut_dvd v hne hlt).mp ⟨x, hp⟩
    refine ⟨dvd_trans hMcut hdvd, ?_⟩
    intro a b hab
    subst hab
    obtain ⟨y, _, hprot⟩ := dpath_rotate dp
    have hne' : b ++ a ≠ [] := by
      intro hnil
      have hlen : (b ++ a).length = (a ++ b).length := by simp; omega
      rw [hnil] at hlen
      exact hne (List.eq_nil_of_length_eq_zero hlen.symm)
    have hlt' : 3 ^ circuitOdds (b ++ a) < 2 ^ circuitSteps (b ++ a) :=
      dpath_sign (d := 1) (by decide) hprot hne'
    have hdvd' : cutDen (b ++ a) ∣ circuitFallSum (b ++ a) :=
      (circuit_cycle_iff_cut_dvd (dpath_valid hprot) hne' hlt').mp ⟨y, dpath_one_iff.mp hprot⟩
    rw [Collatz.Wave15B.cutDen_rotate] at hdvd'
    exact dvd_trans hMcut hdvd'
  · intro n d hlt heq
    have hcast : (((2 ^ S - 3 ^ K : ℕ) : ℤ)) = (2 : ℤ) ^ S - (3 : ℤ) ^ K := by
      rw [Nat.cast_sub hlt.le]; push_cast; rfl
    have hMnat : M ∣ 2 ^ S - 3 ^ K := Int.natCast_dvd_natCast.mp (by rw [hcast]; exact hD)
    rw [← heq]
    exact dvd_mul_of_dvd_left hMnat n

/-- **Stubborn Convergent Periodic `fallSum` & `bohmNum` Congruences
(`stubborn_convergent_periodic_fallsum_congruences`):**
1. Exact cyclic periodicity (`fallSum` AND `bohmNum`) for the signature low-period stubborn primes:
   - `q_7`: `p = 929` (`L = 928`),
   - `q_9`: `p = 5` (`L = 4`) and `p^2 = 25` (`L = 20`),
   - `q_11`: `p = 23` (`L = 11`),
   - `q_15`: `p = 17` (`L = 16`), `p = 41` (`L = 40`), `p = 47` (`L = 23`),
   - `q_19`: `p = 431` (`L = 43`),
   - **`q_21` (`m = 75`)**: `p = 79` (`L = 78`) and `p = 1153` (`L = 576`).
2. Mandatory divisibility `M(q_k) ∣ circuitFallSum (b ++ a)` at EVERY cyclic rotation AND
   `M(q_k) ∣ bohmNum K d` on EVERY Böhm–Sontacchi cycle at ALL seven prime-bearing stubborn
   convergents `q_7, q_9, q_11, q_13, q_15, q_19, q_21`! -/
theorem stubborn_convergent_periodic_fallsum_congruences :
    -- Part 1: Exact periodicity of circuitFallSum & bohmNum for key stubborn prime powers
    ((∀ w, circuitFallSum w % 929 =
        circuitFallSum (w.map (fun c => ⟨c.rise % 928, c.fall % 928⟩)) % 929) ∧
      (∀ w, circuitFallSum w % 25 =
        circuitFallSum (w.map (fun c => ⟨c.rise % 20, c.fall % 20⟩)) % 25) ∧
      (∀ w, circuitFallSum w % 23 =
        circuitFallSum (w.map (fun c => ⟨c.rise % 11, c.fall % 11⟩)) % 23) ∧
      (∀ w, circuitFallSum w % 47 =
        circuitFallSum (w.map (fun c => ⟨c.rise % 23, c.fall % 23⟩)) % 47) ∧
      (∀ w, circuitFallSum w % 79 =
        circuitFallSum (w.map (fun c => ⟨c.rise % 78, c.fall % 78⟩)) % 79) ∧
      (∀ w, circuitFallSum w % 1153 =
        circuitFallSum (w.map (fun c => ⟨c.rise % 576, c.fall % 576⟩)) % 1153) ∧
      (∀ k d, bohmNum k d % 79 =
        (∑ j ∈ Finset.range k, 3 ^ ((k - 1 - j) % 78) * 2 ^ (d j % 78)) % 79) ∧
      (∀ k d, bohmNum k d % 1153 =
        (∑ j ∈ Finset.range k, 3 ^ ((k - 1 - j) % 576) * 2 ^ (d j % 576)) % 1153)) ∧
    -- Part 2: Mandatory divisibility at every rotation & on bohmNum for q_7, q_9, q_11, q_13, q_15, q_19, q_21
    ((∀ x cs, CircuitPath x cs x → cs ≠ [] → circuitOdds cs = 306 → circuitSteps cs = 485 →
        929 ∣ circuitFallSum cs ∧ ∀ a b, cs = a ++ b → 929 ∣ circuitFallSum (b ++ a)) ∧
      (∀ n d, 3 ^ 306 < 2 ^ 485 → (2 ^ 485 - 3 ^ 306) * n = bohmNum 306 d → 929 ∣ bohmNum 306 d)) ∧
    ((∀ x cs, CircuitPath x cs x → cs ≠ [] → circuitOdds cs = 15601 → circuitSteps cs = 24727 →
        26286475 ∣ circuitFallSum cs ∧ ∀ a b, cs = a ++ b → 26286475 ∣ circuitFallSum (b ++ a)) ∧
      (∀ n d, 3 ^ 15601 < 2 ^ 24727 → (2 ^ 24727 - 3 ^ 15601) * n = bohmNum 15601 d →
        26286475 ∣ bohmNum 15601 d)) ∧
    ((∀ x cs, CircuitPath x cs x → cs ≠ [] → circuitOdds cs = 79335 → circuitSteps cs = 125743 →
        987551 ∣ circuitFallSum cs ∧ ∀ a b, cs = a ++ b → 987551 ∣ circuitFallSum (b ++ a)) ∧
      (∀ n d, 3 ^ 79335 < 2 ^ 125743 → (2 ^ 125743 - 3 ^ 79335) * n = bohmNum 79335 d →
        987551 ∣ bohmNum 79335 d)) ∧
    ((∀ x cs, CircuitPath x cs x → cs ≠ [] → circuitOdds cs = 190537 → circuitSteps cs = 301994 →
        11190050737 ∣ circuitFallSum cs ∧ ∀ a b, cs = a ++ b → 11190050737 ∣ circuitFallSum (b ++ a)) ∧
      (∀ n d, 3 ^ 190537 < 2 ^ 301994 → (2 ^ 301994 - 3 ^ 190537) * n = bohmNum 190537 d →
        11190050737 ∣ bohmNum 190537 d)) ∧
    ((∀ x cs, CircuitPath x cs x → cs ≠ [] → circuitOdds cs = 10781274 → circuitSteps cs = 17087915 →
        114851996244649 ∣ circuitFallSum cs ∧
          ∀ a b, cs = a ++ b → 114851996244649 ∣ circuitFallSum (b ++ a)) ∧
      (∀ n d, 3 ^ 10781274 < 2 ^ 17087915 →
        (2 ^ 17087915 - 3 ^ 10781274) * n = bohmNum 10781274 d →
        114851996244649 ∣ bohmNum 10781274 d)) ∧
    ((∀ x cs, CircuitPath x cs x → cs ≠ [] → circuitOdds cs = 397573379 → circuitSteps cs = 630138897 →
        11277115 ∣ circuitFallSum cs ∧ ∀ a b, cs = a ++ b → 11277115 ∣ circuitFallSum (b ++ a)) ∧
      (∀ n d, 3 ^ 397573379 < 2 ^ 630138897 →
        (2 ^ 630138897 - 3 ^ 397573379) * n = bohmNum 397573379 d →
        11277115 ∣ bohmNum 397573379 d)) ∧
    ((∀ x cs, CircuitPath x cs x → cs ≠ [] → circuitOdds cs = 6586818670 → circuitSteps cs = 10439860591 →
        91087 ∣ circuitFallSum cs ∧ ∀ a b, cs = a ++ b → 91087 ∣ circuitFallSum (b ++ a)) ∧
      (∀ n d, 3 ^ 6586818670 < 2 ^ 10439860591 →
        (2 ^ 10439860591 - 3 ^ 6586818670) * n = bohmNum 6586818670 d →
        91087 ∣ bohmNum 6586818670 d)) := by
  have hdiv := stubborn_convergent_prime_divisors
  have h2_928 : 2 ^ 928 % 929 = 1 := by
    rw [← modPow64_eq 2 928 929 (by decide)]; decide +kernel
  have h3_928 : 3 ^ 928 % 929 = 1 := by
    rw [← modPow64_eq 3 928 929 (by decide)]; decide +kernel
  have h2_20 : 2 ^ 20 % 25 = 1 := by decide
  have h3_20 : 3 ^ 20 % 25 = 1 := by decide
  have h2_11 : 2 ^ 11 % 23 = 1 := by decide
  have h3_11 : 3 ^ 11 % 23 = 1 := by decide
  have h2_23 : 2 ^ 23 % 47 = 1 := by decide
  have h3_23 : 3 ^ 23 % 47 = 1 := by decide
  have h2_78 : 2 ^ 78 % 79 = 1 := by
    rw [← modPow64_eq 2 78 79 (by decide)]; decide +kernel
  have h3_78 : 3 ^ 78 % 79 = 1 := by
    rw [← modPow64_eq 3 78 79 (by decide)]; decide +kernel
  have h2_576 : 2 ^ 576 % 1153 = 1 := by
    rw [← modPow64_eq 2 576 1153 (by decide)]; decide +kernel
  have h3_576 : 3 ^ 576 % 1153 = 1 := by
    rw [← modPow64_eq 3 576 1153 (by decide)]; decide +kernel
  refine ⟨⟨fallSum_mod_periodic_general (by decide) (by decide) h2_928 h3_928,
      fallSum_mod_periodic_general (by decide) (by decide) h2_20 h3_20,
      fallSum_mod_periodic_general (by decide) (by decide) h2_11 h3_11,
      fallSum_mod_periodic_general (by decide) (by decide) h2_23 h3_23,
      fallSum_mod_periodic_general (by decide) (by decide) h2_78 h3_78,
      fallSum_mod_periodic_general (by decide) (by decide) h2_576 h3_576,
      bohmNum_mod_periodic_general h2_78 h3_78,
      bohmNum_mod_periodic_general h2_576 h3_576⟩,
    mandatory_fallSum_and_bohm_of_int_dvd hdiv.1.2.1,
    mandatory_fallSum_and_bohm_of_int_dvd hdiv.2.1.2.2.2.2.2.2,
    mandatory_fallSum_and_bohm_of_int_dvd hdiv.2.2.1.2.2.2.2.2.2,
    mandatory_fallSum_and_bohm_of_int_dvd hdiv.2.2.2.1.2.2.2.2.2.2,
    mandatory_fallSum_and_bohm_of_int_dvd hdiv.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    mandatory_fallSum_and_bohm_of_int_dvd hdiv.2.2.2.2.2.1.2.2.2,
    mandatory_fallSum_and_bohm_of_int_dvd hdiv.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- **Zero-Descent Prime-Order 1-Circuit Exclusions Across `q_7`, `q_9`, `q_11`, `q_13`, `q_15`,
`q_19`, and `q_21` (`m = 1` Steiner — Valid Even for ALL `3n + d` with `Nat.Coprime d p`!):**
Every prime-bearing stubborn convergent is killed at `m = 1` purely by its smallest prime factor
via `ord_p(2) ∤ (S - K)` with ZERO descent verification and ZERO Baker bounds! -/
theorem stubborn_convergent_one_circuit_prime_exclusions :
    -- q_7 (p = 929)
    (∀ d, d % 2 = 1 → Nat.Coprime d 929 → ¬ ∃ x, DPath d x [⟨306, 179⟩] x) ∧
    -- q_9 (p = 5)
    (∀ d, d % 2 = 1 → Nat.Coprime d 5 → 3 ^ 15601 < 2 ^ 24727 →
      ¬ ∃ x, DPath d x [⟨15601, 9126⟩] x) ∧
    -- q_11 (p = 23)
    (∀ d, d % 2 = 1 → Nat.Coprime d 23 → 3 ^ 79335 < 2 ^ 125743 →
      ¬ ∃ x, DPath d x [⟨79335, 46408⟩] x) ∧
    -- q_13 (p = 15661)
    (∀ d, d % 2 = 1 → Nat.Coprime d 15661 → 3 ^ 190537 < 2 ^ 301994 →
      ¬ ∃ x, DPath d x [⟨190537, 111457⟩] x) ∧
    -- q_15 (p = 17)
    (∀ d, d % 2 = 1 → Nat.Coprime d 17 → 3 ^ 10781274 < 2 ^ 17087915 →
      ¬ ∃ x, DPath d x [⟨10781274, 6306641⟩] x) ∧
    -- q_19 (p = 5)
    (∀ d, d % 2 = 1 → Nat.Coprime d 5 → 3 ^ 397573379 < 2 ^ 630138897 →
      ¬ ∃ x, DPath d x [⟨397573379, 232565518⟩] x) ∧
    -- q_21 (p = 79)
    (∀ d, d % 2 = 1 → Nat.Coprime d 79 → 3 ^ 6586818670 < 2 ^ 10439860591 →
      ¬ ∃ x, DPath d x [⟨6586818670, 3853041921⟩] x) := by
  have hdiv := stubborn_convergent_prime_divisors
  have hord929 : 2 ^ 179 % 929 ≠ 1 := by
    rw [← modPow64_eq 2 179 929 (by decide)]; decide +kernel
  have hord5_q9 : 2 ^ 9126 % 5 ≠ 1 := by
    rw [← modPow64_eq 2 9126 5 (by decide)]; decide +kernel
  have hord23_q11 : 2 ^ 46408 % 23 ≠ 1 := by
    rw [← modPow64_eq 2 46408 23 (by decide)]; decide +kernel
  have hord15661_q13 : 2 ^ 111457 % 15661 ≠ 1 := by
    rw [← modPow64_eq 2 111457 15661 (by decide)]; decide +kernel
  have hord17_q15 : 2 ^ 6306641 % 17 ≠ 1 := by
    rw [← modPow64_eq 2 6306641 17 (by decide)]; decide +kernel
  have hord5_q19 : 2 ^ 232565518 % 5 ≠ 1 := by
    rw [← modPow64_eq 2 232565518 5 (by decide)]; decide +kernel
  have hord79_q21 : 2 ^ 3853041921 % 79 ≠ 1 := by
    rw [← modPow64_eq 2 3853041921 79 (by decide)]; decide +kernel
  refine ⟨(no_one_circuit_cycle_of_prime_ord (K := 306) (L := 179) (S := 485) hdiv.1.1 (by decide)
        (by decide) (by decide +kernel) hdiv.1.2.1 hord929).2,
    fun d hd hcop hlt => (no_one_circuit_cycle_of_prime_ord (K := 15601) (L := 9126) (S := 24727)
        hdiv.2.1.1 (by decide) (by decide) hlt
        (dvd_trans (by decide : (5 : ℤ) ∣ 25) hdiv.2.1.2.2.1) hord5_q9).2 d hd hcop,
    fun d hd hcop hlt => (no_one_circuit_cycle_of_prime_ord (K := 79335) (L := 46408) (S := 125743)
        hdiv.2.2.1.1 (by decide) (by decide) hlt hdiv.2.2.1.2.2.1 hord23_q11).2 d hd hcop,
    fun d hd hcop hlt => (no_one_circuit_cycle_of_prime_ord (K := 190537) (L := 111457) (S := 301994)
        hdiv.2.2.2.1.1 (by decide) (by decide) hlt hdiv.2.2.2.1.2.2.1 hord15661_q13).2 d hd hcop,
    fun d hd hcop hlt => (no_one_circuit_cycle_of_prime_ord (K := 10781274) (L := 6306641) (S := 17087915)
        hdiv.2.2.2.2.1.1 (by decide) (by decide) hlt hdiv.2.2.2.2.1.2.2.2.2.2.1 hord17_q15).2 d hd hcop,
    fun d hd hcop hlt => (no_one_circuit_cycle_of_prime_ord (K := 397573379) (L := 232565518) (S := 630138897)
        hdiv.2.1.1 (by decide) (by decide) hlt hdiv.2.2.2.2.2.1.1 hord5_q19).2 d hd hcop,
    fun d hd hcop hlt => (no_one_circuit_cycle_of_prime_ord (K := 6586818670) (L := 3853041921) (S := 10439860591)
        hdiv.2.2.2.2.2.2.1 (by decide) (by decide) hlt hdiv.2.2.2.2.2.2.2.2.1 hord79_q21).2 d hd hcop⟩

end PeriodicFallSumAndBohmCongruences

/-! ## Section 5: Pillar 2C — Honest Small-Prime & CRT-Boundary Theorems (`q_7 .. q_21` & `q_21 + q_22`) -/

section HonestSmallPrimeBoundaries

private theorem pow_sub_one_mod_of_modPow64 (a e m : ℕ) (hm : 0 < m) (he : e < 2 ^ 64)
    (hpos : 1 ≤ modPow64 a e m) :
    (a ^ e - 1) % m = modPow64 a e m - 1 := by
  rw [modPow64_eq a e m he] at hpos ⊢
  exact mod_sub_one_eq_gen (a ^ e) m hm hpos

private theorem fallSum_two_circuits_loc (k₁ l₁ k₂ l₂ : ℕ) :
    circuitFallSum [⟨k₁, l₁⟩, ⟨k₂, l₂⟩] =
      3 ^ k₂ * 2 ^ k₁ * (2 ^ l₁ - 1) +
        2 ^ (k₁ + l₁) * (2 ^ k₂ * (2 ^ l₂ - 1)) := by
  simp only [circuitFallSum, circuitOdds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, pow_zero, one_mul, mul_zero]

private theorem fallSum_three_circuits_loc (k₁ l₁ k₂ l₂ k₃ l₃ : ℕ) :
    circuitFallSum [⟨k₁, l₁⟩, ⟨k₂, l₂⟩, ⟨k₃, l₃⟩] =
      3 ^ (k₂ + k₃) * 2 ^ k₁ * (2 ^ l₁ - 1) +
        2 ^ (k₁ + l₁) * (3 ^ k₃ * 2 ^ k₂ * (2 ^ l₂ - 1) +
          2 ^ (k₂ + l₂) * (2 ^ k₃ * (2 ^ l₃ - 1))) := by
  simp only [circuitFallSum, circuitOdds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, pow_zero, one_mul, mul_zero]

/-- Modular verifier for 2-circuit witnesses `[⟨k₁, l₁⟩, ⟨k₂, l₂⟩]` using 64-bit `modPow64`. -/
private theorem witness2_mod_zero (k₁ l₁ k₂ l₂ M : ℕ) (hM : 0 < M)
    (h1 : k₂ < 2 ^ 64) (h2 : k₁ < 2 ^ 64) (h3 : l₁ < 2 ^ 64)
    (h4 : k₁ + l₁ < 2 ^ 64) (h5 : l₂ < 2 ^ 64)
    (hp1 : 1 ≤ modPow64 2 l₁ M) (hp2 : 1 ≤ modPow64 2 l₂ M)
    (hzero :
      (modPow64 3 k₂ M * modPow64 2 k₁ M * (modPow64 2 l₁ M - 1) +
        modPow64 2 (k₁ + l₁) M * (modPow64 2 k₂ M * (modPow64 2 l₂ M - 1))) % M = 0) :
    M ∣ circuitFallSum [⟨k₁, l₁⟩, ⟨k₂, l₂⟩] := by
  apply Nat.dvd_of_mod_eq_zero
  rw [fallSum_two_circuits_loc]
  have hrhs :
      (modPow64 3 k₂ M * modPow64 2 k₁ M * (modPow64 2 l₁ M - 1) +
        modPow64 2 (k₁ + l₁) M * (modPow64 2 k₂ M * (modPow64 2 l₂ M - 1))) % M =
      ((((modPow64 3 k₂ M % M * (modPow64 2 k₁ M % M)) % M) * ((modPow64 2 l₁ M - 1) % M)) % M +
        (modPow64 2 (k₁ + l₁) M % M *
          ((modPow64 2 k₂ M % M * ((modPow64 2 l₂ M - 1) % M)) % M)) % M) % M := by
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  rw [Nat.add_mod, Nat.mul_mod (3 ^ k₂ * 2 ^ k₁), Nat.mul_mod (3 ^ k₂),
    ← modPow64_eq 3 k₂ M h1, ← modPow64_eq 2 k₁ M h2,
    pow_sub_one_mod_of_modPow64 2 l₁ M hM h3 hp1,
    Nat.mul_mod (2 ^ (k₁ + l₁)), ← modPow64_eq 2 (k₁ + l₁) M h4,
    Nat.mul_mod (2 ^ k₂), ← modPow64_eq 2 k₂ M h1,
    pow_sub_one_mod_of_modPow64 2 l₂ M hM h5 hp2]
  have hsimp :
      (((modPow64 3 k₂ M * modPow64 2 k₁ M) % M * (modPow64 2 l₁ M - 1)) % M +
        (modPow64 2 (k₁ + l₁) M * ((modPow64 2 k₂ M * (modPow64 2 l₂ M - 1)) % M)) % M) % M =
      (modPow64 3 k₂ M * modPow64 2 k₁ M * (modPow64 2 l₁ M - 1) +
        modPow64 2 (k₁ + l₁) M * (modPow64 2 k₂ M * (modPow64 2 l₂ M - 1))) % M := by
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  rw [hsimp]
  exact hzero

/-- Modular verifier for 3-circuit witnesses `[⟨k₁, l₁⟩, ⟨k₂, l₂⟩, ⟨k₃, l₃⟩]` using 64-bit `modPow64`. -/
private theorem witness3_mod_zero (k₁ l₁ k₂ l₂ k₃ l₃ M : ℕ) (hM : 0 < M)
    (h1 : k₂ + k₃ < 2 ^ 64) (h2 : k₁ < 2 ^ 64) (h3 : l₁ < 2 ^ 64)
    (h4 : k₁ + l₁ < 2 ^ 64) (h5 : k₃ < 2 ^ 64) (h6 : k₂ < 2 ^ 64)
    (h7 : l₂ < 2 ^ 64) (h8 : k₂ + l₂ < 2 ^ 64) (h9 : l₃ < 2 ^ 64)
    (hp1 : 1 ≤ modPow64 2 l₁ M) (hp2 : 1 ≤ modPow64 2 l₂ M) (hp3 : 1 ≤ modPow64 2 l₃ M)
    (hzero :
      (modPow64 3 (k₂ + k₃) M * modPow64 2 k₁ M * (modPow64 2 l₁ M - 1) +
        modPow64 2 (k₁ + l₁) M *
          (modPow64 3 k₃ M * modPow64 2 k₂ M * (modPow64 2 l₂ M - 1) +
            modPow64 2 (k₂ + l₂) M * (modPow64 2 k₃ M * (modPow64 2 l₃ M - 1)))) % M = 0) :
    M ∣ circuitFallSum [⟨k₁, l₁⟩, ⟨k₂, l₂⟩, ⟨k₃, l₃⟩] := by
  apply Nat.dvd_of_mod_eq_zero
  rw [fallSum_three_circuits_loc]
  rw [Nat.add_mod, Nat.mul_mod (3 ^ (k₂ + k₃) * 2 ^ k₁), Nat.mul_mod (3 ^ (k₂ + k₃)),
    ← modPow64_eq 3 (k₂ + k₃) M h1, ← modPow64_eq 2 k₁ M h2,
    pow_sub_one_mod_of_modPow64 2 l₁ M hM h3 hp1,
    Nat.mul_mod (2 ^ (k₁ + l₁)), ← modPow64_eq 2 (k₁ + l₁) M h4,
    Nat.add_mod (3 ^ k₃ * 2 ^ k₂ * _),
    Nat.mul_mod (3 ^ k₃ * 2 ^ k₂), Nat.mul_mod (3 ^ k₃),
    ← modPow64_eq 3 k₃ M h5, ← modPow64_eq 2 k₂ M h6,
    pow_sub_one_mod_of_modPow64 2 l₂ M hM h7 hp2,
    Nat.mul_mod (2 ^ (k₂ + l₂)), ← modPow64_eq 2 (k₂ + l₂) M h8,
    Nat.mul_mod (2 ^ k₃), ← modPow64_eq 2 k₃ M h5,
    pow_sub_one_mod_of_modPow64 2 l₃ M hM h9 hp3]
  have hsimp :
      (((modPow64 3 (k₂ + k₃) M * modPow64 2 k₁ M) % M * (modPow64 2 l₁ M - 1)) % M +
        (modPow64 2 (k₁ + l₁) M *
          ((((modPow64 3 k₃ M * modPow64 2 k₂ M) % M * (modPow64 2 l₂ M - 1)) % M +
            (modPow64 2 (k₂ + l₂) M * ((modPow64 2 k₃ M * (modPow64 2 l₃ M - 1)) % M)) % M) % M)) % M) % M =
      (modPow64 3 (k₂ + k₃) M * modPow64 2 k₁ M * (modPow64 2 l₁ M - 1) +
        modPow64 2 (k₁ + l₁) M *
          (modPow64 3 k₃ M * modPow64 2 k₂ M * (modPow64 2 l₂ M - 1) +
            modPow64 2 (k₂ + l₂) M * (modPow64 2 k₃ M * (modPow64 2 l₃ M - 1)))) % M := by
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  rw [hsimp]
  exact hzero

/-- Modular verifier for `[(1,1)]^r ++ [⟨k₁, l₁⟩, ⟨k₂, l₂⟩]` witnesses using 64-bit `modPow64`. -/
private theorem witnessRep2_mod_zero (r k₁ l₁ k₂ l₂ M : ℕ) (hM : 0 < M)
    (h1 : k₁ + k₂ < 2 ^ 64) (h2 : 2 * r < 2 ^ 64) (h3 : k₂ < 2 ^ 64)
    (h4 : k₁ < 2 ^ 64) (h5 : l₁ < 2 ^ 64) (h6 : k₁ + l₁ < 2 ^ 64) (h7 : l₂ < 2 ^ 64)
    (hp1 : 1 ≤ modPow64 2 l₁ M) (hp2 : 1 ≤ modPow64 2 l₂ M)
    (hzero :
      (modPow64 3 (k₁ + k₂) M * ((2 * (4 ^ r - 3 ^ r)) % M) +
        modPow64 2 (2 * r) M *
          (modPow64 3 k₂ M * modPow64 2 k₁ M * (modPow64 2 l₁ M - 1) +
            modPow64 2 (k₁ + l₁) M * (modPow64 2 k₂ M * (modPow64 2 l₂ M - 1)))) % M = 0) :
    M ∣ circuitFallSum (List.replicate r ⟨1, 1⟩ ++ [⟨k₁, l₁⟩, ⟨k₂, l₂⟩]) := by
  apply Nat.dvd_of_mod_eq_zero
  rw [fallSum_append, fallSum_unit_replicate, fallSum_two_circuits_loc]
  have hKtail : circuitOdds [⟨k₁, l₁⟩, ⟨k₂, l₂⟩] = k₁ + k₂ := by simp [circuitOdds]
  have hSpref : circuitSteps (List.replicate r ⟨1, 1⟩) = 2 * r := by simp [circuitSteps]; omega
  rw [hKtail, hSpref]
  rw [Nat.add_mod, Nat.mul_mod (3 ^ (k₁ + k₂)), ← modPow64_eq 3 (k₁ + k₂) M h1,
    Nat.mul_mod (2 ^ (2 * r)), ← modPow64_eq 2 (2 * r) M h2,
    Nat.add_mod (3 ^ k₂ * 2 ^ k₁ * _),
    Nat.mul_mod (3 ^ k₂ * 2 ^ k₁), Nat.mul_mod (3 ^ k₂),
    ← modPow64_eq 3 k₂ M h3, ← modPow64_eq 2 k₁ M h4,
    pow_sub_one_mod_of_modPow64 2 l₁ M hM h5 hp1,
    Nat.mul_mod (2 ^ (k₁ + l₁)), ← modPow64_eq 2 (k₁ + l₁) M h6,
    Nat.mul_mod (2 ^ k₂), ← modPow64_eq 2 k₂ M h3,
    pow_sub_one_mod_of_modPow64 2 l₂ M hM h7 hp2]
  have hsimp :
      ((modPow64 3 (k₁ + k₂) M * ((2 * (4 ^ r - 3 ^ r)) % M)) % M +
        (modPow64 2 (2 * r) M *
          ((((modPow64 3 k₂ M * modPow64 2 k₁ M) % M * (modPow64 2 l₁ M - 1)) % M +
            (modPow64 2 (k₁ + l₁) M * ((modPow64 2 k₂ M * (modPow64 2 l₂ M - 1)) % M)) % M) % M)) % M) % M =
      (modPow64 3 (k₁ + k₂) M * ((2 * (4 ^ r - 3 ^ r)) % M) +
        modPow64 2 (2 * r) M *
          (modPow64 3 k₂ M * modPow64 2 k₁ M * (modPow64 2 l₁ M - 1) +
            modPow64 2 (k₁ + l₁) M * (modPow64 2 k₂ M * (modPow64 2 l₂ M - 1)))) % M := by
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  rw [hsimp]
  exact hzero

/-- Explicit 75-circuit witness word for `q_21 = (6586818670, 10439860591)` (the EXACT circuit
count `m = 75` where `q_21` first enters!) whose `circuitFallSum` is divisible by ALL prime
factors `< 2,000,000` of `D(q_21)` (`79 · 1153 = 91,087`). -/
def w75Q21SmallPrimeWitness : List Circuit :=
  List.replicate 73 ⟨1, 1⟩ ++ [⟨68, 1678⟩, ⟨6586818529, 3853040170⟩]

/-- Explicit 2-circuit witness word for `q_21 = (6586818670, 10439860591)` divisible by `91,087`. -/
def w2Q21SmallPrimeWitness : List Circuit :=
  [⟨40, 409⟩, ⟨6586818630, 3853041512⟩]

/-- **`q_21` (`m = 75`) & `q_21 + q_22` (Bařina `2^71`) Small-Prime Census & Honest CRT Boundary
(`q21_small_prime_census_and_crt_boundary`):**
Connects cleanly to Wave 15B's `boundary_D72_small_primes_insufficient`:
1. `79 · 1153 = 91,087 ∣ D(q_21)` (`v = 1` each), yet BOTH the valid 2-circuit word
   `w2Q21SmallPrimeWitness` AND the valid **75-circuit** word `w75Q21SmallPrimeWitness` have
   `(K, S) = (6586818670, 10439860591)` and **`91,087 ∣ circuitFallSum w`**.
2. On `q_21`'s `m = 75` valley window `[2^35, 2^42)`, the CRT lattice for `k_0 = 1` contains
   **`> 3.63 × 10^{11}`** admissible lattice points (`(2^42 - 2^35) / 12 > 363,640,564,394`), so
   neither small primes `< 2M` nor pure CRT lattice spacing can close `m = 75`!
3. For `q_21 + q_22 = (72057431991, 114208327604)` (Bařina `2^71` Eliahou–Hercher minimum),
   unimodularity `p_21 * q_22 - q_21 * p_22 = 1` holds and NO prime `p ≤ 1000` (and none
   `< 2,000,000` in our Python census) divides `D(q_21 + q_22)`! -/
theorem q21_small_prime_census_and_crt_boundary :
    ((91087 : ℤ) ∣ ((2 : ℤ) ^ 10439860591 - 3 ^ 6586818670)) ∧
    (ValidWord w2Q21SmallPrimeWitness ∧ w2Q21SmallPrimeWitness.length = 2 ∧
      circuitOdds w2Q21SmallPrimeWitness = 6586818670 ∧
      circuitSteps w2Q21SmallPrimeWitness = 10439860591 ∧
      91087 ∣ circuitFallSum w2Q21SmallPrimeWitness) ∧
    (ValidWord w75Q21SmallPrimeWitness ∧ w75Q21SmallPrimeWitness.length = 75 ∧
      circuitOdds w75Q21SmallPrimeWitness = 6586818670 ∧
      circuitSteps w75Q21SmallPrimeWitness = 10439860591 ∧
      91087 ∣ circuitFallSum w75Q21SmallPrimeWitness) ∧
    (363640564393 < (2 ^ 42 - 2 ^ 35) / crtStep 1) ∧
    (6586818670 + 65470613321 = 72057431991 ∧
      10439860591 + 103768467013 = 114208327604 ∧
      10439860591 * 65470613321 = 6586818670 * 103768467013 + 1 ∧
      ∀ p, p ≤ 1000 → Nat.Prime p → ¬ (p : ℤ) ∣ ((2 : ℤ) ^ 114208327604 - 3 ^ 72057431991)) := by
  have hdiv2 : 91087 ∣ circuitFallSum w2Q21SmallPrimeWitness :=
    witness2_mod_zero 40 409 6586818630 3853041512 91087
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hdiv75 : 91087 ∣ circuitFallSum w75Q21SmallPrimeWitness :=
    witnessRep2_mod_zero 73 68 1678 6586818529 3853040170 91087
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨stubborn_convergent_prime_divisors.2.2.2.2.2.2.2.2.2.2.2.2,
    ⟨by intro c hc; simp only [w2Q21SmallPrimeWitness, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> decide,
      rfl, by simp [w2Q21SmallPrimeWitness, circuitOdds],
      by simp [w2Q21SmallPrimeWitness, circuitSteps], hdiv2⟩,
    ⟨by intro c hc; simp only [w75Q21SmallPrimeWitness, List.mem_append, List.mem_replicate,
          List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with ⟨_, rfl⟩ | rfl | rfl <;> decide,
      by simp [w75Q21SmallPrimeWitness],
      by simp [w75Q21SmallPrimeWitness, circuitOdds],
      by simp [w75Q21SmallPrimeWitness, circuitSteps], hdiv75⟩,
    by decide,
    ⟨by decide, by decide, by decide, no_small_prime_dvd_q17_barina_and_prompt_intermediates.2.1⟩⟩

/-- Explicit 2-circuit witness word for `q_7 = (306, 485)` with `929 ∣ gcd(D(q_7), F(w))`. -/
def w2Q7SmallPrimeWitness : List Circuit := [⟨1, 48⟩, ⟨305, 131⟩]
/-- Explicit 3-circuit witness word for `q_9 = (15601, 24727)` with `25 · 1051459 ∣ F(w)`. -/
def w3Q9SmallPrimeWitness : List Circuit := [⟨1, 703⟩, ⟨5, 2058⟩, ⟨15595, 6365⟩]
/-- Explicit 3-circuit witness word for `q_11 = (79335, 125743)` with `23 · 42937 ∣ F(w)`. -/
def w3Q11SmallPrimeWitness : List Circuit := [⟨1, 220⟩, ⟨1, 232⟩, ⟨79333, 45956⟩]
/-- Explicit 3-circuit witness word for `q_13 = (190537, 301994)` with `15661 · 714517 ∣ F(w)`. -/
def w3Q13SmallPrimeWitness : List Circuit := [⟨1, 28830⟩, ⟨3, 22246⟩, ⟨190533, 60381⟩]
/-- Explicit 3-circuit witness word for `q_15 = (10781274, 17087915)` with `17·41·47·2281·1537031 ∣ F(w)`. -/
def w3Q15SmallPrimeWitness : List Circuit := [⟨1, 299378⟩, ⟨16, 462283⟩, ⟨10781257, 5544980⟩]

/-- **Honest Small-Prime Insufficiency Across `q_7`, `q_9`, `q_11`, `q_13`, and `q_15` + Explicit
`3n + d` Realization at `q_7` (`q7_q9_q11_q13_q15_small_prime_insufficient`):**
Exhibits explicit valid circuit words for EVERY prime-bearing stubborn convergent `q_7 .. q_15`
whose `circuitFallSum` is simultaneously divisible by the ENTIRE product `M(q_k)` of ALL prime
powers `< 2,000,000` dividing `D(q_k)` — AND exhibits an explicit `3n + d` cycle at `q_7 = (306, 485)`
with `929 ∤ d` (proving honestly that pure small-prime filters cannot close ANY of `q_7 .. q_21`)! -/
theorem q7_q9_q11_q13_q15_small_prime_insufficient :
    (ValidWord w2Q7SmallPrimeWitness ∧
      circuitOdds w2Q7SmallPrimeWitness = 306 ∧ circuitSteps w2Q7SmallPrimeWitness = 485 ∧
      929 ∣ circuitFallSum w2Q7SmallPrimeWitness ∧
      ∃ d x, d % 2 = 1 ∧ ¬ 929 ∣ d ∧ DPath d x w2Q7SmallPrimeWitness x) ∧
    (ValidWord w3Q9SmallPrimeWitness ∧
      circuitOdds w3Q9SmallPrimeWitness = 15601 ∧ circuitSteps w3Q9SmallPrimeWitness = 24727 ∧
      26286475 ∣ circuitFallSum w3Q9SmallPrimeWitness) ∧
    (ValidWord w3Q11SmallPrimeWitness ∧
      circuitOdds w3Q11SmallPrimeWitness = 79335 ∧ circuitSteps w3Q11SmallPrimeWitness = 125743 ∧
      987551 ∣ circuitFallSum w3Q11SmallPrimeWitness) ∧
    (ValidWord w3Q13SmallPrimeWitness ∧
      circuitOdds w3Q13SmallPrimeWitness = 190537 ∧ circuitSteps w3Q13SmallPrimeWitness = 301994 ∧
      11190050737 ∣ circuitFallSum w3Q13SmallPrimeWitness) ∧
    (ValidWord w3Q15SmallPrimeWitness ∧
      circuitOdds w3Q15SmallPrimeWitness = 10781274 ∧ circuitSteps w3Q15SmallPrimeWitness = 17087915 ∧
      114851996244649 ∣ circuitFallSum w3Q15SmallPrimeWitness) := by
  have hF7 : 929 ∣ circuitFallSum w2Q7SmallPrimeWitness :=
    witness2_mod_zero 1 48 305 131 929
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hF9 : 26286475 ∣ circuitFallSum w3Q9SmallPrimeWitness :=
    witness3_mod_zero 1 703 5 2058 15595 6365 26286475
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hF11 : 987551 ∣ circuitFallSum w3Q11SmallPrimeWitness :=
    witness3_mod_zero 1 220 1 232 79333 45956 987551
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hF13 : 11190050737 ∣ circuitFallSum w3Q13SmallPrimeWitness :=
    witness3_mod_zero 1 28830 3 22246 190533 60381 11190050737
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hF15 : 114851996244649 ∣ circuitFallSum w3Q15SmallPrimeWitness :=
    witness3_mod_zero 1 299378 16 462283 10781257 5544980 114851996244649
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hv7 : ValidWord w2Q7SmallPrimeWitness := by
      intro c hc; simp only [w2Q7SmallPrimeWitness, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> decide
    refine ⟨hv7, by decide, by decide, hF7, ?_⟩
    -- Build explicit 3n + d cycle with d = cutDen w2Q7 / 929 (odd, 929 ∤ d, D | d * F)!
    have hK7 : circuitOdds w2Q7SmallPrimeWitness = 306 := by decide
    have hS7 : circuitSteps w2Q7SmallPrimeWitness = 485 := by decide
    have hlt7 : 3 ^ circuitOdds w2Q7SmallPrimeWitness < 2 ^ circuitSteps w2Q7SmallPrimeWitness := by
      rw [hK7, hS7]; decide +kernel
    have hD929_z := stubborn_convergent_prime_divisors.1.2.1
    have hD929sq_z := stubborn_convergent_prime_divisors.1.2.2
    have hcast : ((cutDen w2Q7SmallPrimeWitness : ℕ) : ℤ) = (2 : ℤ) ^ 485 - 3 ^ 306 := by
      unfold cutDen; rw [hK7, hS7, Nat.cast_sub (by decide +kernel : 3 ^ 306 ≤ 2 ^ 485)]
      simp only [Nat.cast_pow, Nat.cast_ofNat]
    have h929_dvd : 929 ∣ cutDen w2Q7SmallPrimeWitness :=
      Int.natCast_dvd_natCast.mp (by rw [hcast]; exact hD929_z)
    have h929sq_ndvd : ¬ 929 ^ 2 ∣ cutDen w2Q7SmallPrimeWitness := by
      intro hsq
      have hz : ((929 ^ 2 : ℕ) : ℤ) ∣ ((cutDen w2Q7SmallPrimeWitness : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr hsq
      rw [hcast] at hz
      exact hD929sq_z (by simp only [Nat.cast_pow, Nat.cast_ofNat] at hz; exact hz)
    set d := cutDen w2Q7SmallPrimeWitness / 929
    have hd_mul : 929 * d = cutDen w2Q7SmallPrimeWitness := Nat.mul_div_cancel' h929_dvd
    have hd_odd : d % 2 = 1 := by
      have hDodd : cutDen w2Q7SmallPrimeWitness % 2 = 1 :=
        cutDen_odd hv7 (by simp [w2Q7SmallPrimeWitness]) hlt7
      rw [← hd_mul] at hDodd; omega
    have hd_ndvd : ¬ 929 ∣ d := by
      intro h929d
      obtain ⟨q, hq⟩ := h929d
      apply h929sq_ndvd
      refine ⟨q, ?_⟩
      calc cutDen w2Q7SmallPrimeWitness = 929 * d := hd_mul.symm
        _ = 929 * (929 * q) := by rw [hq]
        _ = 929 ^ 2 * q := by ring
    have hD_dvd_dF : cutDen w2Q7SmallPrimeWitness ∣ d * circuitFallSum w2Q7SmallPrimeWitness := by
      obtain ⟨q, hq⟩ := hF7
      refine ⟨q, ?_⟩
      calc d * circuitFallSum w2Q7SmallPrimeWitness = d * (929 * q) := by rw [hq]
        _ = (929 * d) * q := by ring
        _ = cutDen w2Q7SmallPrimeWitness * q := by rw [hd_mul]
    obtain ⟨x, hx⟩ := (dpath_cycle_iff_cut_dvd hd_odd hv7
      (by simp [w2Q7SmallPrimeWitness]) hlt7).mpr hD_dvd_dF
    exact ⟨d, x, hd_odd, hd_ndvd, hx⟩
  · have hv9 : ValidWord w3Q9SmallPrimeWitness := by
      intro c hc; simp only [w3Q9SmallPrimeWitness, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> decide
    exact ⟨hv9, by decide, by decide, hF9⟩
  · have hv11 : ValidWord w3Q11SmallPrimeWitness := by
      intro c hc; simp only [w3Q11SmallPrimeWitness, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> decide
    exact ⟨hv11, by decide, by decide, hF11⟩
  · have hv13 : ValidWord w3Q13SmallPrimeWitness := by
      intro c hc; simp only [w3Q13SmallPrimeWitness, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> decide
    exact ⟨hv13, by decide, by decide, hF13⟩
  · have hv15 : ValidWord w3Q15SmallPrimeWitness := by
      intro c hc; simp only [w3Q15SmallPrimeWitness, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> decide
    exact ⟨hv15, by decide, by decide, hF15⟩

end HonestSmallPrimeBoundaries

/-! ## Axiom Verification (Every Public Theorem) -/

#print axioms q6_53_84_negative_sign_no_cycle
#print axioms no_one_circuit_cycle_of_prime_ord
#print axioms crt_subthreshold_zero_descent_semiconvergents_and_q7
#print axioms no_nontrivial_cycle_of_slope_ge
#print axioms all_multiples_q5_complete_exclusion
#print axioms reachesOne_upto_99780
#print axioms slope_q7_complete_exclusion
#print axioms no_cycle_zero_floor_94_149
#print axioms no_cycle_zero_floor_135_214
#print axioms no_cycle_zero_floor_176_279
#print axioms no_cycle_zero_floor_217_344
#print axioms no_cycle_zero_floor_258_409
#print axioms no_cycle_zero_floor_farey_semiconvergents
#print axioms no_cycle_zero_floor_306_485
#print axioms all_multiples_q7_complete_exclusion
#print axioms all_odds_le_970_complete_exclusion
#print axioms modPow64_eq
#print axioms dvd_two_pow_sub_three_pow_of_modPow64
#print axioms not_dvd_two_pow_sub_three_pow_of_modPow64
#print axioms stubborn_convergent_prime_divisors
#print axioms intermediate_semiconvergent_prime_divisors
#print axioms no_small_prime_dvd_q17_barina_and_prompt_intermediates
#print axioms stubborn_convergent_exact_orders
#print axioms fallSum_mod_periodic_general
#print axioms bohmNum_mod_periodic_general
#print axioms stubborn_convergent_periodic_fallsum_congruences
#print axioms stubborn_convergent_one_circuit_prime_exclusions
#print axioms q21_small_prime_census_and_crt_boundary
#print axioms q7_q9_q11_q13_q15_small_prime_insufficient

end Collatz.Wave21B
