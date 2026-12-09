import Collatz.Wave13.GlobalCutCouplingAndSignAsymmetry

/-!
# Wave 14H: Global Three-Ingredient Obstructions on `F(w) mod (2^S - 3^K)` Across All `m ≥ 3` Circuits

Orthogonal to Wave 14A's Baker/pair-ceiling rows, this module attacks `F(w) mod (2^S - 3^K)`
directly for arbitrary circuit counts `m ≥ 1` (including all `m ≥ 3`), combining `d = 1`
integrality, the sign condition `3^K < 2^S`, and global multi-circuit coupling.

## Architecture

* **Section 1 — Exact `2`-adic, `3`-adic, and CRT Lattice Structure (`d = 1`):**
  - `cutDen_not_dvd_three`, `cutDen_coprime_six`: `gcd(2^S - 3^K, 6) = 1`.
  - `fallSum_two_adic_exact`: `v_2(F(w)) = k_0` unconditionally for every valid nonempty word.
  - `fallSum_append_singleton_mod_three_pow`, `fallSum_three_adic_parity`,
    `fallSum_three_adic_exact_one`: `v_3(F(w)) = 0` when `l_last` is odd, `v_3(F(w)) ≥ 1` when
    `l_last` is even, and `v_3(F(w)) = 1` when `2 ≤ k_last`, `2 ∣ l_last`, `3 ∤ l_last`.
  - `circuit_valley_mod_three`, `circuit_valley_crt`, `cut_dvd_implies_quotient_crt`:
    any `d = 1` cycle forces `q = x + 1` onto the unique CRT lattice
    `crtMinQ k_0 l_last + t * (6 * 2^k_0)`; conversely, `D ∣ F(w)` already implies those
    modular conditions automatically, so their real power is amplifying Archimedean quotient gaps.
* **Section 2 — Pillar 1: All-`m` Archimedean Quotient-Gap & CRT Exclusion Engine:**
  - `no_cycle_of_quotient_gap`, `no_cycle_of_valley_mod_gap`,
    `no_cycle_of_nontrivial_crt_gap`, `no_cycle_of_rotated_crt_gap`.
* **Section 3 — Pillar 1: Exact Infinite All-`m` Non-Cycle Families (`m ≥ 3` Arbitrary):**
  - `circuitOffset_le_two_pow_falls`, `fall_surplus_all_m_exclusion`,
    `fall_surplus_two_pow_exclusion`: exact global max-fall ceiling and sharp fall-surplus
    exclusion across all `m ≥ 1` (regardless of the other `m - 1` circuits).
  - `fallSum_contraction_bound`, `no_cycle_of_all_fall_ge_rise`: exact all-`m` contraction
    exclusions (`l_i ≥ k_i` everywhere with any non-`(1,1)` circuit kills all `m`).
  - `single_spike_all_m_exclusion`, `single_spike_k2_all_m`,
    `rotated_spike_open_gap_all_m`: explicit infinite all-`m` expansive-circuit families
    carrying `3n + d` cycles (`d > 1`) yet excluded for `d = 1` via both below-`crtMinQ`
    and open CRT-interval `(2D, 14D)` traps.
* **Section 4 — Pillar 2: Adjacent Transposition, Quadratic Reciprocity & Permutation-Invariant `F(w) mod M`:**
  - `fallSum_swap_circuits`, `swapCommutator_eq_zero_iff`, `fallSum_swap_eq_iff`,
    `cut_dvd_swap_iff`, `at_most_one_swap_cycle`: exact `2×2`-determinant transposition
    formula `F(p++[b,a]++q) - F(p++[a,b]++q) = 2^{S_p} 3^{K_q} (F([a]) D_Z([b]) - F([b]) D_Z([a]))`.
  - `dvd_cutDen_five_iff`, `dvd_cutDen_seven_iff`, `dvd_cutDen_thirteen_iff`,
    `dvd_cutDen_eleven_even_steps`, `dvd_cutDen_nineteen_parity`,
    `dvd_cutDen_seventeen_even_odds`: quadratic-reciprocity & order constraints on `p ∣ D`.
  - `single_nondiv_fall_mod_p_obstruction`: permutation-invariant single-defect prime filter.
  - `fallSum_mod_of_local_det_dvd`, `fallSum_mod_perm_invariant`,
    `mod_five_all_m_obstruction`, `mod_seven_all_m_obstruction`: master permutation-invariant
    homomorphism working even when `3^K` is arbitrarily close to `2^S`.
* **Section 5 — Pillar 3: Honest Boundary Audit Against Wave 13D's 5 Countermodels:**
  - Explicit Lean separations against `3n - 1`, `3n + 5` (`23`, `187`, `347`), `3n + 13`
    (`251`, `283`), `3n + 439` (48-circuit `4513`-cycle), and rational family `[(40,1),(1,23)]`,
    plus honest boundary theorems `boundary_reopening_convergent_close` and
    `boundary_mod_p_blindness`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
set_option Elab.async false

namespace Collatz.Wave14H

open Collatz.Theory Collatz.Wave11.ArchimedeanSignAndPadicBaker
open Collatz.Wave12.RedTeam Collatz.Wave13A

/-! ## Section 1: Exact `2`-adic, `3`-adic & CRT Lattice Structure of `D` and `F(w)` -/

section ValuationsAndCRT

/-- Total falls `∑ l_i` of a circuit word. -/
def circuitFalls (cs : List Circuit) : ℕ := (cs.map Circuit.fall).sum

theorem circuitSteps_eq_odds_add_falls (cs : List Circuit) :
    circuitSteps cs = circuitOdds cs + circuitFalls cs := by
  induction cs with
  | nil => simp [circuitSteps, circuitOdds, circuitFalls]
  | cons c cs ih =>
    simp only [circuitSteps, circuitOdds, circuitFalls, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem circuitFalls_append (a b : List Circuit) :
    circuitFalls (a ++ b) = circuitFalls a + circuitFalls b := by
  simp [circuitFalls]

theorem circuitOdds_pos_of_valid {cs : List Circuit} (v : ValidWord cs) (ne : cs ≠ []) :
    0 < circuitOdds cs := by
  obtain ⟨c, rest, rfl⟩ := List.exists_cons_of_ne_nil ne
  have hc := (v c (by simp)).1
  simp only [circuitOdds, List.map_cons, List.sum_cons]
  omega

private theorem two_pow_mod_three_ne_zero (n : ℕ) : 2 ^ n % 3 ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod]
    omega

/-- For every valid nonempty word with `3^K < 2^S`, `cutDen cs % 3 = 2^S % 3` and `3 ∤ cutDen cs`. -/
theorem cutDen_not_dvd_three {cs : List Circuit} (v : ValidWord cs) (ne : cs ≠ [])
    (hlt : 3 ^ circuitOdds cs < 2 ^ circuitSteps cs) :
    cutDen cs % 3 = 2 ^ circuitSteps cs % 3 ∧ ¬ 3 ∣ cutDen cs := by
  have hK : 0 < circuitOdds cs := circuitOdds_pos_of_valid v ne
  obtain ⟨k, hk⟩ : ∃ k, circuitOdds cs = k + 1 := ⟨circuitOdds cs - 1, by omega⟩
  have h3 : 3 ^ circuitOdds cs % 3 = 0 := by
    rw [hk, pow_succ, Nat.mul_mod]; simp
  have hadd : cutDen cs + 3 ^ circuitOdds cs = 2 ^ circuitSteps cs := by
    unfold cutDen; omega
  have hmod : cutDen cs % 3 = 2 ^ circuitSteps cs % 3 := by
    have := congrArg (· % 3) hadd
    rw [Nat.add_mod, h3, Nat.add_zero, Nat.mod_mod] at this
    exact this
  refine ⟨hmod, ?_⟩
  intro hdvd
  have h0 : cutDen cs % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  exact two_pow_mod_three_ne_zero (circuitSteps cs) (hmod.symm.trans h0)

/-- The cyclic determinant `2^S - 3^K` of any valid nonempty word is coprime to `6`. -/
theorem cutDen_coprime_six {cs : List Circuit} (v : ValidWord cs) (ne : cs ≠ [])
    (hlt : 3 ^ circuitOdds cs < 2 ^ circuitSteps cs) :
    Nat.Coprime (cutDen cs) 6 := by
  have hodd := cutDen_odd v ne hlt
  have h3 := (cutDen_not_dvd_three v ne hlt).2
  have hc2 : Nat.Coprime (cutDen cs) 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
  have hc3 : Nat.Coprime (cutDen cs) 3 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3).symm
  simpa using hc2.mul_right hc3

/-- Exact factorization of `2 ^ c.rise` out of `circuitFallSum (c :: cs)`, with odd cofactor. -/
theorem fallSum_factor_two_pow (c : Circuit) (cs : List Circuit) (hl : 0 < c.fall) :
    circuitFallSum (c :: cs) =
      2 ^ c.rise * (3 ^ circuitOdds cs * (2 ^ c.fall - 1) + 2 ^ c.fall * circuitFallSum cs) ∧
    (3 ^ circuitOdds cs * (2 ^ c.fall - 1) + 2 ^ c.fall * circuitFallSum cs) % 2 = 1 := by
  refine ⟨by simp only [circuitFallSum, pow_add]; ring, ?_⟩
  obtain ⟨l, hl'⟩ : ∃ l, c.fall = l + 1 := ⟨c.fall - 1, by omega⟩
  have h2l : 2 ^ c.fall % 2 = 0 := by rw [hl', pow_succ]; simp
  have h2ge : 1 ≤ 2 ^ c.fall := Nat.one_le_two_pow
  have hsub : (2 ^ c.fall - 1) % 2 = 1 := by omega
  have h3 : 3 ^ circuitOdds cs % 2 = 1 := by rw [Nat.pow_mod]; simp
  rw [Nat.add_mod, Nat.mul_mod, h3, hsub, Nat.mul_mod (2 ^ c.fall), h2l]
  simp

/-- **Exact `2`-adic valuation of `F(w)`:** for every valid nonempty word `c :: cs`,
`v_2(F(c :: cs)) = c.rise` unconditionally (independent of `m` and all remaining circuits). -/
theorem fallSum_two_adic_exact {c : Circuit} {cs : List Circuit} (hl : 0 < c.fall) :
    2 ^ c.rise ∣ circuitFallSum (c :: cs) ∧ ¬ 2 ^ (c.rise + 1) ∣ circuitFallSum (c :: cs) := by
  obtain ⟨heq, hodd⟩ := fallSum_factor_two_pow c cs hl
  refine ⟨⟨_, heq⟩, ?_⟩
  rw [heq, pow_succ]
  intro hdiv
  have h2 := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2 ^ c.rise) hdiv
  omega

/-- Modulo `3 ^ c.rise`, `F(p ++ [c])` depends ONLY on the final circuit `c` and total prefix steps. -/
theorem fallSum_append_singleton_mod_three_pow (p : List Circuit) (c : Circuit) :
    circuitFallSum (p ++ [c]) % 3 ^ c.rise =
      (2 ^ (circuitSteps p + c.rise) * (2 ^ c.fall - 1)) % 3 ^ c.rise := by
  rw [fallSum_append]
  have ho : circuitOdds [c] = c.rise := by simp [circuitOdds]
  have hf : circuitFallSum [c] = 2 ^ c.rise * (2 ^ c.fall - 1) := by
    simp [circuitFallSum, circuitOdds]
  rw [ho, hf, pow_add, ← Nat.mul_assoc]
  exact Nat.mul_add_mod _ _ _

private theorem two_pow_mod_three (n : ℕ) :
    (n % 2 = 0 → 2 ^ n % 3 = 1) ∧ (n % 2 = 1 → 2 ^ n % 3 = 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · intro h
      have h1 : n % 2 = 1 := by omega
      rw [pow_succ, Nat.mul_mod, ih.2 h1]
    · intro h
      have h0 : n % 2 = 0 := by omega
      rw [pow_succ, Nat.mul_mod, ih.1 h0]

/-- **Exact `3`-adic parity of `F(w)`:** `3 ∣ F(p ++ [c])` iff the last fall `c.fall` is even. -/
theorem fallSum_three_adic_parity (p : List Circuit) (c : Circuit) (hk : 0 < c.rise) :
    (c.fall % 2 = 1 → ¬ 3 ∣ circuitFallSum (p ++ [c])) ∧
    (c.fall % 2 = 0 → 3 ∣ circuitFallSum (p ++ [c])) := by
  have hmod := fallSum_append_singleton_mod_three_pow p c
  have h3dvd : 3 ∣ 3 ^ c.rise := dvd_pow_self 3 (by omega)
  have hmod3 : circuitFallSum (p ++ [c]) % 3 =
      (2 ^ (circuitSteps p + c.rise) * (2 ^ c.fall - 1)) % 3 := by
    calc
      circuitFallSum (p ++ [c]) % 3 = (circuitFallSum (p ++ [c]) % 3 ^ c.rise) % 3 :=
        (Nat.mod_mod_of_dvd _ h3dvd).symm
      _ = ((2 ^ (circuitSteps p + c.rise) * (2 ^ c.fall - 1)) % 3 ^ c.rise) % 3 := by rw [hmod]
      _ = (2 ^ (circuitSteps p + c.rise) * (2 ^ c.fall - 1)) % 3 :=
        Nat.mod_mod_of_dvd _ h3dvd
  have h1 : 1 ≤ 2 ^ c.fall := Nat.one_le_two_pow
  have h2ne := two_pow_mod_three_ne_zero (circuitSteps p + c.rise)
  constructor
  · intro hodd hdvd
    have h0 : circuitFallSum (p ++ [c]) % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [hmod3, Nat.mul_mod] at h0
    have hf2 : 2 ^ c.fall % 3 = 2 := (two_pow_mod_three c.fall).2 hodd
    have hsub : (2 ^ c.fall - 1) % 3 = 1 := by omega
    rw [hsub, Nat.mul_one, Nat.mod_mod] at h0
    exact h2ne h0
  · intro heven
    apply Nat.dvd_of_mod_eq_zero
    rw [hmod3, Nat.mul_mod]
    have hf1 : 2 ^ c.fall % 3 = 1 := (two_pow_mod_three c.fall).1 heven
    have hsub : (2 ^ c.fall - 1) % 3 = 0 := by omega
    rw [hsub, Nat.mul_zero, Nat.zero_mod]

private theorem two_pow_mod_nine_of_even (l : ℕ) (he : l % 2 = 0) (h3 : l % 3 ≠ 0) :
    (2 ^ l - 1) % 9 = 3 ∨ (2 ^ l - 1) % 9 = 6 := by
  have hmod6 : l % 6 = 2 ∨ l % 6 = 4 := by omega
  have h26 : 2 ^ 6 % 9 = 1 := by decide
  have hpow : 2 ^ l % 9 = 2 ^ (l % 6) % 9 := by
    have hl : l = 6 * (l / 6) + l % 6 := (Nat.div_add_mod l 6).symm
    conv_lhs => rw [hl]
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, h26, one_pow, Nat.one_mod, Nat.one_mul,
      Nat.mod_mod]
  have h1 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  rcases hmod6 with h | h
  · rw [h] at hpow
    have h4 : 2 ^ l % 9 = 4 := by simpa using hpow
    left; omega
  · rw [h] at hpow
    have h7 : 2 ^ l % 9 = 7 := by simpa using hpow
    right; omega

private theorem two_pow_mod_nine_coprime (n : ℕ) : (2 ^ n % 9) % 3 ≠ 0 := by
  have h := two_pow_mod_three_ne_zero n
  rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)]
  exact h

/-- **Exact `v_3(F(w)) = 1` criterion:** when `2 ≤ c.rise`, `2 ∣ c.fall`, and `3 ∤ c.fall`,
`3` divides `F(p ++ [c])` to the exact first power (`v_3(F(w)) = 1`). -/
theorem fallSum_three_adic_exact_one (p : List Circuit) (c : Circuit)
    (hk : 2 ≤ c.rise) (he : c.fall % 2 = 0) (h3 : c.fall % 3 ≠ 0) :
    3 ∣ circuitFallSum (p ++ [c]) ∧ ¬ 9 ∣ circuitFallSum (p ++ [c]) := by
  refine ⟨(fallSum_three_adic_parity p c (by omega)).2 he, ?_⟩
  have h9dvd : 9 ∣ 3 ^ c.rise := by
    have : 3 ^ 2 ∣ 3 ^ c.rise := Nat.pow_dvd_pow 3 hk
    simpa using this
  have hmod := fallSum_append_singleton_mod_three_pow p c
  have hmod9 : circuitFallSum (p ++ [c]) % 9 =
      (2 ^ (circuitSteps p + c.rise) * (2 ^ c.fall - 1)) % 9 := by
    calc
      circuitFallSum (p ++ [c]) % 9 = (circuitFallSum (p ++ [c]) % 3 ^ c.rise) % 9 :=
        (Nat.mod_mod_of_dvd _ h9dvd).symm
      _ = ((2 ^ (circuitSteps p + c.rise) * (2 ^ c.fall - 1)) % 3 ^ c.rise) % 9 := by rw [hmod]
      _ = (2 ^ (circuitSteps p + c.rise) * (2 ^ c.fall - 1)) % 9 :=
        Nat.mod_mod_of_dvd _ h9dvd
  intro hdvd
  have h0 : circuitFallSum (p ++ [c]) % 9 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [hmod9, Nat.mul_mod] at h0
  have h2c := two_pow_mod_nine_coprime (circuitSteps p + c.rise)
  rcases two_pow_mod_nine_of_even c.fall he h3 with hsub | hsub <;>
    (rw [hsub] at h0; omega)

/-- In any closed `CircuitPath x (p ++ [c]) x`, the final circuit `c` locks `x mod 3` completely:
`3 ∤ x`, with `x + 1 ≡ 2 (mod 3)` for odd `c.fall` and `x + 1 ≡ 0 (mod 3)` for even `c.fall`. -/
theorem circuit_valley_mod_three {x : ℕ} {p : List Circuit} {c : Circuit}
    (hp : CircuitPath x (p ++ [c]) x) :
    ¬ 3 ∣ x ∧
    (c.fall % 2 = 1 → (x + 1) % 3 = 2) ∧
    (c.fall % 2 = 0 → (x + 1) % 3 = 0) := by
  have dp : DPath 1 x (p ++ [c]) x := dpath_one_iff.mpr hp
  obtain ⟨y, _, pc⟩ := dpath_split p dp
  cases pc with
  | cons fc tail =>
    cases tail with
    | nil =>
      obtain ⟨a, hk, _, _, hy, _⟩ := fc
      obtain ⟨k, hk'⟩ : ∃ k, c.rise = k + 1 := ⟨c.rise - 1, by omega⟩
      have h3 : (2 ^ c.fall * x + 1) % 3 = 0 := by
        rw [hy, hk', pow_succ, Nat.mul_assoc, Nat.mul_mod]; simp
      rw [Nat.add_mod, Nat.mul_mod] at h3
      refine ⟨?_, ?_, ?_⟩
      · intro hdvd
        have hx0 : x % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
        rw [hx0, Nat.mul_zero, Nat.zero_mod] at h3
        omega
      · intro hodd
        have h2 : 2 ^ c.fall % 3 = 2 := (two_pow_mod_three c.fall).2 hodd
        rw [h2] at h3
        omega
      · intro heven
        have h2 : 2 ^ c.fall % 3 = 1 := (two_pow_mod_three c.fall).1 heven
        rw [h2] at h3
        omega

/-- **Exact CRT Valley Lattice (`d = 1`, all `m ≥ 1`):**
combining `2`-adic rise locking at the first circuit `c₀` and `3`-adic fall locking at the
last circuit `c_last`, the cofactor `a₀ = (x + 1) / 2^{k₀}` lies in a unique residue class
modulo `6` (`3` if `l_last` even, `1` if `l_last, k₀` both odd, `5` if `l_last` odd, `k₀` even). -/
theorem circuit_valley_crt {x : ℕ} {c₀ c_last : Circuit} {rest p : List Circuit}
    (hp : CircuitPath x (c₀ :: rest) x) (hlast : c₀ :: rest = p ++ [c_last]) :
    ∃ a₀ : ℕ, x + 1 = 2 ^ c₀.rise * a₀ ∧ a₀ % 2 = 1 ∧
      (c_last.fall % 2 = 0 → a₀ % 6 = 3) ∧
      (c_last.fall % 2 = 1 → c₀.rise % 2 = 1 → a₀ % 6 = 1) ∧
      (c_last.fall % 2 = 1 → c₀.rise % 2 = 0 → a₀ % 6 = 5) := by
  have dp : DPath 1 x (c₀ :: rest) x := dpath_one_iff.mpr hp
  cases dp with
  | cons f0 _ =>
    obtain ⟨a₀, _, hl0, hx, hy0, _⟩ := f0
    have haodd : a₀ % 2 = 1 := dfits_cofactor_odd (d := 1) (by decide) hl0 hy0
    have hp' : CircuitPath x (p ++ [c_last]) x := hlast ▸ hp
    obtain ⟨_, hm_odd, hm_even⟩ := circuit_valley_mod_three hp'
    refine ⟨a₀, hx, haodd, ?_, ?_, ?_⟩
    · intro he
      have h0 : (2 ^ c₀.rise * a₀) % 3 = 0 := hx ▸ hm_even he
      rw [Nat.mul_mod] at h0
      have h2ne := two_pow_mod_three_ne_zero c₀.rise
      have h2cases : 2 ^ c₀.rise % 3 = 1 ∨ 2 ^ c₀.rise % 3 = 2 := by omega
      rcases h2cases with h | h <;> (rw [h] at h0; omega)
    · intro ho hkodd
      have h2 : (2 ^ c₀.rise * a₀) % 3 = 2 := hx ▸ hm_odd ho
      rw [Nat.mul_mod, (two_pow_mod_three c₀.rise).2 hkodd] at h2
      omega
    · intro ho hkeven
      have h2 : (2 ^ c₀.rise * a₀) % 3 = 2 := hx ▸ hm_odd ho
      rw [Nat.mul_mod, (two_pow_mod_three c₀.rise).1 hkeven] at h2
      omega

/-- **Automaticity of modular quotient constraints:** whenever `cutDen w ∣ circuitFallSum w`
for a valid nonempty word `w` with `3^K < 2^S`, the exact quotient `q = F(w) / D`
AUTOMATICALLY satisfies `v_2(q) = c₀.rise` and `q % 3 ≠ 1` (in fact the exact residue
determined by `c_last.fall % 2`). Thus modular constraints on `q` add zero new divisibility
conditions beyond `D ∣ F(w)`, while amplifying Archimedean quotient gaps by a factor `≥ 3·2^{k₀-1}`. -/
theorem cut_dvd_implies_quotient_crt {c₀ c_last : Circuit} {rest p : List Circuit}
    (hlast : c₀ :: rest = p ++ [c_last])
    (v : ValidWord (c₀ :: rest))
    (hlt : 3 ^ circuitOdds (c₀ :: rest) < 2 ^ circuitSteps (c₀ :: rest))
    (hdvd : cutDen (c₀ :: rest) ∣ circuitFallSum (c₀ :: rest)) :
    let q := circuitFallSum (c₀ :: rest) / cutDen (c₀ :: rest)
    2 ^ c₀.rise ∣ q ∧ ¬ 2 ^ (c₀.rise + 1) ∣ q ∧ q % 3 ≠ 1 := by
  intro q
  obtain ⟨x, hp⟩ := (circuit_cycle_iff_cut_dvd v (by simp) hlt).mpr hdvd
  have hid := all_cuts_identity (a := []) (b := c₀ :: rest)
    (dpath_one_iff.mpr hp) (.nil x) (by decide) (by simp)
  simp only [List.nil_append, List.append_nil, one_mul] at hid
  have hDpos : 0 < cutDen (c₀ :: rest) := by unfold cutDen; omega
  have hq : q = x + 1 := by
    have : cutDen (c₀ :: rest) * q = cutDen (c₀ :: rest) * (x + 1) := by
      rw [Nat.mul_div_cancel' hdvd, hid]
    exact Nat.eq_of_mul_eq_mul_left hDpos this
  obtain ⟨a₀, hx, haodd, heven, hodd1, hodd0⟩ := circuit_valley_crt hp hlast
  rw [hq]
  refine ⟨⟨a₀, hx⟩, ?_, ?_⟩
  · rw [hx, pow_succ]
    intro hdiv
    have := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2 ^ c₀.rise) hdiv
    omega
  · have hp' : CircuitPath x (p ++ [c_last]) x := hlast ▸ hp
    obtain ⟨_, hm_odd, hm_even⟩ := circuit_valley_mod_three hp'
    by_cases hpar : c_last.fall % 2 = 0
    · have := hm_even hpar; omega
    · have := hm_odd (by omega); omega

end ValuationsAndCRT

/-! ## Section 2: Pillar 1 — All-`m` Archimedean Quotient-Gap & CRT Exclusion Engine -/

section QuotientGapEngine

/-- Minimum CRT-admissible quotient `q = x + 1` for a `d = 1` cycle with first rise `k₀` and
last fall `l_last`. -/
def crtMinQ (k₀ l_last : ℕ) : ℕ :=
  if l_last % 2 = 0 then 3 * 2 ^ k₀
  else if k₀ % 2 = 1 then 2 ^ k₀
  else 5 * 2 ^ k₀

/-- Spacing between consecutive CRT-admissible quotients `q = x + 1`: always `6 · 2^{k₀}`. -/
def crtStep (k₀ : ℕ) : ℕ := 6 * 2 ^ k₀

/-- Every `d = 1` cycle valley satisfies `x + 1 = crtMinQ k₀ l_last + t * crtStep k₀`. -/
theorem circuit_quotient_on_crt_lattice {x : ℕ} {c₀ c_last : Circuit} {rest p : List Circuit}
    (hp : CircuitPath x (c₀ :: rest) x) (hlast : c₀ :: rest = p ++ [c_last]) :
    ∃ t : ℕ, x + 1 = crtMinQ c₀.rise c_last.fall + t * crtStep c₀.rise := by
  obtain ⟨a₀, hx, _, heven, hodd1, hodd0⟩ := circuit_valley_crt hp hlast
  unfold crtMinQ crtStep
  by_cases hl : c_last.fall % 2 = 0
  · simp only [hl, ↓reduceIte]
    have ha := heven hl
    let t := a₀ / 6
    have hq : a₀ = 3 + 6 * t := by dsimp [t]; omega
    refine ⟨t, ?_⟩
    rw [hx, hq]; ring
  · simp only [hl, ↓reduceIte]
    have hl1 : c_last.fall % 2 = 1 := by omega
    by_cases hk : c₀.rise % 2 = 1
    · simp only [hk, ↓reduceIte]
      have ha := hodd1 hl1 hk
      let t := a₀ / 6
      have hq : a₀ = 1 + 6 * t := by dsimp [t]; omega
      refine ⟨t, ?_⟩
      rw [hx, hq]; ring
    · simp only [hk, ↓reduceIte]
      have hk0 : c₀.rise % 2 = 0 := by omega
      have ha := hodd0 hl1 hk0
      let t := a₀ / 6
      have hq : a₀ = 5 + 6 * t := by dsimp [t]; omega
      refine ⟨t, ?_⟩
      rw [hx, hq]; ring

/-- A closed path starting at `x = 1` must consist solely of trivial `(1, 1)` circuits. -/
theorem circuitPath_one_eq_trivial {cs : List Circuit} (hp : CircuitPath 1 cs 1) :
    ∀ c ∈ cs, c = ⟨1, 1⟩ := by
  have hnext : ∀ {cs' : List Circuit}, CircuitPath 1 cs' 1 → ∀ c ∈ cs', c = ⟨1, 1⟩ := by
    intro cs' hp'
    induction cs' with
    | nil => intro c hc; simp at hc
    | cons c rest ih =>
      cases hp' with
      | @cons _ y _ c rest fc tail =>
        obtain ⟨a, hk, hl, hx, hy, hyodd⟩ := fc
        have ha : a ≥ 1 := by
          rcases Nat.eq_zero_or_pos a with rfl | h
          · simp at hx
          · exact h
        have hk1 : c.rise = 1 := by
          by_contra hne
          have : 2 ^ c.rise ≥ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ c.rise)
          nlinarith
        have ha1 : a = 1 := by rw [hk1] at hx; omega
        rw [hk1, ha1] at hy
        have hl1 : c.fall = 1 := by
          by_contra hne
          have : 2 ^ c.fall ≥ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ c.fall)
          have hypos : 1 ≤ y := by omega
          nlinarith
        have hy1 : y = 1 := by rw [hl1] at hy; omega
        subst hy1
        intro c' hc'
        rcases List.mem_cons.mp hc' with rfl | hmem
        · cases c'; simp only [Circuit.mk.injEq] at *; exact ⟨hk1, hl1⟩
        · exact ih tail c' hmem
  exact hnext hp

/-- Any nontrivial cycle (`1 < x`) with `k₀ = 1` and odd `l_last` satisfies `14 ≤ x + 1`. -/
theorem circuit_nontrivial_quotient_lower {x : ℕ} {c₀ c_last : Circuit} {rest p : List Circuit}
    (hp : CircuitPath x (c₀ :: rest) x) (hlast : c₀ :: rest = p ++ [c_last])
    (hnt : 1 < x) (hk1 : c₀.rise = 1) (hl1 : c_last.fall % 2 = 1) :
    14 ≤ x + 1 := by
  obtain ⟨t, ht⟩ := circuit_quotient_on_crt_lattice hp hlast
  have hmin : crtMinQ c₀.rise c_last.fall = 2 := by
    unfold crtMinQ; simp [hk1, hl1]
  have hstep : crtStep c₀.rise = 12 := by unfold crtStep; rw [hk1]; norm_num
  rw [hmin, hstep] at ht
  omega

/-- **All-`m` Open Quotient-Gap Exclusion (`no_cycle_of_quotient_gap`):**
if `D · a < F(w) < D · b` and no integer `q ∈ (a, b)` satisfies `v_2(q) = k₀` and `q % 3 ≠ 1`,
then `w` carries NO positive `d = 1` cycle (for ANY `m ≥ 1`). -/
theorem no_cycle_of_quotient_gap {c₀ c_last : Circuit} {rest p : List Circuit} {a b : ℕ}
    (hlast : c₀ :: rest = p ++ [c_last])
    (hlt : 3 ^ circuitOdds (c₀ :: rest) < 2 ^ circuitSteps (c₀ :: rest))
    (hlo : cutDen (c₀ :: rest) * a < circuitFallSum (c₀ :: rest))
    (hhi : circuitFallSum (c₀ :: rest) < cutDen (c₀ :: rest) * b)
    (hgap : ∀ q, a < q → q < b → 2 ^ c₀.rise ∣ q → ¬ 2 ^ (c₀.rise + 1) ∣ q → q % 3 = 1) :
    ¬ ∃ x, CircuitPath x (c₀ :: rest) x := by
  rintro ⟨x, hp⟩
  have dp : DPath 1 x (c₀ :: rest) x := dpath_one_iff.mpr hp
  have hid := all_cuts_identity (a := []) (b := c₀ :: rest) dp (.nil x) (by decide) (by simp)
  simp only [List.nil_append, List.append_nil, one_mul] at hid
  have hDpos : 0 < cutDen (c₀ :: rest) := by unfold cutDen; omega
  have hlt1 : a < x + 1 := by nlinarith
  have hlt2 : x + 1 < b := by nlinarith
  have v := dpath_valid dp
  have hdvd : cutDen (c₀ :: rest) ∣ circuitFallSum (c₀ :: rest) := ⟨x + 1, hid.symm⟩
  have hcrt := cut_dvd_implies_quotient_crt hlast v hlt hdvd
  have hq : circuitFallSum (c₀ :: rest) / cutDen (c₀ :: rest) = x + 1 := by
    have : cutDen (c₀ :: rest) * (circuitFallSum (c₀ :: rest) / cutDen (c₀ :: rest)) =
        cutDen (c₀ :: rest) * (x + 1) := by
      rw [Nat.mul_div_cancel' hdvd, hid]
    exact Nat.eq_of_mul_eq_mul_left hDpos this
  rw [hq] at hcrt
  exact hcrt.2.2 (hgap (x + 1) hlt1 hlt2 hcrt.1 hcrt.2.1)

/-- **All-`m` CRT Lattice-Interval Exclusion (`no_cycle_of_valley_mod_gap`):**
if `F(w) < crtMinQ k₀ l_last * D`, OR `F(w)` lies strictly between two consecutive CRT lattice
multiples `(crtMinQ + t·crtStep)·D` and `(crtMinQ + (t+1)·crtStep)·D`, then `w` carries NO
positive `d = 1` cycle (unconditionally for ALL `m ≥ 1`, with zero Baker bounds). -/
theorem no_cycle_of_valley_mod_gap {c₀ c_last : Circuit} {rest p : List Circuit}
    (hlast : c₀ :: rest = p ++ [c_last])
    (hgap : circuitFallSum (c₀ :: rest) < crtMinQ c₀.rise c_last.fall * cutDen (c₀ :: rest) ∨
      ∃ t : ℕ,
        (crtMinQ c₀.rise c_last.fall + t * crtStep c₀.rise) * cutDen (c₀ :: rest) <
          circuitFallSum (c₀ :: rest) ∧
        circuitFallSum (c₀ :: rest) <
          (crtMinQ c₀.rise c_last.fall + (t + 1) * crtStep c₀.rise) * cutDen (c₀ :: rest)) :
    ¬ ∃ x, CircuitPath x (c₀ :: rest) x := by
  rintro ⟨x, hp⟩
  have dp : DPath 1 x (c₀ :: rest) x := dpath_one_iff.mpr hp
  have hid := all_cuts_identity (a := []) (b := c₀ :: rest) dp (.nil x) (by decide) (by simp)
  simp only [List.nil_append, List.append_nil, one_mul] at hid
  obtain ⟨s, hs⟩ := circuit_quotient_on_crt_lattice hp hlast
  have hDpos : 0 < cutDen (c₀ :: rest) := by
    have := dpath_sign (d := 1) (by decide) dp (by simp)
    unfold cutDen; omega
  have hF : circuitFallSum (c₀ :: rest) =
      (crtMinQ c₀.rise c_last.fall + s * crtStep c₀.rise) * cutDen (c₀ :: rest) := by
    rw [← hid, hs, Nat.mul_comm]
  rcases hgap with hlo | ⟨t, h1, h2⟩
  · rw [hF] at hlo
    have hle : crtMinQ c₀.rise c_last.fall ≤ crtMinQ c₀.rise c_last.fall + s * crtStep c₀.rise :=
      Nat.le_add_right _ _
    have := Nat.mul_le_mul_right (cutDen (c₀ :: rest)) hle
    omega
  · rw [hF] at h1 h2
    have hlt1 := Nat.lt_of_mul_lt_mul_right h1
    have hlt2 := Nat.lt_of_mul_lt_mul_right h2
    have hstep_pos : 0 < crtStep c₀.rise := by unfold crtStep; positivity
    have : t * crtStep c₀.rise < s * crtStep c₀.rise := by omega
    have : s * crtStep c₀.rise < (t + 1) * crtStep c₀.rise := by omega
    have hs1 : t < s := Nat.lt_of_mul_lt_mul_right (by omega)
    have hs2 : s < t + 1 := Nat.lt_of_mul_lt_mul_right (by omega)
    omega

/-- Nontrivial CRT gap exclusion: if `w` contains a circuit `≠ (1, 1)`, `k₀ = 1`, `l_last` is odd,
and `F(w) < 14 * D`, then `w` carries NO positive `d = 1` cycle. -/
theorem no_cycle_of_nontrivial_crt_gap {c₀ c_last : Circuit} {rest p : List Circuit}
    (hlast : c₀ :: rest = p ++ [c_last])
    (hnt : ∃ c ∈ c₀ :: rest, c ≠ ⟨1, 1⟩)
    (hk1 : c₀.rise = 1) (hl1 : c_last.fall % 2 = 1)
    (hhi : circuitFallSum (c₀ :: rest) < 14 * cutDen (c₀ :: rest)) :
    ¬ ∃ x, CircuitPath x (c₀ :: rest) x := by
  rintro ⟨x, hp⟩
  have dp : DPath 1 x (c₀ :: rest) x := dpath_one_iff.mpr hp
  have hid := all_cuts_identity (a := []) (b := c₀ :: rest) dp (.nil x) (by decide) (by simp)
  simp only [List.nil_append, List.append_nil, one_mul] at hid
  have hxne0 : x ≠ 0 := by
    have hodd : x % 2 = 1 := by
      have hp' : CircuitPath x (p ++ [c_last]) x := hlast ▸ hp
      obtain ⟨y, _, pc⟩ := dpath_split p (dpath_one_iff.mpr hp')
      cases pc with
      | cons fc tail => cases tail with | nil => exact fc.choose_spec.2.2.2.2
    omega
  have hxgt1 : 1 < x := by
    rcases Nat.lt_or_eq_of_le (by omega : 1 ≤ x) with h | h
    · exact h
    · subst h
      obtain ⟨c, hc, hne⟩ := hnt
      exact absurd (circuitPath_one_eq_trivial hp c hc) hne
  have h14 := circuit_nontrivial_quotient_lower hp hlast hxgt1 hk1 hl1
  have hle : 14 * cutDen (c₀ :: rest) ≤ cutDen (c₀ :: rest) * (x + 1) := by nlinarith
  rw [hid] at hle
  omega

/-- **All-cuts rotation lift:** if ANY cyclic rotation `b ++ a` of `a ++ b` fails to carry a
`d = 1` cycle (e.g., via a CRT gap at the cut with largest `k_i`), then `a ++ b` carries none. -/
theorem no_cycle_of_rotated {a b : List Circuit}
    (hrot : ¬ ∃ y, CircuitPath y (b ++ a) y) :
    ¬ ∃ x, CircuitPath x (a ++ b) x := by
  rintro ⟨x, hp⟩
  obtain ⟨y, _, pr⟩ := dpath_rotate (dpath_one_iff.mpr hp)
  exact hrot ⟨y, dpath_one_iff.mp pr⟩

end QuotientGapEngine

/-! ## Section 3: Pillar 1 — Exact Infinite All-`m` Non-Cycle Families (`m ≥ 3` Arbitrary) -/

section AllMFamilies

private theorem offset_combine_step (k K' : ℕ) :
    3 ^ K' * (3 ^ k - 2 ^ k) + 2 ^ k * (3 ^ K' - 2 ^ K') = 3 ^ (k + K') - 2 ^ (k + K') := by
  have h1 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide : 2 ≤ 3) k
  have h2 : 2 ^ K' ≤ 3 ^ K' := Nat.pow_le_pow_left (by decide : 2 ≤ 3) K'
  have h3 : 2 ^ (k + K') ≤ 3 ^ (k + K') := Nat.pow_le_pow_left (by decide : 2 ≤ 3) (k + K')
  zify [h1, h2, h3]
  rw [pow_add, pow_add]
  ring

/-- **Exact Global Offset Ceiling (all `m ≥ 1`):**
for any prefix `p` and final circuit `c`,
`circuitOffset (p ++ [c]) ≤ 2^(∑_{c' ∈ p} c'.fall) * (3^K - 2^K)`.
Equality holds for every 1-circuit word (`p = []`). -/
theorem circuitOffset_le_two_pow_falls (p : List Circuit) (c : Circuit) :
    circuitOffset (p ++ [c]) ≤
      2 ^ circuitFalls p * (3 ^ circuitOdds (p ++ [c]) - 2 ^ circuitOdds (p ++ [c])) := by
  induction p with
  | nil =>
    simp [circuitOffset, circuitFalls, circuitOdds]
  | cons a p' ih =>
    have hK : circuitOdds (a :: (p' ++ [c])) = a.rise + circuitOdds (p' ++ [c]) := rfl
    have hF : circuitFalls (a :: p') = a.fall + circuitFalls p' := rfl
    simp only [List.cons_append, circuitOffset]
    rw [hK, hF, pow_add 2 a.fall (circuitFalls p')]
    have hstep1 : 2 ^ (a.rise + a.fall) * circuitOffset (p' ++ [c]) ≤
        2 ^ (a.rise + a.fall) *
          (2 ^ circuitFalls p' * (3 ^ circuitOdds (p' ++ [c]) - 2 ^ circuitOdds (p' ++ [c]))) :=
      Nat.mul_le_mul_left _ ih
    have h1le : 1 ≤ 2 ^ a.fall * 2 ^ circuitFalls p' := by
      have : 0 < 2 ^ a.fall * 2 ^ circuitFalls p' := by positivity
      omega
    have hstep2 : 3 ^ circuitOdds (p' ++ [c]) * (3 ^ a.rise - 2 ^ a.rise) ≤
        (2 ^ a.fall * 2 ^ circuitFalls p') *
          (3 ^ circuitOdds (p' ++ [c]) * (3 ^ a.rise - 2 ^ a.rise)) :=
      Nat.le_mul_of_pos_left _ h1le
    calc
      3 ^ circuitOdds (p' ++ [c]) * (3 ^ a.rise - 2 ^ a.rise) +
          2 ^ (a.rise + a.fall) * circuitOffset (p' ++ [c])
        ≤ (2 ^ a.fall * 2 ^ circuitFalls p') *
            (3 ^ circuitOdds (p' ++ [c]) * (3 ^ a.rise - 2 ^ a.rise)) +
          2 ^ (a.rise + a.fall) *
            (2 ^ circuitFalls p' * (3 ^ circuitOdds (p' ++ [c]) - 2 ^ circuitOdds (p' ++ [c]))) :=
          Nat.add_le_add hstep2 hstep1
      _ = (2 ^ a.fall * 2 ^ circuitFalls p') *
            (3 ^ circuitOdds (p' ++ [c]) * (3 ^ a.rise - 2 ^ a.rise) +
             2 ^ a.rise * (3 ^ circuitOdds (p' ++ [c]) - 2 ^ circuitOdds (p' ++ [c]))) := by
          rw [pow_add 2 a.rise a.fall]; ring
      _ = (2 ^ a.fall * 2 ^ circuitFalls p') *
            (3 ^ (a.rise + circuitOdds (p' ++ [c])) - 2 ^ (a.rise + circuitOdds (p' ++ [c]))) := by
          rw [offset_combine_step]

/-- **Sharp Global Fall-Surplus Exclusion (`fall_surplus_all_m_exclusion`, all `m ≥ 1`):**
if ANY single circuit `c` inside a valid word `w = a ++ [c] ++ b` has fall large enough that
`2^(S - K - c.fall) * (3^K - 2^K) < 2^S - 3^K`, then `w` carries NO positive `d = 1` cycle —
unconditionally across ALL `m ≥ 1` with zero Baker bounds. -/
theorem fall_surplus_all_m_exclusion {a b : List Circuit} {c : Circuit}
    (hsurp : 2 ^ circuitFalls (b ++ a) *
        (3 ^ circuitOdds (a ++ [c] ++ b) - 2 ^ circuitOdds (a ++ [c] ++ b)) <
      cutDen (a ++ [c] ++ b)) :
    ¬ ∃ x, CircuitPath x (a ++ [c] ++ b) x := by
  have heq : a ++ [c] ++ b = (a ++ [c]) ++ b := by simp
  rw [heq]
  apply no_cycle_of_rotated (a := a ++ [c]) (b := b)
  rintro ⟨y, hp⟩
  have hrot : b ++ (a ++ [c]) = (b ++ a) ++ [c] := by simp
  rw [hrot] at hp
  have hfund := hp.fundamental
  have hceil := circuitOffset_le_two_pow_falls (b ++ a) c
  have hK : circuitOdds ((b ++ a) ++ [c]) = circuitOdds (a ++ [c] ++ b) := by
    simp [circuitOdds]; ring
  have hS : circuitSteps ((b ++ a) ++ [c]) = circuitSteps (a ++ [c] ++ b) := by
    simp [circuitSteps]; ring
  have hD : cutDen ((b ++ a) ++ [c]) = cutDen (a ++ [c] ++ b) := by
    unfold cutDen; rw [hK, hS]
  have hyodd : y % 2 = 1 := by
    obtain ⟨_, _, pc⟩ := dpath_split (b ++ a) (dpath_one_iff.mpr hp)
    cases pc with
    | cons fc tail => cases tail with | nil => exact fc.choose_spec.2.2.2.2
  have hypos : 1 ≤ y := by omega
  have h1 : cutDen ((b ++ a) ++ [c]) ≤ circuitOffset ((b ++ a) ++ [c]) := by
    unfold cutDen
    calc
      2 ^ circuitSteps ((b ++ a) ++ [c]) - 3 ^ circuitOdds ((b ++ a) ++ [c])
        ≤ (2 ^ circuitSteps ((b ++ a) ++ [c]) - 3 ^ circuitOdds ((b ++ a) ++ [c])) * y :=
          Nat.le_mul_of_pos_right _ hypos
      _ = circuitOffset ((b ++ a) ++ [c]) := hfund
  rw [hD] at h1
  rw [hK] at hceil
  omega

/-- **Simple Global Fall-Surplus Corollary (`all m ≥ 1`):**
if ANY single circuit `c` in `w = a ++ [c] ++ b` satisfies `2 * 3^K ≤ 2^(K + c.fall)`,
then `w` carries NO `d = 1` cycle regardless of `m` and regardless of all other `m - 1` circuits. -/
theorem fall_surplus_two_pow_exclusion {a b : List Circuit} {c : Circuit}
    (hbig : 2 * 3 ^ circuitOdds (a ++ [c] ++ b) ≤ 2 ^ (circuitOdds (a ++ [c] ++ b) + c.fall)) :
    ¬ ∃ x, CircuitPath x (a ++ [c] ++ b) x := by
  apply fall_surplus_all_m_exclusion
  set K := circuitOdds (a ++ [c] ++ b)
  set S := circuitSteps (a ++ [c] ++ b)
  set Fba := circuitFalls (b ++ a)
  have hS : S = Fba + (K + c.fall) := by
    have h1 := circuitSteps_eq_odds_add_falls (a ++ [c] ++ b)
    have h2 : circuitFalls (a ++ [c] ++ b) = Fba + c.fall := by
      simp [Fba, circuitFalls]; ring
    omega
  have h2pow : 2 ^ S = 2 ^ Fba * 2 ^ (K + c.fall) := by rw [hS, pow_add]
  have h2Kpos : 0 < 2 ^ K := by positivity
  have h3Kge : 2 ^ K ≤ 3 ^ K := Nat.pow_le_pow_left (by decide : 2 ≤ 3) K
  have h2Fpos : 0 < 2 ^ Fba := by positivity
  have hmul : 2 ^ Fba * (2 * 3 ^ K) ≤ 2 ^ S := by
    rw [h2pow]; exact Nat.mul_le_mul_left _ hbig
  have h23 : 2 ^ Fba * (2 * 3 ^ K) = 2 * (2 ^ Fba * 3 ^ K) := by ring
  have hlt : 2 ^ Fba * (3 ^ K - 2 ^ K) < 2 ^ Fba * 3 ^ K :=
    Nat.mul_lt_mul_of_pos_left (by omega) h2Fpos
  have h1le : 1 ≤ 2 ^ Fba := h2Fpos
  have h3le : 3 ^ K ≤ 2 ^ Fba * 3 ^ K := Nat.le_mul_of_pos_left _ h1le
  unfold cutDen
  change 2 ^ Fba * (3 ^ K - 2 ^ K) < 2 ^ S - 3 ^ K
  omega

/-- **All-`m` General Contraction Bound:**
for any `M ≥ 2`, if every circuit `c ∈ w` satisfies `M * 3^k ≤ (M - 1) * 2^(k+l) + 2^k`,
then `F(w) + M * 3^K ≤ M * 2^S`. -/
theorem fallSum_contraction_le (M : ℕ) (hM : 2 ≤ M) :
    ∀ (w : List Circuit),
      (∀ c ∈ w, M * 3 ^ c.rise ≤ (M - 1) * 2 ^ (c.rise + c.fall) + 2 ^ c.rise) →
      circuitFallSum w + M * 3 ^ circuitOdds w ≤ M * 2 ^ circuitSteps w
  | [], _ => by simp [circuitFallSum, circuitOdds, circuitSteps]
  | c :: cs, hall => by
    have hc := hall c (by simp)
    have ih := fallSum_contraction_le M hM cs (fun c' hc' => hall c' (by simp [hc']))
    have hS : circuitSteps (c :: cs) = (c.rise + c.fall) + circuitSteps cs := rfl
    have hK : circuitOdds (c :: cs) = c.rise + circuitOdds cs := rfl
    rw [hS, hK, pow_add 2, pow_add 3]
    simp only [circuitFallSum]
    have h1f : 1 ≤ 2 ^ c.fall := Nat.one_le_two_pow
    have h2 : 2 ^ c.rise * (2 ^ c.fall - 1) + 2 ^ c.rise = 2 ^ (c.rise + c.fall) := by
      rw [pow_add, Nat.mul_sub, Nat.mul_one]
      have : 2 ^ c.rise ≤ 2 ^ c.rise * 2 ^ c.fall := Nat.le_mul_of_pos_right _ h1f
      omega
    have h2' : 3 ^ circuitOdds cs * 2 ^ c.rise * (2 ^ c.fall - 1) +
        3 ^ circuitOdds cs * 2 ^ c.rise = 3 ^ circuitOdds cs * 2 ^ (c.rise + c.fall) := by
      have := congrArg (3 ^ circuitOdds cs * ·) h2
      simpa [Nat.mul_add, Nat.mul_assoc] using this
    have hmul_ih := Nat.mul_le_mul_left (2 ^ (c.rise + c.fall)) ih
    have hmul_c := Nat.mul_le_mul_left (3 ^ circuitOdds cs) hc
    have hM1 : M = (M - 1) + 1 := by omega
    have hring1 : 2 ^ (c.rise + c.fall) * (circuitFallSum cs + M * 3 ^ circuitOdds cs) =
        2 ^ (c.rise + c.fall) * circuitFallSum cs +
        (M - 1) * (3 ^ circuitOdds cs * 2 ^ (c.rise + c.fall)) +
        3 ^ circuitOdds cs * 2 ^ (c.rise + c.fall) := by
      conv_lhs => rw [hM1]
      ring
    have hring2 : 3 ^ circuitOdds cs * ((M - 1) * 2 ^ (c.rise + c.fall) + 2 ^ c.rise) =
        (M - 1) * (3 ^ circuitOdds cs * 2 ^ (c.rise + c.fall)) +
        3 ^ circuitOdds cs * 2 ^ c.rise := by ring
    have hring3 : 2 ^ (c.rise + c.fall) * (M * 2 ^ circuitSteps cs) =
        M * (2 ^ (c.rise + c.fall) * 2 ^ circuitSteps cs) := by ring
    have hring4 : 3 ^ circuitOdds cs * (M * 3 ^ c.rise) =
        M * (3 ^ c.rise * 3 ^ circuitOdds cs) := by ring
    omega

/-- Strict version: if in addition at least one circuit satisfies the strict contraction inequality,
then `F(w) + M * 3^K < M * 2^S` (hence `F(w) < M * D`). -/
theorem fallSum_contraction_lt (M : ℕ) (hM : 2 ≤ M) :
    ∀ (w : List Circuit),
      (∀ c ∈ w, M * 3 ^ c.rise ≤ (M - 1) * 2 ^ (c.rise + c.fall) + 2 ^ c.rise) →
      (∃ c ∈ w, M * 3 ^ c.rise < (M - 1) * 2 ^ (c.rise + c.fall) + 2 ^ c.rise) →
      circuitFallSum w + M * 3 ^ circuitOdds w < M * 2 ^ circuitSteps w
  | [], _, ⟨_, hc, _⟩ => by simp at hc
  | c :: cs, hall, hex => by
    have hc := hall c (by simp)
    have hcs_all : ∀ c' ∈ cs, M * 3 ^ c'.rise ≤ (M - 1) * 2 ^ (c'.rise + c'.fall) + 2 ^ c'.rise :=
      fun c' hc' => hall c' (by simp [hc'])
    have hS : circuitSteps (c :: cs) = (c.rise + c.fall) + circuitSteps cs := rfl
    have hK : circuitOdds (c :: cs) = c.rise + circuitOdds cs := rfl
    rw [hS, hK, pow_add 2, pow_add 3]
    simp only [circuitFallSum]
    have h1f : 1 ≤ 2 ^ c.fall := Nat.one_le_two_pow
    have h2 : 2 ^ c.rise * (2 ^ c.fall - 1) + 2 ^ c.rise = 2 ^ (c.rise + c.fall) := by
      rw [pow_add, Nat.mul_sub, Nat.mul_one]
      have : 2 ^ c.rise ≤ 2 ^ c.rise * 2 ^ c.fall := Nat.le_mul_of_pos_right _ h1f
      omega
    have h2' : 3 ^ circuitOdds cs * 2 ^ c.rise * (2 ^ c.fall - 1) +
        3 ^ circuitOdds cs * 2 ^ c.rise = 3 ^ circuitOdds cs * 2 ^ (c.rise + c.fall) := by
      have := congrArg (3 ^ circuitOdds cs * ·) h2
      simpa [Nat.mul_add, Nat.mul_assoc] using this
    have hM1 : M = (M - 1) + 1 := by omega
    have hring1 : 2 ^ (c.rise + c.fall) * (circuitFallSum cs + M * 3 ^ circuitOdds cs) =
        2 ^ (c.rise + c.fall) * circuitFallSum cs +
        (M - 1) * (3 ^ circuitOdds cs * 2 ^ (c.rise + c.fall)) +
        3 ^ circuitOdds cs * 2 ^ (c.rise + c.fall) := by
      conv_lhs => rw [hM1]
      ring
    have hring2 : 3 ^ circuitOdds cs * ((M - 1) * 2 ^ (c.rise + c.fall) + 2 ^ c.rise) =
        (M - 1) * (3 ^ circuitOdds cs * 2 ^ (c.rise + c.fall)) +
        3 ^ circuitOdds cs * 2 ^ c.rise := by ring
    have hring3 : 2 ^ (c.rise + c.fall) * (M * 2 ^ circuitSteps cs) =
        M * (2 ^ (c.rise + c.fall) * 2 ^ circuitSteps cs) := by ring
    have hring4 : 3 ^ circuitOdds cs * (M * 3 ^ c.rise) =
        M * (3 ^ c.rise * 3 ^ circuitOdds cs) := by ring
    have h3pos : 0 < 3 ^ circuitOdds cs := by positivity
    have h2pos : 0 < 2 ^ (c.rise + c.fall) := by positivity
    rcases hex with ⟨c', hc', hlt'⟩
    rcases List.mem_cons.mp hc' with heq_c | hmem
    · subst heq_c
      have ih := fallSum_contraction_le M hM cs hcs_all
      have hmul_ih := Nat.mul_le_mul_left (2 ^ (c'.rise + c'.fall)) ih
      have hmul_c := Nat.mul_lt_mul_of_pos_left hlt' h3pos
      omega
    · have ih := fallSum_contraction_lt M hM cs hcs_all ⟨c', hmem, hlt'⟩
      have hmul_ih := Nat.mul_lt_mul_of_pos_left ih h2pos
      have hmul_c := Nat.mul_le_mul_left (3 ^ circuitOdds cs) hc
      omega

private theorem four_pow_add_two_pow_ge (k : ℕ) (hk : 1 ≤ k) :
    2 * 3 ^ k ≤ 4 ^ k + 2 ^ k ∧ (2 ≤ k → 2 * 3 ^ k < 4 ^ k + 2 ^ k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · decide
    · have ih' := ih (by omega)
      have h3ge : 2 ^ (k + 1) < 3 ^ (k + 1) := Nat.pow_lt_pow_left (by decide) (by omega)
      have h4gt : 3 ^ (k + 1) < 4 ^ (k + 1) := Nat.pow_lt_pow_left (by decide) (by omega)
      have hstep : 2 * 3 ^ (k + 2) < 4 ^ (k + 2) + 2 ^ (k + 2) := by
        rw [pow_succ 3, pow_succ 4, pow_succ 2]
        nlinarith [ih'.1]
      exact ⟨hstep.le, fun _ => hstep⟩

/-- **All-`m` `l_i ≥ k_i` Exclusion (`no_cycle_of_all_fall_ge_rise`):**
if every circuit in a valid word `w` satisfies `c.rise ≤ c.fall` and at least one circuit is
not `(1, 1)`, then `F(w) < 2 * D`, so `w` carries NO positive `d = 1` cycle for ANY `m ≥ 1`. -/
theorem no_cycle_of_all_fall_ge_rise {w : List Circuit} (v : ValidWord w)
    (hle : ∀ c ∈ w, c.rise ≤ c.fall) (hnt : ∃ c ∈ w, c ≠ ⟨1, 1⟩) :
    ¬ ∃ x, CircuitPath x w x := by
  have hall : ∀ c ∈ w, 2 * 3 ^ c.rise ≤ (2 - 1) * 2 ^ (c.rise + c.fall) + 2 ^ c.rise := by
    intro c hc
    have hk : 1 ≤ c.rise := (v c hc).1
    have h4 : 4 ^ c.rise ≤ 2 ^ (c.rise + c.fall) := by
      have h1 : 2 ^ (2 * c.rise) = 4 ^ c.rise := by rw [pow_mul]; norm_num
      rw [← h1]
      exact Nat.pow_le_pow_right (by decide) (by have := hle c hc; omega)
    have h3 := (four_pow_add_two_pow_ge c.rise hk).1
    omega
  have hex : ∃ c ∈ w, 2 * 3 ^ c.rise < (2 - 1) * 2 ^ (c.rise + c.fall) + 2 ^ c.rise := by
    obtain ⟨c, hc, hne⟩ := hnt
    refine ⟨c, hc, ?_⟩
    have hk : 1 ≤ c.rise := (v c hc).1
    have hcf := hle c hc
    by_cases hk2 : 2 ≤ c.rise
    · have h4 : 4 ^ c.rise ≤ 2 ^ (c.rise + c.fall) := by
        have h1 : 2 ^ (2 * c.rise) = 4 ^ c.rise := by rw [pow_mul]; norm_num
        rw [← h1]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have h3 := (four_pow_add_two_pow_ge c.rise hk).2 hk2
      omega
    · have hk1 : c.rise = 1 := by omega
      have hl2 : 2 ≤ c.fall := by
        by_contra hl1
        have : c.fall = 1 := by have := (v c hc).2; omega
        exact hne (by cases c; simp only [Circuit.mk.injEq] at *; exact ⟨hk1, this⟩)
      have h8 : 8 ≤ 2 ^ (c.rise + c.fall) := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (c.rise + c.fall) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [hk1] at h8 ⊢
      omega
  have hlt := fallSum_contraction_lt 2 (by decide) w hall hex
  rintro ⟨x, hp⟩
  have hne : w ≠ [] := by rintro rfl; obtain ⟨_, hc, _⟩ := hnt; simp at hc
  have dp := dpath_one_iff.mpr hp
  have hsign := dpath_sign (d := 1) (by decide) dp hne
  have hid := all_cuts_identity (a := []) (b := w) dp (.nil x) (by decide) (by simpa using hne)
  simp only [List.nil_append, List.append_nil, one_mul] at hid
  have hxpos : 1 ≤ x := by
    cases hp with
    | nil => exact absurd rfl hne
    | @cons _ _ _ c _ fc _ =>
      obtain ⟨a, hk, _, hx, hy, _⟩ := fc
      have ha : 1 ≤ a := by
        rcases Nat.eq_zero_or_pos a with rfl | h
        · simp at hy
        · exact h
      have : 2 ≤ 2 ^ c.rise := Nat.pow_le_pow_right (by decide : 0 < 2) hk
      nlinarith
  have hD : cutDen w + 3 ^ circuitOdds w = 2 ^ circuitSteps w := by unfold cutDen; omega
  have hFlt : circuitFallSum w < 2 * cutDen w := by omega
  have h2le : 2 * cutDen w ≤ cutDen w * (x + 1) := by nlinarith
  omega

/-- Exact closed form for `r` copies of the trivial circuit `(1, 1)`:
`F([(1, 1)]^r) = 2 * (4^r - 3^r)`. -/
theorem fallSum_unit_replicate (r : ℕ) :
    circuitFallSum (List.replicate r ⟨1, 1⟩) = 2 * (4 ^ r - 3 ^ r) := by
  induction r with
  | zero => simp [circuitFallSum]
  | succ r ih =>
    rw [List.replicate_succ]
    simp only [circuitFallSum, ih]
    have ho : circuitOdds (List.replicate r ⟨1, 1⟩) = r := by
      simp [circuitOdds]
    rw [ho]
    have h34 : 3 ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by decide : 3 ≤ 4) r
    have h34' : 3 ^ (r + 1) ≤ 4 ^ (r + 1) := Nat.pow_le_pow_left (by decide : 3 ≤ 4) (r + 1)
    zify [h34, h34']
    rw [pow_succ 4, pow_succ 3]
    ring

/-- The 2-parameter expansive-spike `m`-circuit family `[(k, 1), (1, 1), ..., (1, 1)]`. -/
def spikeWord (k m : ℕ) : List Circuit := ⟨k, 1⟩ :: List.replicate (m - 1) ⟨1, 1⟩

theorem spikeWord_valid {k m : ℕ} (hk : 0 < k) : ValidWord (spikeWord k m) := by
  intro c hc
  unfold spikeWord at hc
  rcases List.mem_cons.mp hc with rfl | hmem
  · exact ⟨hk, Nat.zero_lt_one⟩
  · have := List.eq_of_mem_replicate hmem
    subst this
    decide

theorem spikeWord_invariants (k m : ℕ) (hm : 1 ≤ m) :
    (spikeWord k m).length = m ∧
    circuitOdds (spikeWord k m) = k + (m - 1) ∧
    circuitSteps (spikeWord k m) = k + 2 * m - 1 ∧
    circuitFallSum (spikeWord k m) = 2 ^ k * (4 ^ m - 3 ^ m) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have ho : circuitOdds (List.replicate r ⟨1, 1⟩) = r := by simp [circuitOdds]
  have hs : circuitSteps (List.replicate r ⟨1, 1⟩) = 2 * r := by simp [circuitSteps]; omega
  refine ⟨by simp [spikeWord], ?_, ?_, ?_⟩
  · simp [spikeWord, circuitOdds]
  · simp only [spikeWord, circuitSteps, List.map_cons, List.sum_cons, Nat.add_sub_cancel]
    have : (List.map (fun c : Circuit => c.rise + c.fall) (List.replicate r ⟨1, 1⟩)).sum = 2 * r := by
      simpa [circuitSteps] using hs
    omega
  · unfold spikeWord
    simp only [Nat.add_sub_cancel, circuitFallSum, ho, fallSum_unit_replicate]
    have h34 : 3 ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by decide : 3 ≤ 4) r
    have h34' : 3 ^ (r + 1) ≤ 4 ^ (r + 1) := Nat.pow_le_pow_left (by decide : 3 ≤ 4) (r + 1)
    zify [h34, h34']
    rw [pow_succ 4, pow_succ 3, pow_add]
    ring

/-- **2-Parameter Expansive-Spike All-`m` Exclusion (`single_spike_all_m_exclusion`):**
for ANY `k ≥ 2` (arbitrarily large expansive rise!) and ANY `m ≥ 2` with
`(3^(k-1) - 1) * 3^m < (2^(k-1) - 1) * 4^m`:
1. `3^K < 2^S` (positive determinant) and `spikeWord k m` carries an explicit odd-`d` cycle of `3n + D`;
2. `F(spikeWord k m) < 2^k * D`, hence NO positive `d = 1` cycle exists! -/
theorem single_spike_all_m_exclusion {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m)
    (hgap : (3 ^ (k - 1) - 1) * 3 ^ m < (2 ^ (k - 1) - 1) * 4 ^ m) :
    3 ^ circuitOdds (spikeWord k m) < 2 ^ circuitSteps (spikeWord k m) ∧
    (∃ d, d % 2 = 1 ∧ ∃ x, DPath d x (spikeWord k m) x) ∧
    ¬ ∃ x, CircuitPath x (spikeWord k m) x := by
  obtain ⟨_, hK, hS, hF⟩ := spikeWord_invariants k m (by omega)
  have hk1 : 1 ≤ k - 1 := by omega
  have h2pow : 2 ^ (k + 2 * m - 1) = 2 ^ (k - 1) * 4 ^ m := by
    have h1 : k + 2 * m - 1 = (k - 1) + 2 * m := by omega
    rw [h1, pow_add, pow_mul]; norm_num
  have h3pow : 3 ^ (k + (m - 1)) = 3 ^ (k - 1) * 3 ^ m := by
    have h1 : k + (m - 1) = (k - 1) + m := by omega
    rw [h1, pow_add]
  have h2ge1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  have h3ge1 : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
  have h34 : 3 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by decide : 3 ≤ 4) m
  have hsign : 3 ^ circuitOdds (spikeWord k m) < 2 ^ circuitSteps (spikeWord k m) := by
    rw [hK, hS, h2pow, h3pow]
    have hle1 : 3 ^ (k - 1) * 3 ^ m = (3 ^ (k - 1) - 1) * 3 ^ m + 3 ^ m := by
      rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (3 ^ m) h3ge1; omega
    have hle2 : 2 ^ (k - 1) * 4 ^ m = (2 ^ (k - 1) - 1) * 4 ^ m + 4 ^ m := by
      rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (4 ^ m) h2ge1; omega
    omega
  have hv := spikeWord_valid (m := m) (by omega : 0 < k)
  have hne : spikeWord k m ≠ [] := by simp [spikeWord]
  have hDodd := cutDen_odd hv hne hsign
  have hex_d : ∃ d, d % 2 = 1 ∧ ∃ x, DPath d x (spikeWord k m) x := by
    refine ⟨cutDen (spikeWord k m), hDodd, ?_⟩
    exact (dpath_cycle_iff_cut_dvd hDodd hv hne hsign).mpr ⟨circuitFallSum (spikeWord k m), rfl⟩
  refine ⟨hsign, hex_d, ?_⟩
  rintro ⟨x, hp⟩
  have hFlt : circuitFallSum (spikeWord k m) < 2 ^ k * cutDen (spikeWord k m) := by
    unfold cutDen
    rw [hF, hK, hS, h2pow, h3pow]
    apply Nat.mul_lt_mul_of_pos_left _ (by positivity : 0 < 2 ^ k)
    have hle1 : 3 ^ (k - 1) * 3 ^ m = (3 ^ (k - 1) - 1) * 3 ^ m + 3 ^ m := by
      rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (3 ^ m) h3ge1; omega
    have hle2 : 2 ^ (k - 1) * 4 ^ m = (2 ^ (k - 1) - 1) * 4 ^ m + 4 ^ m := by
      rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (4 ^ m) h2ge1; omega
    omega
  have dp := dpath_one_iff.mpr hp
  have hid := all_cuts_identity (a := []) (b := spikeWord k m) dp (.nil x) (by decide) (by simpa)
  simp only [List.nil_append, List.append_nil, one_mul] at hid
  cases dp with
  | cons f0 _ =>
    obtain ⟨a₀, _, hl0, hx, hy0, _⟩ := f0
    have haodd := dfits_cofactor_odd (d := 1) (by decide) hl0 hy0
    have h2k : 2 ^ k ≤ x + 1 := by
      rw [hx]; exact Nat.le_mul_of_pos_right _ (by omega)
    have : 2 ^ k * cutDen (spikeWord k m) ≤ cutDen (spikeWord k m) * (x + 1) := by nlinarith
    omega

private theorem two_mul_three_pow_lt_four_pow (m : ℕ) (hm : 3 ≤ m) :
    2 * 3 ^ m < 4 ^ m := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 3 := ⟨m - 3, by omega⟩
  induction r with
  | zero => decide
  | succ r ih =>
    rw [show r + 1 + 3 = (r + 3) + 1 by omega, pow_succ 3, pow_succ 4]
    omega

/-- Concrete all-`m` specialization (`k = 2`, ALL `m ≥ 2`): `[(2, 1), (1, 1), ..., (1, 1)]`
carries an odd-`d` cycle for every `m ≥ 2` (at `m = 2` it is `3n + 5`'s `23`-cycle!), yet NEVER
carries a `d = 1` cycle. -/
theorem single_spike_k2_all_m (m : ℕ) (hm : 2 ≤ m) :
    3 ^ circuitOdds (spikeWord 2 m) < 2 ^ circuitSteps (spikeWord 2 m) ∧
    (∃ d, d % 2 = 1 ∧ ∃ x, DPath d x (spikeWord 2 m) x) ∧
    ¬ ∃ x, CircuitPath x (spikeWord 2 m) x := by
  by_cases hm3 : 3 ≤ m
  · exact single_spike_all_m_exclusion (by decide) hm (by
      have := two_mul_three_pow_lt_four_pow m hm3
      simpa using this)
  · have hm2 : m = 2 := by omega
    subst hm2
    refine ⟨by decide, ⟨5, by decide, (signature_23_iff (by decide)).mpr (by decide)⟩, ?_⟩
    have hlast : spikeWord 2 2 = [⟨2, 1⟩] ++ [⟨1, 1⟩] := rfl
    exact no_cycle_of_valley_mod_gap hlast (Or.inl (by decide))

/-- Rotated spike word `[(1, 1), ..., (1, 1), (2, 1)]` (`m ≥ 2`), strictly trapped inside the
first open CRT lattice gap `(2 · D, 14 · D)` for EVERY `m ≥ 2`. -/
def rotSpikeWord (m : ℕ) : List Circuit := List.replicate (m - 1) ⟨1, 1⟩ ++ [⟨2, 1⟩]

private theorem rotSpike_bounds (m : ℕ) (hm : 2 ≤ m) :
    2 * cutDen (rotSpikeWord m) < circuitFallSum (rotSpikeWord m) ∧
    circuitFallSum (rotSpikeWord m) < 14 * cutDen (rotSpikeWord m) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  have h1 : rotSpikeWord (r + 2) = List.replicate (r + 1) ⟨1, 1⟩ ++ [⟨2, 1⟩] := rfl
  have hF : circuitFallSum (rotSpikeWord (r + 2)) =
      9 * (2 * (4 ^ (r + 1) - 3 ^ (r + 1))) + 4 ^ (r + 1) * 4 := by
    rw [h1, fallSum_append, fallSum_unit_replicate]
    have ho : circuitOdds [⟨2, 1⟩] = 2 := by simp [circuitOdds]
    have hf : circuitFallSum [⟨2, 1⟩] = 4 := by decide
    have hs : circuitSteps (List.replicate (r + 1) ⟨1, 1⟩) = 2 * (r + 1) := by
      simp [circuitSteps]; omega
    rw [ho, hf, hs, pow_mul]; norm_num
  have hK : circuitOdds (rotSpikeWord (r + 2)) = r + 3 := by
    rw [h1]; simp [circuitOdds]
  have hS : circuitSteps (rotSpikeWord (r + 2)) = 2 * r + 5 := by
    rw [h1]; simp [circuitSteps]; omega
  have hD : cutDen (rotSpikeWord (r + 2)) = 2 * 4 ^ (r + 2) - 3 * 3 ^ (r + 2) := by
    unfold cutDen
    rw [hK, hS]
    have h2 : 2 ^ (2 * r + 5) = 2 * 4 ^ (r + 2) := by
      have : 2 * r + 5 = 1 + 2 * (r + 2) := by omega
      rw [this, pow_add, pow_mul]; norm_num
    have h3 : 3 ^ (r + 3) = 3 * 3 ^ (r + 2) := by rw [pow_succ]; ring
    rw [h2, h3]
  have h34 : 3 ^ (r + 1) ≤ 4 ^ (r + 1) := Nat.pow_le_pow_left (by decide : 3 ≤ 4) (r + 1)
  have h34r : 3 ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by decide : 3 ≤ 4) r
  have h4pos : 0 < 4 ^ r := by positivity
  have h2pow : 4 ^ (r + 2) = 4 * 4 ^ (r + 1) := by rw [pow_succ]; ring
  have h3pow : 3 ^ (r + 2) = 3 * 3 ^ (r + 1) := by rw [pow_succ]; ring
  have h4r : 4 ^ (r + 1) = 4 * 4 ^ r := by rw [pow_succ]; ring
  have h3r : 3 ^ (r + 1) = 3 * 3 ^ r := by rw [pow_succ]; ring
  rw [hF, hD]
  have hDge : 3 * 3 ^ (r + 2) < 2 * 4 ^ (r + 2) := by nlinarith
  zify [h34, hDge.le]
  constructor <;> nlinarith

/-- **All-`m` Open CRT-Gap Exclusion (`rotated_spike_open_gap_all_m`):**
for EVERY `m ≥ 2`, `rotSpikeWord m = [(1,1), ..., (1,1), (2,1)]` satisfies
`2 · D < F(w) < 14 · D` (strictly trapped inside the open CRT interval `(2D, 14D)`),
carries an explicit odd-`d` cycle of `3n + D`, yet carries NO `d = 1` cycle. -/
theorem rotated_spike_open_gap_all_m (m : ℕ) (hm : 2 ≤ m) :
    2 * cutDen (rotSpikeWord m) < circuitFallSum (rotSpikeWord m) ∧
    circuitFallSum (rotSpikeWord m) < 14 * cutDen (rotSpikeWord m) ∧
    ¬ ∃ x, CircuitPath x (rotSpikeWord m) x := by
  obtain ⟨hlo, hhi⟩ := rotSpike_bounds m hm
  refine ⟨hlo, hhi, ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  have hcons : rotSpikeWord (r + 2) =
      ({ rise := 1, fall := 1 } : Circuit) ::
        (List.replicate r ({ rise := 1, fall := 1 } : Circuit) ++ [{ rise := 2, fall := 1 }]) := by
    simp [rotSpikeWord, List.replicate_succ]
  have hlast : ({ rise := 1, fall := 1 } : Circuit) ::
        (List.replicate r ({ rise := 1, fall := 1 } : Circuit) ++ [{ rise := 2, fall := 1 }]) =
      List.replicate (r + 1) ({ rise := 1, fall := 1 } : Circuit) ++ [{ rise := 2, fall := 1 }] := by
    simp [List.replicate_succ]
  rw [hcons] at hhi ⊢
  exact no_cycle_of_nontrivial_crt_gap hlast
    ⟨{ rise := 2, fall := 1 }, by simp, by decide⟩ rfl rfl hhi

end AllMFamilies

/-! ## Section 4: Pillar 2 — Adjacent Transposition, Quadratic Reciprocity & Permutation-Invariant `F(w) mod M` -/

section TranspositionAndModP

/-- Signed 1-circuit determinant `D_ℤ(c) = 2^{k + l} - 3^k`. -/
def circuitDetZ (c : Circuit) : ℤ := (2 : ℤ) ^ (c.rise + c.fall) - 3 ^ c.rise

/-- Exact `2×2`-determinant commutator `Δ(a, b) = F([a]) · D_ℤ(b) - F([b]) · D_ℤ(a)`. -/
def swapCommutator (a b : Circuit) : ℤ :=
  (circuitFallSum [a] : ℤ) * circuitDetZ b - (circuitFallSum [b] : ℤ) * circuitDetZ a

/-- **Exact All-`m` Adjacent-Circuit Transposition Formula (`fallSum_swap_circuits`):**
swapping two adjacent circuits `a, b` anywhere inside `p ++ [a, b] ++ q` changes `F` by
`2^{S_p} · 3^{K_q} · (F([a]) D_ℤ(b) - F([b]) D_ℤ(a))`. -/
theorem fallSum_swap_circuits (p q : List Circuit) (a b : Circuit) :
    (circuitFallSum (p ++ [b, a] ++ q) : ℤ) - (circuitFallSum (p ++ [a, b] ++ q) : ℤ) =
      (2 : ℤ) ^ circuitSteps p * (3 : ℤ) ^ circuitOdds q * swapCommutator a b := by
  have h1 : p ++ [a, b] ++ q = p ++ ([a, b] ++ q) := by simp
  have h2 : p ++ [b, a] ++ q = p ++ ([b, a] ++ q) := by simp
  rw [h1, h2, fallSum_append p ([b, a] ++ q), fallSum_append p ([a, b] ++ q),
    fallSum_append [a, b] q, fallSum_append [b, a] q]
  have ho_eq : circuitOdds ([b, a] ++ q) = circuitOdds ([a, b] ++ q) := by
    simp [circuitOdds]; ring
  have hs_eq : circuitSteps [b, a] = circuitSteps [a, b] := by
    simp [circuitSteps]; ring
  rw [ho_eq, hs_eq]
  have hfab : (circuitFallSum [a, b] : ℤ) =
      (3 : ℤ) ^ b.rise * (circuitFallSum [a] : ℤ) +
        (2 : ℤ) ^ (a.rise + a.fall) * (circuitFallSum [b] : ℤ) := by
    simp only [circuitFallSum, circuitOdds, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, pow_zero, one_mul, mul_zero, add_zero]
    push_cast
    ring
  have hfba : (circuitFallSum [b, a] : ℤ) =
      (3 : ℤ) ^ a.rise * (circuitFallSum [b] : ℤ) +
        (2 : ℤ) ^ (b.rise + b.fall) * (circuitFallSum [a] : ℤ) := by
    simp only [circuitFallSum, circuitOdds, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, pow_zero, one_mul, mul_zero, add_zero]
    push_cast
    ring
  push_cast
  rw [hfab, hfba]
  unfold swapCommutator circuitDetZ
  ring

private theorem odd_mul_two_pow_eq {k₁ k₂ : ℕ} {u₁ u₂ : ℤ}
    (h1 : u₁ % 2 ≠ 0) (h2 : u₂ % 2 ≠ 0)
    (heq : (2 : ℤ) ^ k₁ * u₁ = (2 : ℤ) ^ k₂ * u₂) : k₁ = k₂ := by
  by_contra hne
  wlog hlt : k₁ < k₂ generalizing k₁ k₂ u₁ u₂
  · exact this h2 h1 heq.symm (Ne.symm hne) (by omega)
  obtain ⟨d, hd⟩ : ∃ d, k₂ = k₁ + (d + 1) := ⟨k₂ - k₁ - 1, by omega⟩
  rw [hd, pow_add, pow_succ, mul_assoc] at heq
  have hpos : (2 : ℤ) ^ k₁ ≠ 0 := by positivity
  have hcancel : u₁ = (2 : ℤ) ^ d * 2 * u₂ := mul_left_cancel₀ hpos heq
  have heven : u₁ % 2 = 0 := by
    rw [hcancel]
    have : (2 : ℤ) ^ d * 2 * u₂ = 2 * ((2 : ℤ) ^ d * u₂) := by ring
    rw [this]
    omega
  exact h1 heven

/-- **Exact Non-Commutation Theorem (`swapCommutator_eq_zero_iff`):**
two valid circuits `a, b` have zero swap commutator if and only if `a = b`. -/
theorem swapCommutator_eq_zero_iff {a b : Circuit}
    (ha : 0 < a.rise ∧ 0 < a.fall) (hb : 0 < b.rise ∧ 0 < b.fall) :
    swapCommutator a b = 0 ↔ a = b := by
  constructor
  · intro h0
    unfold swapCommutator circuitDetZ at h0
    have hfa : (circuitFallSum [a] : ℤ) = (2 : ℤ) ^ a.rise * ((2 : ℤ) ^ a.fall - 1) := by
      simp only [circuitFallSum, circuitOdds, List.map_nil, List.sum_nil, pow_zero, one_mul,
        mul_zero, add_zero]
      push_cast [Nat.cast_sub (Nat.one_le_two_pow (n := a.fall))]; ring
    have hfb : (circuitFallSum [b] : ℤ) = (2 : ℤ) ^ b.rise * ((2 : ℤ) ^ b.fall - 1) := by
      simp only [circuitFallSum, circuitOdds, List.map_nil, List.sum_nil, pow_zero, one_mul,
        mul_zero, add_zero]
      push_cast [Nat.cast_sub (Nat.one_le_two_pow (n := b.fall))]; ring
    rw [hfa, hfb] at h0
    have heq : (2 : ℤ) ^ a.rise * (((2 : ℤ) ^ a.fall - 1) * ((2 : ℤ) ^ (b.rise + b.fall) - 3 ^ b.rise)) =
        (2 : ℤ) ^ b.rise * (((2 : ℤ) ^ b.fall - 1) * ((2 : ℤ) ^ (a.rise + a.fall) - 3 ^ a.rise)) := by
      linarith
    have hodd_pair : ∀ (k l k' l' : ℕ), 0 < k → 0 < l → 0 < k' → 0 < l' →
        (((2 : ℤ) ^ l - 1) * ((2 : ℤ) ^ (k' + l') - 3 ^ k')) % 2 ≠ 0 := by
      intro k l k' l' _ hl hk' hl'
      obtain ⟨l0, rfl⟩ : ∃ l0, l = l0 + 1 := ⟨l - 1, by omega⟩
      obtain ⟨s0, hs0⟩ : ∃ s0, k' + l' = s0 + 1 := ⟨k' + l' - 1, by omega⟩
      rw [hs0, pow_succ (2 : ℤ) l0, pow_succ (2 : ℤ) s0]
      have h3odd : (3 : ℤ) ^ k' % 2 = 1 := by
        have : (3 ^ k' : ℕ) % 2 = 1 := by rw [Nat.pow_mod]; simp
        exact_mod_cast this
      have h1 : ((2 : ℤ) ^ l0 * 2 - 1) % 2 = 1 := by omega
      have h2 : ((2 : ℤ) ^ s0 * 2 - (3 : ℤ) ^ k') % 2 = 1 := by omega
      rw [Int.mul_emod, h1, h2]
      decide
    have hk_eq : a.rise = b.rise :=
      odd_mul_two_pow_eq (hodd_pair a.rise a.fall b.rise b.fall ha.1 ha.2 hb.1 hb.2)
        (hodd_pair b.rise b.fall a.rise a.fall hb.1 hb.2 ha.1 ha.2) heq
    rw [hk_eq] at heq
    have hcancel := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ b.rise ≠ 0) heq
    have hfac : ((3 : ℤ) ^ b.rise - 2 ^ b.rise) * ((2 : ℤ) ^ a.fall - 2 ^ b.fall) = 0 := by
      rw [pow_add, pow_add] at hcancel
      linear_combination -hcancel
    have h32 : (3 : ℤ) ^ b.rise - 2 ^ b.rise ≠ 0 := by
      have : (2 : ℕ) ^ b.rise < 3 ^ b.rise := Nat.pow_lt_pow_left (by decide) (by omega)
      have : ((2 : ℕ) ^ b.rise : ℤ) < ((3 : ℕ) ^ b.rise : ℤ) := by exact_mod_cast this
      push_cast at this; linarith
    have h2eq : (2 : ℤ) ^ a.fall = (2 : ℤ) ^ b.fall := by
      rcases mul_eq_zero.mp hfac with h | h
      · exact absurd h h32
      · linarith
    have h2nat : 2 ^ a.fall = 2 ^ b.fall := by exact_mod_cast h2eq
    have hl_eq : a.fall = b.fall := Nat.pow_right_injective (by decide : 2 ≤ 2) h2nat
    cases a; cases b; simp only [Circuit.mk.injEq] at hk_eq hl_eq ⊢; exact ⟨hk_eq, hl_eq⟩
  · rintro rfl; unfold swapCommutator; ring

/-- Distinct valid adjacent circuits NEVER commute in `circuitFallSum`. -/
theorem fallSum_swap_eq_iff (p q : List Circuit) {a b : Circuit}
    (ha : 0 < a.rise ∧ 0 < a.fall) (hb : 0 < b.rise ∧ 0 < b.fall) :
    circuitFallSum (p ++ [b, a] ++ q) = circuitFallSum (p ++ [a, b] ++ q) ↔ a = b := by
  constructor
  · intro heq
    have hz : (circuitFallSum (p ++ [b, a] ++ q) : ℤ) - (circuitFallSum (p ++ [a, b] ++ q) : ℤ) = 0 := by
      rw [heq]; ring
    rw [fallSum_swap_circuits] at hz
    have hpos : (2 : ℤ) ^ circuitSteps p * (3 : ℤ) ^ circuitOdds q ≠ 0 := by positivity
    have h0 : swapCommutator a b = 0 := (mul_eq_zero.mp hz).resolve_left hpos
    exact (swapCommutator_eq_zero_iff ha hb).mp h0
  · rintro rfl; rfl

/-- **Context-Independent Modulo-`D` Transposition Criterion (`cut_dvd_swap_iff`):**
whether swapping adjacent circuits `a, b` preserves `F(w) mod D` depends ONLY on `a, b` and `D`,
completely independent of prefix `p` and suffix `q`. -/
theorem cut_dvd_swap_iff (p q : List Circuit) {a b : Circuit}
    (v : ValidWord (p ++ [a, b] ++ q))
    (hlt : 3 ^ circuitOdds (p ++ [a, b] ++ q) < 2 ^ circuitSteps (p ++ [a, b] ++ q)) :
    (cutDen (p ++ [a, b] ++ q) : ℤ) ∣
        ((circuitFallSum (p ++ [b, a] ++ q) : ℤ) - circuitFallSum (p ++ [a, b] ++ q)) ↔
      (cutDen (p ++ [a, b] ++ q) : ℤ) ∣ swapCommutator a b := by
  rw [fallSum_swap_circuits]
  set D := cutDen (p ++ [a, b] ++ q)
  have hne : p ++ [a, b] ++ q ≠ [] := by simp
  have hcop6 : Nat.Coprime D 6 := cutDen_coprime_six v hne hlt
  have hcop2 : Nat.Coprime D (2 ^ circuitSteps p) :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
      have := cutDen_odd v hne hlt; omega)).symm.pow_right _
  have hcop3 : Nat.Coprime D (3 ^ circuitOdds q) :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr
      (cutDen_not_dvd_three v hne hlt).2).symm.pow_right _
  have hcop : IsCoprime (D : ℤ) ((2 : ℤ) ^ circuitSteps p * (3 : ℤ) ^ circuitOdds q) := by
    have hnat : Nat.Coprime D (2 ^ circuitSteps p * 3 ^ circuitOdds q) := hcop2.mul_right hcop3
    exact_mod_cast hnat.isCoprime
  constructor
  · intro hdvd
    exact hcop.dvd_of_dvd_mul_left hdvd
  · intro hdvd
    exact dvd_mul_of_dvd_right hdvd _

/-- If `a ≠ b` and `|swapCommutator a b| < D`, then `p ++ [a, b] ++ q` and `p ++ [b, a] ++ q`
cannot BOTH carry positive `d = 1` cycles. -/
theorem at_most_one_swap_cycle (p q : List Circuit) {a b : Circuit}
    (v : ValidWord (p ++ [a, b] ++ q)) (hne_ab : a ≠ b)
    (hlt : 3 ^ circuitOdds (p ++ [a, b] ++ q) < 2 ^ circuitSteps (p ++ [a, b] ++ q))
    (hsmall : |swapCommutator a b| < (cutDen (p ++ [a, b] ++ q) : ℤ)) :
    ¬ ((∃ x, CircuitPath x (p ++ [a, b] ++ q) x) ∧ (∃ y, CircuitPath y (p ++ [b, a] ++ q) y)) := by
  rintro ⟨⟨x, hpx⟩, ⟨y, hpy⟩⟩
  have hne1 : p ++ [a, b] ++ q ≠ [] := by simp
  have hne2 : p ++ [b, a] ++ q ≠ [] := by simp
  have hK : circuitOdds (p ++ [b, a] ++ q) = circuitOdds (p ++ [a, b] ++ q) := by
    simp [circuitOdds]; ring
  have hS : circuitSteps (p ++ [b, a] ++ q) = circuitSteps (p ++ [a, b] ++ q) := by
    simp [circuitSteps]; ring
  have hD : cutDen (p ++ [b, a] ++ q) = cutDen (p ++ [a, b] ++ q) := by
    unfold cutDen; rw [hK, hS]
  have v2 : ValidWord (p ++ [b, a] ++ q) := by
    intro c hc; apply v c
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢; tauto
  have h1 : cutDen (p ++ [a, b] ++ q) ∣ circuitFallSum (p ++ [a, b] ++ q) :=
    (circuit_cycle_iff_cut_dvd v hne1 hlt).mp ⟨x, hpx⟩
  have h2 : cutDen (p ++ [a, b] ++ q) ∣ circuitFallSum (p ++ [b, a] ++ q) := by
    rw [← hD]
    exact (circuit_cycle_iff_cut_dvd v2 hne2 (by rw [hK, hS]; exact hlt)).mp ⟨y, hpy⟩
  have h1z : (cutDen (p ++ [a, b] ++ q) : ℤ) ∣ (circuitFallSum (p ++ [a, b] ++ q) : ℤ) :=
    Int.natCast_dvd_natCast.mpr h1
  have h2z : (cutDen (p ++ [a, b] ++ q) : ℤ) ∣ (circuitFallSum (p ++ [b, a] ++ q) : ℤ) :=
    Int.natCast_dvd_natCast.mpr h2
  have hdiff : (cutDen (p ++ [a, b] ++ q) : ℤ) ∣ swapCommutator a b :=
    (cut_dvd_swap_iff p q v hlt).mp (dvd_sub h2z h1z)
  have ha : 0 < a.rise ∧ 0 < a.fall := v a (by simp)
  have hb : 0 < b.rise ∧ 0 < b.fall := v b (by simp)
  have hnz : swapCommutator a b ≠ 0 := fun h => hne_ab ((swapCommutator_eq_zero_iff ha hb).mp h)
  have hle : (cutDen (p ++ [a, b] ++ q) : ℤ) ≤ |swapCommutator a b| := by
    rcases le_or_gt 0 (swapCommutator a b) with hnn | hneg
    · rw [abs_of_nonneg hnn]
      exact Int.le_of_dvd (lt_of_le_of_ne hnn (Ne.symm hnz)) hdiff
    · rw [abs_of_neg hneg]
      exact Int.le_of_dvd (by linarith) (dvd_neg.mpr hdiff)
  linarith

/-! ### Quadratic reciprocity & multiplicative-order constraints on `p ∣ (2^S - 3^K)` -/

private theorem pow_mod_periodic (a m r n : ℕ) (_hr : 0 < r) (hper : a ^ r % m = 1) :
    a ^ n % m = a ^ (n % r) % m := by
  have hn : n = r * (n / r) + n % r := (Nat.div_add_mod n r).symm
  conv_lhs => rw [hn]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hper, one_pow]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · by_cases hm1 : m = 1
    · subst hm1; simp [Nat.mod_one]
    · have : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
      rw [this, Nat.one_mul, Nat.mod_mod]

private theorem dvd_sub_iff_mod_eq {a b p : ℕ} (hle : b ≤ a) :
    p ∣ (a - b) ↔ a % p = b % p := by
  constructor
  · intro ⟨q, hq⟩
    have ha : a = b + p * q := by omega
    rw [ha, Nat.add_mul_mod_self_left]
  · intro heq
    apply Nat.dvd_of_mod_eq_zero
    have ha : a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
    have hb : b = p * (b / p) + b % p := (Nat.div_add_mod b p).symm
    have hdiv : b / p ≤ a / p := by
      have : p * (b / p) ≤ p * (a / p) := by omega
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp
      · exact Nat.le_of_mul_le_mul_left this hp
    have hsub : a - b = p * (a / p - b / p) := by
      rw [Nat.mul_sub]; omega
    rw [hsub, Nat.mul_mod_right]

/-- Exact characterization of `5 ∣ (2^S - 3^K)`: iff `4 ∣ (S + K)`. -/
theorem dvd_cutDen_five_iff {K S : ℕ} (hlt : 3 ^ K < 2 ^ S) :
    5 ∣ (2 ^ S - 3 ^ K) ↔ 4 ∣ (S + K) := by
  rw [dvd_sub_iff_mod_eq hlt.le,
    pow_mod_periodic 2 5 4 S (by decide) (by decide),
    pow_mod_periodic 3 5 4 K (by decide) (by decide)]
  have hS : S % 4 < 4 := Nat.mod_lt S (by decide)
  have hK : K % 4 < 4 := Nat.mod_lt K (by decide)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  interval_cases (S % 4) <;> interval_cases (K % 4) <;> decide

/-- Exact characterization of `7 ∣ (2^S - 3^K)` (Quadratic Reciprocity `(2/7)=+1, (3/7)=-1`):
iff `2 ∣ K` and `3 ∣ (S + K)`. -/
theorem dvd_cutDen_seven_iff {K S : ℕ} (hlt : 3 ^ K < 2 ^ S) :
    7 ∣ (2 ^ S - 3 ^ K) ↔ 2 ∣ K ∧ 3 ∣ (S + K) := by
  rw [dvd_sub_iff_mod_eq hlt.le,
    pow_mod_periodic 2 7 3 S (by decide) (by decide),
    pow_mod_periodic 3 7 6 K (by decide) (by decide)]
  have hS : S % 3 < 3 := Nat.mod_lt S (by decide)
  have hK : K % 6 < 6 := Nat.mod_lt K (by decide)
  have h2K : 2 ∣ K ↔ K % 6 % 2 = 0 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd K (by decide : 2 ∣ 6)]
  have h3SK : 3 ∣ (S + K) ↔ (S % 3 + K % 6 % 3) % 3 = 0 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod_of_dvd K (by decide : 3 ∣ 6)]
  rw [h2K, h3SK]
  interval_cases (S % 3) <;> interval_cases (K % 6) <;> decide

/-- Exact characterization of `13 ∣ (2^S - 3^K)`: iff `12 ∣ (S + 8 * K)` (hence `2 ∣ S`). -/
theorem dvd_cutDen_thirteen_iff {K S : ℕ} (hlt : 3 ^ K < 2 ^ S) :
    13 ∣ (2 ^ S - 3 ^ K) ↔ 12 ∣ (S + 8 * K) := by
  rw [dvd_sub_iff_mod_eq hlt.le,
    pow_mod_periodic 2 13 12 S (by decide) (by decide),
    pow_mod_periodic 3 13 3 K (by decide) (by decide)]
  have hS : S % 12 < 12 := Nat.mod_lt S (by decide)
  have hK : K % 3 < 3 := Nat.mod_lt K (by decide)
  have h12 : 12 ∣ (S + 8 * K) ↔ (S % 12 + 8 * (K % 3)) % 12 = 0 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have hKdiv : K = 3 * (K / 3) + K % 3 := (Nat.div_add_mod K 3).symm
    have hSdiv : S = 12 * (S / 12) + S % 12 := (Nat.div_add_mod S 12).symm
    have heq : S + 8 * K = 12 * (S / 12 + 2 * (K / 3)) + (S % 12 + 8 * (K % 3)) := by omega
    rw [heq, Nat.mul_add_mod]
  rw [h12]
  interval_cases (S % 12) <;> interval_cases (K % 3) <;> decide

/-- Quadratic reciprocity at `p = 11` (`(2/11) = -1, (3/11) = +1`): `11 ∣ (2^S - 3^K) → 2 ∣ S`. -/
theorem dvd_cutDen_eleven_even_steps {K S : ℕ} (hlt : 3 ^ K < 2 ^ S)
    (hdvd : 11 ∣ (2 ^ S - 3 ^ K)) : 2 ∣ S := by
  rw [dvd_sub_iff_mod_eq hlt.le,
    pow_mod_periodic 2 11 10 S (by decide) (by decide),
    pow_mod_periodic 3 11 5 K (by decide) (by decide)] at hdvd
  have hS : S % 10 < 10 := Nat.mod_lt S (by decide)
  have hK : K % 5 < 5 := Nat.mod_lt K (by decide)
  rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd S (by decide : 2 ∣ 10)]
  interval_cases (S % 10) <;> interval_cases (K % 5) <;> simp_all

/-- Quadratic reciprocity at `p = 19` (`(2/19) = -1, (3/19) = -1`): `19 ∣ (2^S - 3^K) → 2 ∣ (S + K)`. -/
theorem dvd_cutDen_nineteen_parity {K S : ℕ} (hlt : 3 ^ K < 2 ^ S)
    (hdvd : 19 ∣ (2 ^ S - 3 ^ K)) : 2 ∣ (S + K) := by
  rw [dvd_sub_iff_mod_eq hlt.le,
    pow_mod_periodic 2 19 18 S (by decide) (by decide),
    pow_mod_periodic 3 19 18 K (by decide) (by decide)] at hdvd
  -- Use Legendre-symbol power `x^9 mod 19`: 2^9 ≡ 18, 3^9 ≡ 18 (mod 19).
  have hpow9 : (2 ^ S) ^ 9 % 19 = (3 ^ K) ^ 9 % 19 := by
    rw [Nat.pow_mod, Nat.pow_mod (3 ^ K),
      pow_mod_periodic 2 19 18 S (by decide) (by decide),
      pow_mod_periodic 3 19 18 K (by decide) (by decide), hdvd]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm S 9, Nat.mul_comm K 9, pow_mul, pow_mul] at hpow9
  have h29 : 2 ^ 9 % 19 = 18 := by decide
  have h39 : 3 ^ 9 % 19 = 18 := by decide
  have hL : (2 ^ 9) ^ S % 19 = 18 ^ (S % 2) % 19 := by
    rw [Nat.pow_mod, h29]
    exact pow_mod_periodic 18 19 2 S (by decide) (by decide)
  have hR : (3 ^ 9) ^ K % 19 = 18 ^ (K % 2) % 19 := by
    rw [Nat.pow_mod, h39]
    exact pow_mod_periodic 18 19 2 K (by decide) (by decide)
  rw [hL, hR] at hpow9
  have hS : S % 2 < 2 := Nat.mod_lt S (by decide)
  have hK : K % 2 < 2 := Nat.mod_lt K (by decide)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  interval_cases (S % 2) <;> interval_cases (K % 2) <;> simp_all

/-- Quadratic reciprocity at `p = 17` (`(2/17) = +1, (3/17) = -1`): `17 ∣ (2^S - 3^K) → 2 ∣ K`. -/
theorem dvd_cutDen_seventeen_even_odds {K S : ℕ} (hlt : 3 ^ K < 2 ^ S)
    (hdvd : 17 ∣ (2 ^ S - 3 ^ K)) : 2 ∣ K := by
  rw [dvd_sub_iff_mod_eq hlt.le] at hdvd
  have hpow8 : (2 ^ S) ^ 8 % 17 = (3 ^ K) ^ 8 % 17 := by
    rw [Nat.pow_mod, Nat.pow_mod (3 ^ K), hdvd]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm S 8, Nat.mul_comm K 8, pow_mul, pow_mul] at hpow8
  have h28 : 2 ^ 8 % 17 = 1 := by decide
  have h38 : 3 ^ 8 % 17 = 16 := by decide
  have hL : (2 ^ 8) ^ S % 17 = 1 := by
    rw [Nat.pow_mod, h28, one_pow]; decide
  have hR : (3 ^ 8) ^ K % 17 = 16 ^ (K % 2) % 17 := by
    rw [Nat.pow_mod, h38]
    exact pow_mod_periodic 16 17 2 K (by decide) (by decide)
  rw [hL, hR] at hpow8
  have hK : K % 2 < 2 := Nat.mod_lt K (by decide)
  rw [Nat.dvd_iff_mod_eq_zero]
  interval_cases h : (K % 2)
  · rfl
  · norm_num at hpow8

/-! ### Permutation-invariant `p`-adic obstructions on `F(w) mod D` across ALL `m` -/

private theorem fallSum_dvd_of_all_falls_dvd {p : ℕ} :
    ∀ (w : List Circuit), (∀ c ∈ w, p ∣ (2 ^ c.fall - 1)) → p ∣ circuitFallSum w
  | [], _ => by simp [circuitFallSum]
  | c :: cs, hall => by
    simp only [circuitFallSum]
    have h1 : p ∣ 3 ^ circuitOdds cs * 2 ^ c.rise * (2 ^ c.fall - 1) :=
      dvd_mul_of_dvd_right (hall c (by simp)) _
    have h2 : p ∣ 2 ^ (c.rise + c.fall) * circuitFallSum cs :=
      dvd_mul_of_dvd_right (fallSum_dvd_of_all_falls_dvd cs (fun c' hc' => hall c' (by simp [hc']))) _
    exact dvd_add h1 h2

/-- **Single-Defect Prime Obstruction (`single_nondiv_fall_mod_p_obstruction`, all `m ≥ 1`):**
for ANY prime `p ≥ 5` and ANY word `w = a ++ [c] ++ b` with `p ∣ cutDen w`:
if every circuit other than `c` has `p ∣ (2^{c'.fall} - 1)` while `¬ p ∣ (2^{c.fall} - 1)`,
then `¬ p ∣ circuitFallSum w`, hence `w` carries NO `d = 1` cycle (and no `3n + d` cycle for any
odd `d` with `¬ p ∣ d`) — independent of `m` and independent of circuit order! -/
theorem single_nondiv_fall_mod_p_obstruction {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    {a b : List Circuit} {c : Circuit}
    (hdivD : p ∣ cutDen (a ++ [c] ++ b))
    (hother : ∀ c' ∈ a ++ b, p ∣ (2 ^ c'.fall - 1))
    (hsingle : ¬ p ∣ (2 ^ c.fall - 1)) :
    ¬ p ∣ circuitFallSum (a ++ [c] ++ b) ∧
    (∀ d, d % 2 = 1 → ¬ p ∣ d → ¬ ∃ x, DPath d x (a ++ [c] ++ b) x) := by
  have hFa : p ∣ circuitFallSum a :=
    fallSum_dvd_of_all_falls_dvd a (fun c' hc' => hother c' (by simp [hc']))
  have hFb : p ∣ circuitFallSum b :=
    fallSum_dvd_of_all_falls_dvd b (fun c' hc' => hother c' (by simp [hc']))
  have hnotF : ¬ p ∣ circuitFallSum (a ++ [c] ++ b) := by
    intro hF
    rw [fallSum_append, fallSum_append] at hF
    have h1 : p ∣ 3 ^ circuitOdds b * (3 ^ circuitOdds [c] * circuitFallSum a) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hFa _) _
    have h2 : p ∣ 2 ^ circuitSteps (a ++ [c]) * circuitFallSum b :=
      dvd_mul_of_dvd_right hFb _
    have hmid : p ∣ 3 ^ circuitOdds b * (2 ^ circuitSteps a * circuitFallSum [c]) := by
      have hre : 3 ^ circuitOdds b * (3 ^ circuitOdds [c] * circuitFallSum a +
            2 ^ circuitSteps a * circuitFallSum [c]) +
          2 ^ circuitSteps (a ++ [c]) * circuitFallSum b =
        (3 ^ circuitOdds b * (3 ^ circuitOdds [c] * circuitFallSum a) +
          2 ^ circuitSteps (a ++ [c]) * circuitFallSum b) +
        3 ^ circuitOdds b * (2 ^ circuitSteps a * circuitFallSum [c]) := by ring
      rw [hre] at hF
      exact (Nat.dvd_add_right (dvd_add h1 h2)).mp hF
    have hf : circuitFallSum [c] = 2 ^ c.rise * (2 ^ c.fall - 1) := by
      simp [circuitFallSum, circuitOdds]
    rw [hf] at hmid
    have hp2 : ¬ p ∣ 2 := fun h => by
      have := Nat.le_of_dvd (by decide) h; omega
    have hp3 : ¬ p ∣ 3 := fun h => by
      have := Nat.le_of_dvd (by decide) h; omega
    have hcop3 : Nat.Coprime p (3 ^ circuitOdds b) :=
      ((hp.coprime_iff_not_dvd).mpr hp3).pow_right _
    have hcop2a : Nat.Coprime p (2 ^ circuitSteps a) :=
      ((hp.coprime_iff_not_dvd).mpr hp2).pow_right _
    have hcop2c : Nat.Coprime p (2 ^ c.rise) :=
      ((hp.coprime_iff_not_dvd).mpr hp2).pow_right _
    have hmid1 := hcop3.dvd_of_dvd_mul_left hmid
    have hmid2 := hcop2a.dvd_of_dvd_mul_left hmid1
    exact hsingle (hcop2c.dvd_of_dvd_mul_left hmid2)
  refine ⟨hnotF, ?_⟩
  rintro d hd hpd ⟨x, hpath⟩
  have hne : a ++ [c] ++ b ≠ [] := by simp
  have v := dpath_valid hpath
  have hlt := dpath_sign (by omega) hpath hne
  have hdvdD := (dpath_cycle_iff_cut_dvd hd v hne hlt).mp ⟨x, hpath⟩
  have hpdF : p ∣ d * circuitFallSum (a ++ [c] ++ b) := dvd_trans hdivD hdvdD
  rcases hp.dvd_mul.mp hpdF with h | h
  · exact hpd h
  · exact hnotF h

/-- Linearized fall-sum `∑_{c ∈ w} 3^(K - c.rise) · F([c])`, which is manifestly invariant under
all permutations of `w`. -/
def linFallSum (K : ℕ) (w : List Circuit) : ℤ :=
  (w.map (fun c => (3 : ℤ) ^ (K - c.rise) * (circuitFallSum [c] : ℤ))).sum

/-- **Master Local-Determinant Homomorphism (`fallSum_mod_of_local_det_dvd`, all `m ≥ 1`):**
for ANY modulus `M : ℕ`, if `M ∣ (2^{k+l} - 3^k)` for every circuit `c ∈ w`, then:
1. `M ∣ (2^S - 3^K)` globally; and
2. `F(w) ≡ linFallSum (circuitOdds w) w (mod M)`. -/
theorem fallSum_mod_of_local_det_dvd (M : ℕ) :
    ∀ (w : List Circuit), (∀ c ∈ w, (M : ℤ) ∣ circuitDetZ c) →
      (M : ℤ) ∣ ((2 : ℤ) ^ circuitSteps w - 3 ^ circuitOdds w) ∧
      (M : ℤ) ∣ ((circuitFallSum w : ℤ) - linFallSum (circuitOdds w) w)
  | [], _ => by simp [circuitSteps, circuitOdds, circuitFallSum, linFallSum]
  | c :: cs, hall => by
    have hc := hall c (by simp)
    obtain ⟨ihD, ihF⟩ := fallSum_mod_of_local_det_dvd M cs (fun c' hc' => hall c' (by simp [hc']))
    have hS : circuitSteps (c :: cs) = (c.rise + c.fall) + circuitSteps cs := rfl
    have hK : circuitOdds (c :: cs) = c.rise + circuitOdds cs := rfl
    constructor
    · rw [hS, hK, pow_add 2, pow_add 3]
      have hsplit : (2 : ℤ) ^ (c.rise + c.fall) * (2 : ℤ) ^ circuitSteps cs -
          (3 : ℤ) ^ c.rise * (3 : ℤ) ^ circuitOdds cs =
        circuitDetZ c * (2 : ℤ) ^ circuitSteps cs +
          (3 : ℤ) ^ c.rise * ((2 : ℤ) ^ circuitSteps cs - (3 : ℤ) ^ circuitOdds cs) := by
        unfold circuitDetZ; ring
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_left hc _) (dvd_mul_of_dvd_right ihD _)
    · have hlin_scale : linFallSum (c.rise + circuitOdds cs) cs =
          (3 : ℤ) ^ c.rise * linFallSum (circuitOdds cs) cs := by
        unfold linFallSum
        have hmem : ∀ c' ∈ cs, c'.rise ≤ circuitOdds cs := by
          intro c' hc'
          exact List.single_le_sum (fun x _ => Nat.zero_le x) _ (List.mem_map_of_mem hc')
        have hmap : cs.map (fun c' => (3 : ℤ) ^ (c.rise + circuitOdds cs - c'.rise) *
              (circuitFallSum [c'] : ℤ)) =
            cs.map (fun c' => (3 : ℤ) ^ c.rise *
              ((3 : ℤ) ^ (circuitOdds cs - c'.rise) * (circuitFallSum [c'] : ℤ))) := by
          apply List.map_congr_left
          intro c' hc'
          have hle := hmem c' hc'
          have hexp : c.rise + circuitOdds cs - c'.rise = c.rise + (circuitOdds cs - c'.rise) := by
            omega
          rw [hexp, pow_add, mul_assoc]
        rw [hmap, List.sum_map_mul_left]
      have hlin_cons : linFallSum (circuitOdds (c :: cs)) (c :: cs) =
          (3 : ℤ) ^ circuitOdds cs * (circuitFallSum [c] : ℤ) +
            (3 : ℤ) ^ c.rise * linFallSum (circuitOdds cs) cs := by
        rw [hK]
        change (3 : ℤ) ^ (c.rise + circuitOdds cs - c.rise) * (circuitFallSum [c] : ℤ) +
          linFallSum (c.rise + circuitOdds cs) cs = _
        rw [Nat.add_sub_cancel_left, hlin_scale]
      have hF_cons : (circuitFallSum (c :: cs) : ℤ) =
          (3 : ℤ) ^ circuitOdds cs * (circuitFallSum [c] : ℤ) +
            (2 : ℤ) ^ (c.rise + c.fall) * (circuitFallSum cs : ℤ) := by
        simp only [circuitFallSum, circuitOdds, List.map_nil, List.sum_nil, pow_zero, one_mul,
          mul_zero, add_zero]
        push_cast; ring
      rw [hF_cons, hlin_cons]
      have hsplit : (3 : ℤ) ^ circuitOdds cs * (circuitFallSum [c] : ℤ) +
            (2 : ℤ) ^ (c.rise + c.fall) * (circuitFallSum cs : ℤ) -
          ((3 : ℤ) ^ circuitOdds cs * (circuitFallSum [c] : ℤ) +
            (3 : ℤ) ^ c.rise * linFallSum (circuitOdds cs) cs) =
        circuitDetZ c * (circuitFallSum cs : ℤ) +
          (3 : ℤ) ^ c.rise * ((circuitFallSum cs : ℤ) - linFallSum (circuitOdds cs) cs) := by
        unfold circuitDetZ; ring
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_left hc _) (dvd_mul_of_dvd_right ihF _)

/-- **Complete Permutation Invariance modulo `M`:** when `M ∣ circuitDetZ c` for every `c ∈ w₁`,
any permutation `w₂` of `w₁` has the exact same `F(w) mod M`! -/
theorem fallSum_mod_perm_invariant {M : ℕ} {w₁ w₂ : List Circuit}
    (hperm : w₁.Perm w₂) (hall : ∀ c ∈ w₁, (M : ℤ) ∣ circuitDetZ c) :
    (M : ℤ) ∣ ((circuitFallSum w₁ : ℤ) - (circuitFallSum w₂ : ℤ)) := by
  have hall2 : ∀ c ∈ w₂, (M : ℤ) ∣ circuitDetZ c := fun c hc => hall c (hperm.mem_iff.mpr hc)
  have h1 := (fallSum_mod_of_local_det_dvd M w₁ hall).2
  have h2 := (fallSum_mod_of_local_det_dvd M w₂ hall2).2
  have hK : circuitOdds w₁ = circuitOdds w₂ := by
    unfold circuitOdds; exact (hperm.map Circuit.rise).sum_eq
  have hlin : linFallSum (circuitOdds w₁) w₁ = linFallSum (circuitOdds w₂) w₂ := by
    rw [hK]; unfold linFallSum; exact (hperm.map _).sum_eq
  have : (circuitFallSum w₁ : ℤ) - (circuitFallSum w₂ : ℤ) =
      ((circuitFallSum w₁ : ℤ) - linFallSum (circuitOdds w₁) w₁) -
      ((circuitFallSum w₂ : ℤ) - linFallSum (circuitOdds w₂) w₂) := by rw [hlin]; ring
  rw [this]
  exact dvd_sub h1 h2

private theorem circuitDetZ_five_dvd {c : Circuit} (h4 : 4 ∣ (2 * c.rise + c.fall)) :
    (5 : ℤ) ∣ circuitDetZ c := by
  unfold circuitDetZ
  have h2 : (((2 ^ (c.rise + c.fall) : ℕ) : ℤ)) % 5 = ((2 ^ ((c.rise + c.fall) % 4) % 5 : ℕ) : ℤ) := by
    exact_mod_cast pow_mod_periodic 2 5 4 (c.rise + c.fall) (by decide) (by decide)
  have h3 : (((3 ^ c.rise : ℕ) : ℤ)) % 5 = ((3 ^ (c.rise % 4) % 5 : ℕ) : ℤ) := by
    exact_mod_cast pow_mod_periodic 3 5 4 c.rise (by decide) (by decide)
  have hmod : ((c.rise + c.fall) % 4 + c.rise % 4) % 4 = 0 := by
    have : 2 * c.rise + c.fall = (c.rise + c.fall) + c.rise := by omega
    rw [this, Nat.dvd_iff_mod_eq_zero, Nat.add_mod] at h4
    exact h4
  have hS4 : (c.rise + c.fall) % 4 < 4 := Nat.mod_lt _ (by decide)
  have hK4 : c.rise % 4 < 4 := Nat.mod_lt _ (by decide)
  have hmod_eq : (2 : ℤ) ^ (c.rise + c.fall) % 5 = (3 : ℤ) ^ c.rise % 5 := by
    rw [show (2 : ℤ) ^ (c.rise + c.fall) = ((2 ^ (c.rise + c.fall) : ℕ) : ℤ) by push_cast; rfl,
      show (3 : ℤ) ^ c.rise = ((3 ^ c.rise : ℕ) : ℤ) by push_cast; rfl, h2, h3]
    interval_cases ((c.rise + c.fall) % 4) <;> interval_cases (c.rise % 4) <;> simp_all
  omega

private theorem fallSum_single_mod_five {c : Circuit} (h4 : 4 ∣ (2 * c.rise + c.fall)) :
    (5 : ℤ) ∣ ((circuitFallSum [c] : ℤ) - (3 : ℤ) ^ c.rise * (if c.rise % 2 = 1 then 2 else 0)) := by
  have hf : (circuitFallSum [c] : ℤ) = (2 : ℤ) ^ c.rise * ((2 : ℤ) ^ c.fall - 1) := by
    simp only [circuitFallSum, circuitOdds, List.map_nil, List.sum_nil, pow_zero, one_mul,
      mul_zero, add_zero]
    push_cast [Nat.cast_sub (Nat.one_le_two_pow (n := c.fall))]; ring
  rw [hf]
  have h2k : (((2 ^ c.rise : ℕ) : ℤ)) % 5 = ((2 ^ (c.rise % 4) % 5 : ℕ) : ℤ) := by
    exact_mod_cast pow_mod_periodic 2 5 4 c.rise (by decide) (by decide)
  have h2l : (((2 ^ c.fall : ℕ) : ℤ)) % 5 = ((2 ^ (c.fall % 4) % 5 : ℕ) : ℤ) := by
    exact_mod_cast pow_mod_periodic 2 5 4 c.fall (by decide) (by decide)
  have h3k : (((3 ^ c.rise : ℕ) : ℤ)) % 5 = ((3 ^ (c.rise % 4) % 5 : ℕ) : ℤ) := by
    exact_mod_cast pow_mod_periodic 3 5 4 c.rise (by decide) (by decide)
  have h4' : (2 * (c.rise % 4) + c.fall % 4) % 4 = 0 := by
    rw [Nat.dvd_iff_mod_eq_zero] at h4
    omega
  have hk4 : c.rise % 4 < 4 := Nat.mod_lt _ (by decide)
  have hl4 : c.fall % 4 < 4 := Nat.mod_lt _ (by decide)
  have hpar : c.rise % 2 = c.rise % 4 % 2 := (Nat.mod_mod_of_dvd c.rise (by decide : 2 ∣ 4)).symm
  have hmod_eq : ((2 : ℤ) ^ c.rise * ((2 : ℤ) ^ c.fall - 1)) % 5 =
      ((3 : ℤ) ^ c.rise * (if c.rise % 2 = 1 then 2 else 0)) % 5 := by
    rw [Int.mul_emod, Int.sub_emod, Int.mul_emod ((3 : ℤ) ^ c.rise),
      show (2 : ℤ) ^ c.rise = ((2 ^ c.rise : ℕ) : ℤ) by push_cast; rfl,
      show (2 : ℤ) ^ c.fall = ((2 ^ c.fall : ℕ) : ℤ) by push_cast; rfl,
      show (3 : ℤ) ^ c.rise = ((3 ^ c.rise : ℕ) : ℤ) by push_cast; rfl,
      h2k, h2l, h3k, hpar]
    interval_cases (c.rise % 4) <;> interval_cases (c.fall % 4) <;> simp_all
  omega

/-- **All-`m` Permutation-Invariant Mod-5 Obstruction (`mod_five_all_m_obstruction`):**
for ANY valid word `w` of ANY length `m ≥ 1` (even arbitrarily close to `3^K → 2^S`, where
Archimedean below-`crtMinQ` bounds fail!) such that every circuit satisfies `4 ∣ (2 k_i + l_i)`
and the number of odd-rise circuits is NOT a multiple of `5`:
`5 ∣ cutDen w` AND `¬ 5 ∣ circuitFallSum w`, hence `w` carries NO `d = 1` cycle (and no `3n + d`
cycle for any odd `d` with `5 ∤ d`, including `3n + 13` and `3n + 439`) in ANY circuit order! -/
theorem mod_five_all_m_obstruction {w : List Circuit}
    (hlt : 3 ^ circuitOdds w < 2 ^ circuitSteps w)
    (hall : ∀ c ∈ w, 4 ∣ (2 * c.rise + c.fall))
    (hcnt : ¬ 5 ∣ (w.filter (fun c => decide (c.rise % 2 = 1))).length) :
    5 ∣ cutDen w ∧ ¬ 5 ∣ circuitFallSum w ∧
    (∀ d, d % 2 = 1 → ¬ 5 ∣ d → ¬ ∃ x, DPath d x w x) := by
  have hdet : ∀ c ∈ w, (5 : ℤ) ∣ circuitDetZ c := fun c hc => circuitDetZ_five_dvd (hall c hc)
  obtain ⟨hDz, hFz⟩ := fallSum_mod_of_local_det_dvd 5 w hdet
  have hD : 5 ∣ cutDen w := by
    have hcast : ((cutDen w : ℕ) : ℤ) = (2 : ℤ) ^ circuitSteps w - 3 ^ circuitOdds w := by
      unfold cutDen; push_cast [Nat.cast_sub hlt.le]; ring
    rw [← hcast] at hDz
    exact Int.natCast_dvd_natCast.mp hDz
  have hlin_cong : (5 : ℤ) ∣
      (linFallSum (circuitOdds w) w -
        (3 : ℤ) ^ circuitOdds w * (2 * ((w.filter (fun c => decide (c.rise % 2 = 1))).length : ℤ))) := by
    -- Prove termwise over `w`
    have hterm : ∀ (l : List Circuit), (∀ c ∈ l, 4 ∣ (2 * c.rise + c.fall)) →
        (∀ c ∈ l, c.rise ≤ circuitOdds w) →
        (5 : ℤ) ∣ (linFallSum (circuitOdds w) l -
          (3 : ℤ) ^ circuitOdds w * (2 * ((l.filter (fun c => decide (c.rise % 2 = 1))).length : ℤ))) := by
      intro l
      induction l with
      | nil => intros; simp [linFallSum]
      | cons c cs ih =>
        intro hl hle
        have ih' := ih (fun c' hc' => hl c' (by simp [hc'])) (fun c' hc' => hle c' (by simp [hc']))
        have hc5 := fallSum_single_mod_five (hl c (by simp))
        have hcle := hle c (by simp)
        have h3mul : (5 : ℤ) ∣ ((3 : ℤ) ^ (circuitOdds w - c.rise) * (circuitFallSum [c] : ℤ) -
            (3 : ℤ) ^ circuitOdds w * (if c.rise % 2 = 1 then 2 else 0)) := by
          have hexp : (3 : ℤ) ^ (circuitOdds w - c.rise) * (3 : ℤ) ^ c.rise = (3 : ℤ) ^ circuitOdds w := by
            rw [← pow_add, Nat.sub_add_cancel hcle]
          have hrew : (3 : ℤ) ^ (circuitOdds w - c.rise) * (circuitFallSum [c] : ℤ) -
              (3 : ℤ) ^ circuitOdds w * (if c.rise % 2 = 1 then 2 else 0) =
            (3 : ℤ) ^ (circuitOdds w - c.rise) *
              ((circuitFallSum [c] : ℤ) - (3 : ℤ) ^ c.rise * (if c.rise % 2 = 1 then 2 else 0)) := by
            rw [mul_sub, ← mul_assoc, hexp]
          rw [hrew]
          exact dvd_mul_of_dvd_right hc5 _
        have hsum := dvd_add h3mul ih'
        have hstep : linFallSum (circuitOdds w) (c :: cs) -
            (3 : ℤ) ^ circuitOdds w * (2 * (((c :: cs).filter (fun c => decide (c.rise % 2 = 1))).length : ℤ)) =
          ((3 : ℤ) ^ (circuitOdds w - c.rise) * (circuitFallSum [c] : ℤ) -
            (3 : ℤ) ^ circuitOdds w * (if c.rise % 2 = 1 then 2 else 0)) +
          (linFallSum (circuitOdds w) cs -
            (3 : ℤ) ^ circuitOdds w * (2 * ((cs.filter (fun c => decide (c.rise % 2 = 1))).length : ℤ))) := by
          unfold linFallSum
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          by_cases hp : c.rise % 2 = 1 <;> simp [hp] <;> ring
        rw [hstep]
        exact hsum
    exact hterm w hall (fun c hc =>
      List.single_le_sum (fun x _ => Nat.zero_le x) _ (List.mem_map_of_mem hc))
  have hF_not_dvd : ¬ 5 ∣ circuitFallSum w := by
    intro hF5
    have hFz' : (5 : ℤ) ∣ (circuitFallSum w : ℤ) := Int.natCast_dvd_natCast.mpr hF5
    have hcomb : (5 : ℤ) ∣
        ((3 : ℤ) ^ circuitOdds w * (2 * ((w.filter (fun c => decide (c.rise % 2 = 1))).length : ℤ))) := by
      have : (3 : ℤ) ^ circuitOdds w * (2 * ((w.filter (fun c => decide (c.rise % 2 = 1))).length : ℤ)) =
          (circuitFallSum w : ℤ) -
          ((circuitFallSum w : ℤ) - linFallSum (circuitOdds w) w) -
          (linFallSum (circuitOdds w) w -
            (3 : ℤ) ^ circuitOdds w * (2 * ((w.filter (fun c => decide (c.rise % 2 = 1))).length : ℤ))) := by ring
      rw [this]
      exact dvd_sub (dvd_sub hFz' hFz) hlin_cong
    have hnat : 5 ∣ 3 ^ circuitOdds w * (2 * (w.filter (fun c => decide (c.rise % 2 = 1))).length) := by
      exact_mod_cast hcomb
    have hp5 := Nat.prime_five
    have hcop3 : Nat.Coprime 5 (3 ^ circuitOdds w) :=
      ((hp5.coprime_iff_not_dvd).mpr (by decide)).pow_right _
    have hcop2 : Nat.Coprime 5 2 := (hp5.coprime_iff_not_dvd).mpr (by decide)
    exact hcnt (hcop2.dvd_of_dvd_mul_left (hcop3.dvd_of_dvd_mul_left hnat))
  refine ⟨hD, hF_not_dvd, ?_⟩
  rintro d hd h5d ⟨x, hpath⟩
  have hne : w ≠ [] := by
    rintro rfl; simp [circuitOdds, circuitSteps] at hlt
  have v := dpath_valid hpath
  have hdvd := (dpath_cycle_iff_cut_dvd hd v hne hlt).mp ⟨x, hpath⟩
  have h5dF : 5 ∣ d * circuitFallSum w := dvd_trans hD hdvd
  rcases Nat.prime_five.dvd_mul.mp h5dF with h | h
  · exact h5d h
  · exact hF_not_dvd h

/-- Weight modulo `7` for a circuit with `2 ∣ k` and `3 ∣ (k/2 + l)`:
`0` if `l ≡ 0 (mod 3)`, `4` if `l ≡ 1 (mod 3)`, `6` if `l ≡ 2 (mod 3)`. -/
def mod7Weight (c : Circuit) : ℕ :=
  if c.fall % 3 = 1 then 4 else if c.fall % 3 = 2 then 6 else 0

private theorem circuitDetZ_seven_dvd {c : Circuit} (he : c.rise % 2 = 0)
    (h3 : 3 ∣ (c.rise / 2 + c.fall)) : (7 : ℤ) ∣ circuitDetZ c := by
  unfold circuitDetZ
  have h2 : (((2 ^ (c.rise + c.fall) : ℕ) : ℤ)) % 7 = ((2 ^ ((c.rise + c.fall) % 3) % 7 : ℕ) : ℤ) := by
    exact_mod_cast pow_mod_periodic 2 7 3 (c.rise + c.fall) (by decide) (by decide)
  have h3p : (((3 ^ c.rise : ℕ) : ℤ)) % 7 = ((3 ^ (c.rise % 6) % 7 : ℕ) : ℤ) := by
    exact_mod_cast pow_mod_periodic 3 7 6 c.rise (by decide) (by decide)
  have hmod : ((c.rise + c.fall) % 3 + c.rise % 6) % 3 = 0 := by
    rw [Nat.dvd_iff_mod_eq_zero] at h3
    omega
  have he6 : c.rise % 6 % 2 = 0 := by omega
  have hS3 : (c.rise + c.fall) % 3 < 3 := Nat.mod_lt _ (by decide)
  have hK6 : c.rise % 6 < 6 := Nat.mod_lt _ (by decide)
  have hmod_eq : (2 : ℤ) ^ (c.rise + c.fall) % 7 = (3 : ℤ) ^ c.rise % 7 := by
    rw [show (2 : ℤ) ^ (c.rise + c.fall) = ((2 ^ (c.rise + c.fall) : ℕ) : ℤ) by push_cast; rfl,
      show (3 : ℤ) ^ c.rise = ((3 ^ c.rise : ℕ) : ℤ) by push_cast; rfl, h2, h3p]
    interval_cases ((c.rise + c.fall) % 3) <;> interval_cases (c.rise % 6) <;> simp_all
  omega

private theorem fallSum_single_mod_seven {c : Circuit} (he : c.rise % 2 = 0)
    (h3 : 3 ∣ (c.rise / 2 + c.fall)) :
    (7 : ℤ) ∣ ((circuitFallSum [c] : ℤ) - (3 : ℤ) ^ c.rise * (mod7Weight c : ℤ)) := by
  have hf : (circuitFallSum [c] : ℤ) = (2 : ℤ) ^ c.rise * ((2 : ℤ) ^ c.fall - 1) := by
    simp only [circuitFallSum, circuitOdds, List.map_nil, List.sum_nil, pow_zero, one_mul,
      mul_zero, add_zero]
    push_cast [Nat.cast_sub (Nat.one_le_two_pow (n := c.fall))]; ring
  rw [hf]
  have h2k : (((2 ^ c.rise : ℕ) : ℤ)) % 7 = ((2 ^ (c.rise % 3) % 7 : ℕ) : ℤ) := by
    exact_mod_cast pow_mod_periodic 2 7 3 c.rise (by decide) (by decide)
  have h2l : (((2 ^ c.fall : ℕ) : ℤ)) % 7 = ((2 ^ (c.fall % 3) % 7 : ℕ) : ℤ) := by
    exact_mod_cast pow_mod_periodic 2 7 3 c.fall (by decide) (by decide)
  have h3k : (((3 ^ c.rise : ℕ) : ℤ)) % 7 = ((3 ^ (c.rise % 6) % 7 : ℕ) : ℤ) := by
    exact_mod_cast pow_mod_periodic 3 7 6 c.rise (by decide) (by decide)
  have hk6 : c.rise % 6 < 6 := Nat.mod_lt _ (by decide)
  have hl3 : c.fall % 3 < 3 := Nat.mod_lt _ (by decide)
  have hk3_eq : c.rise % 3 = c.rise % 6 % 3 := (Nat.mod_mod_of_dvd c.rise (by decide : 3 ∣ 6)).symm
  have hrel : (c.rise % 6 / 2 + c.fall % 3) % 3 = 0 := by
    rw [Nat.dvd_iff_mod_eq_zero] at h3
    omega
  have he6 : c.rise % 6 % 2 = 0 := by omega
  have hmod_eq : ((2 : ℤ) ^ c.rise * ((2 : ℤ) ^ c.fall - 1)) % 7 =
      ((3 : ℤ) ^ c.rise * (mod7Weight c : ℤ)) % 7 := by
    rw [Int.mul_emod, Int.sub_emod, Int.mul_emod ((3 : ℤ) ^ c.rise),
      show (2 : ℤ) ^ c.rise = ((2 ^ c.rise : ℕ) : ℤ) by push_cast; rfl,
      show (2 : ℤ) ^ c.fall = ((2 ^ c.fall : ℕ) : ℤ) by push_cast; rfl,
      show (3 : ℤ) ^ c.rise = ((3 ^ c.rise : ℕ) : ℤ) by push_cast; rfl,
      h2k, h2l, h3k, hk3_eq]
    unfold mod7Weight
    interval_cases (c.rise % 6) <;> interval_cases (c.fall % 3) <;> simp_all
  omega

/-- **All-`m` Permutation-Invariant Mod-7 Obstruction (`mod_seven_all_m_obstruction`):**
for ANY valid word `w` of ANY length `m ≥ 1` where every circuit has `2 ∣ k_i` and
`3 ∣ (k_i / 2 + l_i)`, and `7 ∤ ∑ mod7Weight c`:
`7 ∣ cutDen w` AND `¬ 7 ∣ circuitFallSum w`, hence `w` carries NO `d = 1` cycle — AND no
`3n + 5`, `3n + 13`, or `3n + 439` cycle — in ANY circuit order, even arbitrarily close to
`3^K → 2^S`! -/
theorem mod_seven_all_m_obstruction {w : List Circuit}
    (hlt : 3 ^ circuitOdds w < 2 ^ circuitSteps w)
    (hall : ∀ c ∈ w, c.rise % 2 = 0 ∧ 3 ∣ (c.rise / 2 + c.fall))
    (hcnt : ¬ 7 ∣ (w.map mod7Weight).sum) :
    7 ∣ cutDen w ∧ ¬ 7 ∣ circuitFallSum w ∧
    (∀ d, d % 2 = 1 → ¬ 7 ∣ d → ¬ ∃ x, DPath d x w x) := by
  have hdet : ∀ c ∈ w, (7 : ℤ) ∣ circuitDetZ c :=
    fun c hc => circuitDetZ_seven_dvd (hall c hc).1 (hall c hc).2
  obtain ⟨hDz, hFz⟩ := fallSum_mod_of_local_det_dvd 7 w hdet
  have hD : 7 ∣ cutDen w := by
    have hcast : ((cutDen w : ℕ) : ℤ) = (2 : ℤ) ^ circuitSteps w - 3 ^ circuitOdds w := by
      unfold cutDen; push_cast [Nat.cast_sub hlt.le]; ring
    rw [← hcast] at hDz
    exact Int.natCast_dvd_natCast.mp hDz
  have hlin_cong : (7 : ℤ) ∣
      (linFallSum (circuitOdds w) w - (3 : ℤ) ^ circuitOdds w * ((w.map mod7Weight).sum : ℤ)) := by
    have hterm : ∀ (l : List Circuit),
        (∀ c ∈ l, c.rise % 2 = 0 ∧ 3 ∣ (c.rise / 2 + c.fall)) →
        (∀ c ∈ l, c.rise ≤ circuitOdds w) →
        (7 : ℤ) ∣ (linFallSum (circuitOdds w) l -
          (3 : ℤ) ^ circuitOdds w * ((l.map mod7Weight).sum : ℤ)) := by
      intro l
      induction l with
      | nil => intros; simp [linFallSum]
      | cons c cs ih =>
        intro hl hle
        have ih' := ih (fun c' hc' => hl c' (by simp [hc'])) (fun c' hc' => hle c' (by simp [hc']))
        have hc7 := fallSum_single_mod_seven (hl c (by simp)).1 (hl c (by simp)).2
        have hcle := hle c (by simp)
        have h3mul : (7 : ℤ) ∣ ((3 : ℤ) ^ (circuitOdds w - c.rise) * (circuitFallSum [c] : ℤ) -
            (3 : ℤ) ^ circuitOdds w * (mod7Weight c : ℤ)) := by
          have hexp : (3 : ℤ) ^ (circuitOdds w - c.rise) * (3 : ℤ) ^ c.rise = (3 : ℤ) ^ circuitOdds w := by
            rw [← pow_add, Nat.sub_add_cancel hcle]
          have hrew : (3 : ℤ) ^ (circuitOdds w - c.rise) * (circuitFallSum [c] : ℤ) -
              (3 : ℤ) ^ circuitOdds w * (mod7Weight c : ℤ) =
            (3 : ℤ) ^ (circuitOdds w - c.rise) *
              ((circuitFallSum [c] : ℤ) - (3 : ℤ) ^ c.rise * (mod7Weight c : ℤ)) := by
            rw [mul_sub, ← mul_assoc, hexp]
          rw [hrew]
          exact dvd_mul_of_dvd_right hc7 _
        have hsum := dvd_add h3mul ih'
        have hstep : linFallSum (circuitOdds w) (c :: cs) -
            (3 : ℤ) ^ circuitOdds w * (((c :: cs).map mod7Weight).sum : ℤ) =
          ((3 : ℤ) ^ (circuitOdds w - c.rise) * (circuitFallSum [c] : ℤ) -
            (3 : ℤ) ^ circuitOdds w * (mod7Weight c : ℤ)) +
          (linFallSum (circuitOdds w) cs -
            (3 : ℤ) ^ circuitOdds w * ((cs.map mod7Weight).sum : ℤ)) := by
          unfold linFallSum
          simp only [List.map_cons, List.sum_cons, Nat.cast_add]
          ring
        rw [hstep]
        exact hsum
    exact hterm w hall (fun c hc =>
      List.single_le_sum (fun x _ => Nat.zero_le x) _ (List.mem_map_of_mem hc))
  have hF_not_dvd : ¬ 7 ∣ circuitFallSum w := by
    intro hF7
    have hFz' : (7 : ℤ) ∣ (circuitFallSum w : ℤ) := Int.natCast_dvd_natCast.mpr hF7
    have hcomb : (7 : ℤ) ∣ ((3 : ℤ) ^ circuitOdds w * ((w.map mod7Weight).sum : ℤ)) := by
      have : (3 : ℤ) ^ circuitOdds w * ((w.map mod7Weight).sum : ℤ) =
          (circuitFallSum w : ℤ) -
          ((circuitFallSum w : ℤ) - linFallSum (circuitOdds w) w) -
          (linFallSum (circuitOdds w) w - (3 : ℤ) ^ circuitOdds w * ((w.map mod7Weight).sum : ℤ)) := by ring
      rw [this]
      exact dvd_sub (dvd_sub hFz' hFz) hlin_cong
    have hnat : 7 ∣ 3 ^ circuitOdds w * (w.map mod7Weight).sum := by exact_mod_cast hcomb
    have hp7 : Nat.Prime 7 := by decide
    have hcop3 : Nat.Coprime 7 (3 ^ circuitOdds w) :=
      ((hp7.coprime_iff_not_dvd).mpr (by decide)).pow_right _
    exact hcnt (hcop3.dvd_of_dvd_mul_left hnat)
  refine ⟨hD, hF_not_dvd, ?_⟩
  rintro d hd h7d ⟨x, hpath⟩
  have hne : w ≠ [] := by rintro rfl; simp [circuitOdds, circuitSteps] at hlt
  have v := dpath_valid hpath
  have hdvd := (dpath_cycle_iff_cut_dvd hd v hne hlt).mp ⟨x, hpath⟩
  have h7dF : 7 ∣ d * circuitFallSum w := dvd_trans hD hdvd
  rcases (by decide : Nat.Prime 7).dvd_mul.mp h7dF with h | h
  · exact h7d h
  · exact hF_not_dvd h

end TranspositionAndModP

/-! ## Section 5: Pillar 3 — Honest Boundary Audit Against Wave 13D's 5 Countermodels -/

section CountermodelBoundaryAudit

/-- The 7-circuit signature of `3n + 5`'s `347`-cycle (`K = 17, S = 27, D = 5,077,565`). -/
def sig347 : List Circuit :=
  [⟨5, 2⟩, ⟨5, 1⟩, ⟨1, 1⟩, ⟨1, 3⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩]

/-- The 48-circuit signature of `3n + 439`'s `4513`-cycle (`K = 126, S = 200`, Wave 13D CM3). -/
def sig4513 : List Circuit :=
  [⟨3, 1⟩, ⟨7, 1⟩, ⟨2, 2⟩, ⟨6, 2⟩, ⟨1, 1⟩, ⟨1, 3⟩, ⟨2, 1⟩, ⟨6, 1⟩,
   ⟨5, 2⟩, ⟨3, 1⟩, ⟨8, 1⟩, ⟨1, 1⟩, ⟨3, 1⟩, ⟨3, 1⟩, ⟨4, 2⟩, ⟨1, 1⟩,
   ⟨5, 2⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 2⟩, ⟨2, 2⟩, ⟨4, 1⟩, ⟨4, 1⟩,
   ⟨1, 1⟩, ⟨7, 2⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩,
   ⟨2, 1⟩, ⟨1, 1⟩, ⟨4, 2⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨2, 2⟩, ⟨3, 1⟩,
   ⟨2, 3⟩, ⟨2, 1⟩, ⟨2, 7⟩, ⟨1, 1⟩, ⟨3, 1⟩, ⟨2, 3⟩, ⟨3, 1⟩, ⟨3, 5⟩]

/-- **Countermodel 1 (`3n - 1` sign flip):**
`[(2, 1)]` (valley `5`) and `[(4, 1), (3, 3)]` (valley `17`) both satisfy `|2^S - 3^K| ∣ F(w)`,
but fail the positive-sign condition `3^K < 2^S` and so carry no cycle for any `d > 0`. -/
theorem countermodel_1_minus_sign_flip :
    2 ^ circuitSteps [⟨2, 1⟩] < 3 ^ circuitOdds [⟨2, 1⟩] ∧
    (3 ^ circuitOdds [⟨2, 1⟩] - 2 ^ circuitSteps [⟨2, 1⟩]) ∣ circuitFallSum [⟨2, 1⟩] ∧
    2 ^ circuitSteps [⟨4, 1⟩, ⟨3, 3⟩] < 3 ^ circuitOdds [⟨4, 1⟩, ⟨3, 3⟩] ∧
    (3 ^ circuitOdds [⟨4, 1⟩, ⟨3, 3⟩] - 2 ^ circuitSteps [⟨4, 1⟩, ⟨3, 3⟩]) ∣
      circuitFallSum [⟨4, 1⟩, ⟨3, 3⟩] := by
  decide

/-- **Countermodel 2 (`3n + 5` cycles `23`, `187`, `347`) separated from `d = 1`:**
- `23` (`m=2`) and `187` (`m=6`) are blocked for `d = 1` directly by `F < crtMinQ * D`.
- `347` (`m=7`) has `F ≥ crtMinQ * D` (`70.4 ≥ 32`) — demonstrating the convergent-close
  boundary — yet is blocked for `d = 1` by the open CRT gap `(32·D, 224·D)` (and by `5 ∣ D, 5 ∤ F`). -/
theorem countermodel_2_plus5_crt_exclusions :
    -- 23-cycle: below crtMinQ = 20
    circuitFallSum [⟨2, 1⟩, ⟨1, 1⟩] < crtMinQ 2 1 * cutDen [⟨2, 1⟩, ⟨1, 1⟩] ∧
    -- 187-cycle: below crtMinQ = 192
    circuitFallSum [⟨6, 1⟩, ⟨3, 1⟩, ⟨2, 1⟩, ⟨1, 2⟩, ⟨1, 1⟩, ⟨4, 4⟩] <
      crtMinQ 6 4 * cutDen [⟨6, 1⟩, ⟨3, 1⟩, ⟨2, 1⟩, ⟨1, 2⟩, ⟨1, 1⟩, ⟨4, 4⟩] ∧
    -- 347-cycle: carries a 3n+5 cycle, exceeds crtMinQ = 32, yet sits in open CRT gap (32D, 224D)
    (∃ x, DPath 5 x sig347 x) ∧
    crtMinQ 5 1 * cutDen sig347 < circuitFallSum sig347 ∧
    circuitFallSum sig347 < (crtMinQ 5 1 + crtStep 5) * cutDen sig347 ∧
    ¬ ∃ x, CircuitPath x sig347 x := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, ?_⟩
  · exact (dpath_cycle_iff_cut_dvd (by decide) (by decide) (by simp [sig347]) (by decide)).mpr
      (by decide)
  · have hlast : sig347 = [⟨5, 2⟩, ⟨5, 1⟩, ⟨1, 1⟩, ⟨1, 3⟩, ⟨2, 1⟩, ⟨2, 1⟩] ++ [⟨1, 1⟩] := rfl
    exact no_cycle_of_valley_mod_gap hlast (Or.inr ⟨0, by decide, by decide⟩)

/-- **Countermodel 2b (`3n + 13` cycles `251` and `283`) separated from `d = 1`:**
- `251` (`m=2`) sits below `crtMinQ 3 2 = 24`;
- `283` (`m=3`, convergent `(K, S) = (5, 8), D = 13`) exceeds `crtMinQ 3 1 = 8`, yet sits
  strictly inside the open CRT gap `(8·D, 56·D)`. -/
theorem countermodel_plus13_crt_exclusions :
    circuitFallSum [⟨3, 1⟩, ⟨2, 2⟩] < crtMinQ 3 2 * cutDen [⟨3, 1⟩, ⟨2, 2⟩] ∧
    crtMinQ 3 1 * cutDen [⟨3, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩] < circuitFallSum [⟨3, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩] ∧
    circuitFallSum [⟨3, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩] <
      (crtMinQ 3 1 + crtStep 3) * cutDen [⟨3, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩] ∧
    ¬ ∃ x, CircuitPath x [⟨3, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩] x := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have hlast : ([⟨3, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩] : List Circuit) = [⟨3, 1⟩, ⟨1, 1⟩] ++ [⟨1, 1⟩] := rfl
  exact no_cycle_of_valley_mod_gap hlast (Or.inr ⟨0, by decide, by decide⟩)

/-- **Countermodel 3 (`3n + 439`'s 48-circuit `4513`-cycle, `K = 126, S = 200`) separated from `d = 1`:**
1. `sig4513` carries an explicit 48-circuit `3n + 439` cycle;
2. At its 1-circuit rotation (starting at `(7, 1)` after `(3, 1)`), `F(σw) < crtMinQ 7 1 * D`
   (`19.535 < 128`), unconditionally blocking any `d = 1` cycle via `no_cycle_of_rotated`! -/
theorem countermodel_3_plus439_crt_exclusion :
    sig4513.length = 48 ∧
    (∃ x, DPath 439 x sig4513 x) ∧
    circuitFallSum (sig4513.drop 1 ++ sig4513.take 1) <
      crtMinQ 7 1 * cutDen (sig4513.drop 1 ++ sig4513.take 1) ∧
    ¬ ∃ x, CircuitPath x sig4513 x := by
  refine ⟨rfl, ?_, by decide, ?_⟩
  · exact (dpath_cycle_iff_cut_dvd (by decide) (by decide) (by simp [sig4513]) (by decide)).mpr
      (by decide)
  · have hsplit : sig4513 = sig4513.take 1 ++ sig4513.drop 1 := (List.take_append_drop 1 sig4513).symm
    rw [hsplit]
    apply no_cycle_of_rotated
    have hrot : sig4513.drop 1 ++ sig4513.take 1 =
        ⟨7, 1⟩ :: (sig4513.drop 2 ++ [⟨3, 1⟩]) := rfl
    have hlast : ⟨7, 1⟩ :: (sig4513.drop 2 ++ [⟨3, 1⟩]) =
        sig4513.drop 1 ++ [⟨3, 1⟩] := rfl
    rw [hrot]
    exact no_cycle_of_valley_mod_gap hlast (Or.inl (by decide))

/-- **Countermodel 4 (Wave 13D rational spread-escape witness `[(40, 1), (1, 23)]`, `D = 2^65 - 3^41`):**
carries a `3n + D` cycle with `y/D ≥ (x/D)^4`, yet for `d = 1` sits 60 billion times below
`crtMinQ 40 23 = 5 · 2^40`, hence carries NO `d = 1` cycle. -/
theorem countermodel_4_rational_family_crt_separation :
    (∃ x, DPath (cutDen [⟨40, 1⟩, ⟨1, 23⟩]) x [⟨40, 1⟩, ⟨1, 23⟩] x) ∧
    circuitFallSum [⟨40, 1⟩, ⟨1, 23⟩] < crtMinQ 40 23 * cutDen [⟨40, 1⟩, ⟨1, 23⟩] ∧
    ¬ ∃ x, CircuitPath x [⟨40, 1⟩, ⟨1, 23⟩] x := by
  refine ⟨?_, by decide, ?_⟩
  · exact (dpath_cycle_iff_cut_dvd (by decide) (by decide) (by simp) (by decide)).mpr
      ⟨circuitFallSum [⟨40, 1⟩, ⟨1, 23⟩], rfl⟩
  · have hlast : ([⟨40, 1⟩, ⟨1, 23⟩] : List Circuit) = [⟨40, 1⟩] ++ [⟨1, 23⟩] := rfl
    exact no_cycle_of_valley_mod_gap hlast (Or.inl (by decide))

/-- **Honest Boundary Theorem 1 (Convergent-close reopening of `F ≥ crtMinQ * D`):**
for the 3-circuit convergent word `[(5, 1), (7, 4), (5, 5)]` (`K = 17, S = 27, D = 5,077,565`),
`crtMinQ * D ≤ F(σw)` holds at ALL THREE cyclic cuts! Thus the below-`crtMinQ` inequality alone
cannot exclude convergent-close words; closing them requires either open-gap CRT intervals
or modulo-`D` prime/residue cancellation (here `5 ∣ D` and `5 ∤ F`). -/
theorem boundary_reopening_convergent_close :
    let w0 : List Circuit := [⟨5, 1⟩, ⟨7, 4⟩, ⟨5, 5⟩]
    let w1 : List Circuit := [⟨7, 4⟩, ⟨5, 5⟩, ⟨5, 1⟩]
    let w2 : List Circuit := [⟨5, 5⟩, ⟨5, 1⟩, ⟨7, 4⟩]
    crtMinQ 5 5 * cutDen w0 ≤ circuitFallSum w0 ∧
    crtMinQ 7 1 * cutDen w1 ≤ circuitFallSum w1 ∧
    crtMinQ 5 4 * cutDen w2 ≤ circuitFallSum w2 ∧
    (5 ∣ cutDen w0 ∧ ¬ 5 ∣ circuitFallSum w0) ∧
    ¬ ∃ x, CircuitPath x w0 x := by
  refine ⟨by decide, by decide, by decide, ⟨by decide, by decide⟩, ?_⟩
  have hlast : ([⟨5, 1⟩, ⟨7, 4⟩, ⟨5, 5⟩] : List Circuit) = [⟨5, 1⟩, ⟨7, 4⟩] ++ [⟨5, 5⟩] := rfl
  exact no_cycle_of_valley_mod_gap hlast (Or.inr ⟨0, by decide, by decide⟩)

/-- **Honest Boundary Theorem 2 (Single-prime blindness):**
for any `t ≥ 1`, the `5t`-circuit word `[(1, 2)]^(5t)` satisfies BOTH `5 ∣ cutDen w` AND
`5 ∣ circuitFallSum w` (so mod-`5` congruence is completely blind to it — though our
`no_cycle_of_all_fall_ge_rise` kills it immediately!). Likewise `[(2, 2)]^(7t)` has BOTH
`7 ∣ cutDen w` AND `7 ∣ circuitFallSum w`. No single prime `p` can close all words alone. -/
theorem boundary_mod_p_blindness (t : ℕ) (ht : 1 ≤ t) :
    let w5 := List.replicate (5 * t) ⟨1, 2⟩
    let w7 := List.replicate (7 * t) ⟨2, 2⟩
    (5 ∣ cutDen w5 ∧ 5 ∣ circuitFallSum w5) ∧
    (7 ∣ cutDen w7 ∧ 7 ∣ circuitFallSum w7) := by
  intro w5 w7
  have hlt5 : 3 ^ circuitOdds w5 < 2 ^ circuitSteps w5 := by
    have hK : circuitOdds w5 = 5 * t := by simp [w5, circuitOdds]
    have hS : circuitSteps w5 = 15 * t := by simp [w5, circuitSteps]; omega
    rw [hK, hS]
    have : 2 ^ (15 * t) = 8 ^ (5 * t) := by
      have : 15 * t = 3 * (5 * t) := by omega
      rw [this, pow_mul]; norm_num
    rw [this]
    exact Nat.pow_lt_pow_left (by decide : 3 < 8) (by omega)
  have hlt7 : 3 ^ circuitOdds w7 < 2 ^ circuitSteps w7 := by
    have hK : circuitOdds w7 = 14 * t := by simp [w7, circuitOdds]; omega
    have hS : circuitSteps w7 = 28 * t := by simp [w7, circuitSteps]; omega
    rw [hK, hS]
    have : 2 ^ (28 * t) = 4 ^ (14 * t) := by
      have : 28 * t = 2 * (14 * t) := by omega
      rw [this, pow_mul]; norm_num
    rw [this]
    exact Nat.pow_lt_pow_left (by decide : 3 < 4) (by omega)
  constructor
  · have hall5 : ∀ c ∈ w5, 4 ∣ (2 * c.rise + c.fall) := by
      intro c hc; rw [List.eq_of_mem_replicate hc]; decide
    have hdet5 : ∀ c ∈ w5, (5 : ℤ) ∣ circuitDetZ c := fun c hc => circuitDetZ_five_dvd (hall5 c hc)
    obtain ⟨hDz, hFz⟩ := fallSum_mod_of_local_det_dvd 5 w5 hdet5
    have hD5 : 5 ∣ cutDen w5 := by
      have hcast : ((cutDen w5 : ℕ) : ℤ) = (2 : ℤ) ^ circuitSteps w5 - 3 ^ circuitOdds w5 := by
        unfold cutDen; push_cast [Nat.cast_sub hlt5.le]; ring
      rw [← hcast] at hDz; exact Int.natCast_dvd_natCast.mp hDz
    have hF5 : 5 ∣ circuitFallSum w5 := by
      have hlin5 : (5 : ℤ) ∣ linFallSum (circuitOdds w5) w5 := by
        unfold linFallSum
        have hK : circuitOdds w5 = 5 * t := by simp [w5, circuitOdds]
        rw [hK]
        simp only [w5, List.map_replicate, List.sum_replicate]
        refine ⟨(t : ℤ) * ((3 : ℤ) ^ (5 * t - 1) * (circuitFallSum [⟨1, 2⟩] : ℤ)), ?_⟩
        ring
      have : (5 : ℤ) ∣ (circuitFallSum w5 : ℤ) := by
        have h := dvd_add hFz hlin5
        simpa using h
      exact Int.natCast_dvd_natCast.mp this
    exact ⟨hD5, hF5⟩
  · have hall7 : ∀ c ∈ w7, c.rise % 2 = 0 ∧ 3 ∣ (c.rise / 2 + c.fall) := by
      intro c hc; rw [List.eq_of_mem_replicate hc]; decide
    have hdet7 : ∀ c ∈ w7, (7 : ℤ) ∣ circuitDetZ c :=
      fun c hc => circuitDetZ_seven_dvd (hall7 c hc).1 (hall7 c hc).2
    obtain ⟨hDz, hFz⟩ := fallSum_mod_of_local_det_dvd 7 w7 hdet7
    have hD7 : 7 ∣ cutDen w7 := by
      have hcast : ((cutDen w7 : ℕ) : ℤ) = (2 : ℤ) ^ circuitSteps w7 - 3 ^ circuitOdds w7 := by
        unfold cutDen; push_cast [Nat.cast_sub hlt7.le]; ring
      rw [← hcast] at hDz; exact Int.natCast_dvd_natCast.mp hDz
    have hF7 : 7 ∣ circuitFallSum w7 := by
      have hlin7 : (7 : ℤ) ∣ linFallSum (circuitOdds w7) w7 := by
        unfold linFallSum
        have hK : circuitOdds w7 = 14 * t := by simp [w7, circuitOdds]; omega
        rw [hK]
        simp only [w7, List.map_replicate, List.sum_replicate]
        refine ⟨(t : ℤ) * ((3 : ℤ) ^ (14 * t - 2) * (circuitFallSum [⟨2, 2⟩] : ℤ)), ?_⟩
        ring
      have : (7 : ℤ) ∣ (circuitFallSum w7 : ℤ) := by
        have h := dvd_add hFz hlin7
        simpa using h
      exact Int.natCast_dvd_natCast.mp this
    exact ⟨hD7, hF7⟩

end CountermodelBoundaryAudit

/-! ## Axiom Verification (Every Public Theorem) -/

#print axioms circuitSteps_eq_odds_add_falls
#print axioms circuitFalls_append
#print axioms circuitOdds_pos_of_valid
#print axioms cutDen_not_dvd_three
#print axioms cutDen_coprime_six
#print axioms fallSum_factor_two_pow
#print axioms fallSum_two_adic_exact
#print axioms fallSum_append_singleton_mod_three_pow
#print axioms fallSum_three_adic_parity
#print axioms fallSum_three_adic_exact_one
#print axioms circuit_valley_mod_three
#print axioms circuit_valley_crt
#print axioms cut_dvd_implies_quotient_crt
#print axioms circuit_quotient_on_crt_lattice
#print axioms circuitPath_one_eq_trivial
#print axioms circuit_nontrivial_quotient_lower
#print axioms no_cycle_of_quotient_gap
#print axioms no_cycle_of_valley_mod_gap
#print axioms no_cycle_of_nontrivial_crt_gap
#print axioms no_cycle_of_rotated
#print axioms circuitOffset_le_two_pow_falls
#print axioms fall_surplus_all_m_exclusion
#print axioms fall_surplus_two_pow_exclusion
#print axioms fallSum_contraction_le
#print axioms fallSum_contraction_lt
#print axioms no_cycle_of_all_fall_ge_rise
#print axioms fallSum_unit_replicate
#print axioms spikeWord_valid
#print axioms spikeWord_invariants
#print axioms single_spike_all_m_exclusion
#print axioms single_spike_k2_all_m
#print axioms rotated_spike_open_gap_all_m
#print axioms fallSum_swap_circuits
#print axioms swapCommutator_eq_zero_iff
#print axioms fallSum_swap_eq_iff
#print axioms cut_dvd_swap_iff
#print axioms at_most_one_swap_cycle
#print axioms dvd_cutDen_five_iff
#print axioms dvd_cutDen_seven_iff
#print axioms dvd_cutDen_thirteen_iff
#print axioms dvd_cutDen_eleven_even_steps
#print axioms dvd_cutDen_nineteen_parity
#print axioms dvd_cutDen_seventeen_even_odds
#print axioms single_nondiv_fall_mod_p_obstruction
#print axioms fallSum_mod_of_local_det_dvd
#print axioms fallSum_mod_perm_invariant
#print axioms mod_five_all_m_obstruction
#print axioms mod_seven_all_m_obstruction
#print axioms countermodel_1_minus_sign_flip
#print axioms countermodel_2_plus5_crt_exclusions
#print axioms countermodel_plus13_crt_exclusions
#print axioms countermodel_3_plus439_crt_exclusion
#print axioms countermodel_4_rational_family_crt_separation
#print axioms boundary_reopening_convergent_close
#print axioms boundary_mod_p_blindness

end Collatz.Wave14H
