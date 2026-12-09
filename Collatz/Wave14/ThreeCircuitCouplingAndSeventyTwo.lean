/-
Wave 14A: three logarithms on one circuit, exact numerators `F(w)` against the cyclic
determinant `2^S - 3^K`, the exponent pair of a 72-circuit cycle, and 116 circuits under
a `2^71` valley floor.

* Pillar 1a. `Baker3Log` (Matveev shape) and `PowerLog3` (ABC / Subspace shape) lower bounds
  for `s log 2 - k log 3 + log (a / b)`. One circuit is such a form of size `< d / y`, for
  every `3n + d`. A fixed exponent `κ < 11` on the height beats the T13 pair factor; the
  Matveev shape, whose exponent is `C log s`, does not.
* Pillar 1b. `F((1,1)^n ++ v) - 2 D = 4^n (F(v) - 2 D(v))`; the single-perturbation family is
  excluded for all sizes; periodic words are excluded for every period count.
* Pillar 2. A nontrivial closed path with at most 72 circuits has `(K, S) =
  (397573379, 630138897)` and a valley below `2^35`. Two more pair-ceiling rows lift the
  conditional `2^71` ceiling from 114 to 116.

Certificate tables are `private noncomputable def`s; there is no `native_decide`.
-/
import Collatz.Wave13.GlobalCutCouplingAndSignAsymmetry
import Collatz.Theory.EffectiveLinearFormsAndPade

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave14A

section Numerators

open Collatz.Theory Collatz.Wave13A Collatz.Wave12.RedTeam Collatz.Wave11.ArchimedeanSignAndPadicBaker
open Collatz.Theory.EffectiveLinearFormsAndPade

/-! ## Pillar 1b — exact numerators `F(w)` against the determinant `2^S - 3^K` -/

/-- The constant word of `n` trivial circuits `(1,1)`. -/
def ones (n : ℕ) : List Circuit := List.replicate n (⟨1, 1⟩ : Circuit)

theorem ones_succ (n : ℕ) : ones (n+1) = (⟨1, 1⟩ : Circuit) :: ones n := rfl

theorem odds_append (a b : List Circuit) :
    circuitOdds (a ++ b) = circuitOdds a + circuitOdds b := by simp [circuitOdds]

theorem steps_append (a b : List Circuit) :
    circuitSteps (a ++ b) = circuitSteps a + circuitSteps b := by simp [circuitSteps]

theorem odds_ones (n : ℕ) : circuitOdds (ones n) = n := by
  simp [ones, circuitOdds]

theorem steps_ones (n : ℕ) : circuitSteps (ones n) = 2*n := by
  simp [ones, circuitSteps, Nat.mul_comm]

theorem fallSum_ones (n : ℕ) : circuitFallSum (ones n) + 2 * 3^n = 2 * 4^n := by
  induction n with
  | zero => simp [ones, circuitFallSum]
  | succ n ih =>
    rw [ones_succ]
    simp only [circuitFallSum, odds_ones, pow_succ]
    omega

/-- **A trivial block factors out of the defect `F - 2 D`.** -/
theorem fallSum_trivial_block (n : ℕ) (v : List Circuit) :
    (circuitFallSum (ones n ++ v) : ℤ) - 2 * (2^(2*n + circuitSteps v) - 3^(n + circuitOdds v)) =
      4^n * ((circuitFallSum v : ℤ) - 2 * (2^circuitSteps v - 3^circuitOdds v)) := by
  have h1 : (circuitFallSum (ones n) : ℤ) + 2 * 3^n = 2 * 4^n := by
    exact_mod_cast fallSum_ones n
  have h4 : (2:ℤ)^(2*n) = 4^n := by rw [pow_mul]; norm_num
  rw [fallSum_append, steps_ones]
  push_cast
  rw [pow_add, pow_add, h4]
  linear_combination (3:ℤ)^circuitOdds v * h1

private theorem one_one_fits {x y : ℕ} (f : (⟨1, 1⟩ : Circuit).Fits x y) :
    ∃ s, x = 1 + 4 * s ∧ y = 1 + 3 * s := by
  obtain ⟨a, _, _, hx, hy, _⟩ := f
  simp only [pow_one] at hx hy
  exact ⟨(a - 1) / 2, by omega, by omega⟩

/-- A path through `n` trivial circuits: `x = 1 + 4^n t`, `y = 1 + 3^n t`. -/
theorem ones_path {n x y : ℕ} (hx : 0 < x) (p : CircuitPath x (ones n) y) :
    ∃ t, x = 1 + 4^n * t ∧ y = 1 + 3^n * t := by
  induction n generalizing x with
  | zero =>
    cases p
    exact ⟨y - 1, by simp; omega, by simp; omega⟩
  | succ n ih =>
    rw [ones_succ] at p
    cases p with
    | cons f tail =>
      obtain ⟨s, rfl, rfl⟩ := one_one_fits f
      obtain ⟨t, h1, rfl⟩ := ih (by omega) tail
      have h3 : 3 * s = 4^n * t := by omega
      have hd : 4^n ∣ s :=
        (Nat.Coprime.pow_left n (by decide : Nat.Coprime 4 3)).dvd_of_dvd_mul_left ⟨t, h3⟩
      obtain ⟨u, rfl⟩ := hd
      have ht : t = 3 * u := by
        have : 4^n * (3 * u) = 4^n * t := by rw [← h3]; ring
        exact (Nat.eq_of_mul_eq_mul_left (by positivity) this).symm
      subst ht
      exact ⟨u, by ring, by ring⟩

theorem not_dvd_of_between {D F j : ℕ} (h1 : j * D < F) (h2 : F < (j+1) * D) : ¬ D ∣ F := by
  rintro ⟨q, rfl⟩
  rw [Nat.mul_comm D q] at h1 h2
  have hD : 0 < D := Nat.pos_of_ne_zero (by rintro rfl; simp at h2)
  have a := Nat.lt_of_mul_lt_mul_right h1
  have b := Nat.lt_of_mul_lt_mul_right h2
  omega

theorem fallSum_singleton (k l : ℕ) : circuitFallSum [⟨k, l⟩] = 2^k * (2^l - 1) := by
  simp [circuitFallSum, circuitOdds]

theorem odds_singleton (k l : ℕ) : circuitOdds [⟨k, l⟩] = k := by simp [circuitOdds]

theorem steps_singleton (k l : ℕ) : circuitSteps [⟨k, l⟩] = k + l := by
  simp [circuitSteps]

/-- The defect of an almost constant word, in `ℤ`:
`F(w) - 2 D(w) = 4^n (2·3^k - 2^k - 2^(k+l))`. -/
theorem almostConstant_defect (n k l : ℕ) :
    (circuitFallSum (ones n ++ [⟨k, l⟩]) : ℤ) - 2 * (2^(2*n + (k+l)) - 3^(n+k)) =
      4^n * (2 * 3^k - 2^k - 2^(k+l)) := by
  have h := fallSum_trivial_block n [⟨k, l⟩]
  rw [fallSum_singleton, odds_singleton, steps_singleton] at h
  have one : 1 ≤ 2^l := Nat.one_le_two_pow
  push_cast [Nat.cast_sub one] at h
  rw [h, pow_add]; ring

theorem almostConstant_between {n k l : ℕ} (hk : 0 < k)
    (hlt : 3^(n+k) < 2^(2*n+k+l)) (hc : 2 * 3^k < 2^k * (2^l + 1)) :
    cutDen (ones n ++ [⟨k, l⟩]) < circuitFallSum (ones n ++ [⟨k, l⟩]) ∧
      circuitFallSum (ones n ++ [⟨k, l⟩]) < 2 * cutDen (ones n ++ [⟨k, l⟩]) := by
  have hS : circuitSteps (ones n ++ [⟨k, l⟩]) = 2*n+k+l := by
    rw [steps_append, steps_ones, steps_singleton]; omega
  have hK : circuitOdds (ones n ++ [⟨k, l⟩]) = n+k := by
    rw [odds_append, odds_ones, odds_singleton]
  have hD : (cutDen (ones n ++ [⟨k, l⟩]) : ℤ) = 2^(2*n+k+l) - 3^(n+k) := by
    unfold cutDen; rw [hS, hK]; push_cast [Nat.cast_sub hlt.le]; ring
  have hdef := almostConstant_defect n k l
  rw [← Nat.add_assoc] at hdef
  have hcz : (2:ℤ) * 3^k < 2^k * (2^l + 1) := by exact_mod_cast hc
  have h4 : (0:ℤ) < 4^n := by positivity
  have h23 : (2:ℤ)^k < 3^k := by
    exact_mod_cast Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega : k ≠ 0)
  have h34 : (3:ℤ)^n ≤ 4^n := by
    exact_mod_cast Nat.pow_le_pow_left (by decide : 3 ≤ 4) n
  have e4 : (2:ℤ)^(2*n+k+l) = 4^n * 2^k * 2^l := by
    rw [pow_add, pow_add, pow_mul]; norm_num
  have e3 : (3:ℤ)^(n+k) = 3^n * 3^k := pow_add _ _ _
  have p3 : (0:ℤ) < 3^k := by positivity
  constructor
  · have : (cutDen (ones n ++ [⟨k, l⟩]) : ℤ) < (circuitFallSum (ones n ++ [⟨k, l⟩]) : ℤ) := by
      rw [hD]
      have e : (circuitFallSum (ones n ++ [⟨k, l⟩]) : ℤ) - (2^(2*n+k+l) - 3^(n+k)) =
          4^n * (3^k - 2^k) + (4^n - 3^n) * 3^k := by
        rw [pow_add (2:ℤ) k l] at hdef
        rw [e4, e3]; rw [e4, e3] at hdef; linear_combination hdef
      have : (0:ℤ) < 4^n * (3^k - 2^k) + (4^n - 3^n) * 3^k := by
        have a1 : (0:ℤ) < 4^n * (3^k - 2^k) := mul_pos h4 (by linarith)
        have a2 : (0:ℤ) ≤ (4^n - 3^n) * 3^k := mul_nonneg (by linarith) p3.le
        linarith
      linarith
    exact_mod_cast this
  · have : (circuitFallSum (ones n ++ [⟨k, l⟩]) : ℤ) < 2 * (cutDen (ones n ++ [⟨k, l⟩]) : ℤ) := by
      rw [hD]
      have neg : (4:ℤ)^n * (2 * 3^k - 2^k - 2^(k+l)) < 0 := by
        apply mul_neg_of_pos_of_neg h4
        rw [pow_add]; linarith
      linarith
    exact_mod_cast this

theorem almostConstant_not_dvd {n k l : ℕ} (hk : 0 < k)
    (hlt : 3^(n+k) < 2^(2*n+k+l)) (hc : 2 * 3^k < 2^k * (2^l + 1)) :
    ¬ cutDen (ones n ++ [⟨k, l⟩]) ∣ circuitFallSum (ones n ++ [⟨k, l⟩]) := by
  obtain ⟨h1, h2⟩ := almostConstant_between hk hlt hc
  exact not_dvd_of_between (j := 1) (by simpa using h1) (by simpa using h2)

/-! ### The almost constant family `(1,1)^n (k,l)` -/

theorem circuitPath_split (a : List Circuit) {b : List Circuit} {x z : ℕ}
    (p : CircuitPath x (a ++ b) z) : ∃ y, CircuitPath x a y ∧ CircuitPath y b z := by
  obtain ⟨y, pa, pb⟩ := dpath_split a (dpath_one_iff.mpr p)
  exact ⟨y, dpath_one_iff.mp pa, dpath_one_iff.mp pb⟩

theorem circuitPath_singleton {c : Circuit} {x y : ℕ} (p : CircuitPath x [c] y) : c.Fits x y := by
  cases p with
  | cons f tail => cases tail; exact f

/-- A closed positive path has `3^K < 2^S`. -/
theorem closed_path_sign {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ []) :
    3^circuitOdds cs < 2^circuitSteps cs :=
  dpath_sign (d := 1) (by decide) (dpath_one_iff.mpr p) ne

private theorem cutDen_cast' {cs : List Circuit} (hlt : 3^circuitOdds cs < 2^circuitSteps cs) :
    (cutDen cs : ℤ) = 2^circuitSteps cs - 3^circuitOdds cs := by
  unfold cutDen; push_cast [Nat.cast_sub hlt.le]; ring

private theorem log_gap_lt {S K : ℕ} {m c : ℝ} (hm : 0 < m) (hc : 0 ≤ c)
    (h : (2:ℝ)^S * m < 3^K * (m + c)) :
    (S:ℝ) * Real.log 2 - K * Real.log 3 < c / m := by
  have h1 : Real.log ((2:ℝ)^S * m) < Real.log (3^K * (m + c)) :=
    Real.log_lt_log (by positivity) h
  rw [Real.log_mul (by positivity) hm.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at h1
  have h2 : Real.log (m + c) - Real.log m ≤ c / m := by
    rw [← Real.log_div (by positivity) hm.ne']
    have e : (m + c) / m = 1 + c / m := by field_simp
    rw [e]
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + c / m by positivity)]
  linarith

private theorem pow_beats_nine : ∀ j : ℕ, 71 ≤ j → 2048 * j^9 < 2^j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have h1 : 71 * (j+1) ≤ 72 * j := by omega
    have h2 : (71 * (j+1))^9 ≤ (72 * j)^9 := Nat.pow_le_pow_left h1 9
    rw [mul_pow, mul_pow] at h2
    have h3 : (72:ℕ)^9 ≤ 2 * 71^9 := by norm_num
    have h4 : 71^9 * (j+1)^9 ≤ 71^9 * (2 * j^9) :=
      calc 71^9 * (j+1)^9 ≤ 72^9 * j^9 := h2
        _ ≤ (2 * 71^9) * j^9 := Nat.mul_le_mul_right _ h3
        _ = 71^9 * (2 * j^9) := by ring
    have h5 : (j+1)^9 ≤ 2 * j^9 := Nat.le_of_mul_le_mul_left h4 (by positivity)
    rw [pow_succ 2 j]; omega

private theorem two_log_contra {S K j : ℕ} (hj : 71 ≤ j) (hK2 : 2 ≤ K) (hK : K ≤ 2 * j)
    (hpos : 3^K < 2^S)
    (h : (S:ℝ) * Real.log 2 - K * Real.log 3 < 4 / 2^j) : False := by
  have hb := two_log_power_bound_nine_of_two_le S K hK2
  have hΛ : 0 < (S:ℝ) * Real.log 2 - K * Real.log 3 := by
    have : Real.log ((3:ℝ)^K) < Real.log ((2:ℝ)^S) :=
      Real.log_lt_log (by positivity) (by exact_mod_cast hpos)
    rw [Real.log_pow, Real.log_pow] at this; linarith
  rw [abs_of_pos hΛ] at hb
  have h1 : 1 / (K:ℝ)^9 < 4 / 2^j := lt_of_le_of_lt hb h
  have hK0 : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
  have h2 : 2^j < 4 * K^9 := by exact_mod_cast (by linarith : (2:ℝ)^j < 4 * (K:ℝ)^9)
  have h3 : K^9 ≤ (2*j)^9 := Nat.pow_le_pow_left hK 9
  have h4 := pow_beats_nine j hj
  rw [mul_pow] at h3
  norm_num at h3
  omega

/-- **The almost constant family carries no nontrivial cycle.** A closed positive path
with signature `(1,1)^n (k,l)` starts at one, for every `n`, `k`, `l`. -/
theorem almostConstant_no_cycle (n k l x : ℕ)
    (p : CircuitPath x (ones n ++ [⟨k, l⟩]) x) : x = 1 := by
  have ne : ones n ++ [(⟨k, l⟩ : Circuit)] ≠ [] := by simp
  by_cases hn : n + 1 ≤ 71
  · exact seventy_one_circuit_exclusion p ne (by simpa [ones] using hn)
  have hn71 : 71 ≤ n := by omega
  obtain ⟨y, pa, pb⟩ := circuitPath_split (ones n) p
  obtain ⟨a, hk, -, hya, -, hodd⟩ := circuitPath_singleton pb
  simp only at hk hya
  obtain ⟨t, hxt, hyt⟩ := ones_path (by omega) pa
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simpa using hxt
  exfalso
  have hS : circuitSteps (ones n ++ [⟨k, l⟩]) = 2*n+(k+l) := by
    rw [steps_append, steps_ones, steps_singleton]
  have hK : circuitOdds (ones n ++ [⟨k, l⟩]) = n+k := by
    rw [odds_append, odds_ones, odds_singleton]
  have hsign := closed_path_sign p ne
  have id := circuit_cycle_fallSum_eq p
  rw [hS, hK] at hsign id
  have hdef := almostConstant_defect n k l
  have e3 : (3:ℤ)^(n+k) = 3^n * 3^k := pow_add _ _ _
  have hDpos : (0:ℤ) < 2^(2*n+(k+l)) - 3^n * 3^k := by
    have : ((3^(n+k) : ℕ) : ℤ) < ((2^(2*n+(k+l)) : ℕ) : ℤ) := by exact_mod_cast hsign
    push_cast at this; rw [e3] at this; linarith
  have hxz : ((x + 1 : ℕ) : ℤ) = 2 + 4^n * t := by rw [hxt]; push_cast; ring
  rw [hxz] at id
  have key : ((2:ℤ)^(2*n+(k+l)) - 3^n * 3^k) * t = 2 * 3^k - 2^k - 2^(k+l) := by
    have h4 : (4:ℤ)^n ≠ 0 := by positivity
    apply mul_left_cancel₀ h4
    rw [← e3]
    linear_combination id + hdef
  have ht' : (1:ℤ) ≤ t := by exact_mod_cast ht
  have p2k : (0:ℤ) < 2^k := by positivity
  have p2kl : (0:ℤ) < 2^(k+l) := by positivity
  have p3n : (0:ℤ) < 3^n := by positivity
  have hDle : (2:ℤ)^(2*n+(k+l)) - 3^n * 3^k ≤ ((2:ℤ)^(2*n+(k+l)) - 3^n * 3^k) * t :=
    le_mul_of_one_le_right hDpos.le ht'
  have hDlt : (2:ℤ)^(2*n+(k+l)) - 3^n * 3^k < 2 * 3^k := by linarith
  -- (a): the determinant is below `2·3^k`
  have hA : (2:ℤ)^(2*n+(k+l)) * 3^n < 3^(n+k) * (3^n + 2) := by
    have := mul_lt_mul_of_pos_right hDlt p3n
    rw [e3]; linarith
  -- (b): the last rise is locked to the block valley
  have hB : 2 ≤ k → (2:ℤ)^(2*n+(k+l)) * 2^k < 3^(n+k) * (2^k + 4) := by
    intro hk2
    have ha : 0 < a := by
      rcases Nat.eq_zero_or_pos a with rfl | h
      · simp at hya
      · exact h
    have h2k : 2^k ≤ 2 + 3^n * t :=
      calc 2^k = 2^k * 1 := by ring
        _ ≤ 2^k * a := Nat.mul_le_mul_left _ ha
        _ = y + 1 := hya.symm
        _ = 2 + 3^n * t := by omega
    have h2kz : (2:ℤ)^k ≤ 2 + 3^n * t := by exact_mod_cast h2k
    have h4 : (4:ℤ) ≤ 2^k := by
      have : 2^2 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk2
      exact_mod_cast this
    have s1 : ((2:ℤ)^(2*n+(k+l)) - 3^n * 3^k) * (2^k - 2) ≤
        ((2:ℤ)^(2*n+(k+l)) - 3^n * 3^k) * (3^n * t) :=
      mul_le_mul_of_nonneg_left (by linarith) hDpos.le
    have s2 : ((2:ℤ)^(2*n+(k+l)) - 3^n * 3^k) * (3^n * t) =
        3^n * (2 * 3^k - 2^k - 2^(k+l)) := by rw [← key]; ring
    have s3 : (3:ℤ)^n * (2 * 3^k - 2^k - 2^(k+l)) < 3^n * (2 * 3^k) :=
      mul_lt_mul_of_pos_left (by linarith) p3n
    have s4 : ((2:ℤ)^(2*n+(k+l)) - 3^n * 3^k) * 2^k ≤
        ((2:ℤ)^(2*n+(k+l)) - 3^n * 3^k) * (2 * (2^k - 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) hDpos.le
    rw [e3]; linarith
  rcases le_or_gt n k with hnk | hnk
  · have hBr : (2:ℝ)^(2*n+(k+l)) * 2^k < 3^(n+k) * (2^k + 4) := by
      exact_mod_cast hB (by omega)
    exact two_log_contra (j := k) (by omega) (by omega) (by omega) hsign
      (log_gap_lt (by positivity) (by norm_num) hBr)
  · have hAr : (2:ℝ)^(2*n+(k+l)) * 3^n < 3^(n+k) * (3^n + 2) := by exact_mod_cast hA
    have h := log_gap_lt (by positivity) (by norm_num) hAr
    have h' : (2:ℝ) / 3^n ≤ 4 / 2^n := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (2:ℝ)^n ≤ 3^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have p2 : (0:ℝ) < 2^n := by positivity
      linarith
    exact two_log_contra (j := n) hn71 (by omega) (by omega) hsign (lt_of_lt_of_le h h')

/-! ### Words always cycle for `3n + (2^S - 3^K)`; periodic words; small numerators -/

/-- Every valid word with `3^K < 2^S` is the signature of a closed path of `3n+d`
for `d = 2^S - 3^K`. -/
theorem word_cycle_at_cutDen {w : List Circuit} (v : ValidWord w) (ne : w ≠ [])
    (hlt : 3^circuitOdds w < 2^circuitSteps w) : ∃ x, DPath (cutDen w) x w x :=
  (dpath_cycle_iff_cut_dvd (cutDen_odd v ne hlt) v ne hlt).mpr (Dvd.intro _ rfl)

/-- The `r`-fold repetition of a word. -/
def wordPow (u : List Circuit) : ℕ → List Circuit
  | 0 => []
  | r+1 => u ++ wordPow u r

/-- `∑_{i<r} 2^(S i) 3^(K (r-1-i))`, by recursion. -/
def geomSum (S K : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => 3^(K*r) + 2^S * geomSum S K r

theorem odds_wordPow (u : List Circuit) (r : ℕ) :
    circuitOdds (wordPow u r) = circuitOdds u * r := by
  induction r with
  | zero => simp [wordPow, circuitOdds]
  | succ r ih => rw [wordPow, odds_append, ih]; ring

theorem steps_wordPow (u : List Circuit) (r : ℕ) :
    circuitSteps (wordPow u r) = circuitSteps u * r := by
  induction r with
  | zero => simp [wordPow, circuitSteps]
  | succ r ih => rw [wordPow, steps_append, ih]; ring

theorem fallSum_wordPow (u : List Circuit) (r : ℕ) :
    circuitFallSum (wordPow u r) =
      circuitFallSum u * geomSum (circuitSteps u) (circuitOdds u) r := by
  induction r with
  | zero => simp [wordPow, circuitFallSum, geomSum]
  | succ r ih => rw [wordPow, fallSum_append, ih, odds_wordPow, geomSum]; ring

theorem geomSum_identity (S K r : ℕ) :
    (2:ℤ)^(S*r) - 3^(K*r) = (2^S - 3^K) * (geomSum S K r : ℤ) := by
  induction r with
  | zero => simp [geomSum]
  | succ r ih =>
    simp only [geomSum]; push_cast
    rw [Nat.mul_succ, Nat.mul_succ, pow_add, pow_add]
    linear_combination (2:ℤ)^S * ih

theorem geomSum_pos (S K r : ℕ) : 0 < geomSum S K (r+1) := by
  rw [geomSum]; positivity

/-- **Periodic words reduce to their period.** A closed positive path whose signature is
a power of a word of at most 71 circuits starts at one. -/
theorem periodic_word_no_cycle {u : List Circuit} {r x : ℕ} (hu : u.length ≤ 71)
    (p : CircuitPath x (wordPow u r) x) (ne : wordPow u r ≠ []) : x = 1 := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := by
    cases r with
    | zero => exact absurd rfl ne
    | succ r => exact ⟨r, rfl⟩
  have hsign := closed_path_sign p ne
  rw [odds_wordPow, steps_wordPow] at hsign
  have hlt : 3^circuitOdds u < 2^circuitSteps u := by
    by_contra h
    have := Nat.pow_le_pow_left (Nat.le_of_not_lt h) (r+1)
    rw [← pow_mul, ← pow_mul] at this
    omega
  have v : ValidWord u := by
    have vr := dpath_valid (dpath_one_iff.mpr p)
    intro c hc
    exact vr c (by rw [wordPow]; exact List.mem_append_left _ hc)
  have neu : u ≠ [] := by
    rintro rfl
    simp [circuitOdds, circuitSteps] at hlt
  have id := circuit_cycle_fallSum_eq p
  rw [odds_wordPow, steps_wordPow, fallSum_wordPow, geomSum_identity] at id
  push_cast at id
  have hG : (0:ℤ) < (geomSum (circuitSteps u) (circuitOdds u) (r+1) : ℤ) := by
    exact_mod_cast geomSum_pos _ _ r
  have id' : ((2:ℤ)^circuitSteps u - 3^circuitOdds u) * ((x:ℤ) + 1) = (circuitFallSum u : ℤ) := by
    apply mul_right_cancel₀ hG.ne'
    linear_combination id
  have hc := cutDen_cast' hlt
  have hdvd : cutDen u ∣ circuitFallSum u := by
    refine ⟨x + 1, ?_⟩
    have : (circuitFallSum u : ℤ) = (cutDen u : ℤ) * ((x:ℤ) + 1) := by rw [hc]; exact id'.symm
    exact_mod_cast this
  obtain ⟨x', p'⟩ := (circuit_cycle_iff_cut_dvd v neu hlt).mpr hdvd
  have id2 := circuit_cycle_fallSum_eq p'
  push_cast at id2
  have hpos : (0:ℤ) < 2^circuitSteps u - 3^circuitOdds u := by
    have : ((3^circuitOdds u : ℕ) : ℤ) < ((2^circuitSteps u : ℕ) : ℤ) := by exact_mod_cast hlt
    push_cast at this; linarith
  have hxx : (x':ℤ) + 1 = (x:ℤ) + 1 := mul_left_cancel₀ hpos.ne' (id2.trans id'.symm)
  have : x' = x := by exact_mod_cast (by linarith : (x':ℤ) = x)
  subst this
  exact seventy_one_circuit_exclusion p' neu hu

/-- A closed positive path whose numerator is below four determinants starts at one. -/
theorem no_cycle_of_fallSum_lt_four {w : List Circuit} {x : ℕ} (p : CircuitPath x w x)
    (ne : w ≠ []) (h : circuitFallSum w < 4 * cutDen w) : x = 1 := by
  have hlt := closed_path_sign p ne
  have id := circuit_cycle_fallSum_eq p
  rw [← cutDen_cast' hlt] at id
  have idn : cutDen w * (x + 1) = circuitFallSum w := by exact_mod_cast id
  rw [← idn, Nat.mul_comm 4] at h
  have hx : x + 1 < 4 := Nat.lt_of_mul_lt_mul_left h
  have hodd : 2 ∣ x + 1 := by
    cases p with
    | nil => exact absurd rfl ne
    | cons f tail =>
      obtain ⟨a, hk, -, hxa, -⟩ := f
      rw [hxa]
      exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) a
  omega

/-! ### Single perturbations of the trivial word, at any position -/

private theorem ones_append (a b : ℕ) : ones a ++ ones b = ones (a+b) := by
  simp [ones, List.replicate_append_replicate]

/-- **Single-perturbation family, all sizes.** A word that differs from the trivial word
`(1,1)^m` in one circuit, at any position, carries a positive cycle only at one. -/
theorem single_perturbation_no_cycle (a b k l x : ℕ)
    (p : CircuitPath x (ones a ++ (⟨k, l⟩ : Circuit) :: ones b) x) : x = 1 := by
  obtain ⟨y, pa, pb⟩ := circuitPath_split (ones a) p
  obtain ⟨z, pc, pd⟩ := circuitPath_split [(⟨k, l⟩ : Circuit)] (b := ones b) pb
  have q : CircuitPath z ((ones b ++ ones a) ++ [(⟨k, l⟩ : Circuit)]) z :=
    dpath_one_iff.mp (dpath_join (dpath_join (dpath_one_iff.mpr pd) (dpath_one_iff.mpr pa))
      (dpath_one_iff.mpr pc))
  rw [ones_append] at q
  have hz : z = 1 := almostConstant_no_cycle _ _ _ _ q
  subst hz
  obtain ⟨t, h1, h2⟩ := ones_path (by decide) pd
  have ht : t = 0 := by
    have : 0 < 4^b := by positivity
    by_contra h
    have : 1 ≤ 4^b * t := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by positivity) h)
    omega
  subst ht
  simpa using h2

/-! ## Pillar 1a — linear forms in three logarithms on one circuit -/

/-- Matveev-shape lower bound for three logarithms. -/
def Baker3Log (C : ℝ) : Prop :=
  ∀ s k a b : ℕ, 0 < a → 0 < b →
    (s:ℝ) * Real.log 2 - k * Real.log 3 + Real.log ((a:ℝ) / b) ≠ 0 →
    Real.exp (-(C * Real.log (max (max (s:ℝ) k) 2) * Real.log (max (max (a:ℝ) b) 2))) ≤
      |(s:ℝ) * Real.log 2 - k * Real.log 3 + Real.log ((a:ℝ) / b)|

/-- ABC / Subspace shape: a fixed exponent `κ` on the height and a loss `exp (-ε s)`. -/
def PowerLog3 (κ ε c : ℝ) : Prop :=
  ∀ s k a b : ℕ, 0 < a → 0 < b →
    (s:ℝ) * Real.log 2 - k * Real.log 3 + Real.log ((a:ℝ) / b) ≠ 0 →
    c * (max (a:ℝ) b) ^ (-κ) * Real.exp (-(ε * s)) ≤
      |(s:ℝ) * Real.log 2 - k * Real.log 3 + Real.log ((a:ℝ) / b)|

private theorem cofactor_pos {d m n a : ℕ} (hd : 0 < d) (h : m + d = n * a) : 0 < a := by
  rcases Nat.eq_zero_or_pos a with rfl | h'
  · simp at h; omega
  · exact h'

/-- **The three-logarithm window of one circuit of `3n+d`.** The linear form
`(l+j) log 2 - k log 3 + log (e/a)` built from the cofactor `a` of the start and the
cofactor `e` of the end is positive and below `d / y`. -/
theorem dcircuit_three_log_window {d k l y a j e : ℕ} (hd : 0 < d) (hl : 0 < l) (hy0 : 0 < y)
    (he0 : 0 < e) (hy : 2^l * y + d = 3^k * a) (he : y + d = 2^j * e) :
    0 < ((l+j : ℕ):ℝ) * Real.log 2 - k * Real.log 3 + Real.log ((e:ℝ)/a) ∧
      ((l+j : ℕ):ℝ) * Real.log 2 - k * Real.log 3 + Real.log ((e:ℝ)/a) < d / y := by
  have ha : 0 < a := cofactor_pos hd hy
  have haR : (0:ℝ) < a := by exact_mod_cast ha
  have heR0 : (0:ℝ) < e := by exact_mod_cast he0
  have hyR0 : (0:ℝ) < y := by exact_mod_cast hy0
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hyR : (2:ℝ)^l * y + d = 3^k * a := by exact_mod_cast hy
  have heR : (y:ℝ) + d = 2^j * e := by exact_mod_cast he
  have h2l : (2:ℝ) ≤ 2^l := by
    have : 2^1 ≤ 2^l := Nat.pow_le_pow_right (by decide) hl
    exact_mod_cast this
  have hM : (2:ℝ)^(l+j) * e = 3^k * a + d * (2^l - 1) := by
    rw [pow_add]; linear_combination hyR - (2:ℝ)^l * heR
  have hN : (0:ℝ) < 3^k * a := by positivity
  have hform : ((l+j : ℕ):ℝ) * Real.log 2 - k * Real.log 3 + Real.log ((e:ℝ)/a) =
      Real.log ((2:ℝ)^(l+j) * e) - Real.log (3^k * a) := by
    rw [Real.log_mul (by positivity) heR0.ne', Real.log_mul (by positivity) haR.ne',
      Real.log_pow, Real.log_pow, Real.log_div heR0.ne' haR.ne']
    ring
  rw [hform, hM]
  have hpos : 0 < (d:ℝ) * (2^l - 1) := mul_pos hdR (by linarith)
  have hMpos : (0:ℝ) < 3^k * a + d * (2^l - 1) := by linarith
  constructor
  · have := Real.log_lt_log hN (by linarith : (3:ℝ)^k * a < 3^k * a + d * (2^l - 1))
    linarith
  · have hq : (0:ℝ) < d * (2^l - 1) / (3^k * a) := div_pos hpos hN
    have h1 : Real.log (3^k * a + d * (2^l - 1)) - Real.log (3^k * a) ≤
        d * (2^l - 1) / (3^k * a) := by
      rw [← Real.log_div hMpos.ne' hN.ne']
      have e1 : ((3:ℝ)^k * a + d * (2^l - 1)) / (3^k * a) =
          1 + (d:ℝ) * (2^l - 1) / (3^k * a) := by
        field_simp
      rw [e1]
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + d * (2^l - 1) / (3^k * a) by linarith)]
    have h2 : (d:ℝ) * (2^l - 1) / (3^k * a) < d / y := by
      rw [div_lt_div_iff₀ hN hyR0, ← hyR]
      nlinarith [mul_pos hdR hyR0, mul_pos hdR hdR]
    linarith

/-- The frozen case `d = 1`. -/
theorem circuit_three_log_window {k l y a j e : ℕ} (hl : 0 < l) (hy0 : 0 < y)
    (he0 : 0 < e) (hy : 2^l * y + 1 = 3^k * a) (he : y + 1 = 2^j * e) :
    0 < ((l+j : ℕ):ℝ) * Real.log 2 - k * Real.log 3 + Real.log ((e:ℝ)/a) ∧
      ((l+j : ℕ):ℝ) * Real.log 2 - k * Real.log 3 + Real.log ((e:ℝ)/a) < 1 / y := by
  have h := dcircuit_three_log_window (d := 1) Nat.one_pos hl hy0 he0 hy he
  rwa [Nat.cast_one] at h

/-- **The `d`-blind Matveev barrier.** Under a Matveev-shape bound the end valley of a
circuit of `3n+d` is at most `d` times the Baker exponential, for every `d ≥ 1`. -/
theorem baker3Log_dcircuit {C : ℝ} (hB : Baker3Log C) {d k l y a j e : ℕ} (hd : 0 < d)
    (hl : 0 < l) (hy0 : 0 < y) (he0 : 0 < e) (hy : 2^l * y + d = 3^k * a)
    (he : y + d = 2^j * e) :
    (y:ℝ) < d * Real.exp (C * Real.log (max (max ((l+j : ℕ):ℝ) k) 2) *
      Real.log (max (max (e:ℝ) a) 2)) := by
  obtain ⟨hpos, hlt⟩ := dcircuit_three_log_window hd hl hy0 he0 hy he
  have ha : 0 < a := cofactor_pos hd hy
  have hyR0 : (0:ℝ) < y := by exact_mod_cast hy0
  have hb := hB (l+j) k e a he0 ha hpos.ne'
  rw [abs_of_pos hpos] at hb
  have h1 := lt_of_le_of_lt hb hlt
  generalize C * Real.log (max (max ((l+j : ℕ):ℝ) k) 2) * Real.log (max (max (e:ℝ) a) 2) = X
    at h1 ⊢
  rw [Real.exp_neg, lt_div_iff₀ hyR0] at h1
  have hE := Real.exp_pos X
  calc (y:ℝ) = Real.exp X * ((Real.exp X)⁻¹ * y) := by field_simp
    _ < Real.exp X * d := mul_lt_mul_of_pos_left h1 hE
    _ = d * Real.exp X := mul_comm _ _

theorem baker3Log_circuit {C : ℝ} (hB : Baker3Log C) {k l y a j e : ℕ}
    (hl : 0 < l) (hy0 : 0 < y) (he0 : 0 < e) (hy : 2^l * y + 1 = 3^k * a)
    (he : y + 1 = 2^j * e) :
    (y:ℝ) < Real.exp (C * Real.log (max (max ((l+j : ℕ):ℝ) k) 2) *
      Real.log (max (max (e:ℝ) a) 2)) := by
  have h := baker3Log_dcircuit hB (d := 1) Nat.one_pos hl hy0 he0 hy he
  rwa [Nat.cast_one, one_mul] at h

/-- Under a power-shape bound the end valley of a circuit is at most the `κ`-th power of
the larger cofactor, up to `exp (ε (l+j)) / c`. -/
theorem powerLog3_circuit {κ ε c : ℝ} (hP : PowerLog3 κ ε c) {k l y a j e : ℕ}
    (hl : 0 < l) (hy0 : 0 < y) (he0 : 0 < e) (hy : 2^l * y + 1 = 3^k * a)
    (he : y + 1 = 2^j * e) :
    c * y < (max (e:ℝ) a) ^ κ * Real.exp (ε * ((l+j : ℕ):ℝ)) := by
  obtain ⟨hpos, hlt⟩ := circuit_three_log_window hl hy0 he0 hy he
  have ha : 0 < a := cofactor_pos Nat.one_pos hy
  have hyR0 : (0:ℝ) < y := by exact_mod_cast hy0
  have heR0 : (0:ℝ) < e := by exact_mod_cast he0
  have hb := hP (l+j) k e a he0 ha hpos.ne'
  rw [abs_of_pos hpos] at hb
  have h1 := lt_of_le_of_lt hb hlt
  have hM : (0:ℝ) < max (e:ℝ) a := lt_max_of_lt_left heR0
  rw [Real.rpow_neg hM.le, Real.exp_neg, lt_div_iff₀ hyR0] at h1
  have hPp := Real.rpow_pos_of_pos hM κ
  have hE := Real.exp_pos (ε * ((l+j : ℕ):ℝ))
  generalize (max (e:ℝ) a) ^ κ = P at h1 hPp ⊢
  generalize Real.exp (ε * ((l+j : ℕ):ℝ)) = E at h1 hE ⊢
  calc c * y = (c * P⁻¹ * E⁻¹ * y) * (P * E) := by field_simp
    _ < 1 * (P * E) := mul_lt_mul_of_pos_right h1 (mul_pos hPp hE)
    _ = P * E := one_mul _

/-! ### The two-circuit trade-off -/

/-- **Two-circuit trade-off.** If on two consecutive circuits either the first rise or the
second rise loses a `δ`-fraction of the middle height, the height after two circuits
grows by the factor `(1+γ)(1+γ-γδ)` instead of `(1+γ)^2`. -/
theorem tradeoff_two_circuit_bound {γ δ η H0 H1 H2 k1 k2 : ℝ} (hγ : 0 ≤ γ) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hη : 0 ≤ η) (h0 : 0 ≤ H0) (hk1 : k1 ≤ H0) (hk2 : k2 ≤ H1)
    (g1 : H1 ≤ H0 + γ * k1) (g2 : H2 ≤ H1 + γ * k2)
    (trade : k1 ≤ H0 - δ * H1 + η ∨ k2 ≤ (1 - δ) * H1 + η) :
    H2 ≤ (1 + γ) * (1 + γ - γ * δ) * H0 + γ * (1 + γ) * η := by
  have hγδ : 0 ≤ γ * δ := mul_nonneg hγ hδ0
  rcases trade with t | t
  · have a1 : γ * k1 ≤ γ * (H0 - δ * H1 + η) := mul_le_mul_of_nonneg_left t hγ
    have a2 : (1 + γ * δ) * H1 ≤ (1 + γ) * H0 + γ * η := by linarith
    have a3 : (1 + γ * δ) * H1 ≤ (1 + γ * δ) * ((1 + γ - γ * δ) * H0 + γ * η) := by
      have e : (1 + γ * δ) * ((1 + γ - γ * δ) * H0 + γ * η) =
          (1 + γ) * H0 + γ * η + γ^2 * δ * (1 - δ) * H0 + γ * δ * γ * η := by ring
      have n1 : 0 ≤ γ^2 * δ * (1 - δ) * H0 :=
        mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg γ) hδ0) (by linarith)) h0
      have n2 : 0 ≤ γ * δ * γ * η := mul_nonneg (mul_nonneg hγδ hγ) hη
      linarith
    have a4 : H1 ≤ (1 + γ - γ * δ) * H0 + γ * η := le_of_mul_le_mul_left a3 (by linarith)
    have a5 : γ * k2 ≤ γ * H1 := mul_le_mul_of_nonneg_left hk2 hγ
    have a6 : (1 + γ) * H1 ≤ (1 + γ) * ((1 + γ - γ * δ) * H0 + γ * η) :=
      mul_le_mul_of_nonneg_left a4 (by linarith)
    linarith
  · have b1 : γ * k2 ≤ γ * ((1 - δ) * H1 + η) := mul_le_mul_of_nonneg_left t hγ
    have b2 : γ * k1 ≤ γ * H0 := mul_le_mul_of_nonneg_left hk1 hγ
    have b3 : H1 ≤ (1 + γ) * H0 := by linarith
    have hc : 0 ≤ 1 + γ - γ * δ := by
      have : 0 ≤ γ * (1 - δ) := mul_nonneg hγ (by linarith)
      linarith
    have b4 : (1 + γ - γ * δ) * H1 ≤ (1 + γ - γ * δ) * ((1 + γ) * H0) :=
      mul_le_mul_of_nonneg_left b3 hc
    have b5 : 0 ≤ γ * γ * η := mul_nonneg (mul_nonneg hγ hγ) hη
    linarith

/-- The trade-off bound is attained: the profile `k1 = H0`, `H1 = (1+γ) H0`,
`k2 = (1-δ) H1`, `H2 = H1 + γ k2` meets every hypothesis with `η = 0`. -/
theorem tradeoff_sharp {γ δ H0 : ℝ} (hγ : 0 ≤ γ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (h0 : 0 ≤ H0) :
    ∃ k1 k2 H1 H2 : ℝ, 0 ≤ k1 ∧ 0 ≤ k2 ∧ k1 ≤ H0 ∧ k2 ≤ H1 ∧ H1 ≤ H0 + γ * k1 ∧
      H2 ≤ H1 + γ * k2 ∧ k2 ≤ (1 - δ) * H1 + 0 ∧
      H2 = (1 + γ) * (1 + γ - γ * δ) * H0 := by
  have hH1 : 0 ≤ (1 + γ) * H0 := mul_nonneg (by linarith) h0
  have hδH : 0 ≤ δ * ((1 + γ) * H0) := mul_nonneg hδ0 hH1
  refine ⟨H0, (1 - δ) * ((1 + γ) * H0), (1 + γ) * H0,
    (1 + γ) * H0 + γ * ((1 - δ) * ((1 + γ) * H0)), h0, mul_nonneg (by linarith) hH1,
    le_refl _, by linarith, by linarith, le_refl _, by linarith, by ring⟩

theorem tradeoff_factor_lt_T13 {γ δ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 585/1000) (hδ : 1/11 ≤ δ) :
    (1 + γ) * (1 + γ - γ * δ) < 24286/10000 := by
  have h1 : γ * (1/11) ≤ γ * δ := mul_le_mul_of_nonneg_left hδ hγ0
  have h2 : (1 + γ) * (1 + γ - γ * δ) ≤ (1 + γ) * (1 + γ - γ * (1/11)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h3 : (1 + γ) * (1 + γ - γ * (1/11)) ≤
      (1 + 585/1000) * (1 + 585/1000 - 585/1000 * (1/11)) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have h4 : ((1:ℝ) + 585/1000) * (1 + 585/1000 - 585/1000 * (1/11)) < 24286/10000 := by
    norm_num
  linarith

theorem tradeoff_factor_ge_T13 {γ δ : ℝ} (hγ : 5849/10000 ≤ γ) (hδ : δ ≤ 89/1000) :
    24286/10000 ≤ (1 + γ) * (1 + γ - γ * δ) := by
  have hγ0 : 0 ≤ γ := by linarith
  have h1 : γ * (911/1000) ≤ γ * (1 - δ) := mul_le_mul_of_nonneg_left (by linarith) hγ0
  have h2 : (1 + γ) * (1 + γ * (911/1000)) ≤ (1 + γ) * (1 + γ - γ * δ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h3 : ((1:ℝ) + 5849/10000) * (1 + 5849/10000 * (911/1000)) ≤
      (1 + γ) * (1 + γ * (911/1000)) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have h4 : (24286:ℝ)/10000 ≤ (1 + 5849/10000) * (1 + 5849/10000 * (911/1000)) := by
    norm_num
  linarith

private theorem log_lt_of_pow_lt {a b : ℕ} (h : 2^a < 3^b) :
    (a:ℝ) * Real.log 2 < b * Real.log 3 := by
  have h1 : Real.log ((2:ℝ)^a) < Real.log ((3:ℝ)^b) :=
    Real.log_lt_log (by positivity) (by exact_mod_cast h)
  rwa [Real.log_pow, Real.log_pow] at h1

private theorem log_lt_of_pow_lt' {a b : ℕ} (h : 3^a < 2^b) :
    (a:ℝ) * Real.log 3 < b * Real.log 2 := by
  have h1 : Real.log ((3:ℝ)^a) < Real.log ((2:ℝ)^b) :=
    Real.log_lt_log (by positivity) (by exact_mod_cast h)
  rwa [Real.log_pow, Real.log_pow] at h1

theorem logb_two_three_window :
    (15849:ℝ)/10000 < Real.logb 2 3 ∧ Real.logb 2 3 < 1585/1000 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := log_lt_of_pow_lt (a := 15849) (b := 10000) (by decide +kernel)
  have h2 := log_lt_of_pow_lt' (a := 1000) (b := 1585) (by decide +kernel)
  push_cast at h1 h2
  unfold Real.logb
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hl2]; linarith
  · rw [div_lt_div_iff₀ hl2 (by norm_num)]; linarith

/-! ### Heights of real circuits -/

/-- The bit height `log₂ (v + 1)`. -/
noncomputable def Hb (v : ℕ) : ℝ := Real.logb 2 (v + 1)

theorem Hb_nonneg (v : ℕ) : 0 ≤ Hb v :=
  Real.logb_nonneg (by norm_num) (by have : (0:ℝ) ≤ v := Nat.cast_nonneg v; linarith)

private theorem logb_cofactor {v k a : ℕ} (h : v + 1 = 2^k * a) :
    Real.logb 2 a = Hb v - k := by
  have ha : 0 < a := cofactor_pos Nat.one_pos h
  have haR : (a:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hR : (v:ℝ) + 1 = 2^k * a := by exact_mod_cast h
  unfold Hb
  rw [hR, Real.logb_mul (by positivity) haR, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]
  ring

theorem rise_le_height {c : Circuit} {x y : ℕ} (f : c.Fits x y) : (c.rise : ℝ) ≤ Hb x := by
  obtain ⟨a, -, -, hx, -, -⟩ := f
  have ha : 0 < a := cofactor_pos Nat.one_pos hx
  have h1 := logb_cofactor hx
  have h2 : 0 ≤ Real.logb 2 a := Real.logb_nonneg (by norm_num) (by exact_mod_cast ha)
  linarith

theorem height_step {c : Circuit} {x y : ℕ} (f : c.Fits x y) :
    Hb y ≤ Hb x + (Real.logb 2 3 - 1) * c.rise := by
  obtain ⟨a, -, -, hx, hy, -⟩ := f
  have ha : 0 < a := cofactor_pos Nat.one_pos hx
  have haR : (a:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have h1 := logb_cofactor hx
  have hle : y + 1 ≤ 3^c.rise * a := by
    rw [← hy]
    have : y * 1 ≤ y * 2^c.fall := Nat.mul_le_mul_left y Nat.one_le_two_pow
    rw [Nat.mul_comm y (2^c.fall)] at this
    omega
  have hleR : (y:ℝ) + 1 ≤ 3^c.rise * a := by exact_mod_cast hle
  have h2 : Hb y ≤ Real.logb 2 (3^c.rise * a) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hleR
  rw [Real.logb_mul (by positivity) haR, Real.logb_pow] at h2
  linarith

/-! ### Two consecutive circuits under three-logarithm hypotheses -/

private theorem log_eq_logb (t : ℝ) : Real.log t = Real.log 2 * Real.logb 2 t := by
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold Real.logb; field_simp

private theorem logb_max {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Real.logb 2 (max p q) = max (Real.logb 2 p) (Real.logb 2 q) :=
  (Real.strictMonoOn_logb (by norm_num)).monotoneOn.map_max hp hq

private theorem gamma_nonneg : 0 ≤ Real.logb 2 3 - 1 := by
  linarith [logb_two_three_window.1]

private theorem Hb_sub_one_le {y : ℕ} (hy : 0 < y) : Hb y - 1 ≤ Real.logb 2 y := by
  have hyR : (1:ℝ) ≤ y := by exact_mod_cast hy
  have h : Hb y ≤ Real.logb 2 (2 * y) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)] at h
  linarith

/-- **Two circuits under a power-shape three-logarithm bound.** With `γ = log₂ 3 - 1`,
the bit height after two circuits grows by the factor `(1+γ)(1+γ-γ/κ)` up to an additive
constant, instead of the trivial `(1+γ)^2`. -/
theorem powerLog3_two_circuit_height {κ ε c : ℝ} (hP : PowerLog3 κ ε c) (hκ : 1 ≤ κ)
    (hc : 0 < c) {c1 c2 : Circuit} {x y z : ℕ} (f1 : c1.Fits x y) (f2 : c2.Fits y z) :
    Hb z ≤ (1 + (Real.logb 2 3 - 1)) *
          (1 + (Real.logb 2 3 - 1) - (Real.logb 2 3 - 1) / κ) * Hb x +
        (Real.logb 2 3 - 1) * (1 + (Real.logb 2 3 - 1)) *
          max 0 ((1 - Real.logb 2 c +
            ε * ((c1.fall + c2.rise : ℕ) : ℝ) / Real.log 2) / κ) := by
  have hκ0 : 0 < κ := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have r1 := rise_le_height f1
  have r2 := rise_le_height f2
  have s1 := height_step f1
  have s2 := height_step f2
  obtain ⟨a1, -, hl1, hx1, hy1, hyodd⟩ := f1
  obtain ⟨a2, -, -, hy2, -, -⟩ := f2
  have hy0 : 0 < y := by omega
  have ha1 : 0 < a1 := cofactor_pos Nat.one_pos hx1
  have ha2 : 0 < a2 := cofactor_pos Nat.one_pos hy2
  have ha1R : (0:ℝ) < a1 := by exact_mod_cast ha1
  have ha2R : (0:ℝ) < a2 := by exact_mod_cast ha2
  have hyR : (0:ℝ) < y := by exact_mod_cast hy0
  have hA := powerLog3_circuit hP hl1 hy0 ha2 hy1 hy2
  have hM : (0:ℝ) < max (a2:ℝ) a1 := lt_max_of_lt_left ha2R
  have hlog := Real.log_lt_log (mul_pos hc hyR) hA
  rw [Real.log_mul hc.ne' hyR.ne',
    Real.log_mul (Real.rpow_pos_of_pos hM κ).ne' (Real.exp_pos _).ne',
    Real.log_rpow hM, Real.log_exp, log_eq_logb c, log_eq_logb (y:ℝ),
    log_eq_logb (max (a2:ℝ) a1), logb_max ha2R ha1R, logb_cofactor hy2,
    logb_cofactor hx1] at hlog
  have hy' := Hb_sub_one_le hy0
  set E := 1 - Real.logb 2 c + ε * ((c1.fall + c2.rise : ℕ) : ℝ) / Real.log 2 with hE
  have main : Hb y < κ * max (Hb y - c2.rise) (Hb x - c1.rise) + E := by
    have : Real.log 2 * Hb y <
        Real.log 2 * (κ * max (Hb y - c2.rise) (Hb x - c1.rise) + E) := by
      have e : Real.log 2 * (κ * max (Hb y - c2.rise) (Hb x - c1.rise) + E) =
          κ * (Real.log 2 * max (Hb y - c2.rise) (Hb x - c1.rise)) +
            ε * ((c1.fall + c2.rise : ℕ) : ℝ) + Real.log 2 * (1 - Real.logb 2 c) := by
        rw [hE]; field_simp; ring
      rw [e]
      have := mul_le_mul_of_nonneg_left hy' hl2.le
      linarith
    exact lt_of_mul_lt_mul_left this hl2.le
  have trade : (c1.rise:ℝ) ≤ Hb x - 1/κ * Hb y + max 0 (E/κ) ∨
      (c2.rise:ℝ) ≤ (1 - 1/κ) * Hb y + max 0 (E/κ) := by
    rcases max_choice (Hb y - c2.rise) (Hb x - c1.rise) with h | h
    · right
      rw [h] at main
      have e : (1 - 1/κ) * Hb y + E/κ - c2.rise = (κ * (Hb y - c2.rise) + E - Hb y) / κ := by
        field_simp; ring
      have : 0 ≤ (1 - 1/κ) * Hb y + E/κ - c2.rise := by
        rw [e]; exact div_nonneg (by linarith) hκ0.le
      linarith [le_max_right 0 (E/κ)]
    · left
      rw [h] at main
      have e : Hb x - 1/κ * Hb y + E/κ - c1.rise = (κ * (Hb x - c1.rise) + E - Hb y) / κ := by
        field_simp; ring
      have : 0 ≤ Hb x - 1/κ * Hb y + E/κ - c1.rise := by
        rw [e]; exact div_nonneg (by linarith) hκ0.le
      linarith [le_max_right 0 (E/κ)]
  have := tradeoff_two_circuit_bound gamma_nonneg (one_div_pos.mpr hκ0).le
    ((div_le_one hκ0).mpr hκ) (le_max_left 0 (E/κ)) (Hb_nonneg x) r1 r2 s1 s2 trade
  rw [div_eq_mul_one_div (Real.logb 2 3 - 1) κ]
  exact this

/-- **Two circuits under a Matveev-shape bound.** The saving in the two-circuit growth
factor is only `γ / (C L)` with `L` the logarithm of the exponent height. -/
theorem baker3Log_two_circuit_height {C : ℝ} (hB : Baker3Log C) {c1 c2 : Circuit}
    {x y z : ℕ} (f1 : c1.Fits x y) (f2 : c2.Fits y z)
    (hCL : 1 ≤ C * Real.log (max (max ((c1.fall + c2.rise : ℕ):ℝ) c1.rise) 2)) :
    Hb z ≤ (1 + (Real.logb 2 3 - 1)) * (1 + (Real.logb 2 3 - 1) - (Real.logb 2 3 - 1) /
          (C * Real.log (max (max ((c1.fall + c2.rise : ℕ):ℝ) c1.rise) 2))) * Hb x +
        2 * (Real.logb 2 3 - 1) * (1 + (Real.logb 2 3 - 1)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have r1 := rise_le_height f1
  have r2 := rise_le_height f2
  have s1 := height_step f1
  have s2 := height_step f2
  obtain ⟨a1, -, hl1, hx1, hy1, hyodd⟩ := f1
  obtain ⟨a2, -, -, hy2, -, -⟩ := f2
  have hy0 : 0 < y := by omega
  have ha1 : 0 < a1 := cofactor_pos Nat.one_pos hx1
  have ha2 : 0 < a2 := cofactor_pos Nat.one_pos hy2
  have ha1R : (0:ℝ) < a1 := by exact_mod_cast ha1
  have ha2R : (0:ℝ) < a2 := by exact_mod_cast ha2
  have hyR : (0:ℝ) < y := by exact_mod_cast hy0
  have hA := baker3Log_circuit hB hl1 hy0 ha2 hy1 hy2
  generalize C * Real.log (max (max ((c1.fall + c2.rise : ℕ):ℝ) c1.rise) 2) = T
    at hCL hA ⊢
  have hT0 : 0 < T := by linarith
  have hlog := Real.log_lt_log hyR hA
  rw [Real.log_exp, log_eq_logb (y:ℝ), log_eq_logb (max (max (a2:ℝ) a1) 2),
    logb_max (lt_max_of_lt_left ha2R) (by norm_num), logb_max ha2R ha1R,
    logb_cofactor hy2, logb_cofactor hx1, Real.logb_self_eq_one (by norm_num)] at hlog
  have hy' := Hb_sub_one_le hy0
  have main : Hb y < T * max (max (Hb y - c2.rise) (Hb x - c1.rise)) 1 + 1 := by
    have : Real.log 2 * Hb y <
        Real.log 2 * (T * max (max (Hb y - c2.rise) (Hb x - c1.rise)) 1 + 1) := by
      have := mul_le_mul_of_nonneg_left hy' hl2.le
      linarith
    exact lt_of_mul_lt_mul_left this hl2.le
  have hδ1 : 1/T ≤ 1 := (div_le_one hT0).mpr hCL
  have hδ0 : 0 < 1/T := one_div_pos.mpr hT0
  have trade : (c1.rise:ℝ) ≤ Hb x - 1/T * Hb y + 2 ∨
      (c2.rise:ℝ) ≤ (1 - 1/T) * Hb y + 2 := by
    rcases max_choice (max (Hb y - c2.rise) (Hb x - c1.rise)) 1 with h | h
    · rw [h] at main
      rcases max_choice (Hb y - c2.rise) (Hb x - c1.rise) with h' | h'
      · right
        rw [h'] at main
        have e : (1 - 1/T) * Hb y + 1/T - c2.rise =
            (T * (Hb y - c2.rise) + 1 - Hb y) / T := by field_simp; ring
        have : 0 ≤ (1 - 1/T) * Hb y + 1/T - c2.rise := by
          rw [e]; exact div_nonneg (by linarith) hT0.le
        linarith
      · left
        rw [h'] at main
        have e : Hb x - 1/T * Hb y + 1/T - c1.rise =
            (T * (Hb x - c1.rise) + 1 - Hb y) / T := by field_simp; ring
        have : 0 ≤ Hb x - 1/T * Hb y + 1/T - c1.rise := by
          rw [e]; exact div_nonneg (by linarith) hT0.le
        linarith
    · right
      rw [h] at main
      have e : 2 - 1/T * Hb y = (T - 1 + (T * 1 + 1 - Hb y)) / T := by field_simp; ring
      have : 0 ≤ 2 - 1/T * Hb y := by
        rw [e]; exact div_nonneg (by linarith) hT0.le
      linarith
  have := tradeoff_two_circuit_bound gamma_nonneg hδ0.le hδ1 (by norm_num : (0:ℝ) ≤ 2)
    (Hb_nonneg x) r1 r2 s1 s2 trade
  rw [div_eq_mul_one_div (Real.logb 2 3 - 1) T]
  linarith

/-- **A Matveev-shape bound does not beat T13.** Once `C L ≥ 12`, the two-circuit growth
factor it yields is at least `2.4286`. -/
theorem matveev_shape_no_gain {C L : ℝ} (h : 12 ≤ C * L) :
    24286/10000 ≤ (1 + (Real.logb 2 3 - 1)) *
      (1 + (Real.logb 2 3 - 1) - (Real.logb 2 3 - 1) / (C * L)) := by
  have hδ : 1 / (C * L) ≤ 89/1000 := by
    have h1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 12) h
    have h2 : (1:ℝ)/12 ≤ 89/1000 := by norm_num
    linarith
  rw [div_eq_mul_one_div (Real.logb 2 3 - 1) (C * L)]
  exact tradeoff_factor_ge_T13 (by linarith [logb_two_three_window.1]) hδ

end Numerators

/-! ## Pillar 2 — the exponent pair of a 72-circuit cycle -/

open Collatz.Theory Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability Collatz.Wave5A
  Collatz.Wave6.HighCircuitExclusions Collatz.Wave7.FiftyPlusCircuits Collatz.Wave8A
  Collatz.Wave9A Collatz.Wave12A Collatz.Wave13A

section Chain72

local elab "p5% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave5.UnconditionalCircuits
      (`Collatz.Wave5A ++ n.getId.eraseMacroScopes))
local elab "p6% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave6.HighCircuitExclusions
      (`Collatz.Wave6.HighCircuitExclusions ++ n.getId.eraseMacroScopes))
local elab "p7% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave7.FiftyPlusCircuits
      (`Collatz.Wave7.FiftyPlusCircuits ++ n.getId.eraseMacroScopes))
local elab "p8% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave8.SixtyPlusCircuits
      (`Collatz.Wave8A ++ n.getId.eraseMacroScopes))
local elab "p9% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave9.SimonsDeWegerAndCoupling
      (`Collatz.Wave9A ++ n.getId.eraseMacroScopes))
local elab "p13% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave13.GlobalCutCouplingAndSignAsymmetry
      (`Collatz.Wave13A ++ n.getId.eraseMacroScopes))

local notation "Open₁₄" => (p5% OpenBudget)
local notation "High₁₄" => (p5% highCount)

/-! ### Budgets -/

private theorem t58 : Open₁₄ 84 58 133532421 := by
  intro x y cs p cap len
  have h := (p13% to56) ((p13% step16) ((p13% openNil) 78116548)) p cap (by omega)
  omega

private theorem t64 : Open₁₄ 84 64 (384768080+effectiveRiseBudget 2 225089410) := by
  intro x y cs p cap len
  exact (p13% to62) (m:=2) (fun pp sm sz =>
    open_overlap_rise_budget pp sz ((p5% bits_of_cap) sm)) p cap (by omega)

private theorem t69 : Open₁₄ 84 69 (384768080+effectiveRiseBudget 7 225089410) := by
  intro x y cs p cap len
  exact (p13% to62) (m:=7) (fun pp sm sz =>
    open_overlap_rise_budget pp sz ((p5% bits_of_cap) sm)) p cap (by omega)

/-- The budgets used at one dyadic threshold with an `n`-circuit prefix. -/
private theorem budgets72 {B n C : ℕ} (b : B≤49) (ns : n≤8) (c : C≤3400)
    (pre : (p8% PrefixCap) B n C) :
    Open₁₄ B (n+60) (13200+224032247) ∧ Open₁₄ B (n+61) (13200+355091194) ∧
    Open₁₄ B (n+62) (13200+384768080) ∧ Open₁₄ B (n+63) (13200+609857490) ∧
    Open₁₄ B (n+64) (13200+(384768080+effectiveRiseBudget 2 225089410)) ∧
    Open₁₄ B (n+68) (13200+(384768080+effectiveRiseBudget 6 225089410)) ∧
    Open₁₄ B (n+69) (13200+(384768080+effectiveRiseBudget 7 225089410)) :=
  ⟨(p13% viaPrefix13) b ns c pre (fun q l n => (p13% t60) q l n),
    (p13% viaPrefix13) b ns c pre (fun q l n => (p13% t61) q l n),
    (p13% viaPrefix13) b ns c pre (fun q l n => (p13% t62) q l n),
    (p13% viaPrefix13) b ns c pre (fun q l n => (p13% t63) q l n),
    (p13% viaPrefix13) b ns c pre t64,
    (p13% viaPrefix13) b ns c pre (fun q l n => (p13% t68) q l n),
    (p13% viaPrefix13) b ns c pre t69⟩

/-! ### Counting valleys above a dyadic threshold at size 72 -/

private theorem count72 {x B h E : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs≠[]) (size : cs.length≤72) (long : h+1≤cs.length)
    (four : 397573379≤circuitOdds cs) (floor : ∀v∈circuitValleys x cs, 4≤v)
    (b : B≤49) (b34 : 34≤B) (lo : 65≤h) (hi : h≤70) (elo : 5000000≤E) (ehi : E≤7000000)
    (pay : 384814047≤h*E) (ep : h*E≤397569000)
    (mid : Open₁₄ B (h-2) (13200+224032247)) (pre : Open₁₄ B (h-1) (13200+355091194))
    (top : Open₁₄ B h (13200+384768080)) (big : Open₁₄ B (h+1) (13200+609857490)) :
    h+1≤High₁₄ (2^B) (circuitValleys x cs) := by
  by_cases sm : 3*circuitOdds cs≤4*553000000
  · have charge : cs.length*B+h*E<circuitOdds cs := by
      have q := Nat.mul_le_mul size b
      omega
    apply (p8% countCompletedCapped) (h:=h) (E:=E) p ne long charge
      ((p8% closedFallsAtFour) p ne floor sm) b
    intro u v ds q low nz len
    have rate := Nat.mul_le_mul_left ds.length elo
    by_cases s : ds.length≤54
    · have old := (p7% excursion49_54) q (low.trans_le (Nat.pow_le_pow_right (by decide) b)) nz s
      omega
    by_cases before : ds.length≤h-2
    · have cost := mid q low before
      omega
    by_cases prev : ds.length≤h-1
    · have cost := pre q low prev
      have el : ds.length = h-1 := by omega
      have e1 : (h-1)*E+E = h*E := by
        obtain ⟨j,rfl⟩ : ∃ j, h = j+1 := ⟨h-1, by omega⟩
        simp [Nat.succ_mul]
      rw [el]
      omega
    have cost := top q low len
    have el : ds.length = h := by omega
    rw [el]
    omega
  · have charge : cs.length*B+h*10000000<circuitOdds cs := by
      have q := Nat.mul_le_mul size b
      omega
    apply (p7% countHigh) (B:=B) (h:=h) (E:=10000000) p long charge
    intro u v ds q low nz len
    by_cases one : ds.length≤1
    · have cost := (p5% tail_budget) B 1 1
        (fun i hi => by interval_cases i <;> decide +kernel) q low one
      omega
    by_cases s : ds.length≤54
    · have old := (p7% excursion49_54) q (low.trans_le (Nat.pow_le_pow_right (by decide) b)) nz s
      omega
    by_cases before : ds.length≤h
    · have cost := top q low before
      omega
    have cost := big q low len
    omega

private theorem highCons14 (B v : ℕ) (vs : List ℕ) :
    High₁₄ B (v::vs)=(if B≤v then 1 else 0)+High₁₄ B vs := rfl

private theorem highNil14 (B : ℕ) : High₁₄ B []=0 := rfl

private theorem highAll14 {T : ℕ} {vs : List ℕ} (all : ∀ v∈vs, T≤v) : High₁₄ T vs = vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [highCons14, ite_eq_left (all v (by simp)), ih (fun w hw => all w (by simp [hw]))]
    simp [Nat.add_comm]

private theorem high_add_countP (T : ℕ) (vs : List ℕ) :
    High₁₄ T vs + vs.countP (fun v => decide (v<T)) = vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [highCons14, List.countP_cons, List.length_cons]
    by_cases g : T≤v
    · have ng : ¬ v<T := by omega
      simp only [ite_eq_left g, ng, decide_false, Bool.false_eq_true, ite_false]
      omega
    · have ng : v<T := by omega
      simp only [ite_eq_right g, ng, decide_true, ite_true]
      omega

/-- Reciprocal sum in units of `2^-49` above the kernel raw floor, with eight bands. -/
private theorem eightBands (vs : List ℕ) (floor : ∀v∈vs, 4563410944≤v) :
    (vs.map (fun v : ℕ => 1/(v:ℝ))).sum * 2^49 +
    90594*(High₁₄ (2^34) vs:ℝ) + 16384*(High₁₄ (2^35) vs:ℝ) + 8192*(High₁₄ (2^36) vs:ℝ) +
    6144*(High₁₄ (2^38) vs:ℝ) + 1920*(High₁₄ (2^42) vs:ℝ) + 127*(High₁₄ (2^49) vs:ℝ) +
    (1/2)*(High₁₄ (2^84) vs:ℝ) ≤ 123362*(vs.length:ℝ) := by
  induction vs with
  | nil => simp [highNil14]
  | cons v vs ih =>
    have tail := ih (fun z hz => floor z (List.mem_cons_of_mem _ hz))
    have base := floor v (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,highCons14]
    by_cases g6 : 2^84≤v
    · have g0 : 2^34≤v := by omega
      have g1 : 2^35≤v := by omega
      have g2 : 2^36≤v := by omega
      have g3 : 2^38≤v := by omega
      have g4 : 2^42≤v := by omega
      have g5 : 2^49≤v := by omega
      have step := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^84) (by exact_mod_cast g6 : (2:ℝ)^84≤v)
      simp only [ite_eq_left g0,ite_eq_left g1,ite_eq_left g2,ite_eq_left g3,ite_eq_left g4,ite_eq_left g5,ite_eq_left g6,Nat.cast_add,Nat.cast_one]
      linarith only [tail,step]
    by_cases g5 : 2^49≤v
    · have g0 : 2^34≤v := by omega
      have g1 : 2^35≤v := by omega
      have g2 : 2^36≤v := by omega
      have g3 : 2^38≤v := by omega
      have g4 : 2^42≤v := by omega
      have step := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^49) (by exact_mod_cast g5 : (2:ℝ)^49≤v)
      simp only [ite_eq_left g0,ite_eq_left g1,ite_eq_left g2,ite_eq_left g3,ite_eq_left g4,ite_eq_left g5,ite_eq_right g6,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
      linarith only [tail,step]
    by_cases g4 : 2^42≤v
    · have g0 : 2^34≤v := by omega
      have g1 : 2^35≤v := by omega
      have g2 : 2^36≤v := by omega
      have g3 : 2^38≤v := by omega
      have step := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^42) (by exact_mod_cast g4 : (2:ℝ)^42≤v)
      simp only [ite_eq_left g0,ite_eq_left g1,ite_eq_left g2,ite_eq_left g3,ite_eq_left g4,ite_eq_right g5,ite_eq_right g6,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
      linarith only [tail,step]
    by_cases g3 : 2^38≤v
    · have g0 : 2^34≤v := by omega
      have g1 : 2^35≤v := by omega
      have g2 : 2^36≤v := by omega
      have step := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^38) (by exact_mod_cast g3 : (2:ℝ)^38≤v)
      simp only [ite_eq_left g0,ite_eq_left g1,ite_eq_left g2,ite_eq_left g3,ite_eq_right g4,ite_eq_right g5,ite_eq_right g6,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
      linarith only [tail,step]
    by_cases g2 : 2^36≤v
    · have g0 : 2^34≤v := by omega
      have g1 : 2^35≤v := by omega
      have step := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^36) (by exact_mod_cast g2 : (2:ℝ)^36≤v)
      simp only [ite_eq_left g0,ite_eq_left g1,ite_eq_left g2,ite_eq_right g3,ite_eq_right g4,ite_eq_right g5,ite_eq_right g6,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
      linarith only [tail,step]
    by_cases g1 : 2^35≤v
    · have g0 : 2^34≤v := by omega
      have step := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^35) (by exact_mod_cast g1 : (2:ℝ)^35≤v)
      simp only [ite_eq_left g0,ite_eq_left g1,ite_eq_right g2,ite_eq_right g3,ite_eq_right g4,ite_eq_right g5,ite_eq_right g6,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
      linarith only [tail,step]
    by_cases g0 : 2^34≤v
    · have step := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^34) (by exact_mod_cast g0 : (2:ℝ)^34≤v)
      simp only [ite_eq_left g0,ite_eq_right g1,ite_eq_right g2,ite_eq_right g3,ite_eq_right g4,ite_eq_right g5,ite_eq_right g6,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
      linarith only [tail,step]
    have step := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4563410944)
      (by exact_mod_cast base : (4563410944:ℝ)≤v)
    simp only [ite_eq_right g0,ite_eq_right g1,ite_eq_right g2,ite_eq_right g3,ite_eq_right g4,ite_eq_right g5,ite_eq_right g6,Nat.cast_add,Nat.cast_zero]
    linarith only [tail,step]

/-! ### The gate `397573379 ≤ K` at size 72 -/

/-- The Wave 9A gate at size 72. The last step counts 65 valleys above `2^36`, which
needs the budget of 58 circuits from 84 bits. -/
private theorem gateway72 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs≠[]) (lo : 72≤cs.length) (size : cs.length≤72)
    (floor : ∀ v∈circuitValleys x cs, 4563410944≤v) :
    397573379≤circuitOdds cs := by
  have nx : x≠1 := by
    have mem : x∈circuitValleys x cs := by cases cs <;> simp_all [circuitValleys]
    have xlow := floor x mem
    omega
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) floor).1
  have sz : (cs.length:ℝ) ≤ 72 := by exact_mod_cast size
  have five : ∀ j, Open₁₄ 36 (j+55) (30602450+effectiveRiseBudget j 17909000) :=
    fun j => (p8% strengthenedTail) (r:=5) (B:=36) (fun t h => (p8% prefix_five_84) t h) j
  have cheap : (p8% LinearArc) 36 55 1700000 :=
    (p8% extendLinear) (k:=51) (E:=820000) (fun q low nz len => (p7% excursion36_51) q low nz len)
      ((p8% eight36) 2) (by decide) (by decide +kernel)
  have cheap54 : (p8% LinearArc) 36 54 1000000 :=
    (p8% extendLinear) (k:=51) (E:=820000) (fun q low nz len => (p7% excursion36_51) q low nz len)
      ((p8% eight36) 1) (by decide) (by decide +kernel)
  have cheap57 : (p8% LinearArc) 36 57 1700000 :=
    (p8% extendLinear) (k:=55) (E:=1700000) cheap (five 2) le_rfl (by decide +kernel)
  have nine (j : ℕ) : Open₁₄ 36 (j+57) (57002450+effectiveRiseBudget j 33354000) := by
    intro x y ds q low len
    have cap := (p8% prefix_five_84) ((p8% from84) ((p8% prefix9) (m:=j)
      (fun pp sm sz => open_overlap_rise_budget pp sz ((p5% bits_of_cap) sm))))
      (by omega) q low len
    omega
  have ar58 : (p8% LinearArc) 36 58 1700000 :=
    (p8% extendLinear) (k:=57) (E:=1700000) cheap57 (nine 1) le_rfl (by decide +kernel)
  have ar59 : (p8% LinearArc) 36 59 1750000 :=
    (p8% extendLinear) (k:=58) (E:=1700000) ar58 ((p8% tenTail) 0) (by decide) (by decide +kernel)
  have seed := odd_steps_through_one_hundred_one p ne nx (by omega)
  have one : 64497107 ≤ circuitOdds cs := by
    by_contra! small
    have count := (p8% countCompleted) (B:=36) (h:=49) p ne (by omega)
      (by omega : cs.length*36+49*219000 < _) (by omega) (by decide) (by decide)
      (fun q low nz len => (p7% excursion36_49) q low nz len)
    have high : (50:ℝ) ≤ High₁₄ (2^36) (circuitValleys x cs) := by exact_mod_cast count
    have mix := (p5% reciprocal_by_count) (T:=2^36) (by decide) (by decide) floor
    rw [(p5% valley_len)] at mix
    apply small.not_ge
    apply (p7% cut64497107) hk pos
    apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
    norm_num only [Nat.reducePow] at high
    norm_num
    linarith only [high,sz]
  have two : 118212940 ≤ circuitOdds cs := by
    by_contra! small
    have count := (p8% countCompleted) (B:=36) (h:=54) p ne (by omega)
      (by omega : cs.length*36+54*1000000 < _) (by omega) (by decide) (by decide) cheap54
    have high : (55:ℝ) ≤ High₁₄ (2^36) (circuitValleys x cs) := by exact_mod_cast count
    have mix := (p5% reciprocal_by_count) (T:=2^36) (by decide) (by decide) floor
    rw [(p5% valley_len)] at mix
    apply small.not_ge
    apply (p7% cut118212940) hk pos
    apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
    norm_num only [Nat.reducePow] at high
    norm_num
    linarith only [high,sz]
  have big : 171928773 ≤ circuitOdds cs := by
    by_contra! small
    have count := (p8% countCompleted) (B:=36) (h:=59) p ne (by omega)
      (by omega : cs.length*36+59*1750000 < _) (by omega) (by decide) (by decide) ar59
    have high : (60:ℝ) ≤ High₁₄ (2^36) (circuitValleys x cs) := by exact_mod_cast count
    have mix := (p5% reciprocal_by_count) (T:=2^36) (by decide) (by decide) floor
    rw [(p5% valley_len)] at mix
    apply small.not_ge
    apply (p7% cut171928773) hk pos
    apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
    norm_num only [Nat.reducePow] at high
    norm_num
    linarith only [high,sz]
  by_contra! small
  have hu := (p8% countCompleted) (B:=49) (h:=55) p ne (by omega)
    (by omega : cs.length*49+55*3120000 < _) (by omega) (by decide) (by decide)
    (fun q l n b => (p8% linear49a) q l n b)
  have o62 : Open₁₄ 36 62 (13200+80618458) := fun q l n =>
    (p13% viaPrefix13) (B:=36) (n:=6) (by decide) (by decide) (by decide)
      (fun q l n => (p9% compactRow6) q l n) (fun q l n => (p13% t56) q l n) q l (by omega)
  have o63 : Open₁₄ 36 63 (13200+127780337) := fun q l n =>
    (p13% viaPrefix13) (B:=36) (n:=6) (by decide) (by decide) (by decide)
      (fun q l n => (p9% compactRow6) q l n) (fun q l n => (p13% t57) q l n) q l (by omega)
  have o64 : Open₁₄ 36 64 (13200+133532421) := fun q l n =>
    (p13% viaPrefix13) (B:=36) (n:=6) (by decide) (by decide) (by decide)
      (fun q l n => (p9% compactRow6) q l n) t58 q l (by omega)
  have ht := (p8% countCompletedCapped) (B:=36) (h:=64) (E:=2686344) p ne (by omega)
    (by omega : cs.length*36+64*2686344 < _) ((p8% closedFalls) p ne (by omega)) (by decide) (by
      intro u v ds q low nz len
      by_cases s : ds.length≤51
      · have old := (p7% excursion36_51) q low nz s
        omega
      by_cases before : ds.length≤62
      · have cost := o62 q low before
        omega
      by_cases prev : ds.length≤63
      · have cost := o63 q low prev
        omega
      have cost := o64 q low len
      omega)
  have med : (65:ℝ) ≤ High₁₄ (2^36) (circuitValleys x cs) := by exact_mod_cast ht
  have top : (56:ℝ) ≤ High₁₄ (2^49) (circuitValleys x cs) := by exact_mod_cast hu
  have mix := (p7% twiceDiscounted) (T:=2^36) (U:=2^49) (by decide) (by decide) (by decide)
    _ floor
  rw [(p5% valley_len)] at mix
  apply small.not_ge
  apply (p7% cut397573379) hk pos
  apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
  norm_num only [Nat.reducePow] at med top
  norm_num
  linarith only [med,top,sz]

/-- Wave 9A's closing argument above a 49-bit floor, at size 72. -/
private theorem finish72 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 72) (floor : ∀ v∈circuitValleys x cs, 2^49 ≤ v) :
    False := by
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) floor).1
  obtain ⟨a,b,c,d⟩ := (p7% growthLogs)
  have high : 10^12 < circuitOdds cs := by
    apply linear_gap_cutoff (p:=1193652440098) (q:=753110839881) (by decide) hk pos
      ((p7% commonGap) p ne size (by decide) floor)
    · push_cast; linarith only [a,b,c,d]
    · norm_num; linarith only [a,b,c,d]
  have small : 30602300+effectiveRiseBudget 22 17909000 < 10^12 := by decide +kernel
  have f84 := (p5% floorOfBudget) p size (small.trans high)
    ((p8% from84) (m:=22) (fun q low len => open_overlap_rise_budget q len ((p5% bits_of_cap) low)))
  have big : 13*10^21 < circuitOdds cs := by
    apply linear_gap_cutoff (p:=12261796429850908150604) (q:=7736332199829210068325)
      (by decide) hk pos ((p7% commonGap) p ne size (by decide) f84)
    · push_cast; linarith only [a,b,c,d]
    · norm_num; linarith only [a,b,c,d]
  have upper := ((t8_rotation_ceilings p ne).1 (by omega)).2
  omega

/-! ### The lattice of exponent pairs near `630138897 / 397573379` -/

/-- Below the next positive convergent denominator `6586818670`, a positive logarithmic
gap smaller than four times the gap of `630138897 / 397573379` forces the exponent pair to
be one of the first three multiples of that convergent. -/
theorem exponent_pair_classification {S K : ℕ} (hK : 0<K) (hlt : K<6586818670)
    (pos : 0<logGap S K) (small : logGap S K < 4*logGap 630138897 397573379) :
    (S=630138897 ∧ K=397573379) ∨ (S=1260277794 ∧ K=795146758) ∨
      (S=1890416691 ∧ K=1192720137) := by
  obtain ⟨l,u,a,b⟩ := (p5% narrow_logs)
  obtain ⟨A,hA⟩ : ∃ A : ℤ, A = (S:ℤ)*6189245291-(K:ℤ)*9809721694 := ⟨_,rfl⟩
  obtain ⟨B,hB⟩ : ∃ B : ℤ, B = (K:ℤ)*630138897-(S:ℤ)*397573379 := ⟨_,rfl⟩
  have hS : (S:ℤ) = A*630138897+B*9809721694 := by rw [hA,hB]; ring
  have hK' : (K:ℤ) = A*397573379+B*6189245291 := by rw [hA,hB]; ring
  have hSr : (S:ℝ) = (A:ℝ)*630138897+(B:ℝ)*9809721694 := by exact_mod_cast hS
  have hKr : (K:ℝ) = (A:ℝ)*397573379+(B:ℝ)*6189245291 := by exact_mod_cast hK'
  have gpos : 0 < (630138897:ℝ)*Real.log 2-397573379*Real.log 3 := by linarith only [l,u,a,b]
  have lpos : 0 < (6189245291:ℝ)*Real.log 3-9809721694*Real.log 2 := by linarith only [l,u,a,b]
  have key : logGap S K = (A:ℝ)*((630138897:ℝ)*Real.log 2-397573379*Real.log 3) -
      (B:ℝ)*((6189245291:ℝ)*Real.log 3-9809721694*Real.log 2) := by
    rw [logGap,hSr,hKr]; ring
  have gval : logGap 630138897 397573379 = (630138897:ℝ)*Real.log 2-397573379*Real.log 3 := by
    norm_num only [logGap,Nat.cast_ofNat]
  rw [gval] at small
  rw [key] at pos small
  have kpos : (0:ℤ) < K := by exact_mod_cast hK
  have klt : (K:ℤ) < 6586818670 := by exact_mod_cast hlt
  rcases lt_trichotomy B 0 with hb | hb | hb
  · exfalso
    have hA16 : (16:ℤ) ≤ A := by omega
    have h1 : (16:ℝ) ≤ A := by exact_mod_cast hA16
    have h2 : (B:ℝ) ≤ 0 := by exact_mod_cast hb.le
    have t1 := mul_le_mul_of_nonneg_right h1 gpos.le
    have t2 := mul_nonneg (neg_nonneg.mpr h2) lpos.le
    linarith only [t1,t2,small,gpos]
  · subst hb
    simp only [Int.cast_zero,zero_mul,sub_zero] at pos small
    have hApos : (0:ℝ) < A := (mul_pos_iff_of_pos_right gpos).mp pos
    have hAlt : (A:ℝ) < 4 := lt_of_mul_lt_mul_right small gpos.le
    have i1 : (0:ℤ) < A := by exact_mod_cast hApos
    have i2 : A < (4:ℤ) := by exact_mod_cast hAlt
    clear hA hB hSr hKr key pos small
    simp only [zero_mul,add_zero] at hS hK'
    interval_cases A
    · left; constructor <;> omega
    · right; left; constructor <;> omega
    · right; right; constructor <;> omega
  · exfalso
    have h2 : (0:ℝ) < B := by exact_mod_cast hb
    have t2 := mul_pos h2 lpos
    have hApos : (0:ℝ) < A := (mul_pos_iff_of_pos_right gpos).mp (by linarith only [t2,pos])
    have i1 : (0:ℤ) < A := by exact_mod_cast hApos
    omega

/-! ### The seven counts and the pinned exponents -/

private theorem steps_split (ds : List Circuit) :
    circuitSteps ds=circuitOdds ds+(ds.map Circuit.fall).sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp [circuitSteps,circuitOdds,add_assoc,add_left_comm] at ih ⊢

private theorem counts72 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs≠[])
    (lo : 72≤cs.length) (size : cs.length≤72) (four : 397573379≤circuitOdds cs)
    (floor : ∀v∈circuitValleys x cs, 4≤v) :
    71≤High₁₄ (2^34) (circuitValleys x cs) ∧ 70≤High₁₄ (2^35) (circuitValleys x cs) ∧
    69≤High₁₄ (2^36) (circuitValleys x cs) ∧ 68≤High₁₄ (2^38) (circuitValleys x cs) ∧
    67≤High₁₄ (2^42) (circuitValleys x cs) ∧ 66≤High₁₄ (2^49) (circuitValleys x cs) ∧
    62≤High₁₄ (2^84) (circuitValleys x cs) := by
  obtain ⟨m34,q34,t34,g34,_⟩ := budgets72 (B:=34) (n:=8) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow8) q l n)
  obtain ⟨m35,q35,t35,g35,_⟩ := budgets72 (B:=35) (n:=7) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow7) q l n)
  obtain ⟨m36,q36,t36',g36,_⟩ := budgets72 (B:=36) (n:=6) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow6) q l n)
  obtain ⟨m38,q38,t38,g38,_⟩ := budgets72 (B:=38) (n:=5) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow5) q l n)
  obtain ⟨m42,q42,t42,g42,_⟩ := budgets72 (B:=42) (n:=4) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow4) q l n)
  obtain ⟨m49,q49,t49,g49,_⟩ := budgets72 (B:=49) (n:=3) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow3) q l n)
  have c34 := count72 (B:=34) (h:=70) (E:=5600000) p ne size (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m34 q l n) (fun q l n => q34 q l n) (fun q l n => t34 q l n)
    (fun q l n => g34 q l n)
  have c35 := count72 (B:=35) (h:=69) (E:=5761000) p ne size (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m35 q l n) (fun q l n => q35 q l n) (fun q l n => t35 q l n)
    (fun q l n => g35 q l n)
  have c36 := count72 (B:=36) (h:=68) (E:=5846000) p ne size (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m36 q l n) (fun q l n => q36 q l n) (fun q l n => t36' q l n)
    (fun q l n => g36 q l n)
  have c38 := count72 (B:=38) (h:=67) (E:=5933000) p ne size (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m38 q l n) (fun q l n => q38 q l n) (fun q l n => t38 q l n)
    (fun q l n => g38 q l n)
  have c42 := count72 (B:=42) (h:=66) (E:=6023000) p ne size (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m42 q l n) (fun q l n => q42 q l n) (fun q l n => t42 q l n)
    (fun q l n => g42 q l n)
  have c49 := count72 (B:=49) (h:=65) (E:=6116000) p ne size (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m49 q l n) (fun q l n => q49 q l n) (fun q l n => t49 q l n)
    (fun q l n => g49 q l n)
  have c84 := (p7% countHigh) (T:=2^84) (B:=84) (h:=61) (E:=6517496) p (by omega)
    (by omega : cs.length*84+61*6517496 < _) (by
      intro u v ds q low nz len
      by_cases one : ds.length≤1
      · have cost := (p5% tail_budget) 84 1 1
          (fun i hi => by interval_cases i <;> decide +kernel) q low one
        omega
      by_cases s : ds.length≤36
      · have cost := (p13% t36) q low s
        omega
      by_cases s60 : ds.length≤60
      · have cost := (p13% t60) q low s60
        omega
      by_cases s61 : ds.length≤61
      · have cost := (p13% t61) q low s61
        omega
      have cost := (p13% t62) q low len
      omega)
  exact ⟨c34,c35,c36,c38,c42,c49,c84⟩

/-- With exponents twice the convergent, no valley lies below `2^34`. -/
private theorem closingDouble {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (size : cs.length≤72) (hK : circuitOdds cs=795146758) (hS : circuitSteps cs=1260277794) :
    ∀ v∈circuitValleys x cs, 2^34≤v := by
  obtain ⟨_,_,_,front,_⟩ := budgets72 (B:=34) (n:=8) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow8) q l n)
  intro v hv
  by_contra! low
  obtain ⟨a,b,rfl,ha,hb⟩ := (p5% rotateAt) p hv
  have q := (p5% joinPath) hb ha
  have co : circuitOdds (b++a) = circuitOdds (a++b) := by simp [circuitOdds,Nat.add_comm]
  have fs : circuitSteps (b++a) = circuitSteps (a++b) := by simp [circuitSteps,Nat.add_comm]
  have sz : (b++a).length ≤ 72 := by simpa [Nat.add_comm] using size
  have nz : b++a ≠ [] := by
    intro e
    have : circuitOdds (b++a) = 0 := by rw [e]; rfl
    omega
  obtain ⟨t,c,y,split,init,last⟩ := (p5% peelLast) q nz
  have shorter : t.length ≤ 8+63 := by rw [split] at sz; simp at sz; omega
  have paid := front init low shorter
  have count := init.count_bounds.2
  have odds : circuitOdds (b++a)=circuitOdds t+c.rise := by rw [split]; simp [circuitOdds]
  have st : circuitSteps (b++a)=circuitSteps t+(c.rise+c.fall) := by rw [split]; simp [circuitSteps]
  have hf : c.fall ≤ 553000000 := by omega
  have lastSmall := (p8% lastRise) last (low.trans_le (Nat.pow_le_pow_right (by decide) (by decide))) hf
  omega

/-- The core of the size-72 analysis above the kernel raw floor. -/
private theorem pin72 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs≠[])
    (lo : 72≤cs.length) (size : cs.length≤72)
    (floor : ∀v∈circuitValleys x cs, 4563410944≤v) :
    circuitOdds cs=397573379 ∧ circuitSteps cs=630138897 := by
  have four := gateway72 p ne lo size floor
  have floor4 : ∀v∈circuitValleys x cs, 4≤v := fun v hv => (by decide : 4≤4563410944).trans (floor v hv)
  obtain ⟨c34,c35,c36,c38,c42,c49,c84⟩ := counts72 p ne lo size four floor4
  have r34 : (71:ℝ) ≤ High₁₄ (2^34) (circuitValleys x cs) := by exact_mod_cast c34
  have r35 : (70:ℝ) ≤ High₁₄ (2^35) (circuitValleys x cs) := by exact_mod_cast c35
  have r36 : (69:ℝ) ≤ High₁₄ (2^36) (circuitValleys x cs) := by exact_mod_cast c36
  have r38 : (68:ℝ) ≤ High₁₄ (2^38) (circuitValleys x cs) := by exact_mod_cast c38
  have r42 : (67:ℝ) ≤ High₁₄ (2^42) (circuitValleys x cs) := by exact_mod_cast c42
  have r49 : (66:ℝ) ≤ High₁₄ (2^49) (circuitValleys x cs) := by exact_mod_cast c49
  have r84 : (62:ℝ) ≤ High₁₄ (2^84) (circuitValleys x cs) := by exact_mod_cast c84
  have sz : (cs.length:ℝ) ≤ 72 := by exact_mod_cast size
  have mix := eightBands _ floor
  rw [(p5% valley_len)] at mix
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) floor).1
  have gapSum := individual_reciprocal_gap p ne
  obtain ⟨l,u,a,b⟩ := (p5% narrow_logs)
  obtain ⟨_,_,_,_,o34,_,_⟩ := budgets72 (B:=34) (n:=8) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow8) q l n)
  obtain ⟨_,_,_,_,_,o42,_⟩ := budgets72 (B:=42) (n:=4) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow4) q l n)
  obtain ⟨_,_,_,_,_,_,o49⟩ := budgets72 (B:=49) (n:=3) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow3) q l n)
  -- the tail of the argument once no valley lies below `2^34`
  have noLow : (∀v∈circuitValleys x cs, 2^34≤v) →
      ((circuitValleys x cs).map (fun v : ℕ => 1/(v:ℝ))).sum*2^49 ≤ 92323 := by
    intro all
    have e34 := highAll14 all
    rw [(p5% valley_len)] at e34
    have lr : (72:ℝ) ≤ cs.length := by exact_mod_cast lo
    have h34 : (High₁₄ (2^34) (circuitValleys x cs):ℝ) = cs.length := by exact_mod_cast e34
    norm_num only [Nat.reducePow,Nat.cast_ofNat] at mix r35 r36 r38 r42 r49 r84 h34 ⊢
    linarith only [mix,h34,r35,r36,r38,r42,r49,r84,sz,lr]
  by_cases hbig : 6586818670≤circuitOdds cs
  · exfalso
    have f42 := (p5% floorOfBudget) p (size.trans (by decide : 72≤4+68))
      (lt_of_lt_of_le
        (by decide +kernel : 13200+(384768080+effectiveRiseBudget 6 225089410)<6586818670) hbig)
      (fun q l n => o42 q l n)
    have mix2 := (p5% reciprocal_by_count) (T:=2^49) (by decide) (by decide) f42
    rw [(p5% valley_len)] at mix2
    obtain ⟨a',b',c',d'⟩ := (p7% growthLogs)
    have high : 10^11 < circuitOdds cs := by
      apply linear_gap_cutoff (p:=103768467013) (q:=65470613321) (G:=834/2^49) (by decide) hk pos
      · apply gapSum.trans_le (mix2.trans ?_)
        norm_num only [Nat.reducePow,Nat.cast_ofNat] at r49 ⊢
        linarith only [r49,sz]
      · push_cast; linarith only [a',b',c',d']
      · norm_num; linarith only [a',b',c',d']
    apply finish72 p ne size
    exact (p5% floorOfBudget) p (size.trans (by decide : 72≤3+69))
      (lt_trans
        (by decide +kernel : 13200+(384768080+effectiveRiseBudget 7 225089410)<10^11) high)
      (fun q l n => o49 q l n)
  · have small : logGap (circuitSteps cs) (circuitOdds cs) < 4*logGap 630138897 397573379 := by
      apply gapSum.trans_le
      norm_num only [logGap,Nat.cast_ofNat]
      norm_num only [Nat.reducePow,Nat.cast_ofNat] at mix r34 r35 r36 r38 r42 r49 r84
      linarith only [mix,r34,r35,r36,r38,r42,r49,r84,sz,l,u,a,b]
    rcases exponent_pair_classification hk (by omega) pos small with ⟨hS,hK⟩ | ⟨hS,hK⟩ | ⟨hS,hK⟩
    · exact ⟨hK,hS⟩
    · exfalso
      have bound := noLow (closingDouble p size hK hS)
      rw [hS,hK] at gapSum
      norm_num only [logGap,Nat.cast_ofNat] at gapSum
      linarith only [bound,gapSum,l,u,a,b]
    · exfalso
      have all := (p5% floorOfBudget) p (size.trans (by decide : 72≤8+64))
        (by rw [hK]; decide +kernel :
          13200+(384768080+effectiveRiseBudget 2 225089410) < circuitOdds cs)
        (fun q l n => o34 q l n)
      have bound := noLow all
      rw [hS,hK] at gapSum
      norm_num only [logGap,Nat.cast_ofNat] at gapSum
      linarith only [bound,gapSum,l,u,a,b]


/-! ### Public statements at 72 circuits -/

/-- **Exponent pinning at 72 circuits (unconditional).** A nontrivial positive closed path
with at most 72 maximal circuits has exactly 72 circuits, exactly `397573379` odd steps and
exactly `630138897` halvings: `S / K` is the single convergent `630138897 / 397573379` of
`log 3 / log 2`. Every other exponent pair is excluded. -/
theorem seventy_two_exponents_pinned {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 72) (nx : x ≠ 1) :
    cs.length = 72 ∧ circuitOdds cs = 397573379 ∧ circuitSteps cs = 630138897 := by
  have lo : 72 ≤ cs.length := by
    by_contra h
    exact nx (seventy_one_circuit_exclusion p ne (by omega))
  have floor := (p5% Descent.floor_of_hits) p ne nx raw_floor_4563410944
  obtain ⟨hK,hS⟩ := pin72 p ne lo size floor
  exact ⟨by omega,hK,hS⟩

/-- **Valley profile of the one surviving 72-circuit shape.** All valleys are at least the
kernel raw floor, and at most `1, 2, 3, 4, 5, 6, 10` of them lie below
`2^34, 2^35, 2^36, 2^38, 2^42, 2^49, 2^84`. -/
theorem seventy_two_valley_profile {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 72) (nx : x ≠ 1) :
    (∀ v∈circuitValleys x cs, 4563410944 ≤ v) ∧
    (circuitValleys x cs).countP (fun v => decide (v<2^34)) ≤ 1 ∧
    (circuitValleys x cs).countP (fun v => decide (v<2^35)) ≤ 2 ∧
    (circuitValleys x cs).countP (fun v => decide (v<2^36)) ≤ 3 ∧
    (circuitValleys x cs).countP (fun v => decide (v<2^38)) ≤ 4 ∧
    (circuitValleys x cs).countP (fun v => decide (v<2^42)) ≤ 5 ∧
    (circuitValleys x cs).countP (fun v => decide (v<2^49)) ≤ 6 ∧
    (circuitValleys x cs).countP (fun v => decide (v<2^84)) ≤ 10 := by
  obtain ⟨len,hK,-⟩ := seventy_two_exponents_pinned p ne size nx
  have floor := (p5% Descent.floor_of_hits) p ne nx raw_floor_4563410944
  have floor4 : ∀v∈circuitValleys x cs, 4≤v :=
    fun v hv => (by decide : 4≤4563410944).trans (floor v hv)
  obtain ⟨c34,c35,c36,c38,c42,c49,c84⟩ := counts72 p ne (by omega) size (by omega) floor4
  have vl := (p5% valley_len) x cs
  have e34 := high_add_countP (2^34) (circuitValleys x cs)
  have e35 := high_add_countP (2^35) (circuitValleys x cs)
  have e36 := high_add_countP (2^36) (circuitValleys x cs)
  have e38 := high_add_countP (2^38) (circuitValleys x cs)
  have e42 := high_add_countP (2^42) (circuitValleys x cs)
  have e49 := high_add_countP (2^49) (circuitValleys x cs)
  have e84 := high_add_countP (2^84) (circuitValleys x cs)
  refine ⟨floor,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

/-- **The surviving shape needs a valley below `2^35`.** If all 72 valleys were at least
`2^35`, their reciprocals would sum to at most `59555 / 2^49`, below the logarithmic gap
`59584.58… / 2^49` of the pinned exponent pair. -/
theorem seventy_two_low_valley {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 72) (nx : x ≠ 1) :
    ∃ v∈circuitValleys x cs, v < 2^35 := by
  by_contra! all
  obtain ⟨len,hK,hS⟩ := seventy_two_exponents_pinned p ne size nx
  have floor := (p5% Descent.floor_of_hits) p ne nx raw_floor_4563410944
  have floor4 : ∀v∈circuitValleys x cs, 4≤v :=
    fun v hv => (by decide : 4≤4563410944).trans (floor v hv)
  obtain ⟨-,-,c36,c38,c42,c49,c84⟩ := counts72 p ne (by omega) size (by omega) floor4
  have e34 := highAll14 (fun v hv => (by decide : 2^34≤2^35).trans (all v hv))
  have e35 := highAll14 all
  rw [(p5% valley_len)] at e34 e35
  have h34 : (High₁₄ (2^34) (circuitValleys x cs):ℝ) = 72 := by exact_mod_cast e34.trans len
  have h35 : (High₁₄ (2^35) (circuitValleys x cs):ℝ) = 72 := by exact_mod_cast e35.trans len
  have r36 : (69:ℝ) ≤ High₁₄ (2^36) (circuitValleys x cs) := by exact_mod_cast c36
  have r38 : (68:ℝ) ≤ High₁₄ (2^38) (circuitValleys x cs) := by exact_mod_cast c38
  have r42 : (67:ℝ) ≤ High₁₄ (2^42) (circuitValleys x cs) := by exact_mod_cast c42
  have r49 : (66:ℝ) ≤ High₁₄ (2^49) (circuitValleys x cs) := by exact_mod_cast c49
  have r84 : (62:ℝ) ≤ High₁₄ (2^84) (circuitValleys x cs) := by exact_mod_cast c84
  have lr : (cs.length:ℝ) = 72 := by exact_mod_cast len
  have mix := eightBands _ floor
  rw [(p5% valley_len)] at mix
  have gapSum := individual_reciprocal_gap p ne
  obtain ⟨l,u,a,b⟩ := (p5% narrow_logs)
  rw [hS,hK] at gapSum
  norm_num only [logGap,Nat.cast_ofNat] at gapSum
  norm_num only [Nat.reducePow,Nat.cast_ofNat] at mix h34 h35 r36 r38 r42 r49 r84
  linarith only [mix,h34,h35,r36,r38,r42,r49,r84,lr,gapSum,l,u,a,b]

/-- **72 circuits from a `2^35` valley floor.** -/
theorem seventy_two_of_valley_floor_35
    (floor : ∀ {u : ℕ} {ds : List Circuit}, CircuitPath u ds u → ds ≠ [] → u ≠ 1 →
      ∀ v∈circuitValleys u ds, 2^35 ≤ v)
    {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (size : cs.length ≤ 72) : x=1 := by
  by_contra nx
  obtain ⟨v,hv,lt⟩ := seventy_two_low_valley p ne size nx
  exact absurd (floor p ne nx v hv) (by omega)

/-- **72 circuits from raw convergence below `2^35`**, a range 7.53 times the kernel floor
`4563410944` of Wave 9A. -/
theorem seventy_two_of_raw_two_pow_35
    (raw : ∀ {z : ℕ}, 0<z → z<2^35 → ∃ t, iter t z=1)
    {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (size : cs.length ≤ 72) : x=1 :=
  seventy_two_of_valley_floor_35
    (fun q nz nx => (p5% Descent.floor_of_hits) q nz nx raw) p ne size

/-- **72 circuits from one determinant.** The whole size-72 problem is the non-vanishing
of `F(w)` modulo the single integer `2^630138897 - 3^397573379`, over valid words of
72 circuits with that exponent pair. -/
theorem seventy_two_of_stubborn_cut
    (stub : ∀ w : List Circuit, ValidWord w → w.length = 72 → circuitOdds w = 397573379 →
      circuitSteps w = 630138897 →
      ¬ cutDen w ∣ Collatz.Wave11.ArchimedeanSignAndPadicBaker.circuitFallSum w)
    {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (size : cs.length ≤ 72) : x=1 := by
  by_contra nx
  obtain ⟨len,hK,hS⟩ := seventy_two_exponents_pinned p ne size nx
  have v : ValidWord cs := dpath_valid (Collatz.Wave12.RedTeam.dpath_one_iff.mpr p)
  exact stub cs v len hK hS
    ((circuit_cycle_iff_cut_dvd v ne (closed_path_sign p ne)).mp ⟨x,p⟩)

/-- **Archimedean quotient floor.** On a nontrivial closed path the exact quotient
`F(w) / (2^S - 3^K) = x + 1` exceeds the kernel raw floor, for every rotation of the word. -/
theorem fallSum_quotient_floor {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (nx : x ≠ 1) :
    4563410945 * cutDen cs ≤ Collatz.Wave11.ArchimedeanSignAndPadicBaker.circuitFallSum cs := by
  have floor := (p5% Descent.floor_of_hits) p ne nx raw_floor_4563410944
  have mem : x∈circuitValleys x cs := by cases cs <;> simp_all [circuitValleys]
  have xlow := floor x mem
  have hlt := closed_path_sign p ne
  have eq := Collatz.Wave11.ArchimedeanSignAndPadicBaker.circuit_cycle_fallSum_eq p
  have cast : ((cutDen cs : ℕ) : ℤ) = (2:ℤ)^circuitSteps cs - 3^circuitOdds cs := by
    unfold cutDen
    rw [Nat.cast_sub hlt.le]
    push_cast
    rfl
  rw [← cast] at eq
  have eqn : cutDen cs * (x+1) = Collatz.Wave11.ArchimedeanSignAndPadicBaker.circuitFallSum cs := by
    exact_mod_cast eq
  rw [← eqn, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

end Chain72

/-! ## Two more pair-ceiling rows: from 225,089,410 to 677,824,848 bits -/

section Rows

local elab "p5% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave5.UnconditionalCircuits
      (`Collatz.Wave5A ++ n.getId.eraseMacroScopes))
local elab "p8% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave8.SixtyPlusCircuits
      (`Collatz.Wave8A ++ n.getId.eraseMacroScopes))

local notation "Open₁₄" => (p5% OpenBudget)

/-- `3^(-k) mod 2^H` by Newton doubling, computed at elaboration time. The kernel never
trusts it: `rowCheck` ends by multiplying the chain back to an inverse of `3`. -/
local elab "inv3% " kk:num hh:num : term => do
  let k := kk.getNat
  let H := hh.getNat
  let full := ((1:Nat) <<< H) - 1
  let a := (3:Nat)^k &&& full
  let mut bits := 1
  let mut x := 1
  for _ in List.range (H.log2+1) do
    bits := min H (2*bits)
    let mask := ((1:Nat) <<< bits) - 1
    let r := ((a &&& mask)*x) &&& mask
    x := (x*(2+(mask+1)-r)) &&& mask
  return Lean.mkNatLit x
local elab "pow3% " kk:num : term => do
  return Lean.mkNatLit ((3:Nat)^kk.getNat)
local elab "mask% " hh:num : term => do
  return Lean.mkNatLit (((1:Nat) <<< hh.getNat) - 1)

/-! ### Row 19: `225089410` bits, stride `28136177`, 7 cells -/
private noncomputable def rowU19 : ℕ := inv3% 196953240 213413940
private noncomputable def rowR19 : ℕ := pow3% 28136177
private noncomputable def rowM19 : ℕ := mask% 213413940
private theorem rowC19 : rowCheck 241548018 241550118 28136177 8 213413940 rowR19 rowM19 rowU19
    [(44594779,44594887,[50, 269, 153, 35, 185]), (72730956,72731684,[204, 106, 223, 265, 298]), (100867133,100867528,[5, 206, 126, 209, 922]), (129003310,129003513,[165, 15, 278, 613, 684]), (157139488,157140236,[91, 72, 318, 351, 372]), (185275668,185276127,[349, 6, 4, 234, 622]), (213411845,213412220,[15, 242, 234, 221, 506])] = true := by decide +kernel
private theorem row19 : PairCeil 225089410 269686294 :=
  rowSound (s:=28136177) (t:=28136176) (n:=8) (e:=16458608) (B':=241548018) (M':=241550118) rfl rfl
    (by decide +kernel) (by decide) (by decide) (rowCheck_sound rowC19)
private theorem step19 {m A : ℕ} (tail : Open₁₄ 382855892 m A) :
    Open₁₄ 225089410 (m+2) (269686293+A) :=
  (p5% prefixPair) (B:=225089410) (M:=269686294) (fun a b l => row19 _ _ _ _ _ a b l)
    ((p8% transferBits) (r:=465) (H:=382855892) (by decide +kernel) (by decide)) (by omega) tail

/-! ### Row 20: `382855892` bits, stride `76571179`, 4 cells -/
private noncomputable def rowU20 : ℕ := inv3% 306284717 351078080
private noncomputable def rowR20 : ℕ := pow3% 76571179
private noncomputable def rowM20 : ℕ := mask% 351078080
private theorem rowC20 : rowCheck 427647160 427649260 76571179 5 351078080 rowR20 rowM20 rowU20
    [(121362445,121363024,[311, 56, 214, 200, 353]), (197933623,197934516,[3, 129, 198, 85, 348]), (274504802,274505425,[179, 178, 58, 254, 361]), (351075982,351076406,[232, 316, 56, 85, 91])] = true := by decide +kernel
private theorem row20 : PairCeil 382855892 504220438 :=
  rowSound (s:=76571179) (t:=76571178) (n:=5) (e:=44791268) (B':=427647160) (M':=427649260) rfl rfl
    (by decide +kernel) (by decide) (by decide) (rowCheck_sound rowC20)
private theorem step20 {m A : ℕ} (tail : Open₁₄ 677824848 m A) :
    Open₁₄ 382855892 (m+2) (504220437+A) :=
  (p5% prefixPair) (B:=382855892) (M:=504220438) (fun a b l => row20 _ _ _ _ _ a b l)
    ((p8% transferBits) (r:=693) (H:=677824848) (by decide +kernel) (by decide)) (by omega) tail

end Rows

/-! ## Conditional ceiling under a `2^71` valley floor: 116 circuits -/

section Ceiling

local elab "p5% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave5.UnconditionalCircuits
      (`Collatz.Wave5A ++ n.getId.eraseMacroScopes))
local elab "p6% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave6.HighCircuitExclusions
      (`Collatz.Wave6.HighCircuitExclusions ++ n.getId.eraseMacroScopes))
local elab "p7% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave7.FiftyPlusCircuits
      (`Collatz.Wave7.FiftyPlusCircuits ++ n.getId.eraseMacroScopes))
local elab "p8% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave8.SixtyPlusCircuits
      (`Collatz.Wave8A ++ n.getId.eraseMacroScopes))
local elab "p9% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave9.SimonsDeWegerAndCoupling
      (`Collatz.Wave9A ++ n.getId.eraseMacroScopes))
local elab "p13% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave13.GlobalCutCouplingAndSignAsymmetry
      (`Collatz.Wave13A ++ n.getId.eraseMacroScopes))

local notation "Open₁₄" => (p5% OpenBudget)

private theorem open84_116 :
    Open₁₄ 84 116 (384768080+(269686293+(504220437+effectiveRiseBudget11 50 677824848))) := by
  intro x y cs p cap len
  exact (p13% to62) (m:=54) (step19 (m:=52) (step20 (m:=50) (fun pp sm sz =>
    open_overlap_rise_budget11 pp sz ((p5% bits_of_cap) sm)))) p cap (by omega)

private theorem open138_116 :
    Open₁₄ 138 116 (384767987+effectiveRiseBudget11 56 225089410) := by
  intro x y cs p cap len
  have h := (p13% from138to24527) ((p13% chainAll) (m:=56) (fun pp sm sz =>
    open_overlap_rise_budget11 pp sz ((p5% bits_of_cap) sm))) p cap (by omega)
  omega

/-- **Conditional ceiling.** If every valley of every nontrivial closed path is at
least `2^71`, then every nonempty closed path with at most 116 maximal circuits
starts at one. Wave 13A's rows gave 114. -/
theorem hundred_sixteen_of_valley_floor_71
    (floor : ∀ {u : ℕ} {ds : List Circuit}, CircuitPath u ds u → ds ≠ [] → u ≠ 1 →
      ∀ v∈circuitValleys u ds, 2^71 ≤ v)
    {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs≠[])
    (size : cs.length≤116) : x=1 := by
  by_contra nx
  have f := floor p ne nx
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by positivity) f).1
  obtain ⟨a,b,c,d⟩ := (p7% growthLogs)
  have high : 385*10^16 < circuitOdds cs := by
    apply linear_gap_cutoff (p:=6724555128221608268) (q:=4242721909926539673) (by decide) hk pos
      ((p7% commonGap) p ne size (by positivity) f)
    · push_cast; linarith only [a,b,c,d]
    · norm_num; linarith only [a,b,c,d]
  have f84 := (p5% floorOfBudget) p size
    (lt_trans (by decide +kernel :
      384768080+(269686293+(504220437+effectiveRiseBudget11 50 677824848)) < 385*10^16) high)
    (fun q l n => open84_116 q l n)
  have big : 29*10^21 < circuitOdds cs := by
    apply linear_gap_cutoff (p:=12261796429850908150604) (q:=7736332199829210068325)
      (by decide) hk pos ((p7% commonGap) p ne size (by positivity) f84)
    · push_cast; linarith only [a,b,c,d]
    · norm_num; linarith only [a,b,c,d]
  have f138 := (p5% floorOfBudget) p size
    (lt_trans (by decide +kernel :
      384767987+effectiveRiseBudget11 56 225089410 < 29*10^21) big)
    (fun q l n => open138_116 q l n)
  have huge : 10^39 < circuitOdds cs := by
    apply linear_gap_cutoff (p:=2156746803310104260960438025216078994304)
      (q:=1360755729128472664464206788894048264735)
      (by decide) hk pos ((p7% commonGap) p ne size (by positivity) f138)
    · push_cast; linarith only [a,b,c,d]
    · norm_num; linarith only [a,b,c,d]
  have upper := ((t8_rotation_ceilings p ne).2.1 (size.trans (by decide))).2
  omega

/-- The same ceiling from raw convergence of every positive start below `2^71`. -/
theorem hundred_sixteen_of_raw_two_pow_71
    (raw : ∀ {z : ℕ}, 0<z → z<2^71 → ∃ t, iter t z=1)
    {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (size : cs.length ≤ 116) : x=1 :=
  hundred_sixteen_of_valley_floor_71
    (fun q nz nx => (p5% Descent.floor_of_hits) q nz nx raw) p ne size

end Ceiling

#print axioms ones_succ
#print axioms odds_append
#print axioms steps_append
#print axioms odds_ones
#print axioms steps_ones
#print axioms fallSum_ones
#print axioms fallSum_trivial_block
#print axioms ones_path
#print axioms not_dvd_of_between
#print axioms fallSum_singleton
#print axioms odds_singleton
#print axioms steps_singleton
#print axioms almostConstant_defect
#print axioms almostConstant_between
#print axioms almostConstant_not_dvd
#print axioms circuitPath_split
#print axioms circuitPath_singleton
#print axioms closed_path_sign
#print axioms almostConstant_no_cycle
#print axioms word_cycle_at_cutDen
#print axioms odds_wordPow
#print axioms steps_wordPow
#print axioms fallSum_wordPow
#print axioms geomSum_identity
#print axioms geomSum_pos
#print axioms periodic_word_no_cycle
#print axioms no_cycle_of_fallSum_lt_four
#print axioms single_perturbation_no_cycle
#print axioms dcircuit_three_log_window
#print axioms circuit_three_log_window
#print axioms baker3Log_dcircuit
#print axioms baker3Log_circuit
#print axioms powerLog3_circuit
#print axioms tradeoff_two_circuit_bound
#print axioms tradeoff_sharp
#print axioms tradeoff_factor_lt_T13
#print axioms tradeoff_factor_ge_T13
#print axioms logb_two_three_window
#print axioms Hb_nonneg
#print axioms rise_le_height
#print axioms height_step
#print axioms powerLog3_two_circuit_height
#print axioms baker3Log_two_circuit_height
#print axioms matveev_shape_no_gain
#print axioms exponent_pair_classification
#print axioms seventy_two_exponents_pinned
#print axioms seventy_two_valley_profile
#print axioms seventy_two_low_valley
#print axioms seventy_two_of_valley_floor_35
#print axioms seventy_two_of_raw_two_pow_35
#print axioms seventy_two_of_stubborn_cut
#print axioms fallSum_quotient_floor
#print axioms hundred_sixteen_of_valley_floor_71
#print axioms hundred_sixteen_of_raw_two_pow_71

end Collatz.Wave14A
