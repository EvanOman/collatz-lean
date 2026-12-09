import Collatz.Wave12.Wave12RedTeam

/-!
# Wave 13A: coupled cyclic cuts of `3n+d`, and 71 maximal circuits

## Pillar 1 — the coupled multi-cut system

* `dfits_rise_locking`, `dfits_fall_locking`, `dpair_interface`, `dpair_cross_locking`:
  exact 2-adic locking of one circuit of `3n+d` and of a consecutive pair. The valley
  between two circuits is the exact quotient of the first and satisfies the input
  congruence of the second: `3^k a + d (2^l - 1) = 2^(l+k') a'`.
* `coupled_two_circuit`, `coupled_three_circuit`: the cyclic systems for two and three
  circuits with their eliminations by the determinant `2^S - 3^K`.
* `fallSum_append`, `fallSum_rotate`, `all_cuts_identity`: the numerator at every cyclic
  cut. Rotating the cut multiplies it by `3^k / 2^(k+l)` modulo `2^S - 3^K`.
* `dpath_cycle_iff_cut_dvd`, `circuit_cycle_iff_cut_dvd`, `cut_dvd_rotate`,
  `reduced_denominator_dvd`: for odd `d`, a cycle of `3n+d` with signature `w` exists if
  and only if `2^S - 3^K` divides `d · F(w)`. Every cut carries the same congruence.
* `signature_23_iff`, `signature_251_iff`, `signature_341_iff`, `signature_283_iff`,
  `signature_187_iff`, `countermodel_signatures_blocked`, `order_matters`,
  `negative_signature_blocked`: the Wave 12D countermodel signatures need `5 ∣ d` or
  `13 ∣ d`; swapping two circuits of the 187-cycle changes the requirement to
  `1015513 ∣ d` with every scalar invariant unchanged.
* `two_circuit_census`, `two_circuit_coupled_sieve`, `three_circuit_coupled_sieve`:
  kernel-checked boxes of two- and three-circuit signatures.
* `window_valley_bound`, `closesWindow_excludes`, `closesWindow_family`,
  `no_cycle_in_square_window`: with all valleys in `[N, 2^T)` the odd-step count is at
  most `m T`, so T11's exponent eleven gives `N < m (m T)^11`.

## Pillar 2 — 71 maximal circuits

* `cellTest`, `cellTest_sound`, `rowCheck`, `rowCheck_sound`, `rowSound`: a pair-ceiling
  cell whose inverse of `3^k` is carried down a chain by multiplication with `3^s`, and
  whose window test is five shift-and steps on the bits a first fall can reach.
* Nineteen rows from 24,527 to 131,058,947 bits (1,655 cells), then
  `seventy_circuit_exclusion`, `seventy_one_circuit_exclusion`,
  `seventy_one_of_floor_4563410944`: every nonempty positive closed path with at most 71
  maximal circuits starts at one. The raw input is Wave 9A's `raw_floor_4563410944`.
* `hundred_fourteen_of_valley_floor_71`, `hundred_fourteen_of_raw_two_pow_71`: the
  conditional ceiling under a `2^71` valley floor, 114 circuits.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave13A

open Collatz.Theory Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
open Collatz.Wave5A Collatz.Wave6.HighCircuitExclusions Collatz.Wave7.FiftyPlusCircuits
open Collatz.Wave8A Collatz.Wave9A Collatz.Wave12A

/-! ## Pillar 1: the coupled multi-cut system of `3n+d` -/

section CoupledCuts

open Collatz.Wave12.RedTeam Collatz.Wave11.ArchimedeanSignAndPadicBaker

/-! ### Valuation locking of one circuit and of a consecutive pair -/

/-- The cofactor of a circuit of `3n+d` is odd when `d` is odd. -/
theorem dfits_cofactor_odd {d : ℕ} {c : Circuit} {y a : ℕ} (hd : d % 2 = 1)
    (hl : 0 < c.fall) (hy : 2^c.fall * y + d = 3^c.rise * a) : a % 2 = 1 := by
  obtain ⟨l, hl'⟩ : ∃ l, c.fall = l+1 := ⟨c.fall-1, by omega⟩
  have h3 : 3^c.rise % 2 = 1 := by
    rw [Nat.pow_mod]; simp
  have hm := congrArg (· % 2) hy
  simp only [hl', pow_succ, Nat.add_mod, Nat.mul_mod, Nat.mod_self, mul_zero, Nat.zero_mod,
    Nat.mod_mod, hd, h3, one_mul] at hm
  omega

/-- **2-adic rise locking.** `2^rise` divides `x + d` exactly. -/
theorem dfits_rise_locking {d : ℕ} {c : Circuit} {x y : ℕ} (hd : d % 2 = 1)
    (h : DFits d c x y) : 2^c.rise ∣ x + d ∧ ¬ 2^(c.rise+1) ∣ x + d := by
  obtain ⟨a, _, hl, hx, hy, _⟩ := h
  have ao := dfits_cofactor_odd hd hl hy
  refine ⟨⟨a, hx⟩, ?_⟩
  rw [hx, pow_succ]
  intro hdiv
  have := Nat.dvd_of_mul_dvd_mul_left (by positivity) hdiv
  omega

/-- The affine valley transition in the naturals:
`2^(k+l) y = 3^k x + d (3^k - 2^k)`. -/
theorem dfits_affine_nat {d : ℕ} {c : Circuit} {x y : ℕ} (h : DFits d c x y) :
    2^(c.rise+c.fall) * y = 3^c.rise * x + d * (3^c.rise - 2^c.rise) := by
  obtain ⟨a, _, _, hx, hy, _⟩ := h
  have hs := Nat.pow_le_pow_left (by decide : 2 ≤ 3) c.rise
  have he : 2^c.rise * (2^c.fall * y + d) = 3^c.rise * (x + d) := by rw [hy, hx]; ring
  rw [pow_add, Nat.mul_sub]
  have h2 : d * 2^c.rise ≤ d * 3^c.rise := Nat.mul_le_mul_left d hs
  have he' : 2^c.rise * 2^c.fall * y + d * 2^c.rise = 3^c.rise * x + d * 3^c.rise := by
    linarith [he]
  omega

/-- **2-adic fall locking.** The exact quotient of `3^k x + d (3^k - 2^k)` by `2^k` is
divisible by `2^fall` exactly. -/
theorem dfits_fall_locking {d : ℕ} {c : Circuit} {x y : ℕ} (h : DFits d c x y) :
    2^c.rise ∣ 3^c.rise * x + d * (3^c.rise - 2^c.rise) ∧
    2^c.fall ∣ (3^c.rise * x + d * (3^c.rise - 2^c.rise)) / 2^c.rise ∧
    ¬ 2^(c.fall+1) ∣ (3^c.rise * x + d * (3^c.rise - 2^c.rise)) / 2^c.rise := by
  have aff := dfits_affine_nat h
  obtain ⟨a, _, _, _, _, yo⟩ := h
  have q : (3^c.rise * x + d * (3^c.rise - 2^c.rise)) / 2^c.rise = 2^c.fall * y := by
    rw [← aff, pow_add, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
  refine ⟨⟨2^c.fall * y, by rw [← aff, pow_add, Nat.mul_assoc]⟩, by rw [q]; exact ⟨y, rfl⟩, ?_⟩
  rw [q, pow_succ]
  intro hdiv
  have := Nat.dvd_of_mul_dvd_mul_left (by positivity) hdiv
  omega

/-- **Cross-circuit locking.** The valley between two consecutive circuits is fixed by the
output of the first and must satisfy the input congruence of the second: the cofactors
obey `3^k a + d (2^l - 1) = 2^(l + k') a'`. -/
theorem dpair_interface {d : ℕ} {a b : Circuit} {x y z : ℕ}
    (f : DFits d a x y) (g : DFits d b y z) :
    ∃ a₀ a₁ : ℕ, x + d = 2^a.rise * a₀ ∧ y + d = 2^b.rise * a₁ ∧
      3^a.rise * a₀ + d * (2^a.fall - 1) = 2^(a.fall + b.rise) * a₁ := by
  obtain ⟨a₀, _, _, hx, hy, _⟩ := f
  obtain ⟨a₁, _, _, hy', _, _⟩ := g
  refine ⟨a₀, a₁, hx, hy', ?_⟩
  have one : 1 ≤ 2^a.fall := Nat.one_le_two_pow
  rw [pow_add, Nat.mul_assoc, ← hy', ← hy, Nat.mul_add, Nat.mul_sub, Nat.mul_one]
  have : d ≤ d * 2^a.fall := Nat.le_mul_of_pos_right _ (by positivity)
  have e : 2^a.fall * d = d * 2^a.fall := Nat.mul_comm _ _
  omega

/-- The combined input-output lock on the first valley of a consecutive pair. -/
theorem dpair_cross_locking {d : ℕ} {a b : Circuit} {x y z : ℕ}
    (f : DFits d a x y) (g : DFits d b y z) :
    2^(a.rise + a.fall + b.rise) ∣
      3^a.rise * x + d * (3^a.rise - 2^a.rise) + d * 2^(a.rise + a.fall) := by
  have aff := dfits_affine_nat f
  obtain ⟨a₁, _, _, hy', _, _⟩ := g
  refine ⟨a₁, ?_⟩
  rw [← aff, pow_add (2:ℕ) (a.rise+a.fall) b.rise, Nat.mul_assoc, ← hy']
  ring

/-! ### The coupled two- and three-circuit systems and their cyclic determinants -/

/-- **Coupled two-circuit system of `3n+d`.** Both interface equations, and the two
eliminations by the cyclic determinant `2^S - 3^K`. -/
theorem coupled_two_circuit {d : ℕ} {a b : Circuit} {x y : ℕ}
    (f : DFits d a x y) (g : DFits d b y x) :
    ∃ a₀ a₁ : ℕ, x + d = 2^a.rise * a₀ ∧ y + d = 2^b.rise * a₁ ∧
      3^a.rise * a₀ + d * (2^a.fall - 1) = 2^(a.fall + b.rise) * a₁ ∧
      3^b.rise * a₁ + d * (2^b.fall - 1) = 2^(b.fall + a.rise) * a₀ ∧
      ((2:ℤ)^(a.rise + a.fall + b.rise + b.fall) - 3^(a.rise + b.rise)) * a₀ =
        d * (2^(a.fall + b.rise) * (2^b.fall - 1) + 3^b.rise * (2^a.fall - 1)) ∧
      ((2:ℤ)^(a.rise + a.fall + b.rise + b.fall) - 3^(a.rise + b.rise)) * a₁ =
        d * (2^(b.fall + a.rise) * (2^a.fall - 1) + 3^a.rise * (2^b.fall - 1)) := by
  obtain ⟨a₀, a₁, hx, hy, i₀⟩ := dpair_interface f g
  obtain ⟨a₁', a₀', hy', hx', i₁⟩ := dpair_interface g f
  obtain rfl : a₁ = a₁' := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^b.rise) (hy.symm.trans hy')
  obtain rfl : a₀ = a₀' := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^a.rise) (hx.symm.trans hx')
  refine ⟨a₀, a₁, hx, hy, i₀, i₁, ?_, ?_⟩
  · have z₀ : (3:ℤ)^a.rise * a₀ + d * (2^a.fall - 1) = 2^(a.fall + b.rise) * a₁ := by
      have := congrArg (Nat.cast (R := ℤ)) i₀
      push_cast [Nat.cast_sub (Nat.one_le_two_pow (n := a.fall))] at this
      exact this
    have z₁ : (3:ℤ)^b.rise * a₁ + d * (2^b.fall - 1) = 2^(b.fall + a.rise) * a₀ := by
      have := congrArg (Nat.cast (R := ℤ)) i₁
      push_cast [Nat.cast_sub (Nat.one_le_two_pow (n := b.fall))] at this
      exact this
    simp only [pow_add] at z₀ z₁ ⊢
    linear_combination (-(2:ℤ)^a.fall * 2^b.rise) * z₁ - (3:ℤ)^b.rise * z₀
  · have z₀ : (3:ℤ)^a.rise * a₀ + d * (2^a.fall - 1) = 2^(a.fall + b.rise) * a₁ := by
      have := congrArg (Nat.cast (R := ℤ)) i₀
      push_cast [Nat.cast_sub (Nat.one_le_two_pow (n := a.fall))] at this
      exact this
    have z₁ : (3:ℤ)^b.rise * a₁ + d * (2^b.fall - 1) = 2^(b.fall + a.rise) * a₀ := by
      have := congrArg (Nat.cast (R := ℤ)) i₁
      push_cast [Nat.cast_sub (Nat.one_le_two_pow (n := b.fall))] at this
      exact this
    simp only [pow_add] at z₀ z₁ ⊢
    linear_combination (-(2:ℤ)^b.fall * 2^a.rise) * z₀ - (3:ℤ)^a.rise * z₁

/-- **Coupled three-circuit system of `3n+d`**, eliminated by the cyclic determinant. -/
theorem coupled_three_circuit {d : ℕ} {a b c : Circuit} {x y z : ℕ}
    (f : DFits d a x y) (g : DFits d b y z) (h : DFits d c z x) :
    ∃ a₀ a₁ a₂ : ℕ, x + d = 2^a.rise * a₀ ∧ y + d = 2^b.rise * a₁ ∧ z + d = 2^c.rise * a₂ ∧
      3^a.rise * a₀ + d * (2^a.fall - 1) = 2^(a.fall + b.rise) * a₁ ∧
      3^b.rise * a₁ + d * (2^b.fall - 1) = 2^(b.fall + c.rise) * a₂ ∧
      3^c.rise * a₂ + d * (2^c.fall - 1) = 2^(c.fall + a.rise) * a₀ ∧
      ((2:ℤ)^(a.rise + a.fall + b.rise + b.fall + c.rise + c.fall) -
          3^(a.rise + b.rise + c.rise)) * a₀ =
        d * (2^(a.fall + b.rise) * 2^(b.fall + c.rise) * (2^c.fall - 1) +
          3^c.rise * 2^(a.fall + b.rise) * (2^b.fall - 1) +
          3^b.rise * 3^c.rise * (2^a.fall - 1)) := by
  obtain ⟨a₀, a₁, hx, hy, i₀⟩ := dpair_interface f g
  obtain ⟨a₁', a₂, hy', hz, i₁⟩ := dpair_interface g h
  obtain ⟨a₂', a₀', hz', hx', i₂⟩ := dpair_interface h f
  obtain rfl : a₁ = a₁' := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^b.rise) (hy.symm.trans hy')
  obtain rfl : a₂ = a₂' := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^c.rise) (hz.symm.trans hz')
  obtain rfl : a₀ = a₀' := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^a.rise) (hx.symm.trans hx')
  refine ⟨a₀, a₁, a₂, hx, hy, hz, i₀, i₁, i₂, ?_⟩
  have z₀ : (3:ℤ)^a.rise * a₀ + d * (2^a.fall - 1) = 2^(a.fall + b.rise) * a₁ := by
    have := congrArg (Nat.cast (R := ℤ)) i₀
    push_cast [Nat.cast_sub (Nat.one_le_two_pow (n := a.fall))] at this
    exact this
  have z₁ : (3:ℤ)^b.rise * a₁ + d * (2^b.fall - 1) = 2^(b.fall + c.rise) * a₂ := by
    have := congrArg (Nat.cast (R := ℤ)) i₁
    push_cast [Nat.cast_sub (Nat.one_le_two_pow (n := b.fall))] at this
    exact this
  have z₂ : (3:ℤ)^c.rise * a₂ + d * (2^c.fall - 1) = 2^(c.fall + a.rise) * a₀ := by
    have := congrArg (Nat.cast (R := ℤ)) i₂
    push_cast [Nat.cast_sub (Nat.one_le_two_pow (n := c.fall))] at this
    exact this
  simp only [pow_add] at z₀ z₁ z₂ ⊢
  linear_combination (-(2:ℤ)^a.fall * 2^b.rise * 2^b.fall * 2^c.rise) * z₂ -
    (3:ℤ)^c.rise * 2^a.fall * 2^b.rise * z₁ - (3:ℤ)^b.rise * 3^c.rise * z₀

end CoupledCuts

/-! ### Every cyclic cut at once: one congruence -/

section GlobalCuts

open Collatz.Wave12.RedTeam Collatz.Wave11.ArchimedeanSignAndPadicBaker

/-- A word of circuits with positive rises and falls. -/
def ValidWord (cs : List Circuit) : Prop := ∀ c ∈ cs, 0 < c.rise ∧ 0 < c.fall

/-- The cyclic determinant `2^S - 3^K` of a word. It depends on `(K, S)` only. -/
def cutDen (cs : List Circuit) : ℕ := 2^circuitSteps cs - 3^circuitOdds cs

theorem circuitOdds_rotate (a b : List Circuit) :
    circuitOdds (b ++ a) = circuitOdds (a ++ b) := by simp [circuitOdds, Nat.add_comm]

theorem circuitSteps_rotate (a b : List Circuit) :
    circuitSteps (b ++ a) = circuitSteps (a ++ b) := by simp [circuitSteps, Nat.add_comm]

/-- The cyclic determinant is the same at every cut. -/
theorem cutDen_rotate (a b : List Circuit) : cutDen (b ++ a) = cutDen (a ++ b) := by
  unfold cutDen; rw [circuitOdds_rotate, circuitSteps_rotate]

/-- The fall-sum (cofactor numerator) of a concatenation. -/
theorem fallSum_append (a b : List Circuit) :
    circuitFallSum (a ++ b) =
      3^circuitOdds b * circuitFallSum a + 2^circuitSteps a * circuitFallSum b := by
  induction a with
  | nil => simp [circuitFallSum, circuitSteps]
  | cons c a ih =>
    have ho : circuitOdds (a ++ b) = circuitOdds a + circuitOdds b := by simp [circuitOdds]
    have hs : circuitSteps (c :: a) = (c.rise + c.fall) + circuitSteps a := rfl
    simp only [List.cons_append, circuitFallSum, ih, ho, hs, pow_add]
    ring

/-- **Rotation identity of the cut numerators.** Moving the first circuit to the end
multiplies the numerator by `3^k / 2^(k+l)` up to a multiple of `2^S - 3^K`. -/
theorem fallSum_rotate (c : Circuit) (cs : List Circuit) :
    2^(c.rise+c.fall) * circuitFallSum (cs ++ [c]) +
        3^circuitOdds (c :: cs) * (2^c.rise * (2^c.fall - 1)) =
      3^c.rise * circuitFallSum (c :: cs) +
        2^circuitSteps (c :: cs) * (2^c.rise * (2^c.fall - 1)) := by
  have h1 : circuitFallSum [c] = 2^c.rise * (2^c.fall - 1) := by
    simp [circuitFallSum, circuitOdds]
  have h2 : circuitOdds [c] = c.rise := by simp [circuitOdds]
  have ho : circuitOdds (c :: cs) = c.rise + circuitOdds cs := by simp [circuitOdds]
  have hs : circuitSteps (c :: cs) = (c.rise + c.fall) + circuitSteps cs := rfl
  rw [fallSum_append, h1, h2, ho, hs]
  simp only [circuitFallSum, pow_add]
  ring

theorem dpath_valid {d x y : ℕ} {cs : List Circuit} (p : DPath d x cs y) : ValidWord cs := by
  induction p with
  | nil => intro c hc; simp at hc
  | cons f _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | h
    · exact ⟨f.choose_spec.1, f.choose_spec.2.1⟩
    · exact ih c h

theorem dpath_split {d : ℕ} : ∀ (a : List Circuit) {b : List Circuit} {x z : ℕ},
    DPath d x (a ++ b) z → ∃ y, DPath d x a y ∧ DPath d y b z
  | [], _, x, _, p => ⟨x, .nil x, p⟩
  | c :: a, _, _, _, p => by
    cases p with
    | cons f tail =>
      obtain ⟨y, pa, pb⟩ := dpath_split a tail
      exact ⟨y, .cons f pa, pb⟩

theorem dpath_join {d x y z : ℕ} {a b : List Circuit} (pa : DPath d x a y)
    (pb : DPath d y b z) : DPath d x (a ++ b) z := by
  induction pa with
  | nil => exact pb
  | cons f _ ih => exact .cons f (ih pb)

/-- A closed path can be cut at any valley. -/
theorem dpath_rotate {d x : ℕ} {a b : List Circuit} (p : DPath d x (a ++ b) x) :
    ∃ y, DPath d x a y ∧ DPath d y (b ++ a) y := by
  obtain ⟨y, pa, pb⟩ := dpath_split a p
  exact ⟨y, pa, dpath_join pb pa⟩

private theorem cutDen_cast {cs : List Circuit} (hlt : 3^circuitOdds cs < 2^circuitSteps cs) :
    (cutDen cs : ℤ) = 2^circuitSteps cs - 3^circuitOdds cs := by
  unfold cutDen; push_cast [Nat.cast_sub hlt.le]; ring

/-- The valley transition is a function of the start. -/
theorem dfits_unique {d : ℕ} {c : Circuit} {x y y' : ℕ} (f : DFits d c x y)
    (f' : DFits d c x y') : y = y' := by
  obtain ⟨a₁, _, _, hx, h1, _⟩ := f
  obtain ⟨a₂, _, _, hx', h2, _⟩ := f'
  obtain rfl : a₁ = a₂ := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^c.rise) (hx.symm.trans hx')
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^c.fall)
    (Nat.add_right_cancel (h1.trans h2.symm))

theorem dpath_unique {d x y y' : ℕ} {cs : List Circuit} (p : DPath d x cs y)
    (p' : DPath d x cs y') : y = y' := by
  induction p generalizing y' with
  | nil => cases p'; rfl
  | cons f _ ih =>
    cases p' with
    | cons f' tail' =>
      obtain rfl := dfits_unique f f'
      exact ih tail'

/-- **Global multi-cut identity.** In a closed path of `3n+d`, every valley `y` satisfies
`(2^S - 3^K)(y + d) = d F(σ w)` for the rotation `σ w` of the word that starts at `y`,
with the same determinant at every cut. -/
theorem all_cuts_identity {d x y : ℕ} {a b : List Circuit} (p : DPath d x (a ++ b) x)
    (pa : DPath d x a y) (hd : 0 < d) (ne : a ++ b ≠ []) :
    cutDen (a ++ b) * (y + d) = d * circuitFallSum (b ++ a) := by
  obtain ⟨y', pa', pr⟩ := dpath_rotate p
  obtain rfl := dpath_unique pa pa'
  have ne' : b ++ a ≠ [] := by simpa [and_comm] using ne
  have hlt := dpath_sign hd pr ne'
  have id := dpath_cycle_identity pr
  rw [← cutDen_cast hlt, cutDen_rotate] at id
  exact_mod_cast id


private theorem cutDen_add {cs : List Circuit} (hlt : 3^circuitOdds cs < 2^circuitSteps cs) :
    cutDen cs + 3^circuitOdds cs = 2^circuitSteps cs := by
  unfold cutDen; omega

/-- The determinant of a valid nonempty word is odd. -/
theorem cutDen_odd {cs : List Circuit} (v : ValidWord cs) (ne : cs ≠ [])
    (hlt : 3^circuitOdds cs < 2^circuitSteps cs) : cutDen cs % 2 = 1 := by
  obtain ⟨c, rest, rfl⟩ := List.exists_cons_of_ne_nil ne
  have hs : circuitSteps (c :: rest) = (c.rise + c.fall) + circuitSteps rest := rfl
  have hc := v c (by simp)
  have h2 : 2^circuitSteps (c :: rest) % 2 = 0 := by
    obtain ⟨n, hn⟩ : ∃ n, circuitSteps (c :: rest) = n+1 := ⟨c.rise + c.fall + circuitSteps rest - 1, by omega⟩
    rw [hn, pow_succ]; simp
  have h3 : 3^circuitOdds (c :: rest) % 2 = 1 := by rw [Nat.pow_mod]; simp
  have := cutDen_add hlt
  omega

/-- The numerator of a valid nonempty word is even: its first rise divides it. -/
theorem fallSum_even {cs : List Circuit} (v : ValidWord cs) (ne : cs ≠ []) :
    2 ∣ circuitFallSum cs := by
  obtain ⟨c, rest, rfl⟩ := List.exists_cons_of_ne_nil ne
  obtain ⟨k, hk⟩ : ∃ k, c.rise = k+1 := ⟨c.rise-1, by have := (v c (by simp)).1; omega⟩
  simp only [circuitFallSum, hk, pow_succ, pow_add]
  exact ⟨3^circuitOdds rest * 2^k * (2^c.fall - 1) + 2^k * 2^c.fall * circuitFallSum rest, by ring⟩

/-- The numerator is at least the determinant. -/
theorem cutDen_le_fallSum {cs : List Circuit} (hlt : 3^circuitOdds cs < 2^circuitSteps cs) :
    cutDen cs ≤ circuitFallSum cs := by
  have h := circuitOffset_add_denom_eq_fallSum cs
  rw [← cutDen_cast hlt] at h
  have : (0:ℤ) ≤ (circuitOffset cs : ℤ) := by positivity
  have : (cutDen cs : ℤ) ≤ (circuitFallSum cs : ℤ) := by linarith
  exact_mod_cast this

private theorem coprime_two_pow_of_odd {D : ℕ} (h : D % 2 = 1) (n : ℕ) : Nat.Coprime (2^n) D :=
  Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))

/-- Divisibility of the cut numerator passes to the next cut. -/
theorem cut_dvd_step {d : ℕ} {c : Circuit} {cs : List Circuit}
    (hlt : 3^circuitOdds (c :: cs) < 2^circuitSteps (c :: cs))
    (Dodd : cutDen (c :: cs) % 2 = 1)
    (h : cutDen (c :: cs) ∣ d * circuitFallSum (c :: cs)) :
    cutDen (c :: cs) ∣ d * circuitFallSum (cs ++ [c]) := by
  have rot := fallSum_rotate c cs
  have hD := cutDen_add hlt
  have e : 2^(c.rise+c.fall) * (d * circuitFallSum (cs ++ [c])) =
      3^c.rise * (d * circuitFallSum (c :: cs)) +
        cutDen (c :: cs) * (d * (2^c.rise * (2^c.fall - 1))) := by
    have : d * (2^(c.rise+c.fall) * circuitFallSum (cs ++ [c]) +
        3^circuitOdds (c :: cs) * (2^c.rise * (2^c.fall - 1))) =
      d * (3^c.rise * circuitFallSum (c :: cs) +
        (cutDen (c :: cs) + 3^circuitOdds (c :: cs)) * (2^c.rise * (2^c.fall - 1))) := by
      rw [rot, hD]
    linarith [this]
  have hdvd : cutDen (c :: cs) ∣ 2^(c.rise+c.fall) * (d * circuitFallSum (cs ++ [c])) := by
    rw [e]; exact Dvd.dvd.add (Dvd.dvd.mul_left h _) (Dvd.intro _ rfl)
  exact (coprime_two_pow_of_odd Dodd _).symm.dvd_of_dvd_mul_left hdvd

/-- One step of the construction: two consecutive cut quotients are joined by a circuit. -/
theorem dfits_of_cut {d : ℕ} {c : Circuit} {cs : List Circuit} {V V' : ℕ} (hd : d % 2 = 1)
    (hk : 0 < c.rise) (hl : 0 < c.fall)
    (hlt : 3^circuitOdds (c :: cs) < 2^circuitSteps (c :: cs))
    (Dodd : cutDen (c :: cs) % 2 = 1)
    (hV : cutDen (c :: cs) * V = d * circuitFallSum (c :: cs))
    (hV' : cutDen (c :: cs) * V' = d * circuitFallSum (cs ++ [c]))
    (ev : V' % 2 = 0) (Vd : d ≤ V) (Vd' : d ≤ V') : DFits d c (V - d) (V' - d) := by
  have rot := fallSum_rotate c cs
  have hD := cutDen_add hlt
  have Dpos : 0 < cutDen (c :: cs) := by omega
  -- the first rise divides the quotient
  have hF : circuitFallSum (c :: cs) =
      2^c.rise * (3^circuitOdds cs * (2^c.fall - 1) + 2^c.fall * circuitFallSum cs) := by
    simp only [circuitFallSum, pow_add]; ring
  have h2 : 2^c.rise ∣ V * cutDen (c :: cs) := by
    rw [Nat.mul_comm, hV, hF]
    exact ⟨d * (3^circuitOdds cs * (2^c.fall - 1) + 2^c.fall * circuitFallSum cs), by ring⟩
  obtain ⟨a, ha⟩ := (coprime_two_pow_of_odd Dodd c.rise).dvd_of_dvd_mul_right h2
  refine ⟨a, hk, hl, by omega, ?_, by omega⟩
  have one : (1:ℤ) ≤ 2^c.fall := by exact_mod_cast Nat.one_le_two_pow
  have rotz : (2:ℤ)^(c.rise+c.fall) * circuitFallSum (cs ++ [c]) +
        3^circuitOdds (c :: cs) * (2^c.rise * (2^c.fall - 1)) =
      3^c.rise * circuitFallSum (c :: cs) +
        2^circuitSteps (c :: cs) * (2^c.rise * (2^c.fall - 1)) := by
    have := congrArg (Nat.cast (R := ℤ)) rot
    push_cast [Nat.cast_sub (Nat.one_le_two_pow (n := c.fall))] at this
    exact this
  have hDz : (cutDen (c :: cs) : ℤ) + 3^circuitOdds (c :: cs) = 2^circuitSteps (c :: cs) := by
    exact_mod_cast hD
  have hVz : (cutDen (c :: cs) : ℤ) * V = d * circuitFallSum (c :: cs) := by exact_mod_cast hV
  have hVz' : (cutDen (c :: cs) : ℤ) * V' = d * circuitFallSum (cs ++ [c]) := by exact_mod_cast hV'
  have haz : (V:ℤ) = 2^c.rise * a := by exact_mod_cast ha
  have key : (cutDen (c :: cs) : ℤ) * (2^c.rise * ((2:ℤ)^c.fall * V' - 3^c.rise * a -
      d * (2^c.fall - 1))) = 0 := by
    rw [pow_add] at rotz
    linear_combination (2:ℤ)^c.rise * 2^c.fall * hVz' - (3:ℤ)^c.rise * hVz + (d:ℤ) * rotz
      - (d:ℤ) * (2^c.rise * (2^c.fall - 1)) * hDz + (3:ℤ)^c.rise * (cutDen (c :: cs) : ℤ) * haz
  have Dz : (cutDen (c :: cs) : ℤ) ≠ 0 := by exact_mod_cast Dpos.ne'
  have p2 : (2:ℤ)^c.rise ≠ 0 := by positivity
  have inner : (2:ℤ)^c.fall * V' - 3^c.rise * a - d * (2^c.fall - 1) = 0 := by
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h Dz
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h p2
      · exact h
  have goalz : (2:ℤ)^c.fall * ((V':ℤ) - d) + d = 3^c.rise * a := by linear_combination inner
  have : ((2^c.fall * (V' - d) + d : ℕ) : ℤ) = ((3^c.rise * a : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub Vd']; exact goalz
  exact_mod_cast this

private theorem dpath_of_cut_dvd_aux {d : ℕ} (hd : d % 2 = 1) :
    ∀ (b a : List Circuit), ValidWord (a ++ b) → a ++ b ≠ [] →
      3^circuitOdds (a ++ b) < 2^circuitSteps (a ++ b) →
      cutDen (a ++ b) ∣ d * circuitFallSum (b ++ a) →
      DPath d (d * circuitFallSum (b ++ a) / cutDen (a ++ b) - d) b
        (d * circuitFallSum (a ++ b) / cutDen (a ++ b) - d) := by
  intro b
  induction b with
  | nil =>
    intro a _ _ _ _
    simpa using DPath.nil (d := d) _
  | cons c b ih =>
    intro a v ne hlt hdvd
    have Dodd := cutDen_odd v ne hlt
    have e1 : (a ++ [c]) ++ b = a ++ c :: b := by simp
    have e2 : b ++ (a ++ [c]) = (b ++ a) ++ [c] := by simp
    have eD : cutDen (c :: (b ++ a)) = cutDen (a ++ c :: b) := cutDen_rotate a (c :: b)
    have hlt1 : 3^circuitOdds (c :: (b ++ a)) < 2^circuitSteps (c :: (b ++ a)) := by
      have h1 := circuitOdds_rotate a (c :: b)
      have h2 := circuitSteps_rotate a (c :: b)
      simp only [List.cons_append] at h1 h2
      rw [h1, h2]; exact hlt
    have hdvd1 : cutDen (c :: (b ++ a)) ∣ d * circuitFallSum (c :: (b ++ a)) := by
      rw [eD]; exact hdvd
    have hdvd2 := cut_dvd_step hlt1 (by rw [eD]; exact Dodd) hdvd1
    rw [eD] at hdvd2
    have hc := v c (by simp)
    have Dpos : 0 < cutDen (a ++ c :: b) := by have := cutDen_add hlt; omega
    -- validity and evenness at the next cut
    have v2 : ValidWord ((b ++ a) ++ [c]) := by
      intro c' hc'
      apply v c'
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc' ⊢
      tauto
    have even2 := fallSum_even v2 (by simp)
    have hV := Nat.mul_div_cancel' hdvd
    have hV' := Nat.mul_div_cancel' hdvd2
    have le1 : d ≤ d * circuitFallSum (c :: b ++ a) / cutDen (a ++ c :: b) := by
      have h1 := cutDen_le_fallSum hlt1
      rw [eD] at h1
      have : cutDen (a ++ c :: b) * d ≤ cutDen (a ++ c :: b) *
          (d * circuitFallSum (c :: b ++ a) / cutDen (a ++ c :: b)) := by
        rw [hV, Nat.mul_comm]; exact Nat.mul_le_mul_left d h1
      exact Nat.le_of_mul_le_mul_left this Dpos
    have hlt2 : 3^circuitOdds ((b ++ a) ++ [c]) < 2^circuitSteps ((b ++ a) ++ [c]) := by
      rw [circuitOdds_rotate [c] (b ++ a), circuitSteps_rotate [c] (b ++ a)]; exact hlt1
    have eD2 : cutDen ((b ++ a) ++ [c]) = cutDen (a ++ c :: b) := by
      rw [cutDen_rotate [c] (b ++ a)]; exact eD
    have le2 : d ≤ d * circuitFallSum ((b ++ a) ++ [c]) / cutDen (a ++ c :: b) := by
      have h1 := cutDen_le_fallSum hlt2
      rw [eD2] at h1
      have : cutDen (a ++ c :: b) * d ≤ cutDen (a ++ c :: b) *
          (d * circuitFallSum ((b ++ a) ++ [c]) / cutDen (a ++ c :: b)) := by
        rw [hV', Nat.mul_comm]; exact Nat.mul_le_mul_left d h1
      exact Nat.le_of_mul_le_mul_left this Dpos
    have ev : d * circuitFallSum ((b ++ a) ++ [c]) / cutDen (a ++ c :: b) % 2 = 0 := by
      have h2 : 2 ∣ (d * circuitFallSum ((b ++ a) ++ [c]) / cutDen (a ++ c :: b)) *
          cutDen (a ++ c :: b) := by
        rw [Nat.mul_comm, hV']; exact Dvd.dvd.mul_left even2 d
      have h3 : 2 ∣ d * circuitFallSum ((b ++ a) ++ [c]) / cutDen (a ++ c :: b) :=
        Nat.Coprime.dvd_of_dvd_mul_right
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)) h2
      omega
    have fit := dfits_of_cut (cs := b ++ a) hd hc.1 hc.2 hlt1 (by rw [eD]; exact Dodd)
      (by rw [eD]; exact hV) (by rw [eD]; exact hV') ev le1 le2
    have rest := ih (a ++ [c]) (by rw [e1]; exact v) (by simp) (by rw [e1]; exact hlt)
      (by rw [e1, e2]; exact hdvd2)
    rw [e1, e2] at rest
    exact .cons fit rest

/-- **Cycles of `3n+d` are one congruence.** For odd `d` and a valid word `w` with
`3^K < 2^S`, a closed path of `3n+d` with signature `w` exists if and only if
`2^S - 3^K` divides `d · F(w)`. Rise locking, fall locking and every cyclic cut are
consequences of this single divisibility. -/
theorem dpath_cycle_iff_cut_dvd {d : ℕ} {cs : List Circuit} (hd : d % 2 = 1)
    (v : ValidWord cs) (ne : cs ≠ []) (hlt : 3^circuitOdds cs < 2^circuitSteps cs) :
    (∃ x, DPath d x cs x) ↔ cutDen cs ∣ d * circuitFallSum cs := by
  constructor
  · rintro ⟨x, p⟩
    have id := dpath_cycle_identity p
    rw [← cutDen_cast hlt] at id
    exact ⟨x + d, by exact_mod_cast id.symm⟩
  · intro h
    have := dpath_of_cut_dvd_aux hd cs [] (by simpa using v) (by simpa using ne)
      (by simpa using hlt) (by simpa using h)
    simp only [List.nil_append, List.append_nil] at this
    exact ⟨_, this⟩

/-- The frozen `3n+1` case: a positive cycle with signature `w` exists exactly when
`2^S - 3^K` divides `F(w)`. -/
theorem circuit_cycle_iff_cut_dvd {cs : List Circuit} (v : ValidWord cs) (ne : cs ≠ [])
    (hlt : 3^circuitOdds cs < 2^circuitSteps cs) :
    (∃ x, CircuitPath x cs x) ↔ cutDen cs ∣ circuitFallSum cs := by
  have := dpath_cycle_iff_cut_dvd (d := 1) (by decide) v ne hlt
  simpa [dpath_one_iff] using this

/-- **All cuts carry the same information.** Divisibility at one cut is equivalent to
divisibility at every other cut. -/
theorem cut_dvd_rotate {d : ℕ} {a b : List Circuit} (hd : d % 2 = 1) (v : ValidWord (a ++ b))
    (ne : a ++ b ≠ []) (hlt : 3^circuitOdds (a ++ b) < 2^circuitSteps (a ++ b)) :
    cutDen (a ++ b) ∣ d * circuitFallSum (a ++ b) ↔
      cutDen (a ++ b) ∣ d * circuitFallSum (b ++ a) := by
  have v' : ValidWord (b ++ a) := by
    intro c hc; apply v c; simp only [List.mem_append] at hc ⊢; tauto
  have ne' : b ++ a ≠ [] := by simpa [and_comm] using ne
  have hlt' : 3^circuitOdds (b ++ a) < 2^circuitSteps (b ++ a) := by
    rw [circuitOdds_rotate, circuitSteps_rotate]; exact hlt
  rw [← dpath_cycle_iff_cut_dvd hd v ne hlt, ← cutDen_rotate a b,
    ← dpath_cycle_iff_cut_dvd hd v' ne' hlt']
  constructor
  · rintro ⟨x, p⟩
    obtain ⟨y, _, pr⟩ := dpath_rotate p
    exact ⟨y, pr⟩
  · rintro ⟨x, p⟩
    obtain ⟨y, _, pr⟩ := dpath_rotate p
    exact ⟨y, pr⟩

/-- **The reduced denominator divides `d`.** A closed path of `3n+d` with signature `w`
forces `(2^S - 3^K) / gcd(2^S - 3^K, F(w))` to divide `d`. -/
theorem reduced_denominator_dvd {d x : ℕ} {cs : List Circuit} (hd : 0 < d)
    (p : DPath d x cs x) (ne : cs ≠ []) :
    cutDen cs / Nat.gcd (cutDen cs) (circuitFallSum cs) ∣ d := by
  have hlt := dpath_sign hd p ne
  have id := dpath_cycle_identity p
  rw [← cutDen_cast hlt] at id
  have hdvd : cutDen cs ∣ d * circuitFallSum cs := ⟨x + d, by exact_mod_cast id.symm⟩
  have Dpos : 0 < cutDen cs := by have := cutDen_add hlt; omega
  have gpos : 0 < Nat.gcd (cutDen cs) (circuitFallSum cs) := Nat.gcd_pos_of_pos_left _ Dpos
  have h2 : cutDen cs / Nat.gcd (cutDen cs) (circuitFallSum cs) *
        Nat.gcd (cutDen cs) (circuitFallSum cs) ∣
      d * (circuitFallSum cs / Nat.gcd (cutDen cs) (circuitFallSum cs)) *
        Nat.gcd (cutDen cs) (circuitFallSum cs) := by
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), Nat.mul_assoc,
      Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
    exact hdvd
  exact (Nat.coprime_div_gcd_div_gcd gpos).dvd_of_dvd_mul_right
    (Nat.dvd_of_mul_dvd_mul_right gpos h2)

end GlobalCuts

/-! ### Signatures that scalar bounds allow and coupled integrality removes -/

section Sieve

open Collatz.Wave12.RedTeam Collatz.Wave11.ArchimedeanSignAndPadicBaker

private theorem valid_iff_all (cs : List Circuit) :
    ValidWord cs ↔ cs.all (fun c => decide (0 < c.rise ∧ 0 < c.fall)) = true := by
  simp [ValidWord, List.all_eq_true]

instance (cs : List Circuit) : Decidable (ValidWord cs) :=
  decidable_of_iff _ (valid_iff_all cs).symm

/-- The 2-circuit cycle of `3n+5` through 23 has determinant `5` and numerator `28`: its
signature carries a cycle of `3n+d` exactly when `5 ∣ d`. -/
theorem signature_23_iff {d : ℕ} (hd : d % 2 = 1) :
    (∃ x, DPath d x [⟨2,1⟩, ⟨1,1⟩] x) ↔ 5 ∣ d := by
  rw [dpath_cycle_iff_cut_dvd hd (by decide) (by simp) (by decide)]
  exact Nat.Coprime.dvd_mul_right (k := 5) (n := 28) (by decide)

/-- The 2-circuit cycles of `3n+13` through 251 and 341, and the 3-circuit cycle through
283: each signature carries a cycle of `3n+d` exactly when `13 ∣ d`. -/
theorem signature_251_iff {d : ℕ} (hd : d % 2 = 1) :
    (∃ x, DPath d x [⟨3,1⟩, ⟨2,2⟩] x) ↔ 13 ∣ d := by
  rw [dpath_cycle_iff_cut_dvd hd (by decide) (by simp) (by decide)]
  exact Nat.Coprime.dvd_mul_right (k := 13) (n := 264) (by decide)

theorem signature_341_iff {d : ℕ} (hd : d % 2 = 1) :
    (∃ x, DPath d x [⟨1,1⟩, ⟨4,2⟩] x) ↔ 13 ∣ d := by
  rw [dpath_cycle_iff_cut_dvd hd (by decide) (by simp) (by decide)]
  exact Nat.Coprime.dvd_mul_right (k := 13) (n := 354) (by decide)

theorem signature_283_iff {d : ℕ} (hd : d % 2 = 1) :
    (∃ x, DPath d x [⟨3,1⟩, ⟨1,1⟩, ⟨1,1⟩] x) ↔ 13 ∣ d := by
  rw [dpath_cycle_iff_cut_dvd hd (by decide) (by simp) (by decide)]
  exact Nat.Coprime.dvd_mul_right (k := 13) (n := 296) (by decide)

/-- The 6-circuit cycle of `3n+5` through 187: determinant `5 · 1015513`, numerator
`192 · 1015513`. Its signature carries a cycle of `3n+d` exactly when `5 ∣ d`. -/
theorem signature_187_iff {d : ℕ} (hd : d % 2 = 1) :
    (∃ x, DPath d x [⟨6,1⟩, ⟨3,1⟩, ⟨2,1⟩, ⟨1,2⟩, ⟨1,1⟩, ⟨4,4⟩] x) ↔ 5 ∣ d := by
  rw [dpath_cycle_iff_cut_dvd hd (by decide) (by simp) (by decide)]
  have hD : cutDen [⟨6,1⟩, ⟨3,1⟩, ⟨2,1⟩, ⟨1,2⟩, ⟨1,1⟩, ⟨4,4⟩] = 5 * 1015513 := by decide
  have hF : circuitFallSum [⟨6,1⟩, ⟨3,1⟩, ⟨2,1⟩, ⟨1,2⟩, ⟨1,1⟩, ⟨4,4⟩] = 192 * 1015513 := by
    decide
  rw [hD, hF, ← Nat.mul_assoc, Nat.mul_dvd_mul_iff_right (by decide)]
  exact Nat.Coprime.dvd_mul_right (k := 5) (n := 192) (by decide)

/-- **Order matters.** Swapping the first two circuits of the 187-cycle keeps every
per-circuit datum, hence every scalar invariant `(K, S, m)` and the determinant. The
swapped word carries a cycle of `3n+d` only when `1015513 ∣ d`: none for `d = 5`, and
none for the frozen `d = 1`. -/
theorem order_matters :
    (∃ x, DPath 5 x [⟨6,1⟩, ⟨3,1⟩, ⟨2,1⟩, ⟨1,2⟩, ⟨1,1⟩, ⟨4,4⟩] x) ∧
    List.Perm [(⟨3,1⟩ : Circuit), ⟨6,1⟩, ⟨2,1⟩, ⟨1,2⟩, ⟨1,1⟩, ⟨4,4⟩]
      [⟨6,1⟩, ⟨3,1⟩, ⟨2,1⟩, ⟨1,2⟩, ⟨1,1⟩, ⟨4,4⟩] ∧
    cutDen [⟨3,1⟩, ⟨6,1⟩, ⟨2,1⟩, ⟨1,2⟩, ⟨1,1⟩, ⟨4,4⟩] =
      cutDen [⟨6,1⟩, ⟨3,1⟩, ⟨2,1⟩, ⟨1,2⟩, ⟨1,1⟩, ⟨4,4⟩] ∧
    (∀ d : ℕ, d % 2 = 1 →
      ((∃ x, DPath d x [⟨3,1⟩, ⟨6,1⟩, ⟨2,1⟩, ⟨1,2⟩, ⟨1,1⟩, ⟨4,4⟩] x) ↔ 1015513 ∣ d)) ∧
    ¬ (∃ x, DPath 5 x [⟨3,1⟩, ⟨6,1⟩, ⟨2,1⟩, ⟨1,2⟩, ⟨1,1⟩, ⟨4,4⟩] x) ∧
    ¬ (∃ x, CircuitPath x [⟨3,1⟩, ⟨6,1⟩, ⟨2,1⟩, ⟨1,2⟩, ⟨1,1⟩, ⟨4,4⟩] x) := by
  have key : ∀ d : ℕ, d % 2 = 1 →
      ((∃ x, DPath d x [⟨3,1⟩, ⟨6,1⟩, ⟨2,1⟩, ⟨1,2⟩, ⟨1,1⟩, ⟨4,4⟩] x) ↔ 1015513 ∣ d) := by
    intro d hd
    rw [dpath_cycle_iff_cut_dvd hd (by decide) (by simp) (by decide)]
    have hD : cutDen [⟨3,1⟩, ⟨6,1⟩, ⟨2,1⟩, ⟨1,2⟩, ⟨1,1⟩, ⟨4,4⟩] = 1015513 * 5 := by decide
    have hF : circuitFallSum [⟨3,1⟩, ⟨6,1⟩, ⟨2,1⟩, ⟨1,2⟩, ⟨1,1⟩, ⟨4,4⟩] = 44380968 * 5 := by
      decide
    rw [hD, hF, ← Nat.mul_assoc, Nat.mul_dvd_mul_iff_right (by decide)]
    exact Nat.Coprime.dvd_mul_right (k := 1015513) (n := 44380968) (by decide +kernel)
  refine ⟨⟨187, plus5_six_circuit_cycle⟩, by decide, by decide, key, ?_, ?_⟩
  · rw [key 5 (by decide)]; decide
  · intro ⟨x, p⟩
    exact absurd ((key 1 (by decide)).mp ⟨x, dpath_one_iff.mpr p⟩) (by decide)

/-- **The five Wave 12D countermodel signatures are closed to `3n+1`.** Each passes every
bound that holds for all positive `d`, since some `3n+d` realises it; none carries a
positive cycle of the frozen map. -/
theorem countermodel_signatures_blocked :
    ¬ (∃ x, CircuitPath x [⟨2,1⟩, ⟨1,1⟩] x) ∧ ¬ (∃ x, CircuitPath x [⟨3,1⟩, ⟨2,2⟩] x) ∧
    ¬ (∃ x, CircuitPath x [⟨1,1⟩, ⟨4,2⟩] x) ∧
    ¬ (∃ x, CircuitPath x [⟨3,1⟩, ⟨1,1⟩, ⟨1,1⟩] x) ∧
    ¬ (∃ x, CircuitPath x [⟨6,1⟩, ⟨3,1⟩, ⟨2,1⟩, ⟨1,2⟩, ⟨1,1⟩, ⟨4,4⟩] x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro ⟨x, p⟩
  · exact absurd ((signature_23_iff (d := 1) (by decide)).mp ⟨x, dpath_one_iff.mpr p⟩) (by decide)
  · exact absurd ((signature_251_iff (d := 1) (by decide)).mp ⟨x, dpath_one_iff.mpr p⟩) (by decide)
  · exact absurd ((signature_341_iff (d := 1) (by decide)).mp ⟨x, dpath_one_iff.mpr p⟩) (by decide)
  · exact absurd ((signature_283_iff (d := 1) (by decide)).mp ⟨x, dpath_one_iff.mpr p⟩) (by decide)
  · exact absurd ((signature_187_iff (d := 1) (by decide)).mp ⟨x, dpath_one_iff.mpr p⟩) (by decide)

/-- The scalar sign: a word with `2^S < 3^K`, such as the signature `(4,1),(3,3)` of the
`3n-1` cycle through 17, carries no cycle of `3n+d` for any positive `d`. -/
theorem negative_signature_blocked {d : ℕ} (hd : 0 < d) :
    ¬ ∃ x, DPath d x [⟨4,1⟩, ⟨3,3⟩] x := by
  rintro ⟨x, p⟩
  exact absurd (dpath_sign hd p (by simp)) (by decide)

/-- The two-circuit determinant and numerator in closed form. -/
def cut2D (k₀ l₀ k₁ l₁ : ℕ) : ℕ := 2^(k₀+l₀+(k₁+l₁)) - 3^(k₀+k₁)
def cut2F (k₀ l₀ k₁ l₁ : ℕ) : ℕ := 3^k₁*2^k₀*(2^l₀-1) + 2^(k₀+l₀)*(2^k₁*(2^l₁-1))

theorem cut2_eq (k₀ l₀ k₁ l₁ : ℕ) :
    cutDen [⟨k₀,l₀⟩, ⟨k₁,l₁⟩] = cut2D k₀ l₀ k₁ l₁ ∧
    circuitFallSum [⟨k₀,l₀⟩, ⟨k₁,l₁⟩] = cut2F k₀ l₀ k₁ l₁ := by
  simp [cutDen, cut2D, cut2F, circuitSteps, circuitOdds, circuitFallSum]

/-- The three-circuit determinant and numerator in closed form. -/
def cut3D (k₀ l₀ k₁ l₁ k₂ l₂ : ℕ) : ℕ := 2^(k₀+l₀+(k₁+l₁+(k₂+l₂))) - 3^(k₀+(k₁+k₂))
def cut3F (k₀ l₀ k₁ l₁ k₂ l₂ : ℕ) : ℕ :=
  3^(k₁+k₂)*2^k₀*(2^l₀-1) + 2^(k₀+l₀)*(3^k₂*2^k₁*(2^l₁-1) + 2^(k₁+l₁)*(2^k₂*(2^l₂-1)))

theorem cut3_eq (k₀ l₀ k₁ l₁ k₂ l₂ : ℕ) :
    cutDen [⟨k₀,l₀⟩, ⟨k₁,l₁⟩, ⟨k₂,l₂⟩] = cut3D k₀ l₀ k₁ l₁ k₂ l₂ ∧
    circuitFallSum [⟨k₀,l₀⟩, ⟨k₁,l₁⟩, ⟨k₂,l₂⟩] = cut3F k₀ l₀ k₁ l₁ k₂ l₂ := by
  simp [cutDen, cut3D, cut3F, circuitSteps, circuitOdds, circuitFallSum]

/-- Number of two-circuit signatures with rises and falls in `[1, N]`, `3^K < 2^S`, and
`2^S - 3^K` dividing `d · F`. With `d = 0` it counts the signatures with `3^K < 2^S`. -/
def boxCount2 (N d : ℕ) : ℕ :=
  ((List.range N).map fun k₀ => ((List.range N).map fun l₀ => ((List.range N).map fun k₁ =>
    ((List.range N).filter fun l₁ =>
      Nat.blt (3^(k₀+1+(k₁+1))) (2^(k₀+1+(l₀+1)+(k₁+1+(l₁+1)))) &&
        (d * cut2F (k₀+1) (l₀+1) (k₁+1) (l₁+1) % cut2D (k₀+1) (l₀+1) (k₁+1) (l₁+1) == 0)).length
    ).sum).sum).sum

/-- All two-circuit signatures in the box `[1, N]^4` other than the doubled trivial loop
fail the cut divisibility for `d = 1`. -/
def boxSieve2 (N : ℕ) : Bool :=
  (List.range N).all fun k₀ => (List.range N).all fun l₀ => (List.range N).all fun k₁ =>
    (List.range N).all fun l₁ =>
      !(Nat.blt (3^(k₀+1+(k₁+1))) (2^(k₀+1+(l₀+1)+(k₁+1+(l₁+1))))) ||
        (cut2F (k₀+1) (l₀+1) (k₁+1) (l₁+1) % cut2D (k₀+1) (l₀+1) (k₁+1) (l₁+1) != 0) ||
        (k₀+l₀+k₁+l₁ == 0)

/-- The same for three circuits. -/
def boxSieve3 (N : ℕ) : Bool :=
  (List.range N).all fun k₀ => (List.range N).all fun l₀ => (List.range N).all fun k₁ =>
    (List.range N).all fun l₁ => (List.range N).all fun k₂ => (List.range N).all fun l₂ =>
      !(Nat.blt (3^(k₀+1+(k₁+1+(k₂+1)))) (2^(k₀+1+(l₀+1)+(k₁+1+(l₁+1)+(k₂+1+(l₂+1)))))) ||
        (cut3F (k₀+1) (l₀+1) (k₁+1) (l₁+1) (k₂+1) (l₂+1) %
          cut3D (k₀+1) (l₀+1) (k₁+1) (l₁+1) (k₂+1) (l₂+1) != 0) ||
        (k₀+l₀+k₁+l₁+k₂+l₂ == 0)

private theorem boxSieve2_12 : boxSieve2 12 = true := by decide +kernel
private theorem boxSieve3_5 : boxSieve3 5 = true := by decide +kernel

/-- **Scalar census against coupled census.** Of the `8^4` two-circuit signatures with
rises and falls at most 8, exactly 3,391 have `3^K < 2^S`. The cut divisibility leaves
1 for `d = 1`, 5 for `d = 5` and 11 for `d = 13`. -/
theorem two_circuit_census :
    boxCount2 8 0 = 3391 ∧ boxCount2 8 1 = 1 ∧ boxCount2 8 5 = 5 ∧ boxCount2 8 13 = 11 := by
  decide +kernel

private theorem word_sign {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ []) :
    3^circuitOdds cs < 2^circuitSteps cs :=
  dpath_sign (d := 1) (by decide) (dpath_one_iff.mpr p) ne

/-- **Coupled two-circuit sieve.** A positive two-circuit closed path whose rises and
falls are at most 12 is the doubled trivial loop. The proof is the cut divisibility on
20,736 signatures; it uses no logarithm bound and no raw convergence range. -/
theorem two_circuit_coupled_sieve {a b : Circuit} {x : ℕ} (p : CircuitPath x [a, b] x)
    (ha : a.rise ≤ 12 ∧ a.fall ≤ 12) (hb : b.rise ≤ 12 ∧ b.fall ≤ 12) :
    a = ⟨1,1⟩ ∧ b = ⟨1,1⟩ := by
  have v := dpath_valid (dpath_one_iff.mpr p)
  have va := v a (by simp)
  have vb := v b (by simp)
  have hlt := word_sign p (by simp)
  have hdvd := (circuit_cycle_iff_cut_dvd v (by simp) hlt).mp ⟨x, p⟩
  obtain ⟨ar, af⟩ := a
  obtain ⟨br, bf⟩ := b
  simp only at va vb ha hb
  rw [(cut2_eq ar af br bf).1, (cut2_eq ar af br bf).2] at hdvd
  have hlt' : 3^(ar+br) < 2^(ar+af+(br+bf)) := by
    simpa [circuitOdds, circuitSteps] using hlt
  have box := boxSieve2_12
  simp only [boxSieve2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    bne_iff_ne, beq_iff_eq] at box
  have h := box (ar-1) (by omega) (af-1) (by omega) (br-1) (by omega) (bf-1) (by omega)
  rw [show ar-1+1 = ar by omega, show af-1+1 = af by omega, show br-1+1 = br by omega,
    show bf-1+1 = bf by omega] at h
  simp only [Circuit.mk.injEq]
  rcases h with (h | h) | h
  · have t : Nat.blt _ _ = true := Nat.blt_eq.mpr hlt'
    rw [h] at t
    exact absurd t (by decide)
  · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) h
  · omega

/-- **Coupled three-circuit sieve**, rises and falls at most 5. -/
theorem three_circuit_coupled_sieve {a b c : Circuit} {x : ℕ}
    (p : CircuitPath x [a, b, c] x) (ha : a.rise ≤ 5 ∧ a.fall ≤ 5)
    (hb : b.rise ≤ 5 ∧ b.fall ≤ 5) (hc : c.rise ≤ 5 ∧ c.fall ≤ 5) :
    a = ⟨1,1⟩ ∧ b = ⟨1,1⟩ ∧ c = ⟨1,1⟩ := by
  have v := dpath_valid (dpath_one_iff.mpr p)
  have va := v a (by simp)
  have vb := v b (by simp)
  have vc := v c (by simp)
  have hlt := word_sign p (by simp)
  have hdvd := (circuit_cycle_iff_cut_dvd v (by simp) hlt).mp ⟨x, p⟩
  obtain ⟨ar, af⟩ := a
  obtain ⟨br, bf⟩ := b
  obtain ⟨cr, cf⟩ := c
  simp only at va vb vc ha hb hc
  rw [(cut3_eq ar af br bf cr cf).1, (cut3_eq ar af br bf cr cf).2] at hdvd
  have hlt' : 3^(ar+(br+cr)) < 2^(ar+af+(br+bf+(cr+cf))) := by
    simpa [circuitOdds, circuitSteps] using hlt
  have box := boxSieve3_5
  simp only [boxSieve3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    bne_iff_ne, beq_iff_eq] at box
  have h := box (ar-1) (by omega) (af-1) (by omega) (br-1) (by omega) (bf-1) (by omega)
    (cr-1) (by omega) (cf-1) (by omega)
  rw [show ar-1+1 = ar by omega, show af-1+1 = af by omega, show br-1+1 = br by omega,
    show bf-1+1 = bf by omega, show cr-1+1 = cr by omega, show cf-1+1 = cf by omega] at h
  simp only [Circuit.mk.injEq]
  rcases h with (h | h) | h
  · have t : Nat.blt _ _ = true := Nat.blt_eq.mpr hlt'
    rw [h] at t
    exact absurd t (by decide)
  · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) h
  · omega

end Sieve

/-! ### A non-scalar hypothesis that removes the fixed-base ceiling -/

section SpacingBridge

/-- With every valley below `2^T`, each rise is at most `T`: the odd-step count is linear
in the number of circuits. -/
theorem rises_le_of_valley_ceiling {x z T : ℕ} {cs : List Circuit} (p : CircuitPath x cs z)
    (ceil : ∀ v ∈ circuitValleys x cs, v + 1 ≤ 2^T) : circuitOdds cs ≤ cs.length * T := by
  induction p with
  | nil => simp [circuitOdds]
  | @cons x y z c cs f _ ih =>
    have hx := ceil x (by simp [circuitValleys])
    have tail := ih (fun v hv => ceil v (by
      simp only [circuitValleys, f.next_eq, List.mem_cons]; exact Or.inr hv))
    obtain ⟨a, _, _, ha, _, _⟩ := f
    have ap : 0 < a := by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at ha
    have hr : c.rise ≤ T :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        ((ha ▸ Nat.le_mul_of_pos_right _ ap : 2^c.rise ≤ x + 1).trans hx)
    have ho : circuitOdds (c :: cs) = c.rise + circuitOdds cs := by simp [circuitOdds]
    rw [ho, List.length_cons, Nat.succ_mul]
    omega

/-- **Valley-window bridge.** A positive cycle with `m` circuits whose valleys all lie in
`[N, 2^T)` has `N < m (m T)^11`. The scalar budget `K ≤ B^m log₂ N` of Wave 12D is replaced
by the coupled bound `K ≤ m T`, so the closing inequality is polynomial in `m`. -/
theorem window_valley_bound {x N T : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (hk : 2 ≤ circuitOdds cs) (hN : 0 < N)
    (floor : ∀ v ∈ circuitValleys x cs, N ≤ v)
    (ceil : ∀ v ∈ circuitValleys x cs, v + 1 ≤ 2^T) :
    N < cs.length * (cs.length * T)^11 :=
  (eleven_valley_test p ne hk hN floor).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (rises_le_of_valley_ceiling p ceil) 11))

/-- The closing condition under a valley window. -/
def ClosesWindow (m N T : ℕ) : Prop := m * (m * T)^11 ≤ N

/-- A closing window excludes every cycle with at most `m` circuits inside it. -/
theorem closesWindow_excludes {m N T x : ℕ} {cs : List Circuit} (h : ClosesWindow m N T)
    (p : CircuitPath x cs x) (ne : cs ≠ []) (hk : 2 ≤ circuitOdds cs) (hN : 0 < N)
    (size : cs.length ≤ m) (floor : ∀ v ∈ circuitValleys x cs, N ≤ v)
    (ceil : ∀ v ∈ circuitValleys x cs, v + 1 ≤ 2^T) : False := by
  have b := window_valley_bound p ne hk hN floor ceil
  have mono : cs.length * (cs.length * T)^11 ≤ m * (m * T)^11 :=
    Nat.mul_le_mul size (Nat.pow_le_pow_left (Nat.mul_le_mul_right T size) 11)
  unfold ClosesWindow at h
  omega

/-- **No finite ceiling under a square window.** For every `e ≥ 3`, the window
`[2^(50e), 2^(100e))` closes for all `m ≤ 2^e`: the number of excluded circuits grows
like a power of the floor, where the fixed-base inequality of Wave 12D stops at a
multiple of its logarithm. -/
theorem closesWindow_family (e : ℕ) (he : 3 ≤ e) : ClosesWindow (2^e) (2^(50*e)) (100*e) := by
  unfold ClosesWindow
  have h1 : 100*e ≤ 2^(7+e) := by
    have : e ≤ 2^e := Nat.lt_two_pow_self.le
    calc 100*e ≤ 128 * 2^e := Nat.mul_le_mul (by decide) this
      _ = 2^(7+e) := by rw [pow_add]; rfl
  calc 2^e * (2^e * (100*e))^11 ≤ 2^e * (2^e * 2^(7+e))^11 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h1) 11)
    _ = 2^(e + (e + (7+e))*11) := by rw [← pow_add, ← pow_mul, ← pow_add]
    _ ≤ 2^(50*e) := Nat.pow_le_pow_right (by decide) (by omega)

/-- No positive cycle with at most `2^e` circuits and `K ≥ 2` has all its valleys in
`[2^(50e), 2^(100e))`. -/
theorem no_cycle_in_square_window {e x : ℕ} {cs : List Circuit} (he : 3 ≤ e)
    (p : CircuitPath x cs x) (ne : cs ≠ []) (hk : 2 ≤ circuitOdds cs)
    (size : cs.length ≤ 2^e) (floor : ∀ v ∈ circuitValleys x cs, 2^(50*e) ≤ v)
    (ceil : ∀ v ∈ circuitValleys x cs, v + 1 ≤ 2^(100*e)) : False :=
  closesWindow_excludes (closesWindow_family e he) p ne hk (by positivity) size floor ceil

end SpacingBridge

/-! ## Pillar 2: pair cells, rows and 71 circuits -/


/-! ## Chained-inverse pair cells -/

/-- Iterated self-intersection: bit `q` of the result is the conjunction of the bits
`q + σ` of `Y` over all subset sums `σ` of `bs`. -/
def andTree (Y : ℕ) (bs : List ℕ) : ℕ := bs.foldl (fun X b => X &&& (X >>> b)) Y

/-- The first-fall range that survives the size comparison at first rise `k`. -/
def fallRange (B M k : ℕ) : ℕ := 1585*(k/1000+1) + B - M

/-- One pair cell at first rise `k`. `U` is an inverse of `3^k` modulo `2^(M-k)`;
`gp` is a guard bit above `B-k`; `p0` and `bs` give 2^|bs| evidence bits `p0 + σ`. -/
def cellTest (B M k U gp p0 : ℕ) (bs : List ℕ) : Bool :=
  decide (k ≤ B ∧ B < M ∧ B - k < gp ∧ gp < p0 ∧ p0 < M - k) && U.testBit gp &&
  (andTree ((U >>> (p0 - min (fallRange B M k) p0)) &&&
      ((1 <<< (M - k - (p0 - min (fallRange B M k) p0))) - 1)) bs &&&
    ((1 <<< (min (fallRange B M k) p0 + 1)) - 1) == 1 <<< min (fallRange B M k) p0)

theorem three_pow_le (k : ℕ) : 3^k ≤ 2^(1585*(k/1000+1)) := by
  calc 3^k ≤ 3^(1000*(k/1000+1)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (3^1000)^(k/1000+1) := pow_mul _ _ _
    _ ≤ (2^1585)^(k/1000+1) := Nat.pow_le_pow_left (by decide +kernel) _
    _ = _ := (pow_mul _ _ _).symm

private theorem andTree_sub (bs : List ℕ) (Y q : ℕ) (h : (andTree Y bs).testBit q = true) :
    Y.testBit q = true := by
  induction bs generalizing Y with
  | nil => exact h
  | cons b bs ih =>
    have := ih (Y &&& (Y >>> b)) h
    rw [Nat.testBit_and, Bool.and_eq_true] at this
    exact this.1

private theorem andTree_shift (l L : ℕ) (bs : List ℕ) (Y : ℕ) (hl : l ≤ L)
    (S : ∀ q, L ≤ q → Y.testBit q = true → Y.testBit (q-l) = true) :
    ∀ q, L ≤ q → (andTree Y bs).testBit q = true → (andTree Y bs).testBit (q-l) = true := by
  induction bs generalizing Y with
  | nil => exact S
  | cons b bs ih =>
    apply ih (Y &&& (Y >>> b))
    intro q hq hb
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at hb ⊢
    refine ⟨S q hq hb.1, ?_⟩
    have := S (b+q) (by omega) hb.2
    rwa [show b+q-l = b+(q-l) by omega] at this

/-- **Soundness of one cell.** If `U` inverts `3^k` modulo `2^(M-k)` and the test passes,
two consecutive rises from below `2^B` whose first rise is `k` sum to at most `M-1`. -/
theorem cellTest_sound {B M k U gp p0 : ℕ} {bs : List ℕ}
    (inv : 3^k*U ≡ 1 [MOD 2^(M-k)]) (pass : cellTest B M k U gp p0 bs = true)
    {c f : Circuit} {x y z : ℕ} (a : c.Fits x y) (b : f.Fits y z) (low : x < 2^B)
    (hk : c.rise = k) : c.rise+f.rise ≤ M-1 := by
  obtain ⟨d,-,hl,xd,yd,-⟩ := a
  obtain ⟨e,-,-,ye,-,-⟩ := b
  subst hk
  simp only [cellTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at pass
  obtain ⟨⟨⟨kB,BM,gB,gp0,ph⟩,guard⟩,tree⟩ := pass
  by_contra! huge
  set k := c.rise
  set l := c.fall
  set h := M-k with hh
  set L := min (fallRange B M k) p0 with hL
  set a := p0-L with ha
  have hf : h ≤ f.rise := by omega
  have dp : 0 < d := by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at xd
  have dcap : d ≤ 2^(B-k) := by
    have h1 : 2^k*d ≤ 2^k*2^(B-k) := by
      rw [← pow_add, Nat.add_sub_of_le kB, ← xd]; exact low
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have dy : 2^h ∣ y+1 := ye ▸ Dvd.dvd.mul_right (pow_dvd_pow 2 hf) e
  -- (1) the size comparison bounds the first fall
  have arch : l+M ≤ 1585*(k/1000+1)+B := by
    have ypos : 2^h ≤ y+1 := Nat.le_of_dvd (by omega) dy
    have e1 : 2^l*(y+1) = 3^k*d+2^l-1 := by
      have : 1 ≤ 2^l := Nat.one_le_two_pow
      rw [← yd]; rw [Nat.mul_add, Nat.mul_one]; omega
    have e2 : 2^(l+h) ≤ 3^k*d+2^l-1 := by
      rw [← e1, pow_add]; exact Nat.mul_le_mul_left _ ypos
    have e3 : 2*2^l ≤ 2^(l+h) := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
    have e4 : 2^(l+h) < 2*(3^k*d) := by omega
    have e5 : 3^k*d ≤ 2^(1585*(k/1000+1))*2^(B-k) := Nat.mul_le_mul (three_pow_le k) dcap
    have e6 : 2^(l+h) < 2^(1585*(k/1000+1)+(B-k)+1) :=
      lt_of_lt_of_le e4 (by rw [pow_succ', pow_add]; exact Nat.mul_le_mul_left 2 e5)
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp e6
    omega
  -- (2) the residue relation and the bit transfer
  set u := U % 2^h with hu
  have ult : u < 2^h := Nat.mod_lt _ (by positivity)
  have rel : d + u*2^l ≡ u [MOD 2^h] := by
    have s1 : 3^k*d + 2^l ≡ 1 [MOD 2^h] := by
      have : 3^k*d + 2^l = 2^l*(y+1) + 1 := by rw [← yd]; ring
      rw [this]
      have z : 2^l*(y+1) ≡ 0 [MOD 2^h] :=
        (Nat.modEq_zero_iff_dvd).mpr (Dvd.dvd.mul_left dy _)
      simpa using z.add_right 1
    have s2 : U*(3^k*d + 2^l) ≡ U*1 [MOD 2^h] := s1.mul_left U
    have s3 : U*(3^k*d + 2^l) = (3^k*U)*d + U*2^l := by ring
    have s4 : (3^k*U)*d + U*2^l ≡ 1*d + U*2^l [MOD 2^h] :=
      (inv.mul_right d).add_right _
    have s5 : d + U*2^l ≡ U [MOD 2^h] := by
      rw [s3] at s2; simpa using s4.symm.trans s2
    have um : u ≡ U [MOD 2^h] := Nat.mod_modEq _ _
    exact ((um.mul_right (2^l)).add_left d).trans (s5.trans um.symm)
  have gu : u.testBit gp = true := by
    rw [hu, Nat.testBit_mod_two_pow]; simp [guard, show gp < h by omega]
  have glow : 2^gp ≤ u % 2^p0 := by
    apply Nat.ge_two_pow_of_testBit
    rw [Nat.testBit_mod_two_pow]; simp [gu, gp0]
  have dlt : d < u % 2^p0 := by
    have : 2*2^(B-k) ≤ 2^gp := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have dm := Nat.div_add_mod u (2^p0)
  have du : d ≤ u := by omega
  have rel2 : u*2^l ≡ u-d [MOD 2^h] := by
    apply Nat.ModEq.add_left_cancel' d
    rw [Nat.add_sub_cancel' du]; exact rel
  have wval : (u*2^l) % 2^h = u-d := by
    rw [rel2, Nat.mod_eq_of_lt (by omega)]
  have wdiv : (u-d)/2^p0 = u/2^p0 := by
    have : u-d = (u % 2^p0 - d) + 2^p0*(u/2^p0) := by omega
    rw [this, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (by have := Nat.mod_lt u (show 0 < 2^p0 by positivity); omega),
      Nat.zero_add]
  have star : ∀ p, p0 ≤ p → u.testBit p = true → l ≤ p ∧ u.testBit (p-l) = true := by
    intro p hp hb
    have t1 : (u-d).testBit p = u.testBit p := by
      have e1 := Nat.testBit_div_two_pow (n := p0) (u-d) (p-p0)
      have e2 := Nat.testBit_div_two_pow (n := p0) u (p-p0)
      rw [Nat.sub_add_cancel hp] at e1 e2
      rw [← e1, ← e2, wdiv]
    rw [← t1, ← wval, Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow] at hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    exact hb.2
  -- (3) the evidence tree
  have aL : a + L = p0 := by omega
  have bitY : ∀ q, ((U >>> a) &&& ((1 <<< (h-a)) - 1)).testBit q = u.testBit (a+q) := by
    intro q
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
      hu, Nat.testBit_mod_two_pow]
    by_cases hq : q < h-a
    · simp [hq, show a+q < h by omega]
    · simp [hq, show ¬ a+q < h by omega]
  set X := andTree ((U >>> a) &&& ((1 <<< (h-a)) - 1)) bs with hX
  have topBit : X.testBit L = true := by
    have := congrArg (fun n => n.testBit L) tree
    simp only [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow_self] at this
    simpa using this
  have lowBits : ∀ q, q < L → X.testBit q = false := by
    intro q hq
    have := congrArg (fun n => n.testBit q) tree
    simp only [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow_of_ne (show L ≠ q by omega)] at this
    simpa [show q < L+1 by omega] using this
  have ev : u.testBit p0 = true := by
    have := andTree_sub bs _ L topBit
    rwa [bitY, aL] at this
  have lp0 : l ≤ p0 := (star p0 le_rfl ev).1
  have lL : l ≤ L := by
    rw [hL]; exact le_min (by unfold fallRange; omega) lp0
  have S : ∀ q, L ≤ q → ((U >>> a) &&& ((1 <<< (h-a)) - 1)).testBit q = true →
      ((U >>> a) &&& ((1 <<< (h-a)) - 1)).testBit (q-l) = true := by
    intro q hq hb
    rw [bitY] at hb ⊢
    have := (star (a+q) (by omega) hb).2
    rwa [show a+q-l = a+(q-l) by omega] at this
  have bad := andTree_shift l L bs _ lL S L le_rfl topBit
  rw [← hX, lowBits (L-l) (by omega)] at bad
  exact Bool.false_ne_true bad


/-- Two consecutive rises from below `2^B` with first rise exactly `k`. -/
def PairCell (B M k : ℕ) : Prop :=
  ∀ (c f : Circuit) (x y z : ℕ), c.Fits x y → f.Fits y z → x < 2^B → c.rise = k →
    c.rise+f.rise ≤ M-1

/-- Two consecutive rises from below `2^B`. -/
def PairCeil (B M : ℕ) : Prop :=
  ∀ (c f : Circuit) (x y z : ℕ), c.Fits x y → f.Fits y z → x < 2^B → c.rise+f.rise ≤ M-1

/-- First rise one: the size comparison alone. -/
theorem pairCell_one {B M : ℕ} (hB : 1 ≤ B) (hM : B+2 ≤ M) : PairCell B M 1 := by
  intro c f x y z a b low hk
  obtain ⟨d,-,hl,xd,yd,-⟩ := a
  obtain ⟨e,-,-,ye,-,-⟩ := b
  by_contra! huge
  rw [hk] at xd yd huge
  have hf : M-1 ≤ f.rise := by omega
  have dcap : d ≤ 2^(B-1) := by
    have h1 : 2^1*d ≤ 2^1*2^(B-1) := by
      rw [← pow_add, Nat.add_sub_of_le hB, ← xd]; exact low
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have ep : 0 < e := by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at ye
  have ypos : 2^(M-1) ≤ y+1 :=
    (Nat.pow_le_pow_right (by decide) hf).trans (ye ▸ Nat.le_mul_of_pos_right _ ep)
  have e1 : 2^c.fall*(y+1) = 3^1*d+2^c.fall-1 := by
    have : 1 ≤ 2^c.fall := Nat.one_le_two_pow
    rw [← yd, Nat.mul_add, Nat.mul_one]; omega
  have e2 : 2^(c.fall+(M-1)) ≤ 3^1*d+2^c.fall-1 := by
    rw [← e1, pow_add]; exact Nat.mul_le_mul_left _ ypos
  have e3 : 2*2^c.fall ≤ 2^(c.fall+(M-1)) := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
  have e5 : 2^(B+1) = 4*2^(B-1) := by
    rw [show B+1 = 2+(B-1) by omega, pow_add]; rfl
  have e6 : 2^(c.fall+(M-1)) < 2^(B+2) := by
    rw [pow_succ]; omega
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp e6
  omega

/-- The chain of one row, from the largest first rise down. Each step multiplies the
running inverse by `R = 3^s`; the last value must invert `3`. -/
def rowGo (B M s R mask : ℕ) : ℕ → ℕ → List (ℕ × ℕ × List ℕ) → Bool
  | k, U, [] => decide (k = 1) && (3*U &&& mask == 1)
  | k, U, c :: cs => cellTest B M k U c.1 c.2.1 c.2.2 && decide (s < k) &&
      rowGo B M s R mask (k-s) (U*R &&& mask) cs

theorem rowGo_sound {B M s R mask H : ℕ} (hR : R = 3^s) (hm : mask = 2^H-1)
    (hH : M ≤ H+s+1) (cs : List (ℕ × ℕ × List ℕ)) :
    ∀ k U, rowGo B M s R mask k U cs = true →
      3^k*U ≡ 1 [MOD 2^H] ∧ ∀ j < cs.length, PairCell B M (k-s*j) := by
  induction cs with
  | nil =>
    intro k U h
    simp only [rowGo, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    rw [hm, Nat.and_two_pow_sub_one_eq_mod] at h
    refine ⟨?_, by simp⟩
    have hH1 : 1 % 2^H = 1 := by
      rcases Nat.eq_zero_or_pos H with rfl | hp
      · simp at h; omega
      · exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
    show (3^1*U) % 2^H = 1 % 2^H
    rw [pow_one, h, hH1]
  | cons c cs ih =>
    intro k U h
    simp only [rowGo, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨cell, sk⟩, rest⟩ := h
    obtain ⟨inv', tail⟩ := ih (k-s) (U*R &&& mask) rest
    have inv : 3^k*U ≡ 1 [MOD 2^H] := by
      rw [hm, Nat.and_two_pow_sub_one_eq_mod] at inv'
      have e : 3^k*U = 3^(k-s)*(U*R) := by
        rw [hR, show 3^k = 3^(k-s)*3^s by rw [← pow_add, Nat.sub_add_cancel sk.le]]; ring
      rw [e]
      exact ((Nat.mod_modEq (U*R) (2^H)).mul_left (3^(k-s))).symm.trans inv'
    refine ⟨inv, ?_⟩
    intro j hj
    cases j with
    | zero =>
      intro c' f x y z a b low hk
      exact cellTest_sound (inv.of_dvd (pow_dvd_pow 2 (by omega))) cell a b low hk
    | succ j =>
      have := tail j (by simpa using hj)
      rwa [show k-s*(j+1) = k-s-s*j by rw [Nat.mul_succ]; omega]

/-- The whole certificate of one row. -/
def rowCheck (B M s n H R mask U : ℕ) (cells : List (ℕ × ℕ × List ℕ)) : Bool :=
  decide (M ≤ H+s+1 ∧ cells.length+1 = n ∧ 1 ≤ B ∧ B+2 ≤ M) && (R == bigPow 3 s) &&
    (mask+1 == 1 <<< H) && rowGo B M s R mask (s*(n-1)+1) U cells

theorem rowCheck_sound {B M s n H R mask U : ℕ} {cells : List (ℕ × ℕ × List ℕ)}
    (pass : rowCheck B M s n H R mask U cells = true) :
    ∀ i < n, PairCell B M (s*i+1) := by
  simp only [rowCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at pass
  obtain ⟨⟨⟨⟨hH, len, hB, hM⟩, hR⟩, hm⟩, go⟩ := pass
  have hm' : mask = 2^H-1 := by rw [Nat.one_shiftLeft] at hm; omega
  obtain ⟨-, cellsOk⟩ := rowGo_sound (hR.trans (bigPow_eq 3 s)) hm' hH cells _ _ go
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | ip
  · simpa using pairCell_one hB hM
  · have := cellsOk (n-1-i) (by omega)
    rwa [show s*(n-1)+1-s*(n-1-i) = s*i+1 by
      obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
      obtain ⟨r, rfl⟩ : ∃ r, m = i+r := ⟨m-i, by omega⟩
      simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
      rw [Nat.mul_add]; omega] at this

/-- A group of `t+1` consecutive first rises shares one cell: moving `j` rises into the
cofactor multiplies the start by `(3/2)^j` and adds `j` to the sum. -/
theorem groupSound {B B' M' M k t : ℕ} (hk : 0 < k)
    (grow : 3^t*2^B ≤ 2^t*2^B') (hM : M'+t ≤ M)
    (cell : PairCell B' M' k) {c f : Circuit} {x y z : ℕ}
    (a : c.Fits x y) (b : f.Fits y z) (low : x < 2^B)
    (lo : k ≤ c.rise) (hi : c.rise ≤ k+t) : c.rise+f.rise ≤ M-1 := by
  obtain ⟨d,_,hf,eq,ey,odd⟩ := a
  obtain ⟨j,split⟩ := Nat.exists_eq_add_of_le lo
  have jt : j ≤ t := by omega
  let d' := 3^j*d
  let x' := 2^k*d'-1
  let c' : Circuit := ⟨k,c.fall⟩
  have ex : x'+1=2^k*d' := by
    have dp : 0<d := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at eq
    have hp : 0 < 2^k*d' := by dsimp [d']; positivity
    dsimp [x']; omega
  have reduced : c'.Fits x' y := by
    refine ⟨d',hk,hf,ex,?_,odd⟩
    change 2^c.fall*y+1=3^k*(3^j*d)
    rw [ey,split,pow_add]; ring
  have growj : 3^j*2^B ≤ 2^j*2^B' := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le jt
    have h : 2^r*(3^j*2^B) ≤ 2^r*(2^j*2^B') := calc
      2^r*(3^j*2^B) ≤ 3^r*(3^j*2^B) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) r)
      _ = 3^(j+r)*2^B := by rw [pow_add]; ring
      _ ≤ 2^(j+r)*2^B' := grow
      _ = _ := by rw [pow_add]; ring
    exact Nat.le_of_mul_le_mul_left h (by positivity)
  have low' : x' < 2^B' := by
    change x'+1 ≤ _
    rw [ex]
    have h : 2^j*(2^k*d') ≤ 2^j*2^B' := calc
      2^j*(2^k*d') = 3^j*(x+1) := by rw [eq,split,pow_add]; ring
      _ ≤ 3^j*2^B := Nat.mul_le_mul_left _ low
      _ ≤ _ := growj
    exact Nat.le_of_mul_le_mul_left h (by positivity)
  have endBound := cell c' f x' y z reduced b low' rfl
  change k+f.rise ≤ M'-1 at endBound
  omega

theorem rowSound {B B' M' M s t n e : ℕ} (hs : s = t+1) (hB : B' = B+e)
    (grow : bigPow 3 t ≤ bigPow 2 (t+e)) (hM : M'+t ≤ M) (cover : B ≤ s*n)
    (cells : ∀ i < n, PairCell B' M' (s*i+1)) : PairCeil B M := by
  intro c f x y z a b low
  have rise := a.choose_spec.1
  have kB : c.rise ≤ B := by
    obtain ⟨d,_,_,eq,_,_⟩ := a
    have dp : 0<d := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at eq
    have pow : 2^c.rise ≤ x+1 := eq ▸ Nat.le_mul_of_pos_right _ dp
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (pow.trans low)
  have sp : 0 < s := by omega
  have dm := Nat.div_add_mod (c.rise-1) s
  have ml := Nat.mod_lt (c.rise-1) sp
  have il : (c.rise-1)/s < n := by
    apply Nat.div_lt_of_lt_mul
    omega
  have ok := cells _ il
  rw [bigPow_eq,bigPow_eq] at grow
  have g2 : 3^t*2^B ≤ 2^t*2^B' := by
    rw [hB]
    calc 3^t*2^B ≤ 2^(t+e)*2^B := Nat.mul_le_mul_right _ grow
      _ = _ := by rw [pow_add,pow_add]; ring
  exact groupSound (by omega) g2 hM ok a b low (by omega) (by omega)


/-! ## Nineteen pair-ceiling rows from 24,527 to 225089410 bits -/

section Rows

local elab "p5% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave5.UnconditionalCircuits
      (`Collatz.Wave5A ++ n.getId.eraseMacroScopes))
local elab "p8% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave8.SixtyPlusCircuits
      (`Collatz.Wave8A ++ n.getId.eraseMacroScopes))

local notation "Open₁₃" => (p5% OpenBudget)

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

/-! ### Row 0: `24527` bits, stride `132`, 185 cells -/
private noncomputable def rowU0 : ℕ := inv3% 24421 25071
private noncomputable def rowR0 : ℕ := pow3% 132
private noncomputable def rowM0 : ℕ := mask% 25071
private theorem rowC0 : rowCheck 24604 25204 132 186 25071 rowR0 rowM0 rowU0
    [(185,274,[71, 48, 11, 71, 71]), (316,366,[9, 81, 90, 81, 81]), (448,512,[26, 25, 67, 47, 67]), (582,584,[28, 32, 60, 32, 60]), (712,996,[49, 20, 42, 49, 107]), (846,1045,[34, 65, 99, 99, 99]), (977,1020,[30, 1, 31, 30, 73]), (1109,1322,[62, 21, 44, 21, 62]), (1247,1300,[34, 77, 74, 77, 137]), (1374,1557,[11, 68, 70, 68, 68]), (1505,1696,[25, 67, 89, 89, 89]), (1642,1703,[63, 94, 31, 31, 31]), (1768,1820,[47, 83, 94, 47, 251]), (1901,1934,[49, 20, 69, 69, 69]), (2032,2271,[94, 2, 14, 51, 94]), (2166,2370,[52, 70, 26, 26, 81]), (2296,2629,[32, 13, 3, 32, 35]), (2429,2457,[26, 20, 27, 27, 27]), (2561,2627,[27, 50, 18, 18, 18]), (2692,2821,[80, 16, 6, 16, 16]), (2829,2992,[49, 60, 11, 11, 11]), (2956,2959,[98, 38, 60, 9, 158]), (3088,3093,[65, 5, 12, 65, 65]), (3221,3290,[12, 61, 44, 12, 12]), (3360,3701,[59, 40, 4, 59, 63]), (3488,3777,[21, 7, 99, 21, 21]), (3619,3670,[6, 4, 57, 6, 57]), (3750,3906,[98, 8, 90, 98, 98]), (3881,4154,[34, 64, 21, 34, 34]), (4014,4456,[6, 82, 12, 6, 28]), (4144,4177,[12, 11, 81, 11, 151]), (4277,4406,[18, 97, 79, 8, 8]), (4408,4815,[76, 6, 35, 35, 35]), (4540,4757,[28, 86, 57, 57, 57]), (4674,4798,[83, 78, 55, 55, 83]), (4805,4849,[2, 24, 46, 24, 24]), (4940,5027,[81, 62, 85, 69, 69]), (5068,5209,[94, 67, 40, 23, 67]), (5200,5285,[58, 79, 48, 58, 79]), (5332,5723,[17, 99, 3, 17, 17]), (5466,5611,[61, 89, 55, 61, 61]), (5596,5642,[35, 42, 49, 42, 339]), (5730,5766,[22, 62, 63, 41, 63]), (5863,5942,[9, 97, 85, 97, 97]), (5994,6134,[62, 31, 30, 31, 62]), (6124,6268,[16, 61, 45, 16, 294]), (6258,6495,[52, 77, 48, 77, 77]), (6391,6512,[71, 98, 23, 23, 23]), (6522,6652,[7, 6, 21, 21, 354]), (6652,6849,[19, 48, 92, 92, 92]), (6784,6919,[3, 66, 21, 3, 3]), (6916,6972,[61, 86, 12, 25, 137]), (7050,7351,[65, 31, 23, 65, 65]), (7180,7544,[17, 1, 46, 17, 17]), (7313,7452,[14, 86, 7, 7, 14]), (7445,7667,[75, 42, 82, 75, 75]), (7577,7897,[82, 13, 26, 13, 13]), (7711,7923,[56, 53, 5, 5, 5]), (7840,7895,[87, 47, 13, 13, 233]), (7973,8131,[70, 54, 66, 66, 66]), (8104,8143,[58, 29, 72, 29, 133]), (8236,8350,[74, 23, 67, 23, 44]), (8370,8724,[6, 2, 13, 13, 126]), (8500,8682,[34, 33, 77, 67, 67]), (8634,8816,[74, 39, 48, 39, 136]), (8764,9042,[68, 24, 46, 46, 46]), (8897,8969,[94, 23, 1, 73, 228]), (9030,9168,[65, 85, 75, 75, 150]), (9164,9245,[61, 17, 16, 16, 16]), (9295,9386,[94, 9, 27, 94, 94]), (9424,9532,[83, 1, 88, 83, 191]), (9559,9709,[54, 27, 95, 27, 100]), (9688,9761,[14, 18, 57, 94, 236]), (9821,9868,[97, 6, 27, 6, 134]), (9952,10170,[58, 40, 80, 40, 138]), (10084,10299,[42, 83, 26, 26, 26]), (10216,10403,[54, 64, 10, 54, 64]), (10349,10491,[31, 75, 52, 52, 218]), (10480,10513,[81, 6, 42, 85, 85]), (10617,10699,[87, 36, 39, 87, 87]), (10746,10804,[89, 73, 96, 89, 89]), (10876,10923,[36, 22, 62, 36, 386]), (11008,11272,[19, 48, 78, 19, 19]), (11141,11351,[16, 72, 59, 72, 72]), (11272,11286,[39, 64, 31, 31, 90]), (11404,11443,[35, 40, 27, 22, 22]), (11536,11586,[55, 58, 18, 18, 76]), (11668,11818,[88, 49, 39, 39, 53]), (11802,11828,[94, 95, 38, 38, 273]), (11932,12141,[61, 55, 32, 32, 32]), (12064,12194,[19, 54, 3, 48, 54]), (12197,12268,[66, 97, 35, 66, 190]), (12331,12453,[93, 49, 98, 49, 49]), (12461,12486,[20, 71, 16, 71, 71]), (12592,12628,[97, 96, 27, 97, 112]), (12725,12844,[81, 90, 78, 81, 81]), (12859,12897,[42, 15, 94, 15, 15]), (12988,13025,[27, 57, 6, 57, 117]), (13121,13122,[22, 69, 91, 22, 171]), (13252,13449,[24, 14, 69, 69, 179]), (13384,13707,[56, 49, 63, 35, 56]), (13518,13621,[25, 63, 21, 25, 174]), (13652,13777,[47, 81, 34, 42, 47]), (13781,13970,[29, 45, 74, 42, 74]), (13913,13964,[32, 17, 12, 180, 274]), (14047,14064,[58, 39, 43, 58, 355]), (14176,14257,[3, 65, 84, 146, 146]), (14315,14402,[54, 21, 63, 21, 21]), (14440,14583,[75, 22, 53, 22, 71]), (14574,15016,[8, 1, 65, 1, 1]), (14704,14876,[97, 37, 15, 15, 152]), (14836,14930,[64, 9, 74, 55, 55]), (14968,15020,[81, 30, 21, 21, 21]), (15101,15152,[65, 73, 61, 61, 79]), (15233,15382,[20, 28, 8, 182, 207]), (15365,15556,[28, 74, 57, 64, 74]), (15499,15611,[37, 19, 87, 37, 124]), (15628,15707,[44, 52, 58, 58, 58]), (15760,15894,[12, 16, 91, 75, 214]), (15892,16361,[9, 17, 15, 15, 15]), (16025,16120,[91, 9, 97, 97, 106]), (16156,16394,[93, 11, 33, 93, 93]), (16288,16596,[23, 1, 53, 53, 83]), (16420,16492,[66, 82, 75, 75, 157]), (16553,16776,[75, 14, 86, 30, 86]), (16684,16780,[10, 52, 31, 4, 10]), (16816,17383,[13, 3, 5, 1, 5]), (16948,17047,[97, 11, 83, 39, 97]), (17080,17498,[73, 16, 30, 16, 16]), (17212,17512,[98, 61, 4, 4, 4]), (17344,17390,[79, 6, 70, 79, 79]), (17479,17527,[88, 68, 23, 23, 23]), (17609,17771,[85, 8, 6, 6, 6]), (17741,17954,[45, 88, 31, 88, 88]), (17872,17935,[23, 70, 67, 23, 23]), (18005,18319,[46, 22, 7, 22, 22]), (18138,18275,[78, 89, 69, 89, 89]), (18269,18286,[31, 33, 89, 75, 220]), (18400,18681,[9, 44, 71, 4, 71]), (18533,18834,[8, 83, 69, 6, 28]), (18664,18761,[97, 2, 21, 118, 215]), (18796,18866,[33, 56, 81, 17, 330]), (18928,19211,[11, 16, 6, 11, 16]), (19063,19068,[35, 40, 68, 33, 366]), (19195,19197,[46, 77, 22, 46, 46]), (19325,19343,[16, 35, 18, 2, 37]), (19457,19619,[19, 88, 57, 88, 88]), (19589,19593,[79, 85, 61, 85, 85]), (19722,19745,[46, 78, 33, 33, 33]), (19853,20182,[10, 94, 61, 10, 10]), (19986,20235,[11, 45, 8, 135, 135]), (20116,20269,[94, 78, 8, 4, 4]), (20248,20327,[33, 87, 22, 87, 87]), (20380,20515,[37, 96, 64, 37, 37]), (20512,20566,[3, 50, 53, 3, 4]), (20645,20688,[17, 45, 87, 45, 158]), (20776,21099,[55, 44, 22, 55, 55]), (20909,21046,[94, 25, 21, 25, 155]), (21040,21164,[68, 99, 79, 68, 92]), (21173,21241,[1, 66, 22, 22, 22]), (21304,21646,[57, 7, 56, 44, 57]), (21439,21766,[52, 81, 79, 26, 26]), (21568,21825,[86, 20, 43, 43, 86]), (21700,21713,[56, 74, 82, 82, 84]), (21833,21886,[4, 41, 44, 185, 185]), (21965,22038,[68, 11, 66, 79, 79]), (22097,22213,[38, 14, 53, 52, 52]), (22230,22264,[39, 46, 78, 39, 39]), (22361,22467,[32, 12, 41, 20, 33]), (22493,22720,[94, 42, 74, 52, 94]), (22624,22773,[84, 43, 66, 66, 79]), (22756,22785,[30, 29, 63, 63, 63]), (22892,23186,[43, 55, 41, 43, 43]), (23020,23163,[72, 15, 46, 72, 72]), (23153,23273,[33, 45, 46, 1, 1]), (23284,23488,[63, 9, 59, 59, 59]), (23417,23496,[2, 16, 52, 16, 16]), (23548,23652,[16, 54, 32, 16, 20]), (23680,23942,[57, 32, 53, 61, 89]), (23815,24014,[4, 8, 7, 4, 73]), (23944,23949,[75, 68, 22, 75, 75]), (24077,24105,[3, 96, 99, 96, 96]), (24209,24266,[20, 26, 46, 46, 92]), (24340,24724,[52, 13, 80, 13, 52]), (24473,24597,[15, 19, 79, 15, 121])] = true := by decide +kernel
private theorem row0 : PairCeil 24527 25335 :=
  rowSound (s:=132) (t:=131) (n:=186) (e:=77) (B':=24604) (M':=25204) rfl rfl
    (by decide +kernel) (by decide) (by decide) (rowCheck_sound rowC0)
private theorem step0 {m A : ℕ} (tail : Open₁₃ 39348 m A) :
    Open₁₃ 24527 (m+2) (25334+A) :=
  (p5% prefixPair) (B:=24527) (M:=25335) (fun a b l => row0 _ _ _ _ _ a b l)
    ((p8% transferBits) (r:=530) (H:=39348) (by decide +kernel) (by decide)) (by omega) tail

/-! ### Row 1: `39348` bits, stride `211`, 186 cells -/
private noncomputable def rowU1 : ℕ := inv3% 39247 39859
private noncomputable def rowR1 : ℕ := pow3% 211
private noncomputable def rowM1 : ℕ := mask% 39859
private theorem rowC1 : rowCheck 39471 40071 211 187 39859 rowR1 rowM1 rowU1
    [(225,291,[22, 73, 68, 22, 22]), (436,663,[55, 5, 73, 73, 73]), (647,1026,[12, 79, 19, 12, 19]), (858,910,[56, 24, 99, 24, 24]), (1072,1447,[96, 26, 39, 26, 26]), (1280,1689,[15, 30, 3, 15, 15]), (1491,1853,[51, 12, 24, 12, 12]), (1702,1793,[52, 56, 36, 52, 56]), (1914,1958,[22, 78, 57, 78, 78]), (2124,2260,[99, 46, 45, 99, 99]), (2335,2347,[9, 4, 21, 21, 405]), (2546,2558,[72, 26, 62, 28, 72]), (2757,2989,[64, 53, 16, 53, 90]), (2968,3004,[50, 62, 38, 38, 38]), (3180,3207,[56, 17, 63, 17, 382]), (3390,3489,[36, 72, 55, 36, 55]), (3602,3741,[63, 17, 2, 17, 91]), (3814,3881,[71, 24, 12, 12, 71]), (4023,4271,[12, 20, 74, 1, 20]), (4238,4431,[3, 29, 46, 46, 46]), (4447,4655,[82, 39, 57, 82, 82]), (4656,4731,[35, 31, 5, 31, 31]), (4867,4944,[87, 13, 65, 46, 65]), (5078,5118,[94, 76, 42, 76, 95]), (5290,5380,[90, 21, 59, 111, 111]), (5500,5610,[87, 57, 19, 19, 19]), (5715,5798,[4, 45, 47, 45, 95]), (5922,6103,[14, 96, 99, 14, 14]), (6134,6429,[1, 37, 20, 15, 20]), (6345,6480,[14, 19, 5, 127, 250]), (6557,6578,[62, 32, 69, 62, 62]), (6767,6809,[91, 36, 71, 31, 91]), (6978,7500,[33, 1, 4, 1, 1]), (7188,7201,[95, 54, 41, 41, 52]), (7399,7401,[77, 6, 9, 9, 433]), (7614,7716,[85, 13, 78, 78, 78]), (7821,7954,[24, 42, 48, 24, 256]), (8032,8184,[2, 52, 84, 52, 52]), (8245,8313,[63, 8, 38, 201, 209]), (8454,8546,[11, 23, 12, 11, 23]), (8665,8910,[81, 56, 35, 81, 81]), (8877,9207,[61, 6, 12, 6, 181]), (9088,9327,[43, 90, 28, 43, 101]), (9298,9369,[32, 65, 89, 32, 32]), (9511,9911,[3, 46, 6, 3, 8]), (9720,9818,[1, 69, 25, 85, 122]), (9931,9949,[84, 76, 45, 45, 45]), (10143,10370,[71, 28, 62, 28, 28]), (10353,10613,[1, 3, 69, 69, 69]), (10564,10616,[94, 55, 87, 55, 87]), (10775,10777,[78, 14, 8, 46, 46]), (10989,11047,[7, 44, 24, 44, 44]), (11197,11457,[86, 43, 19, 43, 43]), (11408,11622,[99, 80, 13, 57, 57]), (11619,12001,[3, 39, 75, 3, 36]), (11830,11925,[14, 79, 65, 14, 227]), (12042,12335,[7, 32, 3, 32, 32]), (12253,12275,[21, 99, 19, 19, 80]), (12463,12520,[90, 8, 44, 90, 173]), (12675,12776,[56, 64, 10, 10, 10]), (12886,12894,[52, 11, 12, 11, 449]), (13099,13161,[95, 31, 83, 25, 95]), (13308,13611,[24, 63, 87, 24, 24]), (13519,13570,[74, 87, 13, 87, 188]), (13729,13868,[33, 10, 3, 135, 266]), (13941,14080,[87, 51, 84, 51, 87]), (14151,14357,[33, 74, 62, 43, 83]), (14362,14625,[50, 75, 17, 50, 50]), (14574,14738,[97, 64, 51, 64, 64]), (14784,15109,[96, 43, 49, 7, 49]), (14997,15058,[94, 63, 29, 94, 106]), (15206,15322,[73, 21, 7, 21, 21]), (15418,15438,[44, 33, 78, 44, 78]), (15631,15699,[43, 70, 69, 69, 70]), (15840,16184,[70, 47, 19, 47, 60]), (16050,16065,[18, 10, 68, 68, 287]), (16261,16348,[96, 83, 13, 75, 75]), (16474,16685,[24, 4, 7, 3, 4]), (16683,16826,[17, 77, 20, 56, 56]), (16894,17155,[76, 17, 75, 27, 75]), (17105,17483,[46, 18, 14, 14, 32]), (17317,17496,[57, 3, 64, 3, 61]), (17529,17663,[34, 20, 14, 14, 311]), (17742,17770,[30, 55, 60, 30, 302]), (17950,17995,[32, 14, 64, 32, 64]), (18160,18312,[9, 63, 78, 63, 192]), (18371,18689,[1, 2, 26, 1, 22]), (18585,18653,[52, 4, 60, 4, 242]), (18793,18803,[45, 66, 36, 66, 217]), (19009,19096,[14, 5, 60, 14, 203]), (19215,19634,[6, 22, 42, 20, 20]), (19426,19627,[3, 75, 42, 120, 120]), (19638,19785,[34, 76, 11, 11, 87]), (19848,19876,[63, 19, 11, 19, 326]), (20059,20226,[43, 2, 80, 43, 208]), (20270,20466,[97, 89, 16, 8, 190]), (20481,20646,[23, 48, 53, 23, 46]), (20694,20991,[34, 71, 31, 31, 71]), (20904,21217,[77, 44, 12, 12, 77]), (21115,21282,[4, 61, 92, 32, 61]), (21326,21652,[42, 24, 47, 59, 59]), (21536,21660,[71, 95, 39, 39, 185]), (21749,21754,[94, 80, 99, 5, 94]), (21958,22351,[71, 75, 38, 4, 4]), (22171,22481,[62, 54, 7, 61, 71]), (22380,22515,[19, 3, 22, 22, 41]), (22591,22944,[30, 69, 1, 69, 69]), (22802,22815,[5, 17, 31, 5, 14]), (23013,23361,[22, 79, 1, 22, 35]), (23224,23381,[65, 36, 9, 9, 101]), (23435,23750,[98, 90, 24, 24, 24]), (23647,23741,[96, 58, 34, 34, 34]), (23857,23903,[30, 15, 45, 15, 368]), (24069,24324,[95, 98, 25, 16, 73]), (24279,24481,[29, 31, 91, 31, 183]), (24490,24501,[57, 64, 6, 70, 247]), (24702,24811,[36, 59, 4, 59, 306]), (24912,25035,[38, 25, 76, 2, 38]), (25124,25147,[96, 46, 50, 96, 197]), (25335,25469,[20, 4, 84, 22, 84]), (25545,25554,[57, 31, 41, 31, 57]), (25756,25896,[51, 15, 24, 15, 281]), (25967,26085,[44, 39, 5, 39, 214]), (26178,26394,[56, 16, 40, 72, 174]), (26391,26443,[9, 5, 4, 5, 27]), (26600,26713,[28, 60, 32, 60, 305]), (26811,26841,[53, 49, 26, 23, 26]), (27023,27184,[54, 5, 99, 5, 5]), (27235,27388,[30, 19, 14, 14, 220]), (27444,27561,[28, 74, 39, 74, 102]), (27655,27700,[91, 36, 43, 36, 79]), (27866,28216,[25, 21, 8, 21, 21]), (28077,28254,[13, 88, 75, 37, 77]), (28289,28413,[75, 61, 9, 9, 311]), (28499,28672,[93, 44, 66, 44, 157]), (28710,28976,[4, 60, 79, 4, 4]), (28922,29028,[59, 57, 68, 57, 57]), (29136,29204,[81, 22, 68, 157, 157]), (29343,29714,[78, 54, 1, 1, 1]), (29554,29873,[18, 70, 15, 58, 70]), (29767,30240,[4, 53, 52, 2, 2]), (29977,30375,[59, 61, 15, 15, 15]), (30187,30595,[28, 10, 32, 28, 32]), (30398,30475,[27, 59, 41, 27, 320]), (30609,30622,[81, 72, 9, 81, 81]), (30822,31211,[91, 8, 55, 8, 8]), (31032,31225,[94, 16, 1, 1, 1]), (31242,31305,[36, 3, 2, 36, 78]), (31453,31905,[13, 11, 39, 39, 39]), (31664,31942,[57, 18, 32, 91, 109]), (31876,32166,[86, 2, 85, 38, 64]), (32086,32484,[66, 3, 28, 3, 3]), (32298,32414,[24, 55, 31, 55, 81]), (32510,32533,[64, 1, 57, 57, 58]), (32720,32917,[73, 11, 49, 49, 49]), (32931,33043,[4, 7, 23, 201, 201]), (33142,33247,[50, 24, 57, 57, 57]), (33355,33392,[44, 52, 58, 6, 6]), (33563,33584,[10, 4, 36, 10, 271]), (33774,34072,[16, 45, 82, 45, 45]), (33985,34266,[7, 35, 89, 7, 7]), (34198,34272,[35, 34, 30, 30, 30]), (34409,34444,[12, 82, 1, 12, 317]), (34618,34661,[2, 53, 17, 128, 128]), (34834,34962,[9, 37, 28, 28, 37]), (35040,35166,[12, 40, 61, 22, 22]), (35253,35308,[39, 87, 49, 87, 87]), (35462,35828,[24, 19, 33, 17, 17]), (35674,35845,[60, 34, 50, 50, 208]), (35888,35985,[11, 89, 78, 78, 78]), (36096,36135,[22, 14, 13, 1, 13]), (36308,36689,[3, 56, 59, 16, 62]), (36519,36657,[89, 41, 94, 89, 94]), (36728,37010,[68, 34, 84, 34, 34]), (36942,37317,[37, 6, 49, 49, 49]), (37153,37309,[18, 35, 36, 18, 35]), (37361,37562,[65, 79, 84, 11, 79]), (37572,38078,[6, 30, 18, 6, 6]), (37784,38011,[81, 29, 6, 70, 81]), (37994,38271,[22, 42, 18, 22, 93]), (38209,38249,[76, 40, 15, 15, 405]), (38416,38523,[46, 48, 23, 21, 23]), (38629,39099,[24, 14, 10, 24, 24]), (38840,38983,[27, 80, 19, 19, 80]), (39049,39059,[89, 6, 77, 6, 7]), (39260,39342,[18, 22, 69, 4, 364])] = true := by decide +kernel
private theorem row1 : PairCeil 39348 40281 :=
  rowSound (s:=211) (t:=210) (n:=187) (e:=123) (B':=39471) (M':=40071) rfl rfl
    (by decide +kernel) (by decide) (by decide) (rowCheck_sound rowC1)
private theorem step1 {m A : ℕ} (tail : Open₁₃ 62912 m A) :
    Open₁₃ 39348 (m+2) (40280+A) :=
  (p5% prefixPair) (B:=39348) (M:=40281) (fun a b l => row1 _ _ _ _ _ a b l)
    ((p8% transferBits) (r:=444) (H:=62912) (by decide +kernel) (by decide)) (by omega) tail

/-! ### Row 2: `62912` bits, stride `337`, 186 cells -/
private noncomputable def rowU2 : ℕ := inv3% 62683 63371
private noncomputable def rowR2 : ℕ := pow3% 337
private noncomputable def rowM2 : ℕ := mask% 63371
private theorem rowC2 : rowCheck 63109 63709 337 187 63371 rowR2 rowM2 rowU2
    [(427,487,[51, 46, 23, 23, 23]), (764,1063,[42, 48, 29, 39, 39]), (1101,1439,[41, 18, 5, 18, 18]), (1438,1635,[48, 96, 29, 48, 81]), (1776,2097,[60, 52, 4, 52, 52]), (2112,2171,[33, 19, 12, 14, 14]), (2449,2721,[36, 56, 43, 43, 56]), (2786,2992,[59, 11, 25, 11, 11]), (3123,3148,[37, 69, 86, 69, 86]), (3462,3532,[57, 93, 5, 57, 299]), (3798,3817,[50, 24, 55, 77, 105]), (4134,4537,[16, 8, 81, 8, 48]), (4471,4474,[25, 88, 93, 35, 35]), (4808,4882,[4, 97, 93, 97, 97]), (5147,5368,[11, 73, 4, 11, 54]), (5482,5574,[88, 85, 6, 67, 69]), (5819,6121,[93, 1, 51, 38, 38]), (6157,6272,[29, 88, 83, 83, 83]), (6493,6835,[92, 73, 5, 5, 5]), (6833,6845,[96, 90, 2, 2, 154]), (7167,7492,[28, 39, 11, 39, 109]), (7504,7606,[15, 93, 72, 15, 15]), (7841,8136,[31, 19, 68, 19, 121]), (8182,8492,[6, 93, 18, 18, 18]), (8515,8586,[80, 68, 4, 80, 80]), (8855,8984,[59, 69, 21, 59, 59]), (9189,9640,[2, 83, 36, 2, 2]), (9526,9809,[63, 55, 28, 28, 53]), (9865,9934,[82, 84, 30, 82, 82]), (10200,10621,[37, 17, 54, 17, 31]), (10542,10593,[73, 60, 91, 73, 73]), (10874,10994,[7, 76, 6, 7, 7]), (11212,11535,[82, 60, 41, 28, 41]), (11548,11573,[22, 67, 45, 67, 67]), (11887,12225,[89, 47, 16, 16, 47]), (12222,12312,[47, 1, 31, 46, 287]), (12561,12628,[23, 17, 82, 17, 17]), (12897,13017,[29, 21, 4, 4, 358]), (13235,13573,[44, 51, 60, 51, 51]), (13570,13745,[9, 51, 48, 9, 48]), (13907,14209,[2, 90, 23, 2, 53]), (14244,14279,[9, 80, 12, 9, 21]), (14581,14817,[40, 58, 5, 101, 101]), (14918,15114,[21, 95, 62, 16, 16]), (15255,15411,[55, 9, 2, 9, 9]), (15592,15703,[20, 75, 65, 20, 95]), (15934,15987,[30, 56, 89, 30, 30]), (16267,16386,[96, 6, 3, 3, 9]), (16603,16660,[73, 13, 47, 13, 13]), (16944,16991,[61, 13, 60, 60, 60]), (17278,17430,[76, 86, 93, 93, 93]), (17614,17749,[46, 20, 10, 10, 46]), (17951,18011,[18, 77, 13, 33, 46]), (18289,18524,[97, 49, 39, 58, 97]), (18626,18735,[53, 10, 77, 131, 175]), (18968,19025,[44, 1, 41, 109, 109]), (19299,19516,[42, 74, 98, 74, 74]), (19636,19651,[29, 71, 19, 29, 276]), (19973,20084,[16, 25, 42, 25, 42]), (20310,20320,[33, 32, 65, 32, 211]), (20649,20651,[28, 87, 17, 76, 76]), (20984,21024,[4, 7, 14, 7, 515]), (21321,21329,[68, 28, 43, 43, 295]), (21658,21752,[58, 29, 19, 29, 246]), (21995,22033,[64, 18, 87, 18, 18]), (22332,22452,[20, 77, 76, 20, 57]), (22670,22931,[15, 19, 53, 19, 38]), (23006,23320,[1, 96, 16, 1, 78]), (23344,23779,[5, 89, 24, 5, 5]), (23680,24014,[34, 30, 68, 4, 34]), (24017,24376,[35, 46, 26, 26, 46]), (24354,24358,[9, 13, 22, 13, 485]), (24696,24890,[48, 8, 40, 5, 297]), (25030,25080,[34, 16, 19, 9, 16]), (25365,25392,[39, 84, 62, 22, 84]), (25702,25849,[90, 94, 71, 71, 111]), (26040,26355,[22, 57, 3, 57, 57]), (26377,26492,[62, 36, 16, 36, 36]), (26720,27069,[40, 7, 5, 40, 45]), (27050,27087,[64, 97, 6, 6, 342]), (27387,27570,[62, 84, 1, 57, 57]), (27726,27824,[73, 39, 30, 34, 73]), (28063,28065,[82, 98, 16, 16, 32]), (28399,28722,[91, 7, 57, 34, 57]), (28738,28854,[38, 52, 48, 52, 52]), (29072,29083,[45, 9, 18, 9, 170]), (29409,29681,[8, 99, 28, 28, 28]), (29746,29876,[27, 67, 22, 51, 51]), (30083,30343,[72, 23, 60, 60, 60]), (30422,30502,[50, 56, 17, 56, 56]), (30757,30872,[86, 37, 60, 27, 86]), (31094,31504,[34, 26, 35, 30, 30]), (31431,31564,[91, 46, 3, 3, 3]), (31770,31789,[95, 51, 52, 51, 95]), (32113,32312,[89, 58, 28, 89, 89]), (32442,32464,[25, 53, 88, 88, 141]), (32779,32832,[46, 1, 47, 47, 199]), (33116,33121,[20, 99, 79, 21, 242]), (33453,33587,[8, 48, 74, 8, 265]), (33790,33914,[14, 9, 30, 9, 9]), (34127,34262,[24, 73, 53, 69, 69]), (34465,34466,[30, 5, 12, 12, 12]), (34803,35227,[62, 31, 42, 3, 31]), (35138,35163,[19, 44, 63, 44, 173]), (35478,35501,[31, 23, 13, 199, 199]), (35815,35841,[21, 54, 33, 1, 21]), (36150,36415,[61, 20, 3, 61, 145]), (36486,36624,[11, 84, 94, 87, 121]), (36825,37058,[46, 92, 48, 46, 105]), (37160,37265,[35, 51, 37, 37, 304]), (37497,37589,[35, 96, 61, 61, 122]), (37834,37937,[94, 69, 29, 29, 163]), (38172,38320,[45, 3, 17, 45, 45]), (38508,38815,[30, 49, 94, 49, 68]), (38845,39042,[30, 95, 51, 30, 30]), (39183,39270,[37, 40, 69, 37, 126]), (39519,39522,[71, 23, 38, 48, 119]), (39857,40059,[19, 21, 93, 21, 21]), (40193,40217,[2, 61, 78, 61, 228]), (40530,40830,[13, 21, 80, 59, 59]), (40867,41198,[32, 39, 61, 32, 32]), (41204,41284,[25, 66, 41, 13, 41]), (41541,41668,[48, 98, 94, 9, 201]), (41879,42058,[36, 62, 66, 62, 62]), (42215,42549,[13, 11, 36, 36, 95]), (42553,42677,[31, 76, 77, 76, 82]), (42890,43013,[46, 40, 88, 149, 149]), (43226,43353,[50, 40, 30, 10, 10]), (43563,43879,[1, 62, 81, 33, 62]), (43902,43915,[24, 2, 89, 89, 89]), (44241,44465,[54, 23, 77, 23, 54]), (44576,44876,[89, 65, 38, 38, 38]), (44911,44933,[21, 85, 64, 85, 249]), (45249,45589,[40, 34, 20, 20, 60]), (45585,45929,[54, 91, 6, 6, 48]), (45926,45953,[41, 82, 5, 41, 211]), (46259,46528,[1, 62, 95, 78, 78]), (46596,46720,[59, 61, 15, 37, 37]), (46933,47050,[7, 44, 89, 47, 172]), (47275,47551,[89, 53, 72, 36, 53]), (47611,47756,[84, 50, 65, 19, 50]), (47948,47955,[60, 71, 26, 71, 71]), (48281,48499,[35, 53, 9, 9, 35]), (48618,48651,[88, 61, 43, 61, 88]), (48955,49277,[36, 21, 25, 25, 25]), (49295,49386,[37, 60, 54, 37, 54]), (49632,49757,[95, 42, 36, 95, 95]), (49966,50057,[6, 4, 23, 23, 183]), (50304,50467,[19, 70, 72, 72, 72]), (50641,50923,[69, 61, 42, 19, 88]), (50978,51194,[28, 54, 4, 4, 268]), (51316,51365,[87, 53, 45, 42, 100]), (51651,51665,[80, 75, 27, 27, 86]), (51989,52281,[84, 3, 65, 3, 131]), (52327,52412,[13, 2, 60, 15, 15]), (52662,52687,[75, 88, 41, 88, 194]), (53002,53264,[42, 38, 34, 38, 38]), (53336,53571,[41, 55, 31, 31, 31]), (53673,53884,[19, 75, 41, 75, 169]), (54012,54230,[88, 84, 36, 84, 84]), (54347,54362,[61, 46, 57, 57, 57]), (54684,54738,[1, 26, 27, 25, 26]), (55023,55069,[49, 42, 78, 42, 202]), (55359,55505,[77, 85, 20, 77, 148]), (55695,55883,[54, 85, 45, 31, 54]), (56034,56273,[55, 52, 69, 69, 69]), (56370,56415,[77, 30, 36, 36, 36]), (56706,57010,[54, 91, 89, 1, 1]), (57044,57051,[10, 7, 41, 41, 41]), (57380,57533,[25, 62, 20, 25, 25]), (57718,58025,[17, 66, 71, 66, 66]), (58055,58089,[44, 50, 13, 44, 57]), (58397,58769,[31, 11, 26, 57, 57]), (58731,58869,[14, 37, 8, 29, 29]), (59065,59366,[19, 23, 27, 23, 196]), (59403,59654,[55, 96, 76, 55, 55]), (59744,59853,[19, 50, 53, 19, 34]), (60077,60099,[47, 14, 92, 92, 92]), (60413,60458,[7, 98, 63, 105, 105]), (60751,61080,[4, 60, 57, 6, 60]), (61087,61340,[30, 34, 98, 27, 30]), (61424,61455,[42, 81, 93, 93, 93]), (61761,61891,[32, 77, 45, 32, 45]), (62101,62480,[1, 38, 11, 1, 140]), (62438,62629,[42, 48, 23, 23, 121]), (62773,62795,[97, 34, 32, 34, 34])] = true := by decide +kernel
private theorem row2 : PairCeil 62912 64045 :=
  rowSound (s:=337) (t:=336) (n:=187) (e:=197) (B':=63109) (M':=63709) rfl rfl
    (by decide +kernel) (by decide) (by decide) (rowCheck_sound rowC2)
private theorem step2 {m A : ℕ} (tail : Open₁₃ 100378 m A) :
    Open₁₃ 62912 (m+2) (64044+A) :=
  (p5% prefixPair) (B:=62912) (M:=64045) (fun a b l => row2 _ _ _ _ _ a b l)
    ((p8% transferBits) (r:=70) (H:=100378) (by decide +kernel) (by decide)) (by omega) tail

/-! ### Row 3: `100378` bits, stride `616`, 162 cells -/
private noncomputable def rowU3 : ℕ := inv3% 99793 100721
private noncomputable def rowR3 : ℕ := pow3% 616
private noncomputable def rowM3 : ℕ := mask% 100721
private theorem rowC3 : rowCheck 100738 101338 616 163 100721 rowR3 rowM3 rowU3
    [(948,1283,[28, 51, 23, 28, 51]), (1562,1691,[30, 67, 16, 16, 16]), (2179,2485,[19, 3, 94, 60, 60]), (2794,2844,[32, 6, 20, 20, 20]), (3410,3530,[57, 38, 8, 38, 160]), (4028,4194,[78, 2, 83, 83, 83]), (4642,5118,[10, 3, 13, 3, 13]), (5259,5625,[4, 2, 64, 60, 64]), (5875,6107,[58, 50, 65, 65, 65]), (6490,6593,[38, 64, 65, 64, 64]), (7107,7378,[12, 49, 85, 36, 85]), (7724,7984,[1, 26, 52, 26, 88]), (8339,8551,[54, 59, 41, 28, 41]), (8956,9025,[70, 87, 22, 87, 87]), (9570,9677,[40, 17, 51, 28, 51]), (10191,10233,[82, 51, 48, 82, 82]), (10802,10917,[42, 68, 79, 42, 42]), (11418,11607,[49, 88, 31, 49, 49]), (12034,12290,[79, 18, 77, 18, 18]), (12651,12736,[43, 64, 38, 43, 43]), (13269,13618,[11, 43, 88, 11, 11]), (13887,13909,[47, 67, 38, 38, 38]), (14498,14599,[43, 31, 92, 92, 235]), (15115,15123,[37, 25, 62, 16, 25]), (15733,16035,[15, 2, 23, 2, 2]), (16349,16485,[2, 92, 90, 2, 16]), (16964,16980,[47, 56, 12, 56, 91]), (17581,17886,[17, 51, 19, 17, 138]), (18195,18240,[1, 25, 24, 1, 24]), (18810,18936,[46, 21, 72, 46, 46]), (19426,19637,[26, 74, 4, 4, 4]), (20043,20352,[28, 52, 46, 28, 28]), (20658,20812,[29, 84, 83, 83, 126]), (21274,21400,[43, 60, 92, 60, 60]), (21890,22039,[85, 62, 42, 62, 136]), (22506,22563,[69, 1, 33, 34, 281]), (23123,23295,[79, 12, 96, 12, 91]), (23745,23748,[27, 78, 17, 78, 279]), (24354,24470,[92, 25, 35, 86, 215]), (24970,24980,[84, 29, 55, 55, 287]), (25587,25660,[12, 19, 78, 78, 78]), (26202,26208,[25, 49, 24, 49, 259]), (26819,27000,[47, 36, 4, 48, 83]), (27435,27585,[14, 68, 59, 56, 229]), (28052,28183,[9, 72, 28, 9, 72]), (28667,28670,[98, 32, 64, 32, 213]), (29283,29288,[10, 3, 47, 10, 10]), (29898,29969,[15, 13, 2, 2, 359]), (30514,30688,[14, 3, 60, 14, 255]), (31130,31185,[60, 35, 30, 30, 252]), (31747,31766,[23, 37, 60, 18, 71]), (32364,32371,[85, 78, 48, 48, 85]), (32979,33012,[23, 88, 70, 23, 88]), (33598,33827,[82, 5, 39, 41, 41]), (34210,34236,[87, 72, 5, 5, 5]), (34827,34942,[3, 57, 92, 3, 92]), (35446,35455,[20, 89, 99, 89, 99]), (36058,36402,[42, 4, 29, 21, 21]), (36677,36725,[41, 3, 16, 3, 49]), (37290,37318,[60, 6, 27, 27, 33]), (37906,38080,[72, 76, 10, 76, 76]), (38523,38689,[2, 63, 48, 63, 63]), (39138,39149,[98, 71, 50, 95, 170]), (39754,39943,[63, 20, 21, 11, 31]), (40371,40694,[56, 24, 60, 24, 60]), (40986,41014,[88, 69, 94, 94, 163]), (41602,41932,[73, 41, 16, 41, 41]), (42218,42476,[88, 3, 8, 3, 91]), (42836,43203,[2, 13, 60, 48, 61]), (43450,43691,[2, 30, 73, 73, 177]), (44066,44070,[50, 12, 38, 38, 248]), (44682,44769,[48, 27, 23, 23, 50]), (45298,45538,[86, 64, 30, 20, 30]), (45916,46112,[59, 70, 82, 82, 82]), (46530,46837,[63, 48, 37, 48, 48]), (47153,47501,[27, 47, 8, 8, 8]), (47763,48007,[77, 38, 53, 77, 77]), (48378,48457,[98, 75, 23, 23, 231]), (48995,49387,[47, 75, 37, 10, 10]), (49610,49820,[28, 84, 73, 73, 73]), (50227,50268,[5, 55, 67, 5, 178]), (50845,51025,[42, 41, 61, 42, 84]), (51460,51469,[2, 99, 64, 2, 62]), (52076,52319,[33, 68, 25, 25, 42]), (52690,52898,[26, 15, 41, 26, 69]), (53306,53310,[72, 23, 95, 11, 118]), (53923,54290,[15, 19, 48, 19, 19]), (54538,54599,[47, 40, 7, 40, 319]), (55154,55433,[63, 72, 99, 36, 36]), (55770,55911,[4, 99, 47, 47, 163]), (56387,56601,[43, 86, 89, 43, 67]), (57003,57202,[16, 28, 44, 12, 196]), (57618,57926,[31, 17, 41, 17, 41]), (58238,58414,[62, 20, 40, 20, 169]), (58850,58860,[18, 9, 5, 5, 18]), (59466,59811,[22, 68, 33, 22, 90]), (60082,60161,[2, 67, 22, 2, 422]), (60698,60922,[9, 59, 53, 9, 53]), (61314,61539,[45, 3, 84, 45, 111]), (61931,61967,[9, 64, 27, 27, 167]), (62546,62835,[8, 59, 26, 33, 59]), (63162,63179,[80, 26, 63, 63, 257]), (63778,63941,[54, 77, 53, 10, 66]), (64399,64597,[53, 17, 23, 17, 17]), (65010,65383,[11, 37, 48, 11, 103]), (65627,65816,[38, 62, 95, 62, 62]), (66242,66444,[47, 39, 70, 70, 70]), (66858,66895,[79, 16, 92, 92, 92]), (67477,67515,[72, 44, 16, 72, 128]), (68090,68430,[82, 57, 17, 33, 33]), (68706,68802,[57, 73, 95, 11, 11]), (69322,69324,[77, 82, 95, 82, 82]), (69938,69965,[10, 77, 82, 5, 98]), (70554,70566,[19, 38, 21, 19, 395]), (71170,71321,[43, 31, 92, 31, 31]), (71786,71822,[20, 55, 10, 10, 87]), (72402,72477,[21, 30, 74, 21, 355]), (73023,73093,[72, 11, 77, 72, 77]), (73637,73828,[36, 50, 13, 36, 115]), (74250,74325,[99, 87, 31, 87, 145]), (74866,75188,[17, 73, 1, 17, 17]), (75482,75560,[8, 18, 12, 6, 12]), (76099,76204,[39, 69, 15, 15, 224]), (76716,76869,[74, 19, 44, 25, 44]), (77330,77374,[63, 92, 8, 63, 123]), (77947,77964,[38, 57, 45, 29, 38]), (78563,78651,[16, 4, 46, 4, 245]), (79178,79256,[76, 91, 10, 10, 86]), (79794,79912,[79, 86, 7, 7, 196]), (80412,80548,[33, 93, 15, 15, 33]), (81027,81270,[59, 33, 92, 19, 33]), (81642,81862,[27, 8, 59, 27, 27]), (82259,82404,[75, 85, 25, 75, 75]), (82874,83110,[51, 54, 83, 33, 33]), (83491,83800,[37, 6, 67, 67, 67]), (84107,84259,[70, 54, 66, 12, 66]), (84723,85157,[9, 20, 21, 9, 21]), (85340,85568,[39, 71, 43, 62, 71]), (85955,85995,[79, 24, 17, 79, 79]), (86571,86798,[82, 43, 2, 43, 84]), (87189,87333,[11, 12, 1, 200, 212]), (87802,88090,[59, 18, 77, 58, 66]), (88418,88559,[55, 5, 14, 5, 5]), (89036,89160,[64, 52, 69, 64, 93]), (89653,89674,[92, 11, 85, 92, 222]), (90266,90471,[26, 85, 83, 26, 26]), (90882,90892,[96, 39, 10, 39, 135]), (91498,91581,[86, 58, 96, 22, 250]), (92114,92428,[62, 30, 40, 10, 30]), (92730,92923,[29, 33, 65, 29, 242]), (93346,93575,[17, 67, 83, 17, 17]), (93964,94410,[20, 28, 47, 20, 20]), (94581,94857,[32, 26, 59, 91, 91]), (95197,95471,[10, 5, 59, 5, 5]), (95810,95977,[93, 42, 92, 42, 42]), (96427,96576,[87, 7, 94, 44, 87]), (97043,97394,[3, 21, 56, 21, 21]), (97659,97706,[38, 18, 13, 18, 20]), (98275,98511,[98, 40, 23, 23, 138]), (98891,98998,[40, 12, 20, 20, 40]), (99506,99601,[31, 85, 33, 33, 33]), (100122,100160,[37, 96, 19, 37, 59])] = true := by decide +kernel
private theorem row3 : PairCeil 100378 101953 :=
  rowSound (s:=616) (t:=615) (n:=163) (e:=360) (B':=100738) (M':=101338) rfl rfl
    (by decide +kernel) (by decide) (by decide) (rowCheck_sound rowC3)
private theorem step3 {m A : ℕ} (tail : Open₁₃ 160020 m A) :
    Open₁₃ 100378 (m+2) (101952+A) :=
  (p5% prefixPair) (B:=100378) (M:=101953) (fun a b l => row3 _ _ _ _ _ a b l)
    ((p8% transferBits) (r:=1509) (H:=160020) (by decide +kernel) (by decide)) (by omega) tail

/-! ### Row 4: `160020` bits, stride `982`, 162 cells -/
private noncomputable def rowU4 : ℕ := inv3% 159085 161711
private noncomputable def rowR4 : ℕ := pow3% 982
private noncomputable def rowM4 : ℕ := mask% 161711
private theorem rowC4 : rowCheck 160594 162694 982 163 161711 rowR4 rowM4 rowU4
    [(1511,1630,[202, 257, 98, 637, 637]), (2492,3024,[30, 253, 59, 253, 705]), (3474,4263,[47, 234, 113, 234, 528]), (4460,5155,[41, 18, 198, 41, 943]), (5442,5718,[7, 30, 203, 235, 488]), (6420,6557,[188, 153, 284, 20, 264]), (7403,9141,[278, 10, 7, 10, 10]), (8385,8646,[17, 304, 163, 412, 412]), (9366,9843,[124, 38, 131, 38, 1129]), (10348,10715,[173, 217, 178, 217, 217]), (11330,12306,[173, 49, 24, 2, 49]), (12313,12644,[259, 269, 93, 273, 583]), (13297,13585,[250, 140, 162, 379, 474]), (14276,14334,[26, 272, 38, 42, 1019]), (15258,15279,[253, 145, 47, 300, 436]), (16243,16294,[100, 142, 36, 36, 831]), (17222,17741,[245, 165, 183, 245, 245]), (18207,18374,[85, 139, 33, 85, 543]), (19188,19229,[105, 119, 148, 14, 1161]), (20170,21197,[87, 35, 278, 35, 192]), (21152,21641,[283, 32, 267, 13, 13]), (22132,22166,[127, 223, 154, 154, 1325]), (23114,23443,[61, 153, 92, 45, 61]), (24097,24969,[307, 152, 157, 152, 152]), (25080,25657,[312, 60, 177, 312, 647]), (26060,27578,[94, 51, 10, 84, 94]), (27043,27900,[216, 306, 110, 262, 306]), (28024,28166,[196, 59, 177, 177, 1061]), (29006,29094,[150, 163, 321, 75, 75]), (29988,30754,[244, 275, 213, 239, 244]), (30971,31422,[14, 190, 76, 190, 835]), (31952,32891,[10, 132, 76, 66, 305]), (32936,34235,[192, 73, 15, 73, 205]), (33916,34390,[341, 9, 34, 34, 375]), (34900,35208,[34, 54, 274, 637, 637]), (35880,35995,[16, 18, 244, 18, 931]), (36862,38005,[91, 2, 36, 2, 65]), (37844,38785,[12, 170, 1, 1, 255]), (38826,39676,[263, 189, 173, 44, 50]), (39808,40727,[1, 60, 242, 395, 395]), (40790,40986,[85, 237, 86, 51, 870]), (41772,41815,[300, 24, 103, 6, 1443]), (42754,43450,[177, 260, 257, 193, 193]), (43736,44138,[223, 4, 70, 4, 456]), (44718,45494,[52, 303, 94, 65, 65]), (45703,46381,[61, 214, 60, 61, 856]), (46682,47082,[13, 134, 80, 134, 1229]), (47665,48440,[263, 61, 101, 101, 624]), (48646,49129,[98, 124, 126, 126, 350]), (49628,49660,[321, 201, 169, 490, 670]), (50610,50726,[82, 279, 252, 268, 279]), (51592,51844,[47, 71, 183, 71, 1284]), (52576,52925,[134, 259, 121, 134, 394]), (53556,54675,[221, 316, 68, 68, 158]), (54539,54700,[56, 7, 162, 168, 1502]), (55522,55823,[41, 296, 114, 103, 814]), (56502,56527,[15, 140, 233, 490, 1175]), (57484,57612,[276, 285, 318, 285, 667]), (58467,58527,[330, 98, 297, 330, 370]), (59448,59459,[230, 76, 5, 87, 87]), (60430,61848,[301, 63, 20, 63, 126]), (61414,62372,[55, 223, 339, 132, 222]), (62394,62710,[142, 346, 254, 346, 346]), (63376,64129,[191, 271, 117, 149, 191]), (64358,64728,[94, 92, 208, 94, 102]), (65343,65544,[169, 341, 54, 11, 54]), (66322,66348,[325, 277, 64, 64, 928]), (67304,67531,[91, 296, 138, 40, 178]), (68286,68564,[229, 117, 195, 195, 1076]), (69268,69742,[263, 38, 275, 332, 529]), (70252,71020,[34, 104, 181, 104, 104]), (71232,71378,[309, 231, 222, 309, 590]), (72214,72218,[268, 141, 182, 268, 1213]), (73196,74015,[344, 33, 245, 212, 431]), (74180,74806,[144, 44, 284, 91, 144]), (75160,75206,[260, 249, 314, 65, 1085]), (76144,76329,[252, 273, 289, 33, 142]), (77125,77221,[338, 23, 93, 338, 600]), (78115,78293,[46, 139, 198, 46, 466]), (79089,80246,[241, 1, 53, 242, 242]), (80070,80871,[94, 93, 157, 410, 410]), (81052,81227,[341, 60, 281, 60, 993]), (82043,83038,[70, 329, 112, 70, 325]), (83016,83727,[342, 111, 240, 240, 342]), (83998,84053,[124, 75, 292, 458, 458]), (84980,85121,[217, 75, 263, 263, 536]), (85963,86454,[133, 239, 113, 30, 133]), (86945,88163,[90, 278, 12, 60, 90]), (87926,88099,[315, 69, 167, 426, 426]), (88908,89925,[191, 306, 68, 191, 191]), (89896,90761,[117, 221, 340, 117, 340]), (90872,91542,[14, 292, 42, 202, 668]), (91854,91936,[258, 100, 18, 258, 1324]), (92837,92884,[13, 56, 11, 56, 322]), (93818,93964,[341, 270, 154, 252, 341]), (94800,95907,[167, 135, 177, 177, 271]), (95783,95831,[22, 180, 235, 90, 216]), (96764,96799,[31, 104, 188, 104, 1042]), (97747,97855,[221, 209, 85, 413, 727]), (98728,99542,[74, 326, 96, 120, 120]), (99711,99827,[76, 189, 304, 76, 113]), (100694,100881,[253, 204, 193, 253, 328]), (101674,102026,[121, 332, 194, 253, 332]), (102657,102794,[131, 339, 198, 131, 428]), (103638,104196,[78, 195, 303, 78, 117]), (104620,104720,[190, 110, 280, 256, 486]), (105603,106176,[179, 223, 107, 103, 179]), (106584,107159,[188, 132, 75, 283, 283]), (107568,107893,[15, 21, 68, 68, 226]), (108549,108899,[156, 42, 65, 42, 42]), (109531,109557,[33, 183, 316, 316, 1031]), (110514,110667,[4, 223, 186, 432, 432]), (111494,111923,[50, 117, 307, 495, 560]), (112479,112751,[10, 98, 274, 274, 612]), (113459,113604,[37, 54, 325, 62, 1406]), (114442,115066,[67, 205, 299, 35, 67]), (115422,115519,[336, 266, 232, 220, 266]), (116404,117042,[192, 22, 243, 243, 243]), (117386,118183,[88, 294, 35, 286, 286]), (118368,118955,[23, 299, 66, 66, 682]), (119350,119855,[129, 286, 347, 129, 347]), (120332,120786,[44, 84, 346, 570, 570]), (121315,121467,[138, 101, 49, 272, 272]), (122299,123244,[167, 140, 49, 331, 373]), (123278,124342,[8, 195, 252, 8, 359]), (124263,124269,[79, 252, 233, 79, 733]), (125242,125362,[48, 309, 7, 743, 791]), (126227,126719,[183, 23, 168, 168, 493]), (127206,128025,[20, 55, 321, 210, 489]), (128189,129266,[26, 128, 61, 13, 13]), (129170,129467,[80, 311, 61, 80, 609]), (130152,130248,[309, 206, 155, 309, 773]), (131136,132106,[307, 97, 65, 210, 210]), (132116,133213,[58, 233, 251, 197, 197]), (133102,133557,[154, 8, 243, 154, 242]), (134084,134178,[145, 107, 4, 107, 661]), (135064,135516,[56, 78, 316, 316, 316]), (136048,136210,[94, 159, 78, 376, 376]), (137026,137406,[14, 52, 2, 2, 39]), (138011,138500,[87, 345, 168, 142, 145]), (138991,139399,[21, 167, 221, 360, 835]), (139973,140300,[15, 37, 91, 37, 543]), (140954,141811,[189, 46, 14, 189, 711]), (141937,142363,[238, 217, 262, 42, 430]), (142918,143700,[156, 191, 208, 156, 156]), (143900,144686,[162, 236, 118, 118, 524]), (144882,145386,[27, 219, 146, 219, 219]), (145865,145952,[306, 315, 208, 143, 471]), (146847,147876,[303, 132, 180, 132, 224]), (147830,148847,[201, 54, 76, 54, 390]), (148811,149610,[216, 101, 213, 101, 443]), (149792,149944,[242, 282, 155, 155, 970]), (150774,151333,[317, 128, 16, 89, 89]), (151756,152298,[194, 269, 171, 269, 269]), (152739,153370,[119, 273, 257, 5, 735]), (153721,154671,[340, 20, 193, 193, 193]), (154702,155348,[171, 88, 225, 225, 241]), (155684,156255,[264, 16, 10, 538, 538]), (156666,156707,[110, 55, 102, 55, 251]), (157649,157753,[280, 147, 211, 147, 215]), (158630,159007,[24, 143, 84, 227, 280]), (159612,160121,[308, 62, 28, 123, 836])] = true := by decide +kernel
private theorem row4 : PairCeil 160020 163675 :=
  rowSound (s:=982) (t:=981) (n:=163) (e:=574) (B':=160594) (M':=162694) rfl rfl
    (by decide +kernel) (by decide) (by decide) (rowCheck_sound rowC4)
private theorem step4 {m A : ℕ} (tail : Open₁₃ 255770 m A) :
    Open₁₃ 160020 (m+2) (163674+A) :=
  (p5% prefixPair) (B:=160020) (M:=163675) (fun a b l => row4 _ _ _ _ _ a b l)
    ((p8% transferBits) (r:=1069) (H:=255770) (by decide +kernel) (by decide)) (by omega) tail

/-! ### Row 5: `255770` bits, stride `1802`, 141 cells -/
private noncomputable def rowU5 : ℕ := inv3% 254083 257121
private noncomputable def rowR5 : ℕ := pow3% 1802
private noncomputable def rowM5 : ℕ := mask% 257121
private theorem rowC5 : rowCheck 256824 258924 1802 142 257121 rowR5 rowM5 rowU5
    [(2742,3252,[15, 185, 9, 342, 342]), (4546,5259,[149, 131, 159, 131, 805]), (6346,6608,[177, 97, 234, 307, 307]), (8150,8595,[171, 277, 203, 171, 737]), (9950,10028,[270, 246, 149, 184, 1048]), (11752,12688,[109, 83, 178, 109, 192]), (13556,14423,[209, 221, 290, 221, 221]), (15356,15607,[41, 11, 139, 30, 128]), (17158,17636,[1, 206, 240, 240, 883]), (18963,19320,[69, 35, 101, 3, 3]), (20762,20815,[324, 338, 236, 120, 985]), (22565,22574,[103, 138, 83, 23, 606]), (24366,24504,[94, 306, 58, 24, 306]), (26172,26456,[346, 51, 152, 346, 580]), (27970,28523,[256, 166, 65, 47, 213]), (29772,30510,[139, 119, 207, 139, 732]), (31574,31928,[149, 6, 14, 198, 267]), (33377,33574,[242, 192, 296, 192, 268]), (35182,35541,[10, 5, 105, 5, 389]), (36980,37005,[139, 290, 292, 139, 524]), (38782,39408,[121, 232, 135, 121, 286]), (40587,40641,[99, 291, 9, 265, 364]), (42386,42567,[51, 205, 207, 51, 1144]), (44189,45324,[298, 36, 112, 112, 112]), (45992,46659,[291, 119, 20, 37, 806]), (47795,48074,[161, 96, 238, 584, 584]), (49596,49896,[93, 161, 178, 93, 266]), (51397,52246,[132, 202, 348, 117, 117]), (53200,53281,[140, 102, 81, 140, 361]), (55000,55475,[29, 196, 19, 381, 587]), (56802,57365,[214, 139, 94, 499, 499]), (58605,58609,[28, 54, 278, 278, 363]), (60408,60620,[162, 74, 321, 321, 847]), (62210,62263,[197, 178, 103, 153, 256]), (64011,64364,[150, 314, 171, 150, 171]), (65820,66103,[72, 310, 131, 312, 932]), (67615,67742,[41, 231, 39, 41, 706]), (69416,70293,[148, 194, 76, 76, 693]), (71218,71331,[77, 331, 116, 116, 808]), (73020,73312,[104, 98, 79, 62, 545]), (74822,76357,[92, 68, 118, 68, 92]), (76625,76854,[280, 334, 176, 280, 315]), (78426,79574,[71, 313, 119, 119, 154]), (80228,81051,[155, 161, 149, 6, 167]), (82031,82353,[198, 224, 209, 224, 289]), (83836,84233,[301, 263, 132, 132, 760]), (85637,86002,[306, 200, 231, 383, 383]), (87436,87794,[145, 37, 260, 260, 329]), (89241,89464,[13, 210, 150, 173, 532]), (91041,91384,[162, 101, 80, 485, 544]), (92843,93077,[266, 152, 154, 438, 438]), (94645,94881,[290, 100, 196, 100, 525]), (96448,97577,[204, 80, 90, 146, 336]), (98249,98664,[291, 76, 232, 43, 43]), (100053,101440,[31, 252, 114, 83, 139]), (101853,102203,[65, 194, 106, 31, 1065]), (103654,103730,[223, 67, 98, 223, 649]), (105457,106186,[337, 100, 150, 187, 337]), (107258,107570,[29, 169, 197, 66, 512]), (109060,110044,[10, 56, 18, 56, 942]), (110862,111536,[88, 271, 44, 44, 918]), (112665,112826,[178, 27, 315, 211, 211]), (114467,114888,[49, 261, 19, 442, 900]), (116268,116629,[223, 175, 257, 469, 469]), (118070,118602,[253, 14, 277, 100, 763]), (119872,119996,[287, 70, 313, 146, 600]), (121674,121857,[225, 124, 106, 256, 1061]), (123476,124031,[226, 151, 36, 151, 783]), (125278,125412,[37, 141, 253, 37, 1453]), (127081,127139,[22, 179, 301, 271, 271]), (128885,129515,[129, 136, 282, 136, 516]), (130684,130779,[33, 86, 261, 261, 316]), (132487,133066,[275, 49, 188, 188, 279]), (134289,134504,[174, 132, 93, 38, 38]), (136090,137174,[100, 33, 17, 362, 362]), (137892,138159,[34, 144, 110, 30, 34]), (139694,140058,[42, 169, 69, 27, 968]), (141499,141731,[21, 115, 157, 157, 602]), (143298,143650,[97, 10, 149, 19, 1275]), (145100,145631,[330, 160, 89, 330, 419]), (146905,147618,[71, 276, 258, 187, 276]), (148704,149495,[75, 152, 253, 301, 301]), (150506,150676,[212, 278, 126, 278, 745]), (152308,152608,[110, 12, 31, 31, 1430]), (154110,154148,[129, 202, 41, 202, 1022]), (155912,156986,[222, 40, 70, 70, 314]), (157715,158934,[61, 226, 3, 74, 226]), (159516,159572,[27, 103, 127, 27, 1374]), (161320,162002,[67, 19, 312, 19, 336]), (163120,163156,[57, 115, 50, 57, 257]), (164922,165676,[248, 341, 3, 248, 496]), (166727,166790,[32, 349, 166, 17, 349]), (168526,168536,[149, 157, 161, 378, 550]), (170328,171161,[271, 319, 346, 110, 110]), (172130,172299,[132, 120, 53, 86, 86]), (173933,174520,[110, 164, 200, 182, 429]), (175734,176114,[92, 141, 225, 302, 490]), (177538,177662,[40, 78, 292, 40, 193]), (179338,179806,[47, 198, 41, 441, 483]), (181140,181304,[159, 298, 39, 39, 517]), (182945,183159,[2, 279, 267, 279, 582]), (184746,184889,[125, 286, 72, 168, 197]), (186550,187349,[85, 37, 99, 264, 595]), (188348,188957,[255, 106, 165, 154, 255]), (190152,190239,[106, 79, 299, 299, 644]), (191952,192069,[151, 311, 220, 46, 311]), (193754,194098,[29, 20, 164, 106, 115]), (195560,195621,[155, 19, 151, 434, 999]), (197359,198245,[188, 190, 247, 59, 188]), (199162,199466,[237, 245, 35, 237, 237]), (200963,202096,[321, 100, 228, 75, 100]), (202765,202848,[296, 347, 231, 296, 740]), (204567,205162,[5, 119, 43, 119, 414]), (206375,207265,[40, 320, 63, 275, 440]), (208176,208562,[199, 121, 128, 526, 610]), (209974,210658,[276, 43, 48, 43, 358]), (211775,212618,[314, 249, 198, 29, 258]), (213576,213971,[167, 239, 94, 239, 239]), (215379,215549,[123, 307, 153, 153, 407]), (217180,217335,[279, 310, 28, 379, 486]), (218982,219656,[182, 60, 252, 252, 252]), (220784,221063,[156, 63, 168, 63, 1164]), (222588,222720,[279, 49, 1, 535, 1024]), (224388,225010,[216, 261, 277, 45, 216]), (226190,227052,[109, 269, 18, 112, 405]), (227992,228404,[99, 46, 232, 46, 207]), (229794,230220,[166, 156, 123, 156, 156]), (231596,232028,[262, 20, 270, 20, 341]), (233399,233445,[165, 23, 145, 156, 316]), (235202,235448,[246, 86, 29, 415, 415]), (237004,237139,[173, 341, 47, 341, 394]), (238805,239271,[140, 82, 160, 160, 275]), (240608,240646,[177, 74, 97, 74, 109]), (242409,242508,[246, 223, 36, 395, 959]), (244210,244275,[338, 60, 65, 60, 1068]), (246013,246285,[36, 275, 171, 143, 275]), (247814,247860,[284, 9, 172, 288, 440]), (249617,250587,[51, 85, 262, 85, 122]), (251419,251904,[17, 247, 310, 247, 408]), (253223,254061,[110, 187, 13, 13, 862]), (255022,255090,[13, 190, 237, 230, 230])] = true := by decide +kernel
private theorem row5 : PairCeil 255770 260725 :=
  rowSound (s:=1802) (t:=1801) (n:=142) (e:=1054) (B':=256824) (M':=258924) rfl rfl
    (by decide +kernel) (by decide) (by decide) (rowCheck_sound rowC5)
private theorem step5 {m A : ℕ} (tail : Open₁₃ 408294 m A) :
    Open₁₃ 255770 (m+2) (260724+A) :=
  (p5% prefixPair) (B:=255770) (M:=260725) (fun a b l => row5 _ _ _ _ _ a b l)
    ((p8% transferBits) (r:=1148) (H:=408294) (by decide +kernel) (by decide)) (by omega) tail

/-! ### Row 6: `408294` bits, stride `3293`, 123 cells -/
private noncomputable def rowU6 : ℕ := inv3% 405040 409026
private noncomputable def rowR6 : ℕ := pow3% 3293
private noncomputable def rowM6 : ℕ := mask% 409026
private theorem rowC6 : rowCheck 410220 412320 3293 124 409026 rowR6 rowM6 rowU6
    [(5183,6060,[40, 159, 67, 40, 217]), (8474,8545,[174, 103, 117, 103, 103]), (11768,12055,[78, 98, 125, 10, 1009]), (15060,15192,[121, 287, 124, 166, 577]), (18353,19392,[286, 132, 187, 73, 286]), (21652,21843,[94, 78, 282, 78, 320]), (24939,25482,[284, 152, 218, 173, 218]), (28233,28609,[55, 339, 338, 55, 311]), (31525,31658,[79, 258, 204, 204, 684]), (34820,35483,[251, 64, 344, 251, 251]), (38115,38645,[272, 23, 261, 23, 685]), (41406,41767,[349, 171, 108, 108, 171]), (44697,44731,[167, 339, 316, 18, 316]), (47992,48252,[48, 190, 47, 190, 254]), (51285,51642,[302, 225, 22, 255, 257]), (54577,54712,[194, 173, 151, 345, 634]), (57869,58018,[268, 83, 289, 268, 889]), (61165,61769,[144, 85, 41, 507, 507]), (64455,64489,[265, 151, 264, 151, 264]), (67749,68210,[133, 142, 237, 340, 555]), (71041,71129,[248, 126, 153, 122, 248]), (74334,74609,[169, 339, 327, 12, 181]), (77628,77635,[136, 35, 113, 559, 998]), (80922,81926,[154, 61, 122, 61, 209]), (84216,85096,[280, 158, 108, 155, 155]), (87512,87813,[45, 115, 265, 167, 265]), (90802,90975,[93, 143, 347, 215, 347]), (94093,95514,[186, 35, 117, 10, 186]), (97385,97648,[113, 204, 209, 113, 204]), (100678,101211,[173, 174, 232, 147, 524]), (103971,104544,[133, 13, 166, 13, 214]), (107268,107395,[17, 43, 272, 6, 272]), (110557,110744,[5, 219, 214, 559, 559]), (113850,113962,[308, 50, 97, 50, 1132]), (117149,118340,[84, 38, 135, 38, 562]), (120436,120684,[89, 255, 245, 245, 406]), (123733,124554,[173, 223, 115, 19, 173]), (127022,127283,[20, 216, 224, 20, 999]), (130315,130519,[310, 4, 153, 27, 130]), (133609,133686,[313, 53, 308, 313, 737]), (136902,138210,[119, 87, 144, 206, 231]), (140201,140326,[298, 338, 40, 223, 561]), (143487,144920,[43, 72, 246, 43, 246]), (146780,147291,[192, 319, 175, 333, 516]), (150073,150105,[192, 292, 103, 292, 897]), (153366,153652,[342, 171, 17, 17, 932]), (156659,157151,[187, 224, 12, 12, 479]), (159952,160637,[54, 12, 292, 54, 575]), (163245,163948,[85, 335, 46, 335, 586]), (166538,166717,[228, 169, 176, 31, 994]), (169832,170240,[234, 17, 86, 328, 675]), (173124,173470,[315, 149, 65, 236, 352]), (176418,176805,[173, 115, 87, 115, 569]), (179716,179725,[34, 248, 192, 192, 1320]), (183006,183053,[218, 337, 128, 56, 218]), (186298,186334,[283, 207, 260, 182, 283]), (189592,190255,[36, 11, 247, 115, 829]), (192882,194103,[231, 8, 51, 51, 129]), (196175,196584,[58, 92, 316, 282, 344]), (199470,199595,[321, 244, 259, 430, 703]), (202761,202967,[210, 276, 64, 64, 128]), (206055,206749,[283, 45, 163, 163, 479]), (209349,209523,[158, 3, 125, 328, 328]), (212641,213778,[34, 37, 91, 34, 543]), (215934,217422,[319, 41, 72, 34, 108]), (219226,219290,[203, 71, 178, 139, 710]), (222520,222919,[218, 235, 9, 9, 209]), (225813,226223,[250, 147, 112, 147, 560]), (229105,229109,[107, 259, 240, 5, 1059]), (232400,232530,[36, 204, 133, 133, 609]), (235691,235941,[146, 208, 36, 36, 706]), (238984,239174,[116, 3, 16, 3, 902]), (242277,242330,[265, 155, 275, 407, 623]), (245570,246227,[284, 63, 165, 81, 165]), (248865,249015,[128, 34, 99, 62, 435]), (252160,253535,[67, 78, 35, 67, 112]), (255449,255513,[50, 114, 131, 114, 1413]), (258742,259048,[210, 52, 15, 383, 383]), (262035,262806,[335, 342, 14, 105, 183]), (265328,265660,[11, 296, 338, 296, 592]), (268624,268632,[84, 160, 89, 173, 173]), (271914,272661,[194, 48, 185, 13, 154]), (275207,275613,[103, 76, 16, 103, 245]), (278500,279153,[132, 212, 109, 29, 212]), (281794,282559,[51, 59, 71, 51, 800]), (285086,285863,[79, 65, 204, 176, 176]), (288379,288835,[162, 308, 275, 162, 280]), (291672,292560,[150, 129, 151, 86, 129]), (294965,295248,[68, 217, 128, 4, 48]), (298260,298890,[296, 111, 2, 109, 643]), (301551,302192,[236, 38, 205, 38, 371]), (304844,305329,[308, 204, 96, 214, 694]), (308138,308683,[129, 226, 323, 76, 495]), (311434,312029,[162, 42, 45, 42, 811]), (314724,315047,[310, 139, 145, 368, 368]), (318016,318867,[216, 257, 349, 184, 216]), (321309,322917,[14, 80, 64, 14, 97]), (324602,324918,[286, 125, 43, 286, 630]), (327895,328741,[72, 126, 62, 62, 832]), (331188,331409,[111, 84, 238, 238, 1015]), (334483,334731,[273, 226, 285, 59, 96]), (337774,337940,[345, 292, 52, 240, 345]), (341067,341310,[169, 258, 318, 412, 412]), (344366,344706,[175, 9, 51, 9, 471]), (347653,347970,[302, 53, 266, 87, 219]), (350946,351211,[226, 31, 326, 530, 530]), (354239,354431,[333, 157, 314, 50, 157]), (357532,357743,[63, 178, 189, 178, 373]), (360826,361595,[232, 80, 112, 370, 370]), (364118,364330,[74, 345, 280, 74, 659]), (367411,367779,[162, 144, 32, 230, 335]), (370704,370853,[220, 231, 35, 363, 678]), (373997,374216,[293, 96, 135, 89, 1085]), (377290,377630,[278, 22, 196, 22, 1181]), (380583,380882,[161, 149, 48, 149, 551]), (383876,384970,[67, 196, 338, 31, 338]), (387169,387707,[187, 54, 7, 543, 543]), (390463,390584,[213, 82, 93, 201, 701]), (393757,394195,[44, 312, 329, 44, 530]), (397058,397080,[245, 56, 118, 56, 1294]), (400341,400594,[190, 119, 240, 119, 1097]), (403635,403943,[105, 110, 183, 292, 570]), (406927,407131,[174, 150, 9, 364, 746])] = true := by decide +kernel
private theorem row6 : PairCeil 408294 415612 :=
  rowSound (s:=3293) (t:=3292) (n:=124) (e:=1926) (B':=410220) (M':=412320) rfl rfl
    (by decide +kernel) (by decide) (by decide) (rowCheck_sound rowC6)
private theorem step6 {m A : ℕ} (tail : Open₁₃ 651427 m A) :
    Open₁₃ 408294 (m+2) (415611+A) :=
  (p5% prefixPair) (B:=408294) (M:=415612) (fun a b l => row6 _ _ _ _ _ a b l)
    ((p8% transferBits) (r:=969) (H:=651427) (by decide +kernel) (by decide)) (by omega) tail

/-! ### Row 7: `651427` bits, stride `6032`, 107 cells -/
private noncomputable def rowU7 : ℕ := inv3% 645425 651022
private noncomputable def rowR7 : ℕ := pow3% 6032
private noncomputable def rowM7 : ℕ := mask% 651022
private theorem rowC7 : rowCheck 654955 657055 6032 108 651022 rowR7 rowM7 rowU7
    [(9531,10266,[300, 84, 214, 121, 393]), (15564,15890,[286, 201, 132, 249, 286]), (21598,22373,[220, 259, 73, 177, 479]), (27627,28269,[262, 57, 213, 57, 473]), (33661,33732,[46, 81, 247, 46, 379]), (39691,39844,[91, 99, 46, 91, 765]), (45723,46319,[154, 138, 1, 55, 794]), (51759,51791,[222, 270, 209, 222, 949]), (57788,57984,[214, 106, 41, 41, 613]), (63819,64486,[290, 310, 272, 136, 136]), (69851,71267,[238, 21, 20, 22, 22]), (75883,75998,[202, 305, 274, 202, 501]), (81917,82965,[78, 171, 120, 78, 198]), (87947,88390,[19, 83, 111, 60, 92]), (93979,94721,[12, 226, 54, 12, 325]), (100011,100212,[46, 11, 299, 337, 647]), (106044,106188,[173, 168, 57, 248, 248]), (112078,112348,[181, 266, 98, 98, 977]), (118107,118269,[215, 52, 269, 579, 579]), (124139,124474,[78, 189, 10, 88, 1067]), (130171,130277,[76, 48, 347, 48, 76]), (136204,136266,[152, 157, 325, 157, 531]), (142235,142653,[83, 330, 190, 330, 392]), (148268,148445,[303, 121, 185, 41, 1040]), (154299,154675,[30, 230, 68, 593, 593]), (160331,161181,[45, 233, 264, 196, 196]), (166363,166405,[166, 189, 341, 219, 312]), (172395,172625,[348, 11, 14, 713, 752]), (178428,178647,[103, 68, 118, 50, 184]), (184459,184497,[94, 92, 315, 92, 132]), (190491,190829,[298, 110, 3, 102, 116]), (196524,196574,[307, 135, 325, 177, 325]), (202555,202745,[38, 65, 282, 65, 118]), (208589,209146,[101, 337, 153, 337, 428]), (214619,215688,[219, 155, 46, 46, 173]), (220651,220659,[308, 104, 257, 663, 728]), (226684,226695,[337, 172, 24, 24, 289]), (232718,232804,[205, 20, 238, 20, 99]), (238749,238856,[178, 116, 55, 2, 178]), (244779,244830,[81, 180, 200, 200, 499]), (250811,251069,[335, 146, 227, 76, 76]), (256843,257454,[22, 94, 322, 155, 155]), (262875,263364,[299, 39, 345, 39, 345]), (268907,269667,[184, 132, 70, 184, 606]), (274939,275280,[96, 5, 343, 391, 391]), (280972,280994,[154, 155, 73, 562, 562]), (287003,287005,[47, 150, 121, 430, 430]), (293035,294042,[333, 147, 84, 7, 309]), (299068,299255,[25, 294, 224, 25, 599]), (305100,305194,[94, 75, 280, 202, 1047]), (311131,311523,[54, 166, 60, 496, 854]), (317165,317757,[56, 299, 103, 103, 673]), (323196,323322,[114, 101, 87, 87, 1171]), (329227,330350,[63, 328, 110, 110, 136]), (335260,336015,[134, 149, 245, 134, 487]), (341292,341311,[127, 272, 335, 82, 82]), (347324,347801,[203, 128, 217, 272, 272]), (353355,353357,[35, 226, 191, 35, 231]), (359387,359757,[72, 222, 332, 150, 222]), (365420,366113,[341, 18, 115, 295, 624]), (371457,372124,[346, 53, 143, 33, 33]), (377486,378157,[243, 115, 87, 243, 657]), (383515,384103,[88, 254, 263, 254, 350]), (389550,389641,[225, 129, 267, 129, 1251]), (395581,395770,[111, 142, 104, 518, 905]), (401612,402501,[45, 207, 223, 259, 304]), (407644,408328,[107, 213, 62, 107, 204]), (413675,413805,[92, 29, 204, 204, 408]), (419708,419816,[65, 323, 174, 388, 426]), (425739,426553,[17, 34, 195, 17, 611]), (431771,432015,[277, 224, 220, 98, 295]), (437803,437879,[234, 281, 332, 47, 234]), (443838,444579,[49, 18, 106, 49, 1118]), (449867,449926,[80, 255, 100, 255, 1029]), (455899,456624,[146, 344, 199, 177, 177]), (461932,463227,[37, 69, 39, 39, 85]), (467965,468689,[69, 84, 60, 84, 296]), (473995,474331,[144, 193, 39, 193, 768]), (480028,480218,[184, 187, 82, 623, 640]), (486060,486197,[195, 48, 81, 81, 130]), (492094,492345,[17, 76, 177, 76, 572]), (498127,499334,[98, 25, 109, 25, 327]), (504159,505149,[75, 44, 158, 75, 379]), (510187,510279,[326, 230, 7, 230, 993]), (516220,516548,[209, 65, 61, 65, 886]), (522253,522844,[52, 207, 275, 52, 904]), (528283,528853,[255, 39, 91, 91, 424]), (534316,534867,[196, 104, 79, 185, 196]), (540347,540425,[280, 279, 17, 297, 313]), (546379,546409,[75, 63, 48, 75, 1111]), (552411,553456,[11, 134, 32, 11, 534]), (558444,559005,[8, 77, 336, 4, 4]), (564476,564733,[101, 140, 126, 140, 1244]), (570508,570557,[309, 316, 65, 144, 1025]), (576542,576591,[139, 290, 181, 259, 1153]), (582574,582616,[249, 311, 127, 311, 504]), (588603,588696,[283, 40, 253, 40, 40]), (594636,596057,[10, 149, 231, 10, 162]), (600667,600684,[4, 172, 112, 360, 1430]), (606700,606766,[89, 50, 21, 89, 1546]), (612733,612988,[255, 28, 109, 354, 884]), (618763,619050,[291, 218, 52, 165, 203]), (624797,625043,[279, 84, 308, 172, 956]), (630827,631623,[74, 196, 176, 82, 176]), (636862,637510,[191, 54, 140, 245, 385]), (642891,642958,[267, 163, 22, 22, 1170]), (648923,649895,[233, 218, 128, 85, 233])] = true := by decide +kernel
private theorem row7 : PairCeil 651427 663086 :=
  rowSound (s:=6032) (t:=6031) (n:=108) (e:=3528) (B':=654955) (M':=657055) rfl rfl
    (by decide +kernel) (by decide) (by decide) (rowCheck_sound rowC7)
private theorem step7 {m A : ℕ} (tail : Open₁₃ 1039332 m A) :
    Open₁₃ 651427 (m+2) (663085+A) :=
  (p5% prefixPair) (B:=651427) (M:=663086) (fun a b l => row7 _ _ _ _ _ a b l)
    ((p8% transferBits) (r:=135) (H:=1039332) (by decide +kernel) (by decide)) (by omega) tail

/-! ### Row 8: `1039332` bits, stride `11057`, 93 cells -/
private noncomputable def rowU8 : ℕ := inv3% 1028302 1036842
private noncomputable def rowR8 : ℕ := pow3% 11057
private noncomputable def rowM8 : ℕ := mask% 1036842
private theorem rowC8 : rowCheck 1045800 1047900 11057 94 1036842 rowR8 rowM8 rowU8
    [(17499,17663,[59, 122, 184, 59, 664]), (28556,28679,[221, 79, 216, 108, 108]), (39615,40630,[190, 34, 43, 190, 229]), (50670,51220,[266, 24, 8, 493, 493]), (61730,61765,[323, 218, 22, 323, 323]), (72786,73285,[165, 5, 138, 5, 1262]), (83841,84123,[272, 108, 64, 64, 272]), (94898,95023,[233, 311, 337, 233, 298]), (105958,105962,[145, 41, 114, 114, 1513]), (117014,117143,[48, 267, 282, 15, 48]), (128069,128642,[131, 319, 297, 343, 343]), (139126,140522,[256, 18, 135, 18, 256]), (150185,151234,[24, 202, 200, 2, 24]), (161240,162030,[236, 253, 69, 69, 540]), (172297,172346,[92, 158, 50, 50, 442]), (183354,184125,[96, 229, 272, 229, 272]), (194411,194997,[170, 9, 19, 9, 137]), (205474,205844,[69, 46, 291, 132, 207]), (216526,216578,[232, 1, 15, 571, 936]), (227582,228061,[81, 228, 308, 308, 471]), (238639,239442,[15, 33, 6, 52, 1050]), (249696,249783,[278, 316, 24, 278, 302]), (260756,260792,[119, 172, 140, 21, 292]), (271811,272156,[52, 198, 36, 16, 198]), (282867,283219,[237, 73, 193, 208, 417]), (293924,294271,[347, 174, 271, 108, 271]), (304984,305017,[202, 328, 125, 125, 125]), (316038,316086,[252, 321, 201, 201, 1010]), (327098,327599,[101, 28, 178, 573, 573]), (338152,338492,[320, 278, 146, 30, 278]), (349209,349222,[51, 157, 222, 157, 1381]), (360266,360717,[40, 234, 92, 234, 281]), (371323,371346,[296, 213, 64, 213, 238]), (382380,383357,[234, 227, 282, 132, 159]), (393437,393630,[237, 324, 183, 324, 549]), (404494,404958,[328, 162, 152, 110, 152]), (415553,416818,[27, 247, 340, 93, 93]), (426612,426667,[300, 20, 195, 300, 1072]), (437667,437833,[340, 335, 3, 459, 563]), (448722,449919,[33, 58, 325, 153, 325]), (459780,459914,[178, 324, 182, 20, 20]), (470839,471093,[115, 14, 319, 14, 1030]), (481893,482048,[97, 247, 348, 251, 348]), (492951,494352,[91, 22, 160, 91, 260]), (504010,504603,[344, 26, 52, 26, 747]), (515065,515248,[168, 5, 77, 5, 1439]), (526122,526662,[33, 50, 53, 20, 200]), (537179,537243,[158, 5, 130, 158, 383]), (548235,548752,[81, 89, 228, 141, 141]), (559293,559322,[340, 192, 10, 69, 116]), (570349,571235,[67, 80, 305, 80, 576]), (581409,581517,[5, 42, 150, 5, 356]), (592463,593292,[292, 99, 92, 92, 182]), (603520,603524,[110, 76, 257, 110, 1054]), (614578,614793,[23, 148, 307, 142, 307]), (625634,625851,[17, 323, 147, 323, 585]), (636693,636719,[100, 131, 224, 224, 669]), (647754,648362,[324, 226, 207, 13, 13]), (658806,658924,[268, 153, 345, 525, 672]), (669862,670405,[321, 144, 153, 153, 239]), (680919,680989,[173, 28, 198, 799, 799]), (691984,692047,[309, 115, 333, 333, 394]), (703033,703709,[34, 232, 136, 200, 368]), (714091,714207,[343, 124, 73, 124, 659]), (725147,725443,[324, 8, 101, 76, 94]), (736206,736239,[30, 290, 80, 30, 358]), (747261,747829,[248, 249, 87, 248, 676]), (758318,758387,[264, 187, 6, 486, 486]), (769375,769701,[6, 225, 251, 6, 398]), (780432,781008,[63, 234, 127, 193, 193]), (791490,792087,[316, 263, 310, 83, 263]), (802546,802985,[254, 224, 252, 254, 548]), (813603,813718,[323, 218, 71, 51, 997]), (824661,825273,[61, 149, 21, 149, 594]), (835718,835720,[70, 243, 102, 221, 763]), (846776,846841,[215, 73, 313, 73, 905]), (857832,857908,[235, 304, 348, 304, 657]), (868888,869421,[283, 29, 258, 65, 65]), (879945,880082,[201, 112, 62, 31, 1052]), (891003,891769,[243, 224, 2, 17, 476]), (902061,902468,[87, 73, 165, 286, 996]), (913118,913246,[77, 62, 80, 11, 987]), (924173,925388,[15, 23, 22, 22, 565]), (935230,935343,[302, 80, 313, 80, 80]), (946290,946307,[212, 84, 296, 296, 751]), (957345,957449,[178, 98, 100, 299, 299]), (968406,968542,[222, 125, 319, 222, 735]), (979462,979526,[54, 116, 333, 116, 600]), (990516,990663,[68, 177, 259, 109, 342]), (1001572,1001881,[278, 135, 121, 55, 959]), (1012629,1012713,[288, 69, 276, 16, 1209]), (1023687,1024269,[1, 170, 33, 243, 413]), (1034744,1035771,[52, 252, 7, 32, 304])] = true := by decide +kernel
private theorem row8 : PairCeil 1039332 1058956 :=
  rowSound (s:=11057) (t:=11056) (n:=94) (e:=6468) (B':=1045800) (M':=1047900) rfl rfl
    (by decide +kernel) (by decide) (by decide) (rowCheck_sound rowC8)
private theorem step8 {m A : ℕ} (tail : Open₁₃ 1658821 m A) :
    Open₁₃ 1039332 (m+2) (1058955+A) :=
  (p5% prefixPair) (B:=1039332) (M:=1058956) (fun a b l => row8 _ _ _ _ _ a b l)
    ((p8% transferBits) (r:=1514) (H:=1658821) (by decide +kernel) (by decide)) (by omega) tail

/-! ### Row 9: `1658821` bits, stride `23040`, 71 cells -/
private noncomputable def rowU9 : ℕ := inv3% 1635841 1651357
private noncomputable def rowR9 : ℕ := pow3% 23040
private noncomputable def rowM9 : ℕ := mask% 1651357
private theorem rowC9 : rowCheck 1672298 1674398 23040 72 1651357 rowR9 rowM9 rowU9
    [(36463,36676,[8, 111, 38, 478, 489]), (59498,60611,[319, 339, 234, 20, 20]), (82539,82565,[261, 27, 151, 286, 437]), (105578,105633,[237, 268, 90, 157, 1119]), (128618,129045,[125, 203, 174, 232, 547]), (151659,151668,[235, 60, 84, 60, 60]), (174698,175662,[215, 74, 157, 111, 522]), (197738,197928,[337, 15, 28, 28, 936]), (220778,221137,[265, 87, 110, 87, 110]), (243818,244120,[123, 148, 252, 123, 804]), (266858,267300,[88, 196, 174, 108, 964]), (289900,290452,[208, 72, 201, 27, 45]), (312938,313211,[126, 279, 52, 126, 1190]), (335979,336060,[83, 120, 78, 78, 128]), (359018,359175,[1, 310, 143, 143, 902]), (382058,382096,[105, 229, 89, 229, 1363]), (405099,405237,[269, 223, 16, 16, 764]), (428139,428907,[82, 80, 201, 91, 91]), (451178,452051,[84, 143, 116, 116, 275]), (474218,474930,[235, 296, 278, 6, 451]), (497262,497319,[85, 341, 19, 85, 1065]), (520299,520358,[16, 302, 229, 29, 302]), (543341,544129,[93, 69, 66, 93, 850]), (566379,566491,[303, 274, 341, 303, 368]), (589419,590795,[83, 80, 174, 80, 249]), (612458,612483,[286, 16, 186, 147, 1064]), (635498,635886,[44, 71, 145, 145, 1251]), (658538,658886,[323, 112, 11, 11, 38]), (681578,682203,[207, 8, 106, 149, 591]), (704618,704756,[108, 250, 171, 250, 885]), (727659,728524,[339, 194, 120, 152, 339]), (750698,750902,[86, 152, 72, 152, 1070]), (773741,773846,[40, 155, 284, 224, 347]), (796779,796832,[97, 124, 152, 152, 199]), (819818,820019,[315, 230, 348, 200, 230]), (842858,843819,[67, 60, 49, 49, 420]), (865898,866427,[18, 116, 72, 65, 65]), (888945,889075,[328, 253, 166, 253, 388]), (911981,912064,[4, 155, 101, 31, 1037]), (935019,935435,[6, 224, 193, 157, 319]), (958060,958356,[161, 232, 204, 204, 317]), (981098,982094,[92, 132, 197, 41, 105]), (1004139,1004249,[1, 275, 50, 422, 841]), (1027179,1027231,[32, 65, 265, 353, 353]), (1050219,1051267,[54, 46, 148, 54, 699]), (1073261,1073410,[271, 99, 58, 84, 1045]), (1096301,1096592,[265, 194, 33, 600, 600]), (1119339,1120396,[248, 2, 169, 105, 105]), (1142380,1142397,[97, 25, 247, 433, 433]), (1165418,1165692,[25, 316, 291, 167, 690]), (1188461,1188564,[264, 188, 75, 264, 464]), (1211498,1211708,[6, 329, 185, 185, 366]), (1234543,1234585,[9, 167, 76, 92, 721]), (1257579,1257704,[143, 266, 249, 249, 365]), (1280620,1280785,[309, 110, 62, 110, 917]), (1303659,1303790,[328, 192, 129, 503, 503]), (1326698,1327175,[139, 170, 157, 139, 551]), (1349739,1349745,[115, 19, 159, 492, 792]), (1372778,1373523,[115, 301, 249, 115, 411]), (1395819,1396998,[155, 89, 280, 60, 125]), (1418859,1418909,[165, 265, 28, 165, 399]), (1441899,1442135,[287, 41, 130, 233, 904]), (1464938,1465187,[105, 53, 329, 53, 581]), (1487980,1488471,[348, 191, 46, 191, 202]), (1511018,1512211,[85, 229, 80, 32, 138]), (1534063,1534227,[133, 140, 287, 133, 678]), (1557098,1557600,[4, 84, 54, 124, 299]), (1580139,1580757,[246, 105, 261, 261, 261]), (1603181,1604669,[17, 18, 3, 99, 119]), (1626218,1626320,[111, 119, 326, 304, 429]), (1649259,1649366,[61, 59, 117, 117, 739])] = true := by decide +kernel
private theorem row9 : PairCeil 1658821 1697437 :=
  rowSound (s:=23040) (t:=23039) (n:=72) (e:=13477) (B':=1672298) (M':=1674398) rfl rfl
    (by decide +kernel) (by decide) (by decide) (rowCheck_sound rowC9)
private theorem step9 {m A : ℕ} (tail : Open₁₃ 2651822 m A) :
    Open₁₃ 1658821 (m+2) (1697436+A) :=
  (p5% prefixPair) (B:=1658821) (M:=1697437) (fun a b l => row9 _ _ _ _ _ a b l)
    ((p8% transferBits) (r:=692) (H:=2651822) (by decide +kernel) (by decide)) (by omega) tail

/-! ### Row 10: `2651822` bits, stride `42093`, 62 cells -/
private noncomputable def rowU10 : ℕ := inv3% 2609767 2636451
private noncomputable def rowR10 : ℕ := pow3% 42093
private noncomputable def rowM10 : ℕ := mask% 2636451
private theorem rowC10 : rowCheck 2676445 2678545 42093 63 2636451 rowR10 rowM10 rowU10
    [(66679,66937,[22, 30, 280, 280, 280]), (108772,108895,[24, 121, 336, 336, 336]), (150866,150995,[326, 67, 59, 59, 388]), (192958,192964,[237, 65, 33, 237, 1352]), (235052,235222,[166, 137, 257, 257, 957]), (277145,277269,[160, 148, 300, 264, 625]), (319241,319259,[228, 128, 282, 332, 789]), (361331,362658,[44, 11, 91, 47, 47]), (403424,403603,[324, 208, 231, 518, 518]), (445518,445719,[158, 141, 53, 141, 439]), (487611,487980,[119, 167, 107, 67, 249]), (529702,530065,[256, 104, 67, 591, 591]), (571795,571797,[229, 279, 205, 205, 622]), (613888,614572,[154, 155, 107, 107, 266]), (655982,656473,[110, 159, 265, 265, 692]), (698076,699087,[199, 204, 198, 198, 277]), (740170,740853,[196, 289, 185, 289, 377]), (782262,783183,[62, 144, 243, 16, 563]), (824365,825110,[344, 90, 207, 330, 330]), (866446,866533,[349, 222, 335, 241, 467]), (908541,908803,[183, 145, 194, 183, 251]), (950632,951723,[245, 16, 99, 99, 472]), (992725,992994,[197, 58, 141, 433, 630]), (1034818,1034912,[150, 4, 86, 86, 1435]), (1076911,1077723,[102, 45, 128, 308, 308]), (1119006,1119033,[18, 302, 222, 204, 426]), (1161097,1161854,[51, 120, 342, 385, 385]), (1203190,1203394,[308, 74, 60, 74, 1244]), (1245283,1245498,[16, 48, 64, 26, 226]), (1287377,1288303,[207, 186, 68, 68, 347]), (1329470,1330680,[157, 47, 124, 124, 385]), (1371562,1371696,[139, 339, 127, 200, 1045]), (1413656,1414241,[247, 89, 78, 78, 582]), (1455750,1455813,[154, 70, 84, 70, 1053]), (1497841,1498055,[73, 49, 227, 227, 521]), (1539937,1540027,[222, 109, 41, 316, 777]), (1582027,1582316,[337, 347, 118, 324, 324]), (1624120,1624160,[256, 89, 243, 109, 116]), (1666213,1666519,[312, 110, 134, 110, 404]), (1708306,1708425,[271, 260, 155, 134, 134]), (1750399,1750909,[177, 107, 178, 66, 753]), (1792492,1792955,[197, 252, 235, 33, 190]), (1834585,1834710,[123, 72, 194, 122, 645]), (1876678,1877144,[222, 295, 177, 222, 701]), (1918771,1918803,[274, 98, 127, 677, 677]), (1960864,1961235,[246, 174, 294, 174, 776]), (2002958,2004233,[145, 204, 262, 1, 203]), (2045050,2045310,[184, 47, 231, 470, 470]), (2087143,2087235,[279, 117, 300, 162, 443]), (2129236,2130636,[288, 138, 173, 49, 49]), (2171332,2171395,[197, 11, 309, 373, 905]), (2213422,2213702,[125, 296, 178, 53, 351]), (2255515,2255604,[92, 240, 306, 306, 344]), (2297611,2298730,[253, 59, 86, 91, 331]), (2339701,2340335,[126, 107, 310, 44, 107]), (2381796,2382171,[40, 165, 338, 450, 450]), (2423887,2423920,[329, 282, 289, 47, 1020]), (2465980,2466021,[31, 171, 189, 171, 189]), (2508082,2508119,[184, 329, 64, 184, 634]), (2550166,2551379,[141, 148, 31, 148, 277]), (2592263,2592339,[165, 44, 340, 436, 436]), (2634352,2634438,[144, 228, 138, 228, 245])] = true := by decide +kernel
private theorem row10 : PairCeil 2651822 2720637 :=
  rowSound (s:=42093) (t:=42092) (n:=63) (e:=24623) (B':=2676445) (M':=2678545) rfl rfl
    (by decide +kernel) (by decide) (by decide) (rowCheck_sound rowC10)
private theorem step10 {m A : ℕ} (tail : Open₁₃ 4243395 m A) :
    Open₁₃ 2651822 (m+2) (2720636+A) :=
  (p5% prefixPair) (B:=2651822) (M:=2720637) (fun a b l => row10 _ _ _ _ _ a b l)
    ((p8% transferBits) (r:=1009) (H:=4243395) (by decide +kernel) (by decide)) (by omega) tail

/-! ### Row 11: `4243395` bits, stride `88405`, 47 cells -/
private noncomputable def rowU11 : ℕ := inv3% 4155036 4208803
private noncomputable def rowR11 : ℕ := pow3% 88405
private noncomputable def rowM11 : ℕ := mask% 4208803
private theorem rowC11 : rowCheck 4295109 4297209 88405 48 4208803 rowR11 rowM11 rowU11
    [(140074,140178,[237, 58, 221, 446, 1003]), (228481,228771,[106, 51, 103, 51, 1371]), (316886,316925,[33, 111, 31, 111, 473]), (405289,405851,[109, 299, 160, 51, 510]), (493694,493840,[261, 134, 36, 261, 1103]), (582099,582127,[139, 232, 202, 39, 39]), (670508,670581,[42, 306, 55, 306, 657]), (758909,759287,[237, 286, 59, 380, 608]), (847314,847962,[158, 24, 317, 93, 317]), (935719,935808,[62, 24, 68, 401, 1413]), (1024125,1024866,[191, 29, 3, 302, 302]), (1112531,1113065,[158, 36, 218, 218, 813]), (1200934,1200963,[302, 151, 144, 151, 948]), (1289339,1290082,[154, 196, 13, 125, 125]), (1377744,1378096,[65, 230, 293, 228, 316]), (1466150,1466196,[10, 228, 264, 228, 530]), (1554554,1554746,[281, 160, 267, 239, 344]), (1642960,1643251,[20, 108, 100, 108, 1373]), (1731365,1732253,[325, 66, 159, 84, 84]), (1819769,1819870,[19, 168, 188, 486, 752]), (1908175,1908703,[257, 136, 340, 126, 257]), (1996581,1997896,[23, 193, 18, 98, 98]), (2084986,2084989,[337, 59, 76, 29, 498]), (2173391,2173403,[230, 133, 70, 170, 230]), (2261794,2262539,[18, 148, 68, 502, 502]), (2350200,2350650,[41, 333, 234, 41, 852]), (2438604,2438922,[299, 29, 280, 37, 144]), (2527009,2527286,[146, 98, 181, 166, 181]), (2615414,2615470,[9, 173, 83, 9, 750]), (2703819,2704474,[195, 101, 19, 315, 667]), (2792224,2792834,[192, 223, 266, 266, 298]), (2880630,2880758,[340, 104, 109, 109, 746]), (2969035,2969240,[274, 158, 133, 624, 624]), (3057439,3057748,[118, 13, 200, 286, 657]), (3145844,3146078,[85, 60, 327, 118, 327]), (3234251,3234411,[305, 108, 105, 105, 106]), (3322654,3322914,[21, 167, 122, 167, 1322]), (3411061,3412391,[2, 57, 183, 167, 183]), (3499464,3499888,[204, 145, 172, 145, 318]), (3587871,3588437,[191, 343, 202, 202, 554]), (3676275,3676546,[143, 99, 234, 143, 377]), (3764679,3764817,[275, 156, 178, 156, 1024]), (3853084,3853418,[347, 244, 8, 250, 697]), (3941493,3942216,[224, 121, 50, 50, 436]), (4029894,4030941,[66, 336, 101, 96, 96]), (4118303,4119709,[21, 124, 141, 4, 354]), (4206705,4206765,[187, 209, 314, 187, 553])] = true := by decide +kernel
private theorem row11 : PairCeil 4243395 4385613 :=
  rowSound (s:=88405) (t:=88404) (n:=48) (e:=51714) (B':=4295109) (M':=4297209) rfl rfl
    (by decide +kernel) (by decide) (by decide) (rowCheck_sound rowC11)
private theorem step11 {m A : ℕ} (tail : Open₁₃ 6808978 m A) :
    Open₁₃ 4243395 (m+2) (4385612+A) :=
  (p5% prefixPair) (B:=4243395) (M:=4385613) (fun a b l => row11 _ _ _ _ _ a b l)
    ((p8% transferBits) (r:=970) (H:=6808978) (by decide +kernel) (by decide)) (by omega) tail

/-! ### Row 12: `6808978` bits, stride `184027`, 36 cells -/
private noncomputable def rowU12 : ℕ := inv3% 6624973 6734699
private noncomputable def rowR12 : ℕ := pow3% 184027
private noncomputable def rowM12 : ℕ := mask% 6734699
private theorem rowC12 : rowCheck 6916627 6918727 184027 37 6734699 rowR12 rowM12 rowU12
    [(291655,291887,[296, 148, 181, 196, 1045]), (475682,476038,[86, 132, 220, 221, 352]), (659711,660519,[44, 84, 14, 293, 377]), (843740,843938,[22, 81, 293, 22, 562]), (1027763,1027817,[63, 28, 325, 437, 1084]), (1211791,1211911,[51, 160, 159, 159, 324]), (1395819,1396082,[147, 311, 167, 524, 524]), (1579844,1580921,[126, 107, 104, 234, 354]), (1763871,1764256,[61, 159, 248, 236, 702]), (1947900,1948105,[149, 241, 109, 493, 493]), (2131925,2131945,[21, 249, 15, 15, 633]), (2315952,2316119,[121, 42, 253, 253, 678]), (2499979,2500315,[26, 332, 246, 135, 135]), (2684006,2684094,[345, 132, 340, 15, 132]), (2868033,2868445,[145, 237, 82, 175, 175]), (3052065,3052629,[204, 296, 243, 108, 204]), (3236087,3236352,[130, 300, 164, 29, 130]), (3420114,3420275,[126, 223, 28, 28, 1149]), (3604143,3604270,[335, 194, 318, 227, 227]), (3788170,3788714,[211, 226, 4, 372, 372]), (3972198,3972616,[304, 99, 71, 99, 219]), (4156223,4156417,[322, 65, 54, 54, 973]), (4340250,4341713,[207, 319, 9, 9, 84]), (4524277,4524558,[145, 349, 73, 73, 296]), (4708304,4708638,[106, 20, 54, 28, 654]), (4892330,4893022,[332, 222, 293, 21, 60]), (5076357,5076455,[105, 237, 266, 301, 875]), (5260386,5260899,[233, 201, 195, 195, 694]), (5444414,5444825,[78, 296, 87, 78, 990]), (5628438,5628955,[277, 59, 227, 161, 531]), (5812468,5812976,[177, 300, 121, 75, 821]), (5996492,5996521,[113, 246, 230, 113, 133]), (6180520,6180803,[43, 333, 148, 43, 1214]), (6364546,6365205,[272, 67, 19, 243, 272]), (6548574,6549111,[293, 1, 306, 3, 293]), (6732603,6732645,[247, 211, 245, 247, 417])] = true := by decide +kernel
private theorem row12 : PairCeil 6808978 7102753 :=
  rowSound (s:=184027) (t:=184026) (n:=37) (e:=107649) (B':=6916627) (M':=6918727) rfl rfl
    (by decide +kernel) (by decide) (by decide) (rowCheck_sound rowC12)
private theorem step12 {m A : ℕ} (tail : Open₁₃ 10964088 m A) :
    Open₁₃ 6808978 (m+2) (7102752+A) :=
  (p5% prefixPair) (B:=6808978) (M:=7102753) (fun a b l => row12 _ _ _ _ _ a b l)
    ((p8% transferBits) (r:=1192) (H:=10964088) (by decide +kernel) (by decide)) (by omega) tail

/-! ### Row 13: `10964088` bits, stride `378072`, 28 cells -/
private noncomputable def rowU13 : ℕ := inv3% 10586017 10809273
private noncomputable def rowR13 : ℕ := pow3% 378072
private noncomputable def rowM13 : ℕ := mask% 10809273
private theorem rowC13 : rowCheck 11185246 11187346 378072 29 10809273 rowR13 rowM13 rowU13
    [(599234,599466,[169, 71, 328, 596, 609]), (977302,977333,[78, 252, 55, 138, 370]), (1355374,1355555,[287, 84, 31, 84, 1396]), (1733447,1733581,[342, 126, 8, 8, 1406]), (2111518,2111963,[170, 347, 47, 170, 419]), (2489590,2490095,[64, 50, 133, 64, 719]), (2867662,2868385,[317, 6, 259, 6, 551]), (3245734,3245968,[83, 71, 271, 83, 304]), (3623806,3623947,[8, 245, 260, 538, 775]), (4001880,4002293,[284, 136, 111, 136, 914]), (4379951,4380492,[248, 59, 14, 248, 679]), (4758022,4758385,[20, 144, 2, 270, 384]), (5136094,5136613,[288, 173, 320, 391, 391]), (5514167,5515380,[82, 1, 162, 182, 182]), (5892243,5892465,[270, 128, 6, 6, 730]), (6270311,6270657,[334, 109, 77, 109, 340]), (6648383,6648466,[51, 240, 71, 115, 483]), (7026454,7026485,[2, 14, 307, 287, 287]), (7404526,7405022,[212, 272, 162, 272, 472]), (7782598,7782791,[75, 336, 349, 349, 743]), (8160672,8161362,[191, 175, 58, 175, 408]), (8538742,8539109,[250, 177, 114, 250, 829]), (8916816,8916979,[84, 173, 337, 337, 737]), (9294886,9295417,[313, 172, 136, 136, 590]), (9672959,9673661,[56, 170, 64, 26, 38]), (10051035,10051182,[168, 265, 180, 265, 830]), (10429102,10430315,[243, 162, 125, 103, 162]), (10807174,10807267,[230, 85, 262, 53, 791])] = true := by decide +kernel
private theorem row13 : PairCeil 10964088 11565417 :=
  rowSound (s:=378072) (t:=378071) (n:=29) (e:=221158) (B':=11185246) (M':=11187346) rfl rfl
    (by decide +kernel) (by decide) (by decide) (rowCheck_sound rowC13)
private theorem step13 {m A : ℕ} (tail : Open₁₃ 17729857 m A) :
    Open₁₃ 10964088 (m+2) (11565416+A) :=
  (p5% prefixPair) (B:=10964088) (M:=11565417) (fun a b l => row13 _ _ _ _ _ a b l)
    ((p8% transferBits) (r:=660) (H:=17729857) (by decide +kernel) (by decide)) (by omega) tail

/-! ### Row 14: `17729857` bits, stride `770864`, 22 cells -/
private noncomputable def rowU14 : ℕ := inv3% 16959009 17412018
private noncomputable def rowR14 : ℕ := pow3% 770864
private noncomputable def rowM14 : ℕ := mask% 17412018
private theorem rowC14 : rowCheck 18180783 18182883 770864 23 17412018 rowR14 rowM14 rowU14
    [(1221776,1222892,[72, 90, 240, 72, 432]), (1992639,1993154,[291, 125, 7, 550, 550]), (2763505,2764413,[78, 267, 165, 49, 347]), (3534369,3534675,[197, 212, 316, 316, 485]), (4305232,4306102,[95, 81, 182, 56, 151]), (5076095,5076671,[276, 51, 141, 267, 267]), (5846959,5847255,[126, 180, 2, 223, 571]), (6617823,6618323,[165, 99, 152, 152, 710]), (7388687,7388712,[56, 114, 169, 114, 1174]), (8159551,8160081,[79, 59, 65, 79, 480]), (8930415,8931158,[133, 239, 217, 239, 512]), (9701279,9701491,[269, 86, 11, 269, 1112]), (10472143,10472981,[134, 194, 86, 13, 13]), (11243007,11243074,[249, 340, 185, 296, 296]), (12013874,12014418,[10, 204, 343, 18, 181]), (12784736,12785514,[310, 168, 198, 168, 456]), (13555599,13555740,[224, 337, 118, 392, 614]), (14326463,14326525,[110, 190, 276, 424, 821]), (15097327,15097695,[63, 269, 198, 261, 290]), (15868195,15868254,[57, 1, 42, 589, 1121]), (16639057,16639626,[221, 189, 100, 221, 650]), (17409920,17410174,[83, 239, 320, 83, 299])] = true := by decide +kernel
private theorem row14 : PairCeil 17729857 18953746 :=
  rowSound (s:=770864) (t:=770863) (n:=23) (e:=450926) (B':=18180783) (M':=18182883) rfl rfl
    (by decide +kernel) (by decide) (by decide) (rowCheck_sound rowC14)
private theorem step14 {m A : ℕ} (tail : Open₁₃ 28817798 m A) :
    Open₁₃ 17729857 (m+2) (18953745+A) :=
  (p5% prefixPair) (B:=17729857) (M:=18953746) (fun a b l => row14 _ _ _ _ _ a b l)
    ((p8% transferBits) (r:=1181) (H:=28817798) (by decide +kernel) (by decide)) (by omega) tail

/-! ### Row 15: `28817798` bits, stride `1600989`, 17 cells -/
private noncomputable def rowU15 : ℕ := inv3% 27216814 28155426
private noncomputable def rowR15 : ℕ := pow3% 1600989
private noncomputable def rowM15 : ℕ := mask% 28155426
private theorem rowC15 : rowCheck 29754316 29756416 1600989 18 28155426 rowR15 rowM15 rowU15
    [(2537504,2538597,[97, 115, 5, 94, 359]), (4138492,4139093,[286, 253, 81, 81, 333]), (5739481,5740477,[245, 249, 246, 1, 54]), (7340470,7341220,[61, 281, 131, 281, 307]), (8941459,8941505,[227, 72, 344, 72, 587]), (10542448,10543776,[176, 65, 14, 19, 448]), (12143437,12143901,[86, 309, 171, 171, 306]), (13744427,13744791,[326, 156, 313, 154, 398]), (15345415,15345495,[138, 336, 73, 138, 1075]), (16946408,16946893,[58, 138, 6, 9, 1330]), (18547395,18547491,[69, 203, 51, 51, 1273]), (20148385,20148839,[214, 99, 193, 221, 833]), (21749371,21749889,[281, 66, 165, 241, 281]), (23350361,23350529,[51, 154, 108, 9, 1021]), (24951352,24951615,[104, 107, 263, 621, 621]), (26552338,26552954,[19, 291, 349, 19, 77]), (28153327,28153548,[269, 52, 70, 70, 441])] = true := by decide +kernel
private theorem row15 : PairCeil 28817798 31357404 :=
  rowSound (s:=1600989) (t:=1600988) (n:=18) (e:=936518) (B':=29754316) (M':=29756416) rfl rfl
    (by decide +kernel) (by decide) (by decide) (rowCheck_sound rowC15)
private theorem step15 {m A : ℕ} (tail : Open₁₃ 47161879 m A) :
    Open₁₃ 28817798 (m+2) (31357403+A) :=
  (p5% prefixPair) (B:=28817798) (M:=31357404) (fun a b l => row15 _ _ _ _ _ a b l)
    ((p8% transferBits) (r:=639) (H:=47161879) (by decide +kernel) (by decide)) (by omega) tail

/-! ### Row 16: `47161879` bits, stride `3627837`, 12 cells -/
private noncomputable def rowU16 : ℕ := inv3% 43534045 45658290
private noncomputable def rowR16 : ℕ := pow3% 3627837
private noncomputable def rowM16 : ℕ := mask% 45658290
private theorem rowC16 : rowCheck 49284028 49286128 3627837 13 45658290 rowR16 rowM16 rowU16
    [(5749984,5750749,[125, 11, 117, 125, 350]), (9377823,9377893,[190, 100, 286, 100, 234]), (13005658,13005987,[241, 53, 5, 72, 72]), (16633495,16634339,[96, 70, 89, 213, 317]), (20261333,20261503,[340, 89, 294, 294, 675]), (23889171,23890464,[286, 92, 203, 13, 13]), (27517006,27517271,[51, 218, 261, 119, 253]), (31144844,31144856,[209, 333, 147, 333, 970]), (34772683,34773236,[338, 42, 192, 26, 750]), (38400518,38400648,[40, 31, 329, 11, 1170]), (42028355,42028380,[210, 87, 296, 120, 120]), (45656191,45656509,[169, 225, 149, 149, 657])] = true := by decide +kernel
private theorem row16 : PairCeil 47161879 52913964 :=
  rowSound (s:=3627837) (t:=3627836) (n:=13) (e:=2122149) (B':=49284028) (M':=49286128) rfl rfl
    (by decide +kernel) (by decide) (by decide) (rowCheck_sound rowC16)
private theorem step16 {m A : ℕ} (tail : Open₁₃ 78116548 m A) :
    Open₁₃ 47161879 (m+2) (52913963+A) :=
  (p5% prefixPair) (B:=47161879) (M:=52913964) (fun a b l => row16 _ _ _ _ _ a b l)
    ((p8% transferBits) (r:=1527) (H:=78116548) (by decide +kernel) (by decide)) (by omega) tail

/-! ### Row 17: `78116548` bits, stride `7811655`, 9 cells -/
private noncomputable def rowU17 : ℕ := inv3% 70304896 74876517
private noncomputable def rowR17 : ℕ := pow3% 7811655
private noncomputable def rowM17 : ℕ := mask% 74876517
private theorem rowC17 : rowCheck 82686073 82688173 7811655 10 74876517 rowR17 rowM17 rowU17
    [(12381179,12381392,[267, 237, 121, 5, 1169]), (20192833,20193015,[94, 17, 124, 304, 760]), (28004488,28004737,[245, 297, 276, 32, 825]), (35816143,35816860,[19, 20, 275, 352, 706]), (43627798,43628005,[9, 243, 89, 68, 1445]), (51439453,51439476,[148, 242, 83, 83, 1122]), (59251111,59251525,[19, 15, 142, 243, 301]), (67062764,67062841,[308, 53, 344, 180, 987]), (74874419,74874503,[144, 118, 56, 118, 603])] = true := by decide +kernel
private theorem row17 : PairCeil 78116548 90499827 :=
  rowSound (s:=7811655) (t:=7811654) (n:=10) (e:=4569525) (B':=82686073) (M':=82688173) rfl rfl
    (by decide +kernel) (by decide) (by decide) (rowCheck_sound rowC17)
private theorem step17 {m A : ℕ} (tail : Open₁₃ 131058947 m A) :
    Open₁₃ 78116548 (m+2) (90499826+A) :=
  (p5% prefixPair) (B:=78116548) (M:=90499827) (fun a b l => row17 _ _ _ _ _ a b l)
    ((p8% transferBits) (r:=1310) (H:=131058947) (by decide +kernel) (by decide)) (by omega) tail

/-! ### Row 18: `131058947` bits, stride `18722707`, 6 cells -/
private noncomputable def rowU18 : ℕ := inv3% 112336243 123290420
private noncomputable def rowR18 : ℕ := pow3% 18722707
private noncomputable def rowM18 : ℕ := mask% 123290420
private theorem rowC18 : rowCheck 142011028 142013128 18722707 7 123290420 rowR18 rowM18 rowU18
    [(29674787,29675062,[43, 201, 274, 73, 1230]), (48397493,48397822,[116, 325, 312, 209, 758]), (67120200,67120379,[165, 123, 340, 192, 1058]), (85842907,85843999,[36, 248, 40, 37, 527]), (104565617,104566264,[8, 86, 3, 472, 542]), (123288321,123288681,[156, 63, 142, 10, 809])] = true := by decide +kernel
private theorem row18 : PairCeil 131058947 160735834 :=
  rowSound (s:=18722707) (t:=18722706) (n:=7) (e:=10952081) (B':=142011028) (M':=142013128) rfl rfl
    (by decide +kernel) (by decide) (by decide) (rowCheck_sound rowC18)
private theorem step18 {m A : ℕ} (tail : Open₁₃ 225089410 m A) :
    Open₁₃ 131058947 (m+2) (160735833+A) :=
  (p5% prefixPair) (B:=131058947) (M:=160735834) (fun a b l => row18 _ _ _ _ _ a b l)
    ((p8% transferBits) (r:=1321) (H:=225089410) (by decide +kernel) (by decide)) (by omega) tail

end Rows

/-! ## The chain from 84 bits and the budgets it gives -/

section Chain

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

local notation "Open₁₃" => (p5% OpenBudget)
local notation "High₁₃" => (p5% highCount)

private theorem openNil (B : ℕ) : Open₁₃ B 0 0 := by
  intro x y cs p _ len
  obtain rfl : cs = [] := List.length_eq_zero_iff.mp (by omega)
  simp [circuitOdds]

private theorem openOne (B : ℕ) : Open₁₃ B 1 B := by
  intro x y cs p cap len
  have h := (p5% tail_budget) B 1 1 (by intro j bound; interval_cases j <;> decide) p cap len
  omega

/-- Twenty-four inherited circuits from 84 bits reach the first new row. -/
private theorem from84to24527 {m A : ℕ} (tail : Open₁₃ 24527 m A) :
    Open₁₃ 84 (m+24) (41799+A) := by
  intro x y cs p cap len
  have bound :=
    (p6% extend84) ((p6% extend138) ((p6% extend224) ((p6% extend363) ((p6% extend583)
      ((p6% extend942) ((p6% extend1512) ((p6% extend2417) ((p6% extend3852)
      ((p6% extend6128) ((p6% extend9737) ((p6% extend15458) tail)))))))))))
      p cap (by omega)
  omega

private theorem chain0 {m A : ℕ} (tail : Open₁₃ 408294 m A) :
    Open₁₃ 24527 (m+12) (656008+A) := by
  intro x y cs p cap len
  have h := step0 (step1 (step2 (step3 (step4 (step5 tail))))) p cap (by omega)
  omega

private theorem chain1 {m A : ℕ} (tail : Open₁₃ 2651822 m A) :
    Open₁₃ 408294 (m+8) (3835087+A) := by
  intro x y cs p cap len
  have h := step6 (step7 (step8 (step9 tail))) p cap (by omega)
  omega

private theorem chain2 {m A : ℕ} (tail : Open₁₃ 17729857 m A) :
    Open₁₃ 2651822 (m+8) (25774416+A) := by
  intro x y cs p cap len
  have h := step10 (step11 (step12 (step13 tail))) p cap (by omega)
  omega

private theorem chain3 {m A : ℕ} (tail : Open₁₃ 47161879 m A) :
    Open₁₃ 17729857 (m+4) (50311148+A) := by
  intro x y cs p cap len
  have h := step14 (step15 tail) p cap (by omega)
  omega

private theorem chain4 {m A : ℕ} (tail : Open₁₃ 131058947 m A) :
    Open₁₃ 47161879 (m+4) (143413789+A) := by
  intro x y cs p cap len
  have h := step16 (step17 tail) p cap (by omega)
  omega

private theorem chain5 {m A : ℕ} (tail : Open₁₃ 225089410 m A) :
    Open₁₃ 131058947 (m+2) (160735833+A) := by
  intro x y cs p cap len
  have h := step18 tail p cap (by omega)
  omega

private theorem to36 {m A : ℕ} (tail : Open₁₃ 408294 m A) :
    Open₁₃ 84 (m+36) (697807+A) := by
  intro x y cs p cap len
  have h := from84to24527 (chain0 tail) p cap (by omega)
  omega

private theorem to56 {m A : ℕ} (tail : Open₁₃ 47161879 m A) :
    Open₁₃ 84 (m+56) (80618458+A) := by
  intro x y cs p cap len
  have h := to36 (chain1 (chain2 (chain3 tail))) p cap (by omega)
  omega

private theorem to60 {m A : ℕ} (tail : Open₁₃ 131058947 m A) :
    Open₁₃ 84 (m+60) (224032247+A) := by
  intro x y cs p cap len
  have h := to56 (chain4 tail) p cap (by omega)
  omega

private theorem to62 {m A : ℕ} (tail : Open₁₃ 225089410 m A) :
    Open₁₃ 84 (m+62) (384768080+A) := by
  intro x y cs p cap len
  have h := to60 (chain5 tail) p cap (by omega)
  omega

private theorem t36 : Open₁₃ 84 36 697807 := by
  intro x y cs p cap len
  have h := to36 (openNil _) p cap (by omega)
  omega

private theorem t56 : Open₁₃ 84 56 80618458 := by
  intro x y cs p cap len
  have h := to56 (openNil _) p cap (by omega)
  omega

private theorem t57 : Open₁₃ 84 57 127780337 := by
  intro x y cs p cap len
  have h := to56 (openOne 47161879) p cap (by omega)
  omega

private theorem t60 : Open₁₃ 84 60 224032247 := by
  intro x y cs p cap len
  have h := to60 (openNil _) p cap (by omega)
  omega

private theorem t61 : Open₁₃ 84 61 355091194 := by
  intro x y cs p cap len
  have h := to60 (openOne 131058947) p cap (by omega)
  omega

private theorem t62 : Open₁₃ 84 62 384768080 := by
  intro x y cs p cap len
  have h := to62 (openNil _) p cap (by omega)
  omega

private theorem t63 : Open₁₃ 84 63 609857490 := by
  intro x y cs p cap len
  have h := to62 (openOne 225089410) p cap (by omega)
  omega

private theorem t68 : Open₁₃ 84 68 (384768080+effectiveRiseBudget 6 225089410) := by
  intro x y cs p cap len
  exact to62 (m:=6) (fun pp sm sz =>
    open_overlap_rise_budget pp sz ((p5% bits_of_cap) sm)) p cap (by omega)

private theorem viaPrefix13 {B n C j A : ℕ} (b : B≤49) (ns : n≤8) (c : C≤3400)
    (pre : (p8% PrefixCap) B n C) (tail : Open₁₃ 84 j A) :
    Open₁₃ B (n+j) (13200+A) := by
  intro x y cs q low len
  by_cases short : cs.length<n
  · have cheap := (p5% tail_budget) 49 7 200
      (fun i hi => by interval_cases i <;> decide +kernel) q
      (low.trans_le (Nat.pow_le_pow_right (by decide) b)) (by omega)
    omega
  let a := cs.take n
  let t := cs.drop n
  have eq : a++t=cs := List.take_append_drop _ _
  obtain ⟨z,front,back⟩ := (p6% block_split) (eq.symm ▸ q)
  have la : a.length=n := by simp [a]; omega
  have lb : t.length≤j := by simp [t]; omega
  have first := pre front low la
  have rest := tail back first.2 lb
  rw [←eq]
  simp only [circuitOdds,List.map_append,List.sum_append] at *
  omega

/-- The five budgets used at one dyadic threshold with an `n`-circuit prefix. -/
private theorem budgets13 {B n C : ℕ} (b : B≤49) (ns : n≤8) (c : C≤3400)
    (pre : (p8% PrefixCap) B n C) :
    Open₁₃ B (n+60) (13200+224032247) ∧ Open₁₃ B (n+61) (13200+355091194) ∧
    Open₁₃ B (n+62) (13200+384768080) ∧ Open₁₃ B (n+63) (13200+609857490) ∧
    Open₁₃ B (n+68) (13200+(384768080+effectiveRiseBudget 6 225089410)) :=
  ⟨viaPrefix13 b ns c pre t60, viaPrefix13 b ns c pre t61, viaPrefix13 b ns c pre t62,
    viaPrefix13 b ns c pre t63, viaPrefix13 b ns c pre t68⟩

/-- A low valley costs at most the front budget plus one short closing rise. -/
private theorem closing13 {B m x F G : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (len : cs.length ≤ m) (big : 397573379 ≤ circuitOdds cs)
    (floor : ∀ v∈circuitValleys x cs, 4 ≤ v) (b49 : B ≤ 49)
    (hF : F+32767 < 397573379) (hG : 3*G ≤ 4*553000000)
    (full : Open₁₃ B m G) (front : Open₁₃ B (m-1) F) :
    ∀ v∈circuitValleys x cs, 2^B ≤ v := by
  have stBound := (p8% stepsAtFour) p ne floor
  intro v hv
  by_contra! low
  obtain ⟨a,b,rfl,ha,hb⟩ := (p5% rotateAt) p hv
  have q := (p5% joinPath) hb ha
  have co : circuitOdds (b++a) = circuitOdds (a++b) := by simp [circuitOdds,Nat.add_comm]
  have fs : circuitSteps (b++a) = circuitSteps (a++b) := by simp [circuitSteps,Nat.add_comm]
  have sz : (b++a).length ≤ m := by simpa [Nat.add_comm] using len
  have nz : b++a ≠ [] := by simpa [and_comm] using ne
  have upper := full q low sz
  obtain ⟨t,c,y,split,init,last⟩ := (p5% peelLast) q nz
  have shorter : t.length ≤ m-1 := by rw [split] at sz; simp at sz; omega
  have paid := front init low shorter
  have count := init.count_bounds.2
  have odds : circuitOdds (b++a)=circuitOdds t+c.rise := by rw [split]; simp [circuitOdds]
  have st : circuitSteps (b++a)=circuitSteps t+(c.rise+c.fall) := by rw [split]; simp [circuitSteps]
  have hf : c.fall ≤ 553000000 := by omega
  have lastSmall := (p8% lastRise) last (low.trans_le (Nat.pow_le_pow_right (by decide) b49)) hf
  omega

private theorem count13 {x B h E : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs≠[]) (size : cs.length≤71) (long : h+1≤cs.length)
    (four : 397573379≤circuitOdds cs) (floor : ∀v∈circuitValleys x cs, 4≤v)
    (b : B≤49) (b34 : 34≤B) (lo : 65≤h) (hi : h≤69) (elo : 5700000≤E)
    (pay : 384814047≤h*E) (ep : h*E≤397569000)
    (mid : Open₁₃ B (h-2) (13200+224032247)) (pre : Open₁₃ B (h-1) (13200+355091194))
    (top : Open₁₃ B h (13200+384768080)) (big : Open₁₃ B (h+1) (13200+609857490)) :
    h+1≤High₁₃ (2^B) (circuitValleys x cs) := by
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

private theorem highCons13 (B v : ℕ) (vs : List ℕ) :
    High₁₃ B (v::vs)=(if B≤v then 1 else 0)+High₁₃ B vs := rfl

private theorem highNil13 (B : ℕ) : High₁₃ B []=0 := rfl

/-- Reciprocal sum in units of `2^-49` above a common 34-bit floor, with seven bands. -/
private theorem sevenBands (vs : List ℕ) (floor : ∀v∈vs, 2^34≤v) :
    (vs.map (fun v : ℕ => 1/(v:ℝ))).sum * 2^49 +
    16384*(High₁₃ (2^35) vs:ℝ) + 8192*(High₁₃ (2^36) vs:ℝ) + 6144*(High₁₃ (2^38) vs:ℝ) +
    1920*(High₁₃ (2^42) vs:ℝ) + 127*(High₁₃ (2^49) vs:ℝ) + (1/2)*(High₁₃ (2^84) vs:ℝ)
      ≤ 32768*(vs.length:ℝ) := by
  induction vs with
  | nil => simp [highNil13]
  | cons v vs ih =>
    have tail := ih (fun z hz => floor z (List.mem_cons_of_mem _ hz))
    have base := floor v (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,highCons13]
    by_cases g6 : 2^84≤v
    · have g1 : 2^35≤v := by omega
      have g2 : 2^36≤v := by omega
      have g3 : 2^38≤v := by omega
      have g4 : 2^42≤v := by omega
      have g5 : 2^49≤v := by omega
      have step := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^84) (by exact_mod_cast g6 : (2:ℝ)^84≤v)
      simp only [ite_eq_left g1,ite_eq_left g2,ite_eq_left g3,ite_eq_left g4,ite_eq_left g5,ite_eq_left g6,Nat.cast_add,Nat.cast_one]
      linarith only [tail,step]
    by_cases g5 : 2^49≤v
    · have g1 : 2^35≤v := by omega
      have g2 : 2^36≤v := by omega
      have g3 : 2^38≤v := by omega
      have g4 : 2^42≤v := by omega
      have step := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^49) (by exact_mod_cast g5 : (2:ℝ)^49≤v)
      simp only [ite_eq_left g1,ite_eq_left g2,ite_eq_left g3,ite_eq_left g4,ite_eq_left g5,ite_eq_right g6,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
      linarith only [tail,step]
    by_cases g4 : 2^42≤v
    · have g1 : 2^35≤v := by omega
      have g2 : 2^36≤v := by omega
      have g3 : 2^38≤v := by omega
      have step := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^42) (by exact_mod_cast g4 : (2:ℝ)^42≤v)
      simp only [ite_eq_left g1,ite_eq_left g2,ite_eq_left g3,ite_eq_left g4,ite_eq_right g5,ite_eq_right g6,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
      linarith only [tail,step]
    by_cases g3 : 2^38≤v
    · have g1 : 2^35≤v := by omega
      have g2 : 2^36≤v := by omega
      have step := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^38) (by exact_mod_cast g3 : (2:ℝ)^38≤v)
      simp only [ite_eq_left g1,ite_eq_left g2,ite_eq_left g3,ite_eq_right g4,ite_eq_right g5,ite_eq_right g6,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
      linarith only [tail,step]
    by_cases g2 : 2^36≤v
    · have g1 : 2^35≤v := by omega
      have step := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^36) (by exact_mod_cast g2 : (2:ℝ)^36≤v)
      simp only [ite_eq_left g1,ite_eq_left g2,ite_eq_right g3,ite_eq_right g4,ite_eq_right g5,ite_eq_right g6,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
      linarith only [tail,step]
    by_cases g1 : 2^35≤v
    · have step := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^35) (by exact_mod_cast g1 : (2:ℝ)^35≤v)
      simp only [ite_eq_left g1,ite_eq_right g2,ite_eq_right g3,ite_eq_right g4,ite_eq_right g5,ite_eq_right g6,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
      linarith only [tail,step]
    have step := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^34) (by exact_mod_cast base : (2:ℝ)^34≤v)
    simp only [ite_eq_right g1,ite_eq_right g2,ite_eq_right g3,ite_eq_right g4,ite_eq_right g5,ite_eq_right g6,Nat.cast_add,Nat.cast_zero]
    linarith only [tail,step]

/-- Wave 9A's closing argument above a 49-bit floor, at size 71. -/
private theorem finish71 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 71) (floor : ∀ v∈circuitValleys x cs, 2^49 ≤ v) :
    False := by
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) floor).1
  obtain ⟨a,b,c,d⟩ := (p7% growthLogs)
  have high : 10^12 < circuitOdds cs := by
    apply linear_gap_cutoff (p:=1193652440098) (q:=753110839881) (by decide) hk pos
      ((p7% commonGap) p ne size (by decide) floor)
    · push_cast; linarith only [a,b,c,d]
    · norm_num; linarith only [a,b,c,d]
  have small : 30602300+effectiveRiseBudget 21 17909000 < 10^12 := by decide +kernel
  have f84 := (p5% floorOfBudget) p size (small.trans high)
    ((p8% from84) (m:=21) (fun q low len => open_overlap_rise_budget q len ((p5% bits_of_cap) low)))
  have big : 13*10^21 < circuitOdds cs := by
    apply linear_gap_cutoff (p:=12261796429850908150604) (q:=7736332199829210068325)
      (by decide) hk pos ((p7% commonGap) p ne size (by decide) f84)
    · push_cast; linarith only [a,b,c,d]
    · norm_num; linarith only [a,b,c,d]
  have upper := ((t8_rotation_ceilings p ne).1 (by omega)).2
  omega

/-- The Wave 9A gate at sizes 70 and 71. The last step counts 64 valleys above `2^36`
using the new rows through 47161879 bits. -/
private theorem gateway71 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs≠[]) (lo : 70≤cs.length) (size : cs.length≤71)
    (floor : ∀ v∈circuitValleys x cs, 4563410944≤v) :
    397573379≤circuitOdds cs := by
  have nx : x≠1 := by
    have mem : x∈circuitValleys x cs := by cases cs <;> simp_all [circuitValleys]
    have xlow := floor x mem
    omega
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) floor).1
  have sz : (cs.length:ℝ) ≤ 71 := by exact_mod_cast size
  have five : ∀ j, Open₁₃ 36 (j+55) (30602450+effectiveRiseBudget j 17909000) :=
    fun j => (p8% strengthenedTail) (r:=5) (B:=36) (fun t h => (p8% prefix_five_84) t h) j
  have cheap : (p8% LinearArc) 36 55 1700000 :=
    (p8% extendLinear) (k:=51) (E:=820000) (fun q low nz len => (p7% excursion36_51) q low nz len)
      ((p8% eight36) 2) (by decide) (by decide +kernel)
  have cheap54 : (p8% LinearArc) 36 54 1000000 :=
    (p8% extendLinear) (k:=51) (E:=820000) (fun q low nz len => (p7% excursion36_51) q low nz len)
      ((p8% eight36) 1) (by decide) (by decide +kernel)
  have cheap57 : (p8% LinearArc) 36 57 1700000 :=
    (p8% extendLinear) (k:=55) (E:=1700000) cheap (five 2) le_rfl (by decide +kernel)
  have nine (j : ℕ) : Open₁₃ 36 (j+57) (57002450+effectiveRiseBudget j 33354000) := by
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
    have high : (50:ℝ) ≤ High₁₃ (2^36) (circuitValleys x cs) := by exact_mod_cast count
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
    have high : (55:ℝ) ≤ High₁₃ (2^36) (circuitValleys x cs) := by exact_mod_cast count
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
    have high : (60:ℝ) ≤ High₁₃ (2^36) (circuitValleys x cs) := by exact_mod_cast count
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
  have o62 : Open₁₃ 36 62 (13200+80618458) := fun q l n =>
    viaPrefix13 (B:=36) (n:=6) (by decide) (by decide) (by decide)
      (fun q l n => (p9% compactRow6) q l n) t56 q l (by omega)
  have o63 : Open₁₃ 36 63 (13200+127780337) := fun q l n =>
    viaPrefix13 (B:=36) (n:=6) (by decide) (by decide) (by decide)
      (fun q l n => (p9% compactRow6) q l n) t57 q l (by omega)
  have ht := (p8% countCompletedCapped) (B:=36) (h:=63) (E:=2728900) p ne (by omega)
    (by omega : cs.length*36+63*2728900 < _) ((p8% closedFalls) p ne (by omega)) (by decide) (by
      intro u v ds q low nz len
      by_cases s : ds.length≤51
      · have old := (p7% excursion36_51) q low nz s
        omega
      by_cases before : ds.length≤62
      · have cost := o62 q low before
        omega
      have cost := o63 q low len
      omega)
  have med : (64:ℝ) ≤ High₁₃ (2^36) (circuitValleys x cs) := by exact_mod_cast ht
  have top : (56:ℝ) ≤ High₁₃ (2^49) (circuitValleys x cs) := by exact_mod_cast hu
  have mix := (p7% twiceDiscounted) (T:=2^36) (U:=2^49) (by decide) (by decide) (by decide)
    _ floor
  rw [(p5% valley_len)] at mix
  apply small.not_ge
  apply (p7% cut397573379) hk pos
  apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
  norm_num only [Nat.reducePow] at med top
  norm_num
  linarith only [med,top,sz]

/-- From the 397,573,379 gate to a contradiction at 70 or 71 circuits. All valleys reach
`2^34`; at most 1, 2, 3, 4, 5, 9 lie below `2^35, 2^36, 2^38, 2^42, 2^49, 2^84`. -/
private theorem close71 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs≠[])
    (lo : 70≤cs.length) (size : cs.length≤71) (four : 397573379≤circuitOdds cs)
    (floor : ∀v∈circuitValleys x cs, 4≤v) : False := by
  obtain ⟨_,_,t34,g34,_⟩ := budgets13 (B:=34) (n:=8) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow8) q l n)
  obtain ⟨m35,q35,t35,g35,_⟩ := budgets13 (B:=35) (n:=7) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow7) q l n)
  obtain ⟨m36,q36,t36',g36,_⟩ := budgets13 (B:=36) (n:=6) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow6) q l n)
  obtain ⟨m38,q38,t38,g38,_⟩ := budgets13 (B:=38) (n:=5) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow5) q l n)
  obtain ⟨m42,q42,t42,g42,_⟩ := budgets13 (B:=42) (n:=4) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow4) q l n)
  obtain ⟨m49,q49,t49,g49,far49⟩ := budgets13 (B:=49) (n:=3) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow3) q l n)
  have all34 : ∀v∈circuitValleys x cs, 2^34≤v := by
    by_cases sm : circuitOdds cs≤13200+609857490
    · exact closing13 (B:=34) (m:=71) p ne size four floor (by decide) (by decide) (by decide)
        (fun q l n => g34 q l n) (fun q l n => t34 q l n)
    · exact (p5% floorOfBudget) p size (by omega) (fun q l n => g34 q l n)
  have c35 := count13 (B:=35) (h:=69) (E:=5761000) p ne size (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m35 q l n) (fun q l n => q35 q l n) (fun q l n => t35 q l n)
    (fun q l n => g35 q l n)
  have c36 := count13 (B:=36) (h:=68) (E:=5846000) p ne size (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m36 q l n) (fun q l n => q36 q l n) (fun q l n => t36' q l n)
    (fun q l n => g36 q l n)
  have c38 := count13 (B:=38) (h:=67) (E:=5933000) p ne size (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m38 q l n) (fun q l n => q38 q l n) (fun q l n => t38 q l n)
    (fun q l n => g38 q l n)
  have c42 := count13 (B:=42) (h:=66) (E:=6023000) p ne size (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m42 q l n) (fun q l n => q42 q l n) (fun q l n => t42 q l n)
    (fun q l n => g42 q l n)
  have c49 := count13 (B:=49) (h:=65) (E:=6116000) p ne size (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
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
      · have cost := t36 q low s
        omega
      by_cases s60 : ds.length≤60
      · have cost := t60 q low s60
        omega
      by_cases s61 : ds.length≤61
      · have cost := t61 q low s61
        omega
      have cost := t62 q low len
      omega)
  have r35 : (70:ℝ) ≤ High₁₃ (2^35) (circuitValleys x cs) := by exact_mod_cast c35
  have r36 : (69:ℝ) ≤ High₁₃ (2^36) (circuitValleys x cs) := by exact_mod_cast c36
  have r38 : (68:ℝ) ≤ High₁₃ (2^38) (circuitValleys x cs) := by exact_mod_cast c38
  have r42 : (67:ℝ) ≤ High₁₃ (2^42) (circuitValleys x cs) := by exact_mod_cast c42
  have r49 : (66:ℝ) ≤ High₁₃ (2^49) (circuitValleys x cs) := by exact_mod_cast c49
  have r84 : (62:ℝ) ≤ High₁₃ (2^84) (circuitValleys x cs) := by exact_mod_cast c84
  have sz : (cs.length:ℝ) ≤ 71 := by exact_mod_cast size
  have mix := sevenBands _ all34
  rw [(p5% valley_len)] at mix
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) floor).1
  obtain ⟨l,u,a,b⟩ := (p5% narrow_logs)
  have big : 6586818670≤circuitOdds cs := by
    apply directed_gap_cutoff (p:=9809721694) (q:=6189245291) (P:=630138897) (Q:=397573379)
      (by decide) hk (by decide) (by push_cast; linarith only [l,u,a,b]) pos
    apply (individual_reciprocal_gap p ne).trans_le
    norm_num only [logGap,Nat.cast_ofNat]
    norm_num only [Nat.reducePow,Nat.cast_ofNat] at mix r35 r36 r38 r42 r49 r84
    linarith only [mix,r35,r36,r38,r42,r49,r84,sz,l,u,a,b]
  apply finish71 p ne size
  apply (p5% floorOfBudget) p (size.trans (by decide : 71≤3+68)) _ (fun q l n => far49 q l n)
  exact lt_of_lt_of_le
    (by decide +kernel : 13200+(384768080+effectiveRiseBudget 6 225089410)<6586818670) big

/-- A certified valley floor of 4,563,410,944 excludes every size through 71. -/
theorem seventy_one_of_floor_4563410944 (floor : (p8% ValleyFloor) 4563410944)
    {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs≠[]) (size : cs.length≤71) :
    x=1 := by
  by_cases sm : cs.length≤69
  · exact sixty_nine_of_floor_4563410944 floor p ne sm
  by_contra nx
  have f := floor p ne nx
  exact close71 p ne (by omega) size (gateway71 p ne (by omega) size f)
    (fun v hv => (by decide : 4≤4563410944).trans (f v hv))

/-- **Seventy-one maximal circuits, unconditionally.** Every nonempty positive closed
path with at most 71 maximal circuits starts at one. -/
theorem seventy_one_circuit_exclusion {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 71) : x=1 :=
  seventy_one_of_floor_4563410944
    (fun q nz nx => (p5% Descent.floor_of_hits) q nz nx raw_floor_4563410944) p ne size

/-- The landmark size 70. -/
theorem seventy_circuit_exclusion {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 70) : x=1 :=
  seventy_one_circuit_exclusion p ne (size.trans (by decide))

/-! ### Conditional ceiling under a `2^71` valley floor: 114 circuits -/

private theorem from138to24527 {m A : ℕ} (tail : Open₁₃ 24527 m A) :
    Open₁₃ 138 (m+22) (41706+A) := by
  intro x y cs p cap len
  have bound :=
    (p6% extend138) ((p6% extend224) ((p6% extend363) ((p6% extend583)
      ((p6% extend942) ((p6% extend1512) ((p6% extend2417) ((p6% extend3852)
      ((p6% extend6128) ((p6% extend9737) ((p6% extend15458) tail))))))))))
      p cap (by omega)
  omega

private theorem chainAll {m A : ℕ} (tail : Open₁₃ 225089410 m A) :
    Open₁₃ 24527 (m+38) (384726281+A) := by
  intro x y cs p cap len
  have h := chain0 (chain1 (chain2 (chain3 (chain4 (chain5 tail))))) p cap (by omega)
  omega

private theorem open84_114 :
    Open₁₃ 84 114 (384768080+effectiveRiseBudget11 52 225089410) := by
  intro x y cs p cap len
  exact to62 (m:=52) (fun pp sm sz =>
    open_overlap_rise_budget11 pp sz ((p5% bits_of_cap) sm)) p cap (by omega)

private theorem open138_114 :
    Open₁₃ 138 114 (384767987+effectiveRiseBudget11 54 225089410) := by
  intro x y cs p cap len
  have h := from138to24527 (chainAll (m:=54) (fun pp sm sz =>
    open_overlap_rise_budget11 pp sz ((p5% bits_of_cap) sm))) p cap (by omega)
  omega

/-- **Conditional ceiling.** If every valley of every nontrivial closed path is at
least `2^71`, then every nonempty closed path with at most 114 maximal circuits
starts at one. Wave 12A's rows gave 112. -/
theorem hundred_fourteen_of_valley_floor_71 (floor : (p8% ValleyFloor) (2^71))
    {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs≠[])
    (size : cs.length≤114) : x=1 := by
  by_contra nx
  have f := floor p ne nx
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by positivity) f).1
  obtain ⟨a,b,c,d⟩ := (p7% growthLogs)
  have high : 39*10^17 < circuitOdds cs := by
    apply linear_gap_cutoff (p:=6724555128221608268) (q:=4242721909926539673) (by decide) hk pos
      ((p7% commonGap) p ne size (by positivity) f)
    · push_cast; linarith only [a,b,c,d]
    · norm_num; linarith only [a,b,c,d]
  have f84 := (p5% floorOfBudget) p size
    (lt_trans (by decide +kernel :
      384768080+effectiveRiseBudget11 52 225089410 < 39*10^17) high)
    (fun q l n => open84_114 q l n)
  have big : 29*10^21 < circuitOdds cs := by
    apply linear_gap_cutoff (p:=12261796429850908150604) (q:=7736332199829210068325)
      (by decide) hk pos ((p7% commonGap) p ne size (by positivity) f84)
    · push_cast; linarith only [a,b,c,d]
    · norm_num; linarith only [a,b,c,d]
  have f138 := (p5% floorOfBudget) p size
    (lt_trans (by decide +kernel :
      384767987+effectiveRiseBudget11 54 225089410 < 29*10^21) big)
    (fun q l n => open138_114 q l n)
  have huge : 10^39 < circuitOdds cs := by
    apply linear_gap_cutoff (p:=2156746803310104260960438025216078994304)
      (q:=1360755729128472664464206788894048264735)
      (by decide) hk pos ((p7% commonGap) p ne size (by positivity) f138)
    · push_cast; linarith only [a,b,c,d]
    · norm_num; linarith only [a,b,c,d]
  have upper := ((t8_rotation_ceilings p ne).2.1 (size.trans (by decide))).2
  omega

/-- The same ceiling from raw convergence of every positive start below `2^71`. -/
theorem hundred_fourteen_of_raw_two_pow_71
    (raw : ∀ {z : ℕ}, 0<z → z<2^71 → ∃ t, iter t z=1)
    {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (size : cs.length ≤ 114) : x=1 :=
  hundred_fourteen_of_valley_floor_71
    (fun q nz nx => (p5% Descent.floor_of_hits) q nz nx raw) p ne size

end Chain

#print axioms dfits_cofactor_odd
#print axioms dfits_rise_locking
#print axioms dfits_affine_nat
#print axioms dfits_fall_locking
#print axioms dpair_interface
#print axioms dpair_cross_locking
#print axioms coupled_two_circuit
#print axioms coupled_three_circuit
#print axioms circuitOdds_rotate
#print axioms circuitSteps_rotate
#print axioms cutDen_rotate
#print axioms fallSum_append
#print axioms fallSum_rotate
#print axioms dpath_valid
#print axioms dpath_split
#print axioms dpath_join
#print axioms dpath_rotate
#print axioms dfits_unique
#print axioms dpath_unique
#print axioms all_cuts_identity
#print axioms cutDen_odd
#print axioms fallSum_even
#print axioms cutDen_le_fallSum
#print axioms cut_dvd_step
#print axioms dfits_of_cut
#print axioms dpath_cycle_iff_cut_dvd
#print axioms circuit_cycle_iff_cut_dvd
#print axioms cut_dvd_rotate
#print axioms reduced_denominator_dvd
#print axioms signature_23_iff
#print axioms signature_251_iff
#print axioms signature_341_iff
#print axioms signature_283_iff
#print axioms signature_187_iff
#print axioms order_matters
#print axioms countermodel_signatures_blocked
#print axioms negative_signature_blocked
#print axioms cut2_eq
#print axioms cut3_eq
#print axioms two_circuit_census
#print axioms two_circuit_coupled_sieve
#print axioms three_circuit_coupled_sieve
#print axioms rises_le_of_valley_ceiling
#print axioms window_valley_bound
#print axioms closesWindow_excludes
#print axioms closesWindow_family
#print axioms no_cycle_in_square_window
#print axioms three_pow_le
#print axioms cellTest_sound
#print axioms pairCell_one
#print axioms rowGo_sound
#print axioms rowCheck_sound
#print axioms groupSound
#print axioms rowSound
#print axioms seventy_one_of_floor_4563410944
#print axioms seventy_one_circuit_exclusion
#print axioms seventy_circuit_exclusion
#print axioms hundred_fourteen_of_valley_floor_71
#print axioms hundred_fourteen_of_raw_two_pow_71

end Collatz.Wave13A
