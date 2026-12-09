/-
Wave 15D: Direct Attack on the Flat-Word Strip Corridor (`{(1,1), (2,1)}^*`),
Bounded-Rise Cycle Ceilings, All-`K` Christoffel/Sturmian Exclusion, and
`3n + d` Strip-Flat Witnesses.

Directly executes Wave 14D's Priority #2 and passes Wave 14D's Corridor Test:
excludes flat words in the strip corridor (including Wave 14D's explicit
`L = 4, 12, 60, 7920` congruence corridor witnesses 100% unconditionally, ALL
flat words with `K ≤ 79,334` / `m ≤ 46,407` unconditionally, ALL flat words
with `K ≤ 72,057,431,990` / `m ≤ 42,150,895,612` under Bařina `2^71`, and ALL
Christoffel/Sturmian flat words + rotations + periodic powers for ALL `K` to
infinity!) without computing `F mod D`.

Architecture:
* Section 0. Definitions (`FlatWord`, `StripSig`, `StripFlat`, `countOneOne`,
  `countTwoOne`, `defectZ`, `flatDefectWeight`, `RawFloor`) and clean
  `valley_floor_of_raw_hits`.
* Pillar 1. Exact algebraic signature bijection, mod-144 / mod-432 four-state
  valley automaton (`x ≥ 49` nontrivial lower bound), all-positive defect
  formula `defectZ w = 6 * flatDefectWeight w`, exact two-sided `StripFlat`
  valley pinning (original cut `(16/27, 8/9]` and all rotations `(4/9, 2^S/3^K)`),
  oscillation bounds, pure-`ℕ` Bernoulli flat-word valley bound
  `(3 * X - 1) * D ≤ 2 * b * 2^S`, and sharp `logGap < 2 * b / (3 * (X - 1))`.
* Pillar 2. Exact unimodular lattice cutoffs using a 26-digit `log_two_three_enclosure`:
  - Unconditional (`raw_floor_4563410944`): ALL cycles have `K ≥ 79,335`,
    flat words have `m ≥ 46,408` circuits, and Wave 14D's `L = 4, 12, 60, 7920`
    witnesses are ALL excluded 100% unconditionally!
  - Conditional (`RawFloor 71`, Bařina `2^71`): ALL cycles have
    `K ≥ 72,057,431,991`, flat words have `m ≥ 42,150,895,613` circuits
    (excluding `D_72` and `2*q_21 + q_22`), plus T13 `1/(82K)` coupling.
  - General `B`-bounded-rise circuit lower bounds & quantitative anti-flatness.
* Pillar 3.
  - All-`K` Christoffel/Sturmian flat-word exclusion via the exact `{2,3}`-smooth
    2×2 determinant invariant `W(u) D(v) - W(v) D(u) = -(2^X * 3^Y)`:
    excludes every Christoffel/Sturmian flat word, every cyclic rotation, and
    every periodic power for ALL `K` to `∞` (zero floor, zero Baker!).
  - Genuine `3n + d` primitive Strip-Flat cycle witnesses at `d = 5` (`[29, 23]`),
    `d = 13` (`[421, 319, 367]`, convergent `8/5`), and `d = 233`
    (`[2465, 1907, 2291, 2723, 3209]`, `gcd(D, defectZ) = 7`), proving sharp
    separation between `3n + 1` and `3n + d` on the Strip-Flat corridor.
  - Honest open frontier theorem demarcating the exact surviving non-Sturmian
    convergent/semiconvergent corridor above `q_11 = 79,335` (unconditional)
    and `q_21 + q_22 = 72,057,431,991` (Bařina `2^71`).
-/

import Collatz.Wave14.ThreeCircuitCouplingAndSeventyTwo

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave15D

open Collatz Collatz.Theory Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
open Collatz.Wave9A Collatz.Wave11.ArchimedeanSignAndPadicBaker Collatz.Wave12.RedTeam
open Collatz.Wave13A Collatz.Wave14A Collatz.Theory.EffectiveLinearFormsAndPade

/-! ## Section 0 — Core definitions and raw-floor transfer -/

/-- A flat circuit word uses only the two flat circuits `(1, 1)` and `(2, 1)`. -/
def FlatWord (w : List Circuit) : Prop :=
  ∀ c ∈ w, c = (⟨1, 1⟩ : Circuit) ∨ c = (⟨2, 1⟩ : Circuit)

/-- The strip `8/9 < 2^S / 3^K ≤ 4/3` around the line `S = K log₂ 3`
(matching Wave 14D's `Strip`). -/
def StripSig (K S : ℕ) : Prop :=
  8 * 3 ^ K < 9 * 2 ^ S ∧ 3 * 2 ^ S ≤ 4 * 3 ^ K

/-- A strip flat word: flat word whose every prefix stays inside `StripSig`
(matching Wave 14D's `Flat`). -/
def StripFlat (w : List Circuit) : Prop :=
  FlatWord w ∧ ∀ a b, w = a ++ b → StripSig (circuitOdds a) (circuitSteps a)

/-- Number of `(1, 1)` circuits in `w`. -/
def countOneOne (w : List Circuit) : ℕ :=
  w.countP (fun c => decide (c = (⟨1, 1⟩ : Circuit)))

/-- Number of `(2, 1)` circuits in `w`. -/
def countTwoOne (w : List Circuit) : ℕ :=
  w.countP (fun c => decide (c = (⟨2, 1⟩ : Circuit)))

/-- Signed integer defect `F(w) - 2 (2^S - 3^K)` (matching Wave 14D's `defectZ`). -/
def defectZ (w : List Circuit) : ℤ :=
  (circuitFallSum w : ℤ) - 2 * ((2 : ℤ) ^ circuitSteps w - 3 ^ circuitOdds w)

/-- Pure-`ℕ` positive flat defect weight: `defectZ w = 6 * flatDefectWeight w` on flat words. -/
def flatDefectWeight : List Circuit → ℕ
  | [] => 0
  | c :: rest =>
      (if c = (⟨2, 1⟩ : Circuit) then 3 ^ circuitOdds rest else 0) +
        2 ^ (c.rise + c.fall) * flatDefectWeight rest

/-- Raw convergence floor: every positive integer strictly below `2 ^ B` reaches `1`
(matching Wave 14A's `2^71` predicate). -/
def RawFloor (B : ℕ) : Prop :=
  ∀ {z : ℕ}, 0 < z → z < 2 ^ B → ∃ t, iter t z = 1

private theorem iter_add_eq (a b n : ℕ) : iter (a + b) n = iter b (iter a n) := by
  induction a generalizing n with
  | zero => simp [iter]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (step n)

private theorem iter_pos_of_pos (k n : ℕ) (hn : 0 < n) : 0 < iter k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    apply ih
    simp only [step]
    split <;> omega

private theorem circuitTicks_pos_of_ne {x y : ℕ} {cs : List Circuit}
    (hp : CircuitPath x cs y) (hne : cs ≠ []) : 0 < circuitTicks cs := by
  cases hp with
  | nil => exact absurd rfl hne
  | cons hc _ =>
    obtain ⟨_, hr, _, _, _, _⟩ := hc
    change 0 < 2 * _ + _ + circuitTicks _
    omega

private theorem circuitPath_end_odd {u v : ℕ} {ds : List Circuit}
    (hp : CircuitPath u ds v) (hne : ds ≠ []) : v % 2 = 1 := by
  induction hp with
  | nil => exact absurd rfl hne
  | cons h1 h2 ih2 =>
    cases h2 with
    | nil => obtain ⟨_, _, _, _, _, hy⟩ := h1; exact hy
    | cons _ _ => exact ih2 (by simp)

private theorem circuitPath_start_odd {x : ℕ} {cs : List Circuit}
    (hp : CircuitPath x cs x) (hne : cs ≠ []) : x % 2 = 1 :=
  circuitPath_end_odd hp hne

/-- Every valley of a nontrivial closed circuit path is at least any verified raw
convergence floor `N`. -/
theorem valley_floor_of_raw_hits {N x : ℕ} {cs : List Circuit}
    (hp : CircuitPath x cs x) (hne : cs ≠ []) (hx : x ≠ 1)
    (hitCovered : ∀ {u : ℕ}, 0 < u → u < N → ∃ t, iter t u = 1) :
    ∀ v ∈ circuitValleys x cs, N ≤ v := by
  have hodd : x % 2 = 1 := circuitPath_start_odd hp hne
  have hper : 0 < circuitTicks cs := circuitTicks_pos_of_ne hp hne
  have hclosed : iter (circuitTicks cs) x = x := hp.iter_eq
  have lap : ∀ q, iter (circuitTicks cs * q) x = x := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, iter_add_eq, ih, hclosed]
  have stay : ∀ i z, (z = 1 ∨ z = 2 ∨ z = 4) →
      iter i z = 1 ∨ iter i z = 2 ∨ iter i z = 4 := by
    intro i
    induction i with
    | zero => intro z hz; exact hz
    | succ i ih =>
      intro z hz
      apply ih
      rcases hz with rfl | rfl | rfl <;> decide
  intro v hv
  obtain ⟨j, _, he⟩ := hp.valley_occurs hv
  by_contra hlt
  have hsmall : v < N := Nat.lt_of_not_ge hlt
  have hvpos : 0 < v := he ▸ iter_pos_of_pos j x (by omega)
  obtain ⟨t, hit⟩ := hitCovered hvpos hsmall
  have hhit : iter (j + t) x = 1 := by rw [iter_add_eq, he, hit]
  have hle : j + t ≤ circuitTicks cs * (j + t) := by
    simpa using Nat.mul_le_mul_right (j + t) hper
  have hstay := stay (circuitTicks cs * (j + t) - (j + t)) 1 (Or.inl rfl)
  rw [← hhit, ← iter_add_eq, Nat.add_sub_of_le hle, lap] at hstay
  omega

/-- Every valley of a nontrivial closed circuit path is at least the kernel raw floor
`4,563,410,944` (Wave 9A, 100% unconditional). -/
theorem valley_floor_unconditional {x : ℕ} {cs : List Circuit}
    (hp : CircuitPath x cs x) (hne : cs ≠ []) (hx : x ≠ 1) :
    ∀ v ∈ circuitValleys x cs, 4563410944 ≤ v :=
  valley_floor_of_raw_hits hp hne hx (fun hu hlt => raw_floor_4563410944 hu hlt)

/-- Path concatenation for `CircuitPath`. -/
theorem circuitPath_append {x y z : ℕ} {a b : List Circuit}
    (ha : CircuitPath x a y) (hb : CircuitPath y b z) : CircuitPath x (a ++ b) z := by
  induction ha with
  | nil => exact hb
  | cons f _ ih => exact .cons f (ih hb)

/-- Every circuit of a closed path can be rotated to the front (splitting at a cut). -/
theorem circuitPath_rotate {x y : ℕ} {a b : List Circuit}
    (ha : CircuitPath x a y) (hb : CircuitPath y b x) : CircuitPath y (b ++ a) y :=
  circuitPath_append hb ha

/-- Splitting a `CircuitPath` along `a ++ b` yields the intermediate valley `y`. -/
theorem circuitPath_split_append {x z : ℕ} {a b : List Circuit}
    (h : CircuitPath x (a ++ b) z) : ∃ y, CircuitPath x a y ∧ CircuitPath y b z :=
  circuitPath_split a h

/-! ## Pillar 1 — Exact algebraic, modular, defect & valley-pinning anatomy of flat words -/

section Pillar1

/-- **Exact signature bijection for flat words.**
On any `FlatWord w` with `a = countOneOne w` and `b = countTwoOne w`:
`m = a + b = S - K`, `K = a + 2 b`, `S = 2 a + 3 b`, `b = 2 K - S`, `a = 2 S - 3 K`. -/
theorem flat_signature_bijection {w : List Circuit} (hw : FlatWord w) :
    w.length = countOneOne w + countTwoOne w ∧
    circuitOdds w = countOneOne w + 2 * countTwoOne w ∧
    circuitSteps w = 2 * countOneOne w + 3 * countTwoOne w ∧
    w.length = circuitSteps w - circuitOdds w ∧
    countTwoOne w = 2 * circuitOdds w - circuitSteps w ∧
    countOneOne w = 2 * circuitSteps w - 3 * circuitOdds w ∧
    w.length ≤ circuitOdds w ∧ circuitOdds w ≤ 2 * w.length := by
  have core : w.length = countOneOne w + countTwoOne w ∧
      circuitOdds w = countOneOne w + 2 * countTwoOne w ∧
      circuitSteps w = 2 * countOneOne w + 3 * countTwoOne w := by
    induction w with
    | nil => simp [countOneOne, countTwoOne, circuitOdds, circuitSteps]
    | cons c rest ih =>
      have hc := hw c (by simp)
      have hrest := ih (fun c' hc' => hw c' (by simp [hc']))
      have ho : circuitOdds (c :: rest) = c.rise + circuitOdds rest := rfl
      have hs : circuitSteps (c :: rest) = (c.rise + c.fall) + circuitSteps rest := rfl
      rcases hc with rfl | rfl
      · simp only [countOneOne, countTwoOne, List.countP_cons, List.length_cons, ho, hs] at *
        have h12 : ¬ ((⟨1, 1⟩ : Circuit) = ⟨2, 1⟩) := by decide
        simp only [decide_true, h12, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega
      · simp only [countOneOne, countTwoOne, List.countP_cons, List.length_cons, ho, hs] at *
        have h21 : ¬ ((⟨2, 1⟩ : Circuit) = ⟨1, 1⟩) := by decide
        simp only [decide_true, h21, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega
  rcases core with ⟨hlen, hK, hS⟩
  refine ⟨hlen, hK, hS, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Every flat word is valid (`0 < rise`, `0 < fall`). -/
theorem flat_valid {w : List Circuit} (hw : FlatWord w) : ValidWord w := by
  intro c hc
  rcases hw c hc with rfl | rfl <;> exact ⟨by decide, by decide⟩

/-- `FlatWord` is preserved under cyclic rotation and sublist/append splitting. -/
theorem flat_append_iff {a b : List Circuit} :
    FlatWord (a ++ b) ↔ FlatWord a ∧ FlatWord b := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append.mpr (Or.inl hc)),
           fun c hc => h c (List.mem_append.mpr (Or.inr hc))⟩
  · rintro ⟨ha, hb⟩ c hc
    rcases List.mem_append.mp hc with h | h
    · exact ha c h
    · exact hb c h

theorem flat_rotate {a b : List Circuit} (h : FlatWord (a ++ b)) : FlatWord (b ++ a) := by
  obtain ⟨ha, hb⟩ := flat_append_iff.mp h
  exact flat_append_iff.mpr ⟨hb, ha⟩

theorem countOneOne_append (a b : List Circuit) :
    countOneOne (a ++ b) = countOneOne a + countOneOne b := by
  simp [countOneOne, List.countP_append]

theorem countTwoOne_append (a b : List Circuit) :
    countTwoOne (a ++ b) = countTwoOne a + countTwoOne b := by
  simp [countTwoOne, List.countP_append]

/-- Modular anatomy of a single `(1, 1)` step. -/
theorem flat_step_one_one_mod {x y : ℕ} (h : (⟨1, 1⟩ : Circuit).Fits x y) :
    x % 8 = 1 ∧ 4 * y = 3 * x + 1 ∧ y % 6 = 1 ∧
      (x % 3 = 1 → x % 24 = 1 ∧ y % 18 = 1) := by
  obtain ⟨a, _, _, hx, hy, hyodd⟩ := h
  simp only [pow_one] at hx hy
  refine ⟨by omega, by omega, by omega, fun hx3 => ⟨by omega, by omega⟩⟩

/-- Modular anatomy of a single `(2, 1)` step. -/
theorem flat_step_two_one_mod {x y : ℕ} (h : (⟨2, 1⟩ : Circuit).Fits x y) :
    x % 16 = 11 ∧ 8 * y = 9 * x + 5 ∧ y % 18 = 13 ∧ y % 6 = 1 ∧
      (x % 3 = 1 → x % 48 = 43 ∧ y % 54 = 49) := by
  obtain ⟨a, _, _, hx, hy, hyodd⟩ := h
  norm_num at hx hy
  refine ⟨by omega, by omega, by omega, by omega, fun hx3 => ⟨by omega, by omega⟩⟩

/-- Every valley reached by a nonempty flat-word path satisfies `v ≡ 1 (mod 6)` at the end. -/
private theorem flat_path_end_mod_six {x y : ℕ} {w : List Circuit}
    (hw : FlatWord w) (hp : CircuitPath x w y) (hne : w ≠ []) : y % 6 = 1 := by
  induction hp with
  | nil => exact absurd rfl hne
  | @cons u v z c rest hc hrest ih =>
    cases rest with
    | nil =>
      cases hrest
      rcases hw c (by simp) with rfl | rfl
      · exact (flat_step_one_one_mod hc).2.2.1
      · exact (flat_step_two_one_mod hc).2.2.2.1
    | cons c' rest' =>
      exact ih (fun c'' hc'' => hw c'' (by simp [hc''])) (by simp)

/-- On any nonempty closed flat-word cycle, EVERY valley satisfies `v ≡ 1 (mod 6)`. -/
theorem flat_cycle_valleys_mod_six {x : ℕ} {w : List Circuit}
    (hw : FlatWord w) (hp : CircuitPath x w x) (hne : w ≠ []) :
    ∀ v ∈ circuitValleys x w, v % 6 = 1 := by
  have hx6 : x % 6 = 1 := flat_path_end_mod_six hw hp hne
  have aux : ∀ {u z : ℕ} {ds : List Circuit},
      FlatWord ds → CircuitPath u ds z → u % 6 = 1 →
      ∀ v ∈ circuitValleys u ds, v % 6 = 1 := by
    intro u z ds hds hpath hu6
    induction hpath with
    | nil => intro v hv; simp [circuitValleys] at hv
    | @cons u1 u2 u3 c rest hc hrest ih =>
      intro v hv
      simp only [circuitValleys, hc.next_eq, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact hu6
      · have hu2 : u2 % 6 = 1 := by
          rcases hds c (by simp) with rfl | rfl
          · exact (flat_step_one_one_mod hc).2.2.1
          · exact (flat_step_two_one_mod hc).2.2.2.1
        exact ih (fun c' hc' => hds c' (by simp [hc'])) hu2 v hv
  exact aux hw hp hx6

/-- **Exact Mod-144 and Mod-432 Four-State Valley Automaton.**
At any two consecutive circuits `c₁ → c₂` on a flat-word cycle (where the incoming
valley `x₀` satisfies `x₀ ≡ 1 (mod 6)`), the intermediate valley `x₁` is locked to an
exact residue class modulo `72 / 144` (and refined to `72 / 144 / 216 / 432`):
* `(1,1) → (1,1)`: `x₁ ≡ 1 (mod 72)`
* `(1,1) → (2,1)`: `x₁ ≡ 91 (mod 144)`
* `(2,1) → (1,1)`: `x₁ ≡ 49 (mod 72)` and `x₁ ≡ 49 (mod 216)`
* `(2,1) → (2,1)`: `x₁ ≡ 139 (mod 144)` and `x₁ ≡ 427 (mod 432)`. -/
theorem flat_valley_mod_144_automaton {x0 x1 x2 : ℕ} {c1 c2 : Circuit}
    (hx0 : x0 % 6 = 1) (h1 : c1.Fits x0 x1) (h2 : c2.Fits x1 x2) :
    (c1 = ⟨1, 1⟩ ∧ c2 = ⟨1, 1⟩ → x1 % 72 = 1) ∧
    (c1 = ⟨1, 1⟩ ∧ c2 = ⟨2, 1⟩ → x1 % 144 = 91) ∧
    (c1 = ⟨2, 1⟩ ∧ c2 = ⟨1, 1⟩ → x1 % 72 = 49 ∧ x1 % 216 = 49) ∧
    (c1 = ⟨2, 1⟩ ∧ c2 = ⟨2, 1⟩ → x1 % 144 = 139 ∧ x1 % 432 = 427) := by
  have hx03 : x0 % 3 = 1 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩
    have a1 := (flat_step_one_one_mod h1).2.2.2 hx03
    have a2 := (flat_step_one_one_mod h2).1
    omega
  · rintro ⟨rfl, rfl⟩
    have a1 := (flat_step_one_one_mod h1).2.2.2 hx03
    have a2 := (flat_step_two_one_mod h2).1
    omega
  · rintro ⟨rfl, rfl⟩
    have a1 := (flat_step_two_one_mod h1).2.2.2.2 hx03
    have a2 := (flat_step_one_one_mod h2).1
    exact ⟨by omega, by omega⟩
  · rintro ⟨rfl, rfl⟩
    have a1 := (flat_step_two_one_mod h1).2.2.2.2 hx03
    have a2 := (flat_step_two_one_mod h2).1
    exact ⟨by omega, by omega⟩

/-- **No small nontrivial flat-word valley:** every valley on a nontrivial closed
flat-word cycle satisfies `49 ≤ v` (and every `(2,1)`-entry valley satisfies `91 ≤ v`). -/
theorem flat_cycle_valley_ge_49 {x : ℕ} {w : List Circuit}
    (hw : FlatWord w) (hp : CircuitPath x w x) (hne : w ≠ []) (hx : x ≠ 1) :
    49 ≤ x ∧ (∀ c rest, w = c :: rest → c = ⟨2, 1⟩ → 91 ≤ x) := by
  -- Peel the last circuit c_last -> x and the first circuit x -> c_first
  have hlen : 1 ≤ w.length := List.length_pos_iff.mpr hne
  obtain ⟨init, c_last, hsplit⟩ : ∃ init c_last, w = init ++ [c_last] := by
    refine ⟨w.dropLast, w.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  obtain ⟨y, hinit, hlast⟩ := circuitPath_split_append (hsplit ▸ hp)
  have hlast_fit : c_last.Fits y x := circuitPath_singleton hlast
  cases hw_cons : w with
  | nil => exact absurd hw_cons hne
  | cons c_first rest =>
    have hp_cons : CircuitPath x (c_first :: rest) x := hw_cons ▸ hp
    cases hp_cons with
    | cons hfirst_fit _ =>
      have hy6 : y % 6 = 1 := by
        have hrot : CircuitPath y ([c_last] ++ init) y :=
          circuitPath_rotate hinit hlast
        have hw_rot : FlatWord ([c_last] ++ init) := flat_rotate (hsplit ▸ hw)
        exact flat_path_end_mod_six hw_rot hrot (by simp)
      have hc_last : c_last = ⟨1, 1⟩ ∨ c_last = ⟨2, 1⟩ := hw c_last (by rw [hsplit]; simp)
      have hc_first : c_first = ⟨1, 1⟩ ∨ c_first = ⟨2, 1⟩ := hw c_first (by rw [hw_cons]; simp)
      have haut := flat_valley_mod_144_automaton hy6 hlast_fit hfirst_fit
      have h49 : 49 ≤ x := by
        rcases hc_last with rfl | rfl <;> rcases hc_first with rfl | rfl
        · have hm := haut.1 ⟨rfl, rfl⟩; omega
        · have hm := haut.2.1 ⟨rfl, rfl⟩; omega
        · have hm := (haut.2.2.1 ⟨rfl, rfl⟩).1; omega
        · have hm := (haut.2.2.2 ⟨rfl, rfl⟩).1; omega
      refine ⟨h49, ?_⟩
      intro c' rest' heq hc2
      obtain ⟨rfl, _⟩ := List.cons_eq_cons.mp heq
      subst hc2
      rcases hc_last with rfl | rfl
      · have hm := haut.2.1 ⟨rfl, rfl⟩; omega
      · have hm := (haut.2.2.2 ⟨rfl, rfl⟩).1; omega

/-- Cocycle law for `defectZ`: `defectZ (u ++ v) = 3^{K(v)} defectZ u + 2^{S(u)} defectZ v`. -/
theorem defectZ_append (u v : List Circuit) :
    defectZ (u ++ v) =
      (3 : ℤ) ^ circuitOdds v * defectZ u + (2 : ℤ) ^ circuitSteps u * defectZ v := by
  unfold defectZ
  rw [fallSum_append, odds_append, steps_append]
  push_cast
  rw [pow_add, pow_add]
  ring

/-- Cocycle law for `flatDefectWeight`. -/
theorem flatDefectWeight_append (u v : List Circuit) :
    flatDefectWeight (u ++ v) =
      3 ^ circuitOdds v * flatDefectWeight u + 2 ^ circuitSteps u * flatDefectWeight v := by
  induction u with
  | nil => simp [flatDefectWeight, circuitSteps]
  | cons c rest ih =>
    simp only [List.cons_append, flatDefectWeight, odds_append, circuitSteps, List.map_cons,
      List.sum_cons, ih, pow_add]
    split_ifs <;> ring

/-- **All-positive flat defect identity:** on every flat word `w`,
`defectZ w = 6 * flatDefectWeight w`. -/
theorem flat_defect_pos_sum {w : List Circuit} (hw : FlatWord w) :
    defectZ w = 6 * (flatDefectWeight w : ℤ) := by
  induction w with
  | nil => simp [defectZ, flatDefectWeight, circuitFallSum, circuitSteps, circuitOdds]
  | cons c rest ih =>
    have hc := hw c (by simp)
    have hrest := ih (fun c' hc' => hw c' (by simp [hc']))
    have hcons : c :: rest = [c] ++ rest := rfl
    rw [hcons, defectZ_append, flatDefectWeight_append, hrest]
    push_cast
    rcases hc with rfl | rfl
    · have hd1 : defectZ [⟨1, 1⟩] = 0 := by
        simp [defectZ, circuitFallSum, circuitSteps, circuitOdds]
      have hw1 : flatDefectWeight [⟨1, 1⟩] = 0 := by
        simp [flatDefectWeight]
      rw [hd1, hw1]
      simp [circuitSteps]
      ring
    · have hd2 : defectZ [⟨2, 1⟩] = 6 := by
        simp [defectZ, circuitFallSum, circuitSteps, circuitOdds]
      have hw2 : flatDefectWeight [⟨2, 1⟩] = 1 := by
        simp [flatDefectWeight, circuitOdds]
      rw [hd2, hw2]
      simp [circuitSteps]
      ring

/-- Closed-path defect equation: `(2^S - 3^K) * (x - 1) = defectZ w`. -/
theorem defectZ_cycle {x : ℕ} {w : List Circuit} (hp : CircuitPath x w x) :
    ((2 : ℤ) ^ circuitSteps w - 3 ^ circuitOdds w) * ((x : ℤ) - 1) = defectZ w := by
  have heq := circuit_cycle_fallSum_eq hp
  push_cast at heq
  unfold defectZ
  linarith

/-- Pure-`ℕ` closed-path equation on a flat word: `cutDen w * (x - 1) = 6 * flatDefectWeight w`. -/
theorem flat_cycle_weight_eq {x : ℕ} {w : List Circuit}
    (hw : FlatWord w) (hp : CircuitPath x w x) (hne : w ≠ []) :
    cutDen w * (x - 1) = 6 * flatDefectWeight w := by
  have hlt := closed_path_sign hp hne
  have hodd := circuitPath_start_odd hp hne
  have hx1 : 1 ≤ x := by omega
  have hdz := defectZ_cycle hp
  rw [flat_defect_pos_sum hw] at hdz
  have hcastD : (cutDen w : ℤ) = (2 : ℤ) ^ circuitSteps w - 3 ^ circuitOdds w := by
    unfold cutDen
    rw [Nat.cast_sub hlt.le]
    push_cast
    rfl
  have hcastX : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := by
    rw [Nat.cast_sub hx1]; simp
  have hZ : ((cutDen w * (x - 1) : ℕ) : ℤ) = ((6 * flatDefectWeight w : ℕ) : ℤ) := by
    push_cast
    rw [hcastD, hcastX]
    exact hdz
  exact_mod_cast hZ

private theorem flatDefectWeight_eq_zero_of_countTwoOne_zero {w : List Circuit}
    (hw : FlatWord w) (hb : countTwoOne w = 0) : flatDefectWeight w = 0 := by
  induction w with
  | nil => rfl
  | cons c rest ih =>
    have hc := hw c (by simp)
    have hrest : FlatWord rest := fun c' hc' => hw c' (by simp [hc'])
    rcases hc with rfl | rfl
    · have hne : ¬ ((⟨1, 1⟩ : Circuit) = ⟨2, 1⟩) := by decide
      simp only [countTwoOne, List.countP_cons, hne, decide_false, Bool.false_eq_true,
        ↓reduceIte, Nat.add_zero] at hb
      simp only [flatDefectWeight, hne, ↓reduceIte, zero_add]
      rw [ih hrest hb, Nat.mul_zero]
    · simp only [countTwoOne, List.countP_cons, decide_true, ↓reduceIte] at hb
      omega

/-- **Nontrivial flat-word cycle counts:** on any nontrivial closed flat-word cycle,
both `(1,1)` and `(2,1)` appear at least once, and `w.length < K < 2 * w.length`. -/
theorem flat_nontrivial_counts {x : ℕ} {w : List Circuit}
    (hw : FlatWord w) (hp : CircuitPath x w x) (hne : w ≠ []) (hx : x ≠ 1) :
    1 ≤ countOneOne w ∧ 1 ≤ countTwoOne w ∧
      w.length < circuitOdds w ∧ circuitOdds w < 2 * w.length := by
  have hbij := flat_signature_bijection hw
  have hlt := closed_path_sign hp hne
  have hodd := circuitPath_start_odd hp hne
  have h1a : 1 ≤ countOneOne w := by
    by_contra ha0
    have ha : countOneOne w = 0 := by omega
    have hK : circuitOdds w = 2 * countTwoOne w := by omega
    have hS : circuitSteps w = 3 * countTwoOne w := by omega
    rw [hK, hS] at hlt
    have hpow : (2 : ℕ) ^ (3 * countTwoOne w) ≤ 3 ^ (2 * countTwoOne w) := by
      rw [pow_mul, pow_mul]
      exact Nat.pow_le_pow_left (by decide : 2 ^ 3 ≤ 3 ^ 2) _
    omega
  have h1b : 1 ≤ countTwoOne w := by
    by_contra hb0
    have hb : countTwoOne w = 0 := by omega
    have hw0 : flatDefectWeight w = 0 := flatDefectWeight_eq_zero_of_countTwoOne_zero hw hb
    have heq := flat_cycle_weight_eq hw hp hne
    rw [hw0, Nat.mul_zero] at heq
    have hDpos : 0 < cutDen w := by unfold cutDen; omega
    have hxsub : x - 1 = 0 := by
      rcases Nat.mul_eq_zero.mp heq with hD0 | h0
      · omega
      · exact h0
    omega
  exact ⟨h1a, h1b, by omega, by omega⟩

/-- **Exact two-sided `flatDefectWeight` band on any `StripFlat` word** (at the base cut):
`8 * b * 3^K < 81 * flatDefectWeight w` and `27 * flatDefectWeight w ≤ 4 * b * 3^K`,
equivalently (multiplying by 6):
`16 * b * 3^K < 27 * (6 * flatDefectWeight w)` and `9 * (6 * flatDefectWeight w) ≤ 8 * b * 3^K`. -/
theorem strip_flat_defect_band {w : List Circuit} (hw : StripFlat w) :
    (1 ≤ countTwoOne w → 16 * countTwoOne w * 3 ^ circuitOdds w < 27 * (6 * flatDefectWeight w)) ∧
    9 * (6 * flatDefectWeight w) ≤ 8 * countTwoOne w * 3 ^ circuitOdds w := by
  -- Prove by reverse induction (`w = p ++ [c]`) that:
  -- 8 * b * 3^K ≤ 81 * W (strict if b ≥ 1) and 27 * W ≤ 4 * b * 3^K
  have main : ∀ w : List Circuit, StripFlat w →
      (1 ≤ countTwoOne w → 8 * countTwoOne w * 3 ^ circuitOdds w < 81 * flatDefectWeight w) ∧
      27 * flatDefectWeight w ≤ 4 * countTwoOne w * 3 ^ circuitOdds w := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro _
      simp [countTwoOne, flatDefectWeight]
    | append_singleton p c ih =>
      intro hpc
      have hp : StripFlat p := by
        refine ⟨(flat_append_iff.mp hpc.1).1, ?_⟩
        intro a b hab
        exact hpc.2 a (b ++ [c]) (by rw [hab, List.append_assoc])
      have hih := ih hp
      have hstrip_p : StripSig (circuitOdds p) (circuitSteps p) := hpc.2 p [c] rfl
      have hc : c = ⟨1, 1⟩ ∨ c = ⟨2, 1⟩ := hpc.1 c (by simp)
      rw [flatDefectWeight_append, odds_append, countTwoOne_append]
      rcases hc with rfl | rfl
      · have hW1 : flatDefectWeight [⟨1, 1⟩] = 0 := by simp [flatDefectWeight]
        have hK1 : circuitOdds [⟨1, 1⟩] = 1 := by simp [circuitOdds]
        have hb1 : countTwoOne [⟨1, 1⟩] = 0 := by decide
        rw [hW1, hK1, hb1, pow_add, pow_one]
        simp only [Nat.mul_zero, Nat.add_zero]
        refine ⟨fun hb => ?_, ?_⟩
        · have hlt := hih.1 hb
          nlinarith
        · nlinarith [hih.2]
      · have hW2 : flatDefectWeight [⟨2, 1⟩] = 1 := by simp [flatDefectWeight, circuitOdds]
        have hK2 : circuitOdds [⟨2, 1⟩] = 2 := by simp [circuitOdds]
        have hb2 : countTwoOne [⟨2, 1⟩] = 1 := by decide
        rw [hW2, hK2, hb2, pow_add]
        simp only [Nat.mul_one]
        have h32 : (3 : ℕ) ^ 2 = 9 := by decide
        rw [h32]
        obtain ⟨hs1, hs2⟩ := hstrip_p
        refine ⟨fun _ => ?_, ?_⟩
        · by_cases hbp : countTwoOne p = 0
          · rw [hbp]
            simp only [Nat.zero_add]
            nlinarith
          · have hlt := hih.1 (by omega)
            nlinarith
        · nlinarith [hih.2]
  obtain ⟨h1, h2⟩ := main w hw
  exact ⟨fun hb => by linarith [h1 hb], by linarith⟩

/-- **Exact two-sided valley pinning on a `StripFlat` cycle (at the base cut):**
`16 * b * 3^K < 27 * D * (x - 1)` and `9 * D * (x - 1) ≤ 8 * b * 3^K`. -/
theorem strip_flat_valley_band {x : ℕ} {w : List Circuit}
    (hw : StripFlat w) (hp : CircuitPath x w x) (hne : w ≠ []) (hx : x ≠ 1) :
    16 * countTwoOne w * 3 ^ circuitOdds w < 27 * cutDen w * (x - 1) ∧
    9 * cutDen w * (x - 1) ≤ 8 * countTwoOne w * 3 ^ circuitOdds w := by
  have h1b := (flat_nontrivial_counts hw.1 hp hne hx).2.1
  have heq := flat_cycle_weight_eq hw.1 hp hne
  obtain ⟨hlo, hhi⟩ := strip_flat_defect_band hw
  have hlo' := hlo h1b
  rw [← heq] at hlo' hhi
  exact ⟨by linarith, by linarith⟩

/-- Open-path defect equation on a flat word:
`2^{S(a)} * (y - 1) = 3^{K(a)} * (x - 1) + 6 * flatDefectWeight a`. -/
theorem flat_open_path_sub_one {x y : ℕ} {a : List Circuit}
    (ha : FlatWord a) (hp : CircuitPath x a y) :
    2 ^ circuitSteps a * (y - 1) = 3 ^ circuitOdds a * (x - 1) + 6 * flatDefectWeight a := by
  -- Prove directly by induction on `hp` using `4*(v-1) = 3*(u-1)` and `8*(v-1) = 9*(u-1) + 6`!
  induction hp with
  | nil => simp [circuitSteps, circuitOdds, flatDefectWeight]
  | @cons u v z c rest hc hrest ih =>
    have hrest_flat : FlatWord rest := fun c' hc' => ha c' (by simp [hc'])
    have hih := ih hrest_flat
    have ho : circuitOdds (c :: rest) = c.rise + circuitOdds rest := rfl
    have hs : circuitSteps (c :: rest) = (c.rise + c.fall) + circuitSteps rest := rfl
    rw [ho, hs]
    simp only [flatDefectWeight]
    rcases ha c (by simp) with rfl | rfl
    · have hm := flat_step_one_one_mod hc
      have hu1 : 1 ≤ u := by omega
      have hv1 : 1 ≤ v := by omega
      have hstep : 4 * (v - 1) = 3 * (u - 1) := by omega
      have hne : ¬ ((⟨1, 1⟩ : Circuit) = ⟨2, 1⟩) := by decide
      simp only [hne, ↓reduceIte, zero_add]
      rw [pow_add 2 (1 + 1), pow_add 3 1]
      have h22 : (2 : ℕ) ^ (1 + 1) = 4 := by decide
      have h31 : (3 : ℕ) ^ 1 = 3 := by decide
      rw [h22, h31]
      calc 4 * 2 ^ circuitSteps rest * (z - 1)
          = 4 * (2 ^ circuitSteps rest * (z - 1)) := by ring
        _ = 4 * (3 ^ circuitOdds rest * (v - 1) + 6 * flatDefectWeight rest) := by rw [hih]
        _ = 3 ^ circuitOdds rest * (4 * (v - 1)) + 6 * (4 * flatDefectWeight rest) := by ring
        _ = 3 ^ circuitOdds rest * (3 * (u - 1)) + 6 * (4 * flatDefectWeight rest) := by rw [hstep]
        _ = 3 * 3 ^ circuitOdds rest * (u - 1) + 6 * (4 * flatDefectWeight rest) := by ring
    · have hm := flat_step_two_one_mod hc
      have hu1 : 1 ≤ u := by omega
      have hv1 : 1 ≤ v := by omega
      have hstep : 8 * (v - 1) = 9 * (u - 1) + 6 := by omega
      simp only [↓reduceIte]
      rw [pow_add 2 (2 + 1), pow_add 3 2]
      have h23 : (2 : ℕ) ^ (2 + 1) = 8 := by decide
      have h32 : (3 : ℕ) ^ 2 = 9 := by decide
      rw [h23, h32]
      calc 8 * 2 ^ circuitSteps rest * (z - 1)
          = 8 * (2 ^ circuitSteps rest * (z - 1)) := by ring
        _ = 8 * (3 ^ circuitOdds rest * (v - 1) + 6 * flatDefectWeight rest) := by rw [hih]
        _ = 3 ^ circuitOdds rest * (8 * (v - 1)) + 6 * (8 * flatDefectWeight rest) := by ring
        _ = 3 ^ circuitOdds rest * (9 * (u - 1) + 6) + 6 * (8 * flatDefectWeight rest) := by rw [hstep]
        _ = 9 * 3 ^ circuitOdds rest * (u - 1) + 6 * (3 ^ circuitOdds rest + 8 * flatDefectWeight rest) := by ring

/-- **Universal rotation valley pinning on a `StripFlat` cycle (at EVERY cut `y`):**
For every split `w = a ++ b` with intermediate valley `y`:
`4 * b * 3^K < 9 * D * (y - 1)` and `D * (y - 1) < b * 2^S` (hence `3 * D * (y - 1) < 4 * b * 3^K`). -/
theorem strip_flat_rotation_valley_band {x y : ℕ} {a b : List Circuit}
    (hw : StripFlat (a ++ b)) (ha : CircuitPath x a y) (hb : CircuitPath y b x)
    (hne : a ++ b ≠ []) (hx : x ≠ 1) :
    4 * countTwoOne (a ++ b) * 3 ^ circuitOdds (a ++ b) < 9 * cutDen (a ++ b) * (y - 1) ∧
    cutDen (a ++ b) * (y - 1) < countTwoOne (a ++ b) * 2 ^ circuitSteps (a ++ b) := by
  have hp : CircuitPath x (a ++ b) x := circuitPath_append ha hb
  obtain ⟨hlo0, hhi0⟩ := strip_flat_valley_band hw hp hne hx
  obtain ⟨hflat_a, hflat_b⟩ := flat_append_iff.mp hw.1
  have heq_a := flat_open_path_sub_one hflat_a ha
  have heq_b := flat_open_path_sub_one hflat_b hb
  obtain ⟨hstrip_a1, hstrip_a2⟩ := hw.2 a b rfl
  -- From heq_a: 3^{K(a)}*(x-1) ≤ 2^{S(a)}*(y-1), and 3*2^{S(a)} ≤ 4*3^{K(a)}
  -- => 3*(x-1) ≤ 4*(y-1)!
  have hxy_lo : 3 * (x - 1) ≤ 4 * (y - 1) := by
    have h1 : 3 * 3 ^ circuitOdds a * (x - 1) ≤ 3 * 2 ^ circuitSteps a * (y - 1) := by nlinarith
    have h2 : 3 * 2 ^ circuitSteps a * (y - 1) ≤ 4 * 3 ^ circuitOdds a * (y - 1) :=
      Nat.mul_le_mul_right _ hstrip_a2
    have h3 : 3 ^ circuitOdds a * (3 * (x - 1)) ≤ 3 ^ circuitOdds a * (4 * (y - 1)) := by nlinarith
    exact Nat.le_of_mul_le_mul_left h3 (by positivity)
  -- From heq_b: 3^{K(b)}*(y-1) ≤ 2^{S(b)}*(x-1)
  -- Multiply by 2^{S(a)} * 9 and use 8*3^{K(a)} < 9*2^{S(a)}:
  -- 8 * 3^K * (y - 1) < 9 * 2^S * (x - 1)!
  have hxy_hi : 8 * 3 ^ circuitOdds (a ++ b) * (y - 1) <
      9 * 2 ^ circuitSteps (a ++ b) * (x - 1) := by
    have hx_odd := circuitPath_start_odd hp hne
    have hpos_x : 0 < x - 1 := by omega
    have h1 : 3 ^ circuitOdds b * (y - 1) ≤ 2 ^ circuitSteps b * (x - 1) := by omega
    rw [odds_append, steps_append, pow_add, pow_add]
    have hpos_Kb : 0 < 3 ^ circuitOdds b := by positivity
    have hpos_Sb : 0 < 2 ^ circuitSteps b := by positivity
    -- Case split on y - 1 = 0 vs > 0 (in fact y - 1 > 0 by hxy_lo!)
    have hpos_y : 0 < y - 1 := by omega
    have step1 : 8 * 3 ^ circuitOdds a * (3 ^ circuitOdds b * (y - 1)) <
        9 * 2 ^ circuitSteps a * (3 ^ circuitOdds b * (y - 1)) :=
      Nat.mul_lt_mul_of_pos_right hstrip_a1 (Nat.mul_pos hpos_Kb hpos_y)
    have step2 : 9 * 2 ^ circuitSteps a * (3 ^ circuitOdds b * (y - 1)) ≤
        9 * 2 ^ circuitSteps a * (2 ^ circuitSteps b * (x - 1)) :=
      Nat.mul_le_mul_left _ h1
    nlinarith
  have hDpos : 0 < cutDen (a ++ b) := by
    have hlt := closed_path_sign hp hne
    unfold cutDen; omega
  constructor
  · -- 4 * b * 3^K < 9 * D * (y - 1) from 16 * b * 3^K < 27 * D * (x - 1) and 3*(x-1) ≤ 4*(y-1)
    nlinarith
  · -- D * (y - 1) < b * 2^S from 8 * 3^K * (y-1) < 9 * 2^S * (x-1) and 9 * D * (x-1) ≤ 8 * b * 3^K
    have hmul : 8 * 3 ^ circuitOdds (a ++ b) * (cutDen (a ++ b) * (y - 1)) <
        8 * 3 ^ circuitOdds (a ++ b) * (countTwoOne (a ++ b) * 2 ^ circuitSteps (a ++ b)) := by
      calc 8 * 3 ^ circuitOdds (a ++ b) * (cutDen (a ++ b) * (y - 1))
          = cutDen (a ++ b) * (8 * 3 ^ circuitOdds (a ++ b) * (y - 1)) := by ring
        _ < cutDen (a ++ b) * (9 * 2 ^ circuitSteps (a ++ b) * (x - 1)) :=
            Nat.mul_lt_mul_of_pos_left hxy_hi hDpos
        _ = 2 ^ circuitSteps (a ++ b) * (9 * cutDen (a ++ b) * (x - 1)) := by ring
        _ ≤ 2 ^ circuitSteps (a ++ b) * (8 * countTwoOne (a ++ b) * 3 ^ circuitOdds (a ++ b)) :=
            Nat.mul_le_mul_left _ hhi0
        _ = 8 * 3 ^ circuitOdds (a ++ b) * (countTwoOne (a ++ b) * 2 ^ circuitSteps (a ++ b)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul

/-- **Oscillation bound on `StripFlat` cycles:** for ANY two valleys `y₁, y₂` at cuts
`w = a₁ ++ b₁` and `w = a₂ ++ b₂`, `2 * 3^K * (y₁ - 1) < 3 * 2^S * (y₂ - 1)`
(and hence unconditionally `y₁ - 1 < 2 * (y₂ - 1)`!).
Moreover, if `StripFlat` holds at both rotations (cyclic strip), then `2 * (y₁ - 1) < 3 * (y₂ - 1)`. -/
theorem strip_flat_oscillation_bound {x y1 y2 : ℕ} {a1 b1 a2 b2 : List Circuit}
    (hw : StripFlat (a1 ++ b1)) (heq : a1 ++ b1 = a2 ++ b2)
    (ha1 : CircuitPath x a1 y1) (hb1 : CircuitPath y1 b1 x)
    (ha2 : CircuitPath x a2 y2) (_hb2 : CircuitPath y2 b2 x)
    (hne : a1 ++ b1 ≠ []) (hx : x ≠ 1) :
    2 * 3 ^ circuitOdds (a1 ++ b1) * (y1 - 1) < 3 * 2 ^ circuitSteps (a1 ++ b1) * (y2 - 1) ∧
    (y1 - 1) < 2 * (y2 - 1) := by
  have hp : CircuitPath x (a1 ++ b1) x := circuitPath_append ha1 hb1
  have hx_odd := circuitPath_start_odd hp hne
  have hpos_x : 0 < x - 1 := by omega
  obtain ⟨hflat_a1, hflat_b1⟩ := flat_append_iff.mp hw.1
  have hw2 : StripFlat (a2 ++ b2) := heq ▸ hw
  obtain ⟨hflat_a2, _⟩ := flat_append_iff.mp hw2.1
  have heq_b1 := flat_open_path_sub_one hflat_b1 hb1
  have heq_a2 := flat_open_path_sub_one hflat_a2 ha2
  obtain ⟨hstrip_a1_lo, _⟩ := hw.2 a1 b1 rfl
  obtain ⟨_, hstrip_a2_hi⟩ := hw2.2 a2 b2 rfl
  -- Same two inequalities as above:
  -- 3*(x-1) ≤ 4*(y2-1)  and  8*3^K*(y1-1) < 9*2^S*(x-1)
  have h2 : 3 * (x - 1) ≤ 4 * (y2 - 1) := by
    have t1 : 3 * 3 ^ circuitOdds a2 * (x - 1) ≤ 3 * 2 ^ circuitSteps a2 * (y2 - 1) := by nlinarith
    have t2 : 3 * 2 ^ circuitSteps a2 * (y2 - 1) ≤ 4 * 3 ^ circuitOdds a2 * (y2 - 1) :=
      Nat.mul_le_mul_right _ hstrip_a2_hi
    exact Nat.le_of_mul_le_mul_left (show 3 ^ circuitOdds a2 * (3 * (x - 1)) ≤
      3 ^ circuitOdds a2 * (4 * (y2 - 1)) by nlinarith) (by positivity)
  have h1 : 8 * 3 ^ circuitOdds (a1 ++ b1) * (y1 - 1) <
      9 * 2 ^ circuitSteps (a1 ++ b1) * (x - 1) := by
    have t1 : 3 ^ circuitOdds b1 * (y1 - 1) ≤ 2 ^ circuitSteps b1 * (x - 1) := by omega
    rw [odds_append, steps_append, pow_add, pow_add]
    by_cases hy1 : y1 - 1 = 0
    · rw [hy1, Nat.mul_zero]
      positivity
    · have step1 : 8 * 3 ^ circuitOdds a1 * (3 ^ circuitOdds b1 * (y1 - 1)) <
          9 * 2 ^ circuitSteps a1 * (3 ^ circuitOdds b1 * (y1 - 1)) :=
        Nat.mul_lt_mul_of_pos_right hstrip_a1_lo (Nat.mul_pos (by positivity) (by omega))
      have step2 : 9 * 2 ^ circuitSteps a1 * (3 ^ circuitOdds b1 * (y1 - 1)) ≤
          9 * 2 ^ circuitSteps a1 * (2 ^ circuitSteps b1 * (x - 1)) :=
        Nat.mul_le_mul_left _ t1
      nlinarith
  have hmain : 2 * 3 ^ circuitOdds (a1 ++ b1) * (y1 - 1) <
      3 * 2 ^ circuitSteps (a1 ++ b1) * (y2 - 1) := by
    have hmul : 3 * 2 ^ circuitSteps (a1 ++ b1) * (3 * (x - 1)) ≤
        3 * 2 ^ circuitSteps (a1 ++ b1) * (4 * (y2 - 1)) := Nat.mul_le_mul_left _ h2
    linarith [h1, hmul]
  have hstrip_tot := (hw.2 (a1 ++ b1) [] (by simp)).2
  have h2lt : y1 - 1 < 2 * (y2 - 1) := by
    have : 3 ^ circuitOdds (a1 ++ b1) * (y1 - 1) < 3 ^ circuitOdds (a1 ++ b1) * (2 * (y2 - 1)) := by
      nlinarith
    exact Nat.lt_of_mul_lt_mul_left this
  exact ⟨hmain, h2lt⟩

/-- **Cyclic-strip `3/2` valley oscillation theorem:** when both rotations `b₁ ++ a₁` and
`b₂ ++ a₂` lie in `StripFlat`, `2 * (y₁ - 1) < 3 * (y₂ - 1)` unconditionally! -/
theorem cyclic_strip_flat_oscillation_le_three_halves {y1 y2 : ℕ} {w1 w2 : List Circuit}
    (hw1 : StripFlat w1) (hw2 : StripFlat w2)
    (hp1 : CircuitPath y1 w1 y1) (hp2 : CircuitPath y2 w2 y2)
    (hne1 : w1 ≠ []) (hne2 : w2 ≠ []) (hy1 : y1 ≠ 1) (hy2 : y2 ≠ 1)
    (hK : circuitOdds w1 = circuitOdds w2) (hS : circuitSteps w1 = circuitSteps w2) :
    2 * (y1 - 1) < 3 * (y2 - 1) := by
  have hb1 := (flat_signature_bijection hw1.1).2.2.2.2.1
  have hb2 := (flat_signature_bijection hw2.1).2.2.2.2.1
  have hbeq : countTwoOne w1 = countTwoOne w2 := by omega
  have hDeq : cutDen w1 = cutDen w2 := by unfold cutDen; rw [hK, hS]
  have hDpos : 0 < cutDen w1 := by
    have := closed_path_sign hp1 hne1; unfold cutDen; omega
  have b1 := (strip_flat_valley_band hw1 hp1 hne1 hy1).2
  have b2 := (strip_flat_valley_band hw2 hp2 hne2 hy2).1
  rw [← hK, ← hbeq, ← hDeq] at b2
  nlinarith

/-- Pure-`ℕ` Bernoulli inequality (zero subtraction issues):
for any `A ≥ B` and `b : ℕ`, `A * A^b ≤ A * (A - B)^b + b * B * A^b`. -/
private theorem nat_bernoulli_sub {A B : ℕ} (hBA : B ≤ A) (b : ℕ) :
    A * A ^ b ≤ A * (A - B) ^ b + b * B * A ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hAB : (A - B) ^ b ≤ A ^ b := Nat.pow_le_pow_left (Nat.sub_le A B) b
    have hsplit : A * (A - B) ^ b = (A - B) ^ (b + 1) + B * (A - B) ^ b := by
      rw [pow_succ', ← Nat.add_mul, Nat.sub_add_cancel hBA]
    calc A * A ^ (b + 1)
        = A * (A * A ^ b) := by rw [pow_succ']
      _ ≤ A * (A * (A - B) ^ b + b * B * A ^ b) := Nat.mul_le_mul_left A ih
      _ = A * (A * (A - B) ^ b) + b * B * (A * A ^ b) := by ring
      _ = A * ((A - B) ^ (b + 1) + B * (A - B) ^ b) + b * B * A ^ (b + 1) := by
          rw [hsplit, ← pow_succ']
      _ = A * (A - B) ^ (b + 1) + B * (A * (A - B) ^ b) + b * B * A ^ (b + 1) := by ring
      _ ≤ A * (A - B) ^ (b + 1) + B * (A * A ^ b) + b * B * A ^ (b + 1) := by
          gcongr
      _ = A * (A - B) ^ (b + 1) + (b + 1) * B * A ^ (b + 1) := by rw [pow_succ']; ring

/-- Pure-`ℕ` product bound along a flat-word path with valley floor `X ≥ 2`:
`(3 * (X - 1))^b * 2^S * (y - 1) ≤ (3 * (X - 1) + 2)^b * 3^K * (x - 1)`. -/
private theorem flat_path_sub_one_prod_le {X x y : ℕ} {w : List Circuit}
    (hX : 2 ≤ X) (hw : FlatWord w) (hp : CircuitPath x w y)
    (hfloor : ∀ v ∈ circuitValleys x w, X ≤ v) :
    (3 * (X - 1)) ^ countTwoOne w * 2 ^ circuitSteps w * (y - 1) ≤
      (3 * (X - 1) + 2) ^ countTwoOne w * 3 ^ circuitOdds w * (x - 1) := by
  induction hp with
  | nil => simp [countTwoOne, circuitSteps, circuitOdds]
  | @cons u v z c rest hc hrest ih =>
    simp only [circuitValleys, hc.next_eq, List.mem_cons] at hfloor
    have huX : X ≤ u := hfloor u (Or.inl rfl)
    have hrest_flat : FlatWord rest := fun c' hc' => hw c' (by simp [hc'])
    have hih := ih hrest_flat (fun w' hw' => hfloor w' (Or.inr hw'))
    have ho : circuitOdds (c :: rest) = c.rise + circuitOdds rest := rfl
    have hs : circuitSteps (c :: rest) = (c.rise + c.fall) + circuitSteps rest := rfl
    rw [ho, hs]
    rcases hw c (by simp) with rfl | rfl
    · have hm := flat_step_one_one_mod hc
      have hstep : 4 * (v - 1) = 3 * (u - 1) := by omega
      have hcnt : countTwoOne (⟨1, 1⟩ :: rest) = countTwoOne rest := by
        simp [countTwoOne]
      rw [hcnt]
      rw [pow_add 2 (1 + 1), pow_add 3 1]
      have h22 : (2 : ℕ) ^ (1 + 1) = 4 := by decide
      have h31 : (3 : ℕ) ^ 1 = 3 := by decide
      rw [h22, h31]
      calc (3 * (X - 1)) ^ countTwoOne rest * (4 * 2 ^ circuitSteps rest) * (z - 1)
          = 4 * ((3 * (X - 1)) ^ countTwoOne rest * 2 ^ circuitSteps rest * (z - 1)) := by ring
        _ ≤ 4 * ((3 * (X - 1) + 2) ^ countTwoOne rest * 3 ^ circuitOdds rest * (v - 1)) :=
            Nat.mul_le_mul_left 4 hih
        _ = (3 * (X - 1) + 2) ^ countTwoOne rest * 3 ^ circuitOdds rest * (4 * (v - 1)) := by ring
        _ = (3 * (X - 1) + 2) ^ countTwoOne rest * 3 ^ circuitOdds rest * (3 * (u - 1)) := by rw [hstep]
        _ = (3 * (X - 1) + 2) ^ countTwoOne rest * (3 * 3 ^ circuitOdds rest) * (u - 1) := by ring
    · have hm := flat_step_two_one_mod hc
      have hstep : 8 * (v - 1) = 9 * (u - 1) + 6 := by omega
      have hcnt : countTwoOne (⟨2, 1⟩ :: rest) = countTwoOne rest + 1 := by
        simp [countTwoOne, Nat.add_comm]
      rw [hcnt, pow_succ' (3 * (X - 1)), pow_succ' (3 * (X - 1) + 2)]
      rw [pow_add 2 (2 + 1), pow_add 3 2]
      have h23 : (2 : ℕ) ^ (2 + 1) = 8 := by decide
      have h32 : (3 : ℕ) ^ 2 = 9 := by decide
      rw [h23, h32]
      have hstep_ineq : 3 * (X - 1) * (8 * (v - 1)) ≤ (3 * (X - 1) + 2) * (9 * (u - 1)) := by
        rw [hstep]
        have hu1 : X - 1 ≤ u - 1 := by omega
        nlinarith
      calc 3 * (X - 1) * (3 * (X - 1)) ^ countTwoOne rest * (8 * 2 ^ circuitSteps rest) * (z - 1)
          = (3 * (X - 1) * 8) * ((3 * (X - 1)) ^ countTwoOne rest * 2 ^ circuitSteps rest * (z - 1)) := by ring
        _ ≤ (3 * (X - 1) * 8) * ((3 * (X - 1) + 2) ^ countTwoOne rest * 3 ^ circuitOdds rest * (v - 1)) :=
            Nat.mul_le_mul_left _ hih
        _ = (3 * (X - 1) + 2) ^ countTwoOne rest * 3 ^ circuitOdds rest * (3 * (X - 1) * (8 * (v - 1))) := by ring
        _ ≤ (3 * (X - 1) + 2) ^ countTwoOne rest * 3 ^ circuitOdds rest * ((3 * (X - 1) + 2) * (9 * (u - 1))) :=
            Nat.mul_le_mul_left _ hstep_ineq
        _ = (3 * (X - 1) + 2) * (3 * (X - 1) + 2) ^ countTwoOne rest * (9 * 3 ^ circuitOdds rest) * (u - 1) := by ring

/-- **Sharp Pure-`ℕ` Flat-Word Eliahou Valley Ceiling (ZERO logs, ZERO Baker):**
On ANY nontrivial closed flat-word cycle with valley floor `X ≥ 2`:
`(3 * X - 1) * (2^S - 3^K) ≤ 2 * b * 2^S` where `b = countTwoOne w = 2*K - S`.
Compare with general Eliahou `D * (3*X + 1) ≤ K * 2^S`: since `2 b / 3 ≈ 0.2767 K < K / 3`,
this improves the constant by a factor of `3 / (2 * (2 - log₂ 3)) ≈ 1.205×` over Eliahou
and `2.114×` over Hercher `m / X`! -/
theorem flat_min_valley_sharp_bound {X x : ℕ} {w : List Circuit}
    (hX : 2 ≤ X) (hw : FlatWord w) (hp : CircuitPath x w x) (hne : w ≠ []) (hx : x ≠ 1)
    (hfloor : ∀ v ∈ circuitValleys x w, X ≤ v) :
    (3 * X - 1) * cutDen w ≤ 2 * countTwoOne w * 2 ^ circuitSteps w := by
  have hprod := flat_path_sub_one_prod_le hX hw hp hfloor
  have hodd := circuitPath_start_odd hp hne
  have hxpos : 0 < x - 1 := by omega
  have hpow : (3 * (X - 1)) ^ countTwoOne w * 2 ^ circuitSteps w ≤
      (3 * (X - 1) + 2) ^ countTwoOne w * 3 ^ circuitOdds w :=
    Nat.le_of_mul_le_mul_right hprod hxpos
  set A := 3 * (X - 1) + 2 with hAdef
  have hAeq : A = 3 * X - 1 := by omega
  have hAsub : A - 2 = 3 * (X - 1) := by omega
  have hbern := nat_bernoulli_sub (A := A) (B := 2) (by omega) (countTwoOne w)
  rw [hAsub] at hbern
  have hApos : 0 < A ^ countTwoOne w := by positivity
  have hstep1 : A * A ^ countTwoOne w * 2 ^ circuitSteps w ≤
      A * (3 * (X - 1)) ^ countTwoOne w * 2 ^ circuitSteps w +
      countTwoOne w * 2 * A ^ countTwoOne w * 2 ^ circuitSteps w := by
    have := Nat.mul_le_mul_right (2 ^ circuitSteps w) hbern
    linarith
  have hstep2 : A * (3 * (X - 1)) ^ countTwoOne w * 2 ^ circuitSteps w ≤
      A * A ^ countTwoOne w * 3 ^ circuitOdds w := by
    calc A * (3 * (X - 1)) ^ countTwoOne w * 2 ^ circuitSteps w
        = A * ((3 * (X - 1)) ^ countTwoOne w * 2 ^ circuitSteps w) := by ring
      _ ≤ A * (A ^ countTwoOne w * 3 ^ circuitOdds w) := Nat.mul_le_mul_left A hpow
      _ = A * A ^ countTwoOne w * 3 ^ circuitOdds w := by ring
  have hstep3 : A ^ countTwoOne w * (A * 2 ^ circuitSteps w) ≤
      A ^ countTwoOne w * (A * 3 ^ circuitOdds w + 2 * countTwoOne w * 2 ^ circuitSteps w) := by
    linarith
  have hcancel : A * 2 ^ circuitSteps w ≤ A * 3 ^ circuitOdds w + 2 * countTwoOne w * 2 ^ circuitSteps w :=
    Nat.le_of_mul_le_mul_left hstep3 hApos
  have hlt := closed_path_sign hp hne
  unfold cutDen
  rw [← hAeq, Nat.mul_sub_left_distrib]
  omega

/-- **Sharp `logGap` ceiling on ANY flat-word cycle:**
`logGap S K < 2 * b / (3 * (X - 1))` whenever every valley is at least `X ≥ 2`.
Because `(1,1)` steps satisfy `4(y-1) = 3(x-1)` (ZERO defect contribution!), only the `b`
steps of type `(2,1)` contribute `log(1 + 2 / (3*(x_i - 1))) < 2 / (3*(X - 1))`! -/
theorem flat_logGap_sharp_bound {X x : ℕ} {w : List Circuit}
    (hX : 2 ≤ X) (hw : FlatWord w) (hp : CircuitPath x w x) (hne : w ≠ []) (hx : x ≠ 1)
    (hfloor : ∀ v ∈ circuitValleys x w, X ≤ v) :
    logGap (circuitSteps w) (circuitOdds w) <
      (2 * (countTwoOne w : ℝ)) / (3 * ((X : ℝ) - 1)) := by
  have h1b := (flat_nontrivial_counts hw hp hne hx).2.1
  have hprod := flat_path_sub_one_prod_le hX hw hp hfloor
  have hodd := circuitPath_start_odd hp hne
  have hxpos : 0 < x - 1 := by omega
  have hpow : (3 * (X - 1)) ^ countTwoOne w * 2 ^ circuitSteps w ≤
      (3 * (X - 1) + 2) ^ countTwoOne w * 3 ^ circuitOdds w :=
    Nat.le_of_mul_le_mul_right hprod hxpos
  have hUpos : (0 : ℝ) < (X : ℝ) - 1 := by
    have : (2 : ℝ) ≤ X := by exact_mod_cast hX
    linarith
  have h3Upos : (0 : ℝ) < 3 * ((X : ℝ) - 1) := by positivity
  have hcast : (3 * ((X : ℝ) - 1)) ^ countTwoOne w * (2 : ℝ) ^ circuitSteps w ≤
      (3 * ((X : ℝ) - 1) + 2) ^ countTwoOne w * (3 : ℝ) ^ circuitOdds w := by
    have hXsub : ((X - 1 : ℕ) : ℝ) = (X : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ X)]; simp
    have hnat : (((3 * (X - 1)) ^ countTwoOne w * 2 ^ circuitSteps w : ℕ) : ℝ) ≤
        (((3 * (X - 1) + 2) ^ countTwoOne w * 3 ^ circuitOdds w : ℕ) : ℝ) :=
      Nat.cast_le.mpr hpow
    push_cast [hXsub] at hnat
    exact hnat
  -- Take Real.log on both sides!
  have hlhs_pos : (0 : ℝ) < (3 * ((X : ℝ) - 1)) ^ countTwoOne w * (2 : ℝ) ^ circuitSteps w := by
    positivity
  have hrhs_pos : (0 : ℝ) < (3 * ((X : ℝ) - 1) + 2) ^ countTwoOne w * (3 : ℝ) ^ circuitOdds w := by
    positivity
  have hlog := Real.log_le_log hlhs_pos hcast
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  -- Strict inequality: log((3U + 2)/(3U)) = log(1 + 2/(3U)) < 2/(3U)
  have hstep : Real.log (3 * ((X : ℝ) - 1) + 2) - Real.log (3 * ((X : ℝ) - 1)) <
      2 / (3 * ((X : ℝ) - 1)) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    have hdiv : (3 * ((X : ℝ) - 1) + 2) / (3 * ((X : ℝ) - 1)) =
        1 + 2 / (3 * ((X : ℝ) - 1)) := by field_simp
    rw [hdiv]
    have hne1 : 1 + 2 / (3 * ((X : ℝ) - 1)) ≠ 1 := by
      have : (0 : ℝ) < 2 / (3 * ((X : ℝ) - 1)) := by positivity
      linarith
    have hlt := Real.log_lt_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 2 / (3 * ((X : ℝ) - 1))) hne1
    linarith
  have hbpos : (0 : ℝ) < countTwoOne w := by exact_mod_cast h1b
  have hmul := mul_lt_mul_of_pos_left hstep hbpos
  unfold logGap
  have hring : (countTwoOne w : ℝ) * (2 / (3 * ((X : ℝ) - 1))) =
      2 * (countTwoOne w : ℝ) / (3 * ((X : ℝ) - 1)) := by ring
  linarith

end Pillar1

/-! ## Pillar 2 — Unconditional & Bařina-`2^71` exclusions for flat & `B`-bounded-rise words -/

section Pillar2

/-- Certified 26-digit rational enclosure of `Real.log 2` and `Real.log 3`,
derived in milliseconds from `log_two_three_enclosure 26 30 22` in
`Collatz.Theory.EffectiveLinearFormsAndPade`. -/
private theorem log23_enclosure_26 :
    (69314718055994530941723212 : ℝ) ≤ (10 : ℝ) ^ 26 * Real.log 2 ∧
    (10 : ℝ) ^ 26 * Real.log 2 ≤ (69314718055994530941723213 : ℝ) ∧
    (109861228866810969139524523 : ℝ) ≤ (10 : ℝ) ^ 26 * Real.log 3 ∧
    (10 : ℝ) ^ 26 * Real.log 3 ≤ (109861228866810969139524524 : ℝ) := by
  obtain ⟨h2lo, h2hi, h3lo, h3hi⟩ := log_two_three_enclosure 29 34 25
  have c1 : 69314718055994530941723212000 ≤ log2Lo 29 34 25 := by decide +kernel
  have c2 : log2Hi 29 34 25 ≤ 69314718055994530941723213000 := by decide +kernel
  have c3 : 109861228866810969139524523000 ≤ log3Lo 29 34 25 := by decide +kernel
  have c4 : log3Hi 29 34 25 ≤ 109861228866810969139524524000 := by decide +kernel
  have r1 : (69314718055994530941723212000 : ℝ) ≤ log2Lo 29 34 25 := by exact_mod_cast c1
  have r2 : (log2Hi 29 34 25 : ℝ) ≤ 69314718055994530941723213000 := by exact_mod_cast c2
  have r3 : (109861228866810969139524523000 : ℝ) ≤ log3Lo 29 34 25 := by exact_mod_cast c3
  have r4 : (log3Hi 29 34 25 : ℝ) ≤ 109861228866810969139524524000 := by exact_mod_cast c4
  have h10 : (10 : ℝ) ^ 29 = 1000 * (10 : ℝ) ^ 26 := by norm_num
  rw [h10] at h2lo h2hi h3lo h3hi
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Positive-sign exponents always satisfy `1054 * K < 665 * S` (since `3^665 > 2^1054`). -/
theorem positive_sign_ratio_q8 {S K : ℕ} (hK : 0 < K) (hpos : 0 < logGap S K) :
    1054 * K < 665 * S := by
  obtain ⟨h2lo, h2hi, h3lo, _⟩ := log23_enclosure_26
  have hq8 : (1054 : ℝ) * ((10 : ℝ) ^ 26 * Real.log 2) <
      (665 : ℝ) * ((10 : ℝ) ^ 26 * Real.log 3) := by linarith
  have h10 : (0 : ℝ) < (10 : ℝ) ^ 26 := by positivity
  have hq8' : (1054 : ℝ) * Real.log 2 < (665 : ℝ) * Real.log 3 := by nlinarith
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold logGap at hpos
  have hR : (1054 : ℝ) * K < 665 * S := by nlinarith
  exact_mod_cast hR

/-- Positive-sign exponents also satisfy `103768467013 * K < 65470613321 * S`
(from the negative convergent `p_22 / q_22 = 103768467013 / 65470613321 < log₂ 3`). -/
theorem positive_sign_ratio_q22 {S K : ℕ} (hK : 0 < K) (hpos : 0 < logGap S K) :
    103768467013 * K < 65470613321 * S := by
  obtain ⟨_, h2hi, h3lo, _⟩ := log23_enclosure_26
  have hq22 : (103768467013 : ℝ) * ((10 : ℝ) ^ 26 * Real.log 2) <
      (65470613321 : ℝ) * ((10 : ℝ) ^ 26 * Real.log 3) := by linarith
  have h10 : (0 : ℝ) < (10 : ℝ) ^ 26 := by positivity
  have hq22' : (103768467013 : ℝ) * Real.log 2 < (65470613321 : ℝ) * Real.log 3 := by nlinarith
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold logGap at hpos
  have hR : (103768467013 : ℝ) * K < 65470613321 * S := by nlinarith
  exact_mod_cast hR

/-- **Exact Unconditional Odd-Step Floor for ALL Collatz Cycles:**
100% unconditionally (zero external axioms, using only `raw_floor_4563410944` and the
unimodular convergent basis `(p_9, q_9) = (24727, 15601)`, `(p_10, q_10) = (50508, 31867)`),
every nontrivial positive Collatz cycle has `79335 ≤ circuitOdds w`. -/
theorem unconditional_min_odds_all_cycles {x : ℕ} {w : List Circuit}
    (hp : CircuitPath x w x) (hne : w ≠ []) (hx : x ≠ 1) :
    79335 ≤ circuitOdds w := by
  by_contra hlt_K
  push Not at hlt_K
  have hfloor := valley_floor_unconditional hp hne hx
  have hKpos : 0 < circuitOdds w := (List.length_pos_iff.mpr hne).trans_le hp.count_bounds.1
  have hgap_pos : 0 < logGap (circuitSteps w) (circuitOdds w) :=
    (circuit_log_gap hp hne (by decide) hfloor).1
  have hgap_ub : logGap (circuitSteps w) (circuitOdds w) <
      (circuitOdds w : ℝ) / (4563410944 : ℝ) := by
    have hrec := reciprocal_gap_le_of_floor hp hne (by decide) hfloor
    have hmK : (w.length : ℝ) ≤ circuitOdds w := by exact_mod_cast hp.count_bounds.1
    exact lt_of_lt_of_le hrec (div_le_div_of_nonneg_right hmK (by norm_num))
  -- Unimodular basis: p9 = 24727, q9 = 15601, p10 = 50508, q10 = 31867, det = 1
  set S := circuitSteps w
  set K := circuitOdds w
  obtain ⟨h2lo, h2hi, h3lo, h3hi⟩ := log23_enclosure_26
  have h10 : (0 : ℝ) < (10 : ℝ) ^ 26 := by positivity
  -- Lower/upper bounds on g9 = 24727 ln 2 - 15601 ln 3 and l10 = 31867 ln 3 - 50508 ln 2
  have hg9_lo : (18194 : ℝ) / (10 : ℝ) ^ 9 < 24727 * Real.log 2 - 15601 * Real.log 3 := by
    have : (18194 : ℝ) * (10 : ℝ) ^ 17 <
        24727 * ((10 : ℝ) ^ 26 * Real.log 2) - 15601 * ((10 : ℝ) ^ 26 * Real.log 3) := by
      linarith
    have hpow : (10 : ℝ) ^ 26 = (10 : ℝ) ^ 17 * (10 : ℝ) ^ 9 := by norm_num
    nlinarith
  have hl10_pos : (0 : ℝ) < 31867 * Real.log 3 - 50508 * Real.log 2 := by
    have : (0 : ℝ) < 31867 * ((10 : ℝ) ^ 26 * Real.log 3) -
        50508 * ((10 : ℝ) ^ 26 * Real.log 2) := by linarith
    nlinarith
  -- Express (S, K) = A*(24727, 15601) + B*(50508, 31867)
  let A : ℤ := (S : ℤ) * 31867 - (K : ℤ) * 50508
  let B : ℤ := (K : ℤ) * 24727 - (S : ℤ) * 15601
  have hS : (S : ℤ) = A * 24727 + B * 50508 := by dsimp [A, B]; ring
  have hK : (K : ℤ) = A * 15601 + B * 31867 := by dsimp [A, B]; ring
  have hSr : (S : ℝ) = (A : ℝ) * 24727 + (B : ℝ) * 50508 := by exact_mod_cast hS
  have hKr : (K : ℝ) = (A : ℝ) * 15601 + (B : ℝ) * 31867 := by exact_mod_cast hK
  have hkey : logGap S K = (A : ℝ) * (24727 * Real.log 2 - 15601 * Real.log 3) -
      (B : ℝ) * (31867 * Real.log 3 - 50508 * Real.log 2) := by
    unfold logGap; rw [hSr, hKr]; ring
  have hKposZ : (0 : ℤ) < K := by exact_mod_cast hKpos
  have hKltZ : (K : ℤ) < 79335 := by exact_mod_cast hlt_K
  rcases le_or_gt B 0 with hB | hB
  · -- Case B ≤ 0: A ≥ 1, K ≤ A * 15601, logGap ≥ A * g9
    have hA1 : (1 : ℤ) ≤ A := by omega
    have hA1r : (1 : ℝ) ≤ A := by exact_mod_cast hA1
    have hBr : (B : ℝ) ≤ 0 := by exact_mod_cast hB
    have hK_le : (K : ℝ) ≤ (A : ℝ) * 15601 := by nlinarith
    have hgap_ge : (A : ℝ) * ((18194 : ℝ) / (10 : ℝ) ^ 9) < logGap S K := by
      have t1 : (A : ℝ) * ((18194 : ℝ) / (10 : ℝ) ^ 9) <
          (A : ℝ) * (24727 * Real.log 2 - 15601 * Real.log 3) :=
        mul_lt_mul_of_pos_left hg9_lo (by linarith)
      have t2 : 0 ≤ -(B : ℝ) * (31867 * Real.log 3 - 50508 * Real.log 2) :=
        mul_nonneg (by linarith) hl10_pos.le
      linarith
    -- Now (A * 18194 / 10^9) < logGap < K / 4563410944 ≤ A * 15601 / 4563410944, contradiction!
    nlinarith
  · -- Case B ≥ 1: since logGap > 0, A ≥ 1. With A*15601 + B*31867 < 79335,
    -- B = 1 and A ∈ {1, 2, 3}!
    have hBr : (0 : ℝ) < B := by exact_mod_cast hB
    have hg9_pos : (0 : ℝ) < 24727 * Real.log 2 - 15601 * Real.log 3 := by linarith
    have hAposR : (0 : ℝ) < A := by
      have : (0 : ℝ) < (A : ℝ) * (24727 * Real.log 2 - 15601 * Real.log 3) := by nlinarith
      exact (mul_pos_iff_of_pos_right hg9_pos).mp this
    have hAposZ : (0 : ℤ) < A := by exact_mod_cast hAposR
    have hB1 : B = 1 := by omega
    have hA_range : A = 1 ∨ A = 2 ∨ A = 3 := by omega
    rw [hB1] at hKr hSr
    rcases hA_range with hAeq | hAeq | hAeq
    · -- (A=1, B=1): K = 47468, S = 75235
      rw [hAeq] at hKr hSr
      have hKval : (K : ℝ) = 47468 := by norm_num at hKr; exact hKr
      have hSval : (S : ℝ) = 75235 := by norm_num at hSr; exact hSr
      unfold logGap at hgap_ub
      rw [hKval, hSval] at hgap_ub
      have : (47468 : ℝ) * (10 : ℝ) ^ 26 <
          4563410944 * (75235 * ((10 : ℝ) ^ 26 * Real.log 2) -
            47468 * ((10 : ℝ) ^ 26 * Real.log 3)) := by linarith
      nlinarith
    · -- (A=2, B=1): K = 63069, S = 99962
      rw [hAeq] at hKr hSr
      have hKval : (K : ℝ) = 63069 := by norm_num at hKr; exact hKr
      have hSval : (S : ℝ) = 99962 := by norm_num at hSr; exact hSr
      unfold logGap at hgap_ub
      rw [hKval, hSval] at hgap_ub
      have : (63069 : ℝ) * (10 : ℝ) ^ 26 <
          4563410944 * (99962 * ((10 : ℝ) ^ 26 * Real.log 2) -
            63069 * ((10 : ℝ) ^ 26 * Real.log 3)) := by linarith
      nlinarith
    · -- (A=3, B=1): K = 78670, S = 124689
      rw [hAeq] at hKr hSr
      have hKval : (K : ℝ) = 78670 := by norm_num at hKr; exact hKr
      have hSval : (S : ℝ) = 124689 := by norm_num at hSr; exact hSr
      unfold logGap at hgap_ub
      rw [hKval, hSval] at hgap_ub
      have : (78670 : ℝ) * (10 : ℝ) ^ 26 <
          4563410944 * (124689 * ((10 : ℝ) ^ 26 * Real.log 2) -
            78670 * ((10 : ℝ) ^ 26 * Real.log 3)) := by linarith
      nlinarith

/-- **Unconditional Flat-Word Exclusion (`K ≤ 79,334`):**
100% unconditionally, NO nontrivial positive flat-word Collatz cycle exists with
`K ≤ 79,334`, and every nontrivial flat-word cycle has at least `46,408` circuits! -/
theorem flat_word_no_cycle_unconditional_le_79334 {x : ℕ} {w : List Circuit}
    (hw : FlatWord w) (hp : CircuitPath x w x) (hne : w ≠ []) (hx : x ≠ 1) :
    79335 ≤ circuitOdds w ∧ 46408 ≤ w.length := by
  have hK := unconditional_min_odds_all_cycles hp hne hx
  have hfloor := valley_floor_unconditional hp hne hx
  have hgap_pos : 0 < logGap (circuitSteps w) (circuitOdds w) :=
    (circuit_log_gap hp hne (by decide) hfloor).1
  have hrat := positive_sign_ratio_q8 (by omega) hgap_pos
  have hbij := flat_signature_bijection hw
  have hm : 46408 ≤ w.length := by omega
  exact ⟨hK, hm⟩

/-- **Wave 14D Corridor Test Passed — 100% UNCONDITIONALLY (ALL FOUR WITNESSES!):**
Wave 14D's explicit congruence corridor witnesses:
* `L = 4`: `(K, S) = (97, 154)`, `m = 57`
* `L = 12`: `(K, S) = (781, 1238)`, `m = 457`
* `L = 60`: `(K, S) = (6361, 10082)`, `m = 3721`
* `L = 7920`: `(K, S) = (128826721, 204185522)`, `m = 75,358,801` (23 small primes!)
are ALL 100% unconditionally excluded on flat words — ZERO Bařina assumption,
ZERO `F mod D` computation! -/
theorem wave14d_corridor_witnesses_excluded {x : ℕ} {w : List Circuit}
    (hw : FlatWord w) (hp : CircuitPath x w x) (hne : w ≠ []) (hx : x ≠ 1) :
    ¬ (circuitOdds w = 97 ∧ circuitSteps w = 154) ∧
    ¬ (circuitOdds w = 781 ∧ circuitSteps w = 1238) ∧
    ¬ (circuitOdds w = 6361 ∧ circuitSteps w = 10082) ∧
    ¬ (circuitOdds w = 128826721 ∧ circuitSteps w = 204185522) := by
  have hK := unconditional_min_odds_all_cycles hp hne hx
  refine ⟨by omega, by omega, by omega, ?_⟩
  rintro ⟨hK7, hS7⟩
  have hfloor := valley_floor_unconditional hp hne hx
  have hsharp := flat_logGap_sharp_bound (X := 4563410944) (by decide) hw hp hne hx hfloor
  have hb := (flat_signature_bijection hw).2.2.2.2.1
  rw [hK7, hS7] at hb hsharp
  have hb_val : countTwoOne w = 53467920 := by omega
  rw [hb_val] at hsharp
  unfold logGap at hsharp
  obtain ⟨h2lo, _, _, h3hi⟩ := log23_enclosure_26
  have h10 : (0 : ℝ) < (10 : ℝ) ^ 26 := by positivity
  -- At (128826721, 204185522): logGap ≥ 0.08604, while 2*53467920/(3*4563410943) ≤ 0.00782!
  have hgap_big : (8 : ℝ) / 100 <
      (204185522 : ℝ) * Real.log 2 - (128826721 : ℝ) * Real.log 3 := by
    have : (8 : ℝ) * (10 : ℝ) ^ 24 <
        204185522 * ((10 : ℝ) ^ 26 * Real.log 2) -
        128826721 * ((10 : ℝ) ^ 26 * Real.log 3) := by linarith
    have hpow : (10 : ℝ) ^ 26 = 100 * (10 : ℝ) ^ 24 := by norm_num
    nlinarith
  norm_num at hsharp
  linarith

/-- **Exact Bařina `2^71` Odd-Step Floor for ALL Collatz Cycles:**
Under `RawFloor 71`, using the unimodular convergent basis
`(p_21, q_21) = (10439860591, 6586818670)` and `(p_22, q_22) = (103768467013, 65470613321)`,
every nontrivial positive Collatz cycle has `72,057,431,991 ≤ circuitOdds w`
(over 72 BILLION odd steps — a single-case unimodular proof!). -/
theorem barina_min_odds_all_cycles (h71 : RawFloor 71) {x : ℕ} {w : List Circuit}
    (hp : CircuitPath x w x) (hne : w ≠ []) (hx : x ≠ 1) :
    72057431991 ≤ circuitOdds w := by
  by_contra hlt_K
  push Not at hlt_K
  have hfloor := valley_floor_of_raw_hits hp hne hx h71
  have hKpos : 0 < circuitOdds w := (List.length_pos_iff.mpr hne).trans_le hp.count_bounds.1
  have hgap_pos : 0 < logGap (circuitSteps w) (circuitOdds w) :=
    (circuit_log_gap hp hne (by positivity) hfloor).1
  have hgap_ub : logGap (circuitSteps w) (circuitOdds w) <
      (circuitOdds w : ℝ) / ((2 : ℝ) ^ 71) := by
    have hrec := reciprocal_gap_le_of_floor hp hne (by positivity) hfloor
    have hmK : (w.length : ℝ) ≤ circuitOdds w := by exact_mod_cast hp.count_bounds.1
    have hcast : ((2 ^ 71 : ℕ) : ℝ) = (2 : ℝ) ^ 71 := by norm_num
    rw [hcast] at hrec
    exact lt_of_lt_of_le hrec (div_le_div_of_nonneg_right hmK (by positivity))
  set S := circuitSteps w
  set K := circuitOdds w
  obtain ⟨h2lo, h2hi, h3lo, h3hi⟩ := log23_enclosure_26
  have h10 : (0 : ℝ) < (10 : ℝ) ^ 26 := by positivity
  -- g21 = 10439860591 ln 2 - 6586818670 ln 3 > 1.012e-11
  have hg21_lo : (1012 : ℝ) / (10 : ℝ) ^ 14 <
      10439860591 * Real.log 2 - 6586818670 * Real.log 3 := by
    have : (1012 : ℝ) * (10 : ℝ) ^ 12 <
        10439860591 * ((10 : ℝ) ^ 26 * Real.log 2) -
        6586818670 * ((10 : ℝ) ^ 26 * Real.log 3) := by linarith
    have hpow : (10 : ℝ) ^ 26 = (10 : ℝ) ^ 12 * (10 : ℝ) ^ 14 := by norm_num
    nlinarith
  have hl22_pos : (0 : ℝ) < 65470613321 * Real.log 3 - 103768467013 * Real.log 2 := by
    have : (0 : ℝ) < 65470613321 * ((10 : ℝ) ^ 26 * Real.log 3) -
        103768467013 * ((10 : ℝ) ^ 26 * Real.log 2) := by linarith
    nlinarith
  -- Unimodular basis: det = 10439860591 * 65470613321 - 6586818670 * 103768467013 = 1
  let A : ℤ := (S : ℤ) * 65470613321 - (K : ℤ) * 103768467013
  let B : ℤ := (K : ℤ) * 10439860591 - (S : ℤ) * 6586818670
  have hS : (S : ℤ) = A * 10439860591 + B * 103768467013 := by dsimp [A, B]; ring
  have hK : (K : ℤ) = A * 6586818670 + B * 65470613321 := by dsimp [A, B]; ring
  have hSr : (S : ℝ) = (A : ℝ) * 10439860591 + (B : ℝ) * 103768467013 := by exact_mod_cast hS
  have hKr : (K : ℝ) = (A : ℝ) * 6586818670 + (B : ℝ) * 65470613321 := by exact_mod_cast hK
  have hkey : logGap S K =
      (A : ℝ) * (10439860591 * Real.log 2 - 6586818670 * Real.log 3) -
      (B : ℝ) * (65470613321 * Real.log 3 - 103768467013 * Real.log 2) := by
    unfold logGap; rw [hSr, hKr]; ring
  have hKposZ : (0 : ℤ) < K := by exact_mod_cast hKpos
  have hKltZ : (K : ℤ) < 72057431991 := by exact_mod_cast hlt_K
  rcases le_or_gt B 0 with hB | hB
  · -- Case B ≤ 0: A ≥ 1, K ≤ A * q21, logGap ≥ A * g21
    have hA1 : (1 : ℤ) ≤ A := by omega
    have hA1r : (1 : ℝ) ≤ A := by exact_mod_cast hA1
    have hBr : (B : ℝ) ≤ 0 := by exact_mod_cast hB
    have hK_le : (K : ℝ) ≤ (A : ℝ) * 6586818670 := by nlinarith
    have hgap_ge : (A : ℝ) * ((1012 : ℝ) / (10 : ℝ) ^ 14) < logGap S K := by
      have t1 : (A : ℝ) * ((1012 : ℝ) / (10 : ℝ) ^ 14) <
          (A : ℝ) * (10439860591 * Real.log 2 - 6586818670 * Real.log 3) :=
        mul_lt_mul_of_pos_left hg21_lo (by linarith)
      have t2 : 0 ≤ -(B : ℝ) * (65470613321 * Real.log 3 - 103768467013 * Real.log 2) :=
        mul_nonneg (by linarith) hl22_pos.le
      linarith
    -- A * 1012 / 10^14 < logGap < K / 2^71 ≤ A * 6586818670 / 2^71: contradiction!
    have h271 : (6586818670 : ℝ) * (10 : ℝ) ^ 14 < (1012 : ℝ) * (2 : ℝ) ^ 71 := by norm_num
    have h271pos : (0 : ℝ) < (2 : ℝ) ^ 71 := by positivity
    nlinarith
  · -- Case B ≥ 1: since logGap > 0, A ≥ 1, so K ≥ q21 + q22 = 72057431991, contradiction!
    have hBr : (0 : ℝ) < B := by exact_mod_cast hB
    have hg21_pos : (0 : ℝ) < 10439860591 * Real.log 2 - 6586818670 * Real.log 3 := by linarith
    have hAposR : (0 : ℝ) < A := by
      have : (0 : ℝ) < (A : ℝ) * (10439860591 * Real.log 2 - 6586818670 * Real.log 3) := by nlinarith
      exact (mul_pos_iff_of_pos_right hg21_pos).mp this
    have hAposZ : (0 : ℤ) < A := by exact_mod_cast hAposR
    omega

/-- **Bařina `2^71` Flat-Word Exclusion (`K ≤ 72,057,431,990` / `m ≤ 42,150,895,612`):**
Under `RawFloor 71`, NO nontrivial flat-word cycle exists with `K < 72,057,431,991`,
and every nontrivial flat-word cycle has at least `42,150,895,613` circuits (> 42.15 BILLION!).
In particular, `D_72 = (397,573,379, 630,138,897)` is excluded in one line! -/
theorem flat_word_no_cycle_of_barina (h71 : RawFloor 71) {x : ℕ} {w : List Circuit}
    (hw : FlatWord w) (hp : CircuitPath x w x) (hne : w ≠ []) (hx : x ≠ 1) :
    72057431991 ≤ circuitOdds w ∧ 42150895613 ≤ w.length := by
  have hK := barina_min_odds_all_cycles h71 hp hne hx
  have hfloor := valley_floor_of_raw_hits hp hne hx h71
  have hgap_pos : 0 < logGap (circuitSteps w) (circuitOdds w) :=
    (circuit_log_gap hp hne (by positivity) hfloor).1
  have hrat := positive_sign_ratio_q22 (by omega) hgap_pos
  have hbij := flat_signature_bijection hw
  have hm : 42150895613 ≤ w.length := by omega
  exact ⟨hK, hm⟩

/-- **Sharp flat-word gain above `q_21 + q_22`:** at `(K, S) = (2*q_21 + q_22, 2*p_21 + p_22)
= (78,644,250,661, 124,648,188,195)`, the general Hercher bound `m / logGap ≈ 2.94 × 10^{21}`
exceeds `2^71 ≈ 2.36 × 10^{21}`, whereas our sharp flat bound `2 b / (3 * logGap) ≈ 1.39 × 10^{21}`
strictly closes it under `RawFloor 71`! -/
theorem flat_word_no_cycle_at_2q21_plus_q22_of_barina (h71 : RawFloor 71)
    {x : ℕ} {w : List Circuit} (hw : FlatWord w) (hp : CircuitPath x w x)
    (hne : w ≠ []) (hx : x ≠ 1) :
    ¬ (circuitOdds w = 78644250661 ∧ circuitSteps w = 124648188195) := by
  rintro ⟨hK, hS⟩
  have hfloor := valley_floor_of_raw_hits hp hne hx h71
  have hsharp := flat_logGap_sharp_bound (X := 2 ^ 71) (by decide) hw hp hne hx hfloor
  have hb := (flat_signature_bijection hw).2.2.2.2.1
  rw [hK, hS] at hb hsharp
  have hbval : countTwoOne w = 32640313127 := by omega
  rw [hbval] at hsharp
  unfold logGap at hsharp
  obtain ⟨h2lo, _, _, h3hi⟩ := log23_enclosure_26
  have h10 : (0 : ℝ) < (10 : ℝ) ^ 26 := by positivity
  -- logGap(124648188195, 78644250661) > 1.563e-11
  have hgap_lo : (1563 : ℝ) / (10 : ℝ) ^ 14 <
      (124648188195 : ℝ) * Real.log 2 - (78644250661 : ℝ) * Real.log 3 := by
    have : (1563 : ℝ) * (10 : ℝ) ^ 12 <
        124648188195 * ((10 : ℝ) ^ 26 * Real.log 2) -
        78644250661 * ((10 : ℝ) ^ 26 * Real.log 3) := by linarith
    have hpow : (10 : ℝ) ^ 26 = (10 : ℝ) ^ 12 * (10 : ℝ) ^ 14 := by norm_num
    nlinarith
  have hcmp : (2 * (32640313127 : ℝ)) / (3 * (((2 ^ 71 : ℕ) : ℝ) - 1)) <
      (1563 : ℝ) / (10 : ℝ) ^ 14 := by norm_num
  linarith

/-- **Coupling with T13's `1/(82 K)` window (for all `K ≤ 10^105`):**
for ANY valley floor `X ≥ 2`, a nontrivial flat-word cycle with `K ≤ 10^105` must satisfy
`3 * (X - 1) < 164 * b * K`, hence `1995 * (X - 1) < 45264 * K^2` (`K > √((X - 1) / 22.69)`). -/
theorem flat_word_t13_window_bound {X x : ℕ} {w : List Circuit}
    (hX : 2 ≤ X) (hw : FlatWord w) (hp : CircuitPath x w x) (hne : w ≠ []) (hx : x ≠ 1)
    (hfloor : ∀ v ∈ circuitValleys x w, X ≤ v) (hKmax : circuitOdds w ≤ 10 ^ 105) :
    3 * (X - 1) < 164 * countTwoOne w * circuitOdds w ∧
    1995 * (X - 1) < 45264 * circuitOdds w ^ 2 := by
  have hKpos : 0 < circuitOdds w := (List.length_pos_iff.mpr hne).trans_le hp.count_bounds.1
  have hgap_pos : 0 < logGap (circuitSteps w) (circuitOdds w) :=
    (circuit_log_gap hp hne (by omega) hfloor).1
  have hsharp := flat_logGap_sharp_bound hX hw hp hne hx hfloor
  have hwin := two_log_window_sharp_nat (circuitSteps w) (circuitOdds w) hKpos hKmax
  have habs : |(circuitSteps w : ℝ) * Real.log 2 - (circuitOdds w : ℝ) * Real.log 3| =
      logGap (circuitSteps w) (circuitOdds w) := by
    unfold logGap at hgap_pos ⊢
    exact abs_of_pos hgap_pos
  rw [habs] at hwin
  have hlt : 1 / (82 * (circuitOdds w : ℝ)) <
      (2 * (countTwoOne w : ℝ)) / (3 * ((X : ℝ) - 1)) := lt_of_le_of_lt hwin hsharp
  have hKposR : (0 : ℝ) < circuitOdds w := by exact_mod_cast hKpos
  have hUposR : (0 : ℝ) < (X : ℝ) - 1 := by
    have : (2 : ℝ) ≤ X := by exact_mod_cast hX
    linarith
  have hcross : 3 * ((X : ℝ) - 1) < 164 * (countTwoOne w : ℝ) * (circuitOdds w : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hlt
    linarith
  have hXsub : ((X - 1 : ℕ) : ℝ) = (X : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ X)]; simp
  have h1 : 3 * (X - 1) < 164 * countTwoOne w * circuitOdds w := by
    rw [← hXsub] at hcross
    exact_mod_cast hcross
  -- Also 665 * b = 665*(2K - S) = 1330*K - 665*S < 1330*K - 1054*K = 276*K!
  have hrat := positive_sign_ratio_q8 hKpos hgap_pos
  have hb := (flat_signature_bijection hw).2.2.2.2.1
  have hb_ub : 665 * countTwoOne w < 276 * circuitOdds w := by omega
  have h2 : 1995 * (X - 1) < 45264 * circuitOdds w ^ 2 := by
    have t1 : 665 * (3 * (X - 1)) < 665 * (164 * countTwoOne w * circuitOdds w) :=
      Nat.mul_lt_mul_of_pos_left h1 (by decide)
    have t2 : 665 * (164 * countTwoOne w * circuitOdds w) =
        164 * (665 * countTwoOne w) * circuitOdds w := by ring
    have t3 : 164 * (665 * countTwoOne w) * circuitOdds w <
        164 * (276 * circuitOdds w) * circuitOdds w :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hb_ub (by decide)) hKpos
    nlinarith
  exact ⟨h1, h2⟩

/-- On any `B`-bounded-rise circuit word (`∀ c ∈ w, c.rise ≤ B`), `K ≤ B * m`. -/
theorem odds_le_of_bounded_rise {B : ℕ} {w : List Circuit} (hB : ∀ c ∈ w, c.rise ≤ B) :
    circuitOdds w ≤ B * w.length := by
  induction w with
  | nil => simp [circuitOdds]
  | cons c rest ih =>
    have hc := hB c (by simp)
    have hrest := ih (fun c' hc' => hB c' (by simp [hc']))
    have ho : circuitOdds (c :: rest) = c.rise + circuitOdds rest := rfl
    rw [ho, List.length_cons, Nat.mul_succ]
    omega

/-- **General `B`-Bounded-Rise Exclusion (Unconditional):**
On any nontrivial Collatz cycle whose circuits all satisfy `c.rise ≤ B`:
`79,335 ≤ B * w.length` (e.g. `m ≥ 39,668` for `B = 2`, `m ≥ 7,934` for `B = 10`). -/
theorem bounded_rise_no_cycle_unconditional {B x : ℕ} {w : List Circuit}
    (hB : ∀ c ∈ w, c.rise ≤ B) (hp : CircuitPath x w x) (hne : w ≠ []) (hx : x ≠ 1) :
    79335 ≤ B * w.length :=
  (unconditional_min_odds_all_cycles hp hne hx).trans (odds_le_of_bounded_rise hB)

/-- **General `B`-Bounded-Rise Exclusion (Bařina `2^71`):**
Under `RawFloor 71`, on any nontrivial Collatz cycle whose circuits all satisfy `c.rise ≤ B`:
`72,057,431,991 ≤ B * w.length` (e.g. `m ≥ 36,028,715,996` for `B = 2`). -/
theorem bounded_rise_min_circuits_of_barina (h71 : RawFloor 71) {B x : ℕ} {w : List Circuit}
    (hB : ∀ c ∈ w, c.rise ≤ B) (hp : CircuitPath x w x) (hne : w ≠ []) (hx : x ≠ 1) :
    72057431991 ≤ B * w.length :=
  (barina_min_odds_all_cycles h71 hp hne hx).trans (odds_le_of_bounded_rise hB)

/-- **Quantitative Anti-Flatness Theorem:**
Any nontrivial Collatz cycle with at most `M` circuits MUST contain a circuit with
rise `≥ ⌈79,335 / M⌉` unconditionally (and `≥ ⌈72,057,431,991 / M⌉` under `RawFloor 71`). -/
theorem small_cycle_requires_large_rise {M x : ℕ} {w : List Circuit}
    (hp : CircuitPath x w x) (hne : w ≠ []) (hx : x ≠ 1) (hM : w.length ≤ M) :
    (∃ c ∈ w, 79335 ≤ c.rise * M) ∧
    (RawFloor 71 → ∃ c ∈ w, 72057431991 ≤ c.rise * M) := by
  constructor
  · by_contra hno
    push Not at hno
    have hK := unconditional_min_odds_all_cycles hp hne hx
    have hsum : circuitOdds w * M < 79335 * w.length := by
      have aux : ∀ ds : List Circuit, ds ≠ [] → (∀ c ∈ ds, c.rise * M < 79335) →
          circuitOdds ds * M < 79335 * ds.length := by
        intro ds
        induction ds with
        | nil => intro h; exact absurd rfl h
        | cons c rest ih =>
          intro _ hall
          have hc := hall c (by simp)
          have ho : circuitOdds (c :: rest) = c.rise + circuitOdds rest := rfl
          rw [ho, List.length_cons, Nat.add_mul, Nat.mul_succ]
          cases rest with
          | nil => simp [circuitOdds]; omega
          | cons c' rest' =>
            have hr := ih (by simp) (fun d hd => hall d (by simp [hd]))
            omega
      exact aux w hne hno
    have hle : 79335 * w.length ≤ 79335 * M := Nat.mul_le_mul_left 79335 hM
    have hge : 79335 * M ≤ circuitOdds w * M := Nat.mul_le_mul_right M hK
    omega
  · intro h71
    by_contra hno
    push Not at hno
    have hK := barina_min_odds_all_cycles h71 hp hne hx
    have hsum : circuitOdds w * M < 72057431991 * w.length := by
      have aux : ∀ ds : List Circuit, ds ≠ [] → (∀ c ∈ ds, c.rise * M < 72057431991) →
          circuitOdds ds * M < 72057431991 * ds.length := by
        intro ds
        induction ds with
        | nil => intro h; exact absurd rfl h
        | cons c rest ih =>
          intro _ hall
          have hc := hall c (by simp)
          have ho : circuitOdds (c :: rest) = c.rise + circuitOdds rest := rfl
          rw [ho, List.length_cons, Nat.add_mul, Nat.mul_succ]
          cases rest with
          | nil => simp [circuitOdds]; omega
          | cons c' rest' =>
            have hr := ih (by simp) (fun d hd => hall d (by simp [hd]))
            omega
      exact aux w hne hno
    have hle : 72057431991 * w.length ≤ 72057431991 * M := Nat.mul_le_mul_left _ hM
    have hge : 72057431991 * M ≤ circuitOdds w * M := Nat.mul_le_mul_right M hK
    omega

end Pillar2

/-! ## Pillar 3 — All-`K` Christoffel/Sturmian exclusion, `3n + d` witnesses & honest frontier -/

section Pillar3

/-! ### Pillar 3a — All-`K` Christoffel/Sturmian flat-word exclusion via `{2,3}`-smooth determinant -/

/-- The Stern-Brocot / Christoffel tree of standard flat-word pairs `(u, v)`.
Starting from `([(1,1)], [(2,1)])`, the elementary Nielsen moves `(u, v) ↦ (u, u ++ v)`
and `(u, v) ↦ (u ++ v, v)` generate EVERY primitive upper Christoffel/Sturmian word `u ++ v`
with coprime counts `(a, b)` (`a ≥ 1, b ≥ 1`). -/
inductive StandardFlatPair : List Circuit → List Circuit → Prop
  | base : StandardFlatPair [⟨1, 1⟩] [⟨2, 1⟩]
  | left {u v : List Circuit} : StandardFlatPair u v → StandardFlatPair u (u ++ v)
  | right {u v : List Circuit} : StandardFlatPair u v → StandardFlatPair (u ++ v) v

/-- A primitive Christoffel / Sturmian flat word `w = u ++ v` for a `StandardFlatPair u v`. -/
def IsChristoffelFlat (w : List Circuit) : Prop :=
  ∃ u v, StandardFlatPair u v ∧ w = u ++ v

/-- Signed cyclic determinant `D_Z(w) = 2^{S(w)} - 3^{K(w)}`. -/
def cutDenZ (w : List Circuit) : ℤ :=
  (2 : ℤ) ^ circuitSteps w - 3 ^ circuitOdds w

theorem cutDenZ_append (u v : List Circuit) :
    cutDenZ (u ++ v) =
      (3 : ℤ) ^ circuitOdds v * cutDenZ u + (2 : ℤ) ^ circuitSteps u * cutDenZ v := by
  unfold cutDenZ
  rw [odds_append, steps_append, pow_add, pow_add]
  ring

/-- Every `StandardFlatPair u v` consists of nonempty flat words, with `countOneOne u ≥ 1`,
`countTwoOne v ≥ 1`. -/
theorem standardFlatPair_props {u v : List Circuit} (h : StandardFlatPair u v) :
    FlatWord u ∧ FlatWord v ∧ 1 ≤ countOneOne u ∧ 1 ≤ countTwoOne v := by
  induction h with
  | base =>
    refine ⟨fun c hc => by simp at hc; exact Or.inl hc,
            fun c hc => by simp at hc; exact Or.inr hc, by decide, by decide⟩
  | left _ ih =>
    rcases ih with ⟨hu, hv, ha, hb⟩
    exact ⟨hu, flat_append_iff.mpr ⟨hu, hv⟩, ha, by rw [countTwoOne_append]; omega⟩
  | right _ ih =>
    rcases ih with ⟨hu, hv, ha, hb⟩
    exact ⟨flat_append_iff.mpr ⟨hu, hv⟩, hv, by rw [countOneOne_append]; omega, hb⟩

private theorem coprime_sub_right {a b : ℕ} (h : a ≤ b) (hc : Nat.Coprime a b) :
    Nat.Coprime a (b - a) := by
  rw [Nat.Coprime]
  have hd1 : Nat.gcd a (b - a) ∣ a := Nat.gcd_dvd_left _ _
  have hd2 : Nat.gcd a (b - a) ∣ b - a := Nat.gcd_dvd_right _ _
  have hdb : Nat.gcd a (b - a) ∣ b := by
    have := dvd_add hd2 hd1
    rwa [Nat.sub_add_cancel h] at this
  exact Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd hd1 hdb)

/-- Pure-`ℕ` Stern-Brocot Bezout decomposition: every coprime `(a, b)` with `1 ≤ a, 1 ≤ b`
splits as `(a1, b1) + (a2, b2)` with `a1 * b2 = b1 * a2 + 1`. -/
private theorem stern_brocot_bezout :
    ∀ n a b : ℕ, a + b = n → 1 ≤ a → 1 ≤ b → Nat.Coprime a b →
      ∃ a1 b1 a2 b2 : ℕ, a1 + a2 = a ∧ b1 + b2 = b ∧ a1 * b2 = b1 * a2 + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hsum ha hb hcop
    rcases lt_trichotomy a b with hlt | heq | hgt
    · have hcop' : Nat.Coprime a (b - a) := coprime_sub_right hlt.le hcop
      obtain ⟨a1, b1, a2, b2, h1, h2, hdet⟩ := ih (a + (b - a)) (by omega) a (b - a) rfl ha (by omega) hcop'
      refine ⟨a1, a1 + b1, a2, a2 + b2, h1, by omega, ?_⟩
      calc a1 * (a2 + b2) = a1 * a2 + a1 * b2 := by ring
        _ = a1 * a2 + (b1 * a2 + 1) := by rw [hdet]
        _ = (a1 + b1) * a2 + 1 := by ring
    · subst heq
      have ha1 : a = 1 := by simpa using hcop
      subst ha1
      exact ⟨1, 0, 0, 1, rfl, rfl, rfl⟩
    · have hcop' : Nat.Coprime (a - b) b := (coprime_sub_right hgt.le hcop.symm).symm
      obtain ⟨a1, b1, a2, b2, h1, h2, hdet⟩ := ih ((a - b) + b) (by omega) (a - b) b rfl (by omega) hb hcop'
      refine ⟨a1 + b1, b1, a2 + b2, b2, by omega, h2, ?_⟩
      calc (a1 + b1) * b2 = a1 * b2 + b1 * b2 := by ring
        _ = (b1 * a2 + 1) + b1 * b2 := by rw [hdet]
        _ = b1 * (a2 + b2) + 1 := by ring

/-- Every unimodular pair `a1 * b2 = b1 * a2 + 1` is realized by a `StandardFlatPair u v`. -/
private theorem standardFlatPair_of_unimodular :
    ∀ n a1 b1 a2 b2 : ℕ, a1 + b1 + a2 + b2 = n → a1 * b2 = b1 * a2 + 1 →
      ∃ u v, StandardFlatPair u v ∧
        countOneOne u = a1 ∧ countTwoOne u = b1 ∧
        countOneOne v = a2 ∧ countTwoOne v = b2 := by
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
      exact ⟨[⟨1, 1⟩], [⟨2, 1⟩], .base, by decide, by decide, by decide, by decide⟩
    · by_cases hle : a1 ≤ a2 ∧ b1 ≤ b2
      · obtain ⟨ha, hb⟩ := hle
        have hpos1 : 1 ≤ a1 + b1 := by
          by_contra h0
          have : a1 = 0 := by omega
          subst this; simp at hdet
        have hdet' : a1 * (b2 - b1) = b1 * (a2 - a1) + 1 := by
          have : a1 * (b2 - b1) + a1 * b1 = a1 * b2 := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hb]
          have : b1 * (a2 - a1) + b1 * a1 = b1 * a2 := by
            rw [← Nat.mul_add, Nat.sub_add_cancel ha]
          nlinarith
        obtain ⟨u, v, huv, hu1, hu2, hv1, hv2⟩ :=
          ih (a1 + b1 + (a2 - a1) + (b2 - b1)) (by omega) a1 b1 (a2 - a1) (b2 - b1) rfl hdet'
        refine ⟨u, u ++ v, .left huv, hu1, hu2, ?_, ?_⟩
        · rw [countOneOne_append, hu1, hv1]; omega
        · rw [countTwoOne_append, hu2, hv2]; omega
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
              have : a2 = 0 ∧ b1 = 0 := by omega
              exact hbase this
        obtain ⟨ha, hb⟩ := hge
        have hpos2 : 1 ≤ a2 + b2 := by
          by_contra h0
          have : b2 = 0 := by omega
          subst this; simp at hdet
        have hdet' : (a1 - a2) * b2 = (b1 - b2) * a2 + 1 := by
          have : (a1 - a2) * b2 + a2 * b2 = a1 * b2 := by
            rw [← Nat.add_mul, Nat.sub_add_cancel ha]
          have : (b1 - b2) * a2 + b2 * a2 = b1 * a2 := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hb]
          nlinarith
        obtain ⟨u, v, huv, hu1, hu2, hv1, hv2⟩ :=
          ih ((a1 - a2) + (b1 - b2) + a2 + b2) (by omega) (a1 - a2) (b1 - b2) a2 b2 rfl hdet'
        refine ⟨u ++ v, v, .right huv, ?_, ?_, hv1, hv2⟩
        · rw [countOneOne_append, hu1, hv1]; omega
        · rw [countTwoOne_append, hu2, hv2]; omega

/-- **Existence of a Christoffel flat word at EVERY coprime `(a, b)` with `a ≥ 1, b ≥ 1`:**
this infinite family hits EVERY positive convergent `(q_n, p_n)` of `log₂ 3` to `∞`! -/
theorem christoffel_exists_coprime {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) :
    ∃ w, IsChristoffelFlat w ∧ countOneOne w = a ∧ countTwoOne w = b ∧
      circuitOdds w = a + 2 * b ∧ circuitSteps w = 2 * a + 3 * b := by
  obtain ⟨a1, b1, a2, b2, h1, h2, hdet⟩ := stern_brocot_bezout (a + b) a b rfl ha hb hcop
  obtain ⟨u, v, huv, hu1, hu2, hv1, hv2⟩ :=
    standardFlatPair_of_unimodular (a1 + b1 + a2 + b2) a1 b1 a2 b2 rfl hdet
  have hflat : FlatWord (u ++ v) := by
    obtain ⟨hfu, hfv, _, _⟩ := standardFlatPair_props huv
    exact flat_append_iff.mpr ⟨hfu, hfv⟩
  have ha_eq : countOneOne (u ++ v) = a := by rw [countOneOne_append, hu1, hv1, h1]
  have hb_eq : countTwoOne (u ++ v) = b := by rw [countTwoOne_append, hu2, hv2, h2]
  have hbij := flat_signature_bijection hflat
  exact ⟨u ++ v, ⟨u, v, huv, rfl⟩, ha_eq, hb_eq, by omega, by omega⟩

/-- **The `{2, 3}`-Smooth Christoffel Determinant Invariant:**
For EVERY `StandardFlatPair u v` in the entire infinite Stern-Brocot tree,
`flatDefectWeight u * cutDenZ v - flatDefectWeight v * cutDenZ u = -(2 ^ X * 3 ^ Y)`
for some `X, Y : ℕ`! -/
theorem christoffel_det_smooth {u v : List Circuit} (h : StandardFlatPair u v) :
    ∃ X Y : ℕ,
      (flatDefectWeight u : ℤ) * cutDenZ v - (flatDefectWeight v : ℤ) * cutDenZ u =
        -((2 : ℤ) ^ X * 3 ^ Y) := by
  induction h with
  | base =>
    refine ⟨0, 0, ?_⟩
    simp [flatDefectWeight, cutDenZ, circuitSteps, circuitOdds]
  | @left u v _ ih =>
    obtain ⟨X, Y, hdet⟩ := ih
    refine ⟨X + circuitSteps u, Y, ?_⟩
    rw [flatDefectWeight_append, cutDenZ_append]
    push_cast
    rw [pow_add]
    linear_combination (2 : ℤ) ^ circuitSteps u * hdet
  | @right u v _ ih =>
    obtain ⟨X, Y, hdet⟩ := ih
    refine ⟨X, Y + circuitOdds v, ?_⟩
    rw [flatDefectWeight_append, cutDenZ_append]
    push_cast
    rw [pow_add]
    linear_combination (3 : ℤ) ^ circuitOdds v * hdet

/-- For every positive-sign `w` with `3^K < 2^S`, `cutDen w = 2^S - 3^K` is coprime to `2` and `3`. -/
private theorem cutDen_coprime_two_three {w : List Circuit}
    (hK : 0 < circuitOdds w) (hS : 0 < circuitSteps w) (hlt : 3 ^ circuitOdds w < 2 ^ circuitSteps w) :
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

/-- **Exact Coprimality Theorem for ALL Primitive Christoffel/Sturmian Flat Words:**
For EVERY `IsChristoffelFlat w` with `3^K < 2^S`, `Nat.Coprime (flatDefectWeight w) (cutDen w)`! -/
theorem christoffel_coprime_weight_cutDen {w : List Circuit}
    (hw : IsChristoffelFlat w) (hlt : 3 ^ circuitOdds w < 2 ^ circuitSteps w) :
    Nat.Coprime (flatDefectWeight w) (cutDen w) := by
  obtain ⟨u, v, huv, rfl⟩ := hw
  obtain ⟨hfu, hfv, ha_u, hb_v⟩ := standardFlatPair_props huv
  have hflat : FlatWord (u ++ v) := flat_append_iff.mpr ⟨hfu, hfv⟩
  have hbij := flat_signature_bijection hflat
  have ha_uv : 1 ≤ countOneOne (u ++ v) := by rw [countOneOne_append]; omega
  have hb_uv : 1 ≤ countTwoOne (u ++ v) := by rw [countTwoOne_append]; omega
  have hKpos : 0 < circuitOdds (u ++ v) := by omega
  have hSpos : 0 < circuitSteps (u ++ v) := by omega
  obtain ⟨hcop2, hcop3⟩ := cutDen_coprime_two_three hKpos hSpos hlt
  -- Apply `christoffel_det_smooth` to `.left huv : StandardFlatPair u (u ++ v)`!
  obtain ⟨X, Y, hdet⟩ := christoffel_det_smooth (.left huv)
  -- Let g = Nat.gcd (flatDefectWeight (u ++ v)) (cutDen (u ++ v)).
  set g := Nat.gcd (flatDefectWeight (u ++ v)) (cutDen (u ++ v))
  have hgW : (g : ℤ) ∣ (flatDefectWeight (u ++ v) : ℤ) :=
    Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hgD_nat : g ∣ cutDen (u ++ v) := Nat.gcd_dvd_right _ _
  have hD_cast : (cutDen (u ++ v) : ℤ) = cutDenZ (u ++ v) := by
    unfold cutDen cutDenZ
    rw [Nat.cast_sub hlt.le]
    push_cast; rfl
  have hgD : (g : ℤ) ∣ cutDenZ (u ++ v) := by
    rw [← hD_cast]
    exact Int.ofNat_dvd.mpr hgD_nat
  have hg_dvd_det : (g : ℤ) ∣ -((2 : ℤ) ^ X * 3 ^ Y) := by
    rw [← hdet]
    exact dvd_sub (dvd_mul_of_dvd_right hgD _) (dvd_mul_of_dvd_left hgW _)
  have hg_dvd_smooth : g ∣ 2 ^ X * 3 ^ Y := by
    have h1 : (g : ℤ) ∣ (2 : ℤ) ^ X * 3 ^ Y := dvd_neg.mp hg_dvd_det
    exact Int.ofNat_dvd.mp (by exact_mod_cast h1)
  have hg_cop2 : Nat.Coprime g 2 := hcop2.coprime_dvd_left hgD_nat
  have hg_cop3 : Nat.Coprime g 3 := hcop3.coprime_dvd_left hgD_nat
  have hg_cop_smooth : Nat.Coprime g (2 ^ X * 3 ^ Y) :=
    (hg_cop2.pow_right X).mul_right (hg_cop3.pow_right Y)
  have hg1 : g ∣ 1 := hg_cop_smooth.dvd_of_dvd_mul_left (by simpa using hg_dvd_smooth)
  exact Nat.dvd_one.mp hg1

/-- Every positive-sign `IsChristoffelFlat w` has `cutDen w ≠ 1` (since `S ≥ 5`, `2^S - 3^K ≢ 1 (mod 8)`!). -/
private theorem christoffel_cutDen_gt_one {w : List Circuit}
    (hw : IsChristoffelFlat w) (hlt : 3 ^ circuitOdds w < 2 ^ circuitSteps w) :
    1 < cutDen w := by
  obtain ⟨u, v, huv, rfl⟩ := hw
  obtain ⟨hfu, hfv, ha_u, hb_v⟩ := standardFlatPair_props huv
  have hflat : FlatWord (u ++ v) := flat_append_iff.mpr ⟨hfu, hfv⟩
  have hbij := flat_signature_bijection hflat
  have ha_uv : 1 ≤ countOneOne (u ++ v) := by rw [countOneOne_append]; omega
  have hb_uv : 1 ≤ countTwoOne (u ++ v) := by rw [countTwoOne_append]; omega
  have hS5 : 5 ≤ circuitSteps (u ++ v) := by omega
  have h2mod8 : 2 ^ circuitSteps (u ++ v) % 8 = 0 := by
    obtain ⟨s, hs⟩ : ∃ s, circuitSteps (u ++ v) = s + 3 := ⟨circuitSteps (u ++ v) - 3, by omega⟩
    rw [hs, pow_add]
    have : (2 : ℕ) ^ 3 = 8 := by decide
    rw [this]; omega
  have h3mod8 : 3 ^ circuitOdds (u ++ v) % 8 = 1 ∨ 3 ^ circuitOdds (u ++ v) % 8 = 3 := by
    clear hlt hS5 h2mod8 hbij ha_uv hb_uv hflat huv hfu hfv ha_u hb_v
    induction (circuitOdds (u ++ v)) with
    | zero => left; decide
    | succ k ih =>
      rw [pow_succ]
      rcases ih with h | h
      · right; omega
      · left; omega
  unfold cutDen
  omega

/-- **ALL-`K` CHRISTOFFEL / STURMIAN FLAT-WORD EXCLUSION THEOREM (100% UNCONDITIONAL, ZERO FLOOR):**
For EVERY Christoffel / Sturmian flat word `w = a ++ b` — of ANY length `m` up to `∞` —
NO cyclic rotation `b ++ a` can carry a nontrivial Collatz cycle! -/
theorem christoffel_flat_rotation_no_cycle {a b : List Circuit} {x : ℕ}
    (hw : IsChristoffelFlat (a ++ b)) (hp : CircuitPath x (b ++ a) x) : False := by
  obtain ⟨u, v, huv, heq⟩ := hw
  obtain ⟨hfu, hfv, ha_u, hb_v⟩ := standardFlatPair_props huv
  have hflat_ab : FlatWord (a ++ b) := heq ▸ flat_append_iff.mpr ⟨hfu, hfv⟩
  have hflat_ba : FlatWord (b ++ a) := flat_rotate hflat_ab
  have hne_ab : a ++ b ≠ [] := by
    intro hnil
    have : countOneOne (a ++ b) = 0 := by rw [hnil]; rfl
    rw [heq, countOneOne_append] at this; omega
  have hne_ba : b ++ a ≠ [] := by
    intro hnil
    have hlen : (b ++ a).length = (a ++ b).length := by simp [Nat.add_comm]
    rw [hnil] at hlen
    exact hne_ab (List.eq_nil_of_length_eq_zero hlen.symm)
  have hlt_ba := closed_path_sign hp hne_ba
  have hlt_ab : 3 ^ circuitOdds (a ++ b) < 2 ^ circuitSteps (a ++ b) := by
    rwa [circuitOdds_rotate, circuitSteps_rotate] at hlt_ba
  have hD_gt1 := christoffel_cutDen_gt_one ⟨u, v, huv, heq⟩ hlt_ab
  have hcopW := christoffel_coprime_weight_cutDen ⟨u, v, huv, heq⟩ hlt_ab
  have hKpos : 0 < circuitOdds (a ++ b) := by
    have hbij := flat_signature_bijection hflat_ab
    have : 1 ≤ countOneOne (a ++ b) := by rw [heq, countOneOne_append]; omega
    omega
  have hSpos : 0 < circuitSteps (a ++ b) := by
    have hbij := flat_signature_bijection hflat_ab
    have : 1 ≤ countOneOne (a ++ b) := by rw [heq, countOneOne_append]; omega
    omega
  obtain ⟨hcop2, hcop3⟩ := cutDen_coprime_two_three hKpos hSpos hlt_ab
  -- Relate flatDefectWeight (a ++ b) and flatDefectWeight (b ++ a) modulo cutDen (a ++ b)!
  -- On a closed path at `b ++ a`, `cutDen (b ++ a) ∣ 6 * flatDefectWeight (b ++ a)`.
  have heq_ba := flat_cycle_weight_eq hflat_ba hp hne_ba
  have hdvd_ba : cutDen (a ++ b) ∣ 6 * flatDefectWeight (b ++ a) := by
    rw [← cutDen_rotate a b]
    exact ⟨x - 1, heq_ba.symm⟩
  -- Since gcd(cutDen, 6) = 1, cutDen ∣ flatDefectWeight (b ++ a)
  have hcop6 : Nat.Coprime (cutDen (a ++ b)) 6 := by
    have : (6 : ℕ) = 2 * 3 := by decide
    rw [this]; exact hcop2.mul_right hcop3
  have hdvd_Wba : cutDen (a ++ b) ∣ flatDefectWeight (b ++ a) :=
    hcop6.dvd_of_dvd_mul_left hdvd_ba
  -- Now use the exact rotation identity modulo cutDen (a ++ b):
  -- 2^{S(b)} * W(a ++ b) ≡ 3^{K(a)} * W(b ++ a) (mod cutDen (a ++ b))!
  -- Check:
  --   2^{S(b)} * W(a ++ b) = 2^{S(b)} * (3^{K(b)} W(a) + 2^{S(a)} W(b))
  --                        = 3^{K(b)} * 2^{S(b)} W(a) + 2^{S(a)+S(b)} W(b)
  --   3^{K(a)} * W(b ++ a) = 3^{K(a)} * (3^{K(a)}? no: 3^{K(a)} W(b) + 2^{S(b)} W(a))
  -- Wait: 3^{K(b)} * W(b ++ a) = 3^{K(b)} * (3^{K(a)} W(b) + 2^{S(b)} W(a))
  --                            = 3^{K(a)+K(b)} W(b) + 3^{K(b)} * 2^{S(b)} W(a)!
  -- Subtracting:
  --   2^{S(b)} * W(a ++ b) - 3^{K(b)} * W(b ++ a) = (2^{S(a)+S(b)} - 3^{K(a)+K(b)}) * W(b)
  --                                               = cutDen (a ++ b) * W(b)!!
  have hrot_id : 2 ^ circuitSteps b * flatDefectWeight (a ++ b) =
      3 ^ circuitOdds b * flatDefectWeight (b ++ a) + cutDen (a ++ b) * flatDefectWeight b := by
    rw [flatDefectWeight_append a b, flatDefectWeight_append b a]
    unfold cutDen
    rw [odds_append, steps_append, pow_add, pow_add]
    have hle : 3 ^ circuitOdds a * 3 ^ circuitOdds b ≤ 2 ^ circuitSteps a * 2 ^ circuitSteps b := by
      rw [← pow_add, ← pow_add, ← odds_append, ← steps_append]; exact hlt_ab.le
    zify [hle]
    ring
  have hdvd_mul : cutDen (a ++ b) ∣ 2 ^ circuitSteps b * flatDefectWeight (a ++ b) := by
    rw [hrot_id]
    exact dvd_add (dvd_mul_of_dvd_right hdvd_Wba _) (dvd_mul_right _ _)
  have hcop2Sb : Nat.Coprime (cutDen (a ++ b)) (2 ^ circuitSteps b) := hcop2.pow_right _
  have hdvd_Wab : cutDen (a ++ b) ∣ flatDefectWeight (a ++ b) :=
    hcop2Sb.dvd_of_dvd_mul_left hdvd_mul
  have hD1 : cutDen (a ++ b) ∣ 1 := by
    rw [← hcopW.gcd_eq_one]
    exact Nat.dvd_gcd hdvd_Wab (dvd_refl _)
  have : cutDen (a ++ b) ≤ 1 := Nat.le_of_dvd (by decide) hD1
  omega

/-- **ALL-`K` Periodic-Power Christoffel Exclusion:**
Not even ANY periodic repetition `wordPow (b ++ a) r` (`r ≥ 1`) of any rotation of any
Christoffel flat word can carry a nontrivial Collatz cycle — for ALL `K` to `∞`! -/
theorem christoffel_flat_power_no_cycle {a b : List Circuit} {r x : ℕ} (hr : 1 ≤ r)
    (hw : IsChristoffelFlat (a ++ b)) (hp : CircuitPath x (wordPow (b ++ a) r) x) :
    False := by
  obtain ⟨u, v, huv, heq⟩ := hw
  obtain ⟨hfu, hfv, ha_u, hb_v⟩ := standardFlatPair_props huv
  have hflat_ab : FlatWord (a ++ b) := heq ▸ flat_append_iff.mpr ⟨hfu, hfv⟩
  have hflat_ba : FlatWord (b ++ a) := flat_rotate hflat_ab
  have hv_ba : ValidWord (b ++ a) := flat_valid hflat_ba
  have hne_ab : a ++ b ≠ [] := by
    intro hnil
    have : countOneOne (a ++ b) = 0 := by rw [hnil]; rfl
    rw [heq, countOneOne_append] at this; omega
  have hne_ba : b ++ a ≠ [] := by
    intro hnil
    have hlen : (b ++ a).length = (a ++ b).length := by simp [Nat.add_comm]
    rw [hnil] at hlen
    exact hne_ab (List.eq_nil_of_length_eq_zero hlen.symm)
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hne_pow : wordPow (b ++ a) (r' + 1) ≠ [] := by
    intro hnil
    change (b ++ a) ++ wordPow (b ++ a) r' = [] at hnil
    exact hne_ba (List.append_eq_nil_iff.mp hnil).1
  have hlt_pow := closed_path_sign hp hne_pow
  rw [odds_wordPow, steps_wordPow] at hlt_pow
  have hlt_ba : 3 ^ circuitOdds (b ++ a) < 2 ^ circuitSteps (b ++ a) := by
    by_contra hge
    push Not at hge
    have : (2 ^ circuitSteps (b ++ a)) ^ (r' + 1) ≤ (3 ^ circuitOdds (b ++ a)) ^ (r' + 1) :=
      Nat.pow_le_pow_left hge (r' + 1)
    rw [← pow_mul, ← pow_mul] at this
    omega
  have hF_eq := circuit_cycle_fallSum_eq hp
  have hdvd_pow : cutDen (wordPow (b ++ a) (r' + 1)) ∣ circuitFallSum (wordPow (b ++ a) (r' + 1)) := by
    have hcast : (cutDen (wordPow (b ++ a) (r' + 1)) : ℤ) =
        (2 : ℤ) ^ circuitSteps (wordPow (b ++ a) (r' + 1)) -
        3 ^ circuitOdds (wordPow (b ++ a) (r' + 1)) := by
      unfold cutDen
      rw [Nat.cast_sub (closed_path_sign hp hne_pow).le]; push_cast; rfl
    rw [← hcast] at hF_eq
    have hnat : cutDen (wordPow (b ++ a) (r' + 1)) * (x + 1) =
        circuitFallSum (wordPow (b ++ a) (r' + 1)) := by exact_mod_cast hF_eq
    exact ⟨x + 1, hnat.symm⟩
  have hFpow := fallSum_wordPow (b ++ a) (r' + 1)
  have hgid := geomSum_identity (circuitSteps (b ++ a)) (circuitOdds (b ++ a)) (r' + 1)
  have hgpos := geomSum_pos (circuitSteps (b ++ a)) (circuitOdds (b ++ a)) r'
  have hDpow_eq : cutDen (wordPow (b ++ a) (r' + 1)) =
      geomSum (circuitSteps (b ++ a)) (circuitOdds (b ++ a)) (r' + 1) * cutDen (b ++ a) := by
    unfold cutDen
    rw [odds_wordPow, steps_wordPow]
    have hZ : ((2 ^ (circuitSteps (b ++ a) * (r' + 1)) - 3 ^ (circuitOdds (b ++ a) * (r' + 1)) : ℕ) : ℤ) =
        ((geomSum (circuitSteps (b ++ a)) (circuitOdds (b ++ a)) (r' + 1) *
          (2 ^ circuitSteps (b ++ a) - 3 ^ circuitOdds (b ++ a)) : ℕ) : ℤ) := by
      rw [Nat.cast_sub hlt_pow.le, Nat.cast_mul, Nat.cast_sub hlt_ba.le]
      push_cast
      linarith
    exact_mod_cast hZ
  rw [hDpow_eq, hFpow] at hdvd_pow
  have hdvd_ba : cutDen (b ++ a) ∣ circuitFallSum (b ++ a) := by
    obtain ⟨q, hq⟩ := hdvd_pow
    refine ⟨q, ?_⟩
    have : geomSum (circuitSteps (b ++ a)) (circuitOdds (b ++ a)) (r' + 1) *
        circuitFallSum (b ++ a) =
        geomSum (circuitSteps (b ++ a)) (circuitOdds (b ++ a)) (r' + 1) *
        (cutDen (b ++ a) * q) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hgpos this
  obtain ⟨y, hpy⟩ := (circuit_cycle_iff_cut_dvd hv_ba hne_ba hlt_ba).mpr hdvd_ba
  exact christoffel_flat_rotation_no_cycle ⟨u, v, huv, heq⟩ hpy

/-! ### Pillar 3b — Genuine `3n + d` Strip-Flat cycle witnesses (sharp separation from `3n + 1`) -/

private theorem dfits_one_one {d x y : ℕ} (hx : (x + d) % 2 = 0)
    (hstep : 4 * y = 3 * x + d) (hyodd : y % 2 = 1) :
    DFits d ⟨1, 1⟩ x y := by
  refine ⟨(x + d) / 2, by decide, by decide, ?_, ?_, hyodd⟩ <;> (simp only [pow_one]; omega)

private theorem dfits_two_one {d x y : ℕ} (hx : (x + d) % 4 = 0)
    (hstep : 8 * y = 9 * x + 5 * d) (hyodd : y % 2 = 1) :
    DFits d ⟨2, 1⟩ x y := by
  refine ⟨(x + d) / 4, by decide, by decide, ?_, ?_, hyodd⟩ <;> (norm_num; omega)

private theorem stripFlat_check {w : List Circuit}
    (hf : FlatWord w)
    (hp : ∀ i ≤ w.length, StripSig (circuitOdds (w.take i)) (circuitSteps (w.take i))) :
    StripFlat w := by
  refine ⟨hf, ?_⟩
  intro a b hab
  have ha : a = w.take a.length := by rw [hab, List.take_left]
  have hle : a.length ≤ w.length := by rw [hab, List.length_append]; omega
  rw [ha]
  exact hp a.length hle

/-- **Genuine `3n + d` Primitive Strip-Flat Cycle Witnesses:**
Sharp separation between `3n + 1` and `3n + d` on the `StripFlat` corridor!
* `d = 5`: `29 ↔ 23` on `[(1,1), (2,1)]` (`K = 3, S = 5, D = 5`, `StripFlat`, `gcd(29, 5) = 1`)
* `d = 13`: `421 → 319 → 367 → 421` on `[(1,1), (2,1), (2,1)]` (`K = 5, S = 8, D = 13` —
  right on the convergent `8/5` of `log₂ 3`!, `StripFlat`, `gcd(421, 13) = 1`)
* `d = 233`: `2465 → 1907 → 2291 → 2723 → 3209 → 2465` on `[(1,1), (2,1), (2,1), (2,1), (1,1)]`
  (`K = 8, S = 13, D = 1631 = 7 * 233`, `StripFlat`, `gcd(2465, 233) = 1`, demonstrating a
  NON-Christoffel `StripFlat` word with nontrivial `gcd(defectZ, D) = 7`!). -/
theorem three_n_plus_d_flat_word_cycle_witness :
    (DPath 5 29 [⟨1, 1⟩, ⟨2, 1⟩] 29 ∧
      StripFlat [⟨1, 1⟩, ⟨2, 1⟩] ∧ Nat.Coprime 29 5) ∧
    (DPath 13 421 [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩] 421 ∧
      StripFlat [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩] ∧ Nat.Coprime 421 13) ∧
    (DPath 233 2465 [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩] 2465 ∧
      StripFlat [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩] ∧
      Nat.Coprime 2465 233 ∧
      Nat.gcd (flatDefectWeight [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩])
        (cutDen [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩]) = 7) := by
  refine ⟨⟨?_, ?_, by decide⟩, ⟨?_, ?_, by decide⟩, ⟨?_, ?_, by decide, by decide⟩⟩
  · -- d = 5: 29 -> 23 -> 29
    exact .cons (dfits_one_one (y := 23) (by decide) (by decide) (by decide))
      (.cons (dfits_two_one (y := 29) (by decide) (by decide) (by decide)) (.nil 29))
  · apply stripFlat_check
    · intro c hc; simp at hc; tauto
    · intro i hi; simp only [List.length_cons, List.length_nil] at hi
      interval_cases i <;> exact ⟨by decide, by decide⟩
  · -- d = 13: 421 -> 319 -> 367 -> 421
    exact .cons (dfits_one_one (y := 319) (by decide) (by decide) (by decide))
      (.cons (dfits_two_one (y := 367) (by decide) (by decide) (by decide))
        (.cons (dfits_two_one (y := 421) (by decide) (by decide) (by decide)) (.nil 421)))
  · apply stripFlat_check
    · intro c hc; simp at hc; tauto
    · intro i hi; simp only [List.length_cons, List.length_nil] at hi
      interval_cases i <;> exact ⟨by decide, by decide⟩
  · -- d = 233: 2465 -> 1907 -> 2291 -> 2723 -> 3209 -> 2465
    exact .cons (dfits_one_one (y := 1907) (by decide) (by decide) (by decide))
      (.cons (dfits_two_one (y := 2291) (by decide) (by decide) (by decide))
        (.cons (dfits_two_one (y := 2723) (by decide) (by decide) (by decide))
          (.cons (dfits_two_one (y := 3209) (by decide) (by decide) (by decide))
            (.cons (dfits_one_one (y := 2465) (by decide) (by decide) (by decide)) (.nil 2465)))))
  · apply stripFlat_check
    · intro c hc; simp at hc; tauto
    · intro i hi; simp only [List.length_cons, List.length_nil] at hi
      interval_cases i <;> exact ⟨by decide, by decide⟩

/-! ### Pillar 3c — Honest open frontier theorem -/

/-- **Honest Open Frontier Theorem:**
Demarcates the EXACT boundary where valley-floor + two-log-window methods stop on the
flat-word corridor:
1. For ANY valley floor `X₀` and ANY positive-sign `StripFlat` word `w` with `1 ≤ b`
   satisfying `27 * cutDen w * X₀ ≤ 16 * b * 3^K`, the hypothetical base valley satisfies
   `X₀ * cutDen w < cutDen w + 6 * flatDefectWeight w` (so `x₀ > X₀` automatically!).
2. At `q_11 = (79,335, 125,743)` (`b = 32,927`), our sharp flat bound
   `2 * b / (3 * logGap) > 5.98 × 10^9 > 4,563,410,944`, so the kernel floor no longer
   rules out non-Sturmian flat words at `q_11`!
3. At `q_21 + q_22 = (72,057,431,991, 114,208,327,604)` (`b = 29,906,536,378`),
   `2 * b / (3 * logGap) > 3.61 × 10^{21} > 2^71`, so Bařina `2^71` no longer rules out
   non-Sturmian flat words at `q_21 + q_22`! -/
theorem flat_corridor_open_frontier :
    (∀ (X0 : ℕ) (w : List Circuit), StripFlat w → 1 ≤ countTwoOne w →
      3 ^ circuitOdds w < 2 ^ circuitSteps w →
      27 * cutDen w * X0 ≤ 16 * countTwoOne w * 3 ^ circuitOdds w →
      X0 * cutDen w < cutDen w + 6 * flatDefectWeight w) ∧
    ((4563410944 : ℝ) < (2 * (32927 : ℝ)) / (3 * logGap 125743 79335)) ∧
    (((2 ^ 71 : ℕ) : ℝ) < (2 * (29906536378 : ℝ)) / (3 * logGap 114208327604 72057431991)) := by
  obtain ⟨h2lo, h2hi, h3lo, h3hi⟩ := log23_enclosure_26
  have h10 : (0 : ℝ) < (10 : ℝ) ^ 26 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro X0 w hw h1b hlt hclose
    have hband := (strip_flat_defect_band hw).1 h1b
    have hDpos : 0 < cutDen w := by unfold cutDen; omega
    nlinarith
  · -- q_11 = (79335, 125743): 0 < logGap < 3.665e-6
    have hg_pos : 0 < logGap 125743 79335 := by
      unfold logGap
      norm_num only [Nat.cast_ofNat]
      have : (0 : ℝ) < 125743 * ((10 : ℝ) ^ 26 * Real.log 2) -
          79335 * ((10 : ℝ) ^ 26 * Real.log 3) := by linarith
      nlinarith
    have hg_ub : logGap 125743 79335 < (3665 : ℝ) / (10 : ℝ) ^ 9 := by
      unfold logGap
      norm_num only [Nat.cast_ofNat]
      have : 125743 * ((10 : ℝ) ^ 26 * Real.log 2) -
          79335 * ((10 : ℝ) ^ 26 * Real.log 3) < (3665 : ℝ) * (10 : ℝ) ^ 17 := by linarith
      have hpow : (10 : ℝ) ^ 26 = (10 : ℝ) ^ 17 * (10 : ℝ) ^ 9 := by norm_num
      nlinarith
    rw [lt_div_iff₀ (by positivity)]
    have : (4563410944 : ℝ) * (3 * ((3665 : ℝ) / (10 : ℝ) ^ 9)) < 2 * 32927 := by norm_num
    nlinarith
  · -- q_21 + q_22 = (72057431991, 114208327604): 0 < logGap < 5.515e-12
    have hg_pos : 0 < logGap 114208327604 72057431991 := by
      unfold logGap
      norm_num only [Nat.cast_ofNat]
      have : (0 : ℝ) < 114208327604 * ((10 : ℝ) ^ 26 * Real.log 2) -
          72057431991 * ((10 : ℝ) ^ 26 * Real.log 3) := by linarith
      nlinarith
    have hg_ub : logGap 114208327604 72057431991 < (5515 : ℝ) / (10 : ℝ) ^ 15 := by
      unfold logGap
      norm_num only [Nat.cast_ofNat]
      have : 114208327604 * ((10 : ℝ) ^ 26 * Real.log 2) -
          72057431991 * ((10 : ℝ) ^ 26 * Real.log 3) < (5515 : ℝ) * (10 : ℝ) ^ 11 := by linarith
      have hpow : (10 : ℝ) ^ 26 = (10 : ℝ) ^ 11 * (10 : ℝ) ^ 15 := by norm_num
      nlinarith
    rw [lt_div_iff₀ (by positivity)]
    have h271pos : (0 : ℝ) < ((2 ^ 71 : ℕ) : ℝ) := by positivity
    have hmul : ((2 ^ 71 : ℕ) : ℝ) * (3 * logGap 114208327604 72057431991) <
        ((2 ^ 71 : ℕ) : ℝ) * (3 * ((5515 : ℝ) / (10 : ℝ) ^ 15)) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hg_ub (by norm_num)) h271pos
    have hnum : (((2 ^ 71 : ℕ) : ℝ)) * (3 * ((5515 : ℝ) / (10 : ℝ) ^ 15)) < 2 * 29906536378 := by
      norm_num
    exact hmul.trans hnum

end Pillar3

/-! ## Axiom Audit — EVERY public theorem checked -/

#print axioms valley_floor_of_raw_hits
#print axioms valley_floor_unconditional
#print axioms circuitPath_append
#print axioms circuitPath_rotate
#print axioms circuitPath_split_append
#print axioms flat_signature_bijection
#print axioms flat_valid
#print axioms flat_append_iff
#print axioms flat_rotate
#print axioms countOneOne_append
#print axioms countTwoOne_append
#print axioms flat_step_one_one_mod
#print axioms flat_step_two_one_mod
#print axioms flat_cycle_valleys_mod_six
#print axioms flat_valley_mod_144_automaton
#print axioms flat_cycle_valley_ge_49
#print axioms defectZ_append
#print axioms flatDefectWeight_append
#print axioms flat_defect_pos_sum
#print axioms defectZ_cycle
#print axioms flat_cycle_weight_eq
#print axioms flat_nontrivial_counts
#print axioms strip_flat_defect_band
#print axioms strip_flat_valley_band
#print axioms flat_open_path_sub_one
#print axioms strip_flat_rotation_valley_band
#print axioms strip_flat_oscillation_bound
#print axioms cyclic_strip_flat_oscillation_le_three_halves
#print axioms flat_min_valley_sharp_bound
#print axioms flat_logGap_sharp_bound
#print axioms positive_sign_ratio_q8
#print axioms positive_sign_ratio_q22
#print axioms unconditional_min_odds_all_cycles
#print axioms flat_word_no_cycle_unconditional_le_79334
#print axioms wave14d_corridor_witnesses_excluded
#print axioms barina_min_odds_all_cycles
#print axioms flat_word_no_cycle_of_barina
#print axioms flat_word_no_cycle_at_2q21_plus_q22_of_barina
#print axioms flat_word_t13_window_bound
#print axioms odds_le_of_bounded_rise
#print axioms bounded_rise_no_cycle_unconditional
#print axioms bounded_rise_min_circuits_of_barina
#print axioms small_cycle_requires_large_rise
#print axioms cutDenZ_append
#print axioms standardFlatPair_props
#print axioms christoffel_exists_coprime
#print axioms christoffel_det_smooth
#print axioms christoffel_coprime_weight_cutDen
#print axioms christoffel_flat_rotation_no_cycle
#print axioms christoffel_flat_power_no_cycle
#print axioms three_n_plus_d_flat_word_cycle_witness
#print axioms flat_corridor_open_frontier

end Collatz.Wave15D

