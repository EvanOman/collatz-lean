import Collatz.Statement
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Wave 19D — Conway (1972) Universal Generalized-Collatz Simulation & Exact Frozen-`Collatz.iter` Stopping-Time / Mersenne-Glide Laws

This module delivers two completely orthogonal, 100% kernel-verified pillars using pure elementary
`ℕ` arithmetic and strictly targeted already-built imports (zero monolithic `import Mathlib`,
zero `sorry` / `admit` / `native_decide` / custom `axiom`, and zero warnings):

## Pillar 1 — Conway (1972) Universal Generalized-Collatz Simulation (`CounterMachine → FRACTRAN → GenCollatz`)
- **`standard_collatz_is_gen_collatz`:** The frozen Collatz map `Collatz.step` / `Collatz.iter` is an
  exact `GenCollatz` instance of modulus `P = 2` with `(a₀, b₀) = (1, 0)` and `(a₁, b₁) = (6, 2)`.
- **`fractran_is_generalized_collatz`:** Every FRACTRAN program `prog` (with positive denominators)
  is *identically equal* at every `n : ℕ` to a homogeneous (`b = 0`) Generalized Collatz Map of
  modulus `P = lcm_{r ∈ prog} r.den`.
- **`conway_tag_incomparability`:** The 4-prime state-tag family
  `tag S s = 5^(s+1) * 7^(S-s)` (`s < S`) and `cleanTag S = 5^(S+1)` is coprime to `2` and `3` and
  100% pairwise incomparable under divisibility.
- **`conway_counter_machine_to_fractran`:** Exact 1-to-1 lockstep simulation of every well-formed
  Minsky 2-counter machine `M` by `compileCM M` and `conwayCollatz M`, plus exact cleanup from any
  halted state `(s, a, b)` to the fixed point `1` in `a + b + 2` steps.
- **`conway_universal_collatz_reach_one`:** For every well-formed 2-counter machine `M` and every
  input `(a, b : ℕ)`:
  `cmHalts M a b ↔ ∃ k : ℕ, genCollatzIter (conwayCollatz M) k (enc M.length 0 a b) = 1`.
- **`conway_adder_reaches_one`, `conway_diverger_unbounded`, `conway_toggle_nontrivial_cycle`, &
  `conway_concrete_programs_and_behaviors`:** Concrete certified `GenCollatz` instances exhibiting
  all three orbit behaviors (reach-1, nontrivial periodic cycle, and strict monotonic divergence),
  demonstrating that any proof of `Collatz.Conjecture` must use structure specific to `P = 2`,
  `(a₀, b₀) = (1, 0)`, `(a₁, b₁) = (6, 2)` that fails for general `GenCollatz`.

## Pillar 2 — Exact Frozen-`Collatz.iter` Total-Stopping-Time Lower Bounds, Mersenne Glides & Unbounded Excursion Ratios
- **`collatz_iter_step_balance` & `total_stopping_time_exact_lower_bound`:** Along any frozen
  `Collatz.iter` trajectory, `3 ^ (oddSteps k n) * n ≤ 2 ^ (evenSteps k n) * Collatz.iter k n`
  (strictly `<` whenever `oddSteps k n > 0`), yielding `n ≤ 2 ^ k`,
  `3 ^ (oddSteps k n) * n ≤ 2 ^ (k - oddSteps k n)`, and `6 ^ (oddSteps k n) * n ≤ 2 ^ k`
  whenever `Collatz.iter k n = 1` (strictly `<` whenever `oddSteps k n > 0`).
- **`mersenne_congruence_glide` & `mersenne_exact_rise`:** For every `m ≥ 1` and `t : ℕ`,
  `n = t * 2^m + (2^m - 1)` satisfies `Collatz.iter (2 * j) n = 3^j * (t + 1) * 2^(m - j) - 1`
  for all `j ≤ m`, `Collatz.iter (2 * m) n = 3^m * (t + 1) - 1`, `oddSteps (2 * m) n = m`, and
  `n < Collatz.iter u n` for all `1 ≤ u ≤ 2 * m`.
- **`unbounded_collatz_glide_ratio`:** For every `C : ℕ`, there exist odd `n ≥ 1` and `k : ℕ`
  with `C * n < Collatz.iter k n`.
- **`unbounded_terras_stopping_time` & `mersenne_total_stopping_time_lower`:** Terras's stopping
  time is unbounded (`∀ B, ∃ odd n > 1, ∀ k ≤ 2 * B, n ≤ Collatz.iter k n`), and every
  `Collatz.iter k (2^m - 1) = 1` (`m ≥ 2`) satisfies `2 * m < k`, `3^m * (2^m - 1) < 2^(k - m)`,
  `6^m * (2^m - 1) < 2^k`, `7 * m ≤ 2 * k`, and (for `m ≥ 3`) `7 * m < 2 * k`.
-/

namespace Collatz.Wave19.ConwayFractranAndStoppingBounds

-- ============================================================================
-- PILLAR 1: Conway (1972) Universal Generalized-Collatz Simulation
-- ============================================================================

/-! ### Section 1.1: Minsky 2-Counter Machines -/

/-- Register identifier for a 2-counter machine (`false` = register `a`, `true` = register `b`). -/
abbrev Reg := Bool

/-- Instructions of a Minsky 2-counter machine. -/
inductive Instr where
  | inc (r : Reg) (next : ℕ)
  | decJump (r : Reg) (nextZero nextDec : ℕ)
  | halt
  deriving DecidableEq, Repr

/-- A Minsky 2-counter machine program is a list of instructions indexed by `0, ..., S - 1`. -/
abbrev CounterMachine := List Instr

/-- Configuration `(pc, a, b)` of a 2-counter machine. -/
structure CMState where
  pc : ℕ
  a : ℕ
  b : ℕ
  deriving DecidableEq, Repr

/-- Every jump target of an instruction lies strictly below `S`. -/
def InstrWellFormed (S : ℕ) : Instr → Prop
  | Instr.inc _ next => next < S
  | Instr.decJump _ nz nd => nz < S ∧ nd < S
  | Instr.halt => True

/-- A counter machine is well-formed if it is nonempty and every jump target is in bounds. -/
def CMWellFormed (M : CounterMachine) : Prop :=
  0 < M.length ∧ ∀ i ∈ M, InstrWellFormed M.length i

/-- Single-step transition semantics of a Minsky 2-counter machine. -/
def cmStep (M : CounterMachine) (st : CMState) : CMState :=
  match M[st.pc]? with
  | none => st
  | some Instr.halt => st
  | some (Instr.inc false next) => ⟨next, st.a + 1, st.b⟩
  | some (Instr.inc true next) => ⟨next, st.a, st.b + 1⟩
  | some (Instr.decJump false nz nd) =>
      match st.a with
      | 0 => ⟨nz, 0, st.b⟩
      | a' + 1 => ⟨nd, a', st.b⟩
  | some (Instr.decJump true nz nd) =>
      match st.b with
      | 0 => ⟨nz, st.a, 0⟩
      | b' + 1 => ⟨nd, st.a, b'⟩

/-- `k`-step execution of a Minsky 2-counter machine. -/
def cmRun (M : CounterMachine) : ℕ → CMState → CMState
  | 0, st => st
  | k + 1, st => cmRun M k (cmStep M st)

/-- Predicate asserting that `st` sits at a `halt` instruction in `M`. -/
def cmIsHalted (M : CounterMachine) (st : CMState) : Prop :=
  M[st.pc]? = some Instr.halt

instance instDecidableCmIsHalted (M : CounterMachine) (st : CMState) :
    Decidable (cmIsHalted M st) := by
  unfold cmIsHalted
  infer_instance

/-- Halting predicate: machine `M` starting at `(0, a, b)` eventually reaches a `halt` instruction. -/
def cmHalts (M : CounterMachine) (a b : ℕ) : Prop :=
  ∃ k : ℕ, cmIsHalted M (cmRun M k ⟨0, a, b⟩)

private lemma cmRun_add (M : CounterMachine) (k₁ k₂ : ℕ) (st : CMState) :
    cmRun M (k₁ + k₂) st = cmRun M k₂ (cmRun M k₁ st) := by
  induction k₁ generalizing st with
  | zero => simp [cmRun]
  | succ k₁ ih =>
      rw [Nat.succ_add, cmRun, cmRun]
      exact ih (cmStep M st)

private lemma cmRun_succ_right (M : CounterMachine) (k : ℕ) (st : CMState) :
    cmRun M (k + 1) st = cmStep M (cmRun M k st) := by
  rw [cmRun_add, cmRun, cmRun]

private lemma cmStep_pc_lt {M : CounterMachine} (hM : CMWellFormed M) {st : CMState}
    (hpc : st.pc < M.length) : (cmStep M st).pc < M.length := by
  have hget : M[st.pc]? = some M[st.pc] := List.getElem?_eq_getElem hpc
  have hmem : M[st.pc] ∈ M := List.getElem_mem hpc
  have hwf : InstrWellFormed M.length M[st.pc] := hM.2 _ hmem
  unfold cmStep
  rw [hget]
  cases hinst : M[st.pc] with
  | halt => simpa using hpc
  | inc r next =>
      rw [hinst] at hwf
      cases r <;> simpa [InstrWellFormed] using hwf
  | decJump r nz nd =>
      rw [hinst] at hwf
      cases r with
      | false =>
          cases ha : st.a with
          | zero => exact hwf.1
          | succ a' => exact hwf.2
      | true =>
          cases hb : st.b with
          | zero => exact hwf.1
          | succ b' => exact hwf.2

private lemma cmRun_pc_lt {M : CounterMachine} (hM : CMWellFormed M) (k : ℕ) {st : CMState}
    (hpc : st.pc < M.length) : (cmRun M k st).pc < M.length := by
  induction k generalizing st with
  | zero => exact hpc
  | succ k ih =>
      rw [cmRun]
      exact ih (cmStep_pc_lt hM hpc)

/-! ### Section 1.2: FRACTRAN Programs and Generalized Collatz Maps -/

/-- One FRACTRAN rule `(num, den)` with `0 < den`. -/
structure FractranRule where
  num : ℕ
  den : ℕ
  hden : 0 < den
  deriving DecidableEq

/-- A FRACTRAN program is a list of rules applied in priority order. -/
abbrev FractranProg := List FractranRule

/-- One step of a FRACTRAN program: apply the first rule whose denominator divides `n`, else fix `n`. -/
def fractranStep : FractranProg → ℕ → ℕ
  | [], n => n
  | r :: rs, n => if r.den ∣ n then r.num * (n / r.den) else fractranStep rs n

/-- `k`-fold iteration of a FRACTRAN program. -/
def fractranIter (prog : FractranProg) : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => fractranIter prog k (fractranStep prog n)

private lemma fractranIter_add (prog : FractranProg) (k₁ k₂ n : ℕ) :
    fractranIter prog (k₁ + k₂) n = fractranIter prog k₂ (fractranIter prog k₁ n) := by
  induction k₁ generalizing n with
  | zero => simp [fractranIter]
  | succ k₁ ih =>
      rw [Nat.succ_add, fractranIter, fractranIter]
      exact ih (fractranStep prog n)

private lemma fractranIter_succ_right (prog : FractranProg) (k n : ℕ) :
    fractranIter prog (k + 1) n = fractranStep prog (fractranIter prog k n) := by
  rw [fractranIter_add, fractranIter, fractranIter]

private lemma fractranStep_append_of_forall_not_dvd {p₁ p₂ : FractranProg} {n : ℕ}
    (h : ∀ r ∈ p₁, ¬ r.den ∣ n) :
    fractranStep (p₁ ++ p₂) n = fractranStep p₂ n := by
  induction p₁ with
  | nil => rfl
  | cons r rs ih =>
      have hr : ¬ r.den ∣ n := h r (by simp)
      have hrs : ∀ r' ∈ rs, ¬ r'.den ∣ n := fun r' hr' => h r' (by simp [hr'])
      simp [fractranStep, hr, ih hrs]

private lemma fractranStep_append_of_exists_dvd {p₁ p₂ : FractranProg} {n : ℕ}
    (h : ∃ r ∈ p₁, r.den ∣ n) :
    fractranStep (p₁ ++ p₂) n = fractranStep p₁ n := by
  induction p₁ with
  | nil => rcases h with ⟨_, hmem, _⟩; simp at hmem
  | cons r rs ih =>
      by_cases hdvd : r.den ∣ n
      · simp [fractranStep, hdvd]
      · simp only [List.cons_append, fractranStep, hdvd, ↓reduceIte]
        apply ih
        rcases h with ⟨r', hr', hd'⟩
        simp only [List.mem_cons] at hr'
        rcases hr' with rfl | hr'
        · exact (hdvd hd').elim
        · exact ⟨r', hr', hd'⟩

/-- A Generalized Collatz Map of modulus `P > 0`:
    `g n = (a (n % P) * n + b (n % P)) / P`, with exact divisibility `P ∣ a (n % P) * n + b (n % P)`. -/
structure GenCollatz where
  P : ℕ
  hP : 0 < P
  a : ℕ → ℕ
  b : ℕ → ℕ
  hdiv : ∀ n : ℕ, P ∣ a (n % P) * n + b (n % P)

/-- One step of a Generalized Collatz Map. -/
def genCollatzStep (g : GenCollatz) (n : ℕ) : ℕ :=
  (g.a (n % g.P) * n + g.b (n % g.P)) / g.P

/-- `k`-fold iteration of a Generalized Collatz Map. -/
def genCollatzIter (g : GenCollatz) : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => genCollatzIter g k (genCollatzStep g n)

private lemma genCollatzIter_add (g : GenCollatz) (k₁ k₂ n : ℕ) :
    genCollatzIter g (k₁ + k₂) n = genCollatzIter g k₂ (genCollatzIter g k₁ n) := by
  induction k₁ generalizing n with
  | zero => simp [genCollatzIter]
  | succ k₁ ih =>
      rw [Nat.succ_add, genCollatzIter, genCollatzIter]
      exact ih (genCollatzStep g n)

/-- The standard Collatz map as a `GenCollatz` instance of modulus `P = 2`. -/
def standardCollatz : GenCollatz where
  P := 2
  hP := by decide
  a := fun r => if r = 0 then 1 else 6
  b := fun r => if r = 0 then 0 else 2
  hdiv := fun n => by
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
    rcases hmod with h0 | h1
    · simp only [h0, ↓reduceIte, one_mul, add_zero]
      exact Nat.dvd_of_mod_eq_zero h0
    · simp only [h1, one_ne_zero, ↓reduceIte]
      exact ⟨3 * n + 1, by omega⟩

/-- The frozen Collatz map `Collatz.step` / `Collatz.iter` is identically equal to
    `standardCollatz` (`P = 2`, `(a₀, b₀) = (1, 0)`, `(a₁, b₁) = (6, 2)`). -/
theorem standard_collatz_is_gen_collatz :
    standardCollatz.P = 2 ∧
    standardCollatz.a 0 = 1 ∧ standardCollatz.b 0 = 0 ∧
    standardCollatz.a 1 = 6 ∧ standardCollatz.b 1 = 2 ∧
    (∀ n : ℕ, genCollatzStep standardCollatz n = Collatz.step n) ∧
    (∀ k n : ℕ, genCollatzIter standardCollatz k n = Collatz.iter k n) := by
  have hstep : ∀ n : ℕ, genCollatzStep standardCollatz n = Collatz.step n := by
    intro n
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
    rcases hmod with h0 | h1
    · simp [genCollatzStep, standardCollatz, Collatz.step, h0]
    · simp only [genCollatzStep, standardCollatz, Collatz.step, h1, one_ne_zero, ↓reduceIte]
      omega
  refine ⟨rfl, rfl, rfl, rfl, rfl, hstep, ?_⟩
  intro k
  induction k with
  | zero => intro n; rfl
  | succ k ih =>
      intro n
      rw [genCollatzIter, Collatz.iter, hstep]
      exact ih (Collatz.step n)

/-- Running least common multiple of rule denominators starting from `init`. -/
def lcmFold (init : ℕ) (prog : FractranProg) : ℕ :=
  prog.foldl (fun acc r => Nat.lcm acc r.den) init

/-- Modulus `P = lcm_{r ∈ prog} r.den` associated to a FRACTRAN program. -/
def progLcm (prog : FractranProg) : ℕ :=
  lcmFold 1 prog

private lemma lcmFold_pos {init : ℕ} (hinit : 0 < init) (prog : FractranProg) :
    0 < lcmFold init prog := by
  induction prog generalizing init with
  | nil => exact hinit
  | cons r rs ih =>
      exact ih (Nat.lcm_pos hinit r.hden)

private lemma dvd_lcmFold_init (init : ℕ) (prog : FractranProg) :
    init ∣ lcmFold init prog := by
  induction prog generalizing init with
  | nil => exact Nat.dvd_refl init
  | cons r rs ih =>
      exact Nat.dvd_trans (Nat.dvd_lcm_left init r.den) (ih (Nat.lcm init r.den))

private lemma dvd_lcmFold_of_mem (init : ℕ) {prog : FractranProg} {r : FractranRule}
    (hr : r ∈ prog) : r.den ∣ lcmFold init prog := by
  induction prog generalizing init with
  | nil => simp at hr
  | cons r₀ rs ih =>
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr'
      · exact Nat.dvd_trans (Nat.dvd_lcm_right init r.den) (dvd_lcmFold_init _ rs)
      · exact ih (Nat.lcm init r₀.den) hr'

private lemma progLcm_pos (prog : FractranProg) : 0 < progLcm prog :=
  lcmFold_pos (by decide) prog

private lemma dvd_progLcm_of_mem {prog : FractranProg} {r : FractranRule} (hr : r ∈ prog) :
    r.den ∣ progLcm prog :=
  dvd_lcmFold_of_mem 1 hr

/-- Residue multiplier `a (r)` for the homogeneous `GenCollatz` realization of `prog`. -/
def firstMatchingMul (P : ℕ) : FractranProg → ℕ → ℕ
  | [], _ => P
  | r :: rs, rem => if r.den ∣ rem then r.num * (P / r.den) else firstMatchingMul P rs rem

private lemma dvd_mod_iff_of_dvd {q P n : ℕ} (hqP : q ∣ P) : q ∣ n % P ↔ q ∣ n := by
  have hdiv := Nat.div_add_mod n P
  have hq_mul : q ∣ P * (n / P) := Nat.dvd_mul_right_of_dvd hqP (n / P)
  constructor
  · intro h
    rw [← hdiv]
    exact Nat.dvd_add hq_mul h
  · intro h
    have hsum : q ∣ P * (n / P) + n % P := by rwa [hdiv]
    exact (Nat.dvd_add_right hq_mul).mp hsum

private lemma firstMatchingMul_mul_eq {P : ℕ} (rs : FractranProg)
    (hdvd : ∀ r ∈ rs, r.den ∣ P) (n : ℕ) :
    firstMatchingMul P rs (n % P) * n = P * fractranStep rs n := by
  induction rs with
  | nil => simp [firstMatchingMul, fractranStep]
  | cons r rs' ih =>
      have hrP : r.den ∣ P := hdvd r (by simp)
      have hrsP : ∀ r' ∈ rs', r'.den ∣ P := fun r' hr' => hdvd r' (by simp [hr'])
      have hiff : r.den ∣ n % P ↔ r.den ∣ n := dvd_mod_iff_of_dvd hrP
      by_cases hqn : r.den ∣ n
      · have hqr : r.den ∣ n % P := hiff.mpr hqn
        simp only [firstMatchingMul, fractranStep, hqr, hqn, ↓reduceIte]
        have hPeq : r.den * (P / r.den) = P := Nat.mul_div_cancel' hrP
        have hneq : r.den * (n / r.den) = n := Nat.mul_div_cancel' hqn
        calc
          r.num * (P / r.den) * n
              = r.num * (P / r.den) * (r.den * (n / r.den)) := by rw [hneq]
          _ = (r.den * (P / r.den)) * (r.num * (n / r.den)) := by ring
          _ = P * (r.num * (n / r.den)) := by rw [hPeq]
      · have hqr : ¬ r.den ∣ n % P := fun h => hqn (hiff.mp h)
        simp only [firstMatchingMul, fractranStep, hqr, hqn, ↓reduceIte]
        exact ih hrsP

/-- Exact homogeneous (`b = 0`) Generalized Collatz Map compiled from any FRACTRAN program. -/
def ofFractran (prog : FractranProg) : GenCollatz where
  P := progLcm prog
  hP := progLcm_pos prog
  a := firstMatchingMul (progLcm prog) prog
  b := fun _ => 0
  hdiv := fun n => by
    simp only [add_zero]
    rw [firstMatchingMul_mul_eq prog (fun _ hr => dvd_progLcm_of_mem hr) n]
    exact Nat.dvd_mul_right (progLcm prog) (fractranStep prog n)

/-- **Every FRACTRAN program is an exact homogeneous Generalized Collatz Map.**
    For every `prog : FractranProg`, `ofFractran prog` has modulus `progLcm prog`, zero additive
    offsets `b = 0`, and agrees identically with `fractranStep prog` and `fractranIter prog` on
    every `n : ℕ`. -/
theorem fractran_is_generalized_collatz (prog : FractranProg) :
    (ofFractran prog).P = progLcm prog ∧
    (∀ r : ℕ, (ofFractran prog).b r = 0) ∧
    (∀ n : ℕ, genCollatzStep (ofFractran prog) n = fractranStep prog n) ∧
    (∀ k n : ℕ, genCollatzIter (ofFractran prog) k n = fractranIter prog k n) := by
  have hstep : ∀ n : ℕ, genCollatzStep (ofFractran prog) n = fractranStep prog n := by
    intro n
    unfold genCollatzStep ofFractran
    simp only [add_zero]
    rw [firstMatchingMul_mul_eq prog (fun _ hr => dvd_progLcm_of_mem hr) n]
    exact Nat.mul_div_right (fractranStep prog n) (progLcm_pos prog)
  refine ⟨rfl, fun _ => rfl, hstep, ?_⟩
  intro k
  induction k with
  | zero => intro n; rfl
  | succ k ih =>
      intro n
      rw [genCollatzIter, fractranIter, hstep]
      exact ih (fractranStep prog n)

/-! ### Section 1.3: 4-Prime Pairwise-Incomparable State Tags and Conway Compiler -/

/-- State tag `5^(s+1) * 7^(S-s)` for running control state `s < S`. -/
def tag (S s : ℕ) : ℕ :=
  5 ^ (s + 1) * 7 ^ (S - s)

/-- Dedicated cleanup tag `5^(S+1)` (divisible by `5^(S+1)`, not divisible by `7`). -/
def cleanTag (S : ℕ) : ℕ :=
  5 ^ (S + 1)

/-- 4-prime Gödel encoding of running state `(s, a, b)` for an `S`-state machine. -/
def enc (S s a b : ℕ) : ℕ :=
  2 ^ a * 3 ^ b * tag S s

/-- 4-prime Gödel encoding of cleanup state `(a, b)`. -/
def cleanEnc (S a b : ℕ) : ℕ :=
  2 ^ a * 3 ^ b * cleanTag S

private lemma tag_pos (S s : ℕ) : 0 < tag S s := by
  unfold tag
  positivity

private lemma cleanTag_pos (S : ℕ) : 0 < cleanTag S := by
  unfold cleanTag
  positivity

private lemma pow_dvd_pow_iff_le {p : ℕ} (hp : 1 < p) {i j : ℕ} : p ^ i ∣ p ^ j ↔ i ≤ j := by
  constructor
  · intro h
    by_contra hlt
    have hji : j < i := Nat.lt_of_not_ge hlt
    have hle : p ^ i ≤ p ^ j := Nat.le_of_dvd (Nat.pow_pos (by omega)) h
    have hstrict : p ^ j < p ^ i := Nat.pow_lt_pow_right hp hji
    omega
  · intro h
    exact Nat.pow_dvd_pow p h

private lemma coprime_pow_left_right {p q : ℕ} (h : Nat.Coprime p q) (a b : ℕ) :
    Nat.Coprime (p ^ a) (q ^ b) :=
  (h.pow_left a).pow_right b

private lemma coprime_2_5 : Nat.Coprime 2 5 := by decide
private lemma coprime_2_7 : Nat.Coprime 2 7 := by decide
private lemma coprime_3_5 : Nat.Coprime 3 5 := by decide
private lemma coprime_3_7 : Nat.Coprime 3 7 := by decide
private lemma coprime_5_7 : Nat.Coprime 5 7 := by decide
private lemma coprime_2_3 : Nat.Coprime 2 3 := by decide

private lemma coprime_two_tag (S s : ℕ) : Nat.Coprime 2 (tag S s) := by
  unfold tag
  exact (coprime_2_5.pow_right _).mul_right (coprime_2_7.pow_right _)

private lemma coprime_three_tag (S s : ℕ) : Nat.Coprime 3 (tag S s) := by
  unfold tag
  exact (coprime_3_5.pow_right _).mul_right (coprime_3_7.pow_right _)

private lemma coprime_two_cleanTag (S : ℕ) : Nat.Coprime 2 (cleanTag S) :=
  coprime_2_5.pow_right _

private lemma coprime_three_cleanTag (S : ℕ) : Nat.Coprime 3 (cleanTag S) :=
  coprime_3_5.pow_right _

private lemma coprime_twoPowThreePow_tag (S s a b : ℕ) :
    Nat.Coprime (2 ^ a * 3 ^ b) (tag S s) :=
  ((coprime_two_tag S s).pow_left a).mul_left ((coprime_three_tag S s).pow_left b)

private lemma coprime_twoPowThreePow_cleanTag (S a b : ℕ) :
    Nat.Coprime (2 ^ a * 3 ^ b) (cleanTag S) :=
  ((coprime_two_cleanTag S).pow_left a).mul_left ((coprime_three_cleanTag S).pow_left b)

/-- **4-prime tag pairwise divisibility incomparability:**
    `tag S s` (`s < S`) and `cleanTag S` are coprime to `2` and `3`, and no two distinct tags
    divide one another. -/
theorem conway_tag_incomparability (S : ℕ) :
    (∀ s < S, Nat.Coprime 2 (tag S s) ∧ Nat.Coprime 3 (tag S s)) ∧
    (Nat.Coprime 2 (cleanTag S) ∧ Nat.Coprime 3 (cleanTag S)) ∧
    (∀ s₁ < S, ∀ s₂ < S, tag S s₁ ∣ tag S s₂ ↔ s₁ = s₂) ∧
    (∀ s < S, ¬ tag S s ∣ cleanTag S ∧ ¬ cleanTag S ∣ tag S s) := by
  refine ⟨fun s _ => ⟨coprime_two_tag S s, coprime_three_tag S s⟩,
          ⟨coprime_two_cleanTag S, coprime_three_cleanTag S⟩, ?_, ?_⟩
  · intro s₁ hs₁ s₂ hs₂
    constructor
    · intro h
      unfold tag at h
      have h5 : 5 ^ (s₁ + 1) ∣ 5 ^ (s₂ + 1) * 7 ^ (S - s₂) :=
        Nat.dvd_trans (Nat.dvd_mul_right _ _) h
      have h5' : 5 ^ (s₁ + 1) ∣ 5 ^ (s₂ + 1) :=
        (coprime_pow_left_right coprime_5_7 _ _).dvd_of_dvd_mul_right h5
      have hle1 : s₁ + 1 ≤ s₂ + 1 := (pow_dvd_pow_iff_le (by decide)).mp h5'
      have h7 : 7 ^ (S - s₁) ∣ 5 ^ (s₂ + 1) * 7 ^ (S - s₂) :=
        Nat.dvd_trans (Nat.dvd_mul_left _ _) h
      have h7' : 7 ^ (S - s₁) ∣ 7 ^ (S - s₂) :=
        (coprime_pow_left_right coprime_5_7.symm _ _).dvd_of_dvd_mul_left h7
      have hle2 : S - s₁ ≤ S - s₂ := (pow_dvd_pow_iff_le (by decide)).mp h7'
      omega
    · intro h
      subst h
      exact Nat.dvd_refl _
  · intro s hs
    constructor
    · intro h
      unfold tag cleanTag at h
      have h7pow : 7 ^ (S - s) ∣ 5 ^ (S + 1) := Nat.dvd_trans (Nat.dvd_mul_left _ _) h
      have h7 : 7 ∣ 5 ^ (S + 1) := by
        have h1 : 7 ^ 1 ∣ 7 ^ (S - s) := Nat.pow_dvd_pow 7 (by omega)
        simpa using Nat.dvd_trans h1 h7pow
      have hcop : Nat.Coprime 7 (5 ^ (S + 1)) := coprime_5_7.symm.pow_right _
      have hgcd := Nat.dvd_gcd (Nat.dvd_refl 7) h7
      simp [hcop.gcd_eq_one] at hgcd
    · intro h
      unfold tag cleanTag at h
      have h5 : 5 ^ (S + 1) ∣ 5 ^ (s + 1) :=
        (coprime_pow_left_right coprime_5_7 _ _).dvd_of_dvd_mul_right h
      have hle : S + 1 ≤ s + 1 := (pow_dvd_pow_iff_le (by decide)).mp h5
      omega

private lemma tag_dvd_enc_iff {S s₁ s₂ a b : ℕ} (hs₁ : s₁ < S) (hs₂ : s₂ < S) :
    tag S s₁ ∣ enc S s₂ a b ↔ s₁ = s₂ := by
  unfold enc
  have hcop : Nat.Coprime (tag S s₁) (2 ^ a * 3 ^ b) :=
    (coprime_twoPowThreePow_tag S s₁ a b).symm
  constructor
  · intro h
    have htag : tag S s₁ ∣ tag S s₂ := hcop.dvd_of_dvd_mul_left h
    exact ((conway_tag_incomparability S).2.2.1 s₁ hs₁ s₂ hs₂).mp htag
  · intro h
    subst h
    exact Nat.dvd_mul_left _ _

private lemma two_dvd_enc_iff (S s a b : ℕ) : 2 ∣ enc S s a b ↔ 0 < a := by
  unfold enc
  constructor
  · intro h
    have h1 : 2 ∣ 2 ^ a * 3 ^ b := (coprime_two_tag S s).dvd_of_dvd_mul_right h
    have h2 : 2 ^ 1 ∣ 2 ^ a := by
      simpa using (coprime_2_3.pow_right b).dvd_of_dvd_mul_right h1
    have hle : 1 ≤ a := (pow_dvd_pow_iff_le (p := 2) (by decide)).mp h2
    omega
  · intro ha
    have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd h2a _) _

private lemma three_dvd_enc_iff (S s a b : ℕ) : 3 ∣ enc S s a b ↔ 0 < b := by
  unfold enc
  constructor
  · intro h
    have h1 : 3 ∣ 2 ^ a * 3 ^ b := (coprime_three_tag S s).dvd_of_dvd_mul_right h
    have h2 : 3 ^ 1 ∣ 3 ^ b := by
      simpa using (coprime_2_3.symm.pow_right a).dvd_of_dvd_mul_left h1
    have hle : 1 ≤ b := (pow_dvd_pow_iff_le (p := 3) (by decide)).mp h2
    omega
  · intro hb
    have h3b : 3 ∣ 3 ^ b := dvd_pow_self 3 (by omega)
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd h3b _) _

private lemma two_mul_tag_dvd_enc_iff {S s a b : ℕ} :
    2 * tag S s ∣ enc S s a b ↔ 0 < a := by
  constructor
  · intro h
    exact (two_dvd_enc_iff S s a b).mp (Nat.dvd_trans (Nat.dvd_mul_right 2 _) h)
  · intro ha
    have h2 : 2 ∣ enc S s a b := (two_dvd_enc_iff S s a b).mpr ha
    have ht : tag S s ∣ enc S s a b := Nat.dvd_mul_left _ _
    exact (coprime_two_tag S s).mul_dvd_of_dvd_of_dvd h2 ht

private lemma three_mul_tag_dvd_enc_iff {S s a b : ℕ} :
    3 * tag S s ∣ enc S s a b ↔ 0 < b := by
  constructor
  · intro h
    exact (three_dvd_enc_iff S s a b).mp (Nat.dvd_trans (Nat.dvd_mul_right 3 _) h)
  · intro hb
    have h3 : 3 ∣ enc S s a b := (three_dvd_enc_iff S s a b).mpr hb
    have ht : tag S s ∣ enc S s a b := Nat.dvd_mul_left _ _
    exact (coprime_three_tag S s).mul_dvd_of_dvd_of_dvd h3 ht

private lemma two_dvd_cleanEnc_iff (S a b : ℕ) : 2 ∣ cleanEnc S a b ↔ 0 < a := by
  unfold cleanEnc
  constructor
  · intro h
    have h1 : 2 ∣ 2 ^ a * 3 ^ b := (coprime_two_cleanTag S).dvd_of_dvd_mul_right h
    have h2 : 2 ^ 1 ∣ 2 ^ a := by
      simpa using (coprime_2_3.pow_right b).dvd_of_dvd_mul_right h1
    have hle : 1 ≤ a := (pow_dvd_pow_iff_le (p := 2) (by decide)).mp h2
    omega
  · intro ha
    have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd h2a _) _

private lemma three_dvd_cleanEnc_iff (S a b : ℕ) : 3 ∣ cleanEnc S a b ↔ 0 < b := by
  unfold cleanEnc
  constructor
  · intro h
    have h1 : 3 ∣ 2 ^ a * 3 ^ b := (coprime_three_cleanTag S).dvd_of_dvd_mul_right h
    have h2 : 3 ^ 1 ∣ 3 ^ b := by
      simpa using (coprime_2_3.symm.pow_right a).dvd_of_dvd_mul_left h1
    have hle : 1 ≤ b := (pow_dvd_pow_iff_le (p := 3) (by decide)).mp h2
    omega
  · intro hb
    have h3b : 3 ∣ 3 ^ b := dvd_pow_self 3 (by omega)
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd h3b _) _

private lemma two_mul_cleanTag_dvd_cleanEnc_iff (S a b : ℕ) :
    2 * cleanTag S ∣ cleanEnc S a b ↔ 0 < a := by
  constructor
  · intro h
    exact (two_dvd_cleanEnc_iff S a b).mp (Nat.dvd_trans (Nat.dvd_mul_right 2 _) h)
  · intro ha
    exact (coprime_two_cleanTag S).mul_dvd_of_dvd_of_dvd
      ((two_dvd_cleanEnc_iff S a b).mpr ha) (Nat.dvd_mul_left _ _)

private lemma three_mul_cleanTag_dvd_cleanEnc_iff (S a b : ℕ) :
    3 * cleanTag S ∣ cleanEnc S a b ↔ 0 < b := by
  constructor
  · intro h
    exact (three_dvd_cleanEnc_iff S a b).mp (Nat.dvd_trans (Nat.dvd_mul_right 3 _) h)
  · intro hb
    exact (coprime_three_cleanTag S).mul_dvd_of_dvd_of_dvd
      ((three_dvd_cleanEnc_iff S a b).mpr hb) (Nat.dvd_mul_left _ _)

private lemma not_seven_dvd_cleanEnc (S a b : ℕ) : ¬ 7 ∣ cleanEnc S a b := by
  unfold cleanEnc cleanTag
  intro h
  have hcop : Nat.Coprime 7 (2 ^ a * 3 ^ b * 5 ^ (S + 1)) :=
    (((coprime_2_7.symm.pow_right a).mul_right (coprime_3_7.symm.pow_right b)).mul_right
      (coprime_5_7.symm.pow_right (S + 1)))
  have hgcd := Nat.dvd_gcd (Nat.dvd_refl 7) h
  simp [hcop.gcd_eq_one] at hgcd

/-- Compile a single instruction at state `s` of an `S`-state machine into 1 or 2 FRACTRAN rules. -/
def compileInstr (S s : ℕ) : Instr → FractranProg
  | Instr.inc false next =>
      [⟨2 * tag S next, tag S s, tag_pos S s⟩]
  | Instr.inc true next =>
      [⟨3 * tag S next, tag S s, tag_pos S s⟩]
  | Instr.decJump false nz nd =>
      [⟨tag S nd, 2 * tag S s, Nat.mul_pos (by decide) (tag_pos S s)⟩,
       ⟨tag S nz, tag S s, tag_pos S s⟩]
  | Instr.decJump true nz nd =>
      [⟨tag S nd, 3 * tag S s, Nat.mul_pos (by decide) (tag_pos S s)⟩,
       ⟨tag S nz, tag S s, tag_pos S s⟩]
  | Instr.halt =>
      [⟨cleanTag S, tag S s, tag_pos S s⟩]

/-- Compile a slice of instructions starting at program counter `idx`. -/
def compileFrom (S : ℕ) : ℕ → List Instr → FractranProg
  | _, [] => []
  | idx, i :: rest => compileInstr S idx i ++ compileFrom S (idx + 1) rest

/-- The 3-rule cleanup gadget stripping all factors of `2` and `3` from `cleanEnc S a b` and
    reducing `cleanTag S` to the fixed point `1`. -/
def cleanupProg (S : ℕ) : FractranProg :=
  [⟨cleanTag S, 2 * cleanTag S, Nat.mul_pos (by decide) (cleanTag_pos S)⟩,
   ⟨cleanTag S, 3 * cleanTag S, Nat.mul_pos (by decide) (cleanTag_pos S)⟩,
   ⟨1, cleanTag S, cleanTag_pos S⟩]

/-- Conway 4-prime FRACTRAN program compiled from a 2-counter machine `M`. -/
def compileCM (M : CounterMachine) : FractranProg :=
  compileFrom M.length 0 M ++ cleanupProg M.length

/-- Conway homogeneous Generalized Collatz Map compiled from a 2-counter machine `M`. -/
def conwayCollatz (M : CounterMachine) : GenCollatz :=
  ofFractran (compileCM M)

private lemma tag_dvd_den_of_mem_compileInstr {S s : ℕ} {i : Instr} {r : FractranRule}
    (hr : r ∈ compileInstr S s i) : tag S s ∣ r.den := by
  cases i with
  | inc reg next =>
      cases reg <;> simp only [compileInstr, List.mem_singleton] at hr <;>
        subst hr <;> exact Nat.dvd_refl _
  | decJump reg nz nd =>
      cases reg <;> simp only [compileInstr, List.mem_cons, List.not_mem_nil, or_false] at hr <;>
        rcases hr with rfl | rfl
      · exact Nat.dvd_mul_left _ _
      · exact Nat.dvd_refl _
      · exact Nat.dvd_mul_left _ _
      · exact Nat.dvd_refl _
  | halt =>
      simp only [compileInstr, List.mem_singleton] at hr
      subst hr
      exact Nat.dvd_refl _

private lemma exists_dvd_compileInstr (S s a b : ℕ) (i : Instr) :
    ∃ r ∈ compileInstr S s i, r.den ∣ enc S s a b := by
  cases i with
  | inc reg next =>
      cases reg
      · exact ⟨⟨2 * tag S next, tag S s, tag_pos S s⟩, by simp [compileInstr],
               Nat.dvd_mul_left _ _⟩
      · exact ⟨⟨3 * tag S next, tag S s, tag_pos S s⟩, by simp [compileInstr],
               Nat.dvd_mul_left _ _⟩
  | decJump reg nz nd =>
      cases reg
      · exact ⟨⟨tag S nz, tag S s, tag_pos S s⟩, by simp [compileInstr],
               Nat.dvd_mul_left _ _⟩
      · exact ⟨⟨tag S nz, tag S s, tag_pos S s⟩, by simp [compileInstr],
               Nat.dvd_mul_left _ _⟩
  | halt =>
      exact ⟨⟨cleanTag S, tag S s, tag_pos S s⟩, by simp [compileInstr],
             Nat.dvd_mul_left _ _⟩

private lemma five_dvd_tag (S s : ℕ) : 5 ∣ tag S s := by
  unfold tag
  exact Nat.dvd_mul_right_of_dvd (dvd_pow_self 5 (by omega)) _

private lemma seven_dvd_tag {S s : ℕ} (hs : s < S) : 7 ∣ tag S s := by
  unfold tag
  exact Nat.dvd_mul_left_of_dvd (dvd_pow_self 7 (by omega)) _

private lemma five_dvd_cleanTag (S : ℕ) : 5 ∣ cleanTag S := by
  unfold cleanTag
  exact dvd_pow_self 5 (by omega)

private lemma seven_dvd_den_of_mem_compileFrom {S idx : ℕ} {L : List Instr}
    (hbound : idx + L.length ≤ S) {r : FractranRule} (hr : r ∈ compileFrom S idx L) :
    7 ∣ r.den := by
  induction L generalizing idx with
  | nil => simp [compileFrom] at hr
  | cons i rest ih =>
      simp only [compileFrom, List.mem_append] at hr
      simp only [List.length_cons] at hbound
      rcases hr with hr1 | hr2
      · exact Nat.dvd_trans (seven_dvd_tag (by omega)) (tag_dvd_den_of_mem_compileInstr hr1)
      · exact ih (by omega) hr2

private lemma five_dvd_den_of_mem_compileFrom {S idx : ℕ} {L : List Instr}
    {r : FractranRule} (hr : r ∈ compileFrom S idx L) : 5 ∣ r.den := by
  induction L generalizing idx with
  | nil => simp [compileFrom] at hr
  | cons i rest ih =>
      simp only [compileFrom, List.mem_append] at hr
      rcases hr with hr1 | hr2
      · exact Nat.dvd_trans (five_dvd_tag S idx) (tag_dvd_den_of_mem_compileInstr hr1)
      · exact ih hr2

private lemma five_dvd_den_of_mem_compileCM {M : CounterMachine} {r : FractranRule}
    (hr : r ∈ compileCM M) : 5 ∣ r.den := by
  simp only [compileCM, List.mem_append] at hr
  rcases hr with hr1 | hr2
  · exact five_dvd_den_of_mem_compileFrom hr1
  · simp only [cleanupProg, List.mem_cons, List.not_mem_nil, or_false] at hr2
    rcases hr2 with rfl | rfl | rfl
    · exact Nat.dvd_mul_left_of_dvd (five_dvd_cleanTag M.length) 2
    · exact Nat.dvd_mul_left_of_dvd (five_dvd_cleanTag M.length) 3
    · exact five_dvd_cleanTag M.length

private lemma fractranStep_compileFrom_enc {S idx s a b : ℕ} {L : List Instr}
    {tail : FractranProg} (hbound : idx + L.length ≤ S)
    (hle : idx ≤ s) (hlt : s < idx + L.length) {instr : Instr}
    (hget : L[s - idx]? = some instr) :
    fractranStep (compileFrom S idx L ++ tail) (enc S s a b) =
      fractranStep (compileInstr S s instr) (enc S s a b) := by
  induction L generalizing idx with
  | nil => simp at hlt; omega
  | cons i rest ih =>
      simp only [compileFrom, List.append_assoc]
      simp only [List.length_cons] at hbound hlt
      by_cases heq : s = idx
      · subst heq
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        exact fractranStep_append_of_exists_dvd (exists_dvd_compileInstr S s a b i)
      · have hidx_lt : idx < s := by omega
        have hnot : ∀ r ∈ compileInstr S idx i, ¬ r.den ∣ enc S s a b := by
          intro r hr hdvd
          have htag : tag S idx ∣ enc S s a b :=
            Nat.dvd_trans (tag_dvd_den_of_mem_compileInstr hr) hdvd
          have hEq : idx = s := (tag_dvd_enc_iff (by omega) (by omega)).mp htag
          omega
        rw [fractranStep_append_of_forall_not_dvd hnot]
        have hget' : rest[s - (idx + 1)]? = some instr := by
          have hsub : s - idx = (s - (idx + 1)) + 1 := by omega
          rw [hsub] at hget
          simpa using hget
        exact ih (by omega) (by omega) (by omega) hget'

private lemma fractranStep_compileCM_enc {M : CounterMachine} {s a b : ℕ}
    (hs : s < M.length) {instr : Instr} (hget : M[s]? = some instr) :
    fractranStep (compileCM M) (enc M.length s a b) =
      fractranStep (compileInstr M.length s instr) (enc M.length s a b) := by
  unfold compileCM
  exact fractranStep_compileFrom_enc (by omega) (Nat.zero_le s) (by omega) (by simpa using hget)

private lemma fractranStep_compileCM_cleanEnc (M : CounterMachine) (a b : ℕ) :
    fractranStep (compileCM M) (cleanEnc M.length a b) =
      fractranStep (cleanupProg M.length) (cleanEnc M.length a b) := by
  unfold compileCM
  apply fractranStep_append_of_forall_not_dvd
  intro r hr hdvd
  have h7 : 7 ∣ r.den := seven_dvd_den_of_mem_compileFrom (by omega) hr
  exact not_seven_dvd_cleanEnc M.length a b (Nat.dvd_trans h7 hdvd)

private lemma fractranStep_compileCM_one (M : CounterMachine) :
    fractranStep (compileCM M) 1 = 1 := by
  have hnot : ∀ r ∈ compileCM M, ¬ r.den ∣ 1 := by
    intro r hr hdvd
    have h5 : 5 ∣ 1 := Nat.dvd_trans (five_dvd_den_of_mem_compileCM hr) hdvd
    omega
  have h := fractranStep_append_of_forall_not_dvd (p₂ := []) hnot
  simpa [fractranStep] using h

private lemma fractranIter_compileCM_one (M : CounterMachine) (t : ℕ) :
    fractranIter (compileCM M) t 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [fractranIter, fractranStep_compileCM_one]
      exact ih

private lemma fractranStep_compileInstr_nonhalt {M : CounterMachine} {st : CMState}
    (hs : st.pc < M.length) (hnot : ¬ cmIsHalted M st) :
    fractranStep (compileCM M) (enc M.length st.pc st.a st.b) =
      enc M.length (cmStep M st).pc (cmStep M st).a (cmStep M st).b := by
  have hget : M[st.pc]? = some M[st.pc] := List.getElem?_eq_getElem hs
  rw [fractranStep_compileCM_enc hs hget]
  unfold cmStep
  rw [hget]
  have hts_pos : 0 < tag M.length st.pc := tag_pos M.length st.pc
  cases hinst : M[st.pc] with
  | halt =>
      exfalso
      apply hnot
      unfold cmIsHalted
      rw [hget, hinst]
  | inc reg next =>
      cases reg with
      | false =>
          have hdvd : tag M.length st.pc ∣ enc M.length st.pc st.a st.b := Nat.dvd_mul_left _ _
          simp only [compileInstr, fractranStep, hdvd, ↓reduceIte]
          unfold enc
          rw [Nat.mul_div_cancel _ hts_pos]
          ring
      | true =>
          have hdvd : tag M.length st.pc ∣ enc M.length st.pc st.a st.b := Nat.dvd_mul_left _ _
          simp only [compileInstr, fractranStep, hdvd, ↓reduceIte]
          unfold enc
          rw [Nat.mul_div_cancel _ hts_pos]
          ring
  | decJump reg nz nd =>
      cases reg with
      | false =>
          cases ha : st.a with
          | zero =>
              have hnot2 : ¬ 2 * tag M.length st.pc ∣ enc M.length st.pc 0 st.b := by
                rw [two_mul_tag_dvd_enc_iff]; omega
              have hdvd : tag M.length st.pc ∣ enc M.length st.pc 0 st.b := Nat.dvd_mul_left _ _
              simp only [compileInstr, fractranStep, hnot2, hdvd, ↓reduceIte]
              unfold enc
              rw [Nat.mul_div_cancel _ hts_pos]
              ring
          | succ a' =>
              have hdvd2 : 2 * tag M.length st.pc ∣ enc M.length st.pc (a' + 1) st.b := by
                rw [two_mul_tag_dvd_enc_iff]; omega
              simp only [compileInstr, fractranStep, hdvd2, ↓reduceIte]
              unfold enc
              have hrew : 2 ^ (a' + 1) * 3 ^ st.b * tag M.length st.pc =
                  (2 ^ a' * 3 ^ st.b) * (2 * tag M.length st.pc) := by ring
              rw [hrew, Nat.mul_div_cancel _ (Nat.mul_pos (by decide) hts_pos)]
              ring
      | true =>
          cases hb : st.b with
          | zero =>
              have hnot3 : ¬ 3 * tag M.length st.pc ∣ enc M.length st.pc st.a 0 := by
                rw [three_mul_tag_dvd_enc_iff]; omega
              have hdvd : tag M.length st.pc ∣ enc M.length st.pc st.a 0 := Nat.dvd_mul_left _ _
              simp only [compileInstr, fractranStep, hnot3, hdvd, ↓reduceIte]
              unfold enc
              rw [Nat.mul_div_cancel _ hts_pos]
              ring
          | succ b' =>
              have hdvd3 : 3 * tag M.length st.pc ∣ enc M.length st.pc st.a (b' + 1) := by
                rw [three_mul_tag_dvd_enc_iff]; omega
              simp only [compileInstr, fractranStep, hdvd3, ↓reduceIte]
              unfold enc
              have hrew : 2 ^ st.a * 3 ^ (b' + 1) * tag M.length st.pc =
                  (2 ^ st.a * 3 ^ b') * (3 * tag M.length st.pc) := by ring
              rw [hrew, Nat.mul_div_cancel _ (Nat.mul_pos (by decide) hts_pos)]
              ring

private lemma fractranStep_compileCM_halt {M : CounterMachine} {st : CMState}
    (hs : st.pc < M.length) (hhalt : cmIsHalted M st) :
    fractranStep (compileCM M) (enc M.length st.pc st.a st.b) =
      cleanEnc M.length st.a st.b := by
  rw [fractranStep_compileCM_enc hs hhalt]
  have hdvd : tag M.length st.pc ∣ enc M.length st.pc st.a st.b := Nat.dvd_mul_left _ _
  simp only [compileInstr, fractranStep, hdvd, ↓reduceIte]
  unfold enc cleanEnc
  rw [Nat.mul_div_cancel _ (tag_pos M.length st.pc)]
  ring

private lemma fractranStep_cleanup_a (M : CounterMachine) (a b : ℕ) :
    fractranStep (compileCM M) (cleanEnc M.length (a + 1) b) = cleanEnc M.length a b := by
  rw [fractranStep_compileCM_cleanEnc]
  have hdvd : 2 * cleanTag M.length ∣ cleanEnc M.length (a + 1) b := by
    rw [two_mul_cleanTag_dvd_cleanEnc_iff]; omega
  simp only [cleanupProg, fractranStep, hdvd, ↓reduceIte]
  unfold cleanEnc
  have hrew : 2 ^ (a + 1) * 3 ^ b * cleanTag M.length =
      (2 ^ a * 3 ^ b) * (2 * cleanTag M.length) := by ring
  rw [hrew, Nat.mul_div_cancel _ (Nat.mul_pos (by decide) (cleanTag_pos M.length))]
  ring

private lemma fractranStep_cleanup_b (M : CounterMachine) (b : ℕ) :
    fractranStep (compileCM M) (cleanEnc M.length 0 (b + 1)) = cleanEnc M.length 0 b := by
  rw [fractranStep_compileCM_cleanEnc]
  have hnot2 : ¬ 2 * cleanTag M.length ∣ cleanEnc M.length 0 (b + 1) := by
    rw [two_mul_cleanTag_dvd_cleanEnc_iff]; omega
  have hdvd3 : 3 * cleanTag M.length ∣ cleanEnc M.length 0 (b + 1) := by
    rw [three_mul_cleanTag_dvd_cleanEnc_iff]; omega
  simp only [cleanupProg, fractranStep, hnot2, hdvd3, ↓reduceIte]
  unfold cleanEnc
  have hrew : 2 ^ 0 * 3 ^ (b + 1) * cleanTag M.length =
      (2 ^ 0 * 3 ^ b) * (3 * cleanTag M.length) := by ring
  rw [hrew, Nat.mul_div_cancel _ (Nat.mul_pos (by decide) (cleanTag_pos M.length))]
  ring

private lemma fractranStep_cleanup_zero (M : CounterMachine) :
    fractranStep (compileCM M) (cleanEnc M.length 0 0) = 1 := by
  rw [fractranStep_compileCM_cleanEnc]
  have hnot2 : ¬ 2 * cleanTag M.length ∣ cleanEnc M.length 0 0 := by
    rw [two_mul_cleanTag_dvd_cleanEnc_iff]; omega
  have hnot3 : ¬ 3 * cleanTag M.length ∣ cleanEnc M.length 0 0 := by
    rw [three_mul_cleanTag_dvd_cleanEnc_iff]; omega
  have hdvd : cleanTag M.length ∣ cleanEnc M.length 0 0 := Nat.dvd_mul_left _ _
  simp only [cleanupProg, fractranStep, hnot2, hnot3, hdvd, ↓reduceIte]
  unfold cleanEnc
  simp only [pow_zero, one_mul]
  rw [Nat.div_self (cleanTag_pos M.length)]

private lemma fractranIter_cleanup_a (M : CounterMachine) (a b : ℕ) :
    fractranIter (compileCM M) a (cleanEnc M.length a b) = cleanEnc M.length 0 b := by
  induction a with
  | zero => rfl
  | succ a ih =>
      rw [fractranIter, fractranStep_cleanup_a]
      exact ih

private lemma fractranIter_cleanup_b (M : CounterMachine) (b : ℕ) :
    fractranIter (compileCM M) b (cleanEnc M.length 0 b) = cleanEnc M.length 0 0 := by
  induction b with
  | zero => rfl
  | succ b ih =>
      rw [fractranIter, fractranStep_cleanup_b]
      exact ih

private lemma fractranIter_cleanup_reaches_one (M : CounterMachine) (a b : ℕ) :
    fractranIter (compileCM M) (a + b + 1) (cleanEnc M.length a b) = 1 := by
  rw [fractranIter_add, fractranIter_add, fractranIter_cleanup_a, fractranIter_cleanup_b,
      fractranIter, fractranStep_cleanup_zero, fractranIter]

private lemma fractranIter_lockstep_aux {M : CounterMachine} (hM : CMWellFormed M)
    {st : CMState} (hpc : st.pc < M.length) (k : ℕ)
    (hrun : ∀ j < k, ¬ cmIsHalted M (cmRun M j st)) :
    ∀ j ≤ k,
      fractranIter (compileCM M) j (enc M.length st.pc st.a st.b) =
        enc M.length (cmRun M j st).pc (cmRun M j st).a (cmRun M j st).b := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [fractranIter_succ_right, cmRun_succ_right]
      rw [ih (by omega)]
      exact fractranStep_compileInstr_nonhalt (cmRun_pc_lt hM j hpc) (hrun j (by omega))

/-- **Conway (1972) 4-Prime Lockstep Simulation (`CounterMachine → FRACTRAN → GenCollatz`):**
    For every well-formed 2-counter machine `M`:
    1. Every non-halted step is simulated 1-to-1 by `compileCM M` and `conwayCollatz M`.
    2. Along any non-halted prefix of length `k`, `fractranIter` and `genCollatzIter` track `cmRun`
       step-for-step.
    3. From any halted state `(pc, a, b)`, one step enters `cleanEnc M.length a b`, `a + b + 1`
       cleanup steps reach `1`, hence `a + b + 2` steps reach `1`, and `1` is a fixed point. -/
theorem conway_counter_machine_to_fractran {M : CounterMachine} (hM : CMWellFormed M) :
    (∀ st : CMState, st.pc < M.length → ¬ cmIsHalted M st →
      fractranStep (compileCM M) (enc M.length st.pc st.a st.b) =
        enc M.length (cmStep M st).pc (cmStep M st).a (cmStep M st).b ∧
      genCollatzStep (conwayCollatz M) (enc M.length st.pc st.a st.b) =
        enc M.length (cmStep M st).pc (cmStep M st).a (cmStep M st).b) ∧
    (∀ a b k : ℕ, (∀ j < k, ¬ cmIsHalted M (cmRun M j ⟨0, a, b⟩)) →
      ∀ j ≤ k,
        fractranIter (compileCM M) j (enc M.length 0 a b) =
          enc M.length (cmRun M j ⟨0, a, b⟩).pc (cmRun M j ⟨0, a, b⟩).a (cmRun M j ⟨0, a, b⟩).b ∧
        genCollatzIter (conwayCollatz M) j (enc M.length 0 a b) =
          enc M.length (cmRun M j ⟨0, a, b⟩).pc (cmRun M j ⟨0, a, b⟩).a (cmRun M j ⟨0, a, b⟩).b) ∧
    (∀ st : CMState, st.pc < M.length → cmIsHalted M st →
      fractranStep (compileCM M) (enc M.length st.pc st.a st.b) = cleanEnc M.length st.a st.b ∧
      fractranIter (compileCM M) (st.a + st.b + 1) (cleanEnc M.length st.a st.b) = 1 ∧
      fractranIter (compileCM M) (st.a + st.b + 2) (enc M.length st.pc st.a st.b) = 1 ∧
      genCollatzIter (conwayCollatz M) (st.a + st.b + 2) (enc M.length st.pc st.a st.b) = 1) ∧
    (∀ t : ℕ, fractranIter (compileCM M) t 1 = 1 ∧ genCollatzIter (conwayCollatz M) t 1 = 1) := by
  have hfg := fractran_is_generalized_collatz (compileCM M)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro st hpc hnot
    have h1 := fractranStep_compileInstr_nonhalt hpc hnot
    exact ⟨h1, by rw [conwayCollatz, hfg.2.2.1, h1]⟩
  · intro a b k hrun j hj
    have h1 := fractranIter_lockstep_aux hM hM.1 k hrun j hj
    exact ⟨h1, by rw [conwayCollatz, hfg.2.2.2, h1]⟩
  · intro st hpc hhalt
    have h1 := fractranStep_compileCM_halt hpc hhalt
    have h2 := fractranIter_cleanup_reaches_one M st.a st.b
    have h3 : fractranIter (compileCM M) (st.a + st.b + 2) (enc M.length st.pc st.a st.b) = 1 := by
      have hrew : st.a + st.b + 2 = 1 + (st.a + st.b + 1) := by omega
      have h1' : fractranIter (compileCM M) 1 (enc M.length st.pc st.a st.b) =
          cleanEnc M.length st.a st.b := by
        simpa [fractranIter] using h1
      rw [hrew, fractranIter_add, h1', h2]
    exact ⟨h1, h2, h3, by rw [conwayCollatz, hfg.2.2.2, h3]⟩
  · intro t
    have h1 := fractranIter_compileCM_one M t
    exact ⟨h1, by rw [conwayCollatz, hfg.2.2.2, h1]⟩

private lemma exists_min_of_exists {P : ℕ → Prop} [DecidablePred P] (h : ∃ k, P k) :
    ∃ k, P k ∧ ∀ j < k, ¬ P j := by
  rcases h with ⟨k, hk⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
      by_cases hprev : ∃ j < k, P j
      · rcases hprev with ⟨j, hjk, hj⟩
        exact ih j hjk hj
      · refine ⟨k, hk, fun j hjk hj => hprev ⟨j, hjk, hj⟩⟩

private lemma enc_ne_one (S s a b : ℕ) : enc S s a b ≠ 1 := by
  intro h
  have h5 : 5 ∣ enc S s a b := Nat.dvd_mul_left_of_dvd (five_dvd_tag S s) _
  rw [h] at h5
  omega

/-- **Conway (1972) Universal Generalized-Collatz Halting-to-Reach-1 Theorem:**
    For EVERY well-formed Minsky 2-counter machine `M` and EVERY input `(a, b : ℕ)`,
    `M` halts on `(a, b)` if and only if the homogeneous Generalized Collatz Map `conwayCollatz M`
    (equivalently the FRACTRAN program `compileCM M`) reaches `1` from `enc M.length 0 a b`. -/
theorem conway_universal_collatz_reach_one {M : CounterMachine} (hM : CMWellFormed M)
    (a b : ℕ) :
    (cmHalts M a b ↔ ∃ k : ℕ, genCollatzIter (conwayCollatz M) k (enc M.length 0 a b) = 1) ∧
    (cmHalts M a b ↔ ∃ k : ℕ, fractranIter (compileCM M) k (enc M.length 0 a b) = 1) := by
  have hfg := (fractran_is_generalized_collatz (compileCM M)).2.2.2
  have hcore : cmHalts M a b ↔
      ∃ k : ℕ, fractranIter (compileCM M) k (enc M.length 0 a b) = 1 := by
    constructor
    · intro hhalt
      rcases exists_min_of_exists hhalt with ⟨k, hk, hmin⟩
      have hsim := (conway_counter_machine_to_fractran hM).2.1 a b k hmin k (le_refl k)
      set st := cmRun M k ⟨0, a, b⟩
      have hpc : st.pc < M.length := cmRun_pc_lt hM k hM.1
      have hclean := (conway_counter_machine_to_fractran hM).2.2.1 st hpc hk
      refine ⟨k + (st.a + st.b + 2), ?_⟩
      rw [fractranIter_add, hsim.1, hclean.2.2.1]
    · intro hreach
      by_contra hnot
      have hnever : ∀ j : ℕ, ¬ cmIsHalted M (cmRun M j ⟨0, a, b⟩) :=
        fun j hj => hnot ⟨j, hj⟩
      rcases hreach with ⟨k, hk⟩
      have hsim := (conway_counter_machine_to_fractran hM).2.1 a b k (fun j _ => hnever j) k
        (le_refl k)
      rw [hsim.1] at hk
      exact enc_ne_one M.length _ _ _ hk
  refine ⟨?_, hcore⟩
  constructor
  · intro h
    rcases hcore.mp h with ⟨k, hk⟩
    exact ⟨k, by rw [conwayCollatz, hfg, hk]⟩
  · intro h
    rcases h with ⟨k, hk⟩
    rw [conwayCollatz, hfg] at hk
    exact hcore.mpr ⟨k, hk⟩

/-! ### Section 1.4: Concrete Certified `GenCollatz` Programs & Orbit Trichotomy -/

/-- Concrete 3-state adder machine: `(0, a, b) ↦ (2, 0, a + b)` and halts. -/
def addMachine : CounterMachine :=
  [Instr.decJump false 2 1, Instr.inc true 0, Instr.halt]

private lemma addMachine_wf : CMWellFormed addMachine := by
  refine ⟨by decide, ?_⟩
  intro i hi
  simp only [addMachine, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl <;> simp [InstrWellFormed, addMachine]

private lemma addMachine_loop (a b : ℕ) :
    cmRun addMachine (2 * a) ⟨0, a, b⟩ = ⟨0, 0, a + b⟩ ∧
    ∀ j < 2 * a, ¬ cmIsHalted addMachine (cmRun addMachine j ⟨0, a, b⟩) := by
  induction a generalizing b with
  | zero =>
      exact ⟨by simp [cmRun], fun j hj => by omega⟩
  | succ a ih =>
      have hstep0 : cmStep addMachine ⟨0, a + 1, b⟩ = ⟨1, a, b⟩ := rfl
      have hstep1 : cmStep addMachine ⟨1, a, b⟩ = ⟨0, a, b + 1⟩ := rfl
      have h2 : cmRun addMachine 2 ⟨0, a + 1, b⟩ = ⟨0, a, b + 1⟩ := by
        simp [cmRun, hstep0, hstep1]
      rcases ih (b + 1) with ⟨hrun, hnh⟩
      constructor
      · have hrew : 2 * (a + 1) = 2 + 2 * a := by omega
        rw [hrew, cmRun_add, h2, hrun]
        congr 1
        omega
      · intro j hj
        match j with
        | 0 => simp [cmRun, cmIsHalted, addMachine]
        | 1 =>
            rw [cmRun, hstep0, cmRun]
            simp [cmIsHalted, addMachine]
        | j' + 2 =>
            have hrew : j' + 2 = 2 + j' := by omega
            rw [hrew, cmRun_add, h2]
            exact hnh j' (by omega)

/-- **Certified Halting / Reach-1 `GenCollatz` Machine (`addMachine`):**
    Computes `(a, b) ↦ (0, a + b)` and halts in `2*a + 1` steps, and its compiled homogeneous
    `GenCollatz` map reaches `1` from `enc 3 0 a b` in exactly `3*a + b + 3` steps for all `a, b`. -/
theorem conway_adder_reaches_one :
    CMWellFormed addMachine ∧
    (∀ a b : ℕ, cmRun addMachine (2 * a + 1) ⟨0, a, b⟩ = ⟨2, 0, a + b⟩) ∧
    (∀ a b : ℕ, cmHalts addMachine a b) ∧
    (∀ a b : ℕ, genCollatzIter (conwayCollatz addMachine) (3 * a + b + 3) (enc 3 0 a b) = 1) := by
  have hrun1 : ∀ a b : ℕ, cmRun addMachine (2 * a + 1) ⟨0, a, b⟩ = ⟨2, 0, a + b⟩ := by
    intro a b
    rw [cmRun_succ_right, (addMachine_loop a b).1]
    rfl
  have hhalts : ∀ a b : ℕ, cmHalts addMachine a b := by
    intro a b
    refine ⟨2 * a + 1, ?_⟩
    rw [hrun1 a b]
    rfl
  have hreach : ∀ a b : ℕ,
      genCollatzIter (conwayCollatz addMachine) (3 * a + b + 3) (enc 3 0 a b) = 1 := by
    intro a b
    have hnh : ∀ j < 2 * a + 1, ¬ cmIsHalted addMachine (cmRun addMachine j ⟨0, a, b⟩) := by
      intro j hj
      by_cases hlt : j < 2 * a
      · exact (addMachine_loop a b).2 j hlt
      · have heq : j = 2 * a := by omega
        subst heq
        rw [(addMachine_loop a b).1]
        simp [cmIsHalted, addMachine]
    have hsim := (conway_counter_machine_to_fractran addMachine_wf).2.1 a b (2 * a + 1) hnh
      (2 * a + 1) (le_refl _)
    have hst : cmRun addMachine (2 * a + 1) ⟨0, a, b⟩ = ⟨2, 0, a + b⟩ := hrun1 a b
    have hclean := (conway_counter_machine_to_fractran addMachine_wf).2.2.1
      ⟨2, 0, a + b⟩ (by simp [addMachine]) (by rfl)
    have hrew : 3 * a + b + 3 = (2 * a + 1) + (0 + (a + b) + 2) := by omega
    rw [hrew, genCollatzIter_add]
    have hsim' : genCollatzIter (conwayCollatz addMachine) (2 * a + 1) (enc 3 0 a b) =
        enc 3 2 0 (a + b) := by
      have h2 := hsim.2
      rw [hst] at h2
      simpa [addMachine] using h2
    rw [hsim']
    simpa [addMachine] using hclean.2.2.2
  exact ⟨addMachine_wf, hrun1, hhalts, hreach⟩

/-- Concrete 1-state diverging machine: increments register `a` forever (`inc false 0`). -/
def divergeMachine : CounterMachine :=
  [Instr.inc false 0]

private lemma divergeMachine_wf : CMWellFormed divergeMachine := by
  refine ⟨by decide, ?_⟩
  intro i hi
  simp only [divergeMachine, List.mem_singleton] at hi
  subst hi
  simp [InstrWellFormed, divergeMachine]

private lemma divergeMachine_run (a b k : ℕ) :
    cmRun divergeMachine k ⟨0, a, b⟩ = ⟨0, a + k, b⟩ := by
  induction k generalizing a with
  | zero => simp [cmRun]
  | succ k ih =>
      have hstep : cmStep divergeMachine ⟨0, a, b⟩ = ⟨0, a + 1, b⟩ := rfl
      rw [cmRun, hstep, ih (a + 1)]
      congr 1
      omega

/-- **Certified Diverging `GenCollatz` Machine (`divergeMachine`):**
    Never halts; its compiled homogeneous `GenCollatz` map grows strictly monotonically as
    `2 ^ k * enc 1 0 a b → ∞` and never reaches `1`. -/
theorem conway_diverger_unbounded :
    CMWellFormed divergeMachine ∧
    (∀ a b : ℕ, ¬ cmHalts divergeMachine a b) ∧
    (∀ a b k : ℕ,
      genCollatzIter (conwayCollatz divergeMachine) k (enc 1 0 a b) = 2 ^ k * enc 1 0 a b) ∧
    (∀ a b k : ℕ,
      genCollatzIter (conwayCollatz divergeMachine) k (enc 1 0 a b) <
      genCollatzIter (conwayCollatz divergeMachine) (k + 1) (enc 1 0 a b)) ∧
    (∀ a b B : ℕ, ∃ k : ℕ,
      B < genCollatzIter (conwayCollatz divergeMachine) k (enc 1 0 a b)) ∧
    (∀ a b k : ℕ, genCollatzIter (conwayCollatz divergeMachine) k (enc 1 0 a b) ≠ 1) := by
  have hnh : ∀ a b j : ℕ, ¬ cmIsHalted divergeMachine (cmRun divergeMachine j ⟨0, a, b⟩) := by
    intro a b j
    rw [divergeMachine_run]
    simp [cmIsHalted, divergeMachine]
  have hnot : ∀ a b : ℕ, ¬ cmHalts divergeMachine a b := by
    intro a b ⟨j, hj⟩
    exact hnh a b j hj
  have hval : ∀ a b k : ℕ,
      genCollatzIter (conwayCollatz divergeMachine) k (enc 1 0 a b) = 2 ^ k * enc 1 0 a b := by
    intro a b k
    have hsim := (conway_counter_machine_to_fractran divergeMachine_wf).2.1 a b k
      (fun j _ => hnh a b j) k (le_refl k)
    have h1 : genCollatzIter (conwayCollatz divergeMachine) k (enc 1 0 a b) =
        enc 1 0 (a + k) b := by
      have h2 := hsim.2
      rw [divergeMachine_run] at h2
      simpa [divergeMachine] using h2
    rw [h1]
    unfold enc
    rw [pow_add]
    ring
  have henc_pos : ∀ a b : ℕ, 0 < enc 1 0 a b := by
    intro a b
    unfold enc tag
    positivity
  have hstrict : ∀ a b k : ℕ,
      genCollatzIter (conwayCollatz divergeMachine) k (enc 1 0 a b) <
      genCollatzIter (conwayCollatz divergeMachine) (k + 1) (enc 1 0 a b) := by
    intro a b k
    rw [hval, hval]
    have hpos : 0 < 2 ^ k * enc 1 0 a b := Nat.mul_pos (Nat.pow_pos (by decide)) (henc_pos a b)
    have h2 : 2 ^ (k + 1) * enc 1 0 a b = 2 * (2 ^ k * enc 1 0 a b) := by ring
    omega
  have hunb : ∀ a b B : ℕ, ∃ k : ℕ,
      B < genCollatzIter (conwayCollatz divergeMachine) k (enc 1 0 a b) := by
    intro a b B
    refine ⟨B + 1, ?_⟩
    rw [hval]
    have hpow : B + 1 ≤ 2 ^ (B + 1) := by
      have hlt : ∀ n : ℕ, n < 2 ^ n := by
        intro n
        induction n with
        | zero => decide
        | succ n ih =>
            have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
            omega
      exact Nat.le_of_lt (hlt (B + 1))
    have hge1 : 1 ≤ enc 1 0 a b := henc_pos a b
    have hmul : 2 ^ (B + 1) ≤ 2 ^ (B + 1) * enc 1 0 a b := Nat.le_mul_of_pos_right _ hge1
    omega
  have hne1 : ∀ a b k : ℕ,
      genCollatzIter (conwayCollatz divergeMachine) k (enc 1 0 a b) ≠ 1 := by
    intro a b k hk
    have hcontra := (conway_universal_collatz_reach_one divergeMachine_wf a b).1.mpr
      ⟨k, by simpa [divergeMachine] using hk⟩
    exact hnot a b hcontra
  exact ⟨divergeMachine_wf, hnot, hval, hstrict, hunb, hne1⟩

/-- Concrete 2-state toggle machine: alternates `0 ↔ 1` forever on `(0, 0)`. -/
def toggleMachine : CounterMachine :=
  [Instr.decJump false 1 1, Instr.decJump false 0 0]

private lemma toggleMachine_wf : CMWellFormed toggleMachine := by
  refine ⟨by decide, ?_⟩
  intro i hi
  simp only [toggleMachine, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;> simp [InstrWellFormed, toggleMachine]

private lemma toggleMachine_run (k : ℕ) :
    cmRun toggleMachine k ⟨0, 0, 0⟩ = ⟨k % 2, 0, 0⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [cmRun_succ_right, ih]
      have hmod : k % 2 = 0 ∨ k % 2 = 1 := Nat.mod_two_eq_zero_or_one k
      rcases hmod with h0 | h1
      · rw [h0]
        have hsucc : (k + 1) % 2 = 1 := by omega
        rw [hsucc]
        rfl
      · rw [h1]
        have hsucc : (k + 1) % 2 = 0 := by omega
        rw [hsucc]
        rfl

/-- **Certified Nontrivial Periodic-Orbit `GenCollatz` Machine (`toggleMachine`):**
    On input `(0, 0)`, its compiled homogeneous `GenCollatz` map cycles between the two distinct
    values `enc 2 0 0 0 = 245` and `enc 2 1 0 0 = 175` forever and never reaches `1`. -/
theorem conway_toggle_nontrivial_cycle :
    CMWellFormed toggleMachine ∧
    ¬ cmHalts toggleMachine 0 0 ∧
    enc 2 0 0 0 = 245 ∧
    enc 2 1 0 0 = 175 ∧
    genCollatzStep (conwayCollatz toggleMachine) (enc 2 0 0 0) = enc 2 1 0 0 ∧
    genCollatzStep (conwayCollatz toggleMachine) (enc 2 1 0 0) = enc 2 0 0 0 ∧
    enc 2 0 0 0 ≠ enc 2 1 0 0 ∧
    (∀ k : ℕ, genCollatzIter (conwayCollatz toggleMachine) (2 * k) (enc 2 0 0 0) = enc 2 0 0 0) ∧
    (∀ k : ℕ, genCollatzIter (conwayCollatz toggleMachine) k (enc 2 0 0 0) ≠ 1) := by
  have hnh : ∀ j : ℕ, ¬ cmIsHalted toggleMachine (cmRun toggleMachine j ⟨0, 0, 0⟩) := by
    intro j
    rw [toggleMachine_run]
    have hmod : j % 2 = 0 ∨ j % 2 = 1 := Nat.mod_two_eq_zero_or_one j
    rcases hmod with h0 | h1
    · simp [cmIsHalted, toggleMachine, h0]
    · simp [cmIsHalted, toggleMachine, h1]
  have hnot : ¬ cmHalts toggleMachine 0 0 := fun ⟨j, hj⟩ => hnh j hj
  have hs0 : genCollatzStep (conwayCollatz toggleMachine) (enc 2 0 0 0) = enc 2 1 0 0 := by
    have h := (conway_counter_machine_to_fractran toggleMachine_wf).1 ⟨0, 0, 0⟩ (by decide)
      (by simp [cmIsHalted, toggleMachine])
    simpa [toggleMachine, cmStep] using h.2
  have hs1 : genCollatzStep (conwayCollatz toggleMachine) (enc 2 1 0 0) = enc 2 0 0 0 := by
    have h := (conway_counter_machine_to_fractran toggleMachine_wf).1 ⟨1, 0, 0⟩ (by decide)
      (by simp [cmIsHalted, toggleMachine])
    simpa [toggleMachine, cmStep] using h.2
  have hper : ∀ k : ℕ,
      genCollatzIter (conwayCollatz toggleMachine) (2 * k) (enc 2 0 0 0) = enc 2 0 0 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        have hrew : 2 * (k + 1) = 2 + 2 * k := by omega
        rw [hrew, genCollatzIter_add, genCollatzIter, hs0, genCollatzIter, hs1, genCollatzIter]
        exact ih
  have hne1 : ∀ k : ℕ,
      genCollatzIter (conwayCollatz toggleMachine) k (enc 2 0 0 0) ≠ 1 := by
    intro k hk
    have hcontra := (conway_universal_collatz_reach_one toggleMachine_wf 0 0).1.mpr
      ⟨k, by simpa [toggleMachine] using hk⟩
    exact hnot hcontra
  refine ⟨toggleMachine_wf, hnot, by decide, by decide, hs0, hs1, by decide, hper, hne1⟩

/-- **Exact Contrast / Trichotomy Theorem for Generalized Collatz Maps:**
    1. Frozen `Collatz.iter` is a `GenCollatz` map (`P = 2`, `(a₀, b₀) = (1, 0)`, `(a₁, b₁) = (6, 2)`).
    2. Reach-1 for homogeneous `GenCollatz` maps universally encodes Minsky 2-counter-machine halting.
    3. Generalized Collatz maps exhibit ALL THREE asymptotic behaviors:
       - reaching `1` (`conwayCollatz addMachine`),
       - nontrivial periodic orbits never reaching `1` (`conwayCollatz toggleMachine`),
       - strictly monotonically diverging orbits never reaching `1` (`conwayCollatz divergeMachine`). -/
theorem conway_concrete_programs_and_behaviors :
    (standardCollatz.P = 2 ∧
      ∀ k n : ℕ, genCollatzIter standardCollatz k n = Collatz.iter k n) ∧
    (∀ M : CounterMachine, CMWellFormed M → ∀ a b : ℕ,
      cmHalts M a b ↔ ∃ k : ℕ, genCollatzIter (conwayCollatz M) k (enc M.length 0 a b) = 1) ∧
    (∃ g : GenCollatz, ∀ a b : ℕ, ∃ k : ℕ, genCollatzIter g k (enc 3 0 a b) = 1) ∧
    (∃ g : GenCollatz, ∃ x₀ : ℕ,
      genCollatzStep g x₀ ≠ x₀ ∧
      genCollatzIter g 2 x₀ = x₀ ∧
      ∀ k : ℕ, genCollatzIter g k x₀ ≠ 1) ∧
    (∃ g : GenCollatz, ∃ x₀ : ℕ,
      (∀ k : ℕ, genCollatzIter g k x₀ < genCollatzIter g (k + 1) x₀) ∧
      (∀ B : ℕ, ∃ k : ℕ, B < genCollatzIter g k x₀) ∧
      (∀ k : ℕ, genCollatzIter g k x₀ ≠ 1)) := by
  refine ⟨⟨rfl, standard_collatz_is_gen_collatz.2.2.2.2.2.2⟩,
          fun M hM a b => (conway_universal_collatz_reach_one hM a b).1,
          ⟨conwayCollatz addMachine, fun a b => ⟨3 * a + b + 3, conway_adder_reaches_one.2.2.2 a b⟩⟩,
          ⟨conwayCollatz toggleMachine, enc 2 0 0 0, ?_, ?_,
            conway_toggle_nontrivial_cycle.2.2.2.2.2.2.2.2⟩,
          ⟨conwayCollatz divergeMachine, enc 1 0 0 0,
            conway_diverger_unbounded.2.2.2.1 0 0,
            conway_diverger_unbounded.2.2.2.2.1 0 0,
            conway_diverger_unbounded.2.2.2.2.2 0 0⟩⟩
  · rw [conway_toggle_nontrivial_cycle.2.2.2.2.1]
    exact conway_toggle_nontrivial_cycle.2.2.2.2.2.2.1.symm
  · simpa using conway_toggle_nontrivial_cycle.2.2.2.2.2.2.2.1 1

-- ============================================================================
-- PILLAR 2: Exact Frozen-`Collatz.iter` Stopping-Time Lower Bounds & Mersenne Glides
-- ============================================================================

/-! ### Section 2.1: Odd/Even Step Counters and Exact Product Lower Bound on Frozen `Collatz.iter` -/

/-- Exact number of odd iterates visited during the first `k` steps of frozen `Collatz.iter`. -/
def oddSteps : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => (if n % 2 = 1 then 1 else 0) + oddSteps k (Collatz.step n)

/-- Exact number of even (halving) steps during the first `k` steps of frozen `Collatz.iter`. -/
def evenSteps (k n : ℕ) : ℕ :=
  k - oddSteps k n

private lemma collatz_iter_add (k₁ k₂ n : ℕ) :
    Collatz.iter (k₁ + k₂) n = Collatz.iter k₂ (Collatz.iter k₁ n) := by
  induction k₁ generalizing n with
  | zero => simp [Collatz.iter]
  | succ k₁ ih =>
      rw [Nat.succ_add, Collatz.iter, Collatz.iter]
      exact ih (Collatz.step n)

private lemma oddSteps_le (k n : ℕ) : oddSteps k n ≤ k := by
  induction k generalizing n with
  | zero => exact le_refl 0
  | succ k ih =>
      unfold oddSteps
      have h := ih (Collatz.step n)
      split_ifs <;> omega

private lemma oddSteps_add (k₁ k₂ n : ℕ) :
    oddSteps (k₁ + k₂) n = oddSteps k₁ n + oddSteps k₂ (Collatz.iter k₁ n) := by
  induction k₁ generalizing n with
  | zero => simp [oddSteps, Collatz.iter]
  | succ k₁ ih =>
      rw [Nat.succ_add, oddSteps, oddSteps, Collatz.iter, ih (Collatz.step n)]
      omega

/-- **Exact Monotonic Product Inequality along Frozen `Collatz.iter`:**
    For every `k, n : ℕ`:
    - `oddSteps k n + evenSteps k n = k`,
    - `3 ^ (oddSteps k n) * n ≤ 2 ^ (evenSteps k n) * Collatz.iter k n`, and
    - whenever `0 < oddSteps k n`, the inequality is STRICT:
      `3 ^ (oddSteps k n) * n < 2 ^ (evenSteps k n) * Collatz.iter k n`. -/
theorem collatz_iter_step_balance (k n : ℕ) :
    oddSteps k n + evenSteps k n = k ∧
    3 ^ oddSteps k n * n ≤ 2 ^ evenSteps k n * Collatz.iter k n ∧
    (0 < oddSteps k n → 3 ^ oddSteps k n * n < 2 ^ evenSteps k n * Collatz.iter k n) := by
  have hsum : ∀ k n, oddSteps k n + evenSteps k n = k := by
    intro k n
    unfold evenSteps
    have := oddSteps_le k n
    omega
  refine ⟨hsum k n, ?_⟩
  induction k generalizing n with
  | zero =>
      simp [oddSteps, evenSteps, Collatz.iter]
  | succ k ih =>
      have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
      rcases hmod with h0 | h1
      · have hstep : Collatz.step n = n / 2 := by simp [Collatz.step, h0]
        have hodd : oddSteps (k + 1) n = oddSteps k (n / 2) := by
          simp [oddSteps, h0, hstep]
        have heven : evenSteps (k + 1) n = evenSteps k (n / 2) + 1 := by
          unfold evenSteps
          rw [hodd]
          have := oddSteps_le k (n / 2)
          omega
        have h2mul : 2 * (n / 2) = n := by omega
        rcases ih (n / 2) with ⟨hle, hlt⟩
        rw [Collatz.iter, hstep, hodd, heven]
        constructor
        · calc
            3 ^ oddSteps k (n / 2) * n
                = 3 ^ oddSteps k (n / 2) * (2 * (n / 2)) :=
                  congrArg (3 ^ oddSteps k (n / 2) * ·) h2mul.symm
            _ = 2 * (3 ^ oddSteps k (n / 2) * (n / 2)) := by ring
            _ ≤ 2 * (2 ^ evenSteps k (n / 2) * Collatz.iter k (n / 2)) :=
                  Nat.mul_le_mul_left 2 hle
            _ = 2 ^ (evenSteps k (n / 2) + 1) * Collatz.iter k (n / 2) := by ring
        · intro hpos
          calc
            3 ^ oddSteps k (n / 2) * n
                = 3 ^ oddSteps k (n / 2) * (2 * (n / 2)) :=
                  congrArg (3 ^ oddSteps k (n / 2) * ·) h2mul.symm
            _ = 2 * (3 ^ oddSteps k (n / 2) * (n / 2)) := by ring
            _ < 2 * (2 ^ evenSteps k (n / 2) * Collatz.iter k (n / 2)) :=
                  Nat.mul_lt_mul_of_pos_left (hlt hpos) (by decide)
            _ = 2 ^ (evenSteps k (n / 2) + 1) * Collatz.iter k (n / 2) := by ring
      · have hstep : Collatz.step n = 3 * n + 1 := by simp [Collatz.step, h1]
        have hodd : oddSteps (k + 1) n = oddSteps k (3 * n + 1) + 1 := by
          simp [oddSteps, h1, hstep]; omega
        have heven : evenSteps (k + 1) n = evenSteps k (3 * n + 1) := by
          unfold evenSteps
          rw [hodd]
          have := oddSteps_le k (3 * n + 1)
          omega
        rcases ih (3 * n + 1) with ⟨hle, _⟩
        rw [Collatz.iter, hstep, hodd, heven]
        have h3pos : 0 < 3 ^ oddSteps k (3 * n + 1) := Nat.pow_pos (by decide)
        have hstrict :
            3 ^ (oddSteps k (3 * n + 1) + 1) * n <
              2 ^ evenSteps k (3 * n + 1) * Collatz.iter k (3 * n + 1) := by
          calc
            3 ^ (oddSteps k (3 * n + 1) + 1) * n
                = 3 ^ oddSteps k (3 * n + 1) * (3 * n) := by ring
            _ < 3 ^ oddSteps k (3 * n + 1) * (3 * n + 1) :=
                  Nat.mul_lt_mul_of_pos_left (by omega) h3pos
            _ ≤ 2 ^ evenSteps k (3 * n + 1) * Collatz.iter k (3 * n + 1) := hle
        exact ⟨le_of_lt hstrict, fun _ => hstrict⟩

/-- **Exact Total-Stopping-Time Lower Bound on Frozen `Collatz.iter`:**
    Whenever `Collatz.iter k n = 1` (`n ≥ 1`):
    - `n ≤ 2 ^ k` (`k ≥ log₂ n`),
    - `3 ^ (oddSteps k n) * n ≤ 2 ^ (k - oddSteps k n)`,
    - `6 ^ (oddSteps k n) * n ≤ 2 ^ k`,
    - both bounds are STRICT whenever `0 < oddSteps k n` (and in particular whenever `n > 1` is odd). -/
theorem total_stopping_time_exact_lower_bound {n k : ℕ} (hn : 1 ≤ n)
    (hreach : Collatz.iter k n = 1) :
    n ≤ 2 ^ k ∧
    3 ^ oddSteps k n * n ≤ 2 ^ (k - oddSteps k n) ∧
    6 ^ oddSteps k n * n ≤ 2 ^ k ∧
    (0 < oddSteps k n →
      3 ^ oddSteps k n * n < 2 ^ (k - oddSteps k n) ∧
      6 ^ oddSteps k n * n < 2 ^ k) ∧
    (1 < n ∧ n % 2 = 1 →
      0 < oddSteps k n ∧
      3 ^ oddSteps k n * n < 2 ^ (k - oddSteps k n) ∧
      6 ^ oddSteps k n * n < 2 ^ k) := by
  have _ := hn
  have hbal := collatz_iter_step_balance k n
  have hle_bal : 3 ^ oddSteps k n * n ≤ 2 ^ (k - oddSteps k n) := by
    simpa [evenSteps, hreach] using hbal.2.1
  have hlt_bal : 0 < oddSteps k n → 3 ^ oddSteps k n * n < 2 ^ (k - oddSteps k n) := by
    intro hpos
    simpa [evenSteps, hreach] using hbal.2.2 hpos
  have hodd_le : oddSteps k n ≤ k := oddSteps_le k n
  have h2pow_eq : 2 ^ oddSteps k n * 2 ^ (k - oddSteps k n) = 2 ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hodd_le]
  have h6le : 6 ^ oddSteps k n * n ≤ 2 ^ k := by
    have hmul := Nat.mul_le_mul_left (2 ^ oddSteps k n) hle_bal
    have h6eq : 2 ^ oddSteps k n * (3 ^ oddSteps k n * n) = 6 ^ oddSteps k n * n := by
      rw [show (6 : ℕ) = 2 * 3 by decide, mul_pow]
      ring
    rwa [h6eq, h2pow_eq] at hmul
  have h6lt : 0 < oddSteps k n → 6 ^ oddSteps k n * n < 2 ^ k := by
    intro hpos
    have hmul := Nat.mul_lt_mul_of_pos_left (hlt_bal hpos)
      (Nat.pow_pos (a := 2) (n := oddSteps k n) (by decide))
    have h6eq : 2 ^ oddSteps k n * (3 ^ oddSteps k n * n) = 6 ^ oddSteps k n * n := by
      rw [show (6 : ℕ) = 2 * 3 by decide, mul_pow]
      ring
    rwa [h6eq, h2pow_eq] at hmul
  have hn_le : n ≤ 2 ^ k := by
    have h1 : n ≤ 6 ^ oddSteps k n * n :=
      Nat.le_mul_of_pos_left n (Nat.pow_pos (a := 6) (by decide))
    exact le_trans h1 h6le
  have hodd_gt1 : 1 < n ∧ n % 2 = 1 → 0 < oddSteps k n := by
    intro ⟨hgt1, hmod⟩
    cases k with
    | zero =>
        simp [Collatz.iter] at hreach
        omega
    | succ k' =>
        simp [oddSteps, hmod]
  refine ⟨hn_le, hle_bal, h6le, fun hpos => ⟨hlt_bal hpos, h6lt hpos⟩, fun h => ?_⟩
  have hpos := hodd_gt1 h
  exact ⟨hpos, hlt_bal hpos, h6lt hpos⟩

/-! ### Section 2.2: Exact Mersenne & 2-Adic Congruence Glides -/

private lemma mersenne_pair_step (a r : ℕ) (ha : 1 ≤ a) :
    Collatz.step (a * 2 ^ (r + 1) - 1) = 2 * (3 * a * 2 ^ r - 1) ∧
    Collatz.iter 2 (a * 2 ^ (r + 1) - 1) = 3 * a * 2 ^ r - 1 ∧
    oddSteps 2 (a * 2 ^ (r + 1) - 1) = 1 := by
  have hpow : 1 ≤ 2 ^ r := Nat.pow_pos (by decide)
  have hge2 : 2 ≤ a * 2 ^ (r + 1) := by
    have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    nlinarith
  have hmod1 : (a * 2 ^ (r + 1) - 1) % 2 = 1 := by
    have heven : a * 2 ^ (r + 1) = 2 * (a * 2 ^ r) := by ring
    omega
  have h1 : Collatz.step (a * 2 ^ (r + 1) - 1) = 2 * (3 * a * 2 ^ r - 1) := by
    simp only [Collatz.step, hmod1, one_ne_zero, ↓reduceIte]
    have hge1 : 1 ≤ 3 * a * 2 ^ r := by nlinarith
    have heven : a * 2 ^ (r + 1) = 2 * (a * 2 ^ r) := by ring
    have h3 : 3 * a * 2 ^ r = 3 * (a * 2 ^ r) := by ring
    omega
  have hmod2 : (2 * (3 * a * 2 ^ r - 1)) % 2 = 0 := by omega
  have h2 : Collatz.step (2 * (3 * a * 2 ^ r - 1)) = 3 * a * 2 ^ r - 1 := by
    simp only [Collatz.step, hmod2, ↓reduceIte]
    omega
  refine ⟨h1, ?_, ?_⟩
  · simp [Collatz.iter, h1, h2]
  · simp [oddSteps, hmod1, h1, hmod2]

private lemma mersenne_congruence_iter_aux (m t : ℕ) :
    ∀ j ≤ m,
      Collatz.iter (2 * j) ((t + 1) * 2 ^ m - 1) = 3 ^ j * (t + 1) * 2 ^ (m - j) - 1 ∧
      oddSteps (2 * j) ((t + 1) * 2 ^ m - 1) = j := by
  intro j
  induction j with
  | zero =>
      intro _
      simp [Collatz.iter, oddSteps]
  | succ j ih =>
      intro hj
      rcases ih (by omega) with ⟨hiter, hodd⟩
      have hrew : 2 * (j + 1) = 2 * j + 2 := by omega
      have hmsub : m - j = (m - (j + 1)) + 1 := by omega
      have ha : 1 ≤ 3 ^ j * (t + 1) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos t)
      have hpair := mersenne_pair_step (3 ^ j * (t + 1)) (m - (j + 1)) ha
      constructor
      · rw [hrew, collatz_iter_add, hiter, hmsub, hpair.2.1]
        have hcoeff : 3 * (3 ^ j * (t + 1)) * 2 ^ (m - (j + 1)) =
            3 ^ (j + 1) * (t + 1) * 2 ^ (m - (j + 1)) := by ring
        rw [hcoeff]
      · rw [hrew, oddSteps_add, hodd, hiter, hmsub, hpair.2.2]

/-- **2-Adic Congruence Glide Law on Frozen `Collatz.iter`:**
    For EVERY `m ≥ 1` and EVERY `t : ℕ`, setting `n = t * 2 ^ m + (2 ^ m - 1)`:
    - `n ≡ 2 ^ m - 1 (mod 2 ^ m)`,
    - `Collatz.iter (2 * j) n = 3 ^ j * (t + 1) * 2 ^ (m - j) - 1` for all `j ≤ m`,
    - `Collatz.iter (2 * m) n = 3 ^ m * (t + 1) - 1`,
    - `oddSteps (2 * m) n = m`,
    - `n ≤ Collatz.iter u n` for all `u ≤ 2 * m`, and `n < Collatz.iter u n` for all `1 ≤ u ≤ 2 * m`. -/
theorem mersenne_congruence_glide {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    let n := t * 2 ^ m + (2 ^ m - 1)
    n % 2 ^ m = 2 ^ m - 1 ∧
    (∀ j ≤ m, Collatz.iter (2 * j) n = 3 ^ j * (t + 1) * 2 ^ (m - j) - 1) ∧
    Collatz.iter (2 * m) n = 3 ^ m * (t + 1) - 1 ∧
    oddSteps (2 * m) n = m ∧
    (∀ u ≤ 2 * m, n ≤ Collatz.iter u n) ∧
    (∀ u : ℕ, 1 ≤ u → u ≤ 2 * m → n < Collatz.iter u n) := by
  intro n
  have h2m_ge2 : 2 ≤ 2 ^ m := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    simpa using this
  have h2m : 1 ≤ 2 ^ m := by omega
  have hneq : n = (t + 1) * 2 ^ m - 1 := by
    have hmul : (t + 1) * 2 ^ m = t * 2 ^ m + 2 ^ m := by ring
    dsimp [n]
    omega
  have hmod : n % 2 ^ m = 2 ^ m - 1 := by
    dsimp [n]
    rw [Nat.mul_comm t (2 ^ m), Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hiter : ∀ j ≤ m, Collatz.iter (2 * j) n = 3 ^ j * (t + 1) * 2 ^ (m - j) - 1 := by
    intro j hj
    rw [hneq]
    exact (mersenne_congruence_iter_aux m t j hj).1
  have htop : Collatz.iter (2 * m) n = 3 ^ m * (t + 1) - 1 := by
    simpa using hiter m (le_refl m)
  have hodd : oddSteps (2 * m) n = m := by
    rw [hneq]
    exact (mersenne_congruence_iter_aux m t m (le_refl m)).2
  have hstrict : ∀ u : ℕ, 1 ≤ u → u ≤ 2 * m → n < Collatz.iter u n := by
    intro u hu1 hu2
    have hmod2 : u % 2 = 0 ∨ u % 2 = 1 := Nat.mod_two_eq_zero_or_one u
    rcases hmod2 with h0 | h1
    · set j := u / 2
      have hu_eq : u = 2 * j := by omega
      have hj1 : 1 ≤ j := by omega
      have hjm : j ≤ m := by omega
      rw [hu_eq, hiter j hjm, hneq]
      have h2lt3 : 2 ^ j < 3 ^ j := Nat.pow_lt_pow_left (by decide) (by omega)
      have hpos : 0 < (t + 1) * 2 ^ (m - j) :=
        Nat.mul_pos (Nat.succ_pos t) (Nat.pow_pos (by decide))
      have hmul : 2 ^ j * ((t + 1) * 2 ^ (m - j)) < 3 ^ j * ((t + 1) * 2 ^ (m - j)) :=
        Nat.mul_lt_mul_of_pos_right h2lt3 hpos
      have hlhs : 2 ^ j * ((t + 1) * 2 ^ (m - j)) = (t + 1) * 2 ^ m := by
        calc
          2 ^ j * ((t + 1) * 2 ^ (m - j))
              = (t + 1) * (2 ^ j * 2 ^ (m - j)) := by ring
          _ = (t + 1) * 2 ^ (j + (m - j)) := by rw [pow_add]
          _ = (t + 1) * 2 ^ m := by rw [Nat.add_sub_of_le hjm]
      have hrhs : 3 ^ j * ((t + 1) * 2 ^ (m - j)) = 3 ^ j * (t + 1) * 2 ^ (m - j) := by ring
      rw [hlhs, hrhs] at hmul
      have hge1 : 1 ≤ (t + 1) * 2 ^ m := Nat.mul_pos (Nat.succ_pos t) h2m
      omega
    · set j := u / 2
      have hu_eq : u = 2 * j + 1 := by omega
      have hjm : j < m := by omega
      have hmsub : m - j = (m - (j + 1)) + 1 := by omega
      have ha : 1 ≤ 3 ^ j * (t + 1) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos t)
      have hpair := mersenne_pair_step (3 ^ j * (t + 1)) (m - (j + 1)) ha
      rw [hu_eq, collatz_iter_add, hiter j (by omega), Collatz.iter, Collatz.iter, hmsub, hpair.1]
      rw [hneq]
      have h2le3 : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by decide) j
      have hpos : 0 < (t + 1) * 2 ^ (m - j) :=
        Nat.mul_pos (Nat.succ_pos t) (Nat.pow_pos (by decide))
      have hmul : (t + 1) * 2 ^ m ≤ 3 ^ j * (t + 1) * 2 ^ (m - j) := by
        have h := Nat.mul_le_mul_right ((t + 1) * 2 ^ (m - j)) h2le3
        have hlhs : 2 ^ j * ((t + 1) * 2 ^ (m - j)) = (t + 1) * 2 ^ m := by
          calc
            2 ^ j * ((t + 1) * 2 ^ (m - j))
                = (t + 1) * (2 ^ j * 2 ^ (m - j)) := by ring
            _ = (t + 1) * 2 ^ (j + (m - j)) := by rw [pow_add]
            _ = (t + 1) * 2 ^ m := by rw [Nat.add_sub_of_le (by omega)]
        linarith
      have h2rhs : 3 ^ j * (t + 1) * 2 ^ (m - j) = 2 * (3 ^ j * (t + 1) * 2 ^ (m - (j + 1))) := by
        rw [hmsub]; ring
      have hge1 : 1 ≤ 3 ^ j * (t + 1) * 2 ^ (m - (j + 1)) :=
        Nat.mul_pos ha (Nat.pow_pos (by decide))
      have hge2 : 2 ≤ 3 * (3 ^ j * (t + 1)) * 2 ^ (m - (j + 1)) := by nlinarith
      have h3eq : 3 * (3 ^ j * (t + 1)) * 2 ^ (m - (j + 1)) =
          3 * (3 ^ j * (t + 1) * 2 ^ (m - (j + 1))) := by ring
      have hlt_step : 2 * (3 ^ j * (t + 1) * 2 ^ (m - (j + 1))) - 1 <
          2 * (3 * (3 ^ j * (t + 1)) * 2 ^ (m - (j + 1)) - 1) := by
        omega
      omega
  have hle : ∀ u ≤ 2 * m, n ≤ Collatz.iter u n := by
    intro u hu
    cases u with
    | zero => simp [Collatz.iter]
    | succ u' => exact le_of_lt (hstrict (u' + 1) (by omega) hu)
  exact ⟨hmod, hiter, htop, hodd, hle, hstrict⟩

/-- **Exact Mersenne Trajectory on Frozen `Collatz.iter`:**
    For EVERY `m ≥ 1`:
    - `Collatz.iter (2 * j) (2 ^ m - 1) = 3 ^ j * 2 ^ (m - j) - 1` for all `j ≤ m`,
    - `Collatz.iter (2 * m) (2 ^ m - 1) = 3 ^ m - 1`,
    - `oddSteps (2 * m) (2 ^ m - 1) = m`,
    - `2 ^ m - 1 ≤ Collatz.iter u (2 ^ m - 1)` for all `u ≤ 2 * m`, and
    - `2 ^ m - 1 < Collatz.iter u (2 ^ m - 1)` for all `1 ≤ u ≤ 2 * m`. -/
theorem mersenne_exact_rise {m : ℕ} (hm : 1 ≤ m) :
    (∀ j ≤ m, Collatz.iter (2 * j) (2 ^ m - 1) = 3 ^ j * 2 ^ (m - j) - 1) ∧
    Collatz.iter (2 * m) (2 ^ m - 1) = 3 ^ m - 1 ∧
    oddSteps (2 * m) (2 ^ m - 1) = m ∧
    (∀ u ≤ 2 * m, 2 ^ m - 1 ≤ Collatz.iter u (2 ^ m - 1)) ∧
    (∀ u : ℕ, 1 ≤ u → u ≤ 2 * m → 2 ^ m - 1 < Collatz.iter u (2 ^ m - 1)) := by
  have hg := mersenne_congruence_glide hm 0
  simpa using hg.2

/-! ### Section 2.3: Unbounded Excursion Ratios, Terras Stopping Time & Sharper Mersenne Bounds -/

private lemma nat_lt_two_pow (r : ℕ) : r < 2 ^ r := by
  induction r with
  | zero => decide
  | succ r ih =>
      have : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
      omega

/-- **Unbounded Collatz Excursion / Glide Ratio:**
    For EVERY multiplier `C : ℕ`, there exist an odd `n ≥ 1` and `k : ℕ`
    (explicitly `m = 2 * (C + 1)`, `n = 2 ^ m - 1`, `k = 2 * m`) such that
    `C * n < Collatz.iter k n`. -/
theorem unbounded_collatz_glide_ratio (C : ℕ) :
    ∃ n k : ℕ, 1 ≤ n ∧ n % 2 = 1 ∧ C * n < Collatz.iter k n := by
  set m := 2 * (C + 1)
  have hm : 1 ≤ m := by omega
  refine ⟨2 ^ m - 1, 2 * m, ?_, ?_, ?_⟩
  · have h2 : 2 ≤ 2 ^ m := by
      have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
      simpa using this
    omega
  · have h2 : 2 ≤ 2 ^ m := by
      have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
      simpa using this
    have heven : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm1]
      ring
    omega
  · rw [(mersenne_exact_rise hm).2.1]
    have hC_lt : C < 2 ^ (C + 1) := lt_trans (Nat.lt_succ_self C) (nat_lt_two_pow (C + 1))
    have hmul : C * 2 ^ m < 3 ^ m := by
      calc
        C * 2 ^ m
            < 2 ^ (C + 1) * 2 ^ (2 * (C + 1)) :=
              Nat.mul_lt_mul_of_pos_right hC_lt (Nat.pow_pos (by decide))
        _ = 8 ^ (C + 1) := by
              rw [show (8 : ℕ) = 2 * 2 ^ 2 by decide, mul_pow, ← pow_mul]
        _ < 9 ^ (C + 1) := Nat.pow_lt_pow_left (by decide) (by omega)
        _ = 3 ^ m := by
              rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_mul]
    cases C with
    | zero =>
        have h3 : 3 ≤ 3 ^ m := by
          have : 3 ^ 1 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm
          simpa using this
        omega
    | succ C' =>
        have hle : (C' + 1) * (2 ^ m - 1) + 1 ≤ (C' + 1) * 2 ^ m := by
          have h2m : 1 ≤ 2 ^ m := Nat.pow_pos (by decide)
          have hsub : (C' + 1) * (2 ^ m - 1) + (C' + 1) = (C' + 1) * 2 ^ m := by
            rw [← Nat.mul_add_one, Nat.sub_add_cancel h2m]
          omega
        omega

/-- **Unbounded Terras Stopping Time on Frozen `Collatz.iter`:**
    For EVERY `B : ℕ`, there exists an odd `n > 1` (`n = 2 ^ (B + 1) - 1`) such that
    `∀ k ≤ 2 * B, n ≤ Collatz.iter k n ∧ Collatz.iter k n ≠ 1` (and indeed for all
    `k ≤ 2 * (B + 1)`). -/
theorem unbounded_terras_stopping_time (B : ℕ) :
    ∃ n : ℕ, 1 < n ∧ n % 2 = 1 ∧
      (∀ k ≤ 2 * B, n ≤ Collatz.iter k n ∧ Collatz.iter k n ≠ 1) := by
  set m := B + 1
  have hm : 1 ≤ m := by omega
  have h2m : 2 ≤ 2 ^ m := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    simpa using this
  have h2m4 : 4 ≤ 2 ^ (m + 1) := by
    have : 2 ^ 2 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  refine ⟨2 ^ (m + 1) - 1, by omega, ?_, ?_⟩
  · have heven : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega
  · intro k hk
    have hrise := (mersenne_exact_rise (m := m + 1) (by omega)).2.2.2.1 k (by omega)
    exact ⟨hrise, by omega⟩

private lemma mersenne_square_beats_128 {m : ℕ} (hm : 3 ≤ m) :
    128 ^ m < (6 ^ m * (2 ^ m - 1)) ^ 2 := by
  have hpow9 : ∀ r : ℕ, 3 ≤ r → 64 * 8 ^ r < 49 * 9 ^ r := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
        by_cases hr3 : r < 3
        · have hr2 : r = 2 := by omega
          subst hr2
          decide
        · have hprev := ih (by omega)
          have h1 : 64 * 8 ^ (r + 1) = 8 * (64 * 8 ^ r) := by ring
          have h2 : 49 * 9 ^ (r + 1) = 9 * (49 * 9 ^ r) := by ring
          omega
  have h8le : 7 * 2 ^ m ≤ 8 * (2 ^ m - 1) := by
    have h2m : 8 ≤ 2 ^ m := by
      have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
      simpa using this
    omega
  have hmul : 7 * 12 ^ m ≤ 8 * (6 ^ m * (2 ^ m - 1)) := by
    have h := Nat.mul_le_mul_left (6 ^ m) h8le
    have hlhs : 6 ^ m * (7 * 2 ^ m) = 7 * 12 ^ m := by
      rw [show (12 : ℕ) = 6 * 2 by decide, mul_pow]; ring
    have hrhs : 6 ^ m * (8 * (2 ^ m - 1)) = 8 * (6 ^ m * (2 ^ m - 1)) := by ring
    rwa [hlhs, hrhs] at h
  have hsq : 49 * 144 ^ m ≤ 64 * (6 ^ m * (2 ^ m - 1)) ^ 2 := by
    have h := Nat.mul_le_mul hmul hmul
    have hlhs : 7 * 12 ^ m * (7 * 12 ^ m) = 49 * 144 ^ m := by
      rw [show (144 : ℕ) = 12 * 12 by decide, mul_pow]; ring
    have hrhs : 8 * (6 ^ m * (2 ^ m - 1)) * (8 * (6 ^ m * (2 ^ m - 1))) =
        64 * (6 ^ m * (2 ^ m - 1)) ^ 2 := by ring
    rwa [hlhs, hrhs] at h
  have h128 : 64 * 128 ^ m < 49 * 144 ^ m := by
    have h9 := hpow9 m hm
    have hmul16 := Nat.mul_lt_mul_of_pos_right h9 (Nat.pow_pos (a := 16) (n := m) (by decide))
    have hlhs : 64 * 8 ^ m * 16 ^ m = 64 * 128 ^ m := by
      rw [show (128 : ℕ) = 8 * 16 by decide, mul_pow]; ring
    have hrhs : 49 * 9 ^ m * 16 ^ m = 49 * 144 ^ m := by
      rw [show (144 : ℕ) = 9 * 16 by decide, mul_pow]; ring
    rwa [hlhs, hrhs] at hmul16
  have hlt : 64 * 128 ^ m < 64 * (6 ^ m * (2 ^ m - 1)) ^ 2 := lt_of_lt_of_le h128 hsq
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- **Sharper Mersenne Total-Stopping-Time Lower Bound (positive step count `k ≥ 1`, all `m ≥ 1`):**
    If `m ≥ 1`, `k ≥ 1`, and `Collatz.iter k (2 ^ m - 1) = 1`, then:
    - `2 * m < k`,
    - `m ≤ oddSteps k (2 ^ m - 1)`,
    - `3 ^ m * (2 ^ m - 1) < 2 ^ (k - m)`, and
    - `6 ^ m * (2 ^ m - 1) < 2 ^ k`. -/
theorem mersenne_total_stopping_time_lower_pos_step {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hreach : Collatz.iter k (2 ^ m - 1) = 1) :
    2 * m < k ∧
    m ≤ oddSteps k (2 ^ m - 1) ∧
    3 ^ m * (2 ^ m - 1) < 2 ^ (k - m) ∧
    6 ^ m * (2 ^ m - 1) < 2 ^ k := by
  have h2m_ge : 1 ≤ 2 ^ m - 1 := by
    have h2 : 2 ≤ 2 ^ m := by
      have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
      simpa using this
    omega
  have hk_gt : 2 * m < k := by
    by_contra hle
    have hstrict := (mersenne_exact_rise hm).2.2.2.2 k hk (by omega)
    omega
  have hodd_ge : m ≤ oddSteps k (2 ^ m - 1) := by
    have hsplit : k = 2 * m + (k - 2 * m) := by omega
    rw [hsplit, oddSteps_add, (mersenne_exact_rise hm).2.2.1]
    omega
  have hodd_pos : 0 < oddSteps k (2 ^ m - 1) := by omega
  have hlb := (total_stopping_time_exact_lower_bound h2m_ge hreach).2.2.2.1 hodd_pos
  have h3pow : 3 ^ m * (2 ^ m - 1) < 2 ^ (k - m) := by
    have h1 : 3 ^ m * (2 ^ m - 1) ≤ 3 ^ oddSteps k (2 ^ m - 1) * (2 ^ m - 1) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hodd_ge)
    have h2 : 2 ^ (k - oddSteps k (2 ^ m - 1)) ≤ 2 ^ (k - m) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hlb.1 h2)
  have h6pow : 6 ^ m * (2 ^ m - 1) < 2 ^ k := by
    have hmul := Nat.mul_lt_mul_of_pos_left h3pow (Nat.pow_pos (a := 2) (n := m) (by decide))
    have hlhs : 2 ^ m * (3 ^ m * (2 ^ m - 1)) = 6 ^ m * (2 ^ m - 1) := by
      rw [show (6 : ℕ) = 2 * 3 by decide, mul_pow]; ring
    have hrhs : 2 ^ m * 2 ^ (k - m) = 2 ^ k := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rwa [hlhs, hrhs] at hmul
  exact ⟨hk_gt, hodd_ge, h3pow, h6pow⟩

/-- **Sharper Mersenne Total-Stopping-Time Lower Bound (`m ≥ 2`, unrestricted `k`):**
    Whenever `m ≥ 2` and `Collatz.iter k (2 ^ m - 1) = 1`:
    - `2 * m < k`,
    - `m ≤ oddSteps k (2 ^ m - 1)`,
    - `3 ^ m * (2 ^ m - 1) < 2 ^ (k - m)`,
    - `6 ^ m * (2 ^ m - 1) < 2 ^ k` (asymptotically `k > (2 + log₂ 3) m ≈ 3.585 · log₂ n`),
    - `7 * m ≤ 2 * k` (`k ≥ 3.5 m`, tight at `m = 2, n = 3, k = 7`), and
    - for all `m ≥ 3`, `7 * m < 2 * k`. -/
theorem mersenne_total_stopping_time_lower {m k : ℕ} (hm : 2 ≤ m)
    (hreach : Collatz.iter k (2 ^ m - 1) = 1) :
    2 * m < k ∧
    m ≤ oddSteps k (2 ^ m - 1) ∧
    3 ^ m * (2 ^ m - 1) < 2 ^ (k - m) ∧
    6 ^ m * (2 ^ m - 1) < 2 ^ k ∧
    7 * m ≤ 2 * k ∧
    (3 ≤ m → 7 * m < 2 * k) := by
  have hk_pos : 1 ≤ k := by
    cases k with
    | zero =>
        simp only [Collatz.iter] at hreach
        have h4 : 4 ≤ 2 ^ m := by
          have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
          simpa using this
        omega
    | succ k' => omega
  have hbase := mersenne_total_stopping_time_lower_pos_step (by omega) hk_pos hreach
  have hgt3 : 3 ≤ m → 7 * m < 2 * k := by
    intro hm3
    have hsq1 : 128 ^ m < (6 ^ m * (2 ^ m - 1)) ^ 2 := mersenne_square_beats_128 hm3
    have hsq2 : (6 ^ m * (2 ^ m - 1)) ^ 2 < (2 ^ k) ^ 2 :=
      Nat.pow_lt_pow_left hbase.2.2.2 (by decide)
    have hcomb : 2 ^ (7 * m) < 2 ^ (2 * k) := by
      have hlhs : 128 ^ m = 2 ^ (7 * m) := by
        rw [show (128 : ℕ) = 2 ^ 7 by decide, ← pow_mul]
      have hrhs : (2 ^ k) ^ 2 = 2 ^ (2 * k) := by
        rw [← pow_mul, Nat.mul_comm]
      rw [← hlhs, ← hrhs]
      exact lt_trans hsq1 hsq2
    by_contra hle
    have hge : 2 * k ≤ 7 * m := Nat.le_of_not_gt hle
    have hpow := Nat.pow_le_pow_right (n := 2) (by decide) hge
    omega
  have hge2 : 7 * m ≤ 2 * k := by
    by_cases hm3 : 3 ≤ m
    · exact le_of_lt (hgt3 hm3)
    · have hm2 : m = 2 := by omega
      subst hm2
      have h6 : 108 < 2 ^ k := by simpa using hbase.2.2.2
      have hk7 : 7 ≤ k := by
        by_contra hklt
        have hk6 : k ≤ 6 := by omega
        have hle64 : 2 ^ k ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) hk6
        omega
      omega
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2, hge2, hgt3⟩

end Collatz.Wave19.ConwayFractranAndStoppingBounds

-- ============================================================================
-- Mandatory Axiom Audit (every public theorem)
-- ============================================================================

#print axioms Collatz.Wave19.ConwayFractranAndStoppingBounds.standard_collatz_is_gen_collatz
#print axioms Collatz.Wave19.ConwayFractranAndStoppingBounds.fractran_is_generalized_collatz
#print axioms Collatz.Wave19.ConwayFractranAndStoppingBounds.conway_tag_incomparability
#print axioms Collatz.Wave19.ConwayFractranAndStoppingBounds.conway_counter_machine_to_fractran
#print axioms Collatz.Wave19.ConwayFractranAndStoppingBounds.conway_universal_collatz_reach_one
#print axioms Collatz.Wave19.ConwayFractranAndStoppingBounds.conway_adder_reaches_one
#print axioms Collatz.Wave19.ConwayFractranAndStoppingBounds.conway_diverger_unbounded
#print axioms Collatz.Wave19.ConwayFractranAndStoppingBounds.conway_toggle_nontrivial_cycle
#print axioms Collatz.Wave19.ConwayFractranAndStoppingBounds.conway_concrete_programs_and_behaviors
#print axioms Collatz.Wave19.ConwayFractranAndStoppingBounds.collatz_iter_step_balance
#print axioms Collatz.Wave19.ConwayFractranAndStoppingBounds.total_stopping_time_exact_lower_bound
#print axioms Collatz.Wave19.ConwayFractranAndStoppingBounds.mersenne_congruence_glide
#print axioms Collatz.Wave19.ConwayFractranAndStoppingBounds.mersenne_exact_rise
#print axioms Collatz.Wave19.ConwayFractranAndStoppingBounds.unbounded_collatz_glide_ratio
#print axioms Collatz.Wave19.ConwayFractranAndStoppingBounds.unbounded_terras_stopping_time
#print axioms Collatz.Wave19.ConwayFractranAndStoppingBounds.mersenne_total_stopping_time_lower_pos_step
#print axioms Collatz.Wave19.ConwayFractranAndStoppingBounds.mersenne_total_stopping_time_lower
