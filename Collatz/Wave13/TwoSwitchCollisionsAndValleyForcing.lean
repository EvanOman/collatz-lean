import Collatz.Wave12.UnbalancedBlockAndExactForcing
import Collatz.Wave12.Wave12RedTeam

/-!
# Wave 13E: kernel-certified Bařina floors, multi-switch rigidity, the `g = 2` all-words wall

Notation as in Wave 12E: a parity word `w : List Bool`, `S = w.length`, `K = w.count true`,
`C(w) = ghostSum w`, `D = 2 ^ S - 3 ^ K`.  The rational cycle of `3n + 1` with word `w` is the
integer cycle of `3n + D` through `C(w)`, divided by `D`.

* **Interval summaries of straight-line words** (`Itv`, `itvCat`, `runItv`, `runItv_sound`).
  For a word given by a straight-line program the evaluator computes, in fixed point with
  `P` fractional bits and directed rounding, an enclosure of `3 ^ K / 2 ^ S`, a lower bound for
  `C(w) / 2 ^ S`, and a lower bound for the least prefix drift `3 ^ k_j / 2 ^ j`.  No word is
  expanded.
* **Floor theorem** (`floor_of_sound`, `slp_floor`, `slp_floor_ge_two_pow_71`): if the check
  `2 ^ 71 * 2 ^ P * (2 ^ P - lo) ≤ pmin * gam` passes, then `3 ^ K < 2 ^ S` and every state of
  the cycle of `3n + D` through `C(w)` is at least `2 ^ 71 * D`, that is, every state of the
  rational `3n + 1` cycle of `w` is at least `2 ^ 71`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace Collatz.Wave13E

open Collatz.Wave1.AdversarialBarriers Collatz.Wave12E

/-! ## 1. Interval summaries of straight-line words -/

/-- Fixed-point summary of a word, in units of `2 ^ (-P)`: exact length `S` and odd count `K`,
`lo ≤ 3 ^ K / 2 ^ S ≤ hi`, `gam ≤ C(w) / 2 ^ S`, and `pmin ≤ 3 ^ k_j / 2 ^ j` for every prefix
of length `j ≤ S` with `k_j` odd steps. -/
structure Itv where
  S : ℕ
  K : ℕ
  lo : ℕ
  hi : ℕ
  gam : ℕ
  pmin : ℕ

/-- What a summary asserts about a word. -/
def Itv.Sound (P : ℕ) (t : Itv) (w : List Bool) : Prop :=
  t.S = w.length ∧ t.K = w.count true ∧
    t.lo * 2 ^ w.length ≤ 3 ^ w.count true * 2 ^ P ∧
    3 ^ w.count true * 2 ^ P ≤ t.hi * 2 ^ w.length ∧
    t.gam * 2 ^ w.length ≤ ghostSum w * 2 ^ P ∧
    ∀ j ≤ w.length, t.pmin * 2 ^ j ≤ 3 ^ (w.take j).count true * 2 ^ P

/-- Summary of the empty word. -/
def itvNil (P : ℕ) : Itv := ⟨0, 0, 2 ^ P, 2 ^ P, 0, 2 ^ P⟩

/-- Summary of a single letter. -/
def itvBit (P : ℕ) (b : Bool) : Itv :=
  if b then ⟨1, 1, 3 * 2 ^ P / 2, (3 * 2 ^ P + 1) / 2, 2 ^ P / 2, 2 ^ P⟩
  else ⟨1, 0, 2 ^ P / 2, (2 ^ P + 1) / 2, 0, 2 ^ P / 2⟩

/-- Summary of a concatenation, rounding `lo`, `gam`, `pmin` down and `hi` up. -/
def itvCat (P : ℕ) (u v : Itv) : Itv :=
  ⟨u.S + v.S, u.K + v.K, u.lo * v.lo / 2 ^ P, u.hi * v.hi / 2 ^ P + 1,
    v.lo * u.gam / 2 ^ P + v.gam, min u.pmin (u.lo * v.pmin / 2 ^ P)⟩

/-- Run a program on interval summaries only. -/
def runItv (P : ℕ) : List Ins → List Itv → List Itv
  | [], env => env
  | .bit b :: p, env => runItv P p (itvBit P b :: env)
  | .cat i j :: p, env =>
    runItv P p (itvCat P (env.getD i (itvNil P)) (env.getD j (itvNil P)) :: env)

private theorem div_mul_le_of (x d T R : ℕ) (hd : 0 < d) (h : x * T ≤ R * d) :
    x / d * T ≤ R := by
  have h1 : x / d * d ≤ x := Nat.div_mul_le_self x d
  have h2 : x / d * T * d ≤ R * d := by
    calc x / d * T * d = x / d * d * T := by ring
      _ ≤ x * T := Nat.mul_le_mul_right T h1
      _ ≤ R * d := h
  exact Nat.le_of_mul_le_mul_right h2 hd

private theorem le_succ_div_mul_of (x d T L : ℕ) (hd : 0 < d) (h : L * d ≤ x * T) :
    L ≤ (x / d + 1) * T := by
  have h1 : x < d * (x / d + 1) := Nat.lt_mul_div_succ x hd
  have h2 : L * d ≤ (x / d + 1) * T * d := by
    calc L * d ≤ x * T := h
      _ ≤ d * (x / d + 1) * T := Nat.mul_le_mul_right T h1.le
      _ = (x / d + 1) * T * d := by ring
  exact Nat.le_of_mul_le_mul_right h2 hd

theorem itvNil_sound (P : ℕ) : (itvNil P).Sound P [] := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp [itvNil]
  · simp [itvNil]
  · simp [itvNil, ghostSum]
  · intro j hj
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp [itvNil]

theorem itvBit_sound (P : ℕ) (b : Bool) : (itvBit P b).Sound P [b] := by
  have hP : 0 < 2 ^ P := Nat.pos_of_ne_zero (by positivity)
  cases b with
  | false =>
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
    · simp only [itvBit, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
        List.count_cons, List.count_nil]
      simp only [beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [itvBit, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
        List.count_cons, List.count_nil]
      simp only [beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
      omega
    · simp [itvBit, ghostSum]
    · intro j hj
      have hj' : j = 0 ∨ j = 1 := by
        have : j ≤ 1 := by simpa using hj
        omega
      rcases hj' with rfl | rfl
      · simp only [itvBit, Bool.false_eq_true, ↓reduceIte, List.take_zero, List.count_nil]
        omega
      · simp only [itvBit, Bool.false_eq_true, ↓reduceIte, List.take_succ_cons, List.take_zero,
          List.count_cons, List.count_nil]
        simp only [beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
        omega
  | true =>
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
    · simp only [itvBit, ↓reduceIte, List.length_cons, List.length_nil, List.count_cons,
        List.count_nil, beq_self_eq_true]
      omega
    · simp only [itvBit, ↓reduceIte, List.length_cons, List.length_nil, List.count_cons,
        List.count_nil, beq_self_eq_true]
      omega
    · simp only [itvBit, ↓reduceIte, ghostSum, ghostMul, List.length_cons, List.length_nil]
      omega
    · intro j hj
      have hj' : j = 0 ∨ j = 1 := by
        have : j ≤ 1 := by simpa using hj
        omega
      rcases hj' with rfl | rfl
      · simp only [itvBit, ↓reduceIte, List.take_zero, List.count_nil]
        omega
      · simp only [itvBit, ↓reduceIte, List.take_succ_cons, List.take_zero, List.count_cons,
          List.count_nil, beq_self_eq_true]
        omega

theorem itvCat_sound (P : ℕ) (s t : Itv) (u v : List Bool) (hu : s.Sound P u)
    (hv : t.Sound P v) : (itvCat P s t).Sound P (u ++ v) := by
  obtain ⟨hS, hK, hlo, hhi, hgam, hpm⟩ := hu
  obtain ⟨hS', hK', hlo', hhi', hgam', hpm'⟩ := hv
  have hP : 0 < 2 ^ P := Nat.pos_of_ne_zero (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [itvCat, hS, hS']
  · simp [itvCat, hK, hK']
  · simp only [itvCat, List.length_append, List.count_append, pow_add]
    apply div_mul_le_of _ _ _ _ hP
    calc s.lo * t.lo * (2 ^ u.length * 2 ^ v.length)
        = s.lo * 2 ^ u.length * (t.lo * 2 ^ v.length) := by ring
      _ ≤ 3 ^ u.count true * 2 ^ P * (3 ^ v.count true * 2 ^ P) := Nat.mul_le_mul hlo hlo'
      _ = 3 ^ u.count true * 3 ^ v.count true * 2 ^ P * 2 ^ P := by ring
  · simp only [itvCat, List.length_append, List.count_append, pow_add]
    apply le_succ_div_mul_of _ _ _ _ hP
    calc 3 ^ u.count true * 3 ^ v.count true * 2 ^ P * 2 ^ P
        = 3 ^ u.count true * 2 ^ P * (3 ^ v.count true * 2 ^ P) := by ring
      _ ≤ s.hi * 2 ^ u.length * (t.hi * 2 ^ v.length) := Nat.mul_le_mul hhi hhi'
      _ = s.hi * t.hi * (2 ^ u.length * 2 ^ v.length) := by ring
  · simp only [itvCat, List.length_append, ghostSum_append, pow_add]
    have h1 : t.lo * s.gam / 2 ^ P * (2 ^ u.length * 2 ^ v.length) ≤
        3 ^ v.count true * ghostSum u * 2 ^ P := by
      apply div_mul_le_of _ _ _ _ hP
      calc t.lo * s.gam * (2 ^ u.length * 2 ^ v.length)
          = t.lo * 2 ^ v.length * (s.gam * 2 ^ u.length) := by ring
        _ ≤ 3 ^ v.count true * 2 ^ P * (ghostSum u * 2 ^ P) := Nat.mul_le_mul hlo' hgam
        _ = 3 ^ v.count true * ghostSum u * 2 ^ P * 2 ^ P := by ring
    have h2 : t.gam * (2 ^ u.length * 2 ^ v.length) ≤ 2 ^ u.length * ghostSum v * 2 ^ P := by
      calc t.gam * (2 ^ u.length * 2 ^ v.length)
          = 2 ^ u.length * (t.gam * 2 ^ v.length) := by ring
        _ ≤ 2 ^ u.length * (ghostSum v * 2 ^ P) := Nat.mul_le_mul_left _ hgam'
        _ = 2 ^ u.length * ghostSum v * 2 ^ P := by ring
    calc (t.lo * s.gam / 2 ^ P + t.gam) * (2 ^ u.length * 2 ^ v.length)
        = t.lo * s.gam / 2 ^ P * (2 ^ u.length * 2 ^ v.length) +
            t.gam * (2 ^ u.length * 2 ^ v.length) := by ring
      _ ≤ 3 ^ v.count true * ghostSum u * 2 ^ P + 2 ^ u.length * ghostSum v * 2 ^ P :=
        Nat.add_le_add h1 h2
      _ = (3 ^ v.count true * ghostSum u + 2 ^ u.length * ghostSum v) * 2 ^ P := by ring
  · intro j hj
    by_cases hju : j ≤ u.length
    · rw [List.take_append_of_le_length hju]
      exact le_trans (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) (hpm j hju)
    · have hju' : u.length ≤ j := by omega
      have hjv : j - u.length ≤ v.length := by
        rw [List.length_append] at hj
        omega
      rw [List.take_append, List.take_of_length_le hju', List.count_append]
      have hj2 : (2 : ℕ) ^ j = 2 ^ u.length * 2 ^ (j - u.length) := by
        rw [← pow_add]
        congr 1
        omega
      refine le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)) ?_
      apply div_mul_le_of _ _ _ _ hP
      rw [hj2, pow_add]
      calc s.lo * t.pmin * (2 ^ u.length * 2 ^ (j - u.length))
          = s.lo * 2 ^ u.length * (t.pmin * 2 ^ (j - u.length)) := by ring
        _ ≤ 3 ^ u.count true * 2 ^ P *
            (3 ^ (v.take (j - u.length)).count true * 2 ^ P) :=
          Nat.mul_le_mul hlo (hpm' _ hjv)
        _ = 3 ^ u.count true * 3 ^ (v.take (j - u.length)).count true * 2 ^ P * 2 ^ P := by
          ring

private theorem forall₂_getD {α β : Type} (R : α → β → Prop) (l₁ : List α) (l₂ : List β)
    (h : List.Forall₂ R l₁ l₂) (d₁ : α) (d₂ : β) (hd : R d₁ d₂) (i : ℕ) :
    R (l₁.getD i d₁) (l₂.getD i d₂) := by
  induction h generalizing i with
  | nil => simpa using hd
  | cons hab _ ih =>
    cases i with
    | zero => simpa using hab
    | succ i => simpa using ih i

/-- **Soundness of the interval evaluator.** -/
theorem runItv_sound (P : ℕ) (p : List Ins) (env : List Itv) (envW : List (List Bool))
    (h : List.Forall₂ (Itv.Sound P) env envW) :
    List.Forall₂ (Itv.Sound P) (runItv P p env) (runWords p envW) := by
  induction p generalizing env envW with
  | nil => exact h
  | cons ins p ih =>
    cases ins with
    | bit b =>
      simp only [runItv, runWords]
      exact ih _ _ (List.Forall₂.cons (itvBit_sound P b) h)
    | cat i j =>
      simp only [runItv, runWords]
      refine ih _ _ (List.Forall₂.cons (itvCat_sound P _ _ _ _ ?_ ?_) h)
      · exact forall₂_getD _ _ _ h _ _ (itvNil_sound P) i
      · exact forall₂_getD _ _ _ h _ _ (itvNil_sound P) j

/-- The summary computed for the word of a program. -/
def slpItv (P : ℕ) (p : List Ins) : Itv := (runItv P p []).headD (itvNil P)

theorem slpItv_sound (P : ℕ) (p : List Ins) : (slpItv P p).Sound P (slpWord p) := by
  have h := runItv_sound P p [] [] List.Forall₂.nil
  unfold slpItv slpWord
  generalize runItv P p [] = a at h ⊢
  generalize runWords p [] = b at h ⊢
  cases h with
  | nil => simpa using itvNil_sound P
  | cons hab _ => simpa using hab

/-! ## 2. From a summary to a floor on every state of the cycle -/

/-- The state reached after `j ≤ S` steps of the cycle of `3n + D` through `C(w)`:
`2 ^ j * z_j = 3 ^ k_j * C(w) + C(w[0..j)) * D`. -/
theorem ghost_cycle_state (w : List Bool) (h : 3 ^ w.count true < 2 ^ w.length) (j : ℕ)
    (hj : j ≤ w.length) :
    2 ^ j * (ghostStep (2 ^ w.length - 3 ^ w.count true))^[j] (ghostSum w) =
      3 ^ (w.take j).count true * ghostSum w +
        ghostSum (w.take j) * (2 ^ w.length - 3 ^ w.count true) := by
  obtain ⟨hq, htr⟩ := ghostCycle_of_word w h
  have hsplit : ghostTrace (2 ^ w.length - 3 ^ w.count true) (w.take j ++ w.drop j)
      (ghostSum w) (ghostSum w) := by
    rw [List.take_append_drop]
    exact htr
  obtain ⟨z, h1, _⟩ := (ghostTrace_append _ _ _ _ _).mp hsplit
  have hit := ghostTrace_iterate _ _ _ _ h1
  have heq := ghostTrace_equation _ hq _ _ _ h1
  rw [List.length_take, Nat.min_eq_left hj] at hit heq
  rw [hit]
  exact heq

/-- The cycle of `3n + D` through `C(w)` has period `S`. -/
theorem ghost_cycle_periodic (w : List Bool) (h : 3 ^ w.count true < 2 ^ w.length) (j : ℕ) :
    (ghostStep (2 ^ w.length - 3 ^ w.count true))^[j] (ghostSum w) =
      (ghostStep (2 ^ w.length - 3 ^ w.count true))^[j % w.length] (ghostSum w) := by
  obtain ⟨_, htr⟩ := ghostCycle_of_word w h
  have hper := ghostTrace_iterate _ _ _ _ htr
  conv_lhs => rw [← Nat.mod_add_div j w.length]
  rw [Function.iterate_add_apply, iterate_period_mul _ _ _ hper]

/-- **Floor from a sound summary.**  If `hi < 2 ^ P` and
`F * 2 ^ P * (2 ^ P - lo) ≤ pmin * gam`, then `3 ^ K < 2 ^ S` and for every prefix length `j`,
`F * D * 2 ^ j ≤ 3 ^ k_j * C(w)`. -/
theorem floor_of_sound (P F : ℕ) (t : Itv) (w : List Bool) (h : t.Sound P w)
    (hhi : t.hi < 2 ^ P) (hchk : F * 2 ^ P * (2 ^ P - t.lo) ≤ t.pmin * t.gam) :
    3 ^ w.count true < 2 ^ w.length ∧
      ∀ j ≤ w.length, F * (2 ^ w.length - 3 ^ w.count true) * 2 ^ j ≤
        3 ^ (w.take j).count true * ghostSum w := by
  obtain ⟨_, _, hlo, hhi', hgam, hpm⟩ := h
  have hP : 0 < 2 ^ P := Nat.pos_of_ne_zero (by positivity)
  have hS : 0 < 2 ^ w.length := Nat.pos_of_ne_zero (by positivity)
  have hlt : 3 ^ w.count true < 2 ^ w.length := by
    have h1 : 3 ^ w.count true * 2 ^ P < 2 ^ w.length * 2 ^ P := by
      calc 3 ^ w.count true * 2 ^ P ≤ t.hi * 2 ^ w.length := hhi'
        _ < 2 ^ P * 2 ^ w.length := Nat.mul_lt_mul_of_pos_right hhi hS
        _ = 2 ^ w.length * 2 ^ P := Nat.mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_right h1
  refine ⟨hlt, fun j hj => ?_⟩
  have hD : (2 ^ w.length - 3 ^ w.count true) * 2 ^ P ≤ (2 ^ P - t.lo) * 2 ^ w.length := by
    rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm (2 ^ P) (2 ^ w.length)]
    exact Nat.sub_le_sub_left hlo _
  have key : F * (2 ^ w.length - 3 ^ w.count true) * 2 ^ j * (2 ^ P * 2 ^ P) ≤
      3 ^ (w.take j).count true * ghostSum w * (2 ^ P * 2 ^ P) := by
    calc F * (2 ^ w.length - 3 ^ w.count true) * 2 ^ j * (2 ^ P * 2 ^ P)
        = F * 2 ^ P * ((2 ^ w.length - 3 ^ w.count true) * 2 ^ P) * 2 ^ j := by ring
      _ ≤ F * 2 ^ P * ((2 ^ P - t.lo) * 2 ^ w.length) * 2 ^ j :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD)
      _ = F * 2 ^ P * (2 ^ P - t.lo) * (2 ^ w.length * 2 ^ j) := by ring
      _ ≤ t.pmin * t.gam * (2 ^ w.length * 2 ^ j) := Nat.mul_le_mul_right _ hchk
      _ = t.pmin * 2 ^ j * (t.gam * 2 ^ w.length) := by ring
      _ ≤ 3 ^ (w.take j).count true * 2 ^ P * (ghostSum w * 2 ^ P) :=
        Nat.mul_le_mul (hpm j hj) hgam
      _ = 3 ^ (w.take j).count true * ghostSum w * (2 ^ P * 2 ^ P) := by ring
  exact Nat.le_of_mul_le_mul_right key (Nat.mul_pos hP hP)

/-- **Every state of the rational cycle is at least `F`.**  Under the hypotheses of
`floor_of_sound`, every iterate of `3n + D` from `C(w)` is at least `F * D`; dividing by `D`,
every state of the rational `3n + 1` cycle with word `w` is at least `F`. -/
theorem cycle_floor_of_sound (P F : ℕ) (t : Itv) (w : List Bool) (h : t.Sound P w)
    (hhi : t.hi < 2 ^ P) (hchk : F * 2 ^ P * (2 ^ P - t.lo) ≤ t.pmin * t.gam) :
    3 ^ w.count true < 2 ^ w.length ∧
      ∀ j, F * (2 ^ w.length - 3 ^ w.count true) ≤
        (ghostStep (2 ^ w.length - 3 ^ w.count true))^[j] (ghostSum w) := by
  obtain ⟨hlt, hfl⟩ := floor_of_sound P F t w h hhi hchk
  refine ⟨hlt, fun j => ?_⟩
  have hS : 0 < w.length := by
    by_contra h0
    have : w.length = 0 := by omega
    rw [this] at hlt
    have : 0 < 3 ^ w.count true := Nat.pos_of_ne_zero (by positivity)
    omega
  rw [ghost_cycle_periodic w hlt j]
  have hj : j % w.length ≤ w.length := (Nat.mod_lt j hS).le
  have hst := ghost_cycle_state w hlt _ hj
  have h1 := hfl _ hj
  have h2 : F * (2 ^ w.length - 3 ^ w.count true) * 2 ^ (j % w.length) ≤
      2 ^ (j % w.length) *
        (ghostStep (2 ^ w.length - 3 ^ w.count true))^[j % w.length] (ghostSum w) := by
    rw [hst]
    exact le_trans h1 (Nat.le_add_right _ _)
  rw [Nat.mul_comm (2 ^ (j % w.length))] at h2
  exact Nat.le_of_mul_le_mul_right h2 (Nat.pos_of_ne_zero (by positivity))

/-- The same floor for a hypothetical integer cycle of `3n + 1` with word `w`: every state is
at least `F`. -/
theorem integer_cycle_floor_of_sound (P F : ℕ) (t : Itv) (w : List Bool) (h : t.Sound P w)
    (hhi : t.hi < 2 ^ P) (hchk : F * 2 ^ P * (2 ^ P - t.lo) ≤ t.pmin * t.gam)
    (x : ℕ) (htr : ghostTrace 1 w x x) (j : ℕ) (hj : j ≤ w.length) :
    F ≤ (ghostStep 1)^[j] x := by
  obtain ⟨hlt, hfl⟩ := floor_of_sound P F t w h hhi hchk
  have heq := ghostTrace_equation 1 (by decide) w x x htr
  have hC : ghostSum w = (2 ^ w.length - 3 ^ w.count true) * x := by
    rw [Nat.sub_mul]
    omega
  have hsplit : ghostTrace 1 (w.take j ++ w.drop j) x x := by
    rw [List.take_append_drop]
    exact htr
  obtain ⟨z, h1, _⟩ := (ghostTrace_append _ _ _ _ _).mp hsplit
  have hit := ghostTrace_iterate _ _ _ _ h1
  have hz := ghostTrace_equation 1 (by decide) _ _ _ h1
  rw [List.length_take, Nat.min_eq_left hj] at hit hz
  rw [hit]
  have hDpos : 0 < 2 ^ w.length - 3 ^ w.count true := by omega
  have h2 := hfl j hj
  rw [hC] at h2
  have h3 : F * ((2 ^ w.length - 3 ^ w.count true) * 2 ^ j) ≤
      z * ((2 ^ w.length - 3 ^ w.count true) * 2 ^ j) := by
    calc F * ((2 ^ w.length - 3 ^ w.count true) * 2 ^ j)
        = F * (2 ^ w.length - 3 ^ w.count true) * 2 ^ j := by ring
      _ ≤ 3 ^ (w.take j).count true * ((2 ^ w.length - 3 ^ w.count true) * x) := h2
      _ = (2 ^ w.length - 3 ^ w.count true) * (3 ^ (w.take j).count true * x) := by ring
      _ ≤ (2 ^ w.length - 3 ^ w.count true) * (2 ^ j * z) := by
        apply Nat.mul_le_mul_left
        rw [hz]
        exact Nat.le_add_right _ _
      _ = z * ((2 ^ w.length - 3 ^ w.count true) * 2 ^ j) := by ring
  exact Nat.le_of_mul_le_mul_right h3
    (Nat.mul_pos hDpos (Nat.pos_of_ne_zero (by positivity)))

/-- The decidable floor check on a program: exact signature `(K, S)`, `hi < 2 ^ P`, and
`F * 2 ^ P * (2 ^ P - lo) ≤ pmin * gam`. -/
def itvCheck (P F S K : ℕ) (p : List Ins) : Bool :=
  let t := slpItv P p
  t.S == S && t.K == K && decide (t.hi < 2 ^ P) &&
    decide (F * 2 ^ P * (2 ^ P - t.lo) ≤ t.pmin * t.gam)

/-- **Kernel-checkable floor of a straight-line word.**  If `itvCheck P F S K p` evaluates to
`true`, the word of `p` has length `S`, `K` odd steps, `3 ^ K < 2 ^ S`, and every state of the
cycle of `3n + (2 ^ S - 3 ^ K)` through `C(w)` is at least `F * (2 ^ S - 3 ^ K)`. -/
theorem slp_floor (P F S K : ℕ) (p : List Ins) (h : itvCheck P F S K p = true) :
    (slpWord p).length = S ∧ (slpWord p).count true = K ∧ 3 ^ K < 2 ^ S ∧
      ∀ j, F * (2 ^ S - 3 ^ K) ≤ (ghostStep (2 ^ S - 3 ^ K))^[j] (ghostSum (slpWord p)) := by
  simp only [itvCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hS, hK⟩, hhi⟩, hchk⟩ := h
  have hs := slpItv_sound P p
  have hS' : (slpWord p).length = S := by rw [← hS]; exact hs.1.symm
  have hK' : (slpWord p).count true = K := by rw [← hK]; exact hs.2.1.symm
  have hmain := cycle_floor_of_sound P F _ _ hs hhi hchk
  rw [hS', hK'] at hmain
  exact ⟨hS', hK', hmain.1, hmain.2⟩

/-- **The Bařina floor, kernel-checkable.**  `itvCheck P (2 ^ 71) S K p = true` proves that the
rational `3n + 1` cycle of the word of `p` has every state at least `2 ^ 71`: all iterates of
`3n + D` from `C(w)` are at least `2 ^ 71 * D`, `D = 2 ^ S - 3 ^ K > 0`. -/
theorem slp_floor_ge_two_pow_71 (P S K : ℕ) (p : List Ins)
    (h : itvCheck P (2 ^ 71) S K p = true) :
    (slpWord p).length = S ∧ (slpWord p).count true = K ∧ 3 ^ K < 2 ^ S ∧
      ∀ j, 2 ^ 71 * (2 ^ S - 3 ^ K) ≤
        (ghostStep (2 ^ S - 3 ^ K))^[j] (ghostSum (slpWord p)) :=
  slp_floor P (2 ^ 71) S K p h

/-- If moreover `w` closes an integer `3n + 1` cycle, all its states are at least `2 ^ 71`. -/
theorem slp_integer_cycle_ge_two_pow_71 (P S K : ℕ) (p : List Ins)
    (h : itvCheck P (2 ^ 71) S K p = true) (x : ℕ) (htr : ghostTrace 1 (slpWord p) x x)
    (j : ℕ) (hj : j ≤ (slpWord p).length) : 2 ^ 71 ≤ (ghostStep 1)^[j] x := by
  simp only [itvCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨_, _⟩, hhi⟩, hchk⟩ := h
  exact integer_cycle_floor_of_sound P (2 ^ 71) _ _ (slpItv_sound P p) hhi hchk x htr j hj

/-- Sharp two-sided size of the denominator from a summary: a decidable check that
`2 ^ (S - e) ≤ 2 ^ S - 3 ^ K ≤ 2 ^ (S - f)`. -/
def itvGapCheck (P e f S K : ℕ) (p : List Ins) : Bool :=
  let t := slpItv P p
  t.S == S && t.K == K && decide (e ≤ P) && decide (e ≤ S) && decide (f ≤ P) && decide (f ≤ S) &&
    decide (2 ^ (P - e) + t.hi ≤ 2 ^ P) && decide (2 ^ P ≤ t.lo + 2 ^ (P - f))

/-- **Kernel-checkable enclosure of `2 ^ S - 3 ^ K`** at the signature of a straight-line
word: `2 ^ (S - e) + 3 ^ K ≤ 2 ^ S ≤ 3 ^ K + 2 ^ (S - f)`. -/
theorem slp_denominator_enclosure (P e f S K : ℕ) (p : List Ins)
    (h : itvGapCheck P e f S K p = true) :
    2 ^ (S - e) + 3 ^ K ≤ 2 ^ S ∧ 2 ^ S ≤ 3 ^ K + 2 ^ (S - f) := by
  simp only [itvGapCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hS, hK⟩, heP⟩, heS⟩, hfP⟩, hfS⟩, hhi⟩, hlo⟩ := h
  obtain ⟨hS', hK', hlo', hhi', _, _⟩ := slpItv_sound P p
  rw [← hS', ← hK', hS, hK] at hlo' hhi'
  have hP : 0 < 2 ^ P := Nat.pos_of_ne_zero (by positivity)
  have e1 : 2 ^ (S - e) * 2 ^ P = 2 ^ (P - e) * 2 ^ S := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have e2 : 2 ^ (S - f) * 2 ^ P = 2 ^ (P - f) * 2 ^ S := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hP
    calc (2 ^ (S - e) + 3 ^ K) * 2 ^ P = 2 ^ (P - e) * 2 ^ S + 3 ^ K * 2 ^ P := by
          rw [Nat.add_mul, e1]
      _ ≤ 2 ^ (P - e) * 2 ^ S + (slpItv P p).hi * 2 ^ S := Nat.add_le_add_left hhi' _
      _ = (2 ^ (P - e) + (slpItv P p).hi) * 2 ^ S := by ring
      _ ≤ 2 ^ P * 2 ^ S := Nat.mul_le_mul_right _ hhi
      _ = 2 ^ S * 2 ^ P := Nat.mul_comm _ _
  · apply Nat.le_of_mul_le_mul_right _ hP
    calc 2 ^ S * 2 ^ P = 2 ^ P * 2 ^ S := Nat.mul_comm _ _
      _ ≤ ((slpItv P p).lo + 2 ^ (P - f)) * 2 ^ S := Nat.mul_le_mul_right _ hlo
      _ = (slpItv P p).lo * 2 ^ S + 2 ^ (P - f) * 2 ^ S := by ring
      _ ≤ 3 ^ K * 2 ^ P + 2 ^ (P - f) * 2 ^ S := Nat.add_le_add_right hlo' _
      _ = (3 ^ K + 2 ^ (S - f)) * 2 ^ P := by rw [Nat.add_mul, e2]

/-! ## 3. Kernel-certified floors at the Bařina scale

All programs below are straight-line words of the convergents `n = 23, 25, 27` of `log₂ 3`
(`K > 10 ^ 11`).  The floors are proved by `slp_floor` with `P = 256`; nothing is expanded. -/

/-- **Wave 12E's three knapsack witnesses clear `2 ^ 71`.**  The floor certificates that
Wave 12E left in Python are now kernel-checked: every state of the rational cycle of
`progN27`, `progN23G4`, `progN27G4` is at least `2 ^ 87`, `2 ^ 74`, `2 ^ 87`. -/
theorem barina_wave12_witness_floors :
    (3 ^ 11571718688839 < 2 ^ 18340740190704 ∧
      ∀ j, 2 ^ 87 * (2 ^ 18340740190704 - 3 ^ 11571718688839) ≤
        (ghostStep (2 ^ 18340740190704 - 3 ^ 11571718688839))^[j]
          (ghostSum (slpWord progN27))) ∧
    (3 ^ 550112181248 < 2 ^ 871907178468 ∧
      ∀ j, 2 ^ 74 * (2 ^ 871907178468 - 3 ^ 550112181248) ≤
        (ghostStep (2 ^ 871907178468 - 3 ^ 550112181248))^[j]
          (ghostSum (slpWord progN23G4))) ∧
    (3 ^ 46286874755356 < 2 ^ 73362960762816 ∧
      ∀ j, 2 ^ 87 * (2 ^ 73362960762816 - 3 ^ 46286874755356) ≤
        (ghostStep (2 ^ 73362960762816 - 3 ^ 46286874755356))^[j]
          (ghostSum (slpWord progN27G4))) := by
  have h1 := slp_floor 256 (2 ^ 87) 18340740190704 11571718688839 progN27 (by decide +kernel)
  have h2 := slp_floor 256 (2 ^ 74) 871907178468 550112181248 progN23G4 (by decide +kernel)
  have h3 := slp_floor 256 (2 ^ 87) 73362960762816 46286874755356 progN27G4
    (by decide +kernel)
  exact ⟨⟨h1.2.2.1, h1.2.2.2⟩, ⟨h2.2.2.1, h2.2.2.2⟩, ⟨h3.2.2.1, h3.2.2.2⟩⟩

/-- The standard (mechanical) word of the convergent `n = 23`. -/
private noncomputable def progW23 : List Ins := [
  .bit true, .bit false, .cat 1 0, .cat 0 2, .cat 0 0, .cat 0 2, .cat 0 0, .cat 0 3,
  .cat 0 0, .cat 1 0, .cat 0 4, .cat 0 3, .cat 0 0, .cat 0 0, .cat 2 0, .cat 0 4,
  .cat 0 0, .cat 0 5, .cat 0 0, .cat 1 0, .cat 1 1, .cat 1 0, .cat 1 1, .cat 0 0,
  .cat 2 0, .cat 0 9, .cat 0 0, .cat 0 9, .cat 0 0, .cat 0 3, .cat 0 2, .cat 0 1,
  .cat 0 0, .cat 1 0, .cat 1 1, .cat 1 0, .cat 1 1, .cat 0 0, .cat 2 0, .cat 1 1,
  .cat 1 0, .cat 0 10, .cat 0 10, .cat 0 0, .cat 0 0, .cat 0 3, .cat 0 0, .cat 1 0,
  .cat 0 5, .cat 0 3, .cat 0 1, .cat 0 0, .cat 1 0, .cat 1 1, .cat 1 0, .cat 1 1,
  .cat 1 0, .cat 0 7, .cat 0 7, .cat 0 0, .cat 0 0, .cat 0 0, .cat 3 0, .cat 0 5,
  .cat 0 0, .cat 0 6]

/-- The standard word of the convergent `n = 25`. -/
private noncomputable def progW25 : List Ins := [
  .bit true, .bit false, .cat 1 0, .cat 0 2, .cat 0 0, .cat 0 2, .cat 0 0, .cat 0 3,
  .cat 0 0, .cat 1 0, .cat 0 4, .cat 0 3, .cat 0 0, .cat 0 0, .cat 2 0, .cat 0 4,
  .cat 0 0, .cat 0 5, .cat 0 0, .cat 1 0, .cat 1 1, .cat 1 0, .cat 1 1, .cat 0 0,
  .cat 2 0, .cat 0 9, .cat 0 0, .cat 0 9, .cat 0 0, .cat 0 3, .cat 0 2, .cat 0 1,
  .cat 0 0, .cat 1 0, .cat 1 1, .cat 1 0, .cat 1 1, .cat 0 0, .cat 2 0, .cat 1 1,
  .cat 1 0, .cat 0 10, .cat 0 10, .cat 0 0, .cat 0 0, .cat 0 3, .cat 0 0, .cat 1 0,
  .cat 0 5, .cat 0 3, .cat 0 1, .cat 0 0, .cat 1 0, .cat 1 1, .cat 1 0, .cat 1 1,
  .cat 1 0, .cat 0 7, .cat 0 7, .cat 0 0, .cat 0 0, .cat 0 0, .cat 3 0, .cat 0 5,
  .cat 0 0, .cat 0 6, .cat 0 0, .cat 0 0, .cat 2 0, .cat 0 5, .cat 0 0, .cat 1 0,
  .cat 1 1, .cat 1 0, .cat 0 8]

/-- The standard word of the convergent `n = 27`. -/
private noncomputable def progW27 : List Ins := [
  .bit true, .bit false, .cat 1 0, .cat 0 2, .cat 0 0, .cat 0 2, .cat 0 0, .cat 0 3,
  .cat 0 0, .cat 1 0, .cat 0 4, .cat 0 3, .cat 0 0, .cat 0 0, .cat 2 0, .cat 0 4,
  .cat 0 0, .cat 0 5, .cat 0 0, .cat 1 0, .cat 1 1, .cat 1 0, .cat 1 1, .cat 0 0,
  .cat 2 0, .cat 0 9, .cat 0 0, .cat 0 9, .cat 0 0, .cat 0 3, .cat 0 2, .cat 0 1,
  .cat 0 0, .cat 1 0, .cat 1 1, .cat 1 0, .cat 1 1, .cat 0 0, .cat 2 0, .cat 1 1,
  .cat 1 0, .cat 0 10, .cat 0 10, .cat 0 0, .cat 0 0, .cat 0 3, .cat 0 0, .cat 1 0,
  .cat 0 5, .cat 0 3, .cat 0 1, .cat 0 0, .cat 1 0, .cat 1 1, .cat 1 0, .cat 1 1,
  .cat 1 0, .cat 0 7, .cat 0 7, .cat 0 0, .cat 0 0, .cat 0 0, .cat 3 0, .cat 0 5,
  .cat 0 0, .cat 0 6, .cat 0 0, .cat 0 0, .cat 2 0, .cat 0 5, .cat 0 0, .cat 1 0,
  .cat 1 1, .cat 1 0, .cat 0 8, .cat 0 5, .cat 0 1]

/-- **Kernel-proved size of `2 ^ S - 3 ^ K` at the convergents `n = 23, 25, 27`:**
`2 ^ (S - 41) ≤ D ≤ 2 ^ (S - 40)`, `2 ^ (S - 44) ≤ D ≤ 2 ^ (S - 43)`,
`2 ^ (S - 47) ≤ D ≤ 2 ^ (S - 46)` (in additive form). -/
theorem barina_denominator_enclosures :
    (2 ^ (217976794617 - 41) + 3 ^ 137528045312 ≤ 2 ^ 217976794617 ∧
      2 ^ 217976794617 ≤ 3 ^ 137528045312 + 2 ^ (217976794617 - 40)) ∧
    (2 ^ (8573543875303 - 44) + 3 ^ 5409303924479 ≤ 2 ^ 8573543875303 ∧
      2 ^ 8573543875303 ≤ 3 ^ 5409303924479 + 2 ^ (8573543875303 - 43)) ∧
    (2 ^ (18340740190704 - 47) + 3 ^ 11571718688839 ≤ 2 ^ 18340740190704 ∧
      2 ^ 18340740190704 ≤ 3 ^ 11571718688839 + 2 ^ (18340740190704 - 46)) :=
  ⟨slp_denominator_enclosure 256 41 40 217976794617 137528045312 progW23 (by decide +kernel),
    slp_denominator_enclosure 256 44 43 8573543875303 5409303924479 progW25 (by decide +kernel),
    slp_denominator_enclosure 256 47 46 18340740190704 11571718688839 progW27 (by decide +kernel)⟩

/-- **The mechanical words clear `2 ^ 71`:** every state of the rational cycle of the standard
word is at least `2 ^ 74` (`n = 23`), `2 ^ 84` (`n = 25`), `2 ^ 87` (`n = 27`). -/
theorem barina_standard_word_floors :
    (∀ j, 2 ^ 74 * (2 ^ 217976794617 - 3 ^ 137528045312) ≤
      (ghostStep (2 ^ 217976794617 - 3 ^ 137528045312))^[j] (ghostSum (slpWord progW23))) ∧
    (∀ j, 2 ^ 84 * (2 ^ 8573543875303 - 3 ^ 5409303924479) ≤
      (ghostStep (2 ^ 8573543875303 - 3 ^ 5409303924479))^[j] (ghostSum (slpWord progW25))) ∧
    (∀ j, 2 ^ 87 * (2 ^ 18340740190704 - 3 ^ 11571718688839) ≤
      (ghostStep (2 ^ 18340740190704 - 3 ^ 11571718688839))^[j] (ghostSum (slpWord progW27))) :=
  ⟨(slp_floor 256 (2 ^ 74) 217976794617 137528045312 progW23 (by decide +kernel)).2.2.2,
    (slp_floor 256 (2 ^ 84) 8573543875303 5409303924479 progW25 (by decide +kernel)).2.2.2,
    (slp_floor 256 (2 ^ 87) 18340740190704 11571718688839 progW27 (by decide +kernel)).2.2.2⟩

/-- Program for the `n = 27` multi-type word: the standard word of
`(K, S) = (11571718688839, 18340740190704)` with 25 switches of three types at 17 occurrences of
`W_5 = W_4^3 W_3`: 8 of type `(W_4, W_3)` (Wave 12E's transposition), 7 of the non-consecutive
type `(W_2, W_4)` and 10 of the non-consecutive type `(W_1, W_3)`. -/
private noncomputable def progN27Multi : List Ins := [
  .bit true, .bit false, .cat 1 0, .cat 0 2, .cat 0 0, .cat 1 1, .cat 0 3, .cat 2 0,
  .cat 0 5, .cat 2 2, .cat 0 6, .cat 7 0, .cat 3 0, .cat 2 6, .cat 1 0, .cat 0 4,
  .cat 9 9, .cat 6 13, .cat 1 0, .cat 12 8, .cat 1 0, .cat 0 10, .cat 6 0, .cat 12 12,
  .cat 13 0, .cat 0 18, .cat 0 15, .cat 4 0, .cat 21 21, .cat 18 25, .cat 1 0, .cat 20 24,
  .cat 1 0, .cat 0 22, .cat 6 0, .cat 0 8, .cat 0 10, .cat 33 33, .cat 0 31, .cat 0 36,
  .cat 36 29, .cat 1 0, .cat 35 31, .cat 1 0, .cat 0 33, .cat 24 34, .cat 1 0, .cat 32 36,
  .cat 1 0, .cat 45 45, .cat 0 43, .cat 0 48, .cat 41 48, .cat 1 0, .cat 43 47, .cat 1 0,
  .cat 0 45, .cat 8 0, .cat 14 47, .cat 1 0, .cat 56 56, .cat 0 54, .cat 0 59, .cat 52 59,
  .cat 1 0, .cat 58 54, .cat 1 0, .cat 7 0, .cat 31 0, .cat 36 58, .cat 1 0, .cat 56 60,
  .cat 45 45, .cat 1 0, .cat 67 67, .cat 71 64, .cat 1 0, .cat 70 66, .cat 1 0, .cat 0 68,
  .cat 6 0, .cat 2 70, .cat 1 0, .cat 0 68, .cat 5 73, .cat 29 74, .cat 1 0, .cat 72 76,
  .cat 1 0, .cat 62 62, .cat 1 0, .cat 0 65, .cat 8 0, .cat 0 66, .cat 23 0, .cat 68 68,
  .cat 0 0, .cat 70 0, .cat 0 72, .cat 0 0, .cat 0 73, .cat 0 0, .cat 0 0, .cat 2 0,
  .cat 1 1, .cat 0 0, .cat 2 0, .cat 12 0, .cat 0 9, .cat 8 8, .cat 9 0, .cat 1 1,
  .cat 1 0, .cat 1 1, .cat 0 0, .cat 2 0, .cat 0 17, .cat 8 0, .cat 0 17, .cat 2 2,
  .cat 0 19, .cat 2 0, .cat 0 5, .cat 0 2, .cat 3 3, .cat 0 8, .cat 2 0, .cat 1 6,
  .cat 0 2, .cat 0 0, .cat 0 0, .cat 1 0, .cat 1 1, .cat 0 0, .cat 2 0, .cat 1 1,
  .cat 1 0, .cat 10 0, .cat 0 10, .cat 0 10, .cat 11 11, .cat 12 0, .cat 1 1, .cat 1 0,
  .cat 1 1, .cat 0 0, .cat 2 0, .cat 1 1, .cat 1 0, .cat 0 21, .cat 0 21, .cat 0 0,
  .cat 1 0, .cat 13 0, .cat 0 4, .cat 4 4, .cat 0 0, .cat 0 7, .cat 0 0, .cat 4 0,
  .cat 0 9, .cat 0 3, .cat 4 4, .cat 5 0, .cat 0 13, .cat 3 0, .cat 1 8, .cat 0 2,
  .cat 0 0, .cat 0 0, .cat 1 0, .cat 1 1, .cat 1 0, .cat 7 0, .cat 0 7, .cat 0 7,
  .cat 8 8, .cat 9 0, .cat 1 1, .cat 1 0, .cat 1 1, .cat 1 0, .cat 0 15, .cat 0 15,
  .cat 0 0, .cat 0 0, .cat 0 0, .cat 11 0, .cat 0 5, .cat 5 5, .cat 0 0, .cat 0 0,
  .cat 8 0, .cat 0 10, .cat 5 0, .cat 0 11, .cat 2 2, .cat 0 13, .cat 0 0, .cat 0 0,
  .cat 4 0, .cat 0 7, .cat 4 4, .cat 0 0, .cat 6 0, .cat 0 11, .cat 0 0, .cat 0 0,
  .cat 1 0, .cat 7 0, .cat 0 12, .cat 0 5, .cat 6 6, .cat 7 0, .cat 1 1, .cat 1 0,
  .cat 0 18, .cat 5 0]

/-- **Multi-type switch witness at `n = 27` with a kernel-certified floor.**  The word has the
exact signature of the convergent (coprime, hence primitive), `M = 23 * 563 * 1907 * 18661`
(every prime below `2 ^ 30` of `2 ^ S - 3 ^ K`) divides both `C(w)` and `2 ^ S - 3 ^ K`, and
every state of its rational cycle is at least `2 ^ 71`. -/
theorem barina_n27_multi_switch_witness :
    (slpWord progN27Multi).length = 18340740190704 ∧
      (slpWord progN27Multi).count true = 11571718688839 ∧
      23 * 563 * 1907 * 18661 ∣ ghostSum (slpWord progN27Multi) ∧
      ((23 * 563 * 1907 * 18661 : ℕ) : ℤ) ∣ 2 ^ 18340740190704 - 3 ^ 11571718688839 ∧
      Nat.Coprime 11571718688839 18340740190704 ∧
      3 ^ 11571718688839 < 2 ^ 18340740190704 ∧
      ∀ j, 2 ^ 71 * (2 ^ 18340740190704 - 3 ^ 11571718688839) ≤
        (ghostStep (2 ^ 18340740190704 - 3 ^ 11571718688839))^[j]
          (ghostSum (slpWord progN27Multi)) := by
  have h := slp_certificate (23 * 563 * 1907 * 18661) 18340740190704 11571718688839
    292960922617 progN27Multi (by decide +kernel)
  have hf := slp_floor_ge_two_pow_71 256 18340740190704 11571718688839 progN27Multi
    (by decide +kernel)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, by decide +kernel, hf.2.2.1, hf.2.2.2⟩

/-- Program for the `n = 27` word switched at non-consecutive pairs only: 14 switches of type
`(W_2, W_4)` and 16 of type `(W_1, W_3)` at 21 occurrences of `W_5`. -/
private noncomputable def progN27NonConsec : List Ins := [
  .bit true, .bit false, .cat 1 0, .cat 0 2, .cat 0 0, .cat 1 1, .cat 0 3, .cat 2 0,
  .cat 0 5, .cat 2 2, .cat 0 6, .cat 7 0, .cat 3 0, .cat 2 6, .cat 1 0, .cat 0 4,
  .cat 5 5, .cat 6 0, .cat 0 11, .cat 0 8, .cat 4 0, .cat 17 17, .cat 0 15, .cat 0 20,
  .cat 13 20, .cat 1 0, .cat 15 19, .cat 1 0, .cat 0 17, .cat 8 0, .cat 2 19, .cat 1 0,
  .cat 17 21, .cat 1 0, .cat 0 15, .cat 15 15, .cat 21 25, .cat 1 0, .cat 10 27, .cat 1 0,
  .cat 33 33, .cat 30 37, .cat 1 0, .cat 32 36, .cat 1 0, .cat 0 34, .cat 6 0, .cat 0 28,
  .cat 13 0, .cat 21 38, .cat 1 0, .cat 23 40, .cat 37 41, .cat 1 0, .cat 39 43, .cat 1 0,
  .cat 28 45, .cat 1 0, .cat 13 47, .cat 1 0, .cat 0 45, .cat 41 41, .cat 0 0, .cat 43 0,
  .cat 0 45, .cat 4 0, .cat 21 55, .cat 1 0, .cat 17 0, .cat 41 58, .cat 25 59, .cat 1 0,
  .cat 44 61, .cat 1 0, .cat 29 63, .cat 1 0, .cat 61 65, .cat 1 0, .cat 0 50, .cat 0 14,
  .cat 0 60, .cat 12 0, .cat 17 17, .cat 0 63, .cat 0 0, .cat 0 0, .cat 0 0, .cat 0 0,
  .cat 2 0, .cat 7 0, .cat 0 25, .cat 7 7, .cat 8 0, .cat 1 1, .cat 1 0, .cat 1 1,
  .cat 0 0, .cat 2 0, .cat 0 33, .cat 8 0, .cat 0 16, .cat 2 2, .cat 0 18, .cat 2 0,
  .cat 0 5, .cat 0 2, .cat 3 3, .cat 0 8, .cat 2 0, .cat 1 6, .cat 0 2, .cat 0 0,
  .cat 0 0, .cat 1 0, .cat 1 1, .cat 0 0, .cat 2 0, .cat 1 1, .cat 1 0, .cat 10 0,
  .cat 0 10, .cat 0 10, .cat 11 11, .cat 12 0, .cat 1 1, .cat 1 0, .cat 1 1, .cat 0 0,
  .cat 2 0, .cat 1 1, .cat 1 0, .cat 0 21, .cat 0 21, .cat 0 0, .cat 1 0, .cat 13 0,
  .cat 0 4, .cat 4 4, .cat 0 0, .cat 0 7, .cat 0 0, .cat 4 0, .cat 0 9, .cat 0 3,
  .cat 4 4, .cat 5 0, .cat 0 13, .cat 3 0, .cat 1 8, .cat 0 2, .cat 0 0, .cat 0 0,
  .cat 1 0, .cat 1 1, .cat 1 0, .cat 7 0, .cat 0 7, .cat 0 7, .cat 8 8, .cat 9 0,
  .cat 1 1, .cat 1 0, .cat 1 1, .cat 1 0, .cat 0 15, .cat 0 15, .cat 0 0, .cat 0 0,
  .cat 0 0, .cat 11 0, .cat 0 5, .cat 5 5, .cat 0 0, .cat 0 0, .cat 8 0, .cat 0 10,
  .cat 5 0, .cat 0 11, .cat 2 2, .cat 0 13, .cat 0 0, .cat 0 0, .cat 4 0, .cat 0 7,
  .cat 4 4, .cat 0 0, .cat 6 0, .cat 0 11, .cat 0 0, .cat 0 0, .cat 1 0, .cat 7 0,
  .cat 0 12, .cat 0 5, .cat 6 6, .cat 7 0, .cat 1 1, .cat 1 0, .cat 0 18, .cat 5 0]

/-- **Non-consecutive switches alone suffice at `n = 27`.**  Same statement as
`barina_n27_multi_switch_witness` for a word that uses no consecutive `(W_4, W_3)` switch;
the floor is certified at `2 ^ 87`. -/
theorem barina_n27_nonconsecutive_witness :
    (slpWord progN27NonConsec).length = 18340740190704 ∧
      (slpWord progN27NonConsec).count true = 11571718688839 ∧
      23 * 563 * 1907 * 18661 ∣ ghostSum (slpWord progN27NonConsec) ∧
      ((23 * 563 * 1907 * 18661 : ℕ) : ℤ) ∣ 2 ^ 18340740190704 - 3 ^ 11571718688839 ∧
      ∀ j, 2 ^ 87 * (2 ^ 18340740190704 - 3 ^ 11571718688839) ≤
        (ghostStep (2 ^ 18340740190704 - 3 ^ 11571718688839))^[j]
          (ghostSum (slpWord progN27NonConsec)) := by
  have h := slp_certificate (23 * 563 * 1907 * 18661) 18340740190704 11571718688839
    292960922617 progN27NonConsec (by decide +kernel)
  have hf := slp_floor 256 (2 ^ 87) 18340740190704 11571718688839 progN27NonConsec
    (by decide +kernel)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hf.2.2.2⟩

/-- Program for the `n = 25`, `g = 2` word: two copies of the standard word of
`(5409303924479, 8573543875303)` with 112 switches (43, 36, 33 of the three types) at 70
occurrences of `W_5`, 35 in each copy. -/
private noncomputable def progN25G2Multi : List Ins := [
  .bit true, .bit false, .cat 1 0, .cat 0 2, .cat 0 0, .cat 1 1, .cat 0 3, .cat 2 0,
  .cat 0 5, .cat 2 2, .cat 0 6, .cat 0 7, .cat 3 0, .cat 2 6, .cat 1 0, .cat 0 4,
  .cat 5 5, .cat 6 0, .cat 0 11, .cat 0 8, .cat 4 0, .cat 14 14, .cat 11 18, .cat 1 0,
  .cat 17 13, .cat 1 0, .cat 0 15, .cat 6 0, .cat 8 8, .cat 1 0, .cat 0 11, .cat 27 27,
  .cat 0 25, .cat 0 30, .cat 23 30, .cat 1 0, .cat 29 25, .cat 1 0, .cat 0 27, .cat 0 19,
  .cat 2 29, .cat 1 0, .cat 0 22, .cat 36 36, .cat 40 33, .cat 1 0, .cat 39 35, .cat 1 0,
  .cat 0 37, .cat 6 0, .cat 0 31, .cat 20 0, .cat 26 41, .cat 1 0, .cat 16 43, .cat 35 0,
  .cat 0 36, .cat 53 53, .cat 0 51, .cat 0 56, .cat 56 49, .cat 1 0, .cat 55 51, .cat 1 0,
  .cat 0 53, .cat 8 0, .cat 0 46, .cat 0 19, .cat 20 57, .cat 49 0, .cat 50 50, .cat 51 0,
  .cat 2 0, .cat 69 69, .cat 0 67, .cat 0 72, .cat 72 65, .cat 1 0, .cat 67 71, .cat 1 0,
  .cat 7 0, .cat 13 0, .cat 0 62, .cat 29 0, .cat 64 64, .cat 37 74, .cat 1 0, .cat 0 67,
  .cat 50 77, .cat 1 0, .cat 0 71, .cat 53 80, .cat 0 72, .cat 45 82, .cat 1 0, .cat 0 75,
  .cat 89 89, .cat 86 93, .cat 1 0, .cat 88 92, .cat 1 0, .cat 0 90, .cat 6 0, .cat 0 84,
  .cat 13 0, .cat 25 94, .cat 1 0, .cat 23 0, .cat 82 97, .cat 89 0, .cat 0 90, .cat 47 100,
  .cat 1 0, .cat 0 93, .cat 0 13, .cat 95 95, .cat 96 0, .cat 37 106, .cat 1 0, .cat 0 99,
  .cat 0 72, .cat 6 0, .cat 0 102, .cat 15 0, .cat 104 104, .cat 45 114, .cat 1 0, .cat 0 107,
  .cat 64 117, .cat 1 0, .cat 0 111, .cat 116 120, .cat 112 112, .cat 0 0, .cat 2 0, .cat 0 116,
  .cat 5 0, .cat 89 126, .cat 1 0, .cat 15 0, .cat 60 129, .cat 121 0, .cat 0 122, .cat 63 132,
  .cat 1 0, .cat 0 125, .cat 0 98, .cat 99 136, .cat 128 0, .cat 0 129, .cat 112 139, .cat 1 0,
  .cat 0 132, .cat 0 105, .cat 7 0, .cat 0 135, .cat 16 0, .cat 77 146, .cat 0 138, .cat 133 148,
  .cat 1 0, .cat 141 141, .cat 1 0, .cat 0 144, .cat 149 153, .cat 145 145, .cat 0 0, .cat 2 0,
  .cat 0 149, .cat 5 0, .cat 0 150, .cat 14 0, .cat 152 152, .cat 0 0, .cat 154 0, .cat 0 156,
  .cat 0 0, .cat 0 157, .cat 0 0, .cat 0 0, .cat 0 0, .cat 0 0, .cat 10 0, .cat 0 7,
  .cat 6 6, .cat 7 0, .cat 1 1, .cat 1 0, .cat 1 1, .cat 0 0, .cat 2 0, .cat 0 15,
  .cat 8 0, .cat 0 15, .cat 2 2, .cat 0 17, .cat 2 0, .cat 0 5, .cat 0 2, .cat 3 3,
  .cat 0 8, .cat 2 0, .cat 1 6, .cat 0 2, .cat 0 0, .cat 0 0, .cat 1 0, .cat 1 1,
  .cat 0 0, .cat 2 0, .cat 1 1, .cat 1 0, .cat 10 0, .cat 0 10, .cat 0 10, .cat 11 11,
  .cat 12 0, .cat 1 1, .cat 1 0, .cat 1 1, .cat 0 0, .cat 2 0, .cat 1 1, .cat 1 0,
  .cat 0 21, .cat 0 21, .cat 0 0, .cat 1 0, .cat 13 0, .cat 0 4, .cat 4 4, .cat 0 0,
  .cat 0 7, .cat 0 0, .cat 4 0, .cat 0 9, .cat 0 3, .cat 4 4, .cat 5 0, .cat 0 13,
  .cat 3 0, .cat 1 8, .cat 0 2, .cat 0 0, .cat 0 0, .cat 1 0, .cat 1 1, .cat 1 0,
  .cat 7 0, .cat 0 7, .cat 0 7, .cat 8 8, .cat 9 0, .cat 1 1, .cat 1 0, .cat 1 1,
  .cat 1 0, .cat 0 15, .cat 0 15, .cat 0 0, .cat 0 0, .cat 0 0, .cat 11 0, .cat 0 5,
  .cat 5 5, .cat 0 0, .cat 0 0, .cat 8 0, .cat 0 10, .cat 5 0, .cat 0 11, .cat 2 2,
  .cat 0 13, .cat 0 0, .cat 0 0, .cat 4 0, .cat 0 7, .cat 4 4, .cat 0 0, .cat 6 0,
  .cat 0 11, .cat 0 0, .cat 0 0, .cat 1 0, .cat 7 0, .cat 0 12, .cat 185 275, .cat 267 0,
  .cat 0 268, .cat 188 278, .cat 1 0, .cat 0 271, .cat 0 266, .cat 245 282, .cat 274 0, .cat 0 275,
  .cat 232 285, .cat 1 0, .cat 0 278, .cat 0 261, .cat 7 0, .cat 0 281, .cat 254 291, .cat 0 283,
  .cat 203 293, .cat 1 0, .cat 0 286, .cat 281 296, .cat 1 0, .cat 0 290, .cat 246 299, .cat 0 291,
  .cat 274 301, .cat 1 0, .cat 0 294, .cat 214 304, .cat 1 0, .cat 0 298, .cat 8 0, .cat 293 308,
  .cat 1 0, .cat 19 0, .cat 221 311, .cat 303 0, .cat 0 304, .cat 277 314, .cat 1 0, .cat 0 307,
  .cat 0 227, .cat 228 318, .cat 310 0, .cat 0 311, .cat 268 321, .cat 1 0, .cat 0 314, .cat 0 297,
  .cat 7 0, .cat 0 317, .cat 16 0, .cat 319 319, .cat 276 329, .cat 1 0, .cat 0 322, .cat 263 332,
  .cat 1 0, .cat 0 326, .cat 326 326, .cat 0 0, .cat 310 337, .cat 1 0, .cat 0 331, .cat 5 0,
  .cat 0 332, .cat 14 0, .cat 306 343, .cat 335 0, .cat 336 336, .cat 337 0, .cat 2 0, .cat 0 311,
  .cat 280 349, .cat 341 0, .cat 0 342, .cat 262 352, .cat 1 0, .cat 0 345, .cat 0 347, .cat 7 0,
  .cat 0 348, .cat 15 0, .cat 344 359, .cat 0 351, .cat 292 361, .cat 1 0, .cat 0 354, .cat 295 364,
  .cat 1 0, .cat 0 358, .cat 298 367, .cat 0 359, .cat 365 369, .cat 1 0, .cat 0 362, .cat 357 372,
  .cat 1 0, .cat 0 366, .cat 8 0, .cat 361 376, .cat 1 0, .cat 19 0, .cat 364 379, .cat 371 0,
  .cat 372 372, .cat 373 0, .cat 2 0, .cat 0 294, .cat 0 220, .cat 0 377, .cat 8 0, .cat 221 221,
  .cat 0 0, .cat 0 0, .cat 0 0, .cat 4 0, .cat 0 228, .cat 0 213, .cat 0 228, .cat 0 211,
  .cat 0 216, .cat 0 213, .cat 0 209, .cat 207 207, .cat 0 0, .cat 1 0, .cat 1 1, .cat 0 0,
  .cat 2 0, .cat 1 1, .cat 1 0, .cat 8 0, .cat 0 217, .cat 0 217, .cat 196 196, .cat 197 0,
  .cat 2 0, .cat 0 200, .cat 193 193, .cat 1 0, .cat 0 202, .cat 0 196, .cat 0 190, .cat 188 188,
  .cat 0 0, .cat 1 0, .cat 1 1, .cat 1 0, .cat 5 0, .cat 0 195, .cat 0 195, .cat 180 180,
  .cat 0 0, .cat 0 0, .cat 3 0, .cat 0 185, .cat 0 175, .cat 0 186, .cat 173 173, .cat 0 0,
  .cat 2 0, .cat 0 180, .cat 169 169, .cat 0 0, .cat 1 0, .cat 3 0, .cat 0 181, .cat 169 0]

/-- **`n = 25`, `g = 2`: a 71-bit modulus including a prime above Wave 12E's sieve bound.**
`M = 5 ^ 3 * 7 * 49297 * 538739 * 62539613` (every prime power below `2 ^ 30` of
`2 ^ S - 3 ^ K`; `62539613 > 2 ^ 24`) divides `C(w)` and `2 ^ S - 3 ^ K`, and every state of the
rational cycle is at least `2 ^ 71` (certified: `2 ^ 83`). -/
theorem barina_n25_g2_multi_switch_witness :
    (slpWord progN25G2Multi).length = 17147087750606 ∧
      (slpWord progN25G2Multi).count true = 10818607848958 ∧
      5 ^ 3 * 7 * 49297 * 538739 * 62539613 ∣ ghostSum (slpWord progN25G2Multi) ∧
      ((5 ^ 3 * 7 * 49297 * 538739 * 62539613 : ℕ) : ℤ) ∣
        2 ^ 17147087750606 - 3 ^ 10818607848958 ∧
      3 ^ 10818607848958 < 2 ^ 17147087750606 ∧
      ∀ j, 2 ^ 83 * (2 ^ 17147087750606 - 3 ^ 10818607848958) ≤
        (ghostStep (2 ^ 17147087750606 - 3 ^ 10818607848958))^[j]
          (ghostSum (slpWord progN25G2Multi)) := by
  have h := slp_certificate (5 ^ 3 * 7 * 49297 * 538739 * 62539613) 17147087750606
    10818607848958 313115491729941649564 progN25G2Multi (by decide +kernel)
  have hf := slp_floor 256 (2 ^ 83) 17147087750606 10818607848958 progN25G2Multi
    (by decide +kernel)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hf.2.2.1, hf.2.2.2⟩

/-- Program for the `n = 27`, `g = 2` word: two copies of the standard word with 263 switches
(84, 92, 87 of the three types) at 151 occurrences of `W_5`. -/
private noncomputable def progN27G2Multi : List Ins := [
  .bit true, .bit false, .cat 1 0, .cat 0 2, .cat 0 0, .cat 0 2, .cat 0 0, .cat 0 3,
  .cat 0 0, .cat 1 0, .cat 0 4, .cat 0 3, .cat 0 0, .cat 9 9, .cat 0 8, .cat 0 12,
  .cat 12 8, .cat 1 0, .cat 12 10, .cat 1 0, .cat 0 12, .cat 8 0, .cat 10 10, .cat 1 0,
  .cat 0 13, .cat 19 19, .cat 18 22, .cat 1 0, .cat 20 22, .cat 1 0, .cat 0 22, .cat 0 19,
  .cat 28 28, .cat 0 27, .cat 0 31, .cat 31 27, .cat 1 0, .cat 29 31, .cat 1 0, .cat 0 31,
  .cat 8 0, .cat 0 29, .cat 36 36, .cat 39 35, .cat 1 0, .cat 39 37, .cat 1 0, .cat 0 39,
  .cat 6 0, .cat 0 38, .cat 25 0, .cat 47 47, .cat 0 46, .cat 0 50, .cat 46 50, .cat 1 0,
  .cat 50 48, .cat 1 0, .cat 0 50, .cat 8 0, .cat 56 56, .cat 0 55, .cat 0 59, .cat 55 59,
  .cat 1 0, .cat 57 59, .cat 1 0, .cat 0 59, .cat 56 0, .cat 0 57, .cat 64 64, .cat 63 67,
  .cat 1 0, .cat 67 65, .cat 1 0, .cat 0 67, .cat 6 0, .cat 0 65, .cat 0 58, .cat 59 71,
  .cat 68 0, .cat 0 69, .cat 62 74, .cat 1 0, .cat 0 72, .cat 0 27, .cat 7 0, .cat 0 75,
  .cat 28 0, .cat 69 81, .cat 0 78, .cat 61 83, .cat 1 0, .cat 0 81, .cat 27 86, .cat 1 0,
  .cat 0 85, .cat 67 89, .cat 0 86, .cat 24 91, .cat 1 0, .cat 0 89, .cat 55 94, .cat 1 0,
  .cat 0 93, .cat 8 0, .cat 31 98, .cat 1 0, .cat 19 0, .cat 79 101, .cat 98 0, .cat 0 99,
  .cat 54 104, .cat 1 0, .cat 0 102, .cat 0 76, .cat 41 108, .cat 105 0, .cat 0 106, .cat 52 111,
  .cat 1 0, .cat 0 109, .cat 0 55, .cat 7 0, .cat 0 112, .cat 16 0, .cat 79 118, .cat 0 115,
  .cat 70 120, .cat 1 0, .cat 0 118, .cat 56 123, .cat 1 0, .cat 0 122, .cat 67 126, .cat 0 123,
  .cat 78 128, .cat 1 0, .cat 0 126, .cat 92 131, .cat 1 0, .cat 0 130, .cat 8 0, .cat 123 135,
  .cat 1 0, .cat 19 0, .cat 126 138, .cat 135 0, .cat 0 136, .cat 74 141, .cat 1 0, .cat 0 139,
  .cat 0 85, .cat 133 145, .cat 142 0, .cat 0 143, .cat 98 148, .cat 1 0, .cat 0 146, .cat 0 129,
  .cat 7 0, .cat 0 149, .cat 16 0, .cat 124 155, .cat 0 152, .cat 90 157, .cat 1 0, .cat 0 155,
  .cat 129 160, .cat 1 0, .cat 0 159, .cat 104 163, .cat 0 160, .cat 115 165, .cat 1 0, .cat 163 163,
  .cat 1 0, .cat 0 166, .cat 7 0, .cat 132 171, .cat 1 0, .cat 18 0, .cat 135 174, .cat 171 0,
  .cat 0 172, .cat 146 177, .cat 1 0, .cat 0 175, .cat 0 121, .cat 177 177, .cat 178 0, .cat 144 183,
  .cat 1 0, .cat 0 181, .cat 0 183, .cat 6 0, .cat 0 184, .cat 15 0, .cat 168 190, .cat 0 187,
  .cat 170 192, .cat 1 0, .cat 0 190, .cat 164 195, .cat 1 0, .cat 0 194, .cat 176 198, .cat 195 195,
  .cat 196 0, .cat 2 0, .cat 163 202, .cat 1 0, .cat 0 201, .cat 7 0, .cat 139 206, .cat 1 0,
  .cat 18 0, .cat 159 209, .cat 206 0, .cat 0 207, .cat 153 212, .cat 1 0, .cat 0 210, .cat 0 165,
  .cat 157 216, .cat 213 0, .cat 0 214, .cat 169 219, .cat 1 0, .cat 0 217, .cat 0 172, .cat 7 0,
  .cat 0 220, .cat 16 0, .cat 176 226, .cat 0 223, .cat 161 228, .cat 1 0, .cat 0 226, .cat 219 231,
  .cat 1 0, .cat 0 230, .cat 167 234, .cat 0 231, .cat 214 236, .cat 1 0, .cat 234 234, .cat 1 0,
  .cat 0 237, .cat 7 0, .cat 183 242, .cat 1 0, .cat 18 0, .cat 241 241, .cat 242 0, .cat 180 247,
  .cat 1 0, .cat 0 245, .cat 0 200, .cat 201 251, .cat 248 0, .cat 0 249, .cat 195 254, .cat 1 0,
  .cat 0 252, .cat 0 218, .cat 7 0, .cat 0 255, .cat 15 0, .cat 194 261, .cat 258 258, .cat 259 0,
  .cat 2 0, .cat 243 265, .cat 1 0, .cat 0 264, .cat 209 268, .cat 265 265, .cat 266 0, .cat 2 0,
  .cat 260 272, .cat 1 0, .cat 0 271, .cat 7 0, .cat 0 272, .cat 16 0, .cat 247 278, .cat 275 0,
  .cat 276 276, .cat 277 0, .cat 2 0, .cat 0 280, .cat 280 280, .cat 0 0, .cat 282 0, .cat 0 284,
  .cat 4 0, .cat 0 285, .cat 12 0, .cat 3 3, .cat 0 288, .cat 0 0, .cat 0 0, .cat 0 0,
  .cat 3 0, .cat 6 0, .cat 0 10, .cat 6 6, .cat 7 0, .cat 1 1, .cat 1 0, .cat 1 1,
  .cat 0 0, .cat 2 0, .cat 0 18, .cat 8 0, .cat 0 15, .cat 2 2, .cat 0 17, .cat 2 0,
  .cat 0 5, .cat 0 2, .cat 3 3, .cat 0 8, .cat 2 0, .cat 1 6, .cat 0 2, .cat 0 0,
  .cat 0 0, .cat 1 0, .cat 1 1, .cat 0 0, .cat 2 0, .cat 1 1, .cat 1 0, .cat 10 0,
  .cat 0 10, .cat 0 10, .cat 11 11, .cat 12 0, .cat 1 1, .cat 1 0, .cat 1 1, .cat 0 0,
  .cat 2 0, .cat 1 1, .cat 1 0, .cat 0 21, .cat 0 21, .cat 0 0, .cat 1 0, .cat 13 0,
  .cat 0 4, .cat 4 4, .cat 0 0, .cat 0 7, .cat 0 0, .cat 4 0, .cat 0 9, .cat 0 3,
  .cat 4 4, .cat 5 0, .cat 0 13, .cat 3 0, .cat 1 8, .cat 0 2, .cat 0 0, .cat 0 0,
  .cat 1 0, .cat 1 1, .cat 1 0, .cat 7 0, .cat 0 7, .cat 0 7, .cat 8 8, .cat 9 0,
  .cat 1 1, .cat 1 0, .cat 1 1, .cat 1 0, .cat 0 15, .cat 0 15, .cat 0 0, .cat 0 0,
  .cat 0 0, .cat 11 0, .cat 0 5, .cat 5 5, .cat 0 0, .cat 0 0, .cat 8 0, .cat 0 10,
  .cat 5 0, .cat 0 11, .cat 2 2, .cat 0 13, .cat 0 0, .cat 0 0, .cat 4 0, .cat 0 7,
  .cat 4 4, .cat 0 0, .cat 6 0, .cat 0 11, .cat 0 0, .cat 0 0, .cat 1 0, .cat 7 0,
  .cat 0 12, .cat 0 5, .cat 6 6, .cat 7 0, .cat 1 1, .cat 1 0, .cat 0 18, .cat 5 0,
  .cat 396 408, .cat 405 0, .cat 406 406, .cat 407 0, .cat 2 0, .cat 0 410, .cat 402 414, .cat 411 0,
  .cat 0 412, .cat 395 417, .cat 1 0, .cat 0 415, .cat 0 408, .cat 7 0, .cat 0 418, .cat 356 423,
  .cat 0 420, .cat 366 425, .cat 1 0, .cat 0 423, .cat 406 428, .cat 1 0, .cat 0 427, .cat 419 431,
  .cat 0 428, .cat 374 433, .cat 1 0, .cat 0 431, .cat 414 436, .cat 1 0, .cat 0 435, .cat 8 0,
  .cat 428 440, .cat 1 0, .cat 19 0, .cat 412 443, .cat 440 0, .cat 0 441, .cat 407 446, .cat 1 0,
  .cat 0 444, .cat 0 390, .cat 419 450, .cat 447 0, .cat 0 448, .cat 431 453, .cat 1 0, .cat 0 451,
  .cat 0 444, .cat 7 0, .cat 0 454, .cat 16 0, .cat 429 460, .cat 0 457, .cat 440 462, .cat 1 0,
  .cat 0 460, .cat 434 465, .cat 1 0, .cat 0 464, .cat 429 468, .cat 0 465, .cat 439 470, .cat 1 0,
  .cat 0 468, .cat 461 473, .cat 1 0, .cat 0 472, .cat 8 0, .cat 446 477, .cat 1 0, .cat 19 0,
  .cat 441 480, .cat 477 0, .cat 0 478, .cat 416 483, .cat 1 0, .cat 0 481, .cat 0 464, .cat 465 487,
  .cat 484 0, .cat 0 485, .cat 478 490, .cat 1 0, .cat 0 488, .cat 0 481, .cat 7 0, .cat 0 491,
  .cat 16 0, .cat 430 497, .cat 0 494, .cat 449 499, .cat 1 0, .cat 0 497, .cat 452 502, .cat 1 0,
  .cat 0 501, .cat 438 505, .cat 502 502, .cat 503 0, .cat 2 0, .cat 459 509, .cat 1 0, .cat 0 508,
  .cat 7 0, .cat 474 513, .cat 1 0, .cat 18 0, .cat 466 516, .cat 513 0, .cat 514 514, .cat 515 0,
  .cat 2 0, .cat 0 462, .cat 483 522, .cat 519 0, .cat 520 520, .cat 521 0, .cat 2 0, .cat 0 524,
  .cat 6 0, .cat 0 525, .cat 14 0, .cat 481 531, .cat 0 528, .cat 521 533, .cat 1 0, .cat 0 531,
  .cat 505 536, .cat 1 0, .cat 0 535, .cat 517 539, .cat 0 536, .cat 474 541, .cat 1 0, .cat 539 539,
  .cat 1 0, .cat 0 542, .cat 7 0, .cat 480 547, .cat 1 0, .cat 18 0, .cat 483 550, .cat 547 0,
  .cat 0 548, .cat 531 553, .cat 1 0, .cat 0 551, .cat 0 506, .cat 507 557, .cat 554 0, .cat 555 555,
  .cat 556 0, .cat 2 0, .cat 0 503, .cat 6 0, .cat 0 560, .cat 15 0, .cat 544 566, .cat 0 563,
  .cat 529 568, .cat 1 0, .cat 0 566, .cat 540 571, .cat 1 0, .cat 0 570, .cat 552 574, .cat 571 571,
  .cat 572 0, .cat 2 0, .cat 511 578, .cat 1 0, .cat 0 577, .cat 7 0, .cat 551 582, .cat 1 0,
  .cat 18 0, .cat 526 585, .cat 582 0, .cat 0 583, .cat 529 588, .cat 1 0, .cat 0 586, .cat 0 569,
  .cat 542 592, .cat 589 0, .cat 0 590, .cat 564 595, .cat 1 0, .cat 0 593, .cat 0 559, .cat 7 0,
  .cat 0 596, .cat 16 0, .cat 580 602, .cat 0 599, .cat 545 604, .cat 1 0, .cat 0 602, .cat 576 607,
  .cat 1 0, .cat 0 606, .cat 588 610, .cat 0 607, .cat 553 612, .cat 1 0, .cat 0 610, .cat 548 615,
  .cat 1 0, .cat 0 614, .cat 8 0, .cat 580 619, .cat 1 0, .cat 19 0, .cat 591 622, .cat 619 0,
  .cat 0 620, .cat 586 625, .cat 1 0, .cat 0 623, .cat 0 616, .cat 579 629, .cat 626 0, .cat 0 627,
  .cat 601 632, .cat 1 0, .cat 0 630, .cat 0 585, .cat 7 0, .cat 0 633, .cat 16 0, .cat 617 639,
  .cat 636 636, .cat 0 0, .cat 2 0, .cat 0 640, .cat 0 356, .cat 0 641, .cat 7 0, .cat 354 354,
  .cat 0 0, .cat 0 0, .cat 357 0, .cat 4 0, .cat 0 364, .cat 0 346, .cat 0 361, .cat 0 344,
  .cat 0 349, .cat 0 346, .cat 0 342, .cat 340 340, .cat 0 0, .cat 1 0, .cat 1 1, .cat 0 0,
  .cat 2 0, .cat 1 1, .cat 1 0, .cat 8 0, .cat 0 350, .cat 0 350, .cat 329 329, .cat 330 0,
  .cat 2 0, .cat 0 333, .cat 326 326, .cat 1 0, .cat 0 335, .cat 0 329, .cat 0 323, .cat 321 321,
  .cat 0 0, .cat 1 0, .cat 1 1, .cat 1 0, .cat 5 0, .cat 0 328, .cat 0 328, .cat 313 313,
  .cat 0 0, .cat 0 0, .cat 3 0, .cat 0 318, .cat 0 308, .cat 0 319, .cat 306 306, .cat 0 0,
  .cat 2 0, .cat 0 313, .cat 302 302, .cat 0 0, .cat 1 0, .cat 3 0, .cat 0 314, .cat 0 307,
  .cat 0 297, .cat 297 0]

/-- **`n = 27`, `g = 2`: all eight primes below `2 ^ 30`, an 87-bit modulus.**
`M = 23 * 61 * 563 * 787 * 1907 * 2389 * 18661 * 2131231` divides `C(w)` and `2 ^ S - 3 ^ K`
(Wave 12E had to drop `2131231`), and every state of the rational cycle is at least `2 ^ 71`
(certified: `2 ^ 87`). -/
theorem barina_n27_g2_multi_switch_witness :
    (slpWord progN27G2Multi).length = 36681480381408 ∧
      (slpWord progN27G2Multi).count true = 23143437377678 ∧
      23 * 61 * 563 * 787 * 1907 * 2389 * 18661 * 2131231 ∣
        ghostSum (slpWord progN27G2Multi) ∧
      ((23 * 61 * 563 * 787 * 1907 * 2389 * 18661 * 2131231 : ℕ) : ℤ) ∣
        2 ^ 36681480381408 - 3 ^ 23143437377678 ∧
      3 ^ 23143437377678 < 2 ^ 36681480381408 ∧
      ∀ j, 2 ^ 87 * (2 ^ 36681480381408 - 3 ^ 23143437377678) ≤
        (ghostStep (2 ^ 36681480381408 - 3 ^ 23143437377678))^[j]
          (ghostSum (slpWord progN27G2Multi)) := by
  have h := slp_certificate (23 * 61 * 563 * 787 * 1907 * 2389 * 18661 * 2131231)
    36681480381408 23143437377678 33038424763990586573823215 progN27G2Multi
    (by decide +kernel)
  have hf := slp_floor 256 (2 ^ 87) 36681480381408 23143437377678 progN27G2Multi
    (by decide +kernel)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hf.2.2.1, hf.2.2.2⟩

/-! ## 4. Window rigidity and the number of switches between two cycle words -/

/-- Replacing a window `m` by a window `m'` of the same signature changes the numerator by
`2 ^ |p| * 3 ^ k_t * (C(m') - C(m))`. -/
theorem window_identity (p m m' t : List Bool) (hl : m'.length = m.length)
    (hc : m'.count true = m.count true) :
    (ghostSum (p ++ m' ++ t) : ℤ) - ghostSum (p ++ m ++ t) =
      2 ^ p.length * 3 ^ t.count true * ((ghostSum m' : ℤ) - ghostSum m) := by
  simp only [ghostSum_append, List.length_append, hl, hc]
  push_cast
  ring

/-- Two words of one signature `(k, s)` have numerators at most
`W(k, s) = (2 ^ (s - k) - 1) * (3 ^ k - 2 ^ k)` apart. -/
theorem ghostSum_diff_width (u v : List Bool) (hl : u.length = v.length)
    (hc : u.count true = v.count true) :
    ghostSum v ≤ ghostSum u +
      (2 ^ (u.length - u.count true) - 1) * (3 ^ u.count true - 2 ^ u.count true) := by
  have hks : u.count true ≤ u.length := List.count_le_length
  have hup := ghostSum_upper v
  have hlow := ghostSum_lower u
  rw [← hl, ← hc] at hup
  have hb : 0 < 2 ^ u.count true := Nat.pos_of_ne_zero (by positivity)
  have hs : 2 ^ u.length = 2 ^ (u.length - u.count true) * 2 ^ u.count true := by
    rw [← pow_add]
    congr 1
    omega
  obtain ⟨a, ha⟩ : ∃ a, 2 ^ (u.length - u.count true) = a + 1 :=
    ⟨2 ^ (u.length - u.count true) - 1, by
      have : 0 < 2 ^ (u.length - u.count true) := Nat.pos_of_ne_zero (by positivity)
      omega⟩
  obtain ⟨x, hx⟩ : ∃ x, 3 ^ u.count true = 2 ^ u.count true + x :=
    ⟨3 ^ u.count true - 2 ^ u.count true, by
      have : 2 ^ u.count true ≤ 3 ^ u.count true := Nat.pow_le_pow_left (by decide) _
      omega⟩
  have h1 : (ghostSum v + (a + 1) * 2 ^ u.count true) * 2 ^ u.count true ≤
      (a + 1) * (2 ^ u.count true + x) * 2 ^ u.count true := by
    rw [pow_add, hs, ha, hx] at hup
    calc (ghostSum v + (a + 1) * 2 ^ u.count true) * 2 ^ u.count true
        = ghostSum v * 2 ^ u.count true + (a + 1) * 2 ^ u.count true * 2 ^ u.count true := by
          ring
      _ ≤ (a + 1) * 2 ^ u.count true * (2 ^ u.count true + x) := hup
      _ = (a + 1) * (2 ^ u.count true + x) * 2 ^ u.count true := by ring
  have h2 := Nat.le_of_mul_le_mul_right h1 hb
  have e1 : 2 ^ (u.length - u.count true) - 1 = a := by omega
  have e2 : 3 ^ u.count true - 2 ^ u.count true = x := by omega
  rw [e1, e2]
  have hxC : x ≤ ghostSum u := by omega
  nlinarith [h2, hxC]

/-- **Window rigidity.**  Let `D` be prime to `6`.  If two words that differ only inside a
window (`m` against `m'`, same signature `(κ, ℓ)`, `m ≠ m'`) both have numerators divisible by
`D`, then `D` divides `C(m') - C(m)`, `D ≤ |C(m') - C(m)|`, and `D * 2 ^ κ < 2 ^ ℓ * 3 ^ κ`: the
window must be long enough for its own numerator range to reach `D`. -/
theorem window_rigidity (D : ℕ) (hD2 : Nat.Coprime D 2) (hD3 : Nat.Coprime D 3)
    (p m m' t : List Bool) (hl : m'.length = m.length) (hc : m'.count true = m.count true)
    (hne : m ≠ m') (h1 : D ∣ ghostSum (p ++ m ++ t)) (h2 : D ∣ ghostSum (p ++ m' ++ t)) :
    (D : ℤ) ∣ (ghostSum m' : ℤ) - ghostSum m ∧
      (D : ℤ) ≤ |(ghostSum m' : ℤ) - ghostSum m| ∧
      D * 2 ^ m.count true < 2 ^ m.length * 3 ^ m.count true := by
  have id := window_identity p m m' t hl hc
  have hd : (D : ℤ) ∣ (ghostSum (p ++ m' ++ t) : ℤ) - ghostSum (p ++ m ++ t) :=
    dvd_sub (Int.natCast_dvd_natCast.mpr h2) (Int.natCast_dvd_natCast.mpr h1)
  rw [id] at hd
  have hco : IsCoprime (D : ℤ) ((2 : ℤ) ^ p.length * 3 ^ t.count true) := by
    have : Nat.Coprime D (2 ^ p.length * 3 ^ t.count true) :=
      Nat.Coprime.mul_right (Nat.Coprime.pow_right _ hD2) (Nat.Coprime.pow_right _ hD3)
    have := Nat.isCoprime_iff_coprime.mpr this
    push_cast at this
    exact this
  have hdvd : (D : ℤ) ∣ (ghostSum m' : ℤ) - ghostSum m := hco.dvd_of_dvd_mul_left hd
  have hneq : (ghostSum m' : ℤ) - ghostSum m ≠ 0 := by
    intro h0
    apply hne
    apply Collatz.Wave12.RedTeam.ghostSum_injective m m' hl.symm hc.symm
    have : (ghostSum m : ℤ) = ghostSum m' := by linarith
    exact_mod_cast this
  have hle : (D : ℤ) ≤ |(ghostSum m' : ℤ) - ghostSum m| :=
    Int.le_of_dvd (abs_pos.mpr hneq) ((dvd_abs _ _).mpr hdvd)
  refine ⟨hdvd, hle, ?_⟩
  have hup := ghostSum_upper m
  have hup' := ghostSum_upper m'
  rw [hl, hc] at hup'
  have hpos : 0 < 2 ^ (m.length + m.count true) := Nat.pos_of_ne_zero (by positivity)
  have hmax : D ≤ ghostSum m ∨ D ≤ ghostSum m' := by
    rcases le_total (ghostSum m : ℤ) (ghostSum m') with hmm | hmm
    · right
      rw [abs_of_nonneg (by linarith)] at hle
      have : (D : ℤ) ≤ ghostSum m' := by
        have : (0 : ℤ) ≤ ghostSum m := Int.natCast_nonneg _
        linarith
      exact_mod_cast this
    · left
      rw [abs_of_nonpos (by linarith)] at hle
      have : (D : ℤ) ≤ ghostSum m := by
        have : (0 : ℤ) ≤ ghostSum m' := Int.natCast_nonneg _
        linarith
      exact_mod_cast this
  rcases hmax with hD | hD
  · calc D * 2 ^ m.count true ≤ ghostSum m * 2 ^ m.count true := Nat.mul_le_mul_right _ hD
      _ < ghostSum m * 2 ^ m.count true + 2 ^ (m.length + m.count true) := by omega
      _ ≤ 2 ^ m.length * 3 ^ m.count true := hup
  · calc D * 2 ^ m.count true ≤ ghostSum m' * 2 ^ m.count true := Nat.mul_le_mul_right _ hD
      _ < ghostSum m' * 2 ^ m.count true + 2 ^ (m.length + m.count true) := by omega
      _ ≤ 2 ^ m.length * 3 ^ m.count true := hup'

/-- `SwitchPath B r m m'`: the word `m'` is obtained from `m` by `r` successive switches
`p ++ u ++ v ++ t ↦ p ++ v ++ u ++ t` of adjacent blocks (of any lengths, at any positions,
overlapping or not), each with commutator `|C(vu) - C(uv)| ≤ B`. -/
inductive SwitchPath (B : ℕ) : ℕ → List Bool → List Bool → Prop
  | refl (m : List Bool) : SwitchPath B 0 m m
  | step (r : ℕ) (p u v t m' : List Bool) :
      |(ghostSum (v ++ u) : ℤ) - ghostSum (u ++ v)| ≤ B →
      SwitchPath B r (p ++ (v ++ u) ++ t) m' → SwitchPath B (r + 1) (p ++ (u ++ v) ++ t) m'

theorem SwitchPath.length_eq {B r : ℕ} {m m' : List Bool} (h : SwitchPath B r m m') :
    m'.length = m.length := by
  induction h with
  | refl m => rfl
  | step r p u v t m' _ _ ih =>
    rw [ih]
    simp only [List.length_append]
    omega

theorem SwitchPath.count_eq {B r : ℕ} {m m' : List Bool} (h : SwitchPath B r m m') :
    m'.count true = m.count true := by
  induction h with
  | refl m => rfl
  | step r p u v t m' _ _ ih =>
    rw [ih]
    simp only [List.count_append]
    omega

private theorem switch_weight_le (a b c ℓ κ : ℕ) (h1 : a + c ≤ ℓ) (h2 : b ≤ c) (h3 : b ≤ κ) :
    2 ^ a * 3 ^ b * 2 ^ κ ≤ 2 ^ ℓ * 3 ^ κ := by
  obtain ⟨d, rfl⟩ : ∃ d, κ = b + d := ⟨κ - b, by omega⟩
  have e1 : 2 ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by decide) _
  have e2 : 2 ^ (a + b) ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) (by omega)
  calc 2 ^ a * 3 ^ b * 2 ^ (b + d) = 2 ^ (a + b) * 2 ^ d * 3 ^ b := by
        rw [pow_add, pow_add]
        ring
    _ ≤ 2 ^ ℓ * 3 ^ d * 3 ^ b := Nat.mul_le_mul_right _ (Nat.mul_le_mul e2 e1)
    _ = 2 ^ ℓ * 3 ^ (b + d) := by
        rw [pow_add]
        ring

/-- **`r` switches move the numerator by at most `r * B * 2 ^ (ℓ - κ) * 3 ^ κ`** (written
without subtraction), where `(κ, ℓ)` is the signature of the word being switched. -/
theorem SwitchPath.diff_bound {B r : ℕ} {m m' : List Bool} (h : SwitchPath B r m m') :
    |(ghostSum m' : ℤ) - ghostSum m| * 2 ^ m.count true ≤
      (r : ℤ) * B * (2 ^ m.length * 3 ^ m.count true) := by
  induction h with
  | refl m => simp
  | step r p u v t m' hB hpath ih =>
    have hlen : (p ++ (v ++ u) ++ t).length = (p ++ (u ++ v) ++ t).length := by
      simp only [List.length_append]
      omega
    have hcnt : (p ++ (v ++ u) ++ t).count true = (p ++ (u ++ v) ++ t).count true := by
      simp only [List.count_append]
      omega
    rw [hlen, hcnt] at ih
    have id := window_identity p (u ++ v) (v ++ u) t
      (by simp only [List.length_append]; omega) (by simp only [List.count_append]; omega)
    have hw : (2 : ℤ) ^ p.length * 3 ^ t.count true * 2 ^ (p ++ (u ++ v) ++ t).count true ≤
        2 ^ (p ++ (u ++ v) ++ t).length * 3 ^ (p ++ (u ++ v) ++ t).count true := by
      have hN := switch_weight_le p.length (t.count true) t.length
        (p ++ (u ++ v) ++ t).length ((p ++ (u ++ v) ++ t).count true)
        (by simp only [List.length_append]; omega) List.count_le_length
        (by simp only [List.count_append]; omega)
      exact_mod_cast hN
    have hstep : |(ghostSum (p ++ (v ++ u) ++ t) : ℤ) - ghostSum (p ++ (u ++ v) ++ t)| *
        2 ^ (p ++ (u ++ v) ++ t).count true ≤
        (B : ℤ) * (2 ^ (p ++ (u ++ v) ++ t).length * 3 ^ (p ++ (u ++ v) ++ t).count true) := by
      rw [id, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ p.length * 3 ^ t.count true)]
      calc (2 : ℤ) ^ p.length * 3 ^ t.count true *
            |(ghostSum (v ++ u) : ℤ) - ghostSum (u ++ v)| *
            2 ^ (p ++ (u ++ v) ++ t).count true
          = |(ghostSum (v ++ u) : ℤ) - ghostSum (u ++ v)| *
              (2 ^ p.length * 3 ^ t.count true * 2 ^ (p ++ (u ++ v) ++ t).count true) := by
            ring
        _ ≤ (B : ℤ) * (2 ^ p.length * 3 ^ t.count true *
              2 ^ (p ++ (u ++ v) ++ t).count true) :=
            mul_le_mul_of_nonneg_right hB (by positivity)
        _ ≤ (B : ℤ) * (2 ^ (p ++ (u ++ v) ++ t).length *
              3 ^ (p ++ (u ++ v) ++ t).count true) :=
            mul_le_mul_of_nonneg_left hw (Int.natCast_nonneg _)
    have htri : |(ghostSum m' : ℤ) - ghostSum (p ++ (u ++ v) ++ t)| ≤
        |(ghostSum m' : ℤ) - ghostSum (p ++ (v ++ u) ++ t)| +
          |(ghostSum (p ++ (v ++ u) ++ t) : ℤ) - ghostSum (p ++ (u ++ v) ++ t)| := by
      have := abs_add_le ((ghostSum m' : ℤ) - ghostSum (p ++ (v ++ u) ++ t))
        ((ghostSum (p ++ (v ++ u) ++ t) : ℤ) - ghostSum (p ++ (u ++ v) ++ t))
      simpa using this
    have hpow : (0 : ℤ) ≤ 2 ^ (p ++ (u ++ v) ++ t).count true := by positivity
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right htri hpow, ih, hstep]

/-- **Lower bound on the number of switches between two cycle words.**  Let `D` be prime to
`6`, and let two distinct words `p₀ ++ m ++ t₀`, `p₀ ++ m' ++ t₀` both have numerators divisible
by `D`.  If `m'` is reached from `m` by `r` block switches of commutator at most `B`, all inside
the window of signature `(κ, ℓ)`, then `D * 2 ^ κ ≤ r * B * 2 ^ ℓ * 3 ^ κ`, i.e.
`r ≥ D / (B * 2 ^ (ℓ - κ) * 3 ^ κ)`.  For `r = 1` and the window `m = u ++ v` this is Wave 12E's
`switching_rigidity` up to the window weight. -/
theorem switch_count_lower_bound (D B r : ℕ) (hD2 : Nat.Coprime D 2) (hD3 : Nat.Coprime D 3)
    (p₀ m m' t₀ : List Bool) (hpath : SwitchPath B r m m') (hne : m ≠ m')
    (h1 : D ∣ ghostSum (p₀ ++ m ++ t₀)) (h2 : D ∣ ghostSum (p₀ ++ m' ++ t₀)) :
    D * 2 ^ m.count true ≤ r * B * (2 ^ m.length * 3 ^ m.count true) := by
  obtain ⟨_, hle, _⟩ := window_rigidity D hD2 hD3 p₀ m m' t₀ hpath.length_eq hpath.count_eq
    hne h1 h2
  have hb := hpath.diff_bound
  have hpow : (0 : ℤ) ≤ 2 ^ m.count true := by positivity
  have : ((D * 2 ^ m.count true : ℕ) : ℤ) ≤
      ((r * B * (2 ^ m.length * 3 ^ m.count true) : ℕ) : ℤ) := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hle hpow, hb]
  exact_mod_cast this

/-- The denominator `2 ^ S - 3 ^ K` is prime to `6`. -/
theorem coprime_denominator (S K : ℕ) (hS : 0 < S) (hK : 0 < K) (hlt : 3 ^ K < 2 ^ S) :
    Nat.Coprime (2 ^ S - 3 ^ K) 2 ∧ Nat.Coprime (2 ^ S - 3 ^ K) 3 := by
  have h2 : (2 ^ S) % 2 = 0 := by
    obtain ⟨s, rfl⟩ : ∃ s, S = s + 1 := ⟨S - 1, by omega⟩
    rw [pow_succ]
    omega
  have h3 : (3 ^ K) % 2 = 1 := by rw [Nat.pow_mod]; simp
  have h3' : (3 ^ K) % 3 = 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    rw [pow_succ]
    omega
  have h2' : (2 ^ S) % 3 ≠ 0 := by
    intro h
    have hdvd : 3 ∣ 2 ^ S := Nat.dvd_of_mod_eq_zero h
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd
    omega
  constructor
  · apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    omega
  · apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    omega

/-- **How long the difference window of two cycle words must be.**  If
`2 ^ (S - e) ≤ D` and two distinct words of length `S` with numerators divisible by `D` differ
only inside a window of signature `(κ, ℓ)`, then `S < ℓ + κ + e`: the window covers more than
half of the cycle, up to `e` letters. -/
theorem window_span_lower (D S e : ℕ) (he : e ≤ S) (hDlow : 2 ^ (S - e) ≤ D)
    (hD2 : Nat.Coprime D 2) (hD3 : Nat.Coprime D 3)
    (p m m' t : List Bool) (hl : m'.length = m.length) (hc : m'.count true = m.count true)
    (hne : m ≠ m') (h1 : D ∣ ghostSum (p ++ m ++ t)) (h2 : D ∣ ghostSum (p ++ m' ++ t)) :
    S < m.length + m.count true + e := by
  obtain ⟨_, _, hlt⟩ := window_rigidity D hD2 hD3 p m m' t hl hc hne h1 h2
  have h3 : 3 ^ m.count true ≤ 2 ^ (2 * m.count true) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have h4 : 2 ^ (S - e + m.count true) < 2 ^ (m.length + 2 * m.count true) := by
    calc 2 ^ (S - e + m.count true) = 2 ^ (S - e) * 2 ^ m.count true := pow_add _ _ _
      _ ≤ D * 2 ^ m.count true := Nat.mul_le_mul_right _ hDlow
      _ < 2 ^ m.length * 3 ^ m.count true := hlt
      _ ≤ 2 ^ m.length * 2 ^ (2 * m.count true) := Nat.mul_le_mul_left _ h3
      _ = 2 ^ (m.length + 2 * m.count true) := (pow_add _ _ _).symm
  have h5 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h4
  omega

/-- `window_span_lower` and `switch_count_lower_bound` for the true denominator
`D = 2 ^ S - 3 ^ K`, given a lower bound `2 ^ (S - e) ≤ D` in additive form. -/
theorem denominator_rigidity_of_gap (S K e B r : ℕ) (hS : 0 < S) (hK : 0 < K) (he : e ≤ S)
    (hgap : 2 ^ (S - e) + 3 ^ K ≤ 2 ^ S) (p m m' t : List Bool) (hne : m ≠ m')
    (h1 : (2 ^ S - 3 ^ K) ∣ ghostSum (p ++ m ++ t))
    (h2 : (2 ^ S - 3 ^ K) ∣ ghostSum (p ++ m' ++ t)) :
    (m'.length = m.length → m'.count true = m.count true →
        S < m.length + m.count true + e) ∧
      (SwitchPath B r m m' →
        2 ^ (S - e) * 2 ^ m.count true ≤ r * B * (2 ^ m.length * 3 ^ m.count true)) := by
  have hpos : 0 < 2 ^ (S - e) := Nat.pos_of_ne_zero (by positivity)
  have hlt : 3 ^ K < 2 ^ S := by omega
  have hDlow : 2 ^ (S - e) ≤ 2 ^ S - 3 ^ K := Nat.le_sub_of_add_le hgap
  obtain ⟨hD2, hD3⟩ := coprime_denominator S K hS hK hlt
  refine ⟨fun hl hc => window_span_lower _ S e he hDlow hD2 hD3 p m m' t hl hc hne h1 h2,
    fun hpath => ?_⟩
  exact le_trans (Nat.mul_le_mul_right _ hDlow)
    (switch_count_lower_bound _ B r hD2 hD3 p m m' t hpath hne h1 h2)

/-- **Rigidity at the Bařina-clearing signature `n = 27`.**  Two distinct words whose
numerators are both divisible by `D = 2 ^ S - 3 ^ K` (in particular two distinct `3n + 1` cycle
words of this signature) and which differ only inside a window of signature `(κ, ℓ)` satisfy
`S < ℓ + κ + 47`; and if the window words are joined by `r` block switches of commutator at
most `B`, then `2 ^ (S - 47 + κ) ≤ r * B * 2 ^ ℓ * 3 ^ κ`. -/
theorem barina_n27_switch_rigidity (B r : ℕ) (p m m' t : List Bool) (hne : m ≠ m')
    (h1 : (2 ^ 18340740190704 - 3 ^ 11571718688839) ∣ ghostSum (p ++ m ++ t))
    (h2 : (2 ^ 18340740190704 - 3 ^ 11571718688839) ∣ ghostSum (p ++ m' ++ t)) :
    (m'.length = m.length → m'.count true = m.count true →
        18340740190704 < m.length + m.count true + 47) ∧
      (SwitchPath B r m m' →
        2 ^ (18340740190704 - 47) * 2 ^ m.count true ≤
          r * B * (2 ^ m.length * 3 ^ m.count true)) :=
  denominator_rigidity_of_gap 18340740190704 11571718688839 47 B r (by decide) (by decide)
    (by decide) barina_denominator_enclosures.2.2.1 p m m' t hne h1 h2

/-! ## 5. The `g = 2` all-words wall -/

/-- A cycle word of `3n + q` through `x` is invariant under rotation by any period of `x`. -/
theorem cycle_word_period (q : ℕ) (w : List Bool) (x : ℕ) (htr : ghostTrace q w x x) (n : ℕ)
    (hn : (ghostStep q)^[n] x = x) : w.rotate n = w := by
  by_cases hw : w.length = 0
  · rw [List.length_eq_zero_iff.mp hw]
    simp
  have hN : 0 < w.length := Nat.pos_of_ne_zero hw
  have hper := ghostTrace_iterate q w x x htr
  have hr : (ghostStep q)^[n % w.length] x = x := by
    have h := hn
    rw [← Nat.mod_add_div n w.length, Function.iterate_add_apply,
      iterate_period_mul _ _ _ hper] at h
    exact h
  rw [← List.rotate_mod]
  have hle : n % w.length ≤ w.length := (Nat.mod_lt n hN).le
  have hsplit : ghostTrace q (w.take (n % w.length) ++ w.drop (n % w.length)) x x := by
    rw [List.take_append_drop]
    exact htr
  obtain ⟨z, h1, h2⟩ := (ghostTrace_append _ _ _ _ _).mp hsplit
  have hz := ghostTrace_iterate _ _ _ _ h1
  rw [List.length_take, Nat.min_eq_left hle, hr] at hz
  subst hz
  have hrot : ghostTrace q (w.rotate (n % w.length)) x x := by
    rw [List.rotate_eq_drop_append_take hle]
    exact (ghostTrace_append _ _ _ _ _).mpr ⟨x, h2, h1⟩
  exact ghostTrace_word_unique q _ _ x x x hrot htr (by simp)

/-- **The `g = 2` all-words wall.**  Let `w` be *any* word of length `2 s` with `2 k` odd steps
(`k ≥ 1`; no block structure is assumed), and suppose the block range width
`W(k, s) = (2 ^ (s - k) - 1) * (3 ^ k - 2 ^ k)` is below `2 ^ s + 3 ^ k`.  Then
`2 ^ s + 3 ^ k` divides `C(w)` if and only if `w` has period `s`.  This combines Wave 12E's
`exists_balanced_rotation_two` and `dvd_ghostSum_rotate` with the `g = 2` split
`C(u ++ v) = (2 ^ s + 3 ^ k) * C(u) + 2 ^ s * (C(v) - C(u))`. -/
theorem g2_all_words_wall (w : List Bool) (s k : ℕ) (hk : 0 < k)
    (hlen : w.length = 2 * s) (hcnt : w.count true = 2 * k)
    (hW : (2 ^ (s - k) - 1) * (3 ^ k - 2 ^ k) < 2 ^ s + 3 ^ k) :
    (2 ^ s + 3 ^ k) ∣ ghostSum w ↔ w.rotate s = w := by
  have hks : 2 * k ≤ 2 * s := by
    rw [← hlen, ← hcnt]
    exact List.count_le_length
  have hs : 0 < s := by omega
  constructor
  · intro hdvd
    have h2s : (2 ^ s) % 2 = 0 := by
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      rw [pow_succ]
      omega
    have h3k2 : (3 ^ k) % 2 = 1 := by rw [Nat.pow_mod]; simp
    have h3k3 : (3 ^ k) % 3 = 0 := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [pow_succ]
      omega
    have h2s3 : (2 ^ s) % 3 ≠ 0 := by
      intro h
      have hd : 3 ∣ 2 ^ s := Nat.dvd_of_mod_eq_zero h
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd
      omega
    have hM2 : Nat.Coprime (2 ^ s + 3 ^ k) 2 := by
      apply Nat.Coprime.symm
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      omega
    have hM3 : Nat.Coprime (2 ^ s + 3 ^ k) 3 := by
      apply Nat.Coprime.symm
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
      omega
    have hD : ((2 ^ s + 3 ^ k : ℕ) : ℤ) ∣ 2 ^ w.length - 3 ^ w.count true := by
      rw [hlen, hcnt]
      refine ⟨2 ^ s - 3 ^ k, ?_⟩
      push_cast
      ring
    obtain ⟨j, _, hu, hv⟩ := exists_balanced_rotation_two w s k hlen hcnt
    have hdvd' := (dvd_ghostSum_rotate _ hM2 hM3 j w hD).mp hdvd
    have hlr : (w.rotate j).length = 2 * s := by rw [List.length_rotate, hlen]
    have hul : ((w.rotate j).take s).length = s := by
      rw [List.length_take, hlr]
      omega
    have hvl : ((w.rotate j).drop s).length = s := by
      rw [List.length_drop, hlr]
      omega
    have hsplit : w.rotate j = (w.rotate j).take s ++ (w.rotate j).drop s :=
      (List.take_append_drop s _).symm
    rw [hsplit, ghostSum_append, hv, hul] at hdvd'
    have hZ : ((2 ^ s + 3 ^ k : ℕ) : ℤ) ∣
        2 ^ s * ((ghostSum ((w.rotate j).drop s) : ℤ) - ghostSum ((w.rotate j).take s)) := by
      have h0 := Int.natCast_dvd_natCast.mpr hdvd'
      have h1 : ((2 ^ s + 3 ^ k : ℕ) : ℤ) ∣
          ((2 ^ s + 3 ^ k : ℕ) : ℤ) * ghostSum ((w.rotate j).take s) := dvd_mul_right _ _
      have h2 := dvd_sub h0 h1
      have e : ((3 ^ k * ghostSum ((w.rotate j).take s) +
          2 ^ s * ghostSum ((w.rotate j).drop s) : ℕ) : ℤ) -
          ((2 ^ s + 3 ^ k : ℕ) : ℤ) * ghostSum ((w.rotate j).take s) =
          2 ^ s * ((ghostSum ((w.rotate j).drop s) : ℤ) - ghostSum ((w.rotate j).take s)) := by
        push_cast
        ring
      rw [e] at h2
      exact h2
    have hco : IsCoprime ((2 ^ s + 3 ^ k : ℕ) : ℤ) ((2 : ℤ) ^ s) := by
      have := Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow_right s hM2)
      push_cast at this ⊢
      exact this
    have hdiff := hco.dvd_of_dvd_mul_left hZ
    have hw1 := ghostSum_diff_width ((w.rotate j).take s) ((w.rotate j).drop s)
      (by rw [hul, hvl]) (by rw [hu, hv])
    have hw2 := ghostSum_diff_width ((w.rotate j).drop s) ((w.rotate j).take s)
      (by rw [hul, hvl]) (by rw [hu, hv])
    rw [hul, hu] at hw1
    rw [hvl, hv] at hw2
    have habs : |(ghostSum ((w.rotate j).drop s) : ℤ) - ghostSum ((w.rotate j).take s)| <
        ((2 ^ s + 3 ^ k : ℕ) : ℤ) := by
      rw [abs_lt]
      constructor <;> · zify at hw1 hw2 hW ⊢; linarith
    have hzero := Int.eq_zero_of_abs_lt_dvd hdiff habs
    have heq : (w.rotate j).take s = (w.rotate j).drop s := by
      apply Collatz.Wave12.RedTeam.ghostSum_injective _ _ (by rw [hul, hvl]) (by rw [hu, hv])
      have : (ghostSum ((w.rotate j).take s) : ℤ) = ghostSum ((w.rotate j).drop s) := by
        linarith
      exact_mod_cast this
    have hrr : (w.rotate j).rotate s = w.rotate j := by
      conv_lhs => rw [hsplit]
      conv_rhs => rw [hsplit]
      have := List.rotate_append_length_eq ((w.rotate j).take s) ((w.rotate j).drop s)
      rw [hul] at this
      rw [this, heq]
    have hcomm : (w.rotate s).rotate j = w.rotate j := by
      rw [List.rotate_rotate, Nat.add_comm, ← List.rotate_rotate, hrr]
    exact List.rotate_injective j hcomm
  · intro hrot
    have hle : s ≤ w.length := by omega
    have h := List.rotate_eq_drop_append_take hle
    rw [hrot] at h
    have hsplit : w = w.take s ++ w.drop s := (List.take_append_drop s w).symm
    have htl : (w.take s).length = s := by
      rw [List.length_take]
      omega
    have hdl : (w.drop s).length = s := by
      rw [List.length_drop]
      omega
    have heq : w.take s = w.drop s := by
      have h' : w.take s ++ w.drop s = w.drop s ++ w.take s := by rw [← hsplit]; exact h
      exact (List.append_inj h' (by rw [htl, hdl])).1
    have hc : (w.take s).count true = k := by
      have := congrArg (List.count true) hsplit
      rw [List.count_append, ← heq, hcnt] at this
      omega
    rw [hsplit, ghostSum_append, ← heq, hc, htl]
    exact ⟨ghostSum (w.take s), by ring⟩

/-- The wall for `k = 1` and every `s`: signature `(2, 2 s)`. -/
theorem g2_wall_one (w : List Bool) (s : ℕ) (hlen : w.length = 2 * s)
    (hcnt : w.count true = 2) : (2 ^ s + 3) ∣ ghostSum w ↔ w.rotate s = w := by
  have h := g2_all_words_wall w s 1 (by decide) hlen (by simpa using hcnt) (by
    have h1 : 0 < 2 ^ (s - 1) := Nat.pos_of_ne_zero (by positivity)
    have h2 : 2 ^ (s - 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [pow_one]
    omega)
  simpa using h

/-- The wall for `s = k + 1` and every `k ≥ 1`: signature `(2 k, 2 k + 2)`. -/
theorem g2_wall_succ (w : List Bool) (k : ℕ) (hk : 0 < k) (hlen : w.length = 2 * (k + 1))
    (hcnt : w.count true = 2 * k) :
    (2 ^ (k + 1) + 3 ^ k) ∣ ghostSum w ↔ w.rotate (k + 1) = w := by
  apply g2_all_words_wall w (k + 1) k hk hlen hcnt
  have h1 : 0 < 2 ^ (k + 1) := Nat.pos_of_ne_zero (by positivity)
  have e : k + 1 - k = 1 := by omega
  have h2 : (2 ^ 1 - 1) * (3 ^ k - 2 ^ k) = 3 ^ k - 2 ^ k := by norm_num
  have h3 : 3 ^ k - 2 ^ k ≤ 3 ^ k := Nat.sub_le _ _
  rw [e, h2]
  omega

/-- The wall at the sporadic pairs `(2,4)`, `(2,5)`, `(3,5)`: the width hypothesis holds. -/
theorem g2_wall_sporadic_widths :
    (2 ^ (4 - 2) - 1) * (3 ^ 2 - 2 ^ 2) < 2 ^ 4 + 3 ^ 2 ∧
      (2 ^ (5 - 2) - 1) * (3 ^ 2 - 2 ^ 2) < 2 ^ 5 + 3 ^ 2 ∧
      (2 ^ (5 - 3) - 1) * (3 ^ 3 - 2 ^ 3) < 2 ^ 5 + 3 ^ 3 := by
  decide

/-- **The width hypothesis cannot be dropped.**  At `(k, s) = (2, 6)` the primitive word
`111010000000` of signature `(4, 12)` has `C(w) = 73 = 2 ^ 6 + 3 ^ 2` and no period `6`; here
`W(2, 6) = 75 ≥ 73`. -/
theorem g2_wall_fails_2_6 :
    let w := [true, true, true, false, true, false, false, false, false, false, false, false]
    w.length = 2 * 6 ∧ w.count true = 2 * 2 ∧ (2 ^ 6 + 3 ^ 2) ∣ ghostSum w ∧ w.rotate 6 ≠ w ∧
      ¬ (2 ^ (6 - 2) - 1) * (3 ^ 2 - 2 ^ 2) < 2 ^ 6 + 3 ^ 2 := by
  decide

/-! ## 6. Valley-forced classification of `Q_g ∣ C(w)` where the wall has exceptions -/

/-- Iterates of a periodic point depend only on the step count modulo the period. -/
theorem iterate_mod_period (f : ℕ → ℕ) (N x : ℕ) (h : f^[N] x = x) (n : ℕ) :
    f^[n] x = f^[n % N] x := by
  conv_lhs => rw [← Nat.mod_add_div n N]
  rw [Function.iterate_add_apply, iterate_period_mul f N x h]

/-- `Q`-divisibility of the numerator is a cycle of `3n + q`: if
`2 ^ S - 3 ^ K ∣ q * C(w)` with `3 ^ K < 2 ^ S`, then `w` is the word of a cycle of `3n + q`
through the cofactor `x`, and `x * (2 ^ S - 3 ^ K) = q * C(w)`. -/
theorem trace_of_dvd (q : ℕ) (hq : q % 2 = 1) (w : List Bool)
    (hK : 0 < w.count true) (hlt : 3 ^ w.count true < 2 ^ w.length)
    (hdvd : ((2 : ℤ) ^ w.length - 3 ^ w.count true) ∣ q * (ghostSum w : ℤ)) :
    ∃ x : ℕ, 0 < x ∧ ghostTrace q w x x ∧
      (x : ℤ) * (2 ^ w.length - 3 ^ w.count true) = q * (ghostSum w : ℤ) := by
  obtain ⟨z, hz⟩ := hdvd
  have hq0 : 0 < q := by omega
  have hD : (0 : ℤ) < 2 ^ w.length - 3 ^ w.count true := by
    have : ((3 : ℕ) ^ w.count true : ℤ) < ((2 : ℕ) ^ w.length : ℤ) := by exact_mod_cast hlt
    push_cast at this
    linarith
  have hC : 0 < ghostSum w := by
    have h1 := ghostSum_lower w
    have h2 : 2 ^ w.count true < 3 ^ w.count true :=
      Nat.pow_lt_pow_left (by norm_num) (by omega)
    omega
  have hz0 : 0 < z := by
    have hpos : (0 : ℤ) < q * (ghostSum w : ℤ) := by positivity
    rw [hz] at hpos
    by_contra h
    nlinarith [not_lt.mp h]
  obtain ⟨x, hxz⟩ : ∃ x : ℕ, (x : ℤ) = z := ⟨z.toNat, Int.toNat_of_nonneg hz0.le⟩
  have hx : 0 < x := by
    have : (0 : ℤ) < (x : ℤ) := by rw [hxz]; exact hz0
    exact_mod_cast this
  have heqZ : ((2 : ℤ) ^ w.length * x) = 3 ^ w.count true * x + ghostSum w * q := by
    rw [hxz]
    linarith
  have heq : 2 ^ w.length * x = 3 ^ w.count true * x + ghostSum w * q := by
    exact_mod_cast heqZ
  refine ⟨x, hx, ghostTrace_of_count_equation q hq w x x heq, ?_⟩
  rw [hxz, hz]
  ring

/-- The seven cycles of `3n + 13` with signature `(5, 8)`, state by state. -/
def cyc13_8 : List ℕ := [211, 323, 491, 743, 1121, 1688, 844, 422, 259, 395, 599, 905, 1364, 682, 341, 518,
  227, 347, 527, 797, 1202, 601, 908, 454, 287, 437, 662, 331, 503, 761, 1148, 574,
  251, 383, 581, 878, 439, 665, 1004, 502, 283, 431, 653, 986, 493, 746, 373, 566,
  319, 485, 734, 367, 557, 842, 421, 638]

/-- The cycle of `3n + 13` through `131`, signature `(15, 24)`. -/
def cyc13_24 : List ℕ := [131, 203, 311, 473, 716, 358, 179, 275, 419, 635, 959, 1445, 2174, 1087, 1637, 2462,
  1231, 1853, 2786, 1393, 2096, 1048, 524, 262]

/-- Every cycle of `3n + 13` of slope `8 / 5` lies on one of the seven `(5, 8)` cycles or on
the `(15, 24)` cycle through `131`.  The cycles through `1` and `13` have slope `4` and `2`. -/
theorem valley_wall_q13_slope_8_5 (w : List Bool) (x : ℕ) (hx : 0 < x) (hw : w ≠ [])
    (hsl : 5 * w.length = 8 * w.count true) (htr : ghostTrace 13 w x x) :
    x ∈ cyc13_8 ∨ x ∈ cyc13_24 := by
  have hS : 0 < w.length := List.length_pos_iff.mpr hw
  have hK : 0 < w.count true := by omega
  have hall : x ∈ [1, 8, 4, 2] ++ ([13, 26] ++ (cyc13_8 ++ cyc13_24)) :=
    cycle_mem_of_valley 13 (by decide) 414 69 _ (by decide +kernel) (by decide +kernel)
      w x hx htr (slope_lt (3 * 414 + 13) 414 5 8 _ _ hK hsl (by decide))
  rcases List.mem_append.mp hall with h1 | h2
  · exact absurd h1 (not_mem_closed_of_ceiling 13 1 (by decide) [1, 8, 4, 2] (by decide)
      (by decide) w x hx htr (slope_gt (3 * 1 + 13) 1 5 8 _ _ hK hsl (by decide)))
  · rcases List.mem_append.mp h2 with h3 | h4
    · exact absurd h3 (not_mem_closed_of_ceiling 13 13 (by decide) [13, 26] (by decide)
        (by decide) w x hx htr (slope_gt (3 * 13 + 13) 13 5 8 _ _ hK hsl (by decide)))
    · exact List.mem_append.mp h4

/-- **Complete classification of `Q_g ∣ C(w)` at the base `(5, 8)`, all words, all `g`.**
Let `w` be any word of length `8 g` with `5 g` odd steps and suppose
`Q_g(2^8, 3^5) = (2^(8g) - 3^(5g)) / 13` divides `C(w)`.  Then the cofactor `x = C(w) / Q_g`
is not divisible by `13` (so `2^(8g) - 3^(5g) ∤ C(w)`: no `3n + 1` cycle), and either `x` is one
of the 56 states of the seven `(5, 8)` cycles and `w` has period `8`, or `x` is one of the 24
states of the cycle through `131`, `3 ∣ g`, and `w` has period `24` (the genuinely unbalanced
solution of Wave 12E's `full_cancellation_unbalanced_5_8`).  There is nothing else. -/
theorem full_Q_classification_5_8 (w : List Bool) (g : ℕ) (hg : 0 < g)
    (hlen : w.length = 8 * g) (hcnt : w.count true = 5 * g)
    (hdvd : ((2 : ℤ) ^ (8 * g) - 3 ^ (5 * g)) ∣ 13 * (ghostSum w : ℤ)) :
    ∃ x : ℕ, ghostTrace 13 w x x ∧ (x : ℤ) * (2 ^ (8 * g) - 3 ^ (5 * g)) = 13 * ghostSum w ∧
      ¬ 13 ∣ x ∧
      ((x ∈ cyc13_8 ∧ w.rotate 8 = w) ∨ (x ∈ cyc13_24 ∧ 3 ∣ g ∧ w.rotate 24 = w)) := by
  have hlt : 3 ^ w.count true < 2 ^ w.length := by
    rw [hlen, hcnt, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left (by norm_num) (by omega)
  have hdvd' : ((2 : ℤ) ^ w.length - 3 ^ w.count true) ∣ ((13 : ℕ) : ℤ) * (ghostSum w : ℤ) := by
    rw [hlen, hcnt]
    exact_mod_cast hdvd
  obtain ⟨x, hx, htr, heq⟩ := trace_of_dvd 13 (by decide) w (by omega) hlt hdvd'
  have hw : w ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
    omega
  rw [hlen, hcnt] at heq
  refine ⟨x, htr, by exact_mod_cast heq, ?_⟩
  have hper := ghostTrace_iterate 13 w x x htr
  rcases valley_wall_q13_slope_8_5 w x hx hw (by omega) htr with h8 | h24
  · have hp : ∀ y ∈ cyc13_8, (ghostStep 13)^[8] y = y ∧ ¬ 13 ∣ y := by decide +kernel
    exact ⟨(hp x h8).2, Or.inl ⟨h8, cycle_word_period 13 w x htr 8 (hp x h8).1⟩⟩
  · have hp : ∀ y ∈ cyc13_24, (ghostStep 13)^[24] y = y ∧ ¬ 13 ∣ y ∧
        (ghostStep 13)^[8] y ≠ y ∧ (ghostStep 13)^[16] y ≠ y := by decide +kernel
    obtain ⟨h24p, hnd, hn8, hn16⟩ := hp x h24
    refine ⟨hnd, Or.inr ⟨h24, ?_, cycle_word_period 13 w x htr 24 h24p⟩⟩
    have hmod := iterate_mod_period (ghostStep 13) 24 x h24p w.length
    rw [hper, hlen] at hmod
    have hcases : 8 * g % 24 = 0 ∨ 8 * g % 24 = 8 ∨ 8 * g % 24 = 16 := by omega
    rcases hcases with h0 | h0 | h0
    · omega
    · rw [h0] at hmod
      exact absurd hmod.symm hn8
    · rw [h0] at hmod
      exact absurd hmod.symm hn16

/-- The five cycles of `3n + 47` with signature `(4, 7)`, state by state. -/
def cyc47_7 : List ℕ := [65, 121, 205, 331, 520, 260, 130, 89, 157, 259, 412, 206, 103, 178,
  73, 133, 223, 358, 179, 292, 146, 85, 151, 250, 125, 211, 340, 170,
  101, 175, 286, 143, 238, 119, 202]

/-- The cycle of `3n + 47` through `25`, signature `(16, 28)`. -/
def cyc47_28 : List ℕ := [25, 61, 115, 196, 98, 49, 97, 169, 277, 439, 682, 341, 535, 826,
  413, 643, 988, 494, 247, 394, 197, 319, 502, 251, 400, 200, 100, 50]

/-- Every cycle of `3n + 47` of slope `7 / 4` lies on one of the five `(4, 7)` cycles or on
the `(16, 28)` cycle through `25`.  The cycle through `5` (signature `(7, 18)`) and the cycle
`47 → 94` have other slopes. -/
theorem valley_wall_q47_slope_7_4 (w : List Bool) (x : ℕ) (hx : 0 < x) (hw : w ≠ [])
    (hsl : 4 * w.length = 7 * w.count true) (htr : ghostTrace 47 w x x) :
    x ∈ cyc47_7 ∨ x ∈ cyc47_28 := by
  have hS : 0 < w.length := List.length_pos_iff.mpr hw
  have hK : 0 < w.count true := by omega
  have hall : x ∈ [5, 31, 70, 35, 76, 38, 19, 52, 26, 13, 43, 88, 44, 22, 11, 40, 20, 10] ++
      ([47, 94] ++ (cyc47_7 ++ cyc47_28)) :=
    cycle_mem_of_valley 47 (by decide) 130 41 _ (by decide +kernel) (by decide +kernel)
      w x hx htr (slope_lt (3 * 130 + 47) 130 4 7 _ _ hK hsl (by decide))
  rcases List.mem_append.mp hall with h1 | h2
  · exact absurd h1 (not_mem_closed_of_ceiling 47 43 (by decide) _ (by decide)
      (by decide) w x hx htr (slope_gt (3 * 43 + 47) 43 4 7 _ _ hK hsl (by decide)))
  · rcases List.mem_append.mp h2 with h3 | h4
    · exact absurd h3 (not_mem_closed_of_ceiling 47 47 (by decide) [47, 94] (by decide)
        (by decide) w x hx htr (slope_gt (3 * 47 + 47) 47 4 7 _ _ hK hsl (by decide)))
    · exact List.mem_append.mp h4

/-- **Complete classification of `Q_g ∣ C(w)` at the base `(4, 7)`, all words, all `g`.**
For any word `w` of length `7 g` with `4 g` odd steps, if `Q_g(2^7, 3^4) = (2^(7g) - 3^(4g)) / 47`
divides `C(w)`, then the cofactor `x` is not divisible by `47`, and either `x` is one of the 35
states of the five `(4, 7)` cycles and `w` has period `7`, or `x` is one of the 28 states of the
cycle through `25`, `4 ∣ g`, and `w` has period `28` (Wave 12E's
`full_cancellation_unbalanced_4_7`). -/
theorem full_Q_classification_4_7 (w : List Bool) (g : ℕ) (hg : 0 < g)
    (hlen : w.length = 7 * g) (hcnt : w.count true = 4 * g)
    (hdvd : ((2 : ℤ) ^ (7 * g) - 3 ^ (4 * g)) ∣ 47 * (ghostSum w : ℤ)) :
    ∃ x : ℕ, ghostTrace 47 w x x ∧ (x : ℤ) * (2 ^ (7 * g) - 3 ^ (4 * g)) = 47 * ghostSum w ∧
      ¬ 47 ∣ x ∧
      ((x ∈ cyc47_7 ∧ w.rotate 7 = w) ∨ (x ∈ cyc47_28 ∧ 4 ∣ g ∧ w.rotate 28 = w)) := by
  have hlt : 3 ^ w.count true < 2 ^ w.length := by
    rw [hlen, hcnt, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left (by norm_num) (by omega)
  have hdvd' : ((2 : ℤ) ^ w.length - 3 ^ w.count true) ∣ ((47 : ℕ) : ℤ) * (ghostSum w : ℤ) := by
    rw [hlen, hcnt]
    exact_mod_cast hdvd
  obtain ⟨x, hx, htr, heq⟩ := trace_of_dvd 47 (by decide) w (by omega) hlt hdvd'
  have hw : w ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
    omega
  rw [hlen, hcnt] at heq
  refine ⟨x, htr, by exact_mod_cast heq, ?_⟩
  have hper := ghostTrace_iterate 47 w x x htr
  rcases valley_wall_q47_slope_7_4 w x hx hw (by omega) htr with h7 | h28
  · have hp : ∀ y ∈ cyc47_7, (ghostStep 47)^[7] y = y ∧ ¬ 47 ∣ y := by decide +kernel
    exact ⟨(hp x h7).2, Or.inl ⟨h7, cycle_word_period 47 w x htr 7 (hp x h7).1⟩⟩
  · have hp : ∀ y ∈ cyc47_28, (ghostStep 47)^[28] y = y ∧ ¬ 47 ∣ y ∧
        (ghostStep 47)^[7] y ≠ y ∧ (ghostStep 47)^[14] y ≠ y ∧ (ghostStep 47)^[21] y ≠ y := by
      decide +kernel
    obtain ⟨h28p, hnd, hn7, hn14, hn21⟩ := hp x h28
    refine ⟨hnd, Or.inr ⟨h28, ?_, cycle_word_period 47 w x htr 28 h28p⟩⟩
    have hmod := iterate_mod_period (ghostStep 47) 28 x h28p w.length
    rw [hper, hlen] at hmod
    have hcases : 7 * g % 28 = 0 ∨ 7 * g % 28 = 7 ∨ 7 * g % 28 = 14 ∨ 7 * g % 28 = 21 := by
      omega
    rcases hcases with h0 | h0 | h0 | h0
    · omega
    · rw [h0] at hmod
      exact absurd hmod.symm hn7
    · rw [h0] at hmod
      exact absurd hmod.symm hn14
    · rw [h0] at hmod
      exact absurd hmod.symm hn21

end Collatz.Wave13E

/-! ## Axiom audit -/

#print axioms Collatz.Wave13E.itvNil_sound
#print axioms Collatz.Wave13E.itvBit_sound
#print axioms Collatz.Wave13E.itvCat_sound
#print axioms Collatz.Wave13E.runItv_sound
#print axioms Collatz.Wave13E.slpItv_sound
#print axioms Collatz.Wave13E.ghost_cycle_state
#print axioms Collatz.Wave13E.ghost_cycle_periodic
#print axioms Collatz.Wave13E.floor_of_sound
#print axioms Collatz.Wave13E.cycle_floor_of_sound
#print axioms Collatz.Wave13E.integer_cycle_floor_of_sound
#print axioms Collatz.Wave13E.slp_floor
#print axioms Collatz.Wave13E.slp_floor_ge_two_pow_71
#print axioms Collatz.Wave13E.slp_integer_cycle_ge_two_pow_71
#print axioms Collatz.Wave13E.slp_denominator_enclosure
#print axioms Collatz.Wave13E.barina_wave12_witness_floors
#print axioms Collatz.Wave13E.barina_denominator_enclosures
#print axioms Collatz.Wave13E.barina_standard_word_floors
#print axioms Collatz.Wave13E.barina_n27_multi_switch_witness
#print axioms Collatz.Wave13E.barina_n27_nonconsecutive_witness
#print axioms Collatz.Wave13E.barina_n25_g2_multi_switch_witness
#print axioms Collatz.Wave13E.barina_n27_g2_multi_switch_witness
#print axioms Collatz.Wave13E.window_identity
#print axioms Collatz.Wave13E.ghostSum_diff_width
#print axioms Collatz.Wave13E.window_rigidity
#print axioms Collatz.Wave13E.SwitchPath.length_eq
#print axioms Collatz.Wave13E.SwitchPath.count_eq
#print axioms Collatz.Wave13E.SwitchPath.diff_bound
#print axioms Collatz.Wave13E.switch_count_lower_bound
#print axioms Collatz.Wave13E.coprime_denominator
#print axioms Collatz.Wave13E.window_span_lower
#print axioms Collatz.Wave13E.denominator_rigidity_of_gap
#print axioms Collatz.Wave13E.barina_n27_switch_rigidity
#print axioms Collatz.Wave13E.cycle_word_period
#print axioms Collatz.Wave13E.g2_all_words_wall
#print axioms Collatz.Wave13E.g2_wall_one
#print axioms Collatz.Wave13E.g2_wall_succ
#print axioms Collatz.Wave13E.g2_wall_sporadic_widths
#print axioms Collatz.Wave13E.g2_wall_fails_2_6
#print axioms Collatz.Wave13E.iterate_mod_period
#print axioms Collatz.Wave13E.trace_of_dvd
#print axioms Collatz.Wave13E.valley_wall_q13_slope_8_5
#print axioms Collatz.Wave13E.full_Q_classification_5_8
#print axioms Collatz.Wave13E.valley_wall_q47_slope_7_4
#print axioms Collatz.Wave13E.full_Q_classification_4_7
