import Collatz.Statement

namespace Collatz.Wave1.ReverseTree

private theorem iter_append (a b n : Nat) :
    iter (a + b) n = iter b (iter a n) := by
  induction a generalizing n with
  | zero => simp [iter]
  | succ a ih => simpa [Nat.succ_add, iter] using ih (step n)

private theorem iter_pos {n : Nat} (hn : 0 < n) (k : Nat) : 0 < iter k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    apply ih
    unfold step
    split <;> omega

/-- Strict descent at an input greater than one, in the frozen standard clock. -/
def Drops (n : Nat) : Prop := ∃ k, iter k n < n

theorem conjecture_iff_finite_stopping :
    Conjecture ↔ ∀ n, 1 < n → Drops n := by
  constructor
  · intro h n hn
    obtain ⟨k, hk⟩ := h n (by omega)
    exact ⟨k, hk ▸ hn⟩
  · intro h n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hone : n = 1
      · exact ⟨0, hone⟩
      · obtain ⟨k, hk⟩ := h n (by omega)
        obtain ⟨j, hj⟩ := ih (iter k n) hk (iter_pos hn k)
        exact ⟨k + j, (iter_append k j n).trans hj⟩

/-- The odd constructor omits the redundant edge from 4 to the root 1. -/
inductive Reachable : Nat → Prop
  | root : Reachable 1
  | double {m : Nat} : Reachable m → Reachable (2 * m)
  | odd {m : Nat} : m % 2 = 1 → 1 < m → Reachable (3 * m + 1) → Reachable m

theorem reachable_iff_hits_one (n : Nat) :
    Reachable n ↔ ∃ k, iter k n = 1 := by
  constructor
  · intro h
    induction h with
    | root => exact ⟨0, rfl⟩
    | @double m _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, by simpa [iter, step] using hk⟩
    | @odd m ho _ _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, by simpa [iter, step, ho] using hk⟩
  · rintro ⟨k, hk⟩
    induction k generalizing n with
    | zero =>
      change n = 1 at hk
      exact hk ▸ Reachable.root
    | succ k ih =>
      have hnext := ih (step n) hk
      by_cases he : n % 2 = 0
      · have hm : Reachable (n / 2) := by simpa [step, he] using hnext
        have hrepr : 2 * (n / 2) = n := by omega
        exact hrepr ▸ Reachable.double hm
      · by_cases hone : n = 1
        · exact hone ▸ Reachable.root
        · exact Reachable.odd (by omega) (by omega) (by simpa [step, he] using hnext)

/-- One shortcut step consumes one standard step on even inputs and two on odd inputs. -/
def short (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def shortIter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => shortIter k (short n)

theorem shortIter_standard (j n : Nat) :
    ∃ k, k ≤ 2 * j ∧ shortIter j n = iter k n := by
  induction j generalizing n with
  | zero => exact ⟨0, by omega, rfl⟩
  | succ j ih =>
    obtain ⟨k, hk, he⟩ := ih (short n)
    by_cases hn : n % 2 = 0
    · refine ⟨k + 1, by omega, ?_⟩
      simpa [shortIter, iter, short, step, hn] using he
    · have heven : (3 * n + 1) % 2 = 0 := by omega
      refine ⟨k + 2, by omega, ?_⟩
      simpa [shortIter, iter, short, step, hn, heven] using he

/-- A line represents every integer `base + slope * t`, with the same free parameter
on all lines in one trace. -/
structure Line where
  base : Nat
  slope : Nat
  deriving DecidableEq

def Line.value (line : Line) (t : Nat) : Nat := line.base + line.slope * t

def Line.next (line : Line) : Line :=
  ⟨short line.base,
    if line.base % 2 = 0 then line.slope / 2 else 3 * (line.slope / 2)⟩

private theorem Line.next_sound (line : Line) (h : line.slope % 2 = 0) (t : Nat) :
    line.next.value t = short (line.value t) := by
  cases line with
  | mk r s =>
    change s % 2 = 0 at h
    have hs : s = 2 * (s / 2) := by omega
    generalize hc : s / 2 = c at hs ⊢
    subst s
    simp only [next, value, Nat.mul_div_cancel_left _ (by decide : 0 < 2), short,
      Nat.mul_assoc, Nat.add_mul_mod_self_left]
    split <;> (try simp only [Nat.mul_assoc]) <;> omega

/-- Return a uniform descent certificate only if both base and slope prove the
strict comparison. A crossing of two lines yields no verdict. -/
private def compareLine (target curr : Line) (later : Option Bool) : Option Bool :=
  if curr.base < target.base ∧ curr.slope ≤ target.slope then some true
  else if target.base ≤ curr.base ∧ target.slope ≤ curr.slope then later
  else none

/-- `some true` certifies descent, `some false` certifies survival for the
entire horizon, and `none` leaves the cylinder undecided. -/
def classify (target : Line) : Nat → Line → Option Bool
  | 0, curr => compareLine target curr (some false)
  | d + 1, curr => compareLine target curr
      (if curr.slope % 2 = 0 then classify target d curr.next else none)

private theorem line_lt {target curr : Line} (t : Nat)
    (h : curr.base < target.base ∧ curr.slope ≤ target.slope) :
    curr.value t < target.value t := by
  have := Nat.mul_le_mul_right t h.2
  unfold Line.value
  omega

private theorem line_le {target curr : Line} (t : Nat)
    (h : target.base ≤ curr.base ∧ target.slope ≤ curr.slope) :
    target.value t ≤ curr.value t := by
  have := Nat.mul_le_mul_right t h.2
  unfold Line.value
  omega

private theorem short_drops_succ (d x bound : Nat) :
    (∃ j, j ≤ d + 1 ∧ shortIter j x < bound) ↔
      x < bound ∨ ∃ j, j ≤ d ∧ shortIter j (short x) < bound := by
  constructor
  · rintro ⟨j, hj, h⟩
    cases j with
    | zero => exact Or.inl h
    | succ j => exact Or.inr ⟨j, by omega, h⟩
  · rintro (h | ⟨j, hj, h⟩)
    · exact ⟨0, by omega, h⟩
    · exact ⟨j + 1, by omega, h⟩

/-- Sound for every successful verdict, including the negative verdict. -/
theorem classify_sound (target curr : Line) (d t : Nat) (b : Bool)
    (hc : classify target d curr = some b) :
    (∃ j, j ≤ d ∧ shortIter j (curr.value t) < target.value t) ↔ b = true := by
  induction d generalizing curr with
  | zero =>
    simp only [classify, compareLine] at hc
    split at hc
    next h =>
      simp_all [shortIter, line_lt t h]
    next =>
      split at hc
      next h => simp_all [shortIter, Nat.not_lt_of_ge (line_le t h)]
      next => contradiction
  | succ d ih =>
    rw [short_drops_succ]
    simp only [classify, compareLine] at hc
    split at hc
    next h => simp_all [line_lt t h]
    next =>
      split at hc
      next h =>
        split at hc
        next he =>
          rw [← Line.next_sound curr he]
          simpa [Nat.not_lt_of_ge (line_le t h)] using ih curr.next hc
        next => contradiction
      next => contradiction

/-- The first member greater than one in the residue, followed by its translates. -/
private def cylinder8 (r : Nat) : Line := ⟨if r < 2 then 256 + r else r, 256⟩

def survivors8 : List Nat :=
  [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223,
   231, 239, 251, 255]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem classifications8 (r : Fin 256) :
    classify (cylinder8 r) 8 (cylinder8 r) = some (decide (r.val ∉ survivors8)) := by
  have h : ∀ x : Fin 256,
      classify (cylinder8 x) 8 (cylinder8 x) = some (decide (x.val ∉ survivors8)) := by
    decide
  exact h r

/-- Exact for all positive starts above one in every cylinder. -/
theorem depth_eight_exact (n : Nat) (hn : 1 < n) :
    (∃ j, j ≤ 8 ∧ shortIter j n < n) ↔ n % 256 ∉ survivors8 := by
  let r : Fin 256 := ⟨n % 256, Nat.mod_lt _ (by decide)⟩
  obtain ⟨t, ht⟩ : ∃ t, (cylinder8 r).value t = n := by
    change ∃ t, (if n % 256 < 2 then 256 + n % 256 else n % 256) + 256 * t = n
    split
    · exact ⟨n / 256 - 1, by omega⟩
    · exact ⟨n / 256, by omega⟩
  have h := classify_sound (cylinder8 r) (cylinder8 r) 8 t _ (classifications8 r)
  simpa [ht, r] using h

theorem conjecture_iff_survivors8 :
    Conjecture ↔ ∀ n, 1 < n → n % 256 ∈ survivors8 → Drops n := by
  rw [conjecture_iff_finite_stopping]
  constructor
  · intro h n hn _
    exact h n hn
  · intro h n hn
    by_cases hs : n % 256 ∈ survivors8
    · exact h n hn hs
    · obtain ⟨j, _, hj⟩ := (depth_eight_exact n hn).2 hs
      obtain ⟨k, _, hk⟩ := shortIter_standard j n
      exact ⟨k, hk ▸ hj⟩

private theorem odd_lift {n d : Nat} (h : 2 ^ (d + 1) ∣ n + 1) :
    n % 2 ≠ 0 ∧ 2 * (short n + 1) = 3 * (n + 1) ∧ 2 ^ d ∣ short n + 1 := by
  obtain ⟨m, hm⟩ := h
  have hp : n + 1 = 2 * (2 ^ d * m) := by
    rw [hm, Nat.pow_succ]
    ac_rfl
  have ho : n % 2 ≠ 0 := by omega
  simp only [short, ite_eq_right ho]
  refine ⟨ho, by omega, 3 * m, ?_⟩
  have he : 2 ^ d * (3 * m) = 3 * (2 ^ d * m) := by ac_rfl
  omega

/-- The all-odd prefix: `2^d ∣ n+1` prevents a strict drop for all `d` shortcut steps. -/
theorem all_odd_prefix (d n : Nat) (hd : 2 ^ d ∣ n + 1) :
    ∀ j, j ≤ d → n ≤ shortIter j n := by
  induction d generalizing n with
  | zero =>
    intro j hj
    have : j = 0 := by omega
    simp [this, shortIter]
  | succ d ih =>
    obtain ⟨ho, _, hnext⟩ := odd_lift hd
    intro j hj
    cases j with
    | zero => exact Nat.le_refl _
    | succ j =>
      have hmono : n ≤ short n := by simp [short, ho]; omega
      exact Nat.le_trans hmono (ih _ hnext j (by omega))

theorem no_uniform_short_horizon (d : Nat) :
    ∃ n, 1 < n ∧ ∀ j, j ≤ d → n ≤ shortIter j n := by
  have hp : 0 < 2 ^ d := Nat.pow_pos (by decide)
  refine ⟨2 ^ d * 4 - 1, by omega, all_odd_prefix _ _ ?_⟩
  exact ⟨4, by omega⟩

private def image : Nat → Line → Option Line
  | 0, line => some line
  | j + 1, line =>
    if line.slope % 2 = 0 then image j line.next else none

private theorem image_sound {j : Nat} {src dest : Line} (h : image j src = some dest) (t : Nat) :
    shortIter j (src.value t) = dest.value t := by
  induction j generalizing src with
  | zero =>
    simp only [image, Option.some.injEq] at h
    simp [shortIter, h]
  | succ j ih =>
    simp only [image] at h
    split at h
    next he => simpa [shortIter, Line.next_sound src he] using ih h
    next => contradiction

private theorem merge_of_images (j : Nat) (x y z : Line)
    (hx : image j x = some z) (hy : image j y = some z) (t : Nat) :
    shortIter j (x.value t) = shortIter j (y.value t) :=
  (image_sound hx t).trans (image_sound hy t).symm

/-- Three pure-sieve survivors merge with their smaller immediate neighbors. -/
theorem survivor_merges (t : Nat) :
    shortIter 8 (63 + 256 * t) = shortIter 8 (62 + 256 * t) ∧
    shortIter 6 (207 + 256 * t) = shortIter 6 (206 + 256 * t) ∧
    shortIter 7 (223 + 256 * t) = shortIter 7 (222 + 256 * t) := by
  exact ⟨merge_of_images 8 ⟨63, 256⟩ ⟨62, 256⟩ ⟨182, 729⟩ rfl rfl t,
         merge_of_images 6 ⟨207, 256⟩ ⟨206, 256⟩ ⟨263, 324⟩ rfl rfl t,
         merge_of_images 7 ⟨223, 256⟩ ⟨222, 256⟩ ⟨425, 486⟩ rfl rfl t⟩

/-- For the standard map, a smaller positive trajectory can meet the current
one at different times. -/
def JoinsSmaller (n : Nat) : Prop :=
  ∃ m, 0 < m ∧ m < n ∧ ∃ a b, iter a n = iter b m

private theorem join_of_drop {n : Nat} (hn : 0 < n) (h : Drops n) : JoinsSmaller n := by
  obtain ⟨k, hk⟩ := h
  exact ⟨_, iter_pos hn k, hk, k, 0, rfl⟩

private theorem forward_step {n : Nat} (h : ∃ k, iter k n = 1) :
    ∃ k, iter k (step n) = 1 := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero =>
    change n = 1 at hk
    subst n
    exact ⟨2, rfl⟩
  | succ k => exact ⟨k, hk⟩

private theorem forward_iter {n : Nat} (h : ∃ k, iter k n = 1) (j : Nat) :
    ∃ k, iter k (iter j n) = 1 := by
  induction j generalizing n with
  | zero => exact h
  | succ j ih => exact ih (forward_step h)

/-- A ranking can use any well-founded relation on starts (for example the
pullback of a lexicographic rank). Each non-root start needs a smaller-rank
positive trajectory meeting it in the actual, unbounded standard graph. -/
theorem conjecture_of_wellFounded_joins (r : Nat → Nat → Prop) (wf : WellFounded r)
    (h : ∀ n, 1 < n → ∃ m, 0 < m ∧ r m n ∧ ∃ a b, iter a n = iter b m) :
    Conjecture := by
  intro n
  apply wf.induction n
  intro x ih hx
  by_cases hone : x = 1
  · exact ⟨0, hone⟩
  · obtain ⟨m, hm, hlt, a, b, hab⟩ := h x (by omega)
    obtain ⟨j, hj⟩ := forward_iter (ih m hlt hm) b
    exact ⟨a + j, by rwa [iter_append, hab]⟩

theorem conjecture_iff_joins_smaller :
    Conjecture ↔ ∀ n, 1 < n → JoinsSmaller n := by
  constructor
  · intro h n hn
    exact join_of_drop (by omega) (conjecture_iff_finite_stopping.mp h n hn)
  · exact conjecture_of_wellFounded_joins (· < ·) Nat.lt_wfRel.wf

def residual8 : List Nat :=
  [27, 31, 47, 71, 91, 103, 111, 127, 155, 159, 167, 191, 231, 239, 251, 255]

set_option maxRecDepth 4096 in
private theorem residual_cases (r : Fin 256) :
    r.val ∈ survivors8 → r.val ∉ residual8 → r.val = 63 ∨ r.val = 207 ∨ r.val = 223 := by
  have h : ∀ x : Fin 256,
      x.val ∈ survivors8 → x.val ∉ residual8 → x.val = 63 ∨ x.val = 207 ∨ x.val = 223 := by
    decide
  exact h r

private theorem join_of_short_merge {n m i j : Nat} (hm : 0 < m) (hlt : m < n)
    (h : shortIter i n = shortIter j m) : JoinsSmaller n := by
  obtain ⟨a, _, ha⟩ := shortIter_standard i n
  obtain ⟨b, _, hb⟩ := shortIter_standard j m
  exact ⟨m, hm, hlt, a, b, ha.symm.trans (h.trans hb)⟩

/-- It suffices to construct a smaller positive joining trajectory on the
sixteen remaining classes, with no depth limit on the new witnesses. -/
theorem conjecture_iff_residual8 :
    Conjecture ↔ ∀ n, 1 < n → n % 256 ∈ residual8 → JoinsSmaller n := by
  rw [conjecture_iff_joins_smaller]
  constructor
  · intro h n hn _
    exact h n hn
  · intro h n hn
    by_cases hr : n % 256 ∈ residual8
    · exact h n hn hr
    by_cases hs : n % 256 ∈ survivors8
    · obtain ⟨h63, h207, h223⟩ := survivor_merges (n / 256)
      rcases residual_cases ⟨n % 256, Nat.mod_lt _ (by decide)⟩ hs hr with hx | hx | hx
      · have hx' : n % 256 = 63 := hx
        have hn' : 63 + 256 * (n / 256) = n := by omega
        rw [hn'] at h63
        exact join_of_short_merge (by omega) (by omega) h63
      · have hx' : n % 256 = 207 := hx
        have hn' : 207 + 256 * (n / 256) = n := by omega
        rw [hn'] at h207
        exact join_of_short_merge (by omega) (by omega) h207
      · have hx' : n % 256 = 223 := hx
        have hn' : 223 + 256 * (n / 256) = n := by omega
        rw [hn'] at h223
        exact join_of_short_merge (by omega) (by omega) h223
    · obtain ⟨j, _, hj⟩ := (depth_eight_exact n hn).2 hs
      obtain ⟨k, _, hk⟩ := shortIter_standard j n
      exact join_of_drop (by omega) ⟨k, hk ▸ hj⟩

/-- Unequal-slope coalescence on a ternary refinement, using different times. -/
theorem mixed_merge (t : Nat) :
    shortIter 1 (273 + 4374 * t) = shortIter 12 (255 + 4096 * t) :=
  (image_sound (src := ⟨273, 4374⟩) (dest := ⟨410, 6561⟩) (j := 1) rfl t).trans
    (image_sound (src := ⟨255, 4096⟩) (dest := ⟨410, 6561⟩) (j := 12) rfl t).symm

theorem mixed_joins_smaller (t : Nat) : JoinsSmaller (273 + 4374 * t) :=
  join_of_short_merge (by omega) (by omega) (mixed_merge t)

private theorem odd_exact (d n : Nat) (hd : 2 ^ d ∣ n + 1) :
    2 ^ d * (shortIter d n + 1) = 3 ^ d * (n + 1) := by
  induction d generalizing n with
  | zero => simp [shortIter]
  | succ d ih =>
    obtain ⟨_, hnext, hdiv⟩ := odd_lift hd
    calc
      _ = 2 * (2 ^ d * (shortIter d (short n) + 1)) := by
        simp only [Nat.pow_succ, shortIter]; ac_rfl
      _ = 2 * (3 ^ d * (short n + 1)) := by rw [ih _ hdiv]
      _ = 3 ^ d * (2 * (short n + 1)) := by ac_rfl
      _ = _ := by rw [hnext, Nat.pow_succ]; ac_rfl

private theorem odd_dominates (d n : Nat) (hd : 2 ^ d ∣ n + 1) (m j : Nat)
    (hm : m < n) (hj : j ≤ d) : shortIter j m < shortIter d n := by
  induction d generalizing n m j with
  | zero =>
    have : j = 0 := by omega
    simpa [this, shortIter] using hm
  | succ d ih =>
    cases j with
    | zero => exact Nat.lt_of_lt_of_le hm (all_odd_prefix _ _ hd _ (Nat.le_refl _))
    | succ j =>
      obtain ⟨ho, _, hdiv⟩ := odd_lift hd
      have hlt : short m < short n := by
        simp only [short, ite_eq_right ho]
        split <;> omega
      exact ih (short n) hdiv (short m) j hlt (by omega)

/-- Linear coefficient before dividing by 2 to the power of the word length. -/
private def weight : Nat → Nat → Nat
  | 0, _ => 1
  | j + 1, n => (if n % 2 = 0 then 1 else 3) * weight j (short n)

private theorem weight_dvd (j n : Nat) : weight j n ∣ 3 ^ j := by
  induction j generalizing n with
  | zero => simp [weight]
  | succ j ih =>
    have hf : (if n % 2 = 0 then 1 else 3) ∣ 3 := by split <;> decide
    simpa only [weight, Nat.pow_add_one'] using Nat.mul_dvd_mul hf (ih (short n))

private theorem weight_pos (j n : Nat) : 0 < weight j n :=
  Nat.pos_of_dvd_of_pos (weight_dvd j n) (Nat.pow_pos (by decide))

/-- Two one-sided offset estimates. The lower bound uses shifted coordinates;
the upper uses the maximal additive offset attained on the all-odd word. -/
private theorem weight_bounds (j n : Nat) :
    weight j n * (n + 1) ≤ 2 ^ j * (shortIter j n + 1) ∧
    2 ^ j * (shortIter j n + 1) ≤ weight j n * n + 3 ^ j := by
  induction j generalizing n with
  | zero => simp [weight, shortIter]
  | succ j ih =>
    let f := if n % 2 = 0 then 1 else 3
    let w := weight j (short n)
    have hstep : f * (n + 1) ≤ 2 * (short n + 1) ∧ 2 * short n ≤ f * n + 1 := by
      simp [f, short]
      split <;> omega
    have hw : w ≤ 3 ^ j := Nat.le_of_dvd (Nat.pow_pos (by decide)) (weight_dvd j _)
    obtain ⟨hl, hu⟩ := ih (short n)
    change f * w * (n + 1) ≤ 2 ^ (j + 1) * (shortIter j (short n) + 1) ∧
      2 ^ (j + 1) * (shortIter j (short n) + 1) ≤ f * w * n + 3 ^ (j + 1)
    rw [Nat.pow_add_one', Nat.pow_add_one', Nat.mul_assoc 2 (2 ^ j)]
    constructor
    · calc
        _ = w * (f * (n + 1)) := by ac_rfl
        _ ≤ w * (2 * (short n + 1)) := Nat.mul_le_mul_left w hstep.1
        _ = 2 * (w * (short n + 1)) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left 2 hl
    · have hs := Nat.mul_le_mul_left w hstep.2
      have h2 := Nat.mul_le_mul_left 2 hu
      change 2 * (2 ^ j * (shortIter j (short n) + 1)) ≤ 2 * (w * short n + 3 ^ j) at h2
      rw [Nat.mul_add 2 (w * short n)] at h2
      rw [Nat.mul_add w (f * n)] at hs
      have ha : 2 * (w * short n) = w * (2 * short n) := by ac_rfl
      have hb : w * (f * n) = f * w * n := by ac_rfl
      rw [ha] at h2
      rw [hb, Nat.mul_one] at hs
      omega

/-- Starting strictly below a block boundary forces the endpoint strictly
below its image under the word's linear coefficient. -/
private theorem block_bound (j n W : Nat) (h : n < 2 ^ j * W) :
    shortIter j n < weight j n * W := by
  induction j generalizing n W with
  | zero => simpa [shortIter, weight] using h
  | succ j ih =>
    let f := if n % 2 = 0 then 1 else 3
    have hnext : short n < 2 ^ j * (f * W) := by
      rw [Nat.pow_add_one', Nat.mul_assoc] at h
      have hre : 2 ^ j * (f * W) = f * (2 ^ j * W) := by ac_rfl
      rw [hre]
      simp only [f, short]
      split <;> omega
    have hr := ih _ _ hnext
    change shortIter j (short n) < (f * weight j (short n)) * W
    have he : (f * weight j (short n)) * W = weight j (short n) * (f * W) := by ac_rfl
    rwa [he]

private theorem short_append (p t n : Nat) :
    shortIter (p + t) n = shortIter t (shortIter p n) := by
  induction p generalizing n with
  | zero => simp [shortIter]
  | succ p ih => simpa [Nat.succ_add, shortIter] using ih (short n)

/-- A mixed dyadic/ternary obstruction to all joins of these lengths, with an
arbitrary smaller starting value on the other branch. -/
theorem mixed_barrier (n m s t : Nat) (h2 : 2 ^ t ∣ n + 1) (h3 : 3 ^ s ∣ n)
    (he : shortIter s m = shortIter t n) : n ≤ m := by
  by_cases hst : s ≤ t
  · by_cases hnm : m < n
    · have hlt := odd_dominates t n h2 m s hnm hst
      omega
    · omega
  let p := s - t
  have hs : s = p + t := by dsimp [p]; omega
  let z := shortIter p m
  let A := weight p m
  let B := weight t z
  let D := 2 ^ p * 3 ^ t
  have he' : shortIter t z = shortIter t n := by
    simpa only [hs, short_append] using he
  have hAB : A * B ∣ 3 ^ s := by
    rw [hs, Nat.pow_add]
    exact Nat.mul_dvd_mul (weight_dvd p m) (weight_dvd t z)
  obtain ⟨q, hq⟩ := Nat.dvd_trans hAB h3
  have hodd := odd_exact t n h2
  obtain ⟨hBl, hBu⟩ := weight_bounds t z
  change 2 ^ t * (shortIter t z + 1) ≤ B * z + 3 ^ t at hBu
  rw [he', hodd, Nat.mul_add, Nat.mul_one] at hBu
  have hscaledz : B * (A * (3 ^ t * q)) ≤ B * z := calc
    _ = 3 ^ t * n := by rw [hq]; ac_rfl
    _ ≤ _ := by omega
  have hz := (Nat.mul_le_mul_left_iff (weight_pos t z)).1 hscaledz
  have hm : D * q ≤ m := by
    by_cases hh : m < 2 ^ p * (3 ^ t * q)
    · have hc := block_bound p m _ hh
      change z < A * (3 ^ t * q) at hc
      omega
    · simpa [D, Nat.mul_assoc] using Nat.le_of_not_lt hh
  have hAl := (weight_bounds p m).1
  have hwhole : A * B * (m + 1) ≤ D * (n + 1) := calc
    _ = B * (A * (m + 1)) := by ac_rfl
    _ ≤ B * (2 ^ p * (z + 1)) := Nat.mul_le_mul_left B hAl
    _ = 2 ^ p * (B * (z + 1)) := by ac_rfl
    _ ≤ 2 ^ p * (2 ^ t * (shortIter t z + 1)) := Nat.mul_le_mul_left _ hBl
    _ = _ := by rw [he', hodd]; simp [D, Nat.mul_assoc]
  have ht : A * B * (D * q + 1) ≤ D * (A * B * q + 1) := by
    rw [← hq]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hm)) hwhole
  rw [Nat.mul_add, Nat.mul_add D, Nat.mul_one, Nat.mul_one] at ht
  have hcomm : A * B * (D * q) = D * (A * B * q) := by ac_rfl
  rw [hcomm] at ht
  have hcoef : A * B ≤ D := by omega
  rw [hq]
  exact Nat.le_trans (Nat.mul_le_mul_right q hcoef) hm

/-- Starting with 3, the lift `n ↦ (n+1)^3-1` raises both guaranteed
divisibilities, so witnesses exist without a CRT library. -/
private theorem barrier_seed (k : Nat) :
    ∃ n, 1 < n ∧ 2 ^ (k + 1) ∣ n + 1 ∧ 3 ^ (k + 1) ∣ n := by
  induction k with
  | zero => exact ⟨3, by decide, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨n, hn, h2, h3⟩ := ih
    let factor := n * n + 3 * n + 3
    have hd2 : 2 ∣ n + 1 := Nat.dvd_trans
      (by simpa using Nat.pow_dvd_pow 2 (show 1 ≤ k + 1 by omega)) h2
    have hd3 : 3 ∣ n := Nat.dvd_trans
      (by simpa using Nat.pow_dvd_pow 3 (show 1 ≤ k + 1 by omega)) h3
    have hf3 : 3 ∣ factor := by
      apply Nat.dvd_add
      · exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd hd3 _) (Nat.dvd_mul_right 3 n)
      · exact Nat.dvd_refl _
    have hid : n * factor + 1 = ((n + 1) * (n + 1)) * (n + 1) := by
      dsimp [factor]
      grind
    have hf : 1 ≤ factor := by dsimp [factor]; omega
    have hle : n ≤ n * factor := by simpa using Nat.mul_le_mul_left n hf
    refine ⟨n * factor, by omega, ?_, ?_⟩
    · rw [hid, Nat.pow_succ]
      exact Nat.dvd_mul_right_of_dvd (Nat.mul_dvd_mul h2 hd2) _
    · rw [Nat.pow_succ]
      exact Nat.mul_dvd_mul h3 hf3

/-- No finite shortcut horizon handles all starts, even if each start may
choose an arbitrary smaller input and independent meeting times. -/
theorem no_uniform_join_horizon (k : Nat) :
    ∃ n, 1 < n ∧ ∀ m s t, s ≤ k → t ≤ k →
      shortIter s m = shortIter t n → n ≤ m := by
  obtain ⟨n, hn, h2, h3⟩ := barrier_seed k
  refine ⟨n, hn, ?_⟩
  intro m s t hs ht
  exact mixed_barrier n m s t
    (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) h2)
    (Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega)) h3)

private theorem short_snoc (j n : Nat) :
    shortIter (j + 1) n = short (shortIter j n) := by
  simpa [shortIter] using short_append j 1 n

private theorem iter_snoc (j n : Nat) :
    iter (j + 1) n = step (iter j n) := by
  simpa [iter] using iter_append j 1 n

/-- A raw endpoint is either a shortcut endpoint or the even intermediate
state inside one compressed odd step. -/
private theorem standard_phase (k n : Nat) :
    (∃ j, j ≤ k ∧ shortIter j n = iter k n) ∨
    ((iter k n) % 2 = 0 ∧ ∃ j, j ≤ k ∧ shortIter j n = step (iter k n)) := by
  induction k with
  | zero => exact Or.inl ⟨0, Nat.le_refl _, rfl⟩
  | succ k ih =>
    rw [iter_snoc]
    rcases ih with ⟨j, hj, he⟩ | ⟨_, j, hj, he⟩
    · by_cases hm : iter k n % 2 = 0
      · exact Or.inl ⟨j + 1, by omega, by rw [short_snoc, he]; simp [short, step, hm]⟩
      · have heven : (3 * iter k n + 1) % 2 = 0 := by omega
        refine Or.inr ⟨by simp [step, hm, heven], j + 1, by omega, ?_⟩
        rw [short_snoc, he]
        simp [short, step, hm, heven]
    · exact Or.inl ⟨j, by omega, he⟩

/-- Choosing the even endpoint's half aligns both incoming trajectories at
a common shortcut endpoint. -/
private theorem normalize_standard (k n : Nat) :
    ∃ j, j ≤ k + 1 ∧ shortIter j n =
      (if iter k n % 2 = 0 then step (iter k n) else iter k n) := by
  rcases standard_phase k n with ⟨j, hj, he⟩ | ⟨heven, j, hj, he⟩
  · by_cases hm : iter k n % 2 = 0
    · exact ⟨j + 1, by omega, by rw [short_snoc, he]; simp [hm, short, step]⟩
    · exact ⟨j, by omega, by simpa [hm] using he⟩
  · exact ⟨j, by omega, by simpa [heven] using he⟩

/-- The unrestricted finite-coalescence obstruction in the frozen standard
clock, including ordinary stopping as the case `s = 0`. -/
theorem no_uniform_standard_join_horizon (k : Nat) :
    ∃ n, 1 < n ∧ ∀ m s t, s ≤ k → t ≤ k → iter s m = iter t n → n ≤ m := by
  obtain ⟨n, hn, h⟩ := no_uniform_join_horizon (k + 1)
  refine ⟨n, hn, ?_⟩
  intro m s t hs ht he
  obtain ⟨i, hi, hmi⟩ := normalize_standard s m
  obtain ⟨j, hj, hnj⟩ := normalize_standard t n
  rw [he] at hmi
  exact h m i j (by omega) (by omega) (hmi.trans hnj.symm)

#print axioms conjecture_iff_finite_stopping
#print axioms reachable_iff_hits_one
#print axioms shortIter_standard
#print axioms classify_sound
#print axioms depth_eight_exact
#print axioms conjecture_iff_survivors8
#print axioms all_odd_prefix
#print axioms no_uniform_short_horizon
#print axioms survivor_merges
#print axioms conjecture_of_wellFounded_joins
#print axioms conjecture_iff_joins_smaller
#print axioms conjecture_iff_residual8
#print axioms mixed_merge
#print axioms mixed_joins_smaller
#print axioms mixed_barrier
#print axioms no_uniform_join_horizon
#print axioms no_uniform_standard_join_horizon

end Collatz.Wave1.ReverseTree
