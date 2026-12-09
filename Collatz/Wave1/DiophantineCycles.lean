import Collatz.Statement

namespace Collatz.Wave1.DiophantineCycles

/-- Each entry records the number of halving steps before an odd step, in time order. -/
def offsets : Nat → Nat → List Nat
  | 0, _ => []
  | t + 1, n =>
    if n % 2 = 0 then (offsets t (Collatz.step n)).map (· + 1)
    else 0 :: offsets t (Collatz.step n)

/-- Number of actual halving steps in the first `t` unaccelerated iterations. -/
def halves : Nat → Nat → Nat
  | 0, _ => 0
  | t + 1, n => if n % 2 = 0 then halves t (Collatz.step n) + 1 else halves t (Collatz.step n)

/-- The summand at position `j` is `3^(k-1-j) * 2^A_j`. -/
def sigma : List Nat → Nat
  | [] => 0
  | a :: as => 3 ^ as.length * 2 ^ a + sigma as

private theorem sigma_shift (as : List Nat) :
    sigma (as.map (· + 1)) = 2 * sigma as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [sigma, ih, Nat.pow_succ]; grind

theorem step_count (t n : Nat) : (offsets t n).length + halves t n = t := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    specialize ih (Collatz.step n)
    by_cases h : n % 2 = 0 <;> simp [offsets, halves, h] <;> omega

/-- Affine identity for every finite prefix of the frozen, unaccelerated map. -/
theorem trajectory_equation (t n : Nat) :
    Collatz.iter t n * 2 ^ halves t n = n * 3 ^ (offsets t n).length + sigma (offsets t n) := by
  induction t generalizing n with
  | zero => simp [Collatz.iter, halves, offsets, sigma]
  | succ t ih =>
    specialize ih (Collatz.step n)
    by_cases h : n % 2 = 0
    · have hn : Collatz.step n * 2 = n := by simp [Collatz.step, h]; omega
      simp only [Collatz.iter, halves, offsets, h, ite_true, Nat.pow_succ, List.length_map,
        sigma_shift]
      calc
        _ = (Collatz.iter t (Collatz.step n) * 2 ^ halves t (Collatz.step n)) * 2 := by ac_rfl
        _ = _ := by rw [ih, ← hn]; grind
    · have hn : Collatz.step n = 3 * n + 1 := by simp [Collatz.step, h]
      simp only [Collatz.iter, halves, offsets, h, ite_false, List.length_cons, Nat.pow_succ,
        sigma, Nat.pow_zero, Nat.mul_one]
      rw [ih]
      grind

theorem fundamental_cycle_equation {t n : Nat} (closed : Collatz.iter t n = n) :
    n * 2 ^ halves t n = n * 3 ^ (offsets t n).length + sigma (offsets t n) := by
  simpa only [closed] using trajectory_equation t n

private theorem odd_step_even {n : Nat} (h : n % 2 ≠ 0) : Collatz.step n % 2 = 0 := by
  simp only [Collatz.step, h, ite_false]
  omega

private theorem even_offsets_pos (t n : Nat) (h : n % 2 = 0) :
    ∀ a ∈ offsets t n, 0 < a := by
  cases t with
  | zero => simp [offsets]
  | succ t =>
    simp only [offsets, h, ite_true, List.mem_map]
    rintro a ⟨b, _, rfl⟩
    omega

theorem offsets_increasing (t n : Nat) : (offsets t n).Pairwise (· < ·) := by
  induction t generalizing n with
  | zero => simp [offsets]
  | succ t ih =>
    by_cases h : n % 2 = 0
    · simpa [offsets, h, List.pairwise_map] using ih (Collatz.step n)
    · simp only [offsets, h, ite_false, List.pairwise_cons]
      exact ⟨even_offsets_pos _ _ (odd_step_even h), ih _⟩

private theorem even_start_halves_pos {t n : Nat} (h : n % 2 = 0)
    (last : Collatz.iter t n % 2 = 1) : 0 < halves t n := by
  cases t with
  | zero => simp [Collatz.iter, h] at last
  | succ t => simp [halves, h]

private theorem offsets_lt_halves (t n : Nat) (last : Collatz.iter t n % 2 = 1) :
    ∀ a ∈ offsets t n, a < halves t n := by
  induction t generalizing n with
  | zero => simp [offsets]
  | succ t ih =>
    have tail := ih (Collatz.step n) last
    by_cases h : n % 2 = 0
    · simp only [offsets, halves, h, ite_true, List.mem_map]
      rintro a ⟨b, hb, rfl⟩
      exact Nat.succ_lt_succ (tail _ hb)
    · simp only [offsets, halves, h, ite_false, List.mem_cons]
      rintro a (rfl | ha)
      · exact even_start_halves_pos (odd_step_even h) last
      · exact tail _ ha

/-- For a nonempty period based at an odd point, these are exactly the index
restrictions `0 = A₀ < ⋯ < Aₖ₋₁ < S` in the Syracuse formula. -/
theorem odd_cycle_offsets {t n : Nat} (period : 0 < t) (odd : n % 2 = 1)
    (closed : Collatz.iter t n = n) :
    (offsets t n).head? = some 0 ∧ (offsets t n).Pairwise (· < ·) ∧
      ∀ a ∈ offsets t n, a < halves t n := by
  refine ⟨?_, offsets_increasing _ _, offsets_lt_halves _ _ (by rw [closed, odd])⟩
  cases t with
  | zero => omega
  | succ t => simp [offsets, odd]

private theorem raw_halvings_iff (a v m : Nat) : v = 2 ^ a * m ↔
    Collatz.iter a v = m ∧ ∀ j < a, Collatz.iter j v % 2 = 0 := by
  induction a generalizing v with
  | zero => simp [Collatz.iter, eq_comm]
  | succ a ih =>
    constructor
    · intro hv
      have hx : v = (2 ^ a * m) * 2 := by rw [hv, Nat.pow_succ]; ac_rfl
      have he : v % 2 = 0 := by simp [hx]
      have hs : Collatz.step v = 2 ^ a * m := by simp [hx, Collatz.step]
      obtain ⟨hit, even⟩ := (ih _).mp hs
      refine ⟨hit, ?_⟩
      intro j hj
      cases j with
      | zero => exact he
      | succ j => exact even j (by omega)
    · rintro ⟨hit, even⟩
      have he : v % 2 = 0 := even 0 (by omega)
      have hv : Collatz.step v * 2 = v := by simp [Collatz.step, he]; omega
      have hs := (ih (Collatz.step v)).mpr ⟨hit, fun j hj => even (j+1) (by omega)⟩
      calc
        v = Collatz.step v * 2 := hv.symm
        _ = _ := by rw [hs, Nat.pow_succ]; ac_rfl

/-- A Syracuse jump to an odd endpoint is equivalent to a raw trajectory
of `a+1` steps with exactly the indicated intervening even points. -/
theorem odd_jump_iff {n m a : Nat} (odd : n % 2 = 1) (_endOdd : m % 2 = 1) :
    3 * n + 1 = 2 ^ a * m ↔
      Collatz.iter (a+1) n = m ∧ ∀ j < a, Collatz.iter (j+1) n % 2 = 0 := by
  have h : n % 2 ≠ 0 := by omega
  simpa only [Collatz.iter, Collatz.step, h, ite_false] using raw_halvings_iff a (3*n+1) m

/-- A product bound on a finite prefix given a lower bound on its odd inputs. -/
theorem trajectory_envelope (B t n : Nat)
    (lower : ∀ j < t, Collatz.iter j n % 2 = 1 → B ≤ Collatz.iter j n) :
    Collatz.iter t n * 2 ^ halves t n * B ^ (offsets t n).length ≤
      n * (3 * B + 1) ^ (offsets t n).length := by
  induction t generalizing n with
  | zero => simp [Collatz.iter, halves, offsets]
  | succ t ih =>
    have tail : ∀ j < t, Collatz.iter j (Collatz.step n) % 2 = 1 →
        B ≤ Collatz.iter j (Collatz.step n) := by
      intro j hj
      exact lower (j+1) (by omega)
    have htail := ih _ tail
    by_cases h : n % 2 = 0
    · have hn : Collatz.step n * 2 = n := by simp [Collatz.step, h]; omega
      simp only [Collatz.iter, halves, offsets, h, ite_true, Nat.pow_succ, List.length_map]
      calc
        _ = (Collatz.iter t (Collatz.step n) * 2 ^ halves t (Collatz.step n) *
            B ^ (offsets t (Collatz.step n)).length) * 2 := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right 2 htail
        _ = (Collatz.step n * 2) * (3 * B + 1) ^ (offsets t (Collatz.step n)).length := by ac_rfl
        _ = _ := by rw [hn]
    · have hn : B ≤ n := lower 0 (by omega) (Nat.mod_two_ne_zero.mp h)
      have hstep : Collatz.step n * B ≤ n * (3 * B + 1) := by
        simp only [Collatz.step, h, ite_false]
        grind
      simp only [Collatz.iter, halves, offsets, h, ite_false, List.length_cons, Nat.pow_succ]
      calc
        _ = (Collatz.iter t (Collatz.step n) * 2 ^ halves t (Collatz.step n) *
            B ^ (offsets t (Collatz.step n)).length) * B := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right B htail
        _ = (Collatz.step n * B) * (3 * B + 1) ^ (offsets t (Collatz.step n)).length := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right _ hstep
        _ = _ := by ac_rfl

/-- Both sides of the cycle-ratio bound, using integer powers only. -/
theorem cycle_envelope {t n : Nat} (pos : 0 < n) (closed : Collatz.iter t n = n)
    (hasOdd : 0 < (offsets t n).length) (B : Nat)
    (lower : ∀ j < t, Collatz.iter j n % 2 = 1 → B ≤ Collatz.iter j n) :
    3 ^ (offsets t n).length < 2 ^ halves t n ∧
    2 ^ halves t n * B ^ (offsets t n).length ≤ (3 * B + 1) ^ (offsets t n).length := by
  have hs : 0 < sigma (offsets t n) := by
    cases hz : offsets t n with
    | nil => simp [hz] at hasOdd
    | cons a as =>
      have hterm := Nat.mul_pos (Nat.pow_pos (n := as.length) (by decide : 0 < 3))
        (Nat.pow_pos (n := a) (by decide : 0 < 2))
      simp only [sigma]
      omega
  have eqn := fundamental_cycle_equation closed
  have upper := trajectory_envelope B t n lower
  rw [closed, Nat.mul_assoc] at upper
  exact ⟨Nat.lt_of_mul_lt_mul_left (by omega : n * 3 ^ (offsets t n).length < n * 2 ^ halves t n),
    Nat.le_of_mul_le_mul_left upper pos⟩

/-- Used to turn small starting values into a finite, kernel-reduced certificate. -/
private def reachesOne : Nat → Nat → Bool
  | 0, n => n == 1
  | t + 1, n => n == 1 || reachesOne t (Collatz.step n)

private theorem reachesOne_sound (t n : Nat) (h : reachesOne t n = true) :
    ∃ j, Collatz.iter j n = 1 := by
  induction t generalizing n with
  | zero => exact ⟨0, by simpa [reachesOne, Collatz.iter] using h⟩
  | succ t ih =>
    simp only [reachesOne, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨j, hj⟩ := ih _ h
      exact ⟨j+1, hj⟩

private theorem iter_add (a b n : Nat) :
    Collatz.iter (a+b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => simpa [Nat.succ_add, Collatz.iter] using ih (Collatz.step n)

private theorem iter_multiple {t n : Nat} (closed : Collatz.iter t n = n) (q : Nat) :
    Collatz.iter (t*q) n = n := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ, iter_add, ih, closed]

private def trivialState (n : Nat) : Prop := n = 1 ∨ n = 2 ∨ n = 4

private theorem trivial_closed (s n : Nat) (h : trivialState n) :
    trivialState (Collatz.iter s n) := by
  induction s generalizing n with
  | zero => exact h
  | succ s ih =>
    apply ih
    rcases h with rfl | rfl | rfl <;> unfold trivialState <;> decide

private theorem periodic_hits_one {n t : Nat} (period : 0 < t)
    (closed : Collatz.iter t n = n) {j : Nat} (h : Collatz.iter j n = 1) :
    trivialState n := by
  have enough : j ≤ t * j := by simpa using Nat.mul_le_mul_right j (show 1 ≤ t by omega)
  have splitTime : t * j = j + (t*j-j) := by omega
  have stays := trivial_closed (t*j-j) 1 (Or.inl rfl)
  rw [← h, ← iter_add, ← splitTime, iter_multiple closed] at stays
  exact stays

private theorem small_reaches : ∀ x : Fin 32, 0 < x.val → reachesOne 120 x.val = true := by
  decide

private theorem power_gap : ∀ k : Fin 17, 0 < k.val →
    (3*32+1)^k.val < 2^((3^k.val).log2+1) * 32^k.val := by decide

/-- Every positive raw periodic point with one through sixteen odd steps
in its displayed period lies on the cycle `1 → 4 → 2 → 1`. -/
theorem short_cycle {n t : Nat} (pos : 0 < n) (closed : Collatz.iter t n = n)
    (hasOdd : 0 < (offsets t n).length) (short : (offsets t n).length ≤ 16) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  have period : 0 < t := by have := step_count t n; omega
  by_cases small : ∃ j < t, Collatz.iter j n % 2 = 1 ∧ Collatz.iter j n < 32
  · obtain ⟨j, _, odd, bound⟩ := small
    have hj := small_reaches ⟨_, bound⟩ (by omega : 0 < Collatz.iter j n)
    obtain ⟨s, hs⟩ := reachesOne_sound _ _ hj
    exact periodic_hits_one period closed (by rw [iter_add, hs] : Collatz.iter (j+s) n = 1)
  · have lower : ∀ j < t, Collatz.iter j n % 2 = 1 → 32 ≤ Collatz.iter j n := by
      intro j hj hodd
      exact Nat.le_of_not_gt (fun h => small ⟨j, hj, hodd, h⟩)
    obtain ⟨hlo, hhi⟩ := cycle_envelope pos closed hasOdd 32 lower
    have hs := (Nat.log2_lt (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 3)))).mpr hlo
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hs
    have hm := Nat.mul_le_mul_right (32 ^ (offsets t n).length) hp
    have gap := power_gap ⟨_, by omega⟩ hasOdd
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hm hhi) gap)

/-- Sum of the positive weights of all blocks of an equal-length partition. -/
def blockWeight (a b : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => b ^ m + a * blockWeight a b m

/-- The part of the total weight on blocks of the second type. -/
private def selectedWeight (a b : Nat) : List Bool → Nat
  | [] => 0
  | i :: is => (if i then b ^ is.length else 0) + a * selectedWeight a b is

/-- A block of either type has multiplier `b/a` and additive numerator `c` or `c+d`.
    Each intermediate state in this relation is a natural number. -/
inductive BlockPath (a b c d : Nat) : List Bool → Nat → Nat → Prop where
  | nil (x) : BlockPath a b c d [] x x
  | cons {i : Bool} {is x y z} (stepEq : a * y = b * x + c + (if i then d else 0))
      (tail : BlockPath a b c d is y z) : BlockPath a b c d (i :: is) x z

private theorem block_affine {a b c d w x y} (h : BlockPath a b c d w x y) :
    a ^ w.length * y = b ^ w.length * x + c * blockWeight a b w.length +
      d * selectedWeight a b w := by
  induction h with
  | nil => simp [blockWeight, selectedWeight]
  | @cons i is x mid y stepEq tail ih =>
    have h₁ := congrArg (a * ·) ih
    have h₂ := congrArg (b ^ is.length * ·) stepEq
    cases i <;> simp [List.length_cons, blockWeight, selectedWeight, Nat.pow_succ] at * <;> grind

private theorem weight_identity (a b m : Nat) :
    a ^ m + b * blockWeight a b m = b ^ m + a * blockWeight a b m := by
  induction m with
  | zero => simp [blockWeight]
  | succ m ih =>
    have h := congrArg (a * ·) ih
    simp [blockWeight, Nat.pow_succ] at *
    grind

private theorem mask_bounds {a b : Nat} (ha : 0 < a) (hb : 0 < b) (w : List Bool) :
    selectedWeight a b w ≤ blockWeight a b w.length ∧
    (true ∈ w → 0 < selectedWeight a b w) ∧
    (false ∈ w → selectedWeight a b w < blockWeight a b w.length) := by
  induction w with
  | nil => simp [selectedWeight, blockWeight]
  | cons i is ih =>
    obtain ⟨bound, pos, strict⟩ := ih
    have powpos := Nat.pow_pos hb (n := is.length)
    have weak := Nat.mul_le_mul_left a bound
    have strict' (h : false ∈ is) := Nat.mul_lt_mul_of_pos_left (strict h) ha
    have pos' (h : true ∈ is) := Nat.mul_pos ha (pos h)
    cases i <;> simp [selectedWeight, blockWeight] <;> grind

/-- A mixed word of two equal-weight block types cannot close when the weight of all
blocks is coprime to the difference of their additive numerators. -/
theorem mixed_blocks_no_cycle {a b c d n : Nat} {w : List Bool} (ha : 0 < a) (hb : 0 < b)
    (one : true ∈ w) (zero : false ∈ w) (cop : Nat.Coprime (blockWeight a b w.length) d) :
    ¬ BlockPath a b c d w n n := by
  intro cycle
  let E := blockWeight a b w.length
  let T := selectedWeight a b w
  have affine := block_affine cycle
  have geom := weight_identity a b w.length
  have h₁ := congrArg (· * n) geom
  have cancel : E * (a * n) = E * (c + b * n) + d * T := by
    dsimp [E,T]
    grind
  have sum_dvd : E ∣ E * (c + b * n) + d * T :=
    ⟨a * n, cancel.symm⟩
  have dvdT := cop.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_right (Nat.dvd_mul_right E _)).mpr sum_dvd)
  obtain ⟨_, pos, strict⟩ := mask_bounds ha hb w
  exact (Nat.not_le_of_lt (strict zero)) (Nat.le_of_dvd (pos one) dvdT)
/-- Checks a sequence of raw blocks. Each has `r` odd steps, `s` halvings and
one of the two prescribed additive numerators. -/
def matchesBlocks (s r c d : Nat) : List Bool → Nat → Prop
  | [], _ => True
  | i :: is, n =>
    halves (s+r) n = s ∧ (offsets (s+r) n).length = r ∧
    sigma (offsets (s+r) n) = c + (if i then d else 0) ∧
    matchesBlocks s r c d is (Collatz.iter (s+r) n)

private theorem matchesBlocks_path {s r c d w n} (h : matchesBlocks s r c d w n) :
    BlockPath (2^s) (3^r) c d w n (Collatz.iter ((s+r)*w.length) n) := by
  induction w generalizing n with
  | nil => exact .nil n
  | cons i is ih =>
    obtain ⟨hs, hr, hc, rest⟩ := h
    have stepEq := trajectory_equation (s+r) n
    rw [hs, hr, hc] at stepEq
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm, iter_add]
    exact .cons (by simpa only [Nat.mul_comm, Nat.add_assoc] using stepEq) (ih rest)

/-- Excludes all mixtures of the two specified block types in genuine raw iterates. -/
theorem mixed_blocks_iter_ne {s r c d w n} (h : matchesBlocks s r c d w n)
    (one : true ∈ w) (zero : false ∈ w)
    (cop : Nat.Coprime (blockWeight (2^s) (3^r) w.length) d) :
    Collatz.iter ((s+r)*w.length) n ≠ n := by
  intro closed
  have path := matchesBlocks_path h
  rw [closed] at path
  exact mixed_blocks_no_cycle (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) one zero cop path

private theorem numerator_lt (t n : Nat) :
    sigma (offsets t n) < 2 ^ halves t n * 3 ^ (offsets t n).length := by
  induction t generalizing n with
  | zero => simp [sigma, offsets, halves]
  | succ t ih =>
    specialize ih (Collatz.step n)
    by_cases h : n % 2 = 0
    · simp only [offsets, halves, h, ite_true, sigma_shift, List.length_map, Nat.pow_succ]
      grind
    · have base := Nat.le_mul_of_pos_left (3 ^ (offsets t (Collatz.step n)).length)
          (Nat.pow_pos (by decide : 0 < 2) (n := halves t (Collatz.step n)))
      simp only [offsets, halves, h, ite_false, sigma, Nat.pow_zero, Nat.mul_one,
        List.length_cons, Nat.pow_succ]
      grind

private theorem repeated_affine_le {a b c x y z : Nat} (contraction : b < a)
    (cop : Nat.Coprime a b) (bound : c < a * a)
    (first : a * y = b * x + c) (second : a * z = b * y + c) : y ≤ x := by
  apply Nat.le_of_not_gt
  intro bigger
  let u := y - x
  have decomp : y = x + u := by dsimp [u]; omega
  have grow : 0 < u := by dsimp [u]; omega
  have diff : a * z = a * y + b * u := by grind
  have dvd : a ∣ b * u :=
    (Nat.dvd_add_iff_right (Nat.dvd_mul_right a y)).mpr ⟨z, diff.symm⟩
  have jump := Nat.le_of_dvd grow (cop.dvd_of_dvd_mul_left dvd)
  have stepbound := Nat.mul_le_mul_left a jump
  have bx := Nat.mul_le_mul_right x (Nat.le_of_lt contraction)
  rw [decomp, Nat.mul_add] at first
  omega

/-- If two consecutive raw blocks have the same halving count and odd offsets, and
their multiplier is strictly contracting, the first endpoint is at most the start. -/
theorem repeated_contracting_le {t n : Nat}
    (hs : halves t (Collatz.iter t n) = halves t n)
    (hw : offsets t (Collatz.iter t n) = offsets t n)
    (contracting : 3 ^ (offsets t n).length < 2 ^ halves t n) :
    Collatz.iter t n ≤ n := by
  have first := trajectory_equation t n
  have second := trajectory_equation t (Collatz.iter t n)
  rw [hs, hw] at second
  apply repeated_affine_le contracting (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3))
    (Nat.lt_of_lt_of_le (numerator_lt t n) (Nat.mul_le_mul_left _ (Nat.le_of_lt contracting)))
  · simpa only [Nat.mul_comm] using first
  · simpa only [Nat.mul_comm] using second

/-- Integer starts with the same raw word and endpoints of the same parity are spaced
by a multiple of twice the total halving factor. -/
theorem same_word_spacing {t n m : Nat} (order : n ≤ m)
    (hs : halves t m = halves t n) (hw : offsets t m = offsets t n)
    (parity : Collatz.iter t m % 2 = Collatz.iter t n % 2) :
    2 ^ (halves t n + 1) ∣ m - n := by
  let a := 2 ^ halves t n
  let b := 3 ^ (offsets t n).length
  let x := Collatz.iter t n
  let y := Collatz.iter t m
  let c := sigma (offsets t n)
  have hn : x * a = n * b + c := trajectory_equation t n
  have hm : y * a = m * b + c := by simpa only [hs, hw] using trajectory_equation t m
  have ordMul := Nat.mul_le_mul_right b order
  have ordEnd : x ≤ y := Nat.le_of_mul_le_mul_right (by omega : x*a ≤ y*a)
    (Nat.pow_pos (by decide : 0 < 2))
  have diff : (y-x)*a = (m-n)*b := by
    rw [Nat.sub_mul, Nat.sub_mul, hm, hn]
    omega
  obtain ⟨j, hj⟩ : 2 ∣ y-x := by
    have p : y % 2 = x % 2 := parity
    exact ⟨(y-x)/2, by omega⟩
  have dvd : 2 ^ (halves t n+1) ∣ (m-n)*b := by
    refine ⟨j, ?_⟩
    rw [← diff, hj, Nat.pow_succ]
    dsimp [a]
    ac_rfl
  exact (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_right dvd

#print axioms step_count
#print axioms trajectory_equation
#print axioms fundamental_cycle_equation
#print axioms offsets_increasing
#print axioms odd_cycle_offsets
#print axioms odd_jump_iff
#print axioms trajectory_envelope
#print axioms cycle_envelope
#print axioms short_cycle
#print axioms mixed_blocks_no_cycle
#print axioms mixed_blocks_iter_ne
#print axioms repeated_contracting_le
#print axioms same_word_spacing

end Collatz.Wave1.DiophantineCycles
