import Mathlib
import Collatz.Statement

/-! # Wave 10C. The base-6 Collatz cellular automaton, exact light cones, and
obstructions to periodic divergent wavefronts

The shortcut Collatz map `T n = n / 2` (even) or `(3n+1)/2 = 3⌊n/2⌋ + 2` (odd) is studied
on base-6 digit strings.

* **Pillar 1.** Halving and tripling are carry-free in base 6, and so is the `+2` injection:
  `base6_step_exact`, `zero_carry`, the executable digit-list automaton `caStep` with
  `base6_CA_exact`, the digit-length bound `digit_length_change`, and the exact light cone
  `lightcone_exact : T^[t] n / 6^K = n / 2^(t+K)`.
* **Pillar 2.** An eventually periodic parity signal forces an eventually periodic orbit
  (`eventually_periodic_parity_forces_cycle`), so a divergent orbit cannot have one
  (`no_periodic_base6_divergent_wavefront`); a periodic signal on a positive integer has
  `3^K < 2^P` (`periodic_parity_density_bound`); finite-lifetime wavefronts riding on the
  integer cycles `-1`, `-5`, `-17` (`allFives_run`, `negFive_shadow`, `negSeventeen_shadow`).
* **Pillar 3.** The whole locality package holds verbatim for every `(p, c)` with `c < p` in
  base `2p` — including `3n-1` (base 6) and `5n+1` (base 10), both of which have nontrivial
  cycles (`locality_barrier`).  `3n+5` in base 6 has unbounded carry ripple
  (`threeNplusFive_carry_ripple`).
-/

namespace Collatz.Wave10.BaseSix

/-! ## The generalised shortcut map -/

/-- Generalised shortcut map: halve even numbers, send odd `n` to `p * ⌊n/2⌋ + c`.
`(p, c) = (3, 2)` is `(3n+1)/2`, `(3, 1)` is `(3n-1)/2`, `(5, 3)` is `(5n+1)/2`,
`(3, 4)` is `(3n+5)/2`. -/
def Tg (p c n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else p * (n / 2) + c

/-- Number of odd steps among the first `t` steps of the `Tg p c` orbit of `n`. -/
def oddCountG (p c : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, n => n % 2 + oddCountG p c t (Tg p c n)

/-- The Collatz shortcut map `n ↦ n/2` or `(3n+1)/2`. -/
abbrev T : ℕ → ℕ := Tg 3 2

/-- Number of odd steps among the first `t` shortcut steps. -/
abbrev oddCount : ℕ → ℕ → ℕ := oddCountG 3 2

/-- The `i`-th base-6 digit of `n` (little-endian). -/
def dig (n i : ℕ) : ℕ := n / 6 ^ i % 6

theorem Tg_even {p c n : ℕ} (h : n % 2 = 0) : Tg p c n = n / 2 := by simp [Tg, h]

theorem Tg_odd {p c n : ℕ} (h : n % 2 = 1) : Tg p c n = p * (n / 2) + c := by simp [Tg, h]

theorem T_even {n : ℕ} (h : n % 2 = 0) : T n = n / 2 := Tg_even h

theorem T_odd {n : ℕ} (h : n % 2 = 1) : T n = 3 * (n / 2) + 2 := Tg_odd h

theorem T_eq_ite (n : ℕ) : T n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 := by
  unfold T Tg; split_ifs <;> omega

theorem Tg_three_one (n : ℕ) (h : n % 2 = 1) : Tg 3 1 n = (3 * n - 1) / 2 := by
  rw [Tg_odd h]; omega

theorem Tg_five_three (n : ℕ) (h : n % 2 = 1) : Tg 5 3 n = (5 * n + 1) / 2 := by
  rw [Tg_odd h]; omega

theorem Tg_three_four (n : ℕ) (h : n % 2 = 1) : Tg 3 4 n = (3 * n + 5) / 2 := by
  rw [Tg_odd h]; omega

theorem oddCountG_succ (p c t n : ℕ) :
    oddCountG p c (t + 1) n = n % 2 + oddCountG p c t (Tg p c n) := rfl

theorem oddCount_succ (t n : ℕ) : oddCount (t + 1) n = n % 2 + oddCount t (T n) := rfl

theorem oddCountG_le (p c : ℕ) : ∀ t n, oddCountG p c t n ≤ t
  | 0, _ => le_refl 0
  | t + 1, n => by
    have := oddCountG_le p c t (Tg p c n)
    rw [oddCountG_succ]; omega

/-! ## Link with the frozen statement -/

theorem iter_add (a b n : ℕ) : Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => rw [show a + 1 + b = (a + b) + 1 by omega]; exact ih (Collatz.step n)

theorem iter_succ' (k n : ℕ) : Collatz.iter (k + 1) n = Collatz.step (Collatz.iter k n) := by
  rw [iter_add]; rfl

/-- One shortcut step is one frozen step (even) or two frozen steps (odd). -/
theorem T_eq_iter (n : ℕ) : T n = Collatz.iter (1 + n % 2) n := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [h, T_even h]; simp [Collatz.iter, Collatz.step, h]
  · rw [h, T_odd h]
    have h2 : (3 * n + 1) % 2 = 0 := by omega
    simp [Collatz.iter, Collatz.step, h, h2]; omega

/-- `t` shortcut steps are exactly `t + K` frozen steps, `K` the number of odd steps. -/
theorem shortcut_iterate_eq_iter : ∀ t n, T^[t] n = Collatz.iter (t + oddCount t n) n
  | 0, _ => rfl
  | t + 1, n => by
    rw [Function.iterate_succ_apply, shortcut_iterate_eq_iter t (T n), oddCount_succ,
      show t + 1 + (n % 2 + oddCount t (T n)) = (1 + n % 2) + (t + oddCount t (T n)) by omega,
      iter_add (1 + n % 2), ← T_eq_iter]

/-- Every frozen iterate is a shortcut iterate `x`, or `3x+1` for an odd shortcut iterate. -/
theorem iter_eq_shortcut (k n : ℕ) :
    ∃ t, Collatz.iter k n = T^[t] n ∨ (T^[t] n % 2 = 1 ∧ Collatz.iter k n = 3 * T^[t] n + 1) := by
  induction k with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ k ih =>
    obtain ⟨t, h | ⟨hodd, h⟩⟩ := ih
    · rcases Nat.mod_two_eq_zero_or_one (T^[t] n) with he | ho
      · refine ⟨t + 1, Or.inl ?_⟩
        rw [iter_succ', h, Function.iterate_succ_apply', T_even he]
        simp [Collatz.step, he]
      · refine ⟨t, Or.inr ⟨ho, ?_⟩⟩
        rw [iter_succ', h]; simp [Collatz.step, ho]
    · refine ⟨t + 1, Or.inl ?_⟩
      have h2 : (3 * T^[t] n + 1) % 2 = 0 := by omega
      rw [iter_succ', h, Function.iterate_succ_apply', T_odd hodd]
      simp [Collatz.step, h2]; omega

/-- The frozen conjecture is equivalent to its shortcut-map form. -/
theorem conjecture_iff_shortcut :
    Collatz.Conjecture ↔ ∀ n : ℕ, 0 < n → ∃ t, T^[t] n = 1 := by
  constructor
  · intro h n hn
    obtain ⟨k, hk⟩ := h n hn
    obtain ⟨t, h1 | ⟨hodd, h1⟩⟩ := iter_eq_shortcut k n
    · exact ⟨t, by rw [← h1, hk]⟩
    · omega
  · intro h n hn
    obtain ⟨t, ht⟩ := h n hn
    exact ⟨_, by rw [← shortcut_iterate_eq_iter, ht]⟩

/-! ## Pillar 1: zero-carry base-`2p` arithmetic -/

/-- The injected constant never carries: `(p m + c) / (2p) = ⌊m/2⌋` whenever `c < p`. -/
theorem mul_add_div_two_mul (p c m : ℕ) (hc : c < p) : (p * m + c) / (2 * p) = m / 2 := by
  have hp : 0 < 2 * p := by omega
  have h1 : p * m + c = (2 * p) * (m / 2) + (p * (m % 2) + c) := by
    conv_lhs => rw [← Nat.div_add_mod m 2]
    ring
  have h2 : p * (m % 2) + c < 2 * p := by
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> rw [h] <;> omega
  rw [h1, Nat.mul_add_div hp, Nat.div_eq_of_lt h2, Nat.add_zero]

/-- The lowest base-`2p` digit of `p m + c` is `p (m mod 2) + c`: no overflow. -/
theorem mul_add_mod_two_mul (p c m : ℕ) (hc : c < p) :
    (p * m + c) % (2 * p) = p * (m % 2) + c := by
  have h1 : p * m + c = (2 * p) * (m / 2) + (p * (m % 2) + c) := by
    conv_lhs => rw [← Nat.div_add_mod m 2]
    ring
  have h2 : p * (m % 2) + c < 2 * p := by
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> rw [h] <;> omega
  rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]

/-- An odd step drops exactly the two lowest bits when viewed above the lowest base-`2p`
digit. -/
theorem Tg_odd_div {p c n : ℕ} (hc : c < p) (h : n % 2 = 1) : Tg p c n / (2 * p) = n / 4 := by
  rw [Tg_odd h, mul_add_div_two_mul p c _ hc]; omega

/-- The lowest base-`2p` digit after an odd step. -/
theorem Tg_odd_mod {p c n : ℕ} (hc : c < p) (h : n % 2 = 1) :
    Tg p c n % (2 * p) = p * (n / 2 % 2) + c := by
  rw [Tg_odd h, mul_add_mod_two_mul p c _ hc]

/-- **Zero carry.** Adding `c < 3` to `3m` never changes anything above the lowest base-6
digit. -/
theorem zero_carry (m c j : ℕ) (hc : c < 3) (hj : 1 ≤ j) :
    (3 * m + c) / 6 ^ j = (3 * m) / 6 ^ j := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  congr 1; omega

private theorem div_div_swap (a b c : ℕ) : a / b / c = a / c / b := by
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]

private theorem div_pow_comm (n a i : ℕ) : n / a / 6 ^ i = n / 6 ^ i / a := by
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]

private theorem div_pow_succ (n i : ℕ) : n / 6 ^ (i + 1) = n / 6 ^ i / 6 := by
  rw [pow_succ, Nat.div_div_eq_div_mul]

theorem dig_lt (n i : ℕ) : dig n i < 6 := Nat.mod_lt _ (by norm_num)

theorem dig_zero_parity (n : ℕ) : dig n 0 % 2 = n % 2 := by
  simp only [dig, pow_zero, Nat.div_one]; omega

/-- Halving is a radius-1 carry-free rule: the new digit sees only the old digit and the
parity of its left neighbour. -/
theorem dig_half (n i : ℕ) : dig (n / 2) i = 3 * (dig n (i + 1) % 2) + dig n i / 2 := by
  simp only [dig, div_pow_succ, div_pow_comm n 2 i]
  generalize n / 6 ^ i = N
  omega

/-- Tripling is a radius-1 carry-free rule: lowest digit. -/
theorem dig_triple_zero (m : ℕ) : dig (3 * m) 0 = 3 * (dig m 0 % 2) := by
  simp only [dig, pow_zero, Nat.div_one]; omega

/-- Tripling is a radius-1 carry-free rule: the new digit sees only the old digit's parity
and the half of its right neighbour (the carry, which is independent of any incoming
carry). -/
theorem dig_triple_succ (m i : ℕ) :
    dig (3 * m) (i + 1) = 3 * (dig m (i + 1) % 2) + dig m i / 2 := by
  have h : 3 * m / 6 ^ (i + 1) = m / 6 ^ i / 2 := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul, show 3 * m / 6 = m / 2 by omega, div_pow_comm]
  simp only [dig, h, div_pow_succ]
  generalize m / 6 ^ i = N
  omega

/-- The injected constant only touches the lowest digit. -/
theorem dig_triple_add_zero (m c : ℕ) (hc : c < 3) :
    dig (3 * m + c) 0 = 3 * (dig m 0 % 2) + c := by
  simp only [dig, pow_zero, Nat.div_one]; omega

theorem dig_triple_add_succ (m c i : ℕ) (hc : c < 3) :
    dig (3 * m + c) (i + 1) = dig (3 * m) (i + 1) := by
  simp only [dig, zero_carry m c (i + 1) hc (by omega)]

/-- The frozen Collatz step is a carry-free radius-1 base-6 rule with a parity broadcast:
on even inputs each digit looks one cell to the left, on odd inputs one cell to the right. -/
theorem frozen_step_base6 (n i : ℕ) :
    (n % 2 = 0 → dig (Collatz.step n) i = 3 * (dig n (i + 1) % 2) + dig n i / 2) ∧
    (n % 2 = 1 → dig (Collatz.step n) 0 = 4 ∧
      dig (Collatz.step n) (i + 1) = 3 * (dig n (i + 1) % 2) + dig n i / 2) := by
  refine ⟨fun h => ?_, fun h => ⟨?_, ?_⟩⟩
  · simp only [Collatz.step, h, ↓reduceIte]; exact dig_half n i
  · have : ¬ n % 2 = 0 := by omega
    simp only [Collatz.step, this, ↓reduceIte, dig, pow_zero, Nat.div_one]; omega
  · have : ¬ n % 2 = 0 := by omega
    simp only [Collatz.step, this, ↓reduceIte]
    rw [dig_triple_add_succ n 1 i (by norm_num), dig_triple_succ]

/-- **The exact base-6 local rule of the shortcut map.**  Even inputs: a 2-cell rule.
Odd inputs: a 3-cell rule (cells `i`, `i+1`, `i+2` determine output cell `i+1`), with the
injected lowest digit `3·(…)+2 ∈ {2, 5}`; no carry ever propagates. -/
theorem base6_step_exact (n i : ℕ) :
    (n % 2 = 0 → dig (T n) i = 3 * (dig n (i + 1) % 2) + dig n i / 2) ∧
    (n % 2 = 1 → dig (T n) 0 = 3 * ((dig n 1 + dig n 0 / 2) % 2) + 2 ∧
      dig (T n) (i + 1) =
        3 * ((dig n (i + 2) + dig n (i + 1) / 2) % 2) +
          (3 * (dig n (i + 1) % 2) + dig n i / 2) / 2) := by
  refine ⟨fun h => ?_, fun h => ⟨?_, ?_⟩⟩
  · rw [T_even h]; exact dig_half n i
  · rw [T_odd h]
    simp only [dig, pow_zero, pow_one, Nat.div_one]; omega
  · have hT : T n / 6 ^ (i + 1) = n / 6 ^ i / 4 := by
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      rw [show T n / 6 = n / 4 from Tg_odd_div (p := 3) (c := 2) (by norm_num) h, div_pow_comm]
    simp only [dig, hT, div_pow_succ]
    generalize n / 6 ^ i = N
    omega

/-! ### The executable digit-list automaton -/

/-- Carry-free halving of a little-endian base-6 digit list. -/
def halfL : List ℕ → List ℕ
  | [] => []
  | [d] => [d / 2]
  | d :: e :: r => (3 * (e % 2) + d / 2) :: halfL (e :: r)

/-- Carry-free computation of `3m + c` on a little-endian base-6 digit list: the carry out
of a cell is `⌊d/2⌋`, independent of the carry in. -/
def tripleL : ℕ → List ℕ → List ℕ
  | c, [] => [c]
  | c, d :: r => (3 * (d % 2) + c) :: tripleL (d / 2) r

/-- One step of the base-6 Collatz automaton on digit lists. -/
def caStep (l : List ℕ) : List ℕ :=
  if l.headD 0 % 2 = 0 then halfL l else tripleL 2 (halfL l)

theorem ofDigits_parity (l : List ℕ) : Nat.ofDigits 6 l % 2 = l.headD 0 % 2 := by
  cases l with
  | nil => simp
  | cons d r => simp only [Nat.ofDigits_cons, List.headD_cons]; omega

theorem ofDigits_halfL : ∀ l : List ℕ, Nat.ofDigits 6 (halfL l) = Nat.ofDigits 6 l / 2
  | [] => by simp [halfL]
  | [d] => by simp [halfL, Nat.ofDigits_cons]
  | d :: e :: r => by
    have ih := ofDigits_halfL (e :: r)
    have hp := ofDigits_parity (e :: r)
    simp only [halfL, Nat.ofDigits_cons, List.headD_cons] at ih hp ⊢
    rw [ih]
    generalize Nat.ofDigits 6 r = M at *
    omega

theorem ofDigits_tripleL : ∀ (c : ℕ) (l : List ℕ),
    Nat.ofDigits 6 (tripleL c l) = 3 * Nat.ofDigits 6 l + c
  | c, [] => by simp [tripleL, Nat.ofDigits_cons]
  | c, d :: r => by
    have ih := ofDigits_tripleL (d / 2) r
    simp only [tripleL, Nat.ofDigits_cons] at ih ⊢
    rw [ih]; omega

/-- The digit-list automaton computes the shortcut map on values, for every digit list. -/
theorem ofDigits_caStep (l : List ℕ) : Nat.ofDigits 6 (caStep l) = T (Nat.ofDigits 6 l) := by
  have hp := ofDigits_parity l
  unfold caStep
  split_ifs with h
  · rw [ofDigits_halfL, T_even (n := Nat.ofDigits 6 l) (by omega)]
  · rw [ofDigits_tripleL, ofDigits_halfL, T_odd (n := Nat.ofDigits 6 l) (by omega)]

/-- **The base-6 automaton is exactly the shortcut Collatz map.** -/
theorem base6_CA_exact (n : ℕ) : Nat.ofDigits 6 (caStep (Nat.digits 6 n)) = T n := by
  rw [ofDigits_caStep, Nat.ofDigits_digits]

theorem base6_CA_iterate (t : ℕ) (l : List ℕ) :
    Nat.ofDigits 6 (caStep^[t] l) = T^[t] (Nat.ofDigits 6 l) := by
  induction t generalizing l with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, ih, ofDigits_caStep, Function.iterate_succ_apply]

/-- **The frozen conjecture as a statement about the base-6 automaton.** -/
theorem conjecture_iff_base6_CA :
    Collatz.Conjecture ↔
      ∀ n : ℕ, 0 < n → ∃ t, Nat.ofDigits 6 (caStep^[t] (Nat.digits 6 n)) = 1 := by
  rw [conjecture_iff_shortcut]
  simp only [base6_CA_iterate, Nat.ofDigits_digits]

theorem halfL_lt : ∀ l : List ℕ, (∀ d ∈ l, d < 6) → ∀ d ∈ halfL l, d < 6
  | [], _ => by simp [halfL]
  | [d], h => by
    have := h d (by simp)
    simp only [halfL, List.mem_singleton, forall_eq]; omega
  | d :: e :: r, h => by
    have h1 := h d (by simp)
    have ih := halfL_lt (e :: r) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    intro x hx
    simp only [halfL, List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · exact ih x hx

theorem tripleL_lt : ∀ (c : ℕ) (l : List ℕ), c < 3 → (∀ d ∈ l, d < 6) → ∀ d ∈ tripleL c l, d < 6
  | c, [], hc, _ => by simp only [tripleL, List.mem_singleton, forall_eq]; omega
  | c, d :: r, hc, h => by
    have h1 := h d (by simp)
    have ih := tripleL_lt (d / 2) r (by omega) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    intro x hx
    simp only [tripleL, List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · exact ih x hx

/-- The automaton maps base-6 digit lists to base-6 digit lists with no normalisation:
every cell stays in `{0,…,5}`. -/
theorem caStep_lt (l : List ℕ) (h : ∀ d ∈ l, d < 6) : ∀ d ∈ caStep l, d < 6 := by
  unfold caStep
  split_ifs
  · exact halfL_lt l h
  · exact tripleL_lt 2 _ (by norm_num) (halfL_lt l h)

theorem halfL_length : ∀ l : List ℕ, (halfL l).length = l.length
  | [] => rfl
  | [_] => rfl
  | d :: e :: r => by
    have ih := halfL_length (e :: r)
    simp only [halfL, List.length_cons] at ih ⊢; omega

theorem tripleL_length : ∀ (c : ℕ) (l : List ℕ), (tripleL c l).length = l.length + 1
  | _, [] => rfl
  | _, d :: r => by simp [tripleL, tripleL_length (d / 2) r]

/-- The tape grows by at most one cell per step. -/
theorem caStep_length (l : List ℕ) :
    (caStep l).length = l.length ∨ (caStep l).length = l.length + 1 := by
  unfold caStep
  split_ifs
  · exact Or.inl (halfL_length l)
  · exact Or.inr (by rw [tripleL_length, halfL_length])

/-! ### Digit length -/

theorem T_pos {n : ℕ} (h : 0 < n) : 0 < T n := by
  rw [T_eq_ite]; split_ifs <;> omega

theorem T_iterate_pos {n : ℕ} (h : 0 < n) (t : ℕ) : 0 < T^[t] n := by
  induction t with
  | zero => exact h
  | succ t ih => rw [Function.iterate_succ_apply']; exact T_pos ih

/-- **Digit-length change.** One shortcut step changes the base-6 digit length by `-1` or `0`
(even step) and by `0` or `+1` (odd step). -/
theorem digit_length_change (n : ℕ) (hn : 0 < n) :
    (n % 2 = 0 → Nat.log 6 (T n) ≤ Nat.log 6 n ∧ Nat.log 6 n ≤ Nat.log 6 (T n) + 1) ∧
    (n % 2 = 1 → Nat.log 6 n ≤ Nat.log 6 (T n) ∧ Nat.log 6 (T n) ≤ Nat.log 6 n + 1) := by
  have hT := T_pos hn
  have hup : Nat.log 6 (T n) ≤ Nat.log 6 n + 1 := by
    rw [← Nat.log_mul_base (by norm_num) (by omega)]
    apply Nat.log_mono_right
    rw [T_eq_ite]; split_ifs <;> omega
  have hdown : Nat.log 6 n ≤ Nat.log 6 (T n) + 1 := by
    rw [← Nat.log_mul_base (by norm_num) (by omega)]
    apply Nat.log_mono_right
    rw [T_eq_ite] at hT ⊢; split_ifs at hT ⊢ <;> omega
  refine ⟨fun h => ⟨?_, hdown⟩, fun h => ⟨?_, hup⟩⟩
  · apply Nat.log_mono_right; rw [T_even h]; omega
  · apply Nat.log_mono_right; rw [T_odd h]; omega

/-- The same statement for the length of the canonical digit list. -/
theorem digits_length_change (n : ℕ) (hn : 0 < n) :
    (Nat.digits 6 (T n)).length ≤ (Nat.digits 6 n).length + 1 ∧
    (Nat.digits 6 n).length ≤ (Nat.digits 6 (T n)).length + 1 := by
  have hT := T_pos hn
  rw [Nat.length_digits 6 n (by norm_num) (by omega),
    Nat.length_digits 6 (T n) (by norm_num) (by omega)]
  obtain ⟨he, ho⟩ := digit_length_change n hn
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have := he h; omega
  · have := ho h; omega

/-! ### The exact light cone -/

/-- **Light cone, general form.** For every `(p, c)` with `c < p`: after `t` steps with `K` odd
steps, everything above the lowest `K` base-`2p` digits is exactly `⌊n / 2^(t+K)⌋`. -/
theorem lightcone_general (p c : ℕ) (hc : c < p) : ∀ t n,
    (Tg p c)^[t] n / (2 * p) ^ oddCountG p c t n = n / 2 ^ (t + oddCountG p c t n)
  | 0, n => by simp [oddCountG]
  | t + 1, n => by
    have ih := lightcone_general p c hc t (Tg p c n)
    rw [Function.iterate_succ_apply, oddCountG_succ]
    generalize oddCountG p c t (Tg p c n) = K at ih ⊢
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [h, Nat.zero_add, ih, Tg_even h, Nat.div_div_eq_div_mul]
      congr 1; rw [← pow_succ']; congr 1; omega
    · rw [h, Nat.add_comm 1 K, pow_succ, ← Nat.div_div_eq_div_mul, ih, div_div_swap,
        Tg_odd_div hc h, Nat.div_div_eq_div_mul]
      congr 1
      rw [show t + 1 + (K + 1) = (t + K) + 2 by omega, pow_add]
      ring

/-- **Exact base-6 light cone.** `⌊T^t(n) / 6^K⌋ = ⌊n / 2^(t+K)⌋`. -/
theorem lightcone_exact (t n : ℕ) :
    T^[t] n / 6 ^ oddCount t n = n / 2 ^ (t + oddCount t n) :=
  lightcone_general 3 2 (by norm_num) t n

/-- Light cone above an arbitrary cut: the part of `T^t(n)` above position `K + j` is a
function of the part of `n` above position `j` and of `t`, `K` alone. -/
theorem lightcone_high_digits (t n j : ℕ) :
    T^[t] n / 6 ^ (oddCount t n + j) = n / 6 ^ j / 2 ^ (t + oddCount t n) := by
  rw [pow_add, ← Nat.div_div_eq_div_mul, lightcone_exact, Nat.div_div_eq_div_mul,
    Nat.div_div_eq_div_mul, Nat.mul_comm]

/-- Digit form of the light cone. -/
theorem lightcone_digit (t n i : ℕ) :
    dig (T^[t] n) (oddCount t n + i) = dig (n / 2 ^ (t + oddCount t n)) i := by
  unfold dig
  rw [pow_add, ← Nat.div_div_eq_div_mul, lightcone_exact]

/-- **Light-cone dependence.** Two inputs agreeing above base-6 position `j` and making the
same number of odd steps agree above position `K + j` after `t` steps. -/
theorem lightcone_depends_only_on_top (t n n' j : ℕ) (hK : oddCount t n = oddCount t n')
    (htop : n / 6 ^ j = n' / 6 ^ j) :
    T^[t] n / 6 ^ (oddCount t n + j) = T^[t] n' / 6 ^ (oddCount t n + j) := by
  rw [lightcone_high_digits]
  conv_rhs => rw [hK, lightcone_high_digits]
  rw [htop, hK]

/-- Once `n < 2^(t+K)` the whole configuration consists of injected digits: `T^t(n) < 6^K`. -/
theorem injected_block_lt (t n : ℕ) (h : n < 2 ^ (t + oddCount t n)) :
    T^[t] n < 6 ^ oddCount t n := by
  have := lightcone_exact t n
  rw [Nat.div_eq_of_lt h] at this
  exact (Nat.div_eq_zero_iff_lt (by positivity)).mp this

/-! ## Pillar 2: parity signals, shadowing, and the periodic-wavefront obstruction -/

/-- **Shadowing.** The first `t` steps only see `n mod 2^t`; the part above bit `t` is carried
along linearly. -/
theorem shadow_general (p c : ℕ) : ∀ t s q,
    oddCountG p c t (2 ^ t * q + s) = oddCountG p c t s ∧
    (Tg p c)^[t] (2 ^ t * q + s) = p ^ oddCountG p c t s * q + (Tg p c)^[t] s
  | 0, s, q => by simp [oddCountG]
  | t + 1, s, q => by
    have e : 2 ^ (t + 1) * q + s = 2 * (2 ^ t * q) + s := by ring
    have hpar : (2 ^ (t + 1) * q + s) % 2 = s % 2 := by rw [e]; omega
    rcases Nat.mod_two_eq_zero_or_one s with h | h
    · have hT : Tg p c (2 ^ (t + 1) * q + s) = 2 ^ t * q + Tg p c s := by
        rw [Tg_even h, Tg_even (hpar.trans h), e]; omega
      obtain ⟨ih1, ih2⟩ := shadow_general p c t (Tg p c s) q
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, oddCountG_succ,
        oddCountG_succ, hT, ih1, ih2, hpar]
      exact ⟨rfl, by rw [h, Nat.zero_add]⟩
    · have hT : Tg p c (2 ^ (t + 1) * q + s) = 2 ^ t * (p * q) + Tg p c s := by
        rw [Tg_odd h, Tg_odd (hpar.trans h), e,
          show (2 * (2 ^ t * q) + s) / 2 = 2 ^ t * q + s / 2 by omega]
        ring
      obtain ⟨ih1, ih2⟩ := shadow_general p c t (Tg p c s) (p * q)
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, oddCountG_succ,
        oddCountG_succ, hT, ih1, ih2, hpar]
      refine ⟨rfl, ?_⟩
      rw [h, Nat.add_comm 1, pow_succ]; ring

/-- Shadowing for the shortcut map. -/
theorem shadow (t s q : ℕ) : T^[t] (2 ^ t * q + s) = 3 ^ oddCount t s * q + T^[t] s :=
  (shadow_general 3 2 t s q).2

/-- **Affine form of the light cone.** `T^t` converts the low `t + K` bits `s` into the low `K`
base-6 digits `T^t(s)` and passes the rest through untouched, re-weighted from `2^(t+K)` to
`6^K`. -/
theorem lightcone_affine (t s q : ℕ) :
    T^[t] (2 ^ (t + oddCount t s) * q + s) = 6 ^ oddCount t s * q + T^[t] s := by
  rw [pow_add, mul_assoc, shadow, ← mul_assoc, ← mul_pow]
  norm_num

/-- **Complete light-cone decomposition.** At time `t` the configuration is the base-6
expansion of `⌊n / 2^(t+K)⌋` (a pure binary shift of the input, untouched by the dynamics)
followed by exactly `K` injected digits, which are the image of the low `t + K` bits. -/
theorem lightcone_decomposition (t n : ℕ) :
    T^[t] n = 6 ^ oddCount t n * (n / 2 ^ (t + oddCount t n)) +
        T^[t] (n % 2 ^ (t + oddCount t n)) ∧
    T^[t] (n % 2 ^ (t + oddCount t n)) < 6 ^ oddCount t n := by
  have hn : n = 2 ^ t * (2 ^ oddCount t n * (n / 2 ^ (t + oddCount t n))) +
      n % 2 ^ (t + oddCount t n) := by
    rw [← mul_assoc, ← pow_add]; exact (Nat.div_add_mod n _).symm
  have hK : oddCount t (n % 2 ^ (t + oddCount t n)) = oddCount t n := by
    have h := (shadow_general 3 2 t (n % 2 ^ (t + oddCount t n))
      (2 ^ oddCount t n * (n / 2 ^ (t + oddCount t n)))).1
    rw [← hn] at h; exact h.symm
  constructor
  · have h := lightcone_affine t (n % 2 ^ (t + oddCount t n)) (n / 2 ^ (t + oddCount t n))
    rw [hK, Nat.div_add_mod] at h
    exact h
  · have h := injected_block_lt t (n % 2 ^ (t + oddCount t n))
      (by rw [hK]; exact Nat.mod_lt _ (by positivity))
    rwa [hK] at h

/-- Congruent inputs have the same parity signal. -/
theorem congr_same_parity (p c t s q i : ℕ) (hi : i < t) :
    (Tg p c)^[i] (2 ^ t * q + s) % 2 = (Tg p c)^[i] s % 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, t = i + (d + 1) := ⟨t - i - 1, by omega⟩
  rw [show 2 ^ (i + (d + 1)) * q + s = 2 ^ i * (2 * (2 ^ d * q)) + s by ring,
    (shadow_general p c i s _).2,
    show p ^ oddCountG p c i s * (2 * (2 ^ d * q)) = 2 * (p ^ oddCountG p c i s * (2 ^ d * q))
      by ring]
  omega

/-- Two inputs with the same parity signal for `t` steps make the same number of odd steps,
and their images differ by exactly `p^K / 2^t` times their difference. -/
theorem parity_affine (p c : ℕ) : ∀ t x y,
    (∀ i < t, (Tg p c)^[i] x % 2 = (Tg p c)^[i] y % 2) →
    oddCountG p c t x = oddCountG p c t y ∧
    (2 : ℤ) ^ t * ((((Tg p c)^[t] x : ℕ) : ℤ) - (((Tg p c)^[t] y : ℕ) : ℤ)) =
      (p : ℤ) ^ oddCountG p c t x * ((x : ℤ) - (y : ℤ))
  | 0, x, y, _ => by simp [oddCountG]
  | t + 1, x, y, h => by
    have h0 : x % 2 = y % 2 := h 0 (by omega)
    have hstep : ∀ i < t, (Tg p c)^[i] (Tg p c x) % 2 = (Tg p c)^[i] (Tg p c y) % 2 :=
      fun i hi => by
        have := h (i + 1) (by omega)
        rwa [Function.iterate_succ_apply, Function.iterate_succ_apply] at this
    obtain ⟨ih1, ih2⟩ := parity_affine p c t _ _ hstep
    have key : (2 : ℤ) * (((Tg p c x : ℕ) : ℤ) - ((Tg p c y : ℕ) : ℤ)) =
        (p : ℤ) ^ (x % 2) * ((x : ℤ) - (y : ℤ)) := by
      rcases Nat.mod_two_eq_zero_or_one x with hx | hx
      · have hy : y % 2 = 0 := by omega
        rw [Tg_even hx, Tg_even hy, hx, pow_zero, one_mul]
        omega
      · have hy : y % 2 = 1 := by omega
        rw [Tg_odd hx, Tg_odd hy, hx, pow_one]
        obtain ⟨a, rfl⟩ : ∃ a, x = 2 * a + 1 := ⟨x / 2, by omega⟩
        obtain ⟨b, rfl⟩ : ∃ b, y = 2 * b + 1 := ⟨y / 2, by omega⟩
        rw [show (2 * a + 1) / 2 = a by omega, show (2 * b + 1) / 2 = b by omega]
        push_cast; ring
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, oddCountG_succ,
      oddCountG_succ]
    refine ⟨by rw [ih1, h0], ?_⟩
    rw [pow_succ, pow_add]
    linear_combination 2 * ih2 + (p : ℤ) ^ oddCountG p c t (Tg p c x) * key

/-- **The parity signal is the 2-adic expansion.** For odd `p`, two inputs with the same
parity signal for `m` steps are congruent modulo `2^m`. -/
theorem parity_vector_determines_residue (p c : ℕ) (hp : p % 2 = 1) (m x y : ℕ)
    (h : ∀ i < m, (Tg p c)^[i] x % 2 = (Tg p c)^[i] y % 2) :
    (2 : ℤ) ^ m ∣ (x : ℤ) - (y : ℤ) := by
  obtain ⟨-, haff⟩ := parity_affine p c m x y h
  have hcop : IsCoprime ((2 : ℤ) ^ m) ((p : ℤ) ^ oddCountG p c m x) := by
    apply IsCoprime.pow
    refine ⟨-((p / 2 : ℕ) : ℤ), 1, ?_⟩
    have : (p : ℤ) = 2 * ((p / 2 : ℕ) : ℤ) + 1 := by omega
    linarith
  exact hcop.dvd_of_dvd_mul_left (Dvd.intro _ haff)

/-- **Periodic signal ⇒ cycle.** For odd `p`, if the parity signal of `n` is periodic with
period `P` from time `a` on, then the orbit itself is periodic from time `a` on.  (The
difference `T^a n - T^(a+P) n` is divisible by every power of two: a 2-adic tail that an
integer cannot have unless it vanishes.) -/
theorem eventually_periodic_parity_forces_cycle (p c : ℕ) (hp : p % 2 = 1) (n a P : ℕ)
    (h : ∀ i, a ≤ i → (Tg p c)^[i + P] n % 2 = (Tg p c)^[i] n % 2) :
    (Tg p c)^[a + P] n = (Tg p c)^[a] n := by
  have hpar : ∀ i, (Tg p c)^[i] ((Tg p c)^[a + P] n) % 2 = (Tg p c)^[i] ((Tg p c)^[a] n) % 2 :=
    fun i => by
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, ← Nat.add_assoc]
      exact h (i + a) (by omega)
  generalize (Tg p c)^[a + P] n = y at hpar ⊢
  generalize (Tg p c)^[a] n = x at hpar ⊢
  have hdvd := parity_vector_determines_residue p c hp (x + y + 1) y x (fun i _ => hpar i)
  have h1 : ((x + y + 1 : ℕ) : ℤ) < (2 : ℤ) ^ (x + y + 1) := by
    exact_mod_cast Nat.lt_two_pow_self
  have hlt : |(y : ℤ) - (x : ℤ)| < (2 : ℤ) ^ (x + y + 1) := by
    rw [abs_lt]; push_cast at h1; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hdvd hlt
  omega

/-- A map whose orbit closes up has a bounded orbit. -/
theorem cycle_orbit_bounded (f : ℕ → ℕ) (n a P : ℕ) (hP : 0 < P) (h : f^[a + P] n = f^[a] n) :
    ∃ B, ∀ i, f^[i] n ≤ B := by
  refine ⟨(Finset.range (a + P)).sup (fun i => f^[i] n), fun i => ?_⟩
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases hi : i < a + P
    · exact Finset.le_sup (f := fun i => f^[i] n) (Finset.mem_range.mpr hi)
    · obtain ⟨d, hd⟩ : ∃ d, i = d + (a + P) := ⟨i - (a + P), by omega⟩
      have e : f^[i] n = f^[d + a] n := by
        rw [hd, Function.iterate_add_apply, h, ← Function.iterate_add_apply]
      rw [e]; exact ih (d + a) (by omega)

/-- **No periodic divergent wavefront.** If the right-boundary signal (the parity of the lowest
base-6 digit) of the base-6 automaton started from `n` is eventually periodic, the orbit is
bounded.  A divergent Collatz orbit cannot have an eventually periodic parity sequence. -/
theorem no_periodic_base6_divergent_wavefront (n a P : ℕ) (hP : 0 < P)
    (hper : ∀ i, a ≤ i → dig (T^[i + P] n) 0 % 2 = dig (T^[i] n) 0 % 2) :
    ¬ ∀ B, ∃ i, B < T^[i] n := by
  intro hdiv
  have hcyc : T^[a + P] n = T^[a] n :=
    eventually_periodic_parity_forces_cycle 3 2 (by norm_num) n a P (fun i hi => by
      have := hper i hi; rwa [dig_zero_parity, dig_zero_parity] at this)
  obtain ⟨B, hB⟩ := cycle_orbit_bounded T n a P hP hcyc
  obtain ⟨i, hi⟩ := hdiv B
  exact absurd (hB i) (by omega)

/-- The same obstruction for the frozen map: an eventually periodic shortcut parity signal
bounds the whole frozen orbit. -/
theorem no_periodic_divergent_frozen (n a P : ℕ) (hP : 0 < P)
    (hper : ∀ i, a ≤ i → T^[i + P] n % 2 = T^[i] n % 2) :
    ∃ B, ∀ k, Collatz.iter k n ≤ B := by
  have hcyc : T^[a + P] n = T^[a] n :=
    eventually_periodic_parity_forces_cycle 3 2 (by norm_num) n a P hper
  obtain ⟨B, hB⟩ := cycle_orbit_bounded T n a P hP hcyc
  refine ⟨3 * B + 1, fun k => ?_⟩
  obtain ⟨t, h | ⟨-, h⟩⟩ := iter_eq_shortcut k n
  · have := hB t; omega
  · have := hB t; omega

/-- Lower bound on growth: `3^K n ≤ 2^t T^t(n)`. -/
theorem pow_three_mul_le : ∀ t x, 3 ^ oddCount t x * x ≤ 2 ^ t * T^[t] x
  | 0, x => by simp [oddCountG]
  | t + 1, x => by
    have ih := pow_three_mul_le t (T x)
    rw [Function.iterate_succ_apply, oddCount_succ]
    generalize oddCount t (T x) = K at ih ⊢
    generalize T^[t] (T x) = M at ih ⊢
    have hxu : 3 ^ (x % 2) * x ≤ 2 * T x := by
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · rw [h, pow_zero, one_mul, T_even h]; omega
      · rw [h, pow_one, T_odd h]; omega
    calc 3 ^ (x % 2 + K) * x = 3 ^ K * (3 ^ (x % 2) * x) := by ring
      _ ≤ 3 ^ K * (2 * T x) := Nat.mul_le_mul_left _ hxu
      _ = 2 * (3 ^ K * T x) := by ring
      _ ≤ 2 * (2 ^ t * M) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (t + 1) * M := by ring

/-- **A periodic signal cannot grow.** On a positive integer, an eventually periodic parity
signal of period `P` with `K` odd steps per period has `3^K < 2^P`, i.e. odd-step density
`K/P < log₃ 2`: there is no periodic signal at or above the growth threshold. -/
theorem periodic_parity_density_bound (n a P : ℕ) (hn : 0 < n) (hP : 0 < P)
    (hper : ∀ i, a ≤ i → T^[i + P] n % 2 = T^[i] n % 2) :
    3 ^ oddCount P (T^[a] n) < 2 ^ P := by
  have hcyc : T^[a + P] n = T^[a] n :=
    eventually_periodic_parity_forces_cycle 3 2 (by norm_num) n a P hper
  have hpos := T_iterate_pos hn a
  have h1 := pow_three_mul_le P (T^[a] n)
  rw [← Function.iterate_add_apply, Nat.add_comm P a, hcyc] at h1
  have h2 : 3 ^ oddCount P (T^[a] n) ≤ 2 ^ P := Nat.le_of_mul_le_mul_right h1 hpos
  have ho : 3 ^ oddCount P (T^[a] n) % 2 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have he : 2 ^ P % 2 = 0 := by
    obtain ⟨P', rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
    rw [pow_succ]; omega
  omega

/-- **Flux inequality.** While the orbit stays at or above a floor `m`, each odd step gains at
most a factor `(3 + 1/m)/2`. -/
theorem wavefront_flux_necessary (m : ℕ) : ∀ t n, (∀ i < t, m ≤ T^[i] n) →
    m ^ oddCount t n * 2 ^ t * T^[t] n ≤ (3 * m + 1) ^ oddCount t n * n
  | 0, n, _ => by simp [oddCountG]
  | t + 1, n, h => by
    have h0 : m ≤ n := h 0 (by omega)
    have ih := wavefront_flux_necessary m t (T n) (fun i hi => by
      have := h (i + 1) (by omega); rwa [Function.iterate_succ_apply] at this)
    rw [Function.iterate_succ_apply, oddCount_succ]
    generalize oddCount t (T n) = K at ih ⊢
    generalize T^[t] (T n) = M at ih ⊢
    have key : m ^ (n % 2) * 2 * T n ≤ (3 * m + 1) ^ (n % 2) * n := by
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn
      · rw [hn, pow_zero, pow_zero, one_mul, one_mul, T_even hn]; omega
      · rw [hn, pow_one, pow_one, T_odd hn]
        obtain ⟨a, rfl⟩ : ∃ a, n = 2 * a + 1 := ⟨n / 2, by omega⟩
        rw [show (2 * a + 1) / 2 = a by omega]
        nlinarith
    calc m ^ (n % 2 + K) * 2 ^ (t + 1) * M = m ^ (n % 2) * 2 * (m ^ K * 2 ^ t * M) := by ring
      _ ≤ m ^ (n % 2) * 2 * ((3 * m + 1) ^ K * T n) := Nat.mul_le_mul_left _ ih
      _ = (3 * m + 1) ^ K * (m ^ (n % 2) * 2 * T n) := by ring
      _ ≤ (3 * m + 1) ^ K * ((3 * m + 1) ^ (n % 2) * n) := Nat.mul_le_mul_left _ key
      _ = (3 * m + 1) ^ (n % 2 + K) * n := by ring

/-- **Necessary flux for a wavefront that does not recede.** If the orbit of `n > 0` stays at or
above `m` for `t` steps and ends at or above its start, then `m^K 2^t ≤ (3m+1)^K`, i.e.
`K/t ≥ log 2 / log(3 + 1/m)`. -/
theorem wavefront_flux_bound (m t n : ℕ) (hn : 0 < n) (h : ∀ i < t, m ≤ T^[i] n)
    (hret : n ≤ T^[t] n) :
    m ^ oddCount t n * 2 ^ t ≤ (3 * m + 1) ^ oddCount t n := by
  have h1 := wavefront_flux_necessary m t n h
  have h2 : m ^ oddCount t n * 2 ^ t * n ≤ (3 * m + 1) ^ oddCount t n * n :=
    le_trans (Nat.mul_le_mul_left _ hret) h1
  exact Nat.le_of_mul_le_mul_right h2 hn

/-! ### Finite-lifetime wavefronts: Mersenne cores, all-fives blocks, negative-cycle shadows -/

/-- `k` consecutive odd steps: `T^k(q 2^k - 1) = q 3^k - 1`. -/
theorem odd_run : ∀ k q, 1 ≤ q → T^[k] (q * 2 ^ k - 1) = q * 3 ^ k - 1
  | 0, q, _ => by simp
  | k + 1, q, hq => by
    have hY : 1 ≤ q * 2 ^ k := Nat.mul_pos hq (by positivity)
    have hstep : T (q * 2 ^ (k + 1) - 1) = (3 * q) * 2 ^ k - 1 := by
      rw [pow_succ, ← mul_assoc, mul_assoc 3 q]
      generalize q * 2 ^ k = Y at hY
      rw [T_odd (n := Y * 2 - 1) (by omega)]; omega
    rw [Function.iterate_succ_apply, hstep, odd_run k (3 * q) (by omega), pow_succ]
    congr 1; ring

/-- The binary Mersenne core `2^(2j) - 1` passes through the base-6 all-fives block `6^j - 1`
after `j` steps: base 6 does not remove the Mersenne core, it *is* the core's midpoint. -/
theorem mersenne_hits_allFives (j : ℕ) : T^[j] (2 ^ (2 * j) - 1) = 6 ^ j - 1 := by
  have e6 : (6 : ℕ) ^ j = 2 ^ j * 3 ^ j := by rw [← mul_pow]; norm_num
  rw [show 2 ^ (2 * j) = 2 ^ j * 2 ^ j by rw [← pow_add]; congr 1; omega,
    odd_run j (2 ^ j) Nat.one_le_two_pow, e6]

/-- A block of `j` trailing fives is consumed one cell per step and multiplies the prefix
by `9/6` each time: `T^j(q 6^j - 1) = q 9^j - 1`. -/
theorem allFives_run (j q : ℕ) (hq : 1 ≤ q) : T^[j] (q * 6 ^ j - 1) = q * 9 ^ j - 1 := by
  have e6 : (6 : ℕ) ^ j = 3 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
  have e9 : (9 : ℕ) ^ j = 3 ^ j * 3 ^ j := by rw [← mul_pow]; norm_num
  rw [e6, ← mul_assoc, odd_run j (q * 3 ^ j) (Nat.mul_pos hq (by positivity)), e9, mul_assoc]

/-- `q 6^j - 1` ends in `j` base-6 fives. -/
theorem allFives_digits (j q i : ℕ) (hq : 1 ≤ q) (hi : i < j) : dig (q * 6 ^ j - 1) i = 5 := by
  obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
  have e : q * 6 ^ (i + (d + 1)) = 6 ^ i * (6 * (q * 6 ^ d)) := by ring
  have hC : 1 ≤ q * 6 ^ d := Nat.mul_pos hq (by positivity)
  have h := Nat.mul_sub_div 0 (6 ^ i) (6 * (q * 6 ^ d)) (Nat.mul_pos (by positivity) (by omega))
  simp only [Nat.zero_add, Nat.zero_div] at h
  unfold dig
  rw [e, h]; omega

/-- **Bounded-lookahead base-6 guards fail on all-fives cores.** Whatever sits to the left of
`j` trailing fives, the orbit stays strictly above its start for the first `j` steps: no
window of fewer than `j + 1` low digits can certify descent within `j` steps. -/
theorem allFives_no_descent (j q i : ℕ) (hq : 1 ≤ q) (h1 : 1 ≤ i) (hi : i ≤ j) :
    q * 6 ^ j - 1 < T^[i] (q * 6 ^ j - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
  have hY : 1 ≤ q * 3 ^ (i + d) * 2 ^ d :=
    Nat.mul_pos (Nat.mul_pos hq (by positivity)) (by positivity)
  have e : q * 6 ^ (i + d) = (q * 3 ^ (i + d) * 2 ^ d) * 2 ^ i := by
    have e6 : (6 : ℕ) ^ (i + d) = 3 ^ (i + d) * 2 ^ (i + d) := by rw [← mul_pow]; norm_num
    rw [e6, pow_add 2]; ring
  rw [e, odd_run i _ hY]
  have h32 : 2 ^ i < 3 ^ i := Nat.pow_lt_pow_left (by norm_num) (by omega)
  generalize q * 3 ^ (i + d) * 2 ^ d = Y at hY
  have h3 : Y * 2 ^ i < Y * 3 ^ i := (Nat.mul_lt_mul_left (by omega)).mpr h32
  have h4 : 1 ≤ Y * 2 ^ i := Nat.mul_pos (by omega) (by positivity)
  omega

/-- Riding an affine return map: iterating `q A - c ↦ q B - c`. -/
theorem ride_cycle (f : ℕ → ℕ) (P A B c : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h : ∀ q, 1 ≤ q → f^[P] (q * A - c) = q * B - c) :
    ∀ k q, 1 ≤ q → f^[P * k] (q * A ^ k - c) = q * B ^ k - c
  | 0, q, _ => by simp
  | k + 1, q, hq => by
    rw [show P * (k + 1) = P * k + P by ring, Function.iterate_add_apply,
      show q * A ^ (k + 1) = (q * A ^ k) * A by ring, h _ (Nat.mul_pos hq (pow_pos hA k)),
      show q * A ^ k * B = (q * B) * A ^ k by ring,
      ride_cycle f P A B c hA hB h k (q * B) (Nat.mul_pos hq hB)]
    congr 1; ring

/-- One period of the shadow of the integer cycle `-5 → -7 → -10 → -5`. -/
theorem negFive_shadow (r : ℕ) : T^[3] (2 ^ 3 * r + 3) = 3 ^ 2 * r + 4 := by
  have h := shadow 3 3 r
  rwa [show oddCount 3 3 = 2 by decide, show T^[3] 3 = 4 by decide] at h

/-- One period of the shadow of the integer cycle through `-17` (period 11, 7 odd steps). -/
theorem negSeventeen_shadow (r : ℕ) : T^[11] (2 ^ 11 * r + 2031) = 3 ^ 7 * r + 2170 := by
  have h := shadow 11 2031 r
  rwa [show oddCount 11 2031 = 7 by decide, show T^[11] 2031 = 2170 by decide] at h

/-- The `-5` wavefront: growth `9/8` per three steps, for exactly as long as the supply of
factors of two lasts. -/
theorem negFive_wavefront (k q : ℕ) (hq : 1 ≤ q) :
    T^[3 * k] (q * 8 ^ k - 5) = q * 9 ^ k - 5 :=
  ride_cycle T 3 8 9 5 (by norm_num) (by norm_num) (fun q hq => by
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rw [show (r + 1) * 8 - 5 = 2 ^ 3 * r + 3 by omega, negFive_shadow r]; omega) k q hq

/-- The `-17` wavefront: growth `2187/2048` per eleven steps. -/
theorem negSeventeen_wavefront (k q : ℕ) (hq : 1 ≤ q) :
    T^[11 * k] (q * 2048 ^ k - 17) = q * 2187 ^ k - 17 :=
  ride_cycle T 11 2048 2187 17 (by norm_num) (by norm_num) (fun q hq => by
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rw [show (r + 1) * 2048 - 17 = 2 ^ 11 * r + 2031 by omega, negSeventeen_shadow r]
    omega) k q hq

/-! ## Pillar 3: what locality cannot see -/

/-- `3n - 1` (also a zero-carry base-6 automaton) has the nontrivial cycle `5 → 7 → 10 → 5`. -/
theorem threeNminusOne_cycle : (Tg 3 1)^[3] 5 = 5 ∧ ∀ t, (Tg 3 1)^[t] 5 ≠ 1 := by
  refine ⟨by decide, fun t => ?_⟩
  have : (Tg 3 1)^[t] 5 = 5 ∨ (Tg 3 1)^[t] 5 = 7 ∨ (Tg 3 1)^[t] 5 = 10 := by
    induction t with
    | zero => exact Or.inl rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h | h <;> rw [h] <;> decide
  omega

/-- `5n + 1` (a zero-carry base-10 automaton) has the nontrivial cycle through `13`. -/
theorem fiveNplusOne_cycle : (Tg 5 3)^[7] 13 = 13 ∧ ∀ t, (Tg 5 3)^[t] 13 ≠ 1 := by
  refine ⟨by decide, fun t => ?_⟩
  have : (Tg 5 3)^[t] 13 = 13 ∨ (Tg 5 3)^[t] 13 = 33 ∨ (Tg 5 3)^[t] 13 = 83 ∨
      (Tg 5 3)^[t] 13 = 208 ∨ (Tg 5 3)^[t] 13 = 104 ∨ (Tg 5 3)^[t] 13 = 52 ∨
      (Tg 5 3)^[t] 13 = 26 := by
    induction t with
    | zero => exact Or.inl rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h | h | h | h | h | h <;> rw [h] <;> decide
  omega

/-- **Locality barrier.** The exact zero-carry light cone holds for every `(p, c)` with
`c < p` in base `2p`; among these systems are `3n - 1` and `5n + 1`, where the analogue of
the conjecture is false.  No argument that uses only the carry-free local structure of the
base-6 automaton can prove the Collatz conjecture. -/
theorem locality_barrier :
    (∀ p c, c < p → ∀ t n,
      (Tg p c)^[t] n / (2 * p) ^ oddCountG p c t n = n / 2 ^ (t + oddCountG p c t n)) ∧
    ((Tg 3 1)^[3] 5 = 5 ∧ ∀ t, (Tg 3 1)^[t] 5 ≠ 1) ∧
    ((Tg 5 3)^[7] 13 = 13 ∧ ∀ t, (Tg 5 3)^[t] 13 ≠ 1) :=
  ⟨lightcone_general, threeNminusOne_cycle, fiveNplusOne_cycle⟩

/-- `3n + 5` in base 6: the injected constant `4` does carry, and the carry runs through an
arbitrarily long block (`m = 6^j - 1`): the part above position `j` changes from `2` to `3`. -/
theorem threeNplusFive_carry_ripple (j : ℕ) (hj : 1 ≤ j) :
    (3 * (6 ^ j - 1) + 4) / 6 ^ j = 3 ∧ (3 * (6 ^ j - 1)) / 6 ^ j = 2 := by
  have h6 : 6 ^ 1 ≤ 6 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  rw [pow_one] at h6
  generalize 6 ^ j = X at h6
  constructor
  · apply Nat.div_eq_of_lt_le <;> omega
  · apply Nat.div_eq_of_lt_le <;> omega

/-- The witness above is an honest `3n+5` step: `(3n+5)/2` at `n = 2·6^j - 1` is `3·6^j + 1`. -/
theorem threeNplusFive_ripple_witness (j : ℕ) : Tg 3 4 (2 * 6 ^ j - 1) = 3 * 6 ^ j + 1 := by
  have h : 1 ≤ 6 ^ j := Nat.one_le_pow _ _ (by norm_num)
  generalize 6 ^ j = X at h
  rw [Tg_odd (n := 2 * X - 1) (by omega)]; omega

/-- Binary contrast: in base 2 (indeed base 4) the `+1` of `3m + 1` can ripple through the
whole word. -/
theorem binary_triple_carry_ripple (j m : ℕ) (h : 3 * m + 1 = 4 ^ j) :
    (3 * m + 1) / 4 ^ j = 1 ∧ 3 * m / 4 ^ j = 0 := by
  have hpos : 0 < 4 ^ j := by positivity
  exact ⟨by rw [h, Nat.div_self hpos], Nat.div_eq_of_lt (by omega)⟩

end Collatz.Wave10.BaseSix

/-! ## Axiom audit: every public theorem -/

#print axioms Collatz.Wave10.BaseSix.Tg_even
#print axioms Collatz.Wave10.BaseSix.Tg_odd
#print axioms Collatz.Wave10.BaseSix.T_even
#print axioms Collatz.Wave10.BaseSix.T_odd
#print axioms Collatz.Wave10.BaseSix.T_eq_ite
#print axioms Collatz.Wave10.BaseSix.Tg_three_one
#print axioms Collatz.Wave10.BaseSix.Tg_five_three
#print axioms Collatz.Wave10.BaseSix.Tg_three_four
#print axioms Collatz.Wave10.BaseSix.oddCountG_succ
#print axioms Collatz.Wave10.BaseSix.oddCount_succ
#print axioms Collatz.Wave10.BaseSix.oddCountG_le
#print axioms Collatz.Wave10.BaseSix.iter_add
#print axioms Collatz.Wave10.BaseSix.iter_succ'
#print axioms Collatz.Wave10.BaseSix.T_eq_iter
#print axioms Collatz.Wave10.BaseSix.shortcut_iterate_eq_iter
#print axioms Collatz.Wave10.BaseSix.iter_eq_shortcut
#print axioms Collatz.Wave10.BaseSix.conjecture_iff_shortcut
#print axioms Collatz.Wave10.BaseSix.mul_add_div_two_mul
#print axioms Collatz.Wave10.BaseSix.mul_add_mod_two_mul
#print axioms Collatz.Wave10.BaseSix.Tg_odd_div
#print axioms Collatz.Wave10.BaseSix.Tg_odd_mod
#print axioms Collatz.Wave10.BaseSix.zero_carry
#print axioms Collatz.Wave10.BaseSix.dig_lt
#print axioms Collatz.Wave10.BaseSix.dig_zero_parity
#print axioms Collatz.Wave10.BaseSix.dig_half
#print axioms Collatz.Wave10.BaseSix.dig_triple_zero
#print axioms Collatz.Wave10.BaseSix.dig_triple_succ
#print axioms Collatz.Wave10.BaseSix.dig_triple_add_zero
#print axioms Collatz.Wave10.BaseSix.dig_triple_add_succ
#print axioms Collatz.Wave10.BaseSix.frozen_step_base6
#print axioms Collatz.Wave10.BaseSix.base6_step_exact
#print axioms Collatz.Wave10.BaseSix.ofDigits_parity
#print axioms Collatz.Wave10.BaseSix.ofDigits_halfL
#print axioms Collatz.Wave10.BaseSix.ofDigits_tripleL
#print axioms Collatz.Wave10.BaseSix.ofDigits_caStep
#print axioms Collatz.Wave10.BaseSix.base6_CA_exact
#print axioms Collatz.Wave10.BaseSix.base6_CA_iterate
#print axioms Collatz.Wave10.BaseSix.conjecture_iff_base6_CA
#print axioms Collatz.Wave10.BaseSix.halfL_lt
#print axioms Collatz.Wave10.BaseSix.tripleL_lt
#print axioms Collatz.Wave10.BaseSix.caStep_lt
#print axioms Collatz.Wave10.BaseSix.halfL_length
#print axioms Collatz.Wave10.BaseSix.tripleL_length
#print axioms Collatz.Wave10.BaseSix.caStep_length
#print axioms Collatz.Wave10.BaseSix.T_pos
#print axioms Collatz.Wave10.BaseSix.T_iterate_pos
#print axioms Collatz.Wave10.BaseSix.digit_length_change
#print axioms Collatz.Wave10.BaseSix.digits_length_change
#print axioms Collatz.Wave10.BaseSix.lightcone_general
#print axioms Collatz.Wave10.BaseSix.lightcone_exact
#print axioms Collatz.Wave10.BaseSix.lightcone_high_digits
#print axioms Collatz.Wave10.BaseSix.lightcone_digit
#print axioms Collatz.Wave10.BaseSix.lightcone_depends_only_on_top
#print axioms Collatz.Wave10.BaseSix.injected_block_lt
#print axioms Collatz.Wave10.BaseSix.shadow_general
#print axioms Collatz.Wave10.BaseSix.shadow
#print axioms Collatz.Wave10.BaseSix.lightcone_affine
#print axioms Collatz.Wave10.BaseSix.lightcone_decomposition
#print axioms Collatz.Wave10.BaseSix.congr_same_parity
#print axioms Collatz.Wave10.BaseSix.parity_affine
#print axioms Collatz.Wave10.BaseSix.parity_vector_determines_residue
#print axioms Collatz.Wave10.BaseSix.eventually_periodic_parity_forces_cycle
#print axioms Collatz.Wave10.BaseSix.cycle_orbit_bounded
#print axioms Collatz.Wave10.BaseSix.no_periodic_base6_divergent_wavefront
#print axioms Collatz.Wave10.BaseSix.no_periodic_divergent_frozen
#print axioms Collatz.Wave10.BaseSix.pow_three_mul_le
#print axioms Collatz.Wave10.BaseSix.periodic_parity_density_bound
#print axioms Collatz.Wave10.BaseSix.wavefront_flux_necessary
#print axioms Collatz.Wave10.BaseSix.wavefront_flux_bound
#print axioms Collatz.Wave10.BaseSix.odd_run
#print axioms Collatz.Wave10.BaseSix.mersenne_hits_allFives
#print axioms Collatz.Wave10.BaseSix.allFives_run
#print axioms Collatz.Wave10.BaseSix.allFives_digits
#print axioms Collatz.Wave10.BaseSix.allFives_no_descent
#print axioms Collatz.Wave10.BaseSix.ride_cycle
#print axioms Collatz.Wave10.BaseSix.negFive_shadow
#print axioms Collatz.Wave10.BaseSix.negSeventeen_shadow
#print axioms Collatz.Wave10.BaseSix.negFive_wavefront
#print axioms Collatz.Wave10.BaseSix.negSeventeen_wavefront
#print axioms Collatz.Wave10.BaseSix.threeNminusOne_cycle
#print axioms Collatz.Wave10.BaseSix.fiveNplusOne_cycle
#print axioms Collatz.Wave10.BaseSix.locality_barrier
#print axioms Collatz.Wave10.BaseSix.threeNplusFive_carry_ripple
#print axioms Collatz.Wave10.BaseSix.threeNplusFive_ripple_witness
#print axioms Collatz.Wave10.BaseSix.binary_triple_carry_ripple
