import Collatz.Wave10.TwoAdicConjugacyAndTransfer

/-!
# Wave 12F: exact `2`-adic shadow tracking, multi-stage shadow chaining, and the horizon wall

Everything is stated for Wave 10A's integer shortcut map
`Tz d n = n / 2` (`n` even), `(3 n + d) / 2` (`n` odd), on all of `ℤ`, so that the negative
cycles `-1`, `-5`, `-17` of `3n+1` are honest periodic points, and then transported to
`T1` on `ℕ` and to the frozen `Collatz.iter`.

Notation: `par n ∈ {0, 1}` is the parity bit, `oddCount d t n` the number of odd states among
the first `t` iterates of `n`.

* **Pillar 1 (exact shadow tracking).**
  `shadow_tracking_exact`: `T^t (r + 2^t m) = T^t r + 3^(oddCount t r) m` for *all* integers
  `r, m` and all `d`.  `shadow_tracking_partial` is the in-flight formula
  `T^j (r + 2^L m) = T^j r + 3^K(j) 2^(L-j) m`, `shadow_iff` says the shadow length is *exactly*
  the `2`-adic valuation of `n - r` (`shadow_escape_exact`: the parity differs at step `v₂(n-r)`),
  and `shadow_growth_at_escape`, `neg_five_shadow_growth`, `neg_seventeen_shadow_growth` are the
  closed forms `3^L m - 1`, `9^j m - 5`, `2187^j m - 17` at the escape moment.
  `rational_shadow_tracking` transports everything to `3n+q` cycles (rational cycles `a/q`);
  `nineteen_fifths_shadow` is the contracting example `19/5`.
* **Multi-stage chaining.**  `multi_stage_shadow_chain`: for *any* list of stages `(r_j, L_j)`
  (arbitrary integer targets, arbitrary lengths) the integers that shadow `r_1` for `L_1` steps,
  then `r_2` for `L_2` steps, ... form **exactly one residue class modulo `2^(L_1+…+L_J)`**
  (existence is the Hensel/CRT lift using that `3^K` is a unit mod `2^B`; uniqueness is the
  bit cost).  `chain_growth_exact` is the exact post-chain value, `chain_realizer_ge` produces
  realizers above any floor (e.g. `2^71`), and `worked_three_stage_chain` is a kernel-checked
  `72`-bit three-stage chain `-1 | -5 | -17`.
* **Bit cost versus gain.**  `growth_upper`/`growth_lower` sandwich every orbit,
  `chain_stage_cost` is the per-stage bit bill `2^(L_j + K_{<j}) ≤ 3^(K_{<j}) (n₀ - r_j)`,
  `chain_all_odd_is_mersenne` shows a chain with the maximal gain `3^B/2^B` *is* the single
  Mersenne shadow, and `mersenne_dominates` shows that no `B`-bit start beats `2^B - 1` at any
  time `t ≤ B`.
* **Pillar 3 (horizon wall).**  `shadow_horizon_theorem` (Terras bijection with exact gain),
  `terras_bijection`, `word_least_positive_realizer`, `shadow_must_break`,
  `eternal_itinerary_unique`, `no_eternal_negative_shadow`, `chain_free_continuation`
  (the post-horizon residue is completely unconstrained), `shadow_then_collapse`
  (explicit starts that shadow `-1` for `L+1` steps and then fall straight to `1`),
  `shadow_excursions_unbounded` (arbitrarily large finite excursions of the frozen map), and
  `mersenne_odd_merge` (the cores `2^L - 1`, `L` odd, and `2^(L+1) - 1` coalesce two steps
  after escape: Mersenne cores are not independent trials).

Nothing here refutes or proves `Collatz.Conjecture`; the file is an exact description of what
deterministic `2`-adic shadow forcing can and cannot control.
-/

namespace Collatz.Wave12F

open Collatz.Wave10.TwoAdic (Tz T1 Tz_iterate_natCast T1_iterate_eq_iter)

/-! ## 1. One step: parity bits and the difference law -/

/-- The parity bit of an integer. -/
def par (n : ℤ) : ℕ := if n % 2 = 0 then 0 else 1

/-- Number of odd states among `n, T n, …, T^(t-1) n` for `T = Tz d`. -/
def oddCount (d : ℤ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | t + 1, n => par n + oddCount d t (Tz d n)

theorem par_le_one (n : ℤ) : par n ≤ 1 := by
  unfold par
  split_ifs <;> omega

theorem par_add_two_mul (r m : ℤ) : par (r + 2 * m) = par r := by
  have h : (r + 2 * m) % 2 = r % 2 := by omega
  unfold par
  rw [h]

theorem par_eq_iff (n r : ℤ) : par n = par r ↔ (2 : ℤ) ∣ n - r := by
  unfold par
  constructor
  · intro h
    split_ifs at h <;> omega
  · intro h
    split_ifs <;> omega

/-- **One-step difference law.**  A perturbation by `2 m` passes through one shortcut step as
`m` (even state) or `3 m` (odd state); this holds for every offset `d` and every sign. -/
theorem Tz_add_two_mul (d r m : ℤ) : Tz d (r + 2 * m) = Tz d r + 3 ^ par r * m := by
  have h : (r + 2 * m) % 2 = r % 2 := by omega
  unfold Tz par
  rw [h]
  split_ifs
  · rw [pow_zero, one_mul]
    omega
  · rw [pow_one]
    omega

theorem oddCount_le (d : ℤ) : ∀ (t : ℕ) (n : ℤ), oddCount d t n ≤ t
  | 0, _ => le_rfl
  | t + 1, n => by
    have h1 := par_le_one n
    have h2 := oddCount_le d t (Tz d n)
    simp only [oddCount]
    omega

theorem oddCount_add (d : ℤ) : ∀ (a b : ℕ) (n : ℤ),
    oddCount d (a + b) n = oddCount d a n + oddCount d b ((Tz d)^[a] n)
  | 0, b, n => by simp [oddCount]
  | a + 1, b, n => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [oddCount, Function.iterate_succ_apply]
    rw [oddCount_add d a b (Tz d n)]
    omega

/-! ## 2. Pillar 1: the exact shadow-tracking theorem -/

/-- **Exact shadow tracking.**  For all integers `r, m` and every offset `d`, the orbit of
`r + 2^t m` is the orbit of `r` plus the transported perturbation `3^K m`, where `K` counts the
odd steps of **`r`** (not of the perturbed point). -/
theorem shadow_tracking_exact (d : ℤ) : ∀ (t : ℕ) (r m : ℤ),
    (Tz d)^[t] (r + 2 ^ t * m) = (Tz d)^[t] r + 3 ^ oddCount d t r * m
  | 0, r, m => by simp [oddCount]
  | t + 1, r, m => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show r + 2 ^ (t + 1) * m = r + 2 * (2 ^ t * m) by ring, Tz_add_two_mul,
      show (3 : ℤ) ^ par r * (2 ^ t * m) = 2 ^ t * (3 ^ par r * m) by ring,
      shadow_tracking_exact d t]
    simp only [oddCount]
    ring

/-- The shadow has the same odd count as its target. -/
theorem oddCount_shadow (d : ℤ) : ∀ (t : ℕ) (r m : ℤ),
    oddCount d t (r + 2 ^ t * m) = oddCount d t r
  | 0, _, _ => rfl
  | t + 1, r, m => by
    rw [show r + 2 ^ (t + 1) * m = r + 2 * (2 ^ t * m) by ring]
    simp only [oddCount]
    rw [par_add_two_mul, Tz_add_two_mul,
      show (3 : ℤ) ^ par r * (2 ^ t * m) = 2 ^ t * (3 ^ par r * m) by ring,
      oddCount_shadow d t]

/-- **In-flight shadow formula**: `n_j = r_j + 3^(K(j)) 2^(L-j) m` for every `j ≤ L`. -/
theorem shadow_tracking_partial (d : ℤ) (L j : ℕ) (hj : j ≤ L) (r m : ℤ) :
    (Tz d)^[j] (r + 2 ^ L * m) = (Tz d)^[j] r + 3 ^ oddCount d j r * 2 ^ (L - j) * m := by
  have h := shadow_tracking_exact d j r (2 ^ (L - j) * m)
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj] at h
  rw [h]
  ring

theorem oddCount_shadow_partial (d : ℤ) (L j : ℕ) (hj : j ≤ L) (r m : ℤ) :
    oddCount d j (r + 2 ^ L * m) = oddCount d j r := by
  have h := oddCount_shadow d j r (2 ^ (L - j) * m)
  rwa [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj] at h

/-- For the first `L` steps the shadow has **exactly the parity word of its target**. -/
theorem shadow_parity (d : ℤ) (L j : ℕ) (hj : j < L) (r m : ℤ) :
    par ((Tz d)^[j] (r + 2 ^ L * m)) = par ((Tz d)^[j] r) := by
  rw [shadow_tracking_partial d L j hj.le]
  have h2 : (2 : ℤ) ^ (L - j) = 2 * 2 ^ (L - j - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [h2, show (Tz d)^[j] r + 3 ^ oddCount d j r * (2 * 2 ^ (L - j - 1)) * m
      = (Tz d)^[j] r + 2 * (3 ^ oddCount d j r * 2 ^ (L - j - 1) * m) by ring, par_add_two_mul]

theorem isCoprime_two_pow_three_pow (a b : ℕ) : IsCoprime ((2 : ℤ) ^ a) ((3 : ℤ) ^ b) :=
  IsCoprime.pow ⟨-1, 1, by norm_num⟩

/-- **Shadow rigidity (the bit bill).**  Agreeing with `r` in parity for `L` steps forces
`n ≡ r (mod 2^L)`: every guaranteed step of shadow pins one more bit of `n`. -/
theorem shadow_rigidity (d : ℤ) : ∀ (L : ℕ) (n r : ℤ),
    (∀ j, j < L → par ((Tz d)^[j] n) = par ((Tz d)^[j] r)) → (2 : ℤ) ^ L ∣ n - r
  | 0, n, r, _ => by simp
  | L + 1, n, r, h => by
    have h0 : par n = par r := h 0 (Nat.succ_pos _)
    obtain ⟨m, hm⟩ := (par_eq_iff n r).mp h0
    have hn : n = r + 2 * m := by linarith
    have hstep : Tz d n - Tz d r = 3 ^ par r * m := by
      rw [hn, Tz_add_two_mul]
      ring
    have hih := shadow_rigidity d L (Tz d n) (Tz d r) (fun j hj => by
      have := h (j + 1) (Nat.succ_lt_succ hj)
      rwa [Function.iterate_succ_apply, Function.iterate_succ_apply] at this)
    rw [hstep] at hih
    obtain ⟨q, hq⟩ := (isCoprime_two_pow_three_pow L (par r)).dvd_of_dvd_mul_left hih
    exact ⟨q, by rw [hm, hq]; ring⟩

/-- **Shadow length = `2`-adic valuation.**  `n` follows the parity word of `r` for `L` steps
iff `2^L ∣ n - r`. -/
theorem shadow_iff (d : ℤ) (L : ℕ) (n r : ℤ) :
    (∀ j, j < L → par ((Tz d)^[j] n) = par ((Tz d)^[j] r)) ↔ (2 : ℤ) ^ L ∣ n - r := by
  constructor
  · exact shadow_rigidity d L n r
  · rintro ⟨m, hm⟩ j hj
    have hn : n = r + 2 ^ L * m := by linarith
    rw [hn]
    exact shadow_parity d L j hj r m

/-- Shadow tracking in divisibility form, with the escape value made explicit. -/
theorem shadow_of_dvd (d : ℤ) (L : ℕ) (n r : ℤ) (h : (2 : ℤ) ^ L ∣ n - r) :
    (Tz d)^[L] n = (Tz d)^[L] r + 3 ^ oddCount d L r * ((n - r) / 2 ^ L) ∧
      oddCount d L n = oddCount d L r := by
  obtain ⟨m, hm⟩ := h
  have hn : n = r + 2 ^ L * m := by linarith
  have h2 : (2 : ℤ) ^ L ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hm, Int.mul_ediv_cancel_left _ h2, hn]
  exact ⟨shadow_tracking_exact d L r m, oddCount_shadow d L r m⟩

/-- **Sharp shadow escape.**  If `2^L` exactly divides `n - r`, the two orbits agree in parity
for the first `L` steps and **disagree at step `L`**. -/
theorem shadow_escape_exact (d : ℤ) (L : ℕ) (n r : ℤ) (h : (2 : ℤ) ^ L ∣ n - r)
    (h' : ¬ (2 : ℤ) ^ (L + 1) ∣ n - r) :
    (∀ j, j < L → par ((Tz d)^[j] n) = par ((Tz d)^[j] r)) ∧
      par ((Tz d)^[L] n) ≠ par ((Tz d)^[L] r) := by
  have hL := (shadow_iff d L n r).mpr h
  refine ⟨hL, fun hbad => h' ((shadow_iff d (L + 1) n r).mp ?_)⟩
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
  · exact hL j hj'
  · exact hbad

/-! ### Periodic targets and the closed forms for `-1`, `-5`, `-17` -/

theorem iterate_period_mul (d : ℤ) (S : ℕ) (r : ℤ) (h : (Tz d)^[S] r = r) :
    ∀ j : ℕ, (Tz d)^[S * j] r = r
  | 0 => rfl
  | j + 1 => by
    rw [Nat.mul_succ, Function.iterate_add_apply, h, iterate_period_mul d S r h j]

theorem oddCount_period_mul (d : ℤ) (S : ℕ) (r : ℤ) (h : (Tz d)^[S] r = r) :
    ∀ j : ℕ, oddCount d (S * j) r = j * oddCount d S r
  | 0 => by simp [oddCount]
  | j + 1 => by
    rw [Nat.mul_succ, oddCount_add, iterate_period_mul d S r h j,
      oddCount_period_mul d S r h j]
    ring

/-- **Growth along a periodic shadow.**  If `r` has period `S` with `K` odd steps, then after
`j` full periods the shadow `r + 2^(S j) m` sits at `r + (3^K)^j m`. -/
theorem periodic_shadow_growth (d : ℤ) (S : ℕ) (r : ℤ) (h : (Tz d)^[S] r = r) (j : ℕ) (m : ℤ) :
    (Tz d)^[S * j] (r + 2 ^ (S * j) * m) = r + (3 ^ oddCount d S r) ^ j * m := by
  rw [shadow_tracking_exact, iterate_period_mul d S r h, oddCount_period_mul d S r h, ← pow_mul,
    Nat.mul_comm]

theorem neg_one_fixed : Tz 1 (-1) = -1 := by decide

theorem neg_five_periodic : (Tz 1)^[3] (-5) = -5 := by decide

theorem neg_seventeen_periodic : (Tz 1)^[11] (-17) = -17 := by decide

theorem oddCount_neg_one : ∀ L : ℕ, oddCount 1 L (-1) = L
  | 0 => rfl
  | L + 1 => by
    simp only [oddCount]
    rw [neg_one_fixed, oddCount_neg_one L]
    have : par (-1) = 1 := by decide
    omega

theorem oddCount_neg_five : oddCount 1 3 (-5) = 2 := by decide

theorem oddCount_neg_seventeen : oddCount 1 11 (-17) = 7 := by decide

/-- **Post-escape value of a `-1` shadow.**  `T^L (2^L m - 1) = 3^L m - 1` for every integer
`m`: exact growth by `(3/2)^L` on the shifted variable `n + 1`. -/
theorem shadow_growth_at_escape (L : ℕ) (m : ℤ) :
    (Tz 1)^[L] (2 ^ L * m - 1) = 3 ^ L * m - 1 := by
  have h := shadow_tracking_exact 1 L (-1) m
  rw [oddCount_neg_one, Function.iterate_fixed neg_one_fixed] at h
  rw [show (2 : ℤ) ^ L * m - 1 = -1 + 2 ^ L * m by ring, h]
  ring

/-- **Post-escape value of a `-5` shadow** after `j` periods (`3` steps, `2` odd each). -/
theorem neg_five_shadow_growth (j : ℕ) (m : ℤ) :
    (Tz 1)^[3 * j] (2 ^ (3 * j) * m - 5) = 9 ^ j * m - 5 := by
  have h := periodic_shadow_growth 1 3 (-5) neg_five_periodic j m
  rw [oddCount_neg_five] at h
  rw [show (2 : ℤ) ^ (3 * j) * m - 5 = -5 + 2 ^ (3 * j) * m by ring, h]
  norm_num
  ring

/-- **Post-escape value of a `-17` shadow** after `j` periods (`11` steps, `7` odd each). -/
theorem neg_seventeen_shadow_growth (j : ℕ) (m : ℤ) :
    (Tz 1)^[11 * j] (2 ^ (11 * j) * m - 17) = 2187 ^ j * m - 17 := by
  have h := periodic_shadow_growth 1 11 (-17) neg_seventeen_periodic j m
  rw [oddCount_neg_seventeen] at h
  rw [show (2 : ℤ) ^ (11 * j) * m - 17 = -17 + 2 ^ (11 * j) * m by ring, h]
  norm_num
  ring

/-- A `-1` shadow with odd cofactor breaks **exactly** at step `L`: the state is even. -/
theorem mersenne_escape_even (L : ℕ) (m : ℤ) (hm : m % 2 = 1) :
    par ((Tz 1)^[L] (2 ^ L * m - 1)) = 0 := by
  rw [shadow_growth_at_escape]
  have h3 : (3 : ℤ) ^ L % 2 = 1 := by
    induction L with
    | zero => rfl
    | succ L ih => rw [pow_succ]; omega
  have : (3 ^ L * m - 1) % 2 = 0 := by
    have := Int.mul_emod (3 ^ L) m 2
    rw [h3, hm] at this
    omega
  simp [par, this]

/-! ### Rational cycles: the `3n+q` transport -/

/-- Scaling law on integers: `T_q (q n) = q T_1 n` for odd `q`. -/
theorem Tz_mul (q : ℤ) (hq : q % 2 = 1) (n : ℤ) : Tz q (q * n) = q * Tz 1 n := by
  obtain ⟨k, rfl⟩ : ∃ k, q = 2 * k + 1 := ⟨q / 2, by omega⟩
  rcases Int.emod_two_eq_zero_or_one n with h | h
  · obtain ⟨a, rfl⟩ : ∃ a, n = 2 * a := ⟨n / 2, by omega⟩
    have hT : Tz 1 (2 * a) = a := by
      unfold Tz
      split_ifs
      omega
    have e1 : (2 * k + 1) * (2 * a) = 2 * ((2 * k + 1) * a) := by ring
    rw [hT, e1]
    generalize (2 * k + 1) * a = p
    unfold Tz
    split_ifs <;> omega
  · obtain ⟨a, rfl⟩ : ∃ a, n = 2 * a + 1 := ⟨n / 2, by omega⟩
    have hT : Tz 1 (2 * a + 1) = 3 * a + 2 := by
      unfold Tz
      split_ifs <;> omega
    have e1 : (2 * k + 1) * (2 * a + 1) = 2 * (2 * (k * a) + k + a) + 1 := by ring
    have e2 : (2 * k + 1) * (3 * a + 2) = 6 * (k * a) + 4 * k + 3 * a + 2 := by ring
    rw [hT, e1, e2]
    generalize k * a = p
    unfold Tz
    split_ifs <;> omega

theorem Tz_iterate_mul (q : ℤ) (hq : q % 2 = 1) : ∀ (t : ℕ) (n : ℤ),
    (Tz q)^[t] (q * n) = q * (Tz 1)^[t] n
  | 0, _ => rfl
  | t + 1, n => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Tz_mul q hq,
      Tz_iterate_mul q hq t]

/-- **Shadowing a rational cycle `a / q`.**  If `q n ≡ a (mod 2^L)` (`q` odd), then `q` times
the `3n+1` orbit of `n` is the `3n+q` orbit of `a` plus the transported perturbation. -/
theorem rational_shadow_tracking (q : ℤ) (hq : q % 2 = 1) (L : ℕ) (n a : ℤ)
    (h : (2 : ℤ) ^ L ∣ q * n - a) :
    q * (Tz 1)^[L] n = (Tz q)^[L] a + 3 ^ oddCount q L a * ((q * n - a) / 2 ^ L) := by
  rw [← Tz_iterate_mul q hq]
  exact (shadow_of_dvd q L (q * n) a h).1

theorem nineteen_periodic : (Tz 5)^[5] 19 = 19 := by decide

theorem oddCount_nineteen : oddCount 5 5 19 = 3 := by decide

/-- **A contracting rational shadow.**  `19/5` is a `T_1`-periodic point of `ℤ_2` (the `3n+5`
cycle through `19`, period `5`, `3` odd steps, `27 < 32`): if `5 n ≡ 19 (mod 2^(5 j))` then
after `5 j` steps `5 n_{5j} = 19 + 27^j (5 n - 19) / 32^j`.  Positive rational cycles are
*contracting* shadows; only the negative ones grow. -/
theorem nineteen_fifths_shadow (j : ℕ) (n : ℤ) (h : (2 : ℤ) ^ (5 * j) ∣ 5 * n - 19) :
    5 * (Tz 1)^[5 * j] n = 19 + 27 ^ j * ((5 * n - 19) / 2 ^ (5 * j)) := by
  have h1 := rational_shadow_tracking 5 (by norm_num) (5 * j) n 19 h
  rw [iterate_period_mul 5 5 19 nineteen_periodic,
    oddCount_period_mul 5 5 19 nineteen_periodic, oddCount_nineteen, Nat.mul_comm j 3,
    pow_mul] at h1
  rw [h1]
  norm_num

/-! ## 3. Universal speed limits for `3n+1` on nonnegative integers -/

theorem Tz_one_nonneg {n : ℤ} (hn : 0 ≤ n) : 0 ≤ Tz 1 n := by
  unfold Tz
  split_ifs <;> omega

theorem iterate_nonneg : ∀ (t : ℕ) {n : ℤ}, 0 ≤ n → 0 ≤ (Tz 1)^[t] n
  | 0, _, hn => hn
  | t + 1, n, hn => by
    rw [Function.iterate_succ_apply]
    exact iterate_nonneg t (Tz_one_nonneg hn)

/-- **Upper speed limit.**  `2^K (n_t + 1) ≤ 3^K (n + 1)` with `K` the number of odd steps:
the shifted orbit gains at most `log₂(3/2)` bits per odd step and nothing on even steps. -/
theorem growth_upper : ∀ (t : ℕ) (n : ℤ), 0 ≤ n →
    2 ^ oddCount 1 t n * ((Tz 1)^[t] n + 1) ≤ 3 ^ oddCount 1 t n * (n + 1)
  | 0, n, _ => by simp [oddCount]
  | t + 1, n, hn => by
    have ih := growth_upper t (Tz 1 n) (Tz_one_nonneg hn)
    rw [Function.iterate_succ_apply]
    simp only [oddCount]
    have h3 : (0 : ℤ) < 3 ^ oddCount 1 t (Tz 1 n) := by positivity
    rcases Int.emod_two_eq_zero_or_one n with h | h
    · have hp : par n = 0 := by simp [par, h]
      have hT : Tz 1 n + 1 ≤ n + 1 := by
        unfold Tz
        split_ifs
        omega
      rw [hp, zero_add]
      exact ih.trans (mul_le_mul_of_nonneg_left hT h3.le)
    · have hp : par n = 1 := by simp [par, h]
      have hT : 2 * (Tz 1 n + 1) = 3 * (n + 1) := by
        unfold Tz
        split_ifs <;> omega
      rw [hp]
      calc (2 : ℤ) ^ (1 + oddCount 1 t (Tz 1 n)) * ((Tz 1)^[t] (Tz 1 n) + 1)
          = 2 * (2 ^ oddCount 1 t (Tz 1 n) * ((Tz 1)^[t] (Tz 1 n) + 1)) := by ring
        _ ≤ 2 * (3 ^ oddCount 1 t (Tz 1 n) * (Tz 1 n + 1)) := by linarith
        _ = 3 ^ oddCount 1 t (Tz 1 n) * (2 * (Tz 1 n + 1)) := by ring
        _ = 3 ^ (1 + oddCount 1 t (Tz 1 n)) * (n + 1) := by rw [hT]; ring

/-- **Lower speed limit.**  `3^K n ≤ 2^t n_t`. -/
theorem growth_lower : ∀ (t : ℕ) (n : ℤ), 0 ≤ n →
    3 ^ oddCount 1 t n * n ≤ 2 ^ t * (Tz 1)^[t] n
  | 0, n, _ => by simp [oddCount]
  | t + 1, n, hn => by
    have ih := growth_lower t (Tz 1 n) (Tz_one_nonneg hn)
    rw [Function.iterate_succ_apply]
    simp only [oddCount]
    have h3 : (0 : ℤ) < 3 ^ oddCount 1 t (Tz 1 n) := by positivity
    rcases Int.emod_two_eq_zero_or_one n with h | h
    · have hp : par n = 0 := by simp [par, h]
      have hT : n = 2 * Tz 1 n := by
        unfold Tz
        split_ifs
        omega
      rw [hp, zero_add]
      calc (3 : ℤ) ^ oddCount 1 t (Tz 1 n) * n
          = 2 * (3 ^ oddCount 1 t (Tz 1 n) * Tz 1 n) := by
            linear_combination (3 : ℤ) ^ oddCount 1 t (Tz 1 n) * hT
        _ ≤ 2 * (2 ^ t * (Tz 1)^[t] (Tz 1 n)) := by linarith
        _ = 2 ^ (t + 1) * (Tz 1)^[t] (Tz 1 n) := by ring
    · have hp : par n = 1 := by simp [par, h]
      have hT : 3 * n ≤ 2 * Tz 1 n := by
        unfold Tz
        split_ifs <;> omega
      rw [hp]
      calc (3 : ℤ) ^ (1 + oddCount 1 t (Tz 1 n)) * n
          = 3 ^ oddCount 1 t (Tz 1 n) * (3 * n) := by ring
        _ ≤ 3 ^ oddCount 1 t (Tz 1 n) * (2 * Tz 1 n) := mul_le_mul_of_nonneg_left hT h3.le
        _ = 2 * (3 ^ oddCount 1 t (Tz 1 n) * Tz 1 n) := by ring
        _ ≤ 2 * (2 ^ t * (Tz 1)^[t] (Tz 1 n)) := by linarith
        _ = 2 ^ (t + 1) * (Tz 1)^[t] (Tz 1 n) := by ring

/-- `(3/2)^t` speed limit in time: `2^t (n_t + 1) ≤ 3^t (n + 1)`. -/
theorem growth_upper_time (t : ℕ) (n : ℤ) (hn : 0 ≤ n) :
    2 ^ t * ((Tz 1)^[t] n + 1) ≤ 3 ^ t * (n + 1) := by
  have hK := oddCount_le 1 t n
  have h := growth_upper t n hn
  have hX := iterate_nonneg t hn
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hK
  have h23 : (2 : ℤ) ^ e ≤ 3 ^ e := pow_le_pow_left₀ (by norm_num) (by norm_num) e
  have hpos : (0 : ℤ) ≤ 3 ^ oddCount 1 t n * (n + 1) := by positivity
  have h2t : (2 : ℤ) ^ t = 2 ^ e * 2 ^ oddCount 1 t n := by
    rw [← pow_add]
    congr 1
    omega
  have h3t : (3 : ℤ) ^ t = 3 ^ e * 3 ^ oddCount 1 t n := by
    rw [← pow_add]
    congr 1
    omega
  calc (2 : ℤ) ^ t * ((Tz 1)^[t] n + 1)
      = 2 ^ e * (2 ^ oddCount 1 t n * ((Tz 1)^[t] n + 1)) := by rw [h2t]; ring
    _ ≤ 2 ^ e * (3 ^ oddCount 1 t n * (n + 1)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ 3 ^ e * (3 ^ oddCount 1 t n * (n + 1)) := mul_le_mul_of_nonneg_right h23 hpos
    _ = 3 ^ t * (n + 1) := by rw [h3t]; ring

/-- `oddCount = L` iff all of the first `L` states are odd. -/
theorem oddCount_eq_iff (d : ℤ) : ∀ (L : ℕ) (n : ℤ),
    oddCount d L n = L ↔ ∀ j, j < L → par ((Tz d)^[j] n) = 1
  | 0, n => by simp [oddCount]
  | L + 1, n => by
    have h1 := par_le_one n
    have h2 := oddCount_le d L (Tz d n)
    have ih := oddCount_eq_iff d L (Tz d n)
    simp only [oddCount]
    constructor
    · intro h j hj
      have hp : par n = 1 := by omega
      have hc : oddCount d L (Tz d n) = L := by omega
      rcases j with _ | j
      · exact hp
      · rw [Function.iterate_succ_apply]
        exact ih.mp hc j (by omega)
    · intro h
      have hp : par n = 1 := h 0 (Nat.succ_pos _)
      have hc : oddCount d L (Tz d n) = L := ih.mpr (fun j hj => by
        have := h (j + 1) (by omega)
        rwa [Function.iterate_succ_apply] at this)
      omega

/-- **The all-odd word is the Mersenne class.**  `L` consecutive odd steps of `3n+1`
(maximal gain `(3/2)^L`) happen iff `n ≡ -1 (mod 2^L)`. -/
theorem all_odd_iff_mersenne (L : ℕ) (n : ℤ) : oddCount 1 L n = L ↔ (2 : ℤ) ^ L ∣ n + 1 := by
  rw [oddCount_eq_iff, show n + 1 = n - (-1) by ring, ← shadow_iff 1 L n (-1)]
  have hfix : ∀ j : ℕ, par ((Tz 1)^[j] (-1)) = 1 := fun j => by
    rw [Function.iterate_fixed neg_one_fixed]
    decide
  constructor
  · intro h j hj
    rw [h j hj, hfix]
  · intro h j hj
    rw [h j hj, hfix]

/-- **Designed-horizon cap.**  A start with at most `B` bits (`n + 1 ≤ 2^B`) satisfies
`n_t + 1 ≤ 3^t 2^(B-t)` for every `t ≤ B`. -/
theorem designed_horizon_cap (B t : ℕ) (ht : t ≤ B) (n : ℤ) (hn : 0 ≤ n)
    (hB : n + 1 ≤ 2 ^ B) : (Tz 1)^[t] n + 1 ≤ 3 ^ t * 2 ^ (B - t) := by
  have h := growth_upper_time t n hn
  have h2 : (0 : ℤ) < 2 ^ t := by positivity
  have h3 : (0 : ℤ) ≤ 3 ^ t := by positivity
  have hBt : (2 : ℤ) ^ B = 2 ^ (B - t) * 2 ^ t := by rw [← pow_add, Nat.sub_add_cancel ht]
  have h4 : ((Tz 1)^[t] n + 1) * 2 ^ t ≤ 3 ^ t * 2 ^ (B - t) * 2 ^ t := by
    calc ((Tz 1)^[t] n + 1) * 2 ^ t = 2 ^ t * ((Tz 1)^[t] n + 1) := by ring
      _ ≤ 3 ^ t * (n + 1) := h
      _ ≤ 3 ^ t * 2 ^ B := mul_le_mul_of_nonneg_left hB h3
      _ = 3 ^ t * 2 ^ (B - t) * 2 ^ t := by rw [hBt]; ring
  exact le_of_mul_le_mul_right h4 h2

/-! ## 4. Multi-stage shadow chaining -/

/-- `Chain d [(r₁, L₁), …, (r_J, L_J)] n`: `n` shadows `r₁` for `L₁` steps, the state reached
then shadows `r₂` for `L₂` steps, and so on.  Targets are arbitrary integers. -/
def Chain (d : ℤ) : List (ℤ × ℕ) → ℤ → Prop
  | [], _ => True
  | s :: rest, n => (2 : ℤ) ^ s.2 ∣ n - s.1 ∧ Chain d rest ((Tz d)^[s.2] n)

/-- Total designed length `L₁ + … + L_J` of a chain. -/
def chainLen : List (ℤ × ℕ) → ℕ
  | [] => 0
  | s :: rest => s.2 + chainLen rest

/-- Total number of odd steps of a chain, read off the **targets**. -/
def chainOdd (d : ℤ) : List (ℤ × ℕ) → ℕ
  | [] => 0
  | s :: rest => oddCount d s.2 s.1 + chainOdd d rest

/-- **Multi-stage shadow-chaining theorem.**  For any offset `d` and any list of stages, the
integers realising the chain are **exactly one residue class modulo `2^(L₁+…+L_J)`**, with a
canonical representative `0 ≤ c < 2^(L₁+…+L_J)`.  Existence is the Hensel/CRT lift (the
transported cofactor is multiplied by the `2`-adic unit `3^K`); uniqueness is the bit bill. -/
theorem multi_stage_shadow_chain (d : ℤ) : ∀ stages : List (ℤ × ℕ),
    ∃ c : ℤ, 0 ≤ c ∧ c < 2 ^ chainLen stages ∧
      ∀ n : ℤ, Chain d stages n ↔ (2 : ℤ) ^ chainLen stages ∣ n - c
  | [] => ⟨0, le_rfl, by simp [chainLen], fun n => by simp [Chain, chainLen]⟩
  | (r, L) :: rest => by
    obtain ⟨c', -, -, hc'⟩ := multi_stage_shadow_chain d rest
    obtain ⟨u, v, huv⟩ : IsCoprime ((3 : ℤ) ^ oddCount d L r) (2 ^ chainLen rest) :=
      (isCoprime_two_pow_three_pow _ _).symm
    have key : ∀ n : ℤ, Chain d ((r, L) :: rest) n ↔
        (2 : ℤ) ^ (L + chainLen rest) ∣ n - (r + 2 ^ L * (u * (c' - (Tz d)^[L] r))) := by
      intro n
      simp only [Chain]
      rw [hc']
      constructor
      · rintro ⟨⟨m, hm⟩, q, hq⟩
        have hn : n = r + 2 ^ L * m := by linarith
        rw [hn, shadow_tracking_exact] at hq
        have h1 : (2 : ℤ) ^ chainLen rest ∣
            3 ^ oddCount d L r * (m - u * (c' - (Tz d)^[L] r)) :=
          ⟨q + v * (c' - (Tz d)^[L] r), by
            linear_combination hq - (c' - (Tz d)^[L] r) * huv⟩
        obtain ⟨q', hq'⟩ := (isCoprime_two_pow_three_pow _ _).dvd_of_dvd_mul_left h1
        exact ⟨q', by rw [hn, pow_add]; linear_combination (2 : ℤ) ^ L * hq'⟩
      · rintro ⟨q, hq⟩
        have hn : n = r + 2 ^ L * (u * (c' - (Tz d)^[L] r) + 2 ^ chainLen rest * q) := by
          rw [pow_add] at hq
          linear_combination hq
        refine ⟨⟨u * (c' - (Tz d)^[L] r) + 2 ^ chainLen rest * q, by rw [hn]; ring⟩, ?_⟩
        rw [hn, shadow_tracking_exact]
        exact ⟨-(v * (c' - (Tz d)^[L] r)) + 3 ^ oddCount d L r * q, by
          linear_combination (c' - (Tz d)^[L] r) * huv⟩
    have hM : (0 : ℤ) < 2 ^ (L + chainLen rest) := by positivity
    refine ⟨(r + 2 ^ L * (u * (c' - (Tz d)^[L] r))) % 2 ^ (L + chainLen rest),
      Int.emod_nonneg _ hM.ne', Int.emod_lt_of_pos _ hM, fun n => ?_⟩
    rw [key n]
    have e : n - (r + 2 ^ L * (u * (c' - (Tz d)^[L] r))) % 2 ^ (L + chainLen rest)
        = (n - (r + 2 ^ L * (u * (c' - (Tz d)^[L] r)))) + 2 ^ (L + chainLen rest) *
          ((r + 2 ^ L * (u * (c' - (Tz d)^[L] r))) / 2 ^ (L + chainLen rest)) := by
      have := Int.emod_add_mul_ediv (r + 2 ^ L * (u * (c' - (Tz d)^[L] r)))
        (2 ^ (L + chainLen rest))
      linarith
    show _ ↔ (2 : ℤ) ^ (L + chainLen rest) ∣ _
    rw [e]
    exact (dvd_add_left (dvd_mul_right _ _)).symm

/-- Chain realizers exist above any floor (e.g. Bařina's `2^71`). -/
theorem chain_realizer_ge (d : ℤ) (stages : List (ℤ × ℕ)) (N : ℤ) :
    ∃ n : ℤ, N ≤ n ∧ 0 < n ∧ Chain d stages n := by
  obtain ⟨c, hc0, -, hc⟩ := multi_stage_shadow_chain d stages
  have h2 : (1 : ℤ) ≤ 2 ^ chainLen stages := one_le_pow₀ (by norm_num)
  have hN : (0 : ℤ) ≤ |N| + 1 := by positivity
  have hle : |N| + 1 ≤ 2 ^ chainLen stages * (|N| + 1) := le_mul_of_one_le_left hN h2
  have habs := le_abs_self N
  refine ⟨c + 2 ^ chainLen stages * (|N| + 1), by linarith, by linarith [abs_nonneg N],
    (hc _).mpr ⟨|N| + 1, by ring⟩⟩

/-- Any two realizers of a chain agree modulo `2^(L₁+…+L_J)`. -/
theorem chain_realizers_congruent (d : ℤ) (stages : List (ℤ × ℕ)) (n n' : ℤ)
    (h : Chain d stages n) (h' : Chain d stages n') : (2 : ℤ) ^ chainLen stages ∣ n - n' := by
  obtain ⟨c, -, -, hc⟩ := multi_stage_shadow_chain d stages
  have h1 := (hc n).mp h
  have h2 := (hc n').mp h'
  have := dvd_sub h1 h2
  rwa [show n - c - (n' - c) = n - n' by ring] at this

/-- Realizers of a chain have exactly the designed odd count. -/
theorem chain_oddCount (d : ℤ) : ∀ (stages : List (ℤ × ℕ)) (n : ℤ), Chain d stages n →
    oddCount d (chainLen stages) n = chainOdd d stages
  | [], _, _ => rfl
  | (r, L) :: rest, n, h => by
    obtain ⟨h1, hrest⟩ := h
    simp only [chainLen, chainOdd]
    rw [oddCount_add, chain_oddCount d rest _ hrest, (shadow_of_dvd d L n r h1).2]

/-- **Exact chain growth.**  If `c` realises the chain, every realizer is `c + 2^B m` and its
post-chain state is `T^B c + 3^K m` with `K` the designed odd count. -/
theorem chain_growth_exact (d : ℤ) (stages : List (ℤ × ℕ)) (c : ℤ) (h : Chain d stages c)
    (m : ℤ) :
    (Tz d)^[chainLen stages] (c + 2 ^ chainLen stages * m)
      = (Tz d)^[chainLen stages] c + 3 ^ chainOdd d stages * m := by
  rw [shadow_tracking_exact, chain_oddCount d stages c h]

theorem chainLen_append : ∀ s₁ s₂ : List (ℤ × ℕ),
    chainLen (s₁ ++ s₂) = chainLen s₁ + chainLen s₂
  | [], s₂ => by simp [chainLen]
  | s :: rest, s₂ => by
    simp only [List.cons_append, chainLen]
    rw [chainLen_append rest s₂]
    omega

theorem chainOdd_append (d : ℤ) : ∀ s₁ s₂ : List (ℤ × ℕ),
    chainOdd d (s₁ ++ s₂) = chainOdd d s₁ + chainOdd d s₂
  | [], s₂ => by simp [chainOdd]
  | s :: rest, s₂ => by
    simp only [List.cons_append, chainOdd]
    rw [chainOdd_append d rest s₂]
    omega

theorem chain_append (d : ℤ) : ∀ (s₁ s₂ : List (ℤ × ℕ)) (n : ℤ),
    Chain d (s₁ ++ s₂) n ↔ Chain d s₁ n ∧ Chain d s₂ ((Tz d)^[chainLen s₁] n)
  | [], s₂, n => by simp [Chain, chainLen]
  | s :: rest, s₂, n => by
    simp only [List.cons_append, Chain, chainLen]
    rw [chain_append d rest s₂, Nat.add_comm s.2, Function.iterate_add_apply, and_assoc]

/-- **The post-horizon residue is completely free.**  After *any* designed chain, the state at
the horizon can be steered into *any* residue class `a (mod 2^N)` — in particular onto the next
shadow, or equally onto `N` consecutive halvings (`a = 0`).  The designed prefix puts no
constraint whatsoever on the continuation. -/
theorem chain_free_continuation (d : ℤ) (stages : List (ℤ × ℕ)) (a : ℤ) (N : ℕ) (M : ℤ) :
    ∃ n : ℤ, M ≤ n ∧ 0 < n ∧ Chain d stages n ∧
      (2 : ℤ) ^ N ∣ (Tz d)^[chainLen stages] n - a := by
  obtain ⟨n, hn, hpos, hc⟩ := chain_realizer_ge d (stages ++ [(a, N)]) M
  rw [chain_append] at hc
  exact ⟨n, hn, hpos, hc.1, hc.2.1⟩

set_option maxRecDepth 8192 in
/-- **A kernel-checked three-stage chain above `2^71`.**  The `72`-bit integer
`3869690771112164589567` shadows `-1` for `24` steps, then `-5` for `24` steps, then `-17` for
`24` steps, and sits at `428851405954143895524499097` (more than `2^16` times the start) when
the last shadow ends. -/
theorem worked_three_stage_chain :
    Chain 1 [(-1, 24), (-5, 24), (-17, 24)] 3869690771112164589567 ∧
      (2 : ℤ) ^ 71 ≤ 3869690771112164589567 ∧
      (Tz 1)^[72] 3869690771112164589567 = 428851405954143895524499097 ∧
      (2 : ℤ) ^ 16 * 3869690771112164589567 ≤ 428851405954143895524499097 := by
  refine ⟨⟨by decide, by decide, by decide, trivial⟩, by norm_num, by decide, by norm_num⟩

/-! ### Bit cost versus growth gain -/

/-- Gain of a `3n+1` chain is at most `(3/2)^K` on the shifted variable. -/
theorem chain_gain_upper (stages : List (ℤ × ℕ)) (n : ℤ) (hn : 0 ≤ n) (h : Chain 1 stages n) :
    2 ^ chainOdd 1 stages * ((Tz 1)^[chainLen stages] n + 1)
      ≤ 3 ^ chainOdd 1 stages * (n + 1) := by
  rw [← chain_oddCount 1 stages n h]
  exact growth_upper _ n hn

/-- Gain of a `3n+1` chain is at least `3^K / 2^B`. -/
theorem chain_gain_lower (stages : List (ℤ × ℕ)) (n : ℤ) (hn : 0 ≤ n) (h : Chain 1 stages n) :
    3 ^ chainOdd 1 stages * n ≤ 2 ^ chainLen stages * (Tz 1)^[chainLen stages] n := by
  rw [← chain_oddCount 1 stages n h]
  exact growth_lower _ n hn

/-- **Per-stage bit bill.**  In a `3n+1` chain started at `n ≥ 0`, a stage of length `L`
shadowing a negative target `r` that comes after `K` odd steps satisfies
`2^(L + K) ≤ 3^K (n - r)`, i.e. `L ≤ log₂(n + |r|) + K log₂(3/2)`: a stage can only be as long
as the current state has bits, and the current state has at most the initial bits plus
`log₂(3/2)` per odd step already taken. -/
theorem chain_stage_cost (pre post : List (ℤ × ℕ)) (r : ℤ) (L : ℕ) (n : ℤ) (hn : 0 ≤ n)
    (hr : r < 0) (h : Chain 1 (pre ++ (r, L) :: post) n) :
    (2 : ℤ) ^ (L + chainOdd 1 pre) ≤ 3 ^ chainOdd 1 pre * (n - r) := by
  rw [chain_append] at h
  obtain ⟨hpre, hdvd, -⟩ := h
  have hx := iterate_nonneg (chainLen pre) hn
  have hup := chain_gain_upper pre n hn hpre
  have hle : (2 : ℤ) ^ L ≤ (Tz 1)^[chainLen pre] n - r := Int.le_of_dvd (by linarith) hdvd
  have h23 : (2 : ℤ) ^ chainOdd 1 pre ≤ 3 ^ chainOdd 1 pre :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h2 : (0 : ℤ) ≤ 2 ^ chainOdd 1 pre := by positivity
  have hr' : (0 : ℤ) ≤ -r - 1 := by linarith
  calc (2 : ℤ) ^ (L + chainOdd 1 pre) = 2 ^ L * 2 ^ chainOdd 1 pre := pow_add _ _ _
    _ ≤ ((Tz 1)^[chainLen pre] n - r) * 2 ^ chainOdd 1 pre := mul_le_mul_of_nonneg_right hle h2
    _ = 2 ^ chainOdd 1 pre * ((Tz 1)^[chainLen pre] n + 1) + 2 ^ chainOdd 1 pre * (-r - 1) := by
        ring
    _ ≤ 3 ^ chainOdd 1 pre * (n + 1) + 3 ^ chainOdd 1 pre * (-r - 1) :=
        add_le_add hup (mul_le_mul_of_nonneg_right h23 hr')
    _ = 3 ^ chainOdd 1 pre * (n - r) := by ring

theorem chainOdd_le (d : ℤ) : ∀ stages : List (ℤ × ℕ), chainOdd d stages ≤ chainLen stages
  | [] => le_rfl
  | s :: rest => by
    have h1 := oddCount_le d s.2 s.1
    have h2 := chainOdd_le d rest
    simp only [chainOdd, chainLen]
    omega

/-- **Chaining never beats one Mersenne shadow.**  A `3n+1` chain whose designed gain is the
maximal `3^B / 2^B` is realised only by `n ≡ -1 (mod 2^B)`: it *is* the single `-1` shadow. -/
theorem chain_all_odd_is_mersenne (stages : List (ℤ × ℕ)) (n : ℤ) (h : Chain 1 stages n)
    (hK : chainOdd 1 stages = chainLen stages) : (2 : ℤ) ^ chainLen stages ∣ n + 1 := by
  rw [← all_odd_iff_mersenne, chain_oddCount 1 stages n h, hK]

/-! ## 5. Pillar 3: the deterministic shadow-horizon wall -/

/-- `n` follows the parity word `w` (`true` = odd step) under `Tz d`. -/
def Follows (d : ℤ) : List Bool → ℤ → Prop
  | [], _ => True
  | b :: w, n => par n = (if b then 1 else 0) ∧ Follows d w (Tz d n)

/-- A parity word as a chain of length-one stages. -/
def wordStages : List Bool → List (ℤ × ℕ)
  | [] => []
  | b :: w => ((if b then 1 else 0), 1) :: wordStages w

theorem chainLen_wordStages : ∀ w : List Bool, chainLen (wordStages w) = w.length
  | [] => rfl
  | b :: w => by
    simp only [wordStages, chainLen, List.length_cons]
    rw [chainLen_wordStages w]
    omega

theorem chainOdd_wordStages (d : ℤ) : ∀ w : List Bool, chainOdd d (wordStages w) = w.count true
  | [] => rfl
  | b :: w => by
    simp only [wordStages, chainOdd]
    rw [chainOdd_wordStages d w]
    cases b
    · simp [oddCount, par]
    · simp [oddCount, par]
      omega

theorem follows_iff_chain (d : ℤ) : ∀ (w : List Bool) (n : ℤ),
    Follows d w n ↔ Chain d (wordStages w) n
  | [], _ => Iff.rfl
  | b :: w, n => by
    simp only [Follows, wordStages, Chain, Function.iterate_succ_apply, Function.iterate_zero,
      id_eq, pow_one]
    rw [follows_iff_chain d w]
    have : par n = (if b then 1 else 0) ↔ (2 : ℤ) ∣ n - (if b then 1 else 0) := by
      cases b <;> simp only [par] <;> split_ifs <;> simp <;> omega
    rw [this]

/-- **Deterministic shadow-horizon theorem.**  For *any* offset `d` and *any* target itinerary
`w` of length `L` with `K` odd steps, the integers following `w` are exactly one residue class
`c + 2^L ℤ` with `0 ≤ c < 2^L`, and on that class the horizon state is the affine function
`T^L (c + 2^L m) = T^L c + 3^K m` of the free high part `m`.  Prescribing `L` steps costs
exactly `L` bits and leaves everything above bit `L` untouched. -/
theorem shadow_horizon_theorem (d : ℤ) (w : List Bool) :
    ∃ c : ℤ, 0 ≤ c ∧ c < 2 ^ w.length ∧
      (∀ n : ℤ, Follows d w n ↔ (2 : ℤ) ^ w.length ∣ n - c) ∧
      ∀ m : ℤ, (Tz d)^[w.length] (c + 2 ^ w.length * m)
        = (Tz d)^[w.length] c + 3 ^ w.count true * m := by
  obtain ⟨c, h0, hlt, hc⟩ := multi_stage_shadow_chain d (wordStages w)
  rw [chainLen_wordStages] at hlt hc
  refine ⟨c, h0, hlt, fun n => by rw [follows_iff_chain, hc], fun m => ?_⟩
  have hcc : Chain d (wordStages w) c := (hc c).mpr (by simp)
  have := chain_growth_exact d (wordStages w) c hcc m
  rwa [chainLen_wordStages, chainOdd_wordStages] at this

/-- **Terras bijection.**  Each word of length `L` is followed by exactly one integer in
`[0, 2^L)`. -/
theorem terras_bijection (d : ℤ) (w : List Bool) :
    ∃! c : ℤ, 0 ≤ c ∧ c < 2 ^ w.length ∧ Follows d w c := by
  obtain ⟨c, h0, hlt, hc, -⟩ := shadow_horizon_theorem d w
  refine ⟨c, ⟨h0, hlt, (hc c).mpr (by simp)⟩, ?_⟩
  rintro c' ⟨h0', hlt', hf'⟩
  have hdvd := (hc c').mp hf'
  by_contra hne
  have hpos : 0 < |c' - c| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hle := Int.le_of_dvd hpos ((dvd_abs _ _).mpr hdvd)
  have : |c' - c| < 2 ^ w.length := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith

/-- **Least positive realizer and the exact gain window** for `3n+1`.  Every word `w` of
length `L` with `K` odd steps has a least positive realizer `1 ≤ n₀ ≤ 2^L`; every positive
realizer is `≡ n₀ (mod 2^L)`, and its horizon state is squeezed by
`3^K n ≤ 2^L n_L` and `2^K (n_L + 1) ≤ 3^K (n + 1)`. -/
theorem word_least_positive_realizer (w : List Bool) :
    ∃ n₀ : ℤ, 1 ≤ n₀ ∧ n₀ ≤ 2 ^ w.length ∧ Follows 1 w n₀ ∧
      ∀ n : ℤ, 0 < n → Follows 1 w n →
        n₀ ≤ n ∧ (2 : ℤ) ^ w.length ∣ n - n₀ ∧
        3 ^ w.count true * n ≤ 2 ^ w.length * (Tz 1)^[w.length] n ∧
        2 ^ w.count true * ((Tz 1)^[w.length] n + 1) ≤ 3 ^ w.count true * (n + 1) := by
  obtain ⟨c, h0, hlt, hc, -⟩ := shadow_horizon_theorem 1 w
  have hgain : ∀ n : ℤ, 0 < n → Follows 1 w n →
      3 ^ w.count true * n ≤ 2 ^ w.length * (Tz 1)^[w.length] n ∧
      2 ^ w.count true * ((Tz 1)^[w.length] n + 1) ≤ 3 ^ w.count true * (n + 1) := by
    intro n hn hf
    have hch := (follows_iff_chain 1 w n).mp hf
    have h1 := chain_gain_lower _ n hn.le hch
    have h2 := chain_gain_upper _ n hn.le hch
    rw [chainLen_wordStages, chainOdd_wordStages] at h1 h2
    exact ⟨h1, h2⟩
  rcases eq_or_lt_of_le h0 with hc0 | hcpos
  · refine ⟨2 ^ w.length, one_le_pow₀ (by norm_num), le_rfl,
      (hc _).mpr ⟨1, by rw [← hc0]; ring⟩, fun n hn hf => ?_⟩
    have hd := (hc n).mp hf
    rw [← hc0, sub_zero] at hd
    exact ⟨Int.le_of_dvd hn hd, by simpa using (dvd_sub_self_right.mpr hd),
      hgain n hn hf⟩
  · refine ⟨c, by omega, hlt.le, (hc c).mpr (by simp), fun n hn hf => ?_⟩
    have hd := (hc n).mp hf
    refine ⟨le_of_not_gt fun hlt' => ?_, hd, hgain n hn hf⟩
    have hpos : 0 < c - n := by linarith
    have hle := Int.le_of_dvd hpos ((dvd_sub_comm).mp hd)
    linarith

/-- **Single-shadow horizon.**  Two distinct integers can share a parity word for at most
`log₂ |n - r|` steps. -/
theorem shadow_horizon (d : ℤ) (L : ℕ) (n r : ℤ) (hne : n ≠ r)
    (h : ∀ j, j < L → par ((Tz d)^[j] n) = par ((Tz d)^[j] r)) : (2 : ℤ) ^ L ≤ |n - r| :=
  Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne))
    ((dvd_abs _ _).mpr (shadow_rigidity d L n r h))

/-- **Negative-cycle shadow horizon.**  A positive `n` shadows a nonpositive `r` (e.g. `-1`,
`-5`, `-17` or any point of their cycles) for at most `log₂(n + |r|)` steps. -/
theorem negative_shadow_horizon (d : ℤ) (L : ℕ) (n r : ℤ) (hn : 0 < n) (hr : r ≤ 0)
    (h : ∀ j, j < L → par ((Tz d)^[j] n) = par ((Tz d)^[j] r)) : (2 : ℤ) ^ L ≤ n - r := by
  have := shadow_horizon d L n r (by omega) h
  rwa [abs_of_pos (by linarith)] at this

/-- **Every shadow breaks, and early.**  Distinct integers `n ≠ r` have different parity at
some step `t` with `2^t ≤ |n - r|`. -/
theorem shadow_must_break (d : ℤ) (n r : ℤ) (hne : n ≠ r) :
    ∃ t : ℕ, (2 : ℤ) ^ t ≤ |n - r| ∧ par ((Tz d)^[t] n) ≠ par ((Tz d)^[t] r) := by
  by_contra hex
  have hcon : ∀ t : ℕ, (2 : ℤ) ^ t ≤ |n - r| →
      par ((Tz d)^[t] n) = par ((Tz d)^[t] r) :=
    fun t ht => by_contra fun hpar => hex ⟨t, ht, hpar⟩
  have hall : ∀ L : ℕ, (2 : ℤ) ^ L ≤ |n - r| := by
    intro L
    induction L with
    | zero => simpa using Int.one_le_abs (sub_ne_zero.mpr hne)
    | succ L ih =>
      refine shadow_horizon d (L + 1) n r hne (fun j hj => hcon j (le_trans ?_ ih))
      exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 := hall (n - r).natAbs
  have h2 : (n - r).natAbs < 2 ^ (n - r).natAbs := Nat.lt_two_pow_self
  have h3 : |n - r| = ((n - r).natAbs : ℤ) := Int.abs_eq_natAbs _
  rw [h3] at h1
  have h4 : ((n - r).natAbs : ℤ) < 2 ^ (n - r).natAbs := by exact_mod_cast h2
  linarith

/-- **An infinite itinerary has at most one integer realizer.**  Forcing an eternal designed
itinerary pins *every* bit: the only candidate is the `2`-adic limit of the CRT lifts. -/
theorem eternal_itinerary_unique (d : ℤ) (n r : ℤ)
    (h : ∀ j : ℕ, par ((Tz d)^[j] n) = par ((Tz d)^[j] r)) : n = r := by
  by_contra hne
  obtain ⟨t, -, ht⟩ := shadow_must_break d n r hne
  exact ht (h t)

/-- **No positive integer shadows a negative cycle forever.** -/
theorem no_eternal_negative_shadow (d : ℤ) (n r : ℤ) (hn : 0 < n) (hr : r ≤ 0) :
    ∃ t : ℕ, (2 : ℤ) ^ t ≤ n - r ∧ par ((Tz d)^[t] n) ≠ par ((Tz d)^[t] r) := by
  obtain ⟨t, ht, hpar⟩ := shadow_must_break d n r (by omega)
  rw [abs_of_pos (by linarith)] at ht
  exact ⟨t, ht, hpar⟩

/-- **Realizer stabilisation.**  If a nonnegative integer `n` lies in the classes
`c j (mod 2^(B j))` of a nested family of designed prefixes (canonical representatives
`0 ≤ c j < 2^(B j)`), then `c j = n` as soon as `2^(B j) > n`.  An unbounded sequence of
canonical CRT representatives therefore has **no** integer realizer. -/
theorem realizer_stabilizes (c : ℕ → ℤ) (B : ℕ → ℕ) (n : ℤ) (hn : 0 ≤ n)
    (hc : ∀ j, 0 ≤ c j ∧ c j < 2 ^ B j) (h : ∀ j, (2 : ℤ) ^ B j ∣ n - c j) (j : ℕ)
    (hj : n < 2 ^ B j) : c j = n := by
  by_contra hne
  have hpos : 0 < |n - c j| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hle := Int.le_of_dvd hpos ((dvd_abs _ _).mpr (h j))
  have : |n - c j| < 2 ^ B j := abs_lt.mpr ⟨by linarith [(hc j).2], by linarith [(hc j).1]⟩
  linarith

/-! ## 6. Transport to `T1` on `ℕ` and to the frozen `Collatz.iter` -/

theorem T1_cast (t n : ℕ) : ((T1^[t] n : ℕ) : ℤ) = (Tz 1)^[t] (n : ℤ) :=
  (Tz_iterate_natCast n t).symm

/-- `-1` shadow on naturals: `T1^L (2^L m - 1) = 3^L m - 1`. -/
theorem mersenne_shadow_nat (L m : ℕ) (hm : 0 < m) :
    T1^[L] (2 ^ L * m - 1) = 3 ^ L * m - 1 := by
  have h1 : 1 ≤ 2 ^ L * m := Nat.mul_pos (by positivity) hm
  have h3 : 1 ≤ 3 ^ L * m := Nat.mul_pos (by positivity) hm
  have e : ((2 ^ L * m - 1 : ℕ) : ℤ) = 2 ^ L * (m : ℤ) - 1 := by
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have key : ((T1^[L] (2 ^ L * m - 1) : ℕ) : ℤ) = ((3 ^ L * m - 1 : ℕ) : ℤ) := by
    rw [T1_cast, e, shadow_growth_at_escape, Nat.cast_sub h3]
    push_cast
    ring
  exact_mod_cast key

/-- The frozen map reaches `3^L m - 1` from `2^L m - 1`. -/
theorem mersenne_shadow_iter (L m : ℕ) (hm : 0 < m) :
    ∃ k, L ≤ k ∧ Collatz.iter k (2 ^ L * m - 1) = 3 ^ L * m - 1 := by
  obtain ⟨k, hk, h⟩ := T1_iterate_eq_iter L (2 ^ L * m - 1)
  exact ⟨k, hk, by rw [← h, mersenne_shadow_nat L m hm]⟩

/-- **Mersenne dominance.**  Among all starts below `2^B` and all times `t ≤ B`, the Mersenne
core `2^B - 1` is pointwise extremal: no `B`-bit design (chained or not) is ever higher within
its own designed horizon. -/
theorem mersenne_dominates (B t : ℕ) (ht : t ≤ B) (n : ℕ) (hn : n < 2 ^ B) :
    T1^[t] n ≤ T1^[t] (2 ^ B - 1) := by
  have hB1 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  have hcap := designed_horizon_cap B t ht (n : ℤ) (by positivity) (by exact_mod_cast hn)
  have hm := shadow_tracking_partial 1 B t ht (-1) 1
  rw [oddCount_neg_one, Function.iterate_fixed neg_one_fixed] at hm
  have e : ((2 ^ B - 1 : ℕ) : ℤ) = -1 + 2 ^ B * 1 := by
    rw [Nat.cast_sub hB1]
    push_cast
    ring
  have key : ((T1^[t] n : ℕ) : ℤ) ≤ ((T1^[t] (2 ^ B - 1) : ℕ) : ℤ) := by
    rw [T1_cast, T1_cast, e, hm]
    linarith
  exact_mod_cast key

theorem bernoulli_three_halves : ∀ L : ℕ, (L + 2) * 2 ^ L ≤ 2 * 3 ^ L
  | 0 => by norm_num
  | L + 1 => by
    have ih := bernoulli_three_halves L
    have h2 : 0 < 2 ^ L := by positivity
    rw [pow_succ, pow_succ]
    nlinarith

/-- **Arbitrarily large finite excursions of the frozen map**, above any floor `M`
(take `M = 2^71`): for every factor `G` some `n ≥ M` reaches a value `≥ G n`. -/
theorem shadow_excursions_unbounded (G M : ℕ) :
    ∃ n : ℕ, M ≤ n ∧ 0 < n ∧ ∃ k, G * n ≤ Collatz.iter k n := by
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = 2 * G + M + 1 := ⟨_, rfl⟩
  have hlt : L < 2 ^ L := Nat.lt_two_pow_self
  have hb := bernoulli_three_halves L
  have h2 : 0 < 2 ^ L := by positivity
  obtain ⟨k, -, hk⟩ := mersenne_shadow_iter L 1 Nat.one_pos
  rw [Nat.mul_one, Nat.mul_one] at hk
  refine ⟨2 ^ L - 1, by omega, by omega, k, ?_⟩
  rw [hk]
  have h5 : (2 * G + 2) * 2 ^ L ≤ (L + 2) * 2 ^ L := Nat.mul_le_mul_right _ (by omega)
  have h6 : (G + 1) * 2 ^ L ≤ 3 ^ L := by nlinarith
  have h7 : G * (2 ^ L - 1) ≤ G * 2 ^ L := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h8 : (G + 1) * 2 ^ L = G * 2 ^ L + 2 ^ L := by ring
  omega

/-- The Bařina-floor Mersenne core: from `2^71 - 1` the frozen map reaches `3^71 - 1`, more
than `2^41` times the start. -/
theorem mersenne_71_excursion :
    ∃ k, Collatz.iter k (2 ^ 71 - 1) = 3 ^ 71 - 1 ∧ 2 ^ 41 * (2 ^ 71 - 1) ≤ 3 ^ 71 - 1 := by
  obtain ⟨k, -, hk⟩ := mersenne_shadow_iter 71 1 Nat.one_pos
  rw [Nat.mul_one, Nat.mul_one] at hk
  exact ⟨k, hk, by norm_num⟩

set_option exponentiation.threshold 2048 in
/-- The `1024`-bit Mersenne core: from `2^1024 - 1` the frozen map reaches `3^1024 - 1`, more
than `2^599` times the start. -/
theorem mersenne_1024_excursion :
    ∃ k, Collatz.iter k (2 ^ 1024 - 1) = 3 ^ 1024 - 1 ∧
      2 ^ 599 * (2 ^ 1024 - 1) ≤ 3 ^ 1024 - 1 := by
  obtain ⟨k, -, hk⟩ := mersenne_shadow_iter 1024 1 Nat.one_pos
  rw [Nat.mul_one, Nat.mul_one] at hk
  exact ⟨k, hk, by norm_num⟩

/-! ### Coalescence of Mersenne cores -/

theorem three_pow_odd (j : ℕ) : ∃ k : ℤ, (3 : ℤ) ^ (2 * j + 1) = 4 * k + 3 := by
  induction j with
  | zero => exact ⟨0, by norm_num⟩
  | succ j ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨9 * k + 6, by
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, pow_add, hk]
      ring⟩

/-- **Mersenne cores are not independent trials.**  For odd `L` the orbits of `2^L - 1` and
`2^(L+1) - 1` coalesce two steps after their escapes, at the common state `(3^(L+1) - 1) / 4`:
`T^(L+2) (2^L - 1) = T^(L+3) (2^(L+1) - 1)`. -/
theorem mersenne_odd_merge (L : ℕ) (hL : L % 2 = 1) :
    (Tz 1)^[L + 2] (2 ^ L - 1) = (Tz 1)^[L + 3] (2 ^ (L + 1) - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, L = 2 * j + 1 := ⟨L / 2, by omega⟩
  obtain ⟨k, hk⟩ := three_pow_odd j
  have hA := shadow_growth_at_escape (2 * j + 1) 1
  have hB := shadow_growth_at_escape (2 * j + 1 + 1) 1
  rw [mul_one, mul_one] at hA hB
  have hB' : (3 : ℤ) ^ (2 * j + 1 + 1) - 1 = 12 * k + 8 := by
    rw [pow_succ, hk]
    ring
  have t1 : Tz 1 (4 * k + 3 - 1) = 2 * k + 1 := by
    unfold Tz
    split_ifs <;> omega
  have t2 : Tz 1 (2 * k + 1) = 3 * k + 2 := by
    unfold Tz
    split_ifs <;> omega
  have t3 : Tz 1 (12 * k + 8) = 6 * k + 4 := by
    unfold Tz
    split_ifs <;> omega
  have t4 : Tz 1 (6 * k + 4) = 3 * k + 2 := by
    unfold Tz
    split_ifs <;> omega
  have two : ∀ (n : ℕ) (x : ℤ), (Tz 1)^[n + 2] x = Tz 1 (Tz 1 ((Tz 1)^[n] x)) := fun n x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  rw [show 2 * j + 1 + 3 = (2 * j + 1 + 1) + 2 by ring, two, two, hA, hB, hk, hB', t1, t2, t3,
    t4]

/-- The same coalescence for `T1` on naturals. -/
theorem mersenne_odd_merge_nat (L : ℕ) (hL : L % 2 = 1) :
    T1^[L + 2] (2 ^ L - 1) = T1^[L + 3] (2 ^ (L + 1) - 1) := by
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow
  have key : ((T1^[L + 2] (2 ^ L - 1) : ℕ) : ℤ) = ((T1^[L + 3] (2 ^ (L + 1) - 1) : ℕ) : ℤ) := by
    rw [T1_cast, T1_cast, Nat.cast_sub h1, Nat.cast_sub h2]
    push_cast
    exact mersenne_odd_merge L hL
  exact_mod_cast key

/-! ### Shadows that provably collapse -/

/-- Lifting the exponent: `3^(j+1) ∣ 2^(3^j) + 1`. -/
theorem three_pow_dvd_two_pow_add_one : ∀ j : ℕ, (3 : ℤ) ^ (j + 1) ∣ 2 ^ 3 ^ j + 1
  | 0 => by norm_num
  | j + 1 => by
    obtain ⟨q, hq⟩ := three_pow_dvd_two_pow_add_one j
    have hx : (2 : ℤ) ^ 3 ^ j = 3 ^ (j + 1) * q - 1 := by linarith
    refine ⟨q * (3 ^ j * 3 ^ (j + 1) * q ^ 2 - 3 ^ (j + 1) * q + 1), ?_⟩
    rw [pow_succ 3 j, pow_mul, hx]
    ring

theorem T1_two_pow : ∀ N : ℕ, T1^[N] (2 ^ N) = 1
  | 0 => rfl
  | N + 1 => by
    have h : T1 (2 ^ (N + 1)) = 2 ^ N := by
      unfold T1
      rw [pow_succ]
      split_ifs <;> omega
    rw [Function.iterate_succ_apply, h, T1_two_pow N]

/-- **Shadow, then collapse.**  For every `L` there is a positive start that shadows `-1` for
`L + 1` steps (gaining the full factor `(3/2)^(L+1)` on `n + 1`), lands *exactly* on the power
of two `2^(3^L)`, and therefore reaches `1` under the frozen map.  Deterministic shadow growth
of any length is compatible with convergence: the free high bits decide. -/
theorem shadow_then_collapse (L : ℕ) :
    ∃ n : ℕ, 0 < n ∧ 2 ^ (L + 1) ∣ n + 1 ∧ T1^[L + 1] n = 2 ^ 3 ^ L ∧
      ∃ k, Collatz.iter k n = 1 := by
  obtain ⟨m, hm⟩ : (3 : ℕ) ^ (L + 1) ∣ 2 ^ 3 ^ L + 1 := by
    have := three_pow_dvd_two_pow_add_one L
    exact_mod_cast this
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · simp [h0] at hm
    · exact h0
  have h1 : 1 ≤ 2 ^ (L + 1) * m := Nat.mul_pos (by positivity) hmpos
  have h2 : 2 ≤ 2 ^ (L + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2m : 2 ≤ 2 ^ (L + 1) * m := le_trans h2 (Nat.le_mul_of_pos_right _ hmpos)
  have hT : T1^[L + 1] (2 ^ (L + 1) * m - 1) = 2 ^ 3 ^ L := by
    rw [mersenne_shadow_nat (L + 1) m hmpos, ← hm, Nat.add_sub_cancel]
  refine ⟨2 ^ (L + 1) * m - 1, Nat.sub_pos_of_lt h2m, ⟨m, Nat.sub_add_cancel h1⟩, hT, ?_⟩
  obtain ⟨k, -, hk⟩ := T1_iterate_eq_iter (3 ^ L + (L + 1)) (2 ^ (L + 1) * m - 1)
  rw [Function.iterate_add_apply, hT, T1_two_pow] at hk
  exact ⟨k, hk.symm⟩

end Collatz.Wave12F

/-! ## Axiom audit -/

#print axioms Collatz.Wave12F.par_le_one
#print axioms Collatz.Wave12F.par_add_two_mul
#print axioms Collatz.Wave12F.par_eq_iff
#print axioms Collatz.Wave12F.Tz_add_two_mul
#print axioms Collatz.Wave12F.oddCount_le
#print axioms Collatz.Wave12F.oddCount_add
#print axioms Collatz.Wave12F.shadow_tracking_exact
#print axioms Collatz.Wave12F.oddCount_shadow
#print axioms Collatz.Wave12F.shadow_tracking_partial
#print axioms Collatz.Wave12F.oddCount_shadow_partial
#print axioms Collatz.Wave12F.shadow_parity
#print axioms Collatz.Wave12F.isCoprime_two_pow_three_pow
#print axioms Collatz.Wave12F.shadow_rigidity
#print axioms Collatz.Wave12F.shadow_iff
#print axioms Collatz.Wave12F.shadow_of_dvd
#print axioms Collatz.Wave12F.shadow_escape_exact
#print axioms Collatz.Wave12F.iterate_period_mul
#print axioms Collatz.Wave12F.oddCount_period_mul
#print axioms Collatz.Wave12F.periodic_shadow_growth
#print axioms Collatz.Wave12F.neg_one_fixed
#print axioms Collatz.Wave12F.neg_five_periodic
#print axioms Collatz.Wave12F.neg_seventeen_periodic
#print axioms Collatz.Wave12F.oddCount_neg_one
#print axioms Collatz.Wave12F.oddCount_neg_five
#print axioms Collatz.Wave12F.oddCount_neg_seventeen
#print axioms Collatz.Wave12F.shadow_growth_at_escape
#print axioms Collatz.Wave12F.neg_five_shadow_growth
#print axioms Collatz.Wave12F.neg_seventeen_shadow_growth
#print axioms Collatz.Wave12F.mersenne_escape_even
#print axioms Collatz.Wave12F.Tz_mul
#print axioms Collatz.Wave12F.Tz_iterate_mul
#print axioms Collatz.Wave12F.rational_shadow_tracking
#print axioms Collatz.Wave12F.nineteen_periodic
#print axioms Collatz.Wave12F.oddCount_nineteen
#print axioms Collatz.Wave12F.nineteen_fifths_shadow
#print axioms Collatz.Wave12F.Tz_one_nonneg
#print axioms Collatz.Wave12F.iterate_nonneg
#print axioms Collatz.Wave12F.growth_upper
#print axioms Collatz.Wave12F.growth_lower
#print axioms Collatz.Wave12F.growth_upper_time
#print axioms Collatz.Wave12F.oddCount_eq_iff
#print axioms Collatz.Wave12F.all_odd_iff_mersenne
#print axioms Collatz.Wave12F.designed_horizon_cap
#print axioms Collatz.Wave12F.multi_stage_shadow_chain
#print axioms Collatz.Wave12F.chain_realizer_ge
#print axioms Collatz.Wave12F.chain_realizers_congruent
#print axioms Collatz.Wave12F.chain_oddCount
#print axioms Collatz.Wave12F.chain_growth_exact
#print axioms Collatz.Wave12F.chainLen_append
#print axioms Collatz.Wave12F.chainOdd_append
#print axioms Collatz.Wave12F.chain_append
#print axioms Collatz.Wave12F.chain_free_continuation
#print axioms Collatz.Wave12F.worked_three_stage_chain
#print axioms Collatz.Wave12F.chain_gain_upper
#print axioms Collatz.Wave12F.chain_gain_lower
#print axioms Collatz.Wave12F.chain_stage_cost
#print axioms Collatz.Wave12F.chainOdd_le
#print axioms Collatz.Wave12F.chain_all_odd_is_mersenne
#print axioms Collatz.Wave12F.chainLen_wordStages
#print axioms Collatz.Wave12F.chainOdd_wordStages
#print axioms Collatz.Wave12F.follows_iff_chain
#print axioms Collatz.Wave12F.shadow_horizon_theorem
#print axioms Collatz.Wave12F.terras_bijection
#print axioms Collatz.Wave12F.word_least_positive_realizer
#print axioms Collatz.Wave12F.shadow_horizon
#print axioms Collatz.Wave12F.negative_shadow_horizon
#print axioms Collatz.Wave12F.shadow_must_break
#print axioms Collatz.Wave12F.eternal_itinerary_unique
#print axioms Collatz.Wave12F.no_eternal_negative_shadow
#print axioms Collatz.Wave12F.realizer_stabilizes
#print axioms Collatz.Wave12F.T1_cast
#print axioms Collatz.Wave12F.mersenne_shadow_nat
#print axioms Collatz.Wave12F.mersenne_shadow_iter
#print axioms Collatz.Wave12F.mersenne_dominates
#print axioms Collatz.Wave12F.bernoulli_three_halves
#print axioms Collatz.Wave12F.shadow_excursions_unbounded
#print axioms Collatz.Wave12F.mersenne_71_excursion
#print axioms Collatz.Wave12F.mersenne_1024_excursion
#print axioms Collatz.Wave12F.three_pow_odd
#print axioms Collatz.Wave12F.mersenne_odd_merge
#print axioms Collatz.Wave12F.mersenne_odd_merge_nat
#print axioms Collatz.Wave12F.three_pow_dvd_two_pow_add_one
#print axioms Collatz.Wave12F.T1_two_pow
#print axioms Collatz.Wave12F.shadow_then_collapse
