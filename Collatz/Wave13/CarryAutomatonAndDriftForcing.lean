import Collatz.Wave10.BaseSixCAAndWavefrontForcing
import Collatz.Statement

/-!
# Wave 13F: horizon-to-base-6 carry coupling, two-zone steering, and wavefront exhaustion

Everything is stated for Wave 10C's shortcut maps `Tg p c` (`T = Tg 3 2` is `(3n+1)/2`,
`Tg 3 1` is `(3n-1)/2`, `Tg 5 3` is `(5n+1)/2`) on `ℕ`.

* **Section 1 (the `p`-adic light cone).**  `sharp_cap_general`: `n < A 2^t` implies
  `T^t n < A p^K`.  Hence `padic_lightcone`: `⌊T^t n / p^K⌋ = ⌊n / 2^t⌋` and
  `T^t n mod p^K = T^t (n mod 2^t)`.  Wave 10C's base-6 light cone
  `⌊T^t n / 6^K⌋ = ⌊n / 2^(t+K)⌋` is this identity divided by `2^K`
  (`base6_lightcone_from_ternary`).  `drift_two_sided` and `gain_upper` are the exact growth
  window, `mersenne_cap` and `mersenne_cap_eq` the cap `T^t n < 3^t 2^(N-t)` for `n < 2^N`
  and its unique extremal `2^N - 1`.
* **Section 2 (horizon coupling).**  For `s < 2^B` with `K` odd steps the horizon state of
  `n = 2^B m + s` is `3^K m + T^B s` with `T^B s < 3^K` (`horizon_mixed_radix`,
  `horizon_multiplier_readout`), and in base 6 it is
  `6^K ⌊m / 2^K⌋ + (3^K (m mod 2^K) + T^B s)` with the bracket below `6^K`
  (`horizon_base6_coupling`, `horizon_prefix`, `horizon_injected`, `horizon_digit`).
* **Section 3 (streak law).**  `streak_iff_general`, `streak_value_general` for every odd `p`;
  `all_odd_iff`, `streak_value`, `streak_exact` (the streak is `v₂(H + 1)`),
  `post_horizon_streak_iff`, `post_horizon_streak_exact`, `post_horizon_streak_le`,
  `mersenne_zone_streak`; controls `streak_3n_minus_1`, `streak_5n_plus_1`.
* **Section 4 (budget law).**  `post_horizon_word_class`: for every odd `p`, every shadow
  `s`, every post-horizon parity word of length `j`, the multipliers `m` realising it are
  exactly one class mod `2^j`.  `post_horizon_word_card`, `post_horizon_streak_card`: exactly
  `M` of the `m < 2^j M`.
* **Section 5 (two-zone steering).**  `prefix_parity_blind`, `oddCount_prefix_blind`,
  `prefix_passes_through`, `streak_drains_prefix`, `two_zone_steering` (exactly one steering
  class `r < 2^j`; prefix `P` arbitrary; the streak eats `2j` bits of `P`),
  `budget_conservation`.
* **Section 6 (exhaustion).**  `undrained_iff`, `base6_drain`, `full_exhaustion`,
  `undrained_budget`, `exhaustion_general` with instances `wavefront_exhaustion`
  (`106 t < 65 L`), `wavefront_exhaustion_3n_minus_1`, `wavefront_exhaustion_5n_plus_1`
  (`103 t < 72 L`); `allFives_lifetime`, `allFives_crash`; odd-digit blocks
  (`odd_digit_streak_iff_block`, `odd_digit_block_streak_le`, `second_step_rule`,
  `threes_block_one_step`, `ones_block_two_steps`, `head51_fives`);
  `allFives_prefix_state` (an all-fives prefix on any low zone leads to `q 3^(D+K) - c`,
  `1 ≤ c ≤ 3^K`) and `allOnes_decay` (the all-ones block is a forced descending wavefront);
  the control `control_exhausted_yet_persistent` against `collatz_exhausted_cycle_contracts`.
* **Section 7.**  Kernel-checked two-zone instances above `2^71` (`worked_two_zone`,
  `worked_two_zone_neg_five`).

Nothing here proves or refutes `Collatz.Conjecture`.
-/

namespace Collatz.Wave13F

open Collatz.Wave10.BaseSix

/-! ## 0. Bookkeeping -/

private theorem six_pow (D : ℕ) : (6 : ℕ) ^ D = 2 ^ D * 3 ^ D := by
  rw [← mul_pow]; norm_num

theorem iterate_add_apply' (f : ℕ → ℕ) (a b n : ℕ) : f^[a + b] n = f^[b] (f^[a] n) := by
  rw [Nat.add_comm, Function.iterate_add_apply]

/-- Odd-step counts are additive along the orbit. -/
theorem oddCountG_add (p c : ℕ) : ∀ a b n,
    oddCountG p c (a + b) n = oddCountG p c a n + oddCountG p c b ((Tg p c)^[a] n)
  | 0, b, n => by simp [oddCountG]
  | a + 1, b, n => by
    rw [show a + 1 + b = (a + b) + 1 by omega, oddCountG_succ, oddCountG_succ,
      oddCountG_add p c a b (Tg p c n), Function.iterate_succ_apply]
    omega

theorem oddCountG_all_odd (p c : ℕ) : ∀ j n, (∀ i < j, (Tg p c)^[i] n % 2 = 1) →
    oddCountG p c j n = j
  | 0, _, _ => rfl
  | j + 1, n, h => by
    have h0 : n % 2 = 1 := h 0 (by omega)
    rw [oddCountG_succ, h0, oddCountG_all_odd p c j (Tg p c n) (fun i hi => by
      have := h (i + 1) (by omega); rwa [Function.iterate_succ_apply] at this)]
    omega

theorem all_odd_of_oddCountG (p c : ℕ) : ∀ j n, oddCountG p c j n = j →
    ∀ i < j, (Tg p c)^[i] n % 2 = 1
  | 0, _, _, i, hi => by omega
  | j + 1, n, h, i, hi => by
    rw [oddCountG_succ] at h
    have hle := oddCountG_le p c j (Tg p c n)
    have hn : n % 2 = 1 := by omega
    have hK : oddCountG p c j (Tg p c n) = j := by omega
    cases i with
    | zero => exact hn
    | succ i =>
      rw [Function.iterate_succ_apply]
      exact all_odd_of_oddCountG p c j _ hK i (by omega)

/-- The odd-step count of the first `t` steps only sees `n mod 2^t`. -/
theorem oddCountG_shadow (p c t s q : ℕ) :
    oddCountG p c t (2 ^ t * q + s) = oddCountG p c t s :=
  (shadow_general p c t s q).1

/-! ## 1. The `p`-adic light cone -/

/-- **Sharp cap.** For `c < p`: `n < A 2^t` implies `T^t n < A p^K`, `K` the number of odd
steps.  No carry ever leaves the block of size `p^K`. -/
theorem sharp_cap_general (p c : ℕ) (hc : c < p) : ∀ t n A, n < A * 2 ^ t →
    (Tg p c)^[t] n < A * p ^ oddCountG p c t n
  | 0, n, A, h => by simpa [oddCountG] using h
  | t + 1, n, A, h => by
    have h' : n < (A * 2 ^ t) * 2 := by rw [mul_assoc, ← pow_succ]; exact h
    rw [Function.iterate_succ_apply, oddCountG_succ]
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have hlt : Tg p c n < A * 2 ^ t := by
        rw [Tg_even hn]
        generalize A * 2 ^ t = Y at h'
        omega
      have := sharp_cap_general p c hc t (Tg p c n) A hlt
      rwa [hn, Nat.zero_add]
    · have hlt : Tg p c n < (p * A) * 2 ^ t := by
        rw [Tg_odd hn]
        have h1 : n / 2 + 1 ≤ A * 2 ^ t := by
          generalize A * 2 ^ t = Y at h'
          omega
        calc p * (n / 2) + c < p * (n / 2) + p := by omega
          _ = p * (n / 2 + 1) := by ring
          _ ≤ p * (A * 2 ^ t) := Nat.mul_le_mul_left _ h1
          _ = (p * A) * 2 ^ t := by ring
      have := sharp_cap_general p c hc t (Tg p c n) (p * A) hlt
      rw [hn, pow_add, pow_one]
      calc (Tg p c)^[t] (Tg p c n) < p * A * p ^ oddCountG p c t (Tg p c n) := this
        _ = A * (p * p ^ oddCountG p c t (Tg p c n)) := by ring

/-- **The `p`-adic light cone.** For every `(p, c)` with `c < p`: dividing the time-`t` state
by `p^K` returns exactly the input shifted by `t` bits, and the remainder is the image of the
low `t` bits. -/
theorem padic_lightcone (p c : ℕ) (hc : c < p) (t n : ℕ) :
    (Tg p c)^[t] n / p ^ oddCountG p c t n = n / 2 ^ t ∧
    (Tg p c)^[t] n % p ^ oddCountG p c t n = (Tg p c)^[t] (n % 2 ^ t) := by
  obtain ⟨hK, hT⟩ := shadow_general p c t (n % 2 ^ t) (n / 2 ^ t)
  rw [Nat.div_add_mod] at hK hT
  have hlt := sharp_cap_general p c hc t (n % 2 ^ t) 1
    (by rw [one_mul]; exact Nat.mod_lt _ (by positivity))
  rw [one_mul, ← hK] at hlt
  rw [← hK] at hT
  have hpos : 0 < p ^ oddCountG p c t n := pow_pos (by omega) _
  rw [hT]
  exact ⟨by rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero],
    by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]⟩

/-- **Ternary light cone** for the Collatz shortcut map: `⌊T^t n / 3^K⌋ = ⌊n / 2^t⌋`. -/
theorem ternary_lightcone (t n : ℕ) : T^[t] n / 3 ^ oddCount t n = n / 2 ^ t :=
  (padic_lightcone 3 2 (by norm_num) t n).1

/-- The ternary remainder is the image of the low `t` bits. -/
theorem ternary_remainder (t n : ℕ) : T^[t] n % 3 ^ oddCount t n = T^[t] (n % 2 ^ t) :=
  (padic_lightcone 3 2 (by norm_num) t n).2

/-- Wave 10C's base-6 light cone is the ternary light cone divided by `2^K`. -/
theorem base6_lightcone_from_ternary (t n : ℕ) :
    T^[t] n / 6 ^ oddCount t n = T^[t] n / 3 ^ oddCount t n / 2 ^ oddCount t n ∧
    T^[t] n / 3 ^ oddCount t n / 2 ^ oddCount t n = n / 2 ^ (t + oddCount t n) := by
  constructor
  · rw [Nat.div_div_eq_div_mul, ← mul_pow]; norm_num
  · rw [ternary_lightcone, Nat.div_div_eq_div_mul, ← pow_add]

/-- **Exact growth window.** The state after `t` steps lies in the block of length `3^K`
starting at `3^K ⌊n / 2^t⌋`. -/
theorem drift_two_sided (t n : ℕ) :
    3 ^ oddCount t n * (n / 2 ^ t) ≤ T^[t] n ∧
    T^[t] n < 3 ^ oddCount t n * (n / 2 ^ t + 1) := by
  have hpos : 0 < 3 ^ oddCount t n := by positivity
  rw [← ternary_lightcone t n]
  exact ⟨Nat.mul_div_le _ _, Nat.lt_mul_div_succ _ hpos⟩

/-- Growth upper bound: for `n ≥ 2^t` the gain is below `2 · 3^K / 2^t`. -/
theorem gain_upper (t n : ℕ) (h : 2 ^ t ≤ n) :
    2 ^ t * T^[t] n < 2 * 3 ^ oddCount t n * n := by
  have h1 := (drift_two_sided t n).2
  have hq : 1 ≤ n / 2 ^ t := (Nat.one_le_div_iff (by positivity)).mpr h
  have h2 : 2 ^ t * (n / 2 ^ t) ≤ n := Nat.mul_div_le _ _
  calc 2 ^ t * T^[t] n < 2 ^ t * (3 ^ oddCount t n * (n / 2 ^ t + 1)) :=
        (Nat.mul_lt_mul_left (by positivity)).mpr h1
    _ ≤ 2 ^ t * (3 ^ oddCount t n * (2 * (n / 2 ^ t))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = 2 * 3 ^ oddCount t n * (2 ^ t * (n / 2 ^ t)) := by ring
    _ ≤ 2 * 3 ^ oddCount t n * n := Nat.mul_le_mul_left _ h2

/-- The shadow remainder never reaches `3^K`. -/
theorem shadow_remainder_lt (B s : ℕ) (hs : s < 2 ^ B) : T^[B] s < 3 ^ oddCount B s := by
  have := sharp_cap_general 3 2 (by norm_num) B s 1 (by rwa [one_mul])
  rwa [one_mul] at this

/-- **Mersenne cap.** No `N`-bit start is at or above `3^t 2^(N-t)` at any time `t ≤ N`,
whatever its base-6 digits. -/
theorem mersenne_cap (N t n : ℕ) (hn : n < 2 ^ N) (ht : t ≤ N) :
    T^[t] n < 3 ^ t * 2 ^ (N - t) := by
  have h1 : n < 2 ^ (N - t) * 2 ^ t := by rwa [← pow_add, Nat.sub_add_cancel ht]
  have h2 := sharp_cap_general 3 2 (by norm_num) t n (2 ^ (N - t)) h1
  have h3 : 3 ^ oddCount t n ≤ 3 ^ t :=
    Nat.pow_le_pow_right (by norm_num) (oddCountG_le 3 2 t n)
  calc T^[t] n < 2 ^ (N - t) * 3 ^ oddCount t n := h2
    _ ≤ 2 ^ (N - t) * 3 ^ t := Nat.mul_le_mul_left _ h3
    _ = 3 ^ t * 2 ^ (N - t) := Nat.mul_comm _ _

/-! ## 2. Horizon-to-base-6 carry coupling -/

/-- **Mixed-radix horizon state.** `T^B (2^B m + s) = 3^K m + T^B s` with `T^B s < 3^K`:
the multiplier and the shadow remainder never overlap. -/
theorem horizon_mixed_radix (B s m : ℕ) (hs : s < 2 ^ B) :
    T^[B] (2 ^ B * m + s) = 3 ^ oddCount B s * m + T^[B] s ∧
    T^[B] s < 3 ^ oddCount B s :=
  ⟨shadow B s m, shadow_remainder_lt B s hs⟩

/-- The multiplier `m` is read off the horizon state by one division. -/
theorem horizon_multiplier_readout (B s m : ℕ) (hs : s < 2 ^ B) :
    T^[B] (2 ^ B * m + s) / 3 ^ oddCount B s = m ∧
    T^[B] (2 ^ B * m + s) % 3 ^ oddCount B s = T^[B] s := by
  have hlt := shadow_remainder_lt B s hs
  have hpos : 0 < 3 ^ oddCount B s := by positivity
  rw [shadow]
  exact ⟨by rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero],
    by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]⟩

/-- **Horizon-to-base-6 carry coupling.** With `K` the odd-step count of the shadow `s`,
the horizon state is the base-6 number whose digits above position `K` are those of
`⌊m / 2^K⌋` (pass-through zone) and whose low `K` digits are `3^K (m mod 2^K) + T^B s`
(coupling zone): three zones of `n`, no carry between them. -/
theorem horizon_base6_coupling (B s m : ℕ) (hs : s < 2 ^ B) :
    T^[B] (2 ^ B * m + s) =
      6 ^ oddCount B s * (m / 2 ^ oddCount B s) +
        (3 ^ oddCount B s * (m % 2 ^ oddCount B s) + T^[B] s) ∧
    3 ^ oddCount B s * (m % 2 ^ oddCount B s) + T^[B] s < 6 ^ oddCount B s := by
  have h6 : (6 : ℕ) ^ oddCount B s = 3 ^ oddCount B s * 2 ^ oddCount B s := by
    rw [six_pow, Nat.mul_comm]
  have hμ : m % 2 ^ oddCount B s < 2 ^ oddCount B s := Nat.mod_lt _ (by positivity)
  have hρ := shadow_remainder_lt B s hs
  constructor
  · calc T^[B] (2 ^ B * m + s) = 3 ^ oddCount B s * m + T^[B] s := shadow B s m
      _ = 3 ^ oddCount B s *
            (2 ^ oddCount B s * (m / 2 ^ oddCount B s) + m % 2 ^ oddCount B s) + T^[B] s := by
          rw [Nat.div_add_mod]
      _ = _ := by rw [h6]; ring
  · calc 3 ^ oddCount B s * (m % 2 ^ oddCount B s) + T^[B] s
        < 3 ^ oddCount B s * (m % 2 ^ oddCount B s) + 3 ^ oddCount B s := by omega
      _ = 3 ^ oddCount B s * (m % 2 ^ oddCount B s + 1) := by ring
      _ ≤ 3 ^ oddCount B s * 2 ^ oddCount B s := Nat.mul_le_mul_left _ hμ
      _ = 6 ^ oddCount B s := h6.symm

/-- The base-6 prefix of the horizon state is `⌊m / 2^K⌋`. -/
theorem horizon_prefix (B s m : ℕ) (hs : s < 2 ^ B) :
    T^[B] (2 ^ B * m + s) / 6 ^ oddCount B s = m / 2 ^ oddCount B s := by
  obtain ⟨h1, h2⟩ := horizon_base6_coupling B s m hs
  rw [h1, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt h2, Nat.add_zero]

/-- The low `K` base-6 digits of the horizon state: `3^K (m mod 2^K) + T^B s`. -/
theorem horizon_injected (B s m : ℕ) (hs : s < 2 ^ B) :
    T^[B] (2 ^ B * m + s) % 6 ^ oddCount B s =
      3 ^ oddCount B s * (m % 2 ^ oddCount B s) + T^[B] s := by
  obtain ⟨h1, h2⟩ := horizon_base6_coupling B s m hs
  rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]

/-- Digit form: above position `K` the horizon state shows the base-6 digits of `⌊m / 2^K⌋`. -/
theorem horizon_digit (B s m i : ℕ) (hs : s < 2 ^ B) :
    dig (T^[B] (2 ^ B * m + s)) (oddCount B s + i) = dig (m / 2 ^ oddCount B s) i := by
  unfold dig
  rw [pow_add, ← Nat.div_div_eq_div_mul, horizon_prefix B s m hs]

/-! ## 3. The streak law -/

/-- **Streak law for every odd multiplier.** `j` consecutive odd steps of `(p n + 2c - p)/2`
from `n` happen exactly when `2^j` divides `(p - 2) n + 2c - p`. -/
theorem streak_iff_general (p c : ℕ) (hp : p % 2 = 1) : ∀ j n,
    (∀ i < j, (Tg p c)^[i] n % 2 = 1) ↔ (2 : ℤ) ^ j ∣ ((p : ℤ) - 2) * n + 2 * c - p
  | 0, n => by simp
  | j + 1, n => by
    have ih := streak_iff_general p c hp j (Tg p c n)
    have hk : (p : ℤ) = 2 * ((p / 2 : ℕ) : ℤ) + 1 := by omega
    have hcop : IsCoprime ((2 : ℤ) ^ j) (p : ℤ) :=
      IsCoprime.pow_left (⟨-((p / 2 : ℕ) : ℤ), 1, by linarith⟩ : IsCoprime (2 : ℤ) (p : ℤ))
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · obtain ⟨a, rfl⟩ : ∃ a, n = 2 * a := ⟨n / 2, by omega⟩
      constructor
      · intro h
        have := h 0 (by omega)
        rw [Function.iterate_zero_apply] at this
        omega
      · intro h
        exfalso
        have h2 : (2 : ℤ) ∣ ((p : ℤ) - 2) * ((2 * a : ℕ) : ℤ) + 2 * c - p :=
          (dvd_pow_self 2 (Nat.succ_ne_zero j)).trans h
        have e : ((p : ℤ) - 2) * ((2 * a : ℕ) : ℤ) + 2 * c - p =
            2 * (((p : ℤ) - 2) * a + c - ((p / 2 : ℕ) : ℤ) - 1) + 1 := by
          rw [Nat.cast_mul, Nat.cast_ofNat]; linear_combination (-1 : ℤ) * hk
        rw [e] at h2
        obtain ⟨z, hz⟩ := h2
        omega
    · obtain ⟨a, rfl⟩ : ∃ a, n = 2 * a + 1 := ⟨n / 2, by omega⟩
      have hT : Tg p c (2 * a + 1) = p * a + c := by
        rw [Tg_odd hn, show (2 * a + 1) / 2 = a by omega]
      have e1 : ((p : ℤ) - 2) * ((2 * a + 1 : ℕ) : ℤ) + 2 * c - p =
          2 * (((p : ℤ) - 2) * a + c - 1) := by
        push_cast; ring
      have e2 : ((p : ℤ) - 2) * ((p * a + c : ℕ) : ℤ) + 2 * c - p =
          p * (((p : ℤ) - 2) * a + c - 1) := by
        push_cast; ring
      rw [hT, e2] at ih
      rw [e1, pow_succ']
      constructor
      · intro h
        have h1 : (2 : ℤ) ^ j ∣ (p : ℤ) * (((p : ℤ) - 2) * a + c - 1) :=
          ih.mp (fun i hi => by
            have := h (i + 1) (by omega)
            rwa [Function.iterate_succ_apply, hT] at this)
        exact mul_dvd_mul_left 2 (hcop.dvd_of_dvd_mul_left h1)
      · intro h i hi
        have h1 : (2 : ℤ) ^ j ∣ ((p : ℤ) - 2) * a + c - 1 :=
          (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp h
        cases i with
        | zero => exact hn
        | succ i =>
          rw [Function.iterate_succ_apply, hT]
          exact ih.mpr (Dvd.dvd.mul_left h1 _) i (by omega)

/-- **Streak value for every multiplier.** Along `j` odd steps the linear form
`(p - 2) n + 2c - p` is multiplied by exactly `p^j / 2^j`. -/
theorem streak_value_general (p c : ℕ) : ∀ j n, (∀ i < j, (Tg p c)^[i] n % 2 = 1) →
    (2 : ℤ) ^ j * (((p : ℤ) - 2) * (((Tg p c)^[j] n : ℕ) : ℤ) + 2 * c - p) =
      (p : ℤ) ^ j * (((p : ℤ) - 2) * n + 2 * c - p)
  | 0, n, _ => by simp
  | j + 1, n, h => by
    have hn : n % 2 = 1 := h 0 (by omega)
    obtain ⟨a, rfl⟩ : ∃ a, n = 2 * a + 1 := ⟨n / 2, by omega⟩
    have hT : Tg p c (2 * a + 1) = p * a + c := by
      rw [Tg_odd hn, show (2 * a + 1) / 2 = a by omega]
    have ih := streak_value_general p c j (Tg p c (2 * a + 1)) (fun i hi => by
      have := h (i + 1) (by omega); rwa [Function.iterate_succ_apply] at this)
    rw [Function.iterate_succ_apply]
    rw [hT] at ih ⊢
    push_cast at ih ⊢
    rw [pow_succ, pow_succ]
    linear_combination 2 * ih

/-- **Collatz streak law.** `j` consecutive odd shortcut steps from `H` iff `2^j ∣ H + 1`. -/
theorem all_odd_iff (j H : ℕ) : (∀ i < j, T^[i] H % 2 = 1) ↔ 2 ^ j ∣ H + 1 := by
  have h := streak_iff_general 3 2 (by norm_num) j H
  have e : (((3 : ℕ) : ℤ) - 2) * (H : ℤ) + 2 * ((2 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) =
      ((H + 1 : ℕ) : ℤ) := by
    push_cast; ring
  rw [e, show (2 : ℤ) ^ j = ((2 ^ j : ℕ) : ℤ) by simp, Int.natCast_dvd_natCast] at h
  exact h

/-- Control `3n - 1`: `j` consecutive odd steps iff `2^j ∣ n - 1`. -/
theorem streak_3n_minus_1 (j n : ℕ) :
    (∀ i < j, (Tg 3 1)^[i] n % 2 = 1) ↔ (2 : ℤ) ^ j ∣ (n : ℤ) - 1 := by
  have h := streak_iff_general 3 1 (by norm_num) j n
  have e : (((3 : ℕ) : ℤ) - 2) * (n : ℤ) + 2 * ((1 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) = (n : ℤ) - 1 := by
    push_cast; ring
  rwa [e] at h

/-- Control `5n + 1`: `j` consecutive odd steps iff `2^j ∣ 3n + 1`. -/
theorem streak_5n_plus_1 (j n : ℕ) :
    (∀ i < j, (Tg 5 3)^[i] n % 2 = 1) ↔ (2 : ℤ) ^ j ∣ 3 * (n : ℤ) + 1 := by
  have h := streak_iff_general 5 3 (by norm_num) j n
  have e : (((5 : ℕ) : ℤ) - 2) * (n : ℤ) + 2 * ((3 : ℕ) : ℤ) - ((5 : ℕ) : ℤ) =
      3 * (n : ℤ) + 1 := by
    push_cast; ring
  rwa [e] at h

/-- **Streak value.** If `2^j ∣ H + 1` then `2^j (T^j H + 1) = 3^j (H + 1)`. -/
theorem streak_value (j H : ℕ) (h : 2 ^ j ∣ H + 1) :
    2 ^ j * (T^[j] H + 1) = 3 ^ j * (H + 1) := by
  obtain ⟨u, hu⟩ := h
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · rw [h0, Nat.mul_zero] at hu; omega
    · exact h0
  have hH : H = u * 2 ^ j - 1 := by rw [Nat.mul_comm]; omega
  have h2 : 1 ≤ u * 2 ^ j := Nat.mul_pos hu1 (by positivity)
  have h3 : 1 ≤ u * 3 ^ j := Nat.mul_pos hu1 (by positivity)
  rw [hH, odd_run j u hu1, Nat.sub_add_cancel h2, Nat.sub_add_cancel h3]
  ring

/-- The same in frozen steps: `j` forced odd shortcut steps are `2j` frozen steps. -/
theorem streak_value_frozen (j H : ℕ) (h : 2 ^ j ∣ H + 1) :
    2 ^ j * (Collatz.iter (2 * j) H + 1) = 3 ^ j * (H + 1) := by
  have hK : oddCount j H = j := oddCountG_all_odd 3 2 j H ((all_odd_iff j H).mpr h)
  have := shortcut_iterate_eq_iter j H
  rw [hK, ← two_mul] at this
  rw [← this]
  exact streak_value j H h

/-- **The streak is `v₂(H + 1)`, exactly.** -/
theorem streak_exact (H : ℕ) :
    (∀ i < padicValNat 2 (H + 1), T^[i] H % 2 = 1) ∧
    T^[padicValNat 2 (H + 1)] H % 2 = 0 := by
  rw [Nat.padicValNat_def]
  have hall := (all_odd_iff (multiplicity 2 (H + 1)) H).mpr (pow_multiplicity_dvd 2 (H + 1))
  refine ⟨hall, ?_⟩
  by_contra hne
  have hodd : T^[multiplicity 2 (H + 1)] H % 2 = 1 := by omega
  have hdvd : 2 ^ (multiplicity 2 (H + 1) + 1) ∣ H + 1 :=
    (all_odd_iff _ H).mp (fun i hi => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact hall i h
      · rw [h]; exact hodd)
  exact pow_succ_multiplicity_not_dvd (by omega) hdvd

/-- **Post-horizon streak law.** After the `B`-step shadow of `s`, the next `j` steps of
`2^B m + s` are all odd iff `2^j ∣ 3^K m + T^B s + 1`. -/
theorem post_horizon_streak_iff (B s m j : ℕ) :
    (∀ i < j, T^[B + i] (2 ^ B * m + s) % 2 = 1) ↔
      2 ^ j ∣ 3 ^ oddCount B s * m + T^[B] s + 1 := by
  rw [← shadow B s m, ← all_odd_iff]
  constructor <;> intro h i hi <;> have := h i hi
  · rwa [iterate_add_apply'] at this
  · rwa [iterate_add_apply']

/-- The post-horizon streak is exactly `v₂(3^K m + T^B s + 1)`. -/
theorem post_horizon_streak_exact (B s m : ℕ) :
    (∀ i < padicValNat 2 (3 ^ oddCount B s * m + T^[B] s + 1),
      T^[B + i] (2 ^ B * m + s) % 2 = 1) ∧
    T^[B + padicValNat 2 (3 ^ oddCount B s * m + T^[B] s + 1)] (2 ^ B * m + s) % 2 = 0 := by
  have h := streak_exact (3 ^ oddCount B s * m + T^[B] s)
  rw [← shadow B s m] at h
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [iterate_add_apply', shadow B s m]
    rw [shadow B s m] at h
    exact h.1 i hi
  · rw [iterate_add_apply']
    rw [shadow B s m] at h ⊢
    exact h.2

/-- **Post-horizon value.** After a post-horizon streak of `j` odd steps the state is
`3^j (3^K m + T^B s + 1) / 2^j - 1`. -/
theorem post_horizon_value (B s m j : ℕ) (h : 2 ^ j ∣ 3 ^ oddCount B s * m + T^[B] s + 1) :
    2 ^ j * (T^[B + j] (2 ^ B * m + s) + 1) =
      3 ^ j * (3 ^ oddCount B s * m + T^[B] s + 1) := by
  rw [iterate_add_apply', shadow B s m]
  exact streak_value j _ h

/-- **Luck window.** A post-horizon streak of `j` needs `2^j ≤ 3^K (m + 1)`: it may exceed
the bit length of `m` by at most `K log₂ 3` bits. -/
theorem post_horizon_streak_le (B s m j : ℕ) (hs : s < 2 ^ B)
    (h : 2 ^ j ∣ 3 ^ oddCount B s * m + T^[B] s + 1) :
    2 ^ j ≤ 3 ^ oddCount B s * (m + 1) := by
  have hρ := shadow_remainder_lt B s hs
  calc 2 ^ j ≤ 3 ^ oddCount B s * m + T^[B] s + 1 := Nat.le_of_dvd (by omega) h
    _ ≤ 3 ^ oddCount B s * m + 3 ^ oddCount B s := by omega
    _ = 3 ^ oddCount B s * (m + 1) := by ring

theorem mersenne_oddCount (B : ℕ) : oddCount B (2 ^ B - 1) = B :=
  oddCountG_all_odd 3 2 B _
    ((all_odd_iff B _).mpr (by rw [Nat.sub_add_cancel Nat.one_le_two_pow]))

theorem mersenne_escape (B : ℕ) : T^[B] (2 ^ B - 1) = 3 ^ B - 1 := by
  simpa using odd_run B 1 (le_refl 1)

/-- **After a Mersenne low zone there is no luck.** The post-horizon streak of
`2^B m + (2^B - 1)` is the Mersenne tail of `m` itself. -/
theorem mersenne_zone_streak (B m j : ℕ) :
    (∀ i < j, T^[B + i] (2 ^ B * m + (2 ^ B - 1)) % 2 = 1) ↔ 2 ^ j ∣ m + 1 := by
  rw [post_horizon_streak_iff, mersenne_oddCount, mersenne_escape]
  have h3 : 1 ≤ 3 ^ B := Nat.one_le_pow _ _ (by norm_num)
  rw [show 3 ^ B * m + (3 ^ B - 1) + 1 = 3 ^ B * (m + 1) by rw [mul_add, mul_one]; omega]
  exact (Nat.Coprime.pow_left j
    (Nat.Coprime.pow_right B (by norm_num : Nat.Coprime 2 3))).dvd_mul_left

/-! ## 4. The budget law: one bit of `m` per steered step -/

private theorem odd_mul_add_mod (X q H : ℕ) (hX : X % 2 = 1) :
    (X * q + H) % 2 = (q + H) % 2 := by
  have h1 : X * q % 2 = q % 2 := by rw [Nat.mul_mod, hX, one_mul, Nat.mod_mod]
  omega

/-- The parity of post-horizon step `j` is bit `j` of `m`, shifted by a quantity that only
depends on `m mod 2^j`. -/
theorem post_parity_step (p c : ℕ) (hp : p % 2 = 1) (B s j r m : ℕ) (hm : m % 2 ^ j = r) :
    (Tg p c)^[B + j] (2 ^ B * m + s) % 2 =
      (m / 2 ^ j + (Tg p c)^[B + j] (2 ^ B * r + s)) % 2 := by
  have e : 2 ^ B * m + s = 2 ^ (B + j) * (m / 2 ^ j) + (2 ^ B * r + s) := by
    have hm' := Nat.div_add_mod m (2 ^ j)
    rw [hm] at hm'
    calc 2 ^ B * m + s = 2 ^ B * (2 ^ j * (m / 2 ^ j) + r) + s := by rw [hm']
      _ = _ := by rw [pow_add]; ring
  rw [e, (shadow_general p c (B + j) (2 ^ B * r + s) (m / 2 ^ j)).2]
  exact odd_mul_add_mod _ _ _ (by rw [Nat.pow_mod, hp]; simp)

theorem post_horizon_word_class_exists (p c : ℕ) (hp : p % 2 = 1) (B s : ℕ) (w : ℕ → ℕ) :
    ∀ j, (∀ i < j, w i < 2) → ∃ r, r < 2 ^ j ∧
      ∀ m, (∀ i < j, (Tg p c)^[B + i] (2 ^ B * m + s) % 2 = w i) ↔ m % 2 ^ j = r
  | 0, _ => ⟨0, by simp, fun m => by simp [Nat.mod_one]⟩
  | j + 1, hw => by
    obtain ⟨r, hr, hiff⟩ :=
      post_horizon_word_class_exists p c hp B s w j (fun i hi => hw i (by omega))
    have hwj : w j < 2 := hw j (by omega)
    refine ⟨r + 2 ^ j * ((w j + (Tg p c)^[B + j] (2 ^ B * r + s)) % 2), ?_, fun m => ?_⟩
    · have hb : (w j + (Tg p c)^[B + j] (2 ^ B * r + s)) % 2 ≤ 1 := by omega
      have := Nat.mul_le_mul_left (2 ^ j) hb
      rw [pow_succ]
      omega
    · rw [Nat.mod_pow_succ]
      constructor
      · intro h
        have hm : m % 2 ^ j = r := (hiff m).mp (fun i hi => h i (by omega))
        have hpar := post_parity_step p c hp B s j r m hm
        rw [h j (by omega)] at hpar
        rw [hm]
        have hbit : m / 2 ^ j % 2 = (w j + (Tg p c)^[B + j] (2 ^ B * r + s)) % 2 := by omega
        rw [hbit]
      · intro h
        have hlt : m % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
        have hm : m % 2 ^ j = r ∧
            m / 2 ^ j % 2 = (w j + (Tg p c)^[B + j] (2 ^ B * r + s)) % 2 := by
          rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ j) with h1 | h1 <;>
          rcases Nat.mod_two_eq_zero_or_one (w j + (Tg p c)^[B + j] (2 ^ B * r + s))
            with h2 | h2 <;>
          rw [h1, h2] at h ⊢ <;> simp only [mul_zero, mul_one, add_zero] at h <;> omega
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
        · exact (hiff m).mpr hm.1 i hi'
        · rw [hi', post_parity_step p c hp B s j r m hm.1]
          omega

/-- **Budget law (one bit per steered step).** For every odd multiplier `p`, every shadow
`s`, and every post-horizon parity word `w` of length `j`, the multipliers `m` whose orbit
`2^B m + s` follows `w` at steps `B, …, B + j - 1` are exactly one residue class mod `2^j`. -/
theorem post_horizon_word_class (p c : ℕ) (hp : p % 2 = 1) (B s j : ℕ) (w : ℕ → ℕ)
    (hw : ∀ i < j, w i < 2) :
    ∃! r, r < 2 ^ j ∧
      ∀ m, (∀ i < j, (Tg p c)^[B + i] (2 ^ B * m + s) % 2 = w i) ↔ m % 2 ^ j = r := by
  obtain ⟨r, hr, h⟩ := post_horizon_word_class_exists p c hp B s w j hw
  refine ⟨r, ⟨hr, h⟩, fun r' hr' => ?_⟩
  have := (hr'.2 r).mp ((h r).mpr (Nat.mod_eq_of_lt hr))
  rw [Nat.mod_eq_of_lt hr] at this
  exact this.symm

/-- The Collatz streak instance: exactly one class of `m` mod `2^j` gives `j` odd steps
right after the horizon. -/
theorem post_horizon_streak_class (B s j : ℕ) :
    ∃! r, r < 2 ^ j ∧
      ∀ m, (∀ i < j, T^[B + i] (2 ^ B * m + s) % 2 = 1) ↔ m % 2 ^ j = r :=
  post_horizon_word_class 3 2 (by norm_num) B s j (fun _ => 1) (fun _ _ => by norm_num)

/-- A residue class mod `X` has exactly `M` members below `X M`. -/
theorem card_residue_class (X r M : ℕ) (hr : r < X) :
    ((Finset.range (X * M)).filter (fun m => m % X = r)).card = M := by
  have himg : (Finset.range (X * M)).filter (fun m => m % X = r) =
      (Finset.range M).image (fun q => X * q + r) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hm, hmod⟩
      exact ⟨m / X, Nat.div_lt_of_lt_mul hm, by rw [← hmod]; exact Nat.div_add_mod m X⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨?_, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
      calc X * q + r < X * q + X := by omega
        _ = X * (q + 1) := by ring
        _ ≤ X * M := Nat.mul_le_mul_left _ hq
  have hinj : Function.Injective (fun q => X * q + r) := fun a b h => by
    have h' : X * a + r = X * b + r := h
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < X) (Nat.add_right_cancel h')
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- **Counting form of the budget law.** Among the multipliers `m < 2^j M`, exactly `M`
follow a prescribed post-horizon word of length `j`: density `2^(-j)`, for `3n + 1`,
`3n - 1` and `5n + 1` alike. -/
theorem post_horizon_word_card (p c : ℕ) (hp : p % 2 = 1) (B s j M : ℕ) (w : ℕ → ℕ)
    (hw : ∀ i < j, w i < 2) :
    ((Finset.range (2 ^ j * M)).filter
      (fun m => ∀ i < j, (Tg p c)^[B + i] (2 ^ B * m + s) % 2 = w i)).card = M := by
  obtain ⟨r, hr, h⟩ := post_horizon_word_class_exists p c hp B s w j hw
  rw [Finset.filter_congr (fun m _ => h m)]
  exact card_residue_class (2 ^ j) r M hr

/-- Every forced post-horizon odd step costs exactly one bit of `m`. -/
theorem post_horizon_streak_card (B s j M : ℕ) :
    ((Finset.range (2 ^ j * M)).filter
      (fun m => ∀ i < j, T^[B + i] (2 ^ B * m + s) % 2 = 1)).card = M :=
  post_horizon_word_card 3 2 (by norm_num) B s j M (fun _ => 1) (fun _ _ => by norm_num)

/-! ## 5. Two-zone steering -/

/-- **The base-6 prefix is parity-blind.** The first `B + K` parities do not see the part of
`n` above bit `B + K`. -/
theorem prefix_parity_blind (p c B K ρ P s i : ℕ) (hi : i < B + K) :
    (Tg p c)^[i] (2 ^ B * (ρ + 2 ^ K * P) + s) % 2 = (Tg p c)^[i] (2 ^ B * ρ + s) % 2 := by
  rw [show 2 ^ B * (ρ + 2 ^ K * P) + s = 2 ^ (B + K) * P + (2 ^ B * ρ + s) by
    rw [pow_add]; ring]
  exact congr_same_parity p c (B + K) (2 ^ B * ρ + s) P i hi

/-- The number of odd steps up to time `B + K` does not see the prefix either. -/
theorem oddCount_prefix_blind (p c B K ρ P s i : ℕ) (hi : i ≤ B + K) :
    oddCountG p c i (2 ^ B * (ρ + 2 ^ K * P) + s) = oddCountG p c i (2 ^ B * ρ + s) := by
  obtain ⟨d, hd⟩ : ∃ d, B + K = i + d := ⟨B + K - i, by omega⟩
  rw [show 2 ^ B * (ρ + 2 ^ K * P) + s = 2 ^ i * (2 ^ d * P) + (2 ^ B * ρ + s) by
    rw [← mul_assoc, ← pow_add, ← hd, pow_add]; ring]
  exact oddCountG_shadow p c i _ _

/-- **The prefix passes through.** With `ρ < 2^K` in the coupling zone, the base-6 prefix
of the horizon state is `P`, whatever `ρ` is. -/
theorem prefix_passes_through (B s ρ P : ℕ) (hs : s < 2 ^ B) (hρ : ρ < 2 ^ oddCount B s) :
    T^[B] (2 ^ B * (ρ + 2 ^ oddCount B s * P) + s) / 6 ^ oddCount B s = P ∧
    T^[B] (2 ^ B * (ρ + 2 ^ oddCount B s * P) + s) % 6 ^ oddCount B s =
      3 ^ oddCount B s * ρ + T^[B] s := by
  rw [horizon_prefix B s _ hs, horizon_injected B s _ hs,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hρ, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρ]
  exact ⟨rfl, rfl⟩

/-- **A forced odd step drains two bits of prefix.** After a post-horizon streak of `j` odd
steps the base-6 prefix above position `K + j` is `⌊m / 2^K⌋ / 4^j`. -/
theorem streak_drains_prefix (B s m j : ℕ) (hs : s < 2 ^ B)
    (h : ∀ i < j, T^[B + i] (2 ^ B * m + s) % 2 = 1) :
    T^[B + j] (2 ^ B * m + s) / 6 ^ (oddCount B s + j) = m / 2 ^ oddCount B s / 4 ^ j := by
  have hK : oddCount (B + j) (2 ^ B * m + s) = oddCount B s + j := by
    rw [show oddCount (B + j) (2 ^ B * m + s) =
        oddCount B (2 ^ B * m + s) + oddCount j (T^[B] (2 ^ B * m + s)) from
      oddCountG_add 3 2 B j _]
    rw [show oddCount B (2 ^ B * m + s) = oddCount B s from oddCountG_shadow 3 2 B s m]
    congr 1
    exact oddCountG_all_odd 3 2 j _ (fun i hi => by
      have := h i hi; rwa [iterate_add_apply'] at this)
  have hlc := lightcone_exact (B + j) (2 ^ B * m + s)
  rw [hK] at hlc
  rw [hlc, show B + j + (oddCount B s + j) = B + (oddCount B s + 2 * j) by omega, pow_add,
    ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hs,
    Nat.add_zero, pow_add, ← Nat.div_div_eq_div_mul, pow_mul]
  norm_num

/-- A two-zone start: shadow `s` in the low `B` bits, steering residue `r` in the next `j`
bits, free coupling bits `q`, base-6 prefix `P` above bit `B + K`. -/
def twoZone (B K j s r q P : ℕ) : ℕ := 2 ^ B * (r + 2 ^ j * q + 2 ^ K * P) + s

/-- **Two-zone steering theorem.** Fix a shadow `s < 2^B` with `K` odd steps and a streak
length `j ≤ K`.  There is exactly one steering residue `r < 2^j` such that for every free
part `q < 2^(K-j)` and every prefix `P` the start `twoZone B K j s r q P`

* follows the parities of `s` for the first `B` steps,
* then makes `j` consecutive odd steps,
* shows the base-6 prefix `P` at the horizon,
* still shows `⌊P / 4^j⌋` after the streak (two bits of prefix per forced odd step),
* and satisfies `2^j (T^(B+j) n + 1) = 3^j (T^B n + 1)`.

The prefix `P` has no influence on any of the first `B + K` parities. -/
theorem two_zone_steering (B s j : ℕ) (hs : s < 2 ^ B) (hj : j ≤ oddCount B s) :
    ∃! r, r < 2 ^ j ∧ ∀ q P, q < 2 ^ (oddCount B s - j) →
      (∀ i < B, T^[i] (twoZone B (oddCount B s) j s r q P) % 2 = T^[i] s % 2) ∧
      (∀ i < j, T^[B + i] (twoZone B (oddCount B s) j s r q P) % 2 = 1) ∧
      T^[B] (twoZone B (oddCount B s) j s r q P) / 6 ^ oddCount B s = P ∧
      T^[B + j] (twoZone B (oddCount B s) j s r q P) / 6 ^ (oddCount B s + j) = P / 4 ^ j ∧
      2 ^ j * (T^[B + j] (twoZone B (oddCount B s) j s r q P) + 1) =
        3 ^ j * (T^[B] (twoZone B (oddCount B s) j s r q P) + 1) := by
  obtain ⟨r, ⟨hr, hiff⟩, -⟩ := post_horizon_streak_class B s j
  have hsplit : (2 : ℕ) ^ oddCount B s = 2 ^ j * 2 ^ (oddCount B s - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hj]
  refine ⟨r, ⟨hr, fun q P hq => ?_⟩, fun r' hr' => ?_⟩
  · have hmod : (r + 2 ^ j * q + 2 ^ oddCount B s * P) % 2 ^ j = r := by
      rw [hsplit, show r + 2 ^ j * q + 2 ^ j * 2 ^ (oddCount B s - j) * P =
        r + 2 ^ j * (q + 2 ^ (oddCount B s - j) * P) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    have hρ : r + 2 ^ j * q < 2 ^ oddCount B s := by
      rw [hsplit]
      calc r + 2 ^ j * q < 2 ^ j + 2 ^ j * q := by omega
        _ = 2 ^ j * (q + 1) := by ring
        _ ≤ 2 ^ j * 2 ^ (oddCount B s - j) := Nat.mul_le_mul_left _ hq
    have hstreak := (hiff _).mpr hmod
    have hpre := (prefix_passes_through B s (r + 2 ^ j * q) P hs hρ).1
    have hdrain := streak_drains_prefix B s _ j hs hstreak
    rw [horizon_prefix B s _ hs] at hpre
    unfold twoZone
    refine ⟨fun i hi => congr_same_parity 3 2 B s _ i hi, hstreak, ?_, ?_, ?_⟩
    · rw [horizon_prefix B s _ hs]; exact hpre
    · rw [hdrain, hpre]
    · have := post_horizon_value B s _ j ((post_horizon_streak_iff B s _ j).mp hstreak)
      rw [this, shadow B s]
  · have h0 := (hr'.2 0 0 (by positivity)).2.1
    unfold twoZone at h0
    have := (hiff _).mp h0
    simp only [Nat.mul_zero, Nat.add_zero] at this
    rw [Nat.mod_eq_of_lt hr'.1] at this
    exact this

/-- **The cap is attained only by the Mersenne tail.** If an `N`-bit start touches the
bound `3^t 2^(N-t) - 1` at some time `t ≤ N` then it is `2^N - 1`. -/
theorem mersenne_cap_eq (N t n : ℕ) (hn : n < 2 ^ N) (ht : t ≤ N)
    (h : T^[t] n + 1 = 3 ^ t * 2 ^ (N - t)) : n = 2 ^ N - 1 := by
  have h1 : n < 2 ^ (N - t) * 2 ^ t := by rwa [← pow_add, Nat.sub_add_cancel ht]
  have h2 : T^[t] n < 2 ^ (N - t) * 3 ^ oddCount t n :=
    sharp_cap_general 3 2 (by norm_num) t n (2 ^ (N - t)) h1
  have hK : oddCount t n = t := by
    have hle : oddCount t n ≤ t := oddCountG_le 3 2 t n
    by_contra hne
    have hlt : oddCount t n + 1 ≤ t := by omega
    have h3 : 3 ^ (oddCount t n + 1) ≤ 3 ^ t := Nat.pow_le_pow_right (by norm_num) hlt
    have h4 : 2 ^ (N - t) * 3 ^ oddCount t n < 2 ^ (N - t) * 3 ^ (oddCount t n + 1) :=
      (Nat.mul_lt_mul_left (by positivity)).mpr (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have h5 : 2 ^ (N - t) * 3 ^ (oddCount t n + 1) ≤ 2 ^ (N - t) * 3 ^ t :=
      Nat.mul_le_mul_left _ h3
    have h6 : T^[t] n + 1 = 2 ^ (N - t) * 3 ^ t := by rw [h, Nat.mul_comm]
    omega
  have hdvd : 2 ^ t ∣ n + 1 := (all_odd_iff t n).mp (all_odd_of_oddCountG 3 2 t n hK)
  have hv := streak_value t n hdvd
  rw [h] at hv
  have h7 : 3 ^ t * (2 ^ t * 2 ^ (N - t)) = 3 ^ t * (n + 1) := by rw [← hv]; ring
  have h8 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ t) h7
  rw [← pow_add, Nat.add_sub_cancel' ht] at h8
  omega

/-- **Budget conservation.** (1) One steering class: a post-horizon streak of `j` pins
exactly `j` bits of `m`.  (2) The gain of the streak is exactly `(3/2)^j` on `H + 1`.
(3) No `N`-bit start, whatever its high base-6 digits, beats `3^t 2^(N-t)` within its own
`N` steps. -/
theorem budget_conservation (B s j : ℕ) :
    (∃! r, r < 2 ^ j ∧
      ∀ m, (∀ i < j, T^[B + i] (2 ^ B * m + s) % 2 = 1) ↔ m % 2 ^ j = r) ∧
    (∀ m, (∀ i < j, T^[B + i] (2 ^ B * m + s) % 2 = 1) →
      2 ^ j * (T^[B + j] (2 ^ B * m + s) + 1) =
        3 ^ j * (3 ^ oddCount B s * m + T^[B] s + 1)) ∧
    (∀ N t n, n < 2 ^ N → t ≤ N → T^[t] n < 3 ^ t * 2 ^ (N - t)) :=
  ⟨post_horizon_streak_class B s j,
    fun m h => post_horizon_value B s m j ((post_horizon_streak_iff B s m j).mp h),
    mersenne_cap⟩

/-! ## 6. Wavefront exhaustion -/

/-- The pass-through base-`2p` prefix is nonempty exactly while `2^(t+K) ≤ n`. -/
theorem undrained_iff (p c : ℕ) (hc : c < p) (t n : ℕ) :
    0 < (Tg p c)^[t] n / (2 * p) ^ oddCountG p c t n ↔ 2 ^ (t + oddCountG p c t n) ≤ n := by
  rw [lightcone_general p c hc t n, Nat.div_pos_iff]
  exact ⟨fun h => h.2, fun h => ⟨by positivity, h⟩⟩

/-- **Base-6 drain.** Once `t + K` reaches the bit length, nothing of the start passes
through: the whole state is the injected block. -/
theorem base6_drain (t n L : ℕ) (hn : n < 2 ^ L) (h : L ≤ t + oddCount t n) :
    T^[t] n < 6 ^ oddCount t n :=
  injected_block_lt t n (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) h))

/-- **Full exhaustion.** After as many steps as the start has bits, the state is below
`p^K`. -/
theorem full_exhaustion (p c : ℕ) (hc : c < p) (t n : ℕ) (hn : n < 2 ^ t) :
    (Tg p c)^[t] n < p ^ oddCountG p c t n := by
  have := sharp_cap_general p c hc t n 1 (by rwa [one_mul])
  rwa [one_mul] at this

/-- **Drain budget.** While the prefix survives, `t + K` is below the bit length: an even
step spends one bit, an odd step two.  In particular fewer than `L / 2` odd steps. -/
theorem undrained_budget (p c t n L : ℕ) (hn : n < 2 ^ L)
    (hund : 2 ^ (t + oddCountG p c t n) ≤ n) :
    t + oddCountG p c t n < L ∧ 2 * oddCountG p c t n < L := by
  have h1 : t + oddCountG p c t n < L :=
    (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt hund hn)
  have := oddCountG_le p c t n
  omega

/-- **Wavefront carry-exhaustion, general form.** If `p^a ≤ 2^b`, a wavefront that still has
pass-through digits at time `t` and whose coefficient `p^K / 2^t` is at least `1` satisfies
`(a + b) t < b L`. -/
theorem exhaustion_general (p c a b : ℕ) (hb : 0 < b) (hab : p ^ a ≤ 2 ^ b) (t n L : ℕ)
    (hn : n < 2 ^ L) (hund : 2 ^ (t + oddCountG p c t n) ≤ n)
    (hdrift : 2 ^ t ≤ p ^ oddCountG p c t n) :
    (a + b) * t < b * L := by
  have h1 := (undrained_budget p c t n L hn hund).1
  have h2 : a * t ≤ b * oddCountG p c t n := by
    apply (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp
    calc 2 ^ (a * t) = (2 ^ t) ^ a := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ (p ^ oddCountG p c t n) ^ a := Nat.pow_le_pow_left hdrift a
      _ = (p ^ a) ^ oddCountG p c t n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ (2 ^ b) ^ oddCountG p c t n := Nat.pow_le_pow_left hab _
      _ = 2 ^ (b * oddCountG p c t n) := by rw [← pow_mul]
  calc (a + b) * t = a * t + b * t := by ring
    _ ≤ b * oddCountG p c t n + b * t := by omega
    _ = b * (t + oddCountG p c t n) := by ring
    _ < b * L := (Nat.mul_lt_mul_left hb).mpr h1

/-- **Base-6 wavefront carry-exhaustion (`3n + 1`).** A start below `2^L` whose wavefront
has non-negative coefficient drift (`2^t ≤ 3^K`) at time `t` and still has undrained upper
base-6 digits satisfies `106 t < 65 L`: positive drift cannot coexist with pass-through
digits beyond `0.6133 L` steps. -/
theorem wavefront_exhaustion (t n L : ℕ) (hn : n < 2 ^ L)
    (hund : 2 ^ (t + oddCount t n) ≤ n) (hdrift : 2 ^ t ≤ 3 ^ oddCount t n) :
    106 * t < 65 * L :=
  exhaustion_general 3 2 41 65 (by norm_num) (by norm_num) t n L hn hund hdrift

/-- The same bound, verbatim, for the control `3n - 1`. -/
theorem wavefront_exhaustion_3n_minus_1 (t n L : ℕ) (hn : n < 2 ^ L)
    (hund : 2 ^ (t + oddCountG 3 1 t n) ≤ n) (hdrift : 2 ^ t ≤ 3 ^ oddCountG 3 1 t n) :
    106 * t < 65 * L :=
  exhaustion_general 3 1 41 65 (by norm_num) (by norm_num) t n L hn hund hdrift

/-- The control `5n + 1` (base 10): `103 t < 72 L`, i.e. `0.6991 L` steps. -/
theorem wavefront_exhaustion_5n_plus_1 (t n L : ℕ) (hn : n < 2 ^ L)
    (hund : 2 ^ (t + oddCountG 5 3 t n) ≤ n) (hdrift : 2 ^ t ≤ 5 ^ oddCountG 5 3 t n) :
    103 * t < 72 * L :=
  exhaustion_general 5 3 31 72 (by norm_num) (by norm_num) t n L hn hund hdrift

private theorem T_three_halvings (x : ℕ) (h : x % 8 = 0) : T^[3] x = x / 8 := by
  show T (T (T x)) = x / 8
  rw [T_even (n := x) (by omega), T_even (n := x / 2) (by omega),
    T_even (n := x / 2 / 2) (by omega)]
  omega

/-- **Lifetime of an all-fives block.** `q 6^D - 1` with `q` odd makes exactly `D` odd steps,
lands on `q 9^D - 1`, and that state is even. -/
theorem allFives_lifetime (D q : ℕ) (hq : q % 2 = 1) :
    (∀ i < D, T^[i] (q * 6 ^ D - 1) % 2 = 1) ∧
    T^[D] (q * 6 ^ D - 1) = q * 9 ^ D - 1 ∧
    T^[D] (q * 6 ^ D - 1) % 2 = 0 := by
  have hq1 : 1 ≤ q := by omega
  have hpos : 1 ≤ q * 6 ^ D := Nat.mul_pos hq1 (by positivity)
  have h9 : q * 9 ^ D % 2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod, hq]; simp
  have h9pos : 1 ≤ q * 9 ^ D := Nat.mul_pos hq1 (by positivity)
  refine ⟨(all_odd_iff D _).mpr ?_, allFives_run D q hq1, ?_⟩
  · rw [Nat.sub_add_cancel hpos, six_pow D,
      ← mul_assoc, Nat.mul_comm q, mul_assoc]
    exact Dvd.intro _ rfl
  · rw [allFives_run D q hq1]; omega

/-- **The all-fives crash.** The pure block `6^D - 1` falls through at least three halvings
right after its `D` odd steps: `T^(D+3) (6^D - 1) = (9^D - 1) / 8`. -/
theorem allFives_crash (D : ℕ) : T^[D + 3] (6 ^ D - 1) = (9 ^ D - 1) / 8 := by
  have h1 : T^[D] (6 ^ D - 1) = 9 ^ D - 1 := by simpa using allFives_run D 1 (le_refl 1)
  have h9 : 9 ^ D % 8 = 1 := by rw [Nat.pow_mod]; simp
  rw [iterate_add_apply', h1]
  exact T_three_halvings _ (by omega)

/-- A streak of `j` is decided by the low `j` base-6 digits. -/
theorem odd_digit_streak_iff_block (j n : ℕ) :
    (∀ i < j, T^[i] n % 2 = 1) ↔ 2 ^ j ∣ n % 6 ^ j + 1 := by
  rw [all_odd_iff]
  have h6 : 2 ^ j ∣ 6 ^ j * (n / 6 ^ j) :=
    Dvd.dvd.mul_right (by rw [six_pow j]
                          exact Dvd.intro _ rfl) _
  conv_lhs => rw [← Nat.div_add_mod n (6 ^ j), Nat.add_assoc]
  exact Nat.dvd_add_right h6

/-- A block of `D` base-6 digits forces at most `D log₂ 6` odd steps. -/
theorem odd_digit_block_streak_le (D j n : ℕ) (hn : n < 6 ^ D)
    (h : ∀ i < j, T^[i] n % 2 = 1) : 2 ^ j ≤ 6 ^ D :=
  le_trans (Nat.le_of_dvd (by omega) ((all_odd_iff j n).mp h)) hn

/-- **Second-step rule.** After an odd first step, the parity of the second step is the
parity of `d₁ + ⌊d₀ / 2⌋`: an odd digit forces one odd step and no more. -/
theorem second_step_rule (n : ℕ) (h : n % 2 = 1) :
    T n % 2 = (dig n 1 + dig n 0 / 2) % 2 := by
  have := ((base6_step_exact n 0).2 h).1
  have h0 : dig (T n) 0 % 2 = T n % 2 := dig_zero_parity (T n)
  omega

/-- Trailing digits `…33`: one odd step, then an even state. -/
theorem threes_block_one_step (n : ℕ) (h : n % 36 = 21) : n % 2 = 1 ∧ T n % 2 = 0 := by
  have hn : n % 2 = 1 := by omega
  refine ⟨hn, ?_⟩
  rw [T_odd hn]; omega

/-- Trailing digits `…111`: two odd steps, then an even state. -/
theorem ones_block_two_steps (n : ℕ) (h : n % 216 = 43) :
    n % 2 = 1 ∧ T n % 2 = 1 ∧ T (T n) % 2 = 0 := by
  have hn : n % 2 = 1 := by omega
  have h1 : T n % 2 = 1 := by rw [T_odd hn]; omega
  refine ⟨hn, h1, ?_⟩
  rw [T_odd h1, T_odd hn]; omega

/-- **An odd-digit block that beats all-fives.** `32 · 6^D - 1` has the `D + 2` base-6 digits
`5 1 5 5 … 5` (all odd) and makes `D + 5` consecutive odd steps. -/
theorem head51_fives (D : ℕ) :
    (∀ i < D, dig (32 * 6 ^ D - 1) i = 5) ∧ dig (32 * 6 ^ D - 1) D = 1 ∧
    dig (32 * 6 ^ D - 1) (D + 1) = 5 ∧ 32 * 6 ^ D - 1 < 6 ^ (D + 2) ∧
    (∀ i < D + 5, T^[i] (32 * 6 ^ D - 1) % 2 = 1) := by
  have hX : 1 ≤ 6 ^ D := Nat.one_le_pow _ _ (by norm_num)
  have hq : (32 * 6 ^ D - 1) / 6 ^ D = 31 := by
    apply Nat.div_eq_of_lt_le <;> generalize 6 ^ D = X at hX <;> omega
  refine ⟨fun i hi => allFives_digits D 32 i (by norm_num) hi, ?_, ?_, ?_, ?_⟩
  · unfold dig; rw [hq]
  · unfold dig
    rw [pow_succ, ← Nat.div_div_eq_div_mul, hq]
  · rw [pow_succ, pow_succ]
    generalize 6 ^ D = X at hX
    omega
  · refine (all_odd_iff (D + 5) _).mpr ?_
    rw [Nat.sub_add_cancel (by omega), six_pow D,
      show 32 * (2 ^ D * 3 ^ D) = 2 ^ (D + 5) * 3 ^ D by rw [pow_add]; ring]
    exact Dvd.intro _ rfl

/-- **All-fives prefix state.** Put a base-6 prefix ending in `D` fives (`q 6^D - 1`) on top
of *any* `A`-bit low zone `s`.  At every time `t` between `A` and `A + D` the state is
`q 2^(A+D-t) 3^(D+K) - c` with `1 ≤ c ≤ 3^K`: at `t = A + D` it sits within relative distance
`3^(-D)` below `q 3^(D+K)`, next to the Mersenne escape values `3^L - 1`. -/
theorem allFives_prefix_state (A D q s t : ℕ) (hq : 1 ≤ q) (hs : s < 2 ^ A) (hA : A ≤ t)
    (ht : t ≤ A + D) :
    ∃ c, 1 ≤ c ∧ c ≤ 3 ^ oddCount t (2 ^ A * (q * 6 ^ D - 1) + s) ∧
      T^[t] (2 ^ A * (q * 6 ^ D - 1) + s) + c =
        q * 2 ^ (A + D - t) * 3 ^ (D + oddCount t (2 ^ A * (q * 6 ^ D - 1) + s)) := by
  obtain ⟨e, rfl⟩ : ∃ e, t = A + e := ⟨t - A, by omega⟩
  have he : e ≤ D := by omega
  generalize hn : 2 ^ A * (q * 6 ^ D - 1) + s = n
  have hX : 1 ≤ q * 2 ^ (D - e) * 3 ^ D :=
    Nat.mul_pos (Nat.mul_pos hq (by positivity)) (by positivity)
  have hdiv : n / 2 ^ (A + e) = q * 2 ^ (D - e) * 3 ^ D - 1 := by
    rw [← hn, pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by positivity),
      Nat.div_eq_of_lt hs, Nat.add_zero]
    have h6 : q * 6 ^ D = 2 ^ e * (q * 2 ^ (D - e) * 3 ^ D) := by
      rw [six_pow, show (2 : ℕ) ^ D = 2 ^ e * 2 ^ (D - e) by
        rw [← pow_add, Nat.add_sub_cancel' he]]
      ring
    rw [h6]
    have := Nat.mul_sub_div 0 (2 ^ e) (q * 2 ^ (D - e) * 3 ^ D)
      (Nat.mul_pos (by positivity) hX)
    simp only [Nat.zero_add, Nat.zero_div] at this
    exact this
  have hmod : T^[A + e] n % 3 ^ oddCount (A + e) n < 3 ^ oddCount (A + e) n :=
    Nat.mod_lt _ (by positivity)
  have hdm := Nat.div_add_mod (T^[A + e] n) (3 ^ oddCount (A + e) n)
  rw [ternary_lightcone (A + e) n, hdiv] at hdm
  refine ⟨3 ^ oddCount (A + e) n - T^[A + e] n % 3 ^ oddCount (A + e) n, by omega,
    Nat.sub_le _ _, ?_⟩
  rw [show A + D - (A + e) = D - e by omega,
    show q * 2 ^ (D - e) * 3 ^ (D + oddCount (A + e) n) =
      (q * 2 ^ (D - e) * 3 ^ D) * 3 ^ oddCount (A + e) n by rw [pow_add]; ring]
  generalize q * 2 ^ (D - e) * 3 ^ D = X at hX hdm
  obtain ⟨Y, rfl⟩ : ∃ Y, X = Y + 1 := ⟨X - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hdm
  rw [← hdm, Nat.mul_add_mod, Nat.mod_mod, Nat.add_assoc, Nat.add_sub_cancel' (le_of_lt hmod)]
  ring

private theorem fifth_four_step (x W : ℕ) (h : 5 * x + 1 = 16 * W) :
    5 * T^[4] x = 9 * W + 1 := by
  have hx : x % 2 = 1 := by omega
  have h1 : T x = 3 * (x / 2) + 2 := T_odd hx
  have h1o : T x % 2 = 1 := by omega
  have h2 : T (T x) = 3 * (T x / 2) + 2 := T_odd h1o
  have h2m : T (T x) % 4 = 0 := by omega
  show 5 * T (T (T (T x))) = 9 * W + 1
  rw [T_even (n := T (T x)) (by omega), T_even (n := T (T x) / 2) (by omega)]
  omega

private theorem fifth_three_step (x Z : ℕ) (h : 5 * x = 8 * Z + 1) :
    5 * T^[3] x = 3 * Z + 1 := by
  have hx : x % 2 = 1 := by omega
  have h1 : T x = 3 * (x / 2) + 2 := T_odd hx
  have h2 : T x % 4 = 0 := by omega
  show 5 * T (T (T x)) = 3 * Z + 1
  rw [T_even (n := T x) (by omega), T_even (n := T x / 2) (by omega)]
  omega

/-- **An all-ones block is a descending wavefront.** The `D`-digit base-6 number `11…1`
is `(6^D - 1)/5`; it shadows the rational cycle of `1/5` and for every `4 + 3k ≤ D`
`5 · T^(4+3k) n = 2^(D-4-3k) 3^(D+2+k) + 1`: a forced decay by `3/8` per three steps for as
long as the block has digits. -/
theorem allOnes_decay (D : ℕ) : ∀ k, 4 + 3 * k ≤ D →
    5 * T^[4 + 3 * k] ((6 ^ D - 1) / 5) = 2 ^ (D - 4 - 3 * k) * 3 ^ (D + 2 + k) + 1
  | 0, h => by
    have h5 : 5 * ((6 ^ D - 1) / 5) = 6 ^ D - 1 :=
      Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one (x := 6) (n := D))
    have h1 : 1 ≤ 6 ^ D := Nat.one_le_pow _ _ (by norm_num)
    have h6 : (6 : ℕ) ^ D = 16 * (2 ^ (D - 4) * 3 ^ D) := by
      rw [six_pow, show (2 : ℕ) ^ D = 2 ^ 4 * 2 ^ (D - 4) by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
      ring
    have := fifth_four_step ((6 ^ D - 1) / 5) (2 ^ (D - 4) * 3 ^ D) (by omega)
    simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero]
    rw [this, pow_add]
    ring
  | k + 1, h => by
    have ih := allOnes_decay D k (by omega)
    have h2 : (2 : ℕ) ^ (D - 4 - 3 * k) = 8 * 2 ^ (D - 4 - 3 * (k + 1)) := by
      rw [show D - 4 - 3 * k = 3 + (D - 4 - 3 * (k + 1)) by omega, pow_add]
      norm_num
    rw [h2] at ih
    have := fifth_three_step (T^[4 + 3 * k] ((6 ^ D - 1) / 5))
      (2 ^ (D - 4 - 3 * (k + 1)) * 3 ^ (D + 2 + k)) (by rw [ih]; ring)
    rw [show 4 + 3 * (k + 1) = (4 + 3 * k) + 3 by ring, iterate_add_apply', this,
      show D + 2 + (k + 1) = (D + 2 + k) + 1 by ring, pow_succ]
    ring

/-- **Control: exhaustion is not decay.** In `3n - 1` the start `5` is fully exhausted from
time `3` on (`5 < 2^(3k)`), keeps odd-step density `2/3` and coefficient `9^k / 8^k > 1`
forever, and never moves. -/
theorem control_exhausted_yet_persistent :
    (∀ k, (Tg 3 1)^[3 * k] 5 = 5) ∧ (∀ k, oddCountG 3 1 (3 * k) 5 = 2 * k) ∧
    (∀ k, 1 ≤ k → 5 < 2 ^ (3 * k) ∧ 2 ^ (3 * k) < 3 ^ oddCountG 3 1 (3 * k) 5) := by
  have hfix : ∀ k, (Tg 3 1)^[3 * k] 5 = 5 := fun k => by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed (by decide) k
  have hcount : ∀ k, oddCountG 3 1 (3 * k) 5 = 2 * k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show 3 * (k + 1) = 3 * k + 3 by ring, oddCountG_add, hfix k, ih,
        show oddCountG 3 1 3 5 = 2 by decide]
      ring
  refine ⟨hfix, hcount, fun k hk => ⟨?_, ?_⟩⟩
  · calc 5 < 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (3 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [hcount k, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left (by norm_num) (by omega)

/-- **Collatz side of the control.** On a positive integer, an eventually periodic parity
signal of `3n + 1` has `3^K < 2^P` (Wave 10C): an exhausted Collatz wavefront that repeats
must contract in coefficient. -/
theorem collatz_exhausted_cycle_contracts (n a P : ℕ) (hn : 0 < n) (hP : 0 < P)
    (hper : ∀ i, a ≤ i → T^[i + P] n % 2 = T^[i] n % 2) :
    3 ^ oddCount P (T^[a] n) < 2 ^ P :=
  periodic_parity_density_bound n a P hn hP hper

/-! ## 7. Kernel-checked two-zone instances above `2^71` -/

/-- **Worked two-zone start (77 bits).** Low zone: the 24-bit shadow `781951` of the word
`(1^7 0)^3` (`K = 21`).  Steering residue `r = 52274` (16 bits), free coupling bits `q = 21`,
prefix `P = 6^12 - 1` (twelve base-6 fives).  The kernel checks the 16-step post-horizon
streak, the prefix at the horizon, the drained prefix `⌊P / 4^16⌋` after the streak, the
first value below `2^71` (shortcut step 237) and the return to `1` (frozen step 836). -/
theorem worked_two_zone :
    twoZone 24 21 16 781951 52274 21 (6 ^ 12 - 1) = 76588719655003305537151 ∧
    2 ^ 71 ≤ 76588719655003305537151 ∧
    oddCount 24 781951 = 21 ∧
    (∀ i < 16, T^[24 + i] 76588719655003305537151 % 2 = 1) ∧
    T^[24] 76588719655003305537151 / 6 ^ 21 = 6 ^ 12 - 1 ∧
    T^[40] 76588719655003305537151 / 6 ^ 37 = (6 ^ 12 - 1) / 4 ^ 16 ∧
    T^[40] 76588719655003305537151 = 31365441676321541720727664076 ∧
    T^[237] 76588719655003305537151 = 1584014038036510998830 ∧
    1584014038036510998830 < 2 ^ 71 ∧
    Collatz.iter 836 76588719655003305537151 = 1 := by
  decide +kernel

/-- **Second worked start (77 bits).** Low zone: the 24-bit shadow `2^24 - 5` of the integer
cycle through `-5` (`K = 16`), steering residue `58115`, prefix `135135135135135₆`. -/
theorem worked_two_zone_neg_five :
    twoZone 24 16 16 16777211 58115 0 129027507395 = 141867244684731352088571 ∧
    2 ^ 71 ≤ 141867244684731352088571 ∧
    oddCount 24 16777211 = 16 ∧
    (∀ i < 16, T^[24 + i] 141867244684731352088571 % 2 = 1) ∧
    T^[24] 141867244684731352088571 / 6 ^ 16 = 129027507395 ∧
    T^[40] 141867244684731352088571 / 6 ^ 32 = 129027507395 / 4 ^ 16 ∧
    T^[40] 141867244684731352088571 = 239090576121808432031821796 ∧
    T^[125] 141867244684731352088571 = 2028741811971136095262 ∧
    2028741811971136095262 < 2 ^ 71 ∧
    Collatz.iter 664 141867244684731352088571 = 1 := by
  decide +kernel

end Collatz.Wave13F

/-! ## Axiom audit: every public theorem -/

#print axioms Collatz.Wave13F.iterate_add_apply'
#print axioms Collatz.Wave13F.oddCountG_add
#print axioms Collatz.Wave13F.oddCountG_all_odd
#print axioms Collatz.Wave13F.all_odd_of_oddCountG
#print axioms Collatz.Wave13F.oddCountG_shadow
#print axioms Collatz.Wave13F.sharp_cap_general
#print axioms Collatz.Wave13F.padic_lightcone
#print axioms Collatz.Wave13F.ternary_lightcone
#print axioms Collatz.Wave13F.ternary_remainder
#print axioms Collatz.Wave13F.base6_lightcone_from_ternary
#print axioms Collatz.Wave13F.drift_two_sided
#print axioms Collatz.Wave13F.gain_upper
#print axioms Collatz.Wave13F.shadow_remainder_lt
#print axioms Collatz.Wave13F.mersenne_cap
#print axioms Collatz.Wave13F.horizon_mixed_radix
#print axioms Collatz.Wave13F.horizon_multiplier_readout
#print axioms Collatz.Wave13F.horizon_base6_coupling
#print axioms Collatz.Wave13F.horizon_prefix
#print axioms Collatz.Wave13F.horizon_injected
#print axioms Collatz.Wave13F.horizon_digit
#print axioms Collatz.Wave13F.streak_iff_general
#print axioms Collatz.Wave13F.streak_value_general
#print axioms Collatz.Wave13F.all_odd_iff
#print axioms Collatz.Wave13F.streak_3n_minus_1
#print axioms Collatz.Wave13F.streak_5n_plus_1
#print axioms Collatz.Wave13F.streak_value
#print axioms Collatz.Wave13F.streak_value_frozen
#print axioms Collatz.Wave13F.streak_exact
#print axioms Collatz.Wave13F.post_horizon_streak_iff
#print axioms Collatz.Wave13F.post_horizon_streak_exact
#print axioms Collatz.Wave13F.post_horizon_value
#print axioms Collatz.Wave13F.post_horizon_streak_le
#print axioms Collatz.Wave13F.mersenne_oddCount
#print axioms Collatz.Wave13F.mersenne_escape
#print axioms Collatz.Wave13F.mersenne_zone_streak
#print axioms Collatz.Wave13F.post_parity_step
#print axioms Collatz.Wave13F.post_horizon_word_class_exists
#print axioms Collatz.Wave13F.post_horizon_word_class
#print axioms Collatz.Wave13F.post_horizon_streak_class
#print axioms Collatz.Wave13F.card_residue_class
#print axioms Collatz.Wave13F.post_horizon_word_card
#print axioms Collatz.Wave13F.post_horizon_streak_card
#print axioms Collatz.Wave13F.prefix_parity_blind
#print axioms Collatz.Wave13F.oddCount_prefix_blind
#print axioms Collatz.Wave13F.prefix_passes_through
#print axioms Collatz.Wave13F.streak_drains_prefix
#print axioms Collatz.Wave13F.two_zone_steering
#print axioms Collatz.Wave13F.mersenne_cap_eq
#print axioms Collatz.Wave13F.budget_conservation
#print axioms Collatz.Wave13F.undrained_iff
#print axioms Collatz.Wave13F.base6_drain
#print axioms Collatz.Wave13F.full_exhaustion
#print axioms Collatz.Wave13F.undrained_budget
#print axioms Collatz.Wave13F.exhaustion_general
#print axioms Collatz.Wave13F.wavefront_exhaustion
#print axioms Collatz.Wave13F.wavefront_exhaustion_3n_minus_1
#print axioms Collatz.Wave13F.wavefront_exhaustion_5n_plus_1
#print axioms Collatz.Wave13F.allFives_lifetime
#print axioms Collatz.Wave13F.allFives_crash
#print axioms Collatz.Wave13F.odd_digit_streak_iff_block
#print axioms Collatz.Wave13F.odd_digit_block_streak_le
#print axioms Collatz.Wave13F.second_step_rule
#print axioms Collatz.Wave13F.threes_block_one_step
#print axioms Collatz.Wave13F.ones_block_two_steps
#print axioms Collatz.Wave13F.head51_fives
#print axioms Collatz.Wave13F.allFives_prefix_state
#print axioms Collatz.Wave13F.allOnes_decay
#print axioms Collatz.Wave13F.control_exhausted_yet_persistent
#print axioms Collatz.Wave13F.collatz_exhausted_cycle_contracts
#print axioms Collatz.Wave13F.worked_two_zone
#print axioms Collatz.Wave13F.worked_two_zone_neg_five
