import Collatz.Statement
import Collatz.Theory.ValuationsAndOrders
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Wave 13B: Mersenne-core affine coalescence, the post-escape crash law, and word collapse

Everything is stated for the shortcut map `T n = n / 2` (`n` even), `(3 n + 1) / 2` (`n` odd)
on `ℕ`, defined locally so that this file needs neither Wave 10A nor `import Mathlib`
(`T_iterate_eq_iter` is the bridge to the frozen `Collatz.iter`).

* **Pillar 1 (affine-pair coalescence).**  `shadow_tracking` is the exact perturbation law.
  `affine_pair_coalescence`: if the class `r mod 2^s` of a pair `(x, a x + b)` merges (equal
  states and `3^K(x) = a 3^K(y)`), then *every* `x ≡ r (mod 2^s)` merges by step `s`,
  whatever its size; `affine_pair_merge_rigid`: in a class whose odd-step counts do not match
  at most one `x` merges at step `s`.  For the Mersenne relation `(x, 3 x + 2)`: `ClassMerge`,
  `classMerge_add` (periodicity), `classMerge_mono`, `merge_density_exact` (the number of
  merging `x < 2^s M` is exactly `mergeCount s * M`), `mergeCount_table`, and
  `first_level_merge` (half of all `x` merge at the first opportunity).
  `mersenne_merge_of_class` turns one kernel computation into an infinite family
  `L ≡ r (mod 2^(a+1))`; instances `mersenne_merge_odd`, `mersenne_merge_30_mod_64`,
  `mersenne_merge_78_mod_128`, `mersenne_merge_110_mod_256`, `mersenne_merge_198_mod_256`,
  `mersenne_merge_29_mod_64_gap_three`.  `mersenne_certified_table` and
  `mersenne_certified_density` are the exact census of certified exponent classes (no even
  family exists below modulus `64`).  `mersenne_even_post_crash_relation` shows why even `L`
  do *not* merge quickly: after the crash the pair sits at affine height `3^(v/2 + 1)`,
  `v = 2 + v₂(L)`.  `affine_pair_sign_blind` is the exact conjugacy with `3n - 1`.
* **Pillar 2 (crash law).**  `v2_three_pow_sub_one_odd`, `v2_three_pow_sub_one_even`
  (Theory T1's LTE), `mersenne_crash`, `mersenne_crash_odd`, `mersenne_crash_even`,
  `mersenne_odd_double_crash`, `mersenne_even_post_crash_step`,
  `mersenne_two_mod_four_post_crash`, `post_crash_residue`, `post_crash_mod_eight`,
  `second_crash_of_mod_eight`, `post_escape_parity_periodic`.
* **Pillar 3 (word collapse and the counting wall).**  `every_word_reaches_one`,
  `every_word_reaches_one_above` (with `Follows`, `follows_iff`, `oddCount_of_follows`),
  `oddCount_gf`, `card_oddCount_eq`, `card_mul_le_of_oddCount_ge`, `card_pow_le_of_ratio`,
  `growth_with_floor`, `coefficient_survivors_exp_decay`, `terras_survivors_exp_decay`.

Nothing here proves or refutes `Collatz.Conjecture`.
-/

namespace Collatz.Wave13B

open Collatz.Theory (padicVal)

/-! ## 0. The shortcut map, its odd-step counter, and the bridge to the frozen map -/

/-- The shortcut Collatz map on `ℕ`. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem T_even {n : ℕ} (h : n % 2 = 0) : T n = n / 2 := by
  unfold T
  split <;> omega

theorem T_odd {n : ℕ} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by
  unfold T
  split <;> omega

theorem iter_add (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    exact ih (Collatz.step n)

theorem T_eq_iter (n : ℕ) : ∃ k, 1 ≤ k ∧ T n = Collatz.iter k n := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · refine ⟨1, le_rfl, ?_⟩
    show T n = Collatz.step n
    rw [T_even h]
    unfold Collatz.step
    split <;> omega
  · refine ⟨2, by omega, ?_⟩
    show T n = Collatz.step (Collatz.step n)
    have e1 : Collatz.step n = 3 * n + 1 := by
      unfold Collatz.step
      split <;> omega
    have e2 : Collatz.step (3 * n + 1) = (3 * n + 1) / 2 := by
      unfold Collatz.step
      split <;> omega
    rw [e1, e2, T_odd h]

/-- Every shortcut iterate is an iterate of the frozen map. -/
theorem T_iterate_eq_iter (j n : ℕ) : ∃ k, j ≤ k ∧ T^[j] n = Collatz.iter k n := by
  induction j generalizing n with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ j ih =>
    obtain ⟨a, ha, hTa⟩ := T_eq_iter n
    obtain ⟨k, hk, hTk⟩ := ih (T n)
    exact ⟨a + k, by omega, by rw [Function.iterate_succ_apply, hTk, hTa, iter_add]⟩

theorem iterate_after (L j x : ℕ) : T^[L + j] x = T^[j] (T^[L] x) := by
  rw [Nat.add_comm, Function.iterate_add_apply]

/-- Number of odd states among `n, T n, …, T^(t-1) n`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, n => n % 2 + oddCount t (T n)

theorem oddCount_le : ∀ (t n : ℕ), oddCount t n ≤ t
  | 0, _ => le_rfl
  | t + 1, n => by
    have h := oddCount_le t (T n)
    have h2 : n % 2 < 2 := Nat.mod_lt _ (by omega)
    simp only [oddCount]
    omega

theorem oddCount_add : ∀ (a b n : ℕ),
    oddCount (a + b) n = oddCount a n + oddCount b (T^[a] n)
  | 0, b, n => by simp [oddCount]
  | a + 1, b, n => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [oddCount, Function.iterate_succ_apply]
    rw [oddCount_add a b (T n)]
    omega

/-- **One-step difference law.** -/
theorem T_add_two_mul (r m : ℕ) : T (r + 2 * m) = T r + 3 ^ (r % 2) * m := by
  have h : (r + 2 * m) % 2 = r % 2 := by omega
  rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
  · rw [T_even (h.trans h0), T_even h0, h0, pow_zero, one_mul]
    omega
  · rw [T_odd (h.trans h1), T_odd h1, h1, pow_one]
    omega

/-- **Exact shadow tracking.**  `T^t (r + 2^t m) = T^t r + 3^K(t, r) m`. -/
theorem shadow_tracking : ∀ (t r m : ℕ),
    T^[t] (r + 2 ^ t * m) = T^[t] r + 3 ^ oddCount t r * m
  | 0, r, m => by simp [oddCount]
  | t + 1, r, m => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show r + 2 ^ (t + 1) * m = r + 2 * (2 ^ t * m) by ring, T_add_two_mul,
      show 3 ^ (r % 2) * (2 ^ t * m) = 2 ^ t * (3 ^ (r % 2) * m) by ring,
      shadow_tracking t]
    simp only [oddCount]
    ring

theorem oddCount_shadow : ∀ (t r m : ℕ), oddCount t (r + 2 ^ t * m) = oddCount t r
  | 0, _, _ => rfl
  | t + 1, r, m => by
    have e : r + 2 ^ (t + 1) * m = r + 2 * (2 ^ t * m) := by ring
    have h : (r + 2 * (2 ^ t * m)) % 2 = r % 2 := by omega
    simp only [oddCount]
    rw [e, h, T_add_two_mul,
      show 3 ^ (r % 2) * (2 ^ t * m) = 2 ^ t * (3 ^ (r % 2) * m) by ring, oddCount_shadow t]

/-- The first `t` parities of `r + 2^t m` are those of `r`. -/
theorem shadow_parity (t j r m : ℕ) (hj : j < t) :
    T^[j] (r + 2 ^ t * m) % 2 = T^[j] r % 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, t = j + (d + 1) := ⟨t - j - 1, by omega⟩
  rw [show r + 2 ^ (j + (d + 1)) * m = r + 2 ^ j * (2 * (2 ^ d * m)) by ring, shadow_tracking,
    show 3 ^ oddCount j r * (2 * (2 ^ d * m)) = 2 * (3 ^ oddCount j r * (2 ^ d * m)) by ring]
  omega

theorem T_iterate_two_pow_mul : ∀ (j c : ℕ), T^[j] (2 ^ j * c) = c
  | 0, c => by simp
  | j + 1, c => by
    have h : T (2 ^ (j + 1) * c) = 2 ^ j * c := by
      rw [show 2 ^ (j + 1) * c = 2 * (2 ^ j * c) by ring, T_even (by omega)]
      omega
    rw [Function.iterate_succ_apply, h, T_iterate_two_pow_mul j c]

/-- `j` forced halvings. -/
theorem T_iterate_halving (j x : ℕ) (h : 2 ^ j ∣ x) : T^[j] x = x / 2 ^ j := by
  obtain ⟨c, rfl⟩ := h
  rw [T_iterate_two_pow_mul, Nat.mul_div_cancel_left _ (by positivity)]

theorem T_iterate_two_pow (N : ℕ) : T^[N] (2 ^ N) = 1 := by
  simpa using T_iterate_two_pow_mul N 1

/-- **The `-1` shadow.**  If `n + 1 = 2^L m` then `T^L n + 1 = 3^L m`. -/
theorem mersenne_shadow : ∀ (L n m : ℕ), n + 1 = 2 ^ L * m → T^[L] n + 1 = 3 ^ L * m
  | 0, n, m, h => by simpa using h
  | L + 1, n, m, h => by
    have h' : n + 1 = 2 * (2 ^ L * m) := by rw [h]; ring
    have hn : n % 2 = 1 := by omega
    have hT : T n + 1 = 2 ^ L * (3 * m) := by
      rw [T_odd hn, show 2 ^ L * (3 * m) = 3 * (2 ^ L * m) by ring]
      omega
    rw [Function.iterate_succ_apply, mersenne_shadow L (T n) (3 * m) hT]
    ring

/-- The Mersenne core `2^L - 1` peaks at `3^L - 1` after exactly `L` steps. -/
theorem mersenne_escape (L : ℕ) : T^[L] (2 ^ L - 1) = 3 ^ L - 1 := by
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have h := mersenne_shadow L (2 ^ L - 1) 1 (by omega)
  omega

/-! ## 1. Pillar 2: the exact post-escape crash law -/

theorem nine_pow_mod_eight (j : ℕ) : 9 ^ j % 8 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ, Nat.mul_mod, ih]

theorem three_pow_odd_mod_eight (L : ℕ) (hL : L % 2 = 1) : 3 ^ L % 8 = 3 := by
  obtain ⟨j, rfl⟩ : ∃ j, L = 2 * j + 1 := ⟨L / 2, by omega⟩
  have h := nine_pow_mod_eight j
  rw [pow_succ, pow_mul, show (3 : ℕ) ^ 2 = 9 from rfl]
  omega

/-- **Crash law, odd `L`:** `v₂(3^L - 1) = 1`. -/
theorem v2_three_pow_sub_one_odd {L : ℕ} (hL : L % 2 = 1) : padicVal 2 (3 ^ L - 1) = 1 := by
  have h := three_pow_odd_mod_eight L hL
  have hp : 0 < 3 ^ L := by positivity
  apply (Collatz.Theory.padicVal_eq_iff (p := 2) (n := 3 ^ L - 1) (k := 1) (by omega)
    (by omega)).2
  constructor
  · exact Nat.dvd_of_mod_eq_zero (by omega)
  · intro hd
    have := Nat.mod_eq_zero_of_dvd hd
    omega

/-- **Crash law, even `L > 0`:** `v₂(3^L - 1) = 2 + v₂(L)`, by Theory T1's `p = 2` LTE. -/
theorem v2_three_pow_sub_one_even {L : ℕ} (hL : 0 < L) (he : L % 2 = 0) :
    padicVal 2 (3 ^ L - 1) = 2 + padicVal 2 L := by
  have h := Collatz.Theory.lte_two_sub_of_even (a := 3) (b := 1) (n := L) (by omega) hL
    (Nat.dvd_of_mod_eq_zero he) (by omega) (by omega)
  have h2 : padicVal 2 (3 - 1) = 1 := Collatz.Theory.padicVal_self (by omega)
  have h4 : padicVal 2 (3 + 1) = 2 := Collatz.Theory.padicVal_self_pow (p := 2) (by omega) 2
  rw [one_pow, h2, h4] at h
  omega

/-- A positive `x` takes exactly `v₂(x)` halvings: the values are `x / 2^j`, even for
`j < v₂(x)` and odd at `j = v₂(x)`. -/
theorem crash_exact (x : ℕ) (hx : 0 < x) :
    (∀ j ≤ padicVal 2 x, T^[j] x = x / 2 ^ j) ∧
      (∀ j < padicVal 2 x, T^[j] x % 2 = 0) ∧ T^[padicVal 2 x] x % 2 = 1 := by
  obtain ⟨u, hu, hodd⟩ := Collatz.Theory.padicVal_factor (p := 2) (n := x) (by omega) hx
  have hval : ∀ j ≤ padicVal 2 x, T^[j] x = x / 2 ^ j := fun j hj =>
    T_iterate_halving j x ((Collatz.Theory.padicVal_dvd_iff (by omega) hx).2 hj)
  refine ⟨hval, ?_, ?_⟩
  · intro j hj
    obtain ⟨d, hd⟩ : ∃ d, padicVal 2 x = j + (d + 1) := ⟨padicVal 2 x - j - 1, by omega⟩
    have e : x = 2 ^ j * (2 * (2 ^ d * u)) := by
      rw [hu, hd]
      ring
    rw [e, T_iterate_two_pow_mul]
    omega
  · have e : T^[padicVal 2 x] x = u := by
      have h := T_iterate_two_pow_mul (padicVal 2 x) u
      rwa [← hu] at h
    rw [e]
    omega

/-- **Post-escape crash of the Mersenne core.**  With `v = v₂(3^L - 1)`, the orbit of
`2^L - 1` is `(3^L - 1) / 2^j` at time `L + j` for `j ≤ v`, even for `j < v` and odd at
`j = v`: exactly `v` forced halvings follow the peak. -/
theorem mersenne_crash (L : ℕ) (hL : 0 < L) :
    (∀ j ≤ padicVal 2 (3 ^ L - 1), T^[L + j] (2 ^ L - 1) = (3 ^ L - 1) / 2 ^ j) ∧
      (∀ j < padicVal 2 (3 ^ L - 1), T^[L + j] (2 ^ L - 1) % 2 = 0) ∧
      T^[L + padicVal 2 (3 ^ L - 1)] (2 ^ L - 1) % 2 = 1 := by
  have h3 : 3 ≤ 3 ^ L := by
    calc 3 = 3 ^ 1 := rfl
      _ ≤ 3 ^ L := Nat.pow_le_pow_right (by omega) hL
  obtain ⟨h1, h2, h3'⟩ := crash_exact (3 ^ L - 1) (by omega)
  refine ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩
  · rw [iterate_after, mersenne_escape, h1 j hj]
  · rw [iterate_after, mersenne_escape, h2 j hj]
  · rw [iterate_after, mersenne_escape, h3']

/-- Odd `L`: exactly one halving after the peak. -/
theorem mersenne_crash_odd (L : ℕ) (hL : L % 2 = 1) :
    T^[L + 1] (2 ^ L - 1) = (3 ^ L - 1) / 2 ∧ T^[L + 1] (2 ^ L - 1) % 2 = 1 := by
  obtain ⟨h1, -, h3⟩ := mersenne_crash L (by omega)
  rw [v2_three_pow_sub_one_odd hL] at h1 h3
  exact ⟨by simpa using h1 1 le_rfl, h3⟩

/-- Even `L > 0`: exactly `2 + v₂(L)` halvings after the peak. -/
theorem mersenne_crash_even (L : ℕ) (hL : 0 < L) (he : L % 2 = 0) :
    (∀ j ≤ 2 + padicVal 2 L, T^[L + j] (2 ^ L - 1) = (3 ^ L - 1) / 2 ^ j) ∧
      (∀ j < 2 + padicVal 2 L, T^[L + j] (2 ^ L - 1) % 2 = 0) ∧
      T^[L + (2 + padicVal 2 L)] (2 ^ L - 1) % 2 = 1 := by
  have h := mersenne_crash L hL
  rwa [v2_three_pow_sub_one_even hL he] at h

/-- Odd `L`: two steps after the peak the cores `2^L - 1` and `2^(L+1) - 1` sit on the common
state `(3^(L+1) - 1) / 4` (Wave 12F's `mersenne_odd_merge`, re-proved for the local `T`). -/
theorem mersenne_merge_odd (L : ℕ) (hL : L % 2 = 1) :
    T^[L + 2] (2 ^ L - 1) = (3 ^ (L + 1) - 1) / 4 ∧
      T^[L + 1 + 2] (2 ^ (L + 1) - 1) = (3 ^ (L + 1) - 1) / 4 := by
  have h := three_pow_odd_mod_eight L hL
  obtain ⟨t, ht⟩ : ∃ t, 3 ^ L = 8 * t + 3 := ⟨3 ^ L / 8, by omega⟩
  have e : 3 ^ (L + 1) = 24 * t + 9 := by rw [pow_succ, ht]; ring
  have two : ∀ x, T^[2] x = T (T x) := fun _ => rfl
  rw [iterate_after, iterate_after, mersenne_escape, mersenne_escape, e, ht, two, two]
  have s1 : T (8 * t + 3 - 1) = 4 * t + 1 := by rw [T_even (by omega)]; omega
  have s2 : T (4 * t + 1) = 6 * t + 2 := by rw [T_odd (by omega)]; omega
  have s3 : T (24 * t + 9 - 1) = 12 * t + 4 := by rw [T_even (by omega)]; omega
  have s4 : T (12 * t + 4) = 6 * t + 2 := by rw [T_even (by omega)]; omega
  rw [s1, s2, s3, s4]
  omega

/-- **Odd `L`, the full double crash.**  After the peak: one halving, one odd step, then
exactly `v₂(L + 1)` further halvings, ending on the odd part of `3^(L+1) - 1`.  The length of
the second crash of `2^L - 1` is the `2`-adic valuation of `L + 1`. -/
theorem mersenne_odd_double_crash (L : ℕ) (hL : L % 2 = 1) :
    (∀ j ≤ padicVal 2 (L + 1),
        T^[L + 2 + j] (2 ^ L - 1) = (3 ^ (L + 1) - 1) / 2 ^ (2 + j)) ∧
      (∀ j < padicVal 2 (L + 1), T^[L + 2 + j] (2 ^ L - 1) % 2 = 0) ∧
      T^[L + 2 + padicVal 2 (L + 1)] (2 ^ L - 1) % 2 = 1 := by
  obtain ⟨c1, c2, c3⟩ := mersenne_crash_even (L + 1) (by omega) (by omega)
  have key : ∀ j, T^[L + 2 + j] (2 ^ L - 1) = T^[L + 1 + (2 + j)] (2 ^ (L + 1) - 1) := by
    intro j
    rw [iterate_after (L + 2) j, (mersenne_merge_odd L hL).1, ← (mersenne_merge_odd L hL).2,
      ← iterate_after, show L + 1 + 2 + j = L + 1 + (2 + j) by omega]
  refine ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩
  · rw [key, c1 (2 + j) (by omega)]
  · rw [key, c2 (2 + j) (by omega)]
  · rw [key, c3]

/-- `3^(2^(k+1)) = 1 + 2^(k+3) w` with `w` odd, and `w ≡ 5 (mod 8)` once `k ≥ 1`. -/
theorem three_pow_two_pow : ∀ k : ℕ,
    ∃ w, 3 ^ 2 ^ (k + 1) = 1 + 2 ^ (k + 3) * w ∧ w % 2 = 1 ∧ (1 ≤ k → w % 8 = 5)
  | 0 => ⟨1, by norm_num, rfl, by omega⟩
  | k + 1 => by
    obtain ⟨w, hw, hodd, h8⟩ := three_pow_two_pow k
    refine ⟨w + 2 ^ (k + 2) * w ^ 2, ?_, ?_, ?_⟩
    · rw [pow_succ 2 (k + 1), pow_mul, hw]
      ring
    · rw [show w + 2 ^ (k + 2) * w ^ 2 = w + 2 * (2 ^ (k + 1) * w ^ 2) by ring]
      omega
    · intro _
      rcases k with _ | k
      · have hw1 : w = 1 := by
          norm_num at hw
          omega
        subst hw1
        rfl
      · have h5 := h8 (by omega)
        rw [show w + 2 ^ (k + 1 + 2) * w ^ 2 = w + 8 * (2 ^ k * w ^ 2) by ring]
        omega

theorem one_add_mul_pow (M w : ℕ) : ∀ l : ℕ,
    ∃ c, (1 + M * w) ^ l = 1 + M * (l * w) + M ^ 2 * c
  | 0 => ⟨0, by simp⟩
  | l + 1 => by
    obtain ⟨c, hc⟩ := one_add_mul_pow M w l
    exact ⟨c + l * w ^ 2 + M * w * c, by rw [pow_succ, hc]; ring⟩

/-- `3^(2^(a+1) q) ≡ 1 (mod 2^(a+3))`. -/
theorem three_pow_period (a q : ℕ) : ∃ w, 3 ^ (2 ^ (a + 1) * q) = 1 + 2 ^ (a + 3) * w := by
  obtain ⟨w, hw, -, -⟩ := three_pow_two_pow a
  obtain ⟨c, hc⟩ := one_add_mul_pow (2 ^ (a + 3)) w q
  exact ⟨q * w + 2 ^ (a + 3) * c, by rw [pow_mul, hw, hc]; ring⟩

/-- **Post-crash residue law.**  Write an even exponent as `L = 2^(k+1) l`.  With the universal
odd constant `w = (3^(2^(k+1)) - 1) / 2^(k+3)` (`w = 1` for `k = 0`, `w ≡ 5 (mod 8)` otherwise)
the cofactor of the crash is `(3^L - 1) / 2^(k+3) = l w + 2^(k+3) c`: its low `k + 3` bits are
those of `l w`. -/
theorem post_crash_residue (k l : ℕ) :
    ∃ w c, 3 ^ 2 ^ (k + 1) = 1 + 2 ^ (k + 3) * w ∧ w % 2 = 1 ∧ (1 ≤ k → w % 8 = 5) ∧
      (3 ^ (2 ^ (k + 1) * l) - 1) / 2 ^ (k + 3) = l * w + 2 ^ (k + 3) * c := by
  obtain ⟨w, hw, hodd, h8⟩ := three_pow_two_pow k
  obtain ⟨c, hc⟩ := one_add_mul_pow (2 ^ (k + 3)) w l
  refine ⟨w, c, hw, hodd, h8, ?_⟩
  have e : 3 ^ (2 ^ (k + 1) * l) - 1 = 2 ^ (k + 3) * (l * w + 2 ^ (k + 3) * c) := by
    rw [pow_mul, hw, hc, Nat.add_assoc, Nat.add_sub_cancel_left]
    ring
  rw [e, Nat.mul_div_cancel_left _ (by positivity)]

/-- **The post-crash state modulo `8`.**  For `L = 2^(k+1) l` with `l` odd the state of
`2^L - 1` right after its crash (time `L + k + 3`) is `l (mod 8)` if `L ≡ 2 (mod 4)` and
`5 l (mod 8)` if `4 ∣ L`. -/
theorem post_crash_mod_eight (k l : ℕ) (hl : l % 2 = 1) :
    T^[2 ^ (k + 1) * l + (k + 3)] (2 ^ (2 ^ (k + 1) * l) - 1) % 8 =
      if k = 0 then l % 8 else 5 * l % 8 := by
  obtain ⟨w, c, hw, -, h8, hq⟩ := post_crash_residue k l
  obtain ⟨c', hc'⟩ := one_add_mul_pow (2 ^ (k + 3)) w l
  have e : 3 ^ (2 ^ (k + 1) * l) - 1 = 2 ^ (k + 3) * (l * w + 2 ^ (k + 3) * c') := by
    rw [pow_mul, hw, hc', Nat.add_assoc, Nat.add_sub_cancel_left]
    ring
  rw [iterate_after, mersenne_escape, e, T_iterate_two_pow_mul,
    show l * w + 2 ^ (k + 3) * c' = l * w + 8 * (2 ^ k * c') by ring]
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    have hw1 : w = 1 := by
      norm_num at hw
      omega
    subst hw1
    split <;> omega
  · have h5 := h8 hpos
    obtain ⟨w', hw'⟩ : ∃ w', w = 8 * w' + 5 := ⟨w / 8, by omega⟩
    rw [hw', show l * (8 * w' + 5) = 8 * (l * w') + 5 * l by ring]
    split <;> omega

/-- The parity/valuation coupling after a crash: the next one or two steps of an odd state
are decided by its residue modulo `8`. -/
theorem second_crash_of_mod_eight (u : ℕ) :
    (u % 4 = 3 → T u % 2 = 1) ∧ (u % 8 = 1 → T u % 2 = 0 ∧ T (T u) % 2 = 1) ∧
      (u % 8 = 5 → T u % 2 = 0 ∧ T (T u) % 2 = 0) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [T_odd (by omega)]
    omega
  · have e : T u = (3 * u + 1) / 2 := T_odd (by omega)
    have e2 : T (T u) = T u / 2 := T_even (by omega)
    omega
  · have e : T u = (3 * u + 1) / 2 := T_odd (by omega)
    have e2 : T (T u) = T u / 2 := T_even (by omega)
    omega

/-- **Classification by `L mod 2^a`.**  The first `a + 3` post-escape parities of `2^L - 1`
depend only on `L mod 2^(a+1)`. -/
theorem post_escape_parity_periodic (a L q j : ℕ) (hj : j < a + 3) :
    T^[L + 2 ^ (a + 1) * q + j] (2 ^ (L + 2 ^ (a + 1) * q) - 1) % 2 =
      T^[L + j] (2 ^ L - 1) % 2 := by
  obtain ⟨w, hw⟩ := three_pow_period a q
  have hp : 0 < 3 ^ L := by positivity
  have h3 : 3 ^ (L + 2 ^ (a + 1) * q) = 3 ^ L + 2 ^ (a + 3) * (3 ^ L * w) := by
    rw [pow_add, hw]
    ring
  have e : 3 ^ (L + 2 ^ (a + 1) * q) - 1 = (3 ^ L - 1) + 2 ^ (a + 3) * (3 ^ L * w) := by omega
  rw [iterate_after (L + 2 ^ (a + 1) * q) j, iterate_after L j, mersenne_escape,
    mersenne_escape, e, shadow_parity (a + 3) j _ _ hj]

/-! ## 2. Pillar 1: affine-pair coalescence -/

theorem merge_persists (s j x y : ℕ) (h : T^[s] x = T^[s] y) : T^[s + j] x = T^[s + j] y := by
  rw [iterate_after, iterate_after, h]

/-- **Affine-pair coalescence.**  If the pair `(r, a r + b)` has merged after `s` steps *and*
the odd-step counts satisfy `3^K(r) = a 3^K(a r + b)`, then every pair `(x, a x + b)` with
`x ≡ r (mod 2^s)` has merged after `s` steps.  The merge is a property of the residue class
of `x` modulo `2^s`: it does not depend on the size of `x`. -/
theorem affine_pair_coalescence (a b s r : ℕ) (hT : T^[s] r = T^[s] (a * r + b))
    (hK : 3 ^ oddCount s r = a * 3 ^ oddCount s (a * r + b)) (m : ℕ) :
    T^[s] (r + 2 ^ s * m) = T^[s] (a * (r + 2 ^ s * m) + b) := by
  rw [show a * (r + 2 ^ s * m) + b = (a * r + b) + 2 ^ s * (a * m) by ring, shadow_tracking,
    shadow_tracking, hT, hK]
  ring

/-- **Rigidity.**  In a class where the odd-step counts do not match, at most one `x` merges
at step `s`: merges outside the merging classes are sporadic. -/
theorem affine_pair_merge_rigid (a b s r : ℕ)
    (hK : 3 ^ oddCount s r ≠ a * 3 ^ oddCount s (a * r + b)) (m₁ m₂ : ℕ)
    (h₁ : T^[s] (r + 2 ^ s * m₁) = T^[s] (a * (r + 2 ^ s * m₁) + b))
    (h₂ : T^[s] (r + 2 ^ s * m₂) = T^[s] (a * (r + 2 ^ s * m₂) + b)) : m₁ = m₂ := by
  rw [show a * (r + 2 ^ s * m₁) + b = (a * r + b) + 2 ^ s * (a * m₁) by ring, shadow_tracking,
    shadow_tracking] at h₁
  rw [show a * (r + 2 ^ s * m₂) + b = (a * r + b) + 2 ^ s * (a * m₂) by ring, shadow_tracking,
    shadow_tracking] at h₂
  have z₁ : (T^[s] r : ℤ) + 3 ^ oddCount s r * m₁ =
      T^[s] (a * r + b) + 3 ^ oddCount s (a * r + b) * (a * m₁) := by exact_mod_cast h₁
  have z₂ : (T^[s] r : ℤ) + 3 ^ oddCount s r * m₂ =
      T^[s] (a * r + b) + 3 ^ oddCount s (a * r + b) * (a * m₂) := by exact_mod_cast h₂
  have key : ((3 : ℤ) ^ oddCount s r - a * 3 ^ oddCount s (a * r + b)) * ((m₁ : ℤ) - m₂) = 0 := by
    linear_combination z₁ - z₂
  rcases mul_eq_zero.1 key with h | h
  · exact absurd (by exact_mod_cast sub_eq_zero.1 h) hK
  · exact_mod_cast sub_eq_zero.1 h

/-- The class of `r` modulo `2^s` merges for the Mersenne relation `(x, 3 x + 2)`. -/
def ClassMerge (s r : ℕ) : Prop :=
  T^[s] r = T^[s] (3 * r + 2) ∧ oddCount s r = oddCount s (3 * r + 2) + 1

instance (s r : ℕ) : Decidable (ClassMerge s r) := by
  unfold ClassMerge
  infer_instance

/-- A merging class merges for every member, of any size. -/
theorem ClassMerge.merges {s r : ℕ} (h : ClassMerge s r) (m : ℕ) :
    T^[s] (r + 2 ^ s * m) = T^[s] (3 * (r + 2 ^ s * m) + 2) :=
  affine_pair_coalescence 3 2 s r h.1 (by rw [h.2, pow_succ]; ring) m

/-- `ClassMerge s` is exactly periodic modulo `2^s`. -/
theorem classMerge_add (s r m : ℕ) : ClassMerge s (r + 2 ^ s * m) ↔ ClassMerge s r := by
  have e : 3 * (r + 2 ^ s * m) + 2 = (3 * r + 2) + 2 ^ s * (3 * m) := by ring
  unfold ClassMerge
  rw [e, shadow_tracking, shadow_tracking, oddCount_shadow, oddCount_shadow]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [h2, pow_succ] at h1
    have h3 : 3 ^ oddCount s (3 * r + 2) * 3 * m = 3 ^ oddCount s (3 * r + 2) * (3 * m) := by
      ring
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [h1, h2, pow_succ]
    ring

/-- Merged classes stay merged. -/
theorem classMerge_mono {s r : ℕ} (h : ClassMerge s r) : ClassMerge (s + 1) r := by
  obtain ⟨h1, h2⟩ := h
  unfold ClassMerge
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', oddCount_add s 1,
    oddCount_add s 1, h1, h2]
  exact ⟨rfl, by omega⟩

theorem periodic_shift (N : ℕ) (P : ℕ → Prop) (hP : ∀ x, P (N + x) ↔ P x) :
    ∀ M x, P (N * M + x) ↔ P x
  | 0, x => by simp
  | M + 1, x => by
    rw [show N * (M + 1) + x = N + (N * M + x) by ring, hP]
    exact periodic_shift N P hP M x

/-- Counting a periodic predicate over whole periods. -/
theorem card_filter_periodic (N : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ x, P (N + x) ↔ P x) (M : ℕ) :
    ((Finset.range (N * M)).filter P).card = ((Finset.range N).filter P).card * M := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hsum : ∑ x ∈ Finset.range N, (if P (N * M + x) then 1 else 0) =
        ((Finset.range N).filter P).card := by
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun x _ => by simp only [periodic_shift N P hP M x]
    rw [Nat.mul_succ, Finset.card_filter, Finset.sum_range_add, ← Finset.card_filter, ih, hsum]
    ring

/-- Number of merging classes modulo `2^s` for `(x, 3 x + 2)`. -/
def mergeCount (s : ℕ) : ℕ := ((Finset.range (2 ^ s)).filter (ClassMerge s)).card

/-- **Size-independent merge probability.**  Among the `x < 2^s M` exactly `mergeCount s * M`
lie in a merging class: the proportion is `mergeCount s / 2^s` for every `M`. -/
theorem merge_density_exact (s M : ℕ) :
    ((Finset.range (2 ^ s * M)).filter (ClassMerge s)).card = mergeCount s * M :=
  card_filter_periodic (2 ^ s) (ClassMerge s) (fun x => by
    rw [Nat.add_comm, show x + 2 ^ s = x + 2 ^ s * 1 by ring]
    exact classMerge_add s x 1) M

/-- The first values of the merge count: `1/4, 3/8, 7/16, 15/32, 31/64, 63/128, 1/2,
260/512, 527/1024`. -/
theorem mergeCount_table :
    mergeCount 1 = 0 ∧ mergeCount 2 = 1 ∧ mergeCount 3 = 3 ∧ mergeCount 4 = 7 ∧
      mergeCount 5 = 15 ∧ mergeCount 6 = 31 ∧ mergeCount 7 = 63 ∧ mergeCount 8 = 128 ∧
      mergeCount 9 = 260 ∧ mergeCount 10 = 527 := by
  decide +kernel

/-- **First-level merges.**  If `x + 1 = 2^k m` and `3^k m ≡ 3 (mod 4)` then `x` and `3 x + 2`
merge after `k + 2` steps.  For each `k` this is one residue class of `x` modulo `2^(k+2)`;
together they have density `1/2`.  `k = 0`, `m = 3^L` with `L` odd is the Mersenne case. -/
theorem first_level_merge (k m x : ℕ) (hx : x + 1 = 2 ^ k * m) (hm : 3 ^ k * m % 4 = 3) :
    T^[k + 2] x = T^[k + 2] (3 * x + 2) := by
  have hX := mersenne_shadow k x m hx
  have hY := mersenne_shadow k (3 * x + 2) (3 * m)
    (by rw [show 2 ^ k * (3 * m) = 3 * (2 ^ k * m) by ring, ← hx]; ring)
  obtain ⟨t, ht⟩ : ∃ t, 3 ^ k * m = 4 * t + 3 := ⟨3 ^ k * m / 4, by omega⟩
  rw [show 3 ^ k * (3 * m) = 3 * (3 ^ k * m) by ring] at hY
  have eX : T^[k] x = 4 * t + 2 := by omega
  have eY : T^[k] (3 * x + 2) = 12 * t + 8 := by omega
  have two : ∀ z, T^[2] z = T (T z) := fun _ => rfl
  have s1 : T (4 * t + 2) = 2 * t + 1 := by rw [T_even (by omega)]; omega
  have s2 : T (2 * t + 1) = 3 * t + 2 := by rw [T_odd (by omega)]; omega
  have s3 : T (12 * t + 8) = 6 * t + 4 := by rw [T_even (by omega)]; omega
  have s4 : T (6 * t + 4) = 3 * t + 2 := by rw [T_even (by omega)]; omega
  rw [iterate_after, iterate_after, eX, eY, two, two, s1, s2, s3, s4]

/-- **From one kernel computation to an infinite Mersenne family.**  If the escape values
`3^r - 1` and `3^(r+j) - 1` merge within `s ≤ a + 3` steps with matching odd-step counts, then
for every `L ≡ r (mod 2^(a+1))`, `L ≥ r`, the cores `2^L - 1` and `2^(L+j) - 1` merge `s` steps
after their escapes. -/
theorem mersenne_merge_of_class (a r s j : ℕ) (hs : s ≤ a + 3)
    (hT : T^[s] (3 ^ r - 1) = T^[s] (3 ^ (r + j) - 1))
    (hK : oddCount s (3 ^ r - 1) = oddCount s (3 ^ (r + j) - 1) + j) (q : ℕ) :
    T^[r + 2 ^ (a + 1) * q + s] (2 ^ (r + 2 ^ (a + 1) * q) - 1) =
      T^[r + 2 ^ (a + 1) * q + j + s] (2 ^ (r + 2 ^ (a + 1) * q + j) - 1) := by
  obtain ⟨w, hw⟩ := three_pow_period a q
  obtain ⟨d, hd⟩ : ∃ d, a + 3 = s + d := ⟨a + 3 - s, by omega⟩
  have hp : 0 < 3 ^ r := by positivity
  have hp' : 0 < 3 ^ (r + j) := by positivity
  have h3 : 3 ^ (r + 2 ^ (a + 1) * q) = 3 ^ r + 2 ^ s * (2 ^ d * (3 ^ r * w)) := by
    rw [pow_add, hw, hd, pow_add]
    ring
  have h3' : 3 ^ (r + 2 ^ (a + 1) * q + j) =
      3 ^ (r + j) + 2 ^ s * (3 ^ j * (2 ^ d * (3 ^ r * w))) := by
    rw [pow_add, h3, pow_add]
    ring
  have e1 : 3 ^ (r + 2 ^ (a + 1) * q) - 1 = (3 ^ r - 1) + 2 ^ s * (2 ^ d * (3 ^ r * w)) := by
    omega
  have e2 : 3 ^ (r + 2 ^ (a + 1) * q + j) - 1 =
      (3 ^ (r + j) - 1) + 2 ^ s * (3 ^ j * (2 ^ d * (3 ^ r * w))) := by omega
  rw [iterate_after (r + 2 ^ (a + 1) * q) s, iterate_after (r + 2 ^ (a + 1) * q + j) s,
    mersenne_escape, mersenne_escape, e1, e2, shadow_tracking, shadow_tracking, hT, hK, pow_add]
  ring

/-- First even family: `L ≡ 30 (mod 64)` merges with `L + 1` eight steps after escape. -/
theorem mersenne_merge_30_mod_64 (q : ℕ) :
    T^[30 + 64 * q + 8] (2 ^ (30 + 64 * q) - 1) =
      T^[30 + 64 * q + 1 + 8] (2 ^ (30 + 64 * q + 1) - 1) :=
  mersenne_merge_of_class 5 30 8 1 (by omega) (by decide +kernel) (by decide +kernel) q

/-- `L ≡ 78 (mod 128)` merges with `L + 1` nine steps after escape. -/
theorem mersenne_merge_78_mod_128 (q : ℕ) :
    T^[78 + 128 * q + 9] (2 ^ (78 + 128 * q) - 1) =
      T^[78 + 128 * q + 1 + 9] (2 ^ (78 + 128 * q + 1) - 1) :=
  mersenne_merge_of_class 6 78 9 1 (by omega) (by decide +kernel) (by decide +kernel) q

/-- `L ≡ 110 (mod 256)` merges with `L + 1` ten steps after escape. -/
theorem mersenne_merge_110_mod_256 (q : ℕ) :
    T^[110 + 256 * q + 10] (2 ^ (110 + 256 * q) - 1) =
      T^[110 + 256 * q + 1 + 10] (2 ^ (110 + 256 * q + 1) - 1) :=
  mersenne_merge_of_class 7 110 10 1 (by omega) (by decide +kernel) (by decide +kernel) q

/-- `L ≡ 198 (mod 256)` merges with `L + 1` ten steps after escape. -/
theorem mersenne_merge_198_mod_256 (q : ℕ) :
    T^[198 + 256 * q + 10] (2 ^ (198 + 256 * q) - 1) =
      T^[198 + 256 * q + 1 + 10] (2 ^ (198 + 256 * q + 1) - 1) :=
  mersenne_merge_of_class 7 198 10 1 (by omega) (by decide +kernel) (by decide +kernel) q

/-- A multi-step merge: `L ≡ 29 (mod 64)` merges with `L + 3` eight steps after escape. -/
theorem mersenne_merge_29_mod_64_gap_three (q : ℕ) :
    T^[29 + 64 * q + 8] (2 ^ (29 + 64 * q) - 1) =
      T^[29 + 64 * q + 3 + 8] (2 ^ (29 + 64 * q + 3) - 1) :=
  mersenne_merge_of_class 5 29 8 3 (by omega) (by decide +kernel) (by decide +kernel) q

theorem three_pow_succ_sub_one (r : ℕ) : 3 ^ (r + 1) - 1 = 3 * (3 ^ r - 1) + 2 := by
  have hp : 0 < 3 ^ r := by positivity
  rw [pow_succ]
  omega

/-- If the class of the escape value `3^r - 1` merges within `a + 3` steps, every core
`2^L - 1` with `L ≡ r (mod 2^(a+1))`, `L ≥ r`, merges with `2^(L+1) - 1`. -/
theorem mersenne_merge_of_classMerge (a r : ℕ) (h : ClassMerge (a + 3) (3 ^ r - 1)) (q : ℕ) :
    T^[r + 2 ^ (a + 1) * q + (a + 3)] (2 ^ (r + 2 ^ (a + 1) * q) - 1) =
      T^[r + 2 ^ (a + 1) * q + 1 + (a + 3)] (2 ^ (r + 2 ^ (a + 1) * q + 1) - 1) := by
  obtain ⟨h1, h2⟩ := h
  rw [← three_pow_succ_sub_one] at h1 h2
  exact mersenne_merge_of_class a r (a + 3) 1 le_rfl h1 h2 q

/-- Whether the escape value `3^L - 1` lies in a class merging within `a + 3` steps depends
only on `L mod 2^(a+1)`. -/
theorem classMerge_mersenne_periodic (a L q : ℕ) :
    ClassMerge (a + 3) (3 ^ (L + 2 ^ (a + 1) * q) - 1) ↔ ClassMerge (a + 3) (3 ^ L - 1) := by
  obtain ⟨w, hw⟩ := three_pow_period a q
  have hp : 0 < 3 ^ L := by positivity
  have h3 : 3 ^ (L + 2 ^ (a + 1) * q) = 3 ^ L + 2 ^ (a + 3) * (3 ^ L * w) := by
    rw [pow_add, hw]
    ring
  have e : 3 ^ (L + 2 ^ (a + 1) * q) - 1 = (3 ^ L - 1) + 2 ^ (a + 3) * (3 ^ L * w) := by omega
  rw [e]
  exact classMerge_add (a + 3) _ _

/-- Number of residues `L mod 2^(a+1)` whose cores are certified to merge with their
successor within `a + 3` post-escape steps. -/
def mersenneCertified (a : ℕ) : ℕ :=
  ((Finset.range (2 ^ (a + 1))).filter fun r => ClassMerge (a + 3) (3 ^ r - 1)).card

/-- The certified exponents have exact density `mersenneCertified a / 2^(a+1)`. -/
theorem mersenne_certified_density (a M : ℕ) :
    ((Finset.range (2 ^ (a + 1) * M)).filter fun L => ClassMerge (a + 3) (3 ^ L - 1)).card =
      mersenneCertified a * M :=
  card_filter_periodic (2 ^ (a + 1)) (fun L => ClassMerge (a + 3) (3 ^ L - 1)) (fun x => by
    rw [Nat.add_comm (2 ^ (a + 1)) x, show x + 2 ^ (a + 1) = x + 2 ^ (a + 1) * 1 by ring]
    exact classMerge_mersenne_periodic a x 1) M

/-- **Census of Mersenne merge classes.**  Modulo `2, 4, 8, 16, 32` exactly the odd exponents
are certified (no even family exists below modulus `64`); modulo `64, 128, 256, 512, 1024`
the counts are `33, 67, 136, 275, 554`. -/
theorem mersenne_certified_table :
    mersenneCertified 0 = 1 ∧ mersenneCertified 1 = 2 ∧ mersenneCertified 2 = 4 ∧
      mersenneCertified 3 = 8 ∧ mersenneCertified 4 = 16 ∧ mersenneCertified 5 = 33 ∧
      mersenneCertified 6 = 67 ∧ mersenneCertified 7 = 136 ∧ mersenneCertified 8 = 275 ∧
      mersenneCertified 9 = 554 := by
  decide +kernel

/-- The cycle `2 → 1 → 2`. -/
theorem iterate_one_two : ∀ v : ℕ,
    (T^[v] 2 = 2 - v % 2 ∧ oddCount v 2 = v / 2) ∧
      (T^[v] 1 = 1 + v % 2 ∧ oddCount v 1 = (v + 1) / 2)
  | 0 => ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  | v + 1 => by
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := iterate_one_two v
    have T2 : T 2 = 1 := rfl
    have T1 : T 1 = 2 := rfl
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [Function.iterate_succ_apply, T2, b1]
      omega
    · simp only [oddCount]
      rw [T2, b2]
      omega
    · rw [Function.iterate_succ_apply, T1, a1]
      omega
    · simp only [oddCount]
      rw [T1, a2]
      omega

/-- While `x = 2^v u` halves `v` times, `3 x + 2` shadows the cycle `2 → 1 → 2` and gains
`⌊v/2⌋` factors of three. -/
theorem pair_after_crash (v u : ℕ) :
    T^[v] (3 * (2 ^ v * u) + 2) = 3 ^ (v / 2 + 1) * u + (2 - v % 2) := by
  obtain ⟨⟨a1, a2⟩, -⟩ := iterate_one_two v
  rw [show 3 * (2 ^ v * u) + 2 = 2 + 2 ^ v * (3 * u) by ring, shadow_tracking, a1, a2, pow_succ]
  ring

/-- **Why even `L` do not merge quickly.**  For even `L > 0` put `v = 2 + v₂(L)`.  When the
core `2^L - 1` finishes its crash on the odd number `u = T^(L+v)(2^L - 1)`, its neighbour
`2^(L+1) - 1` sits exactly at `3^(v/2+1) u + (2 - v mod 2)`: the pair has affine height
`3^(v/2+1) ≥ 9` (`9 u + 1` for `L ≡ 2 (mod 4)`, `27 u + 2` for `L ≡ 4 (mod 8)`,
`27 u + 1` for `L ≡ 8 (mod 16)`, …), not the height `1` needed for a merge. -/
theorem mersenne_even_post_crash_relation (L : ℕ) (hL : 0 < L) (he : L % 2 = 0) :
    T^[L + 1 + (2 + padicVal 2 L)] (2 ^ (L + 1) - 1) =
      3 ^ ((2 + padicVal 2 L) / 2 + 1) * T^[L + (2 + padicVal 2 L)] (2 ^ L - 1) +
        (2 - (2 + padicVal 2 L) % 2) := by
  have hp : 0 < 3 ^ L := by positivity
  obtain ⟨u, hu⟩ : 2 ^ (2 + padicVal 2 L) ∣ 3 ^ L - 1 := by
    rw [← v2_three_pow_sub_one_even hL he]
    exact Collatz.Theory.pow_padicVal_dvd (by omega) _
  have e1 : T^[L + (2 + padicVal 2 L)] (2 ^ L - 1) = u := by
    rw [iterate_after, mersenne_escape, hu, T_iterate_two_pow_mul]
  have e2 : 3 ^ (L + 1) - 1 = 3 * (2 ^ (2 + padicVal 2 L) * u) + 2 := by
    rw [pow_succ, ← hu]
    omega
  rw [iterate_after, mersenne_escape, e2, e1, pair_after_crash]

/-- **The first odd step after the crash, in closed form.**  For even `L > 0` and
`v = 2 + v₂(L)`: `T^(L+v+1)(2^L - 1) = (3^(L+1) + 2^v - 3) / 2^(v+1)`. -/
theorem mersenne_even_post_crash_step (L : ℕ) (hL : 0 < L) (he : L % 2 = 0) :
    T^[L + (2 + padicVal 2 L) + 1] (2 ^ L - 1) =
      (3 ^ (L + 1) + 2 ^ (2 + padicVal 2 L) - 3) / 2 ^ (2 + padicVal 2 L + 1) := by
  have hp : 0 < 3 ^ L := by positivity
  obtain ⟨-, -, c3⟩ := mersenne_crash_even L hL he
  obtain ⟨u, hu⟩ : 2 ^ (2 + padicVal 2 L) ∣ 3 ^ L - 1 := by
    rw [← v2_three_pow_sub_one_even hL he]
    exact Collatz.Theory.pow_padicVal_dvd (by omega) _
  have e1 : T^[L + (2 + padicVal 2 L)] (2 ^ L - 1) = u := by
    rw [iterate_after, mersenne_escape, hu, T_iterate_two_pow_mul]
  rw [e1] at c3
  have e2 : 3 ^ (L + 1) + 2 ^ (2 + padicVal 2 L) - 3 =
      2 ^ (2 + padicVal 2 L) * (3 * u + 1) := by
    have e3 : 2 ^ (2 + padicVal 2 L) * (3 * u + 1) =
        3 * (2 ^ (2 + padicVal 2 L) * u) + 2 ^ (2 + padicVal 2 L) := by ring
    rw [pow_succ]
    omega
  rw [iterate_after (L + (2 + padicVal 2 L)) 1, e1, e2, pow_succ, ← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel_left _ (by positivity)]
  exact T_odd c3

/-- **`L ≡ 2 (mod 4)`, the first four post-escape steps.**  Three halvings to the odd number
`(3^L - 1) / 8`, then one odd step to `(3^(L+1) + 5) / 16`. -/
theorem mersenne_two_mod_four_post_crash (L : ℕ) (h : L % 4 = 2) :
    T^[L + 3] (2 ^ L - 1) = (3 ^ L - 1) / 8 ∧ T^[L + 3] (2 ^ L - 1) % 2 = 1 ∧
      T^[L + 4] (2 ^ L - 1) = (3 ^ (L + 1) + 5) / 16 := by
  have hv : padicVal 2 L = 1 :=
    Collatz.Theory.padicVal_eq_of_factor (u := L / 2) (by omega) (by omega) (by omega)
      (by omega)
  obtain ⟨c1, -, c3⟩ := mersenne_crash_even L (by omega) (by omega)
  have s := mersenne_even_post_crash_step L (by omega) (by omega)
  rw [hv] at c1 c3 s
  have hp : 0 < 3 ^ L := by positivity
  have e : 3 ^ (L + 1) + 2 ^ (2 + 1) - 3 = 3 ^ (L + 1) + 5 := by omega
  rw [e] at s
  exact ⟨c1 3 (by omega), c3, s⟩

/-! ### Sign-blindness: the `3n - 1` control -/

/-- The integer shortcut map of `3n + d`. -/
def Tz (d n : ℤ) : ℤ := if n % 2 = 0 then n / 2 else (3 * n + d) / 2

theorem Tz_natCast (n : ℕ) : Tz 1 (n : ℤ) = (T n : ℤ) := by
  unfold Tz T
  split_ifs <;> omega

theorem Tz_iterate_natCast : ∀ (t n : ℕ), (Tz 1)^[t] (n : ℤ) = (T^[t] n : ℤ)
  | 0, _ => rfl
  | t + 1, n => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Tz_natCast,
      Tz_iterate_natCast t]

/-- `3n - d` is `3n + d` read on the negated integers (`d` odd). -/
theorem Tz_neg (d n : ℤ) (hd : d % 2 = 1) : Tz (-d) (-n) = -Tz d n := by
  unfold Tz
  split_ifs <;> omega

theorem Tz_iterate_neg (d : ℤ) (hd : d % 2 = 1) :
    ∀ (t : ℕ) (n : ℤ), (Tz (-d))^[t] (-n) = -(Tz d)^[t] n
  | 0, _ => rfl
  | t + 1, n => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Tz_neg d n hd,
      Tz_iterate_neg d hd t]

/-- **Affine coalescence is sign-blind.**  The pair `(x, 3 x - 2)` merges at step `s` under
`3n - 1` exactly when the pair `(-x, 3 (-x) + 2)` merges at step `s` under `3n + 1`. -/
theorem affine_pair_sign_blind (s : ℕ) (x : ℤ) :
    (Tz (-1))^[s] x = (Tz (-1))^[s] (3 * x - 2) ↔
      (Tz 1)^[s] (-x) = (Tz 1)^[s] (3 * (-x) + 2) := by
  have h1 := Tz_iterate_neg 1 (by decide) s (-x)
  have h2 := Tz_iterate_neg 1 (by decide) s (3 * (-x) + 2)
  rw [neg_neg] at h1
  rw [show -(3 * (-x) + 2) = 3 * x - 2 by ring] at h2
  rw [h1, h2]
  exact neg_inj

/-! ## 3. Pillar 3: every parity word is a prefix of an orbit that reaches `1` -/

/-- `Follows w n`: the first `w.length` parities of the shortcut orbit of `n` are `w`
(`true` = odd step, `false` = even step). -/
def Follows : List Bool → ℕ → Prop
  | [], _ => True
  | b :: w, n => (n % 2 = 1 ↔ b = true) ∧ Follows w (T n)

/-- `Follows` unfolded: the `i`-th iterate is odd exactly when the `i`-th letter is `true`. -/
theorem follows_iff : ∀ (w : List Bool) (n : ℕ),
    Follows w n ↔ ∀ (i : ℕ) (h : i < w.length), (T^[i] n % 2 = 1 ↔ w[i] = true)
  | [], n => by simp [Follows]
  | b :: w, n => by
    simp only [Follows, follows_iff w (T n)]
    constructor
    · rintro ⟨h0, hs⟩ i hi
      rcases i with _ | i
      · simpa using h0
      · simpa using hs i (by simpa using hi)
    · intro h
      have h0 := h 0 (by simp)
      rw [List.getElem_cons_zero] at h0
      refine ⟨h0, fun i hi => ?_⟩
      have hi' := h (i + 1) (by simpa using hi)
      rwa [List.getElem_cons_succ] at hi'

/-- Followers of a word form a union of classes modulo `2^(length)`. -/
theorem follows_shadow : ∀ (w : List Bool) (n m : ℕ),
    Follows w n → Follows w (n + 2 ^ w.length * m)
  | [], _, _, _ => trivial
  | b :: w, n, m, h => by
    have e : n + 2 ^ (b :: w).length * m = n + 2 * (2 ^ w.length * m) := by
      rw [List.length_cons]
      ring
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [show (n + 2 * (2 ^ w.length * m)) % 2 = n % 2 by omega]
      exact h.1
    · rw [T_add_two_mul,
        show 3 ^ (n % 2) * (2 ^ w.length * m) = 2 ^ w.length * (3 ^ (n % 2) * m) by ring]
      exact follows_shadow w (T n) _ h.2

/-- A follower of `w` makes exactly `w.count true` odd steps. -/
theorem oddCount_of_follows : ∀ (w : List Bool) (n : ℕ),
    Follows w n → oddCount w.length n = w.count true
  | [], _, _ => rfl
  | b :: w, n, h => by
    have ih := oddCount_of_follows w (T n) h.2
    have hb := h.1
    simp only [List.length_cons, oddCount, ih]
    cases b
    · have h0 : n % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
        · exact h0
        · exact absurd (hb.1 h1) (by decide)
      simp [h0]
    · have h1 : n % 2 = 1 := hb.2 rfl
      simp [h1]
      omega

theorem four_pow_mod_three (L : ℕ) : ∃ t, 4 ^ L = 3 * t + 1 := by
  induction L with
  | zero => exact ⟨0, rfl⟩
  | succ L ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨4 * t + 1, by rw [pow_succ, ht]; ring⟩

/-- Every finite parity word is followed by some natural number (Terras). -/
theorem exists_follower : ∀ w : List Bool, ∃ c, Follows w c
  | [] => ⟨0, trivial⟩
  | false :: w => by
    obtain ⟨c, hc⟩ := exists_follower w
    refine ⟨2 * c, ⟨fun h => by omega, fun h => Bool.noConfusion h⟩, ?_⟩
    rw [T_even (by omega), Nat.mul_div_cancel_left _ (by omega)]
    exact hc
  | true :: w => by
    obtain ⟨c, hc⟩ := exists_follower w
    obtain ⟨t, ht⟩ := four_pow_mod_three w.length
    have h4 : (4 : ℕ) ^ w.length = 2 ^ w.length * 2 ^ w.length := mul_pow 2 2 w.length
    have e : T (2 * (c + t * (2 + 2 * c)) + 1) =
        c + 2 ^ w.length * ((2 + 2 * c) * 2 ^ w.length) := by
      rw [T_odd (by omega),
        show 2 ^ w.length * ((2 + 2 * c) * 2 ^ w.length) =
          (2 + 2 * c) * (2 ^ w.length * 2 ^ w.length) by ring, ← h4, ht,
        show (2 + 2 * c) * (3 * t + 1) = 3 * (t * (2 + 2 * c)) + 2 + 2 * c by ring]
      omega
    refine ⟨2 * (c + t * (2 + 2 * c)) + 1, ⟨fun _ => rfl, fun _ => by omega⟩, ?_⟩
    rw [e]
    exact follows_shadow w c _ hc

theorem T_mod_three (n : ℕ) (h : n % 3 ≠ 0 ∨ n % 2 = 1) : T n % 3 ≠ 0 := by
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
  · rw [T_even h2]
    omega
  · rw [T_odd h2]
    omega

theorem iterate_mod_three : ∀ (t n : ℕ), n % 3 ≠ 0 → T^[t] n % 3 ≠ 0
  | 0, _, h => h
  | t + 1, n, h => by
    rw [Function.iterate_succ_apply]
    exact iterate_mod_three t (T n) (T_mod_three n (Or.inl h))

/-- After at least one odd step the state is prime to `3`. -/
theorem iterate_mod_three_of_oddCount : ∀ (t n : ℕ), 0 < oddCount t n → T^[t] n % 3 ≠ 0
  | 0, _, h => by simp [oddCount] at h
  | t + 1, n, h => by
    rw [Function.iterate_succ_apply]
    rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
    · apply iterate_mod_three_of_oddCount t (T n)
      simp only [oddCount] at h
      omega
    · exact iterate_mod_three t (T n) (T_mod_three n (Or.inr h2))

/-- **Powers of two hit every admissible class modulo `3^K`** (Theory T1: `2` is a primitive
root modulo `3^K`).  If `K = 0` or `3 ∤ y`, some power `2^N` equals `y + 3^K m` with `m` as
large as we please. -/
theorem exists_two_pow_cong (K y B : ℕ) (hy : 0 < K → y % 3 ≠ 0) :
    ∃ N m, 2 ^ N = y + 3 ^ K * m ∧ B ≤ m := by
  rcases Nat.eq_zero_or_pos K with h0 | hK
  · subst h0
    have h := Nat.lt_two_pow_self (n := y + B)
    exact ⟨y + B, 2 ^ (y + B) - y, by omega, by omega⟩
  · have h3 : y % 3 = 1 ∨ y % 3 = 2 := by
      have := hy hK
      omega
    have hgcd : Nat.gcd y 3 = 1 := by
      rw [Nat.gcd_comm, Nat.gcd_rec]
      rcases h3 with h | h <;> rw [h] <;> decide
    obtain ⟨e, -, he⟩ := Collatz.Theory.two_generates_mod_pow_three (k := K) (c := y) hK hgcd
    have hper : 2 ^ (2 * 3 ^ (K - 1)) % 3 ^ K = 1 :=
      (Collatz.Theory.two_pow_mod_pow_three_eq_one_iff hK).2 (Nat.dvd_refl _)
    have hd : 1 ≤ 2 * 3 ^ (K - 1) := by
      have : 0 < 3 ^ (K - 1) := by positivity
      omega
    have hM : 1 < 3 ^ K := Nat.one_lt_pow (by omega) (by omega)
    have h1 : (2 ^ (2 * 3 ^ (K - 1))) ^ (y + 3 ^ K * B) % 3 ^ K = 1 := by
      rw [Nat.pow_mod, hper, one_pow, Nat.mod_eq_of_lt hM]
    have hmod : 2 ^ (e + 2 * 3 ^ (K - 1) * (y + 3 ^ K * B)) % 3 ^ K = y % 3 ^ K := by
      rw [pow_add, pow_mul, Nat.mul_mod, h1, mul_one, Nat.mod_mod, he]
    have hbig : y + 3 ^ K * B < 2 ^ (e + 2 * 3 ^ (K - 1) * (y + 3 ^ K * B)) := by
      calc y + 3 ^ K * B < 2 ^ (y + 3 ^ K * B) := Nat.lt_two_pow_self
        _ ≤ 2 ^ (e + 2 * 3 ^ (K - 1) * (y + 3 ^ K * B)) :=
          Nat.pow_le_pow_right (by omega)
            (le_trans (Nat.le_mul_of_pos_left _ hd) (Nat.le_add_left _ _))
    obtain ⟨m, hm⟩ : 3 ^ K ∣ 2 ^ (e + 2 * 3 ^ (K - 1) * (y + 3 ^ K * B)) - y :=
      Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod)
    refine ⟨e + 2 * 3 ^ (K - 1) * (y + 3 ^ K * B), m, by omega, ?_⟩
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left (a := 3 ^ K) (by omega))

/-- **General word collapse, with a floor.**  For every finite parity word `w` and every `M`
there is `n₀ ≥ M`, `n₀ > 0`, whose first `w.length` shortcut steps follow `w`, which then sits
*exactly* on a power of two, and which therefore reaches `1` under the frozen map. -/
theorem every_word_reaches_one_above (w : List Bool) (M : ℕ) :
    ∃ n₀ N : ℕ, M ≤ n₀ ∧ 0 < n₀ ∧ Follows w n₀ ∧ T^[w.length] n₀ = 2 ^ N ∧
      ∃ t, Collatz.iter t n₀ = 1 := by
  obtain ⟨c, hc⟩ := exists_follower w
  obtain ⟨N, m, hN, hm⟩ := exists_two_pow_cong (oddCount w.length c) (T^[w.length] c) (M + 1)
    (iterate_mod_three_of_oddCount _ _)
  have hT : T^[w.length] (c + 2 ^ w.length * m) = 2 ^ N := by rw [shadow_tracking, hN]
  have hpos : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
  have hge : M + 1 ≤ c + 2 ^ w.length * m :=
    calc M + 1 ≤ m := hm
      _ = 1 * m := (one_mul m).symm
      _ ≤ 2 ^ w.length * m := Nat.mul_le_mul_right m hpos
      _ ≤ c + 2 ^ w.length * m := Nat.le_add_left _ _
  refine ⟨c + 2 ^ w.length * m, N, by omega, by omega, follows_shadow w c m hc, hT, ?_⟩
  obtain ⟨k, -, hk⟩ := T_iterate_eq_iter (w.length + N) (c + 2 ^ w.length * m)
  rw [iterate_after, hT, T_iterate_two_pow] at hk
  exact ⟨k, hk.symm⟩

/-- **General Word Collapse Theorem.**  Every finite parity word is the itinerary prefix of a
positive integer that reaches `1`. -/
theorem every_word_reaches_one (w : List Bool) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ Follows w n₀ ∧ ∃ t, Collatz.iter t n₀ = 1 := by
  obtain ⟨n₀, N, -, hpos, hf, -, ht⟩ := every_word_reaches_one_above w 0
  exact ⟨n₀, hpos, hf, ht⟩

/-! ## 4. Pillar 3: the counting form of the horizon wall -/

theorem three_pow_mod_two (K : ℕ) : 3 ^ K % 2 = 1 := by
  rw [Nat.pow_mod]
  simp

theorem oddCount_succ_split (B n : ℕ) : oddCount (B + 1) n = oddCount B n + T^[B] n % 2 := by
  rw [oddCount_add B 1]
  rfl

/-- Adding `2^B` flips the parity of the `B`-th iterate and nothing before it. -/
theorem oddCount_succ_shift (B n : ℕ) :
    oddCount (B + 1) (n + 2 ^ B) = oddCount B n + (1 - T^[B] n % 2) := by
  have h := shadow_tracking B n 1
  have h' := oddCount_shadow B n 1
  simp only [mul_one] at h h'
  have h3 := three_pow_mod_two (oddCount B n)
  rw [oddCount_succ_split, h', h]
  omega

/-- **Terras' theorem as a generating function.**
`∑_{n < 2^B} a^K(n) b^(B - K(n)) = (a + b)^B`, where `K(n)` counts the odd steps among the
first `B` steps of `n`. -/
theorem oddCount_gf (a b : ℕ) : ∀ B : ℕ,
    ∑ n ∈ Finset.range (2 ^ B), a ^ oddCount B n * b ^ (B - oddCount B n) = (a + b) ^ B
  | 0 => by simp [oddCount]
  | B + 1 => by
    have step : ∀ n ∈ Finset.range (2 ^ B),
        a ^ oddCount (B + 1) n * b ^ (B + 1 - oddCount (B + 1) n) +
          a ^ oddCount (B + 1) (2 ^ B + n) * b ^ (B + 1 - oddCount (B + 1) (2 ^ B + n)) =
        a ^ oddCount B n * b ^ (B - oddCount B n) * (a + b) := by
      intro n _
      have hle := oddCount_le B n
      rw [Nat.add_comm (2 ^ B) n, oddCount_succ_split, oddCount_succ_shift]
      rcases Nat.mod_two_eq_zero_or_one (T^[B] n) with h | h
      · rw [h, show B + 1 - (oddCount B n + 0) = (B - oddCount B n) + 1 by omega,
          show oddCount B n + (1 - 0) = oddCount B n + 1 from rfl,
          show B + 1 - (oddCount B n + 1) = B - oddCount B n by omega, Nat.add_zero]
        ring
      · rw [h, show oddCount B n + (1 - 1) = oddCount B n from rfl,
          show B + 1 - (oddCount B n + 1) = B - oddCount B n by omega,
          show B + 1 - oddCount B n = (B - oddCount B n) + 1 by omega]
        ring
    rw [pow_succ 2 B, Nat.mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl step, ← Finset.sum_mul, oddCount_gf a b B, pow_succ]

/-- **Terras' theorem, counting form.**  Exactly `C(B, k)` of the `n < 2^B` make `k` odd steps
among their first `B` steps. -/
theorem card_oddCount_eq : ∀ (B k : ℕ),
    ((Finset.range (2 ^ B)).filter (fun n => oddCount B n = k)).card = B.choose k
  | 0, k => by
    rcases k with _ | k <;> simp [oddCount]
  | B + 1, k => by
    have step : ∀ n ∈ Finset.range (2 ^ B),
        (if oddCount (B + 1) n = k then 1 else 0) +
          (if oddCount (B + 1) (2 ^ B + n) = k then 1 else 0) =
        (if oddCount B n = k then 1 else 0) + (if oddCount B n + 1 = k then 1 else 0) := by
      intro n _
      rw [Nat.add_comm (2 ^ B) n, oddCount_succ_split, oddCount_succ_shift]
      rcases Nat.mod_two_eq_zero_or_one (T^[B] n) with h | h
      · rw [h]
        rfl
      · rw [h]
        exact Nat.add_comm _ _
    rw [Finset.card_filter, pow_succ 2 B, Nat.mul_two, Finset.sum_range_add,
      ← Finset.sum_add_distrib, Finset.sum_congr rfl step, Finset.sum_add_distrib,
      ← Finset.card_filter, ← Finset.card_filter, card_oddCount_eq B k]
    rcases k with _ | k
    · simp
    · have e : (Finset.range (2 ^ B)).filter (fun n => oddCount B n + 1 = k + 1) =
          (Finset.range (2 ^ B)).filter (fun n => oddCount B n = k) :=
        Finset.filter_congr fun n _ => by omega
      rw [e, card_oddCount_eq B k, Nat.choose_succ_succ, Nat.add_comm]

theorem pow_mix_le (a b : ℕ) (hab : b ≤ a) {i j n : ℕ} (hij : i ≤ j) (hjn : j ≤ n) :
    a ^ i * b ^ (n - i) ≤ a ^ j * b ^ (n - j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [show n - i = d + (n - (i + d)) by omega, pow_add a i d, pow_add b d]
  calc a ^ i * (b ^ d * b ^ (n - (i + d))) ≤ a ^ i * (a ^ d * b ^ (n - (i + d))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hab d))
    _ = a ^ i * a ^ d * b ^ (n - (i + d)) := by ring

/-- **Chernoff bound from the generating function.**  If every `n ∈ S ⊆ [0, 2^B)` makes at
least `k₀` odd steps in its first `B` steps, then `|S| a^k₀ b^(B - k₀) ≤ (a + b)^B` for all
weights `a ≥ b`. -/
theorem card_mul_le_of_oddCount_ge (B k₀ a b : ℕ) (hab : b ≤ a) (S : Finset ℕ)
    (hS : S ⊆ Finset.range (2 ^ B)) (hk : ∀ n ∈ S, k₀ ≤ oddCount B n) :
    S.card * (a ^ k₀ * b ^ (B - k₀)) ≤ (a + b) ^ B :=
  calc S.card * (a ^ k₀ * b ^ (B - k₀)) = S.card • (a ^ k₀ * b ^ (B - k₀)) :=
        (smul_eq_mul _ _).symm
    _ ≤ ∑ n ∈ S, a ^ oddCount B n * b ^ (B - oddCount B n) :=
        Finset.card_nsmul_le_sum S _ _ fun n hn =>
          pow_mix_le a b hab (hk n hn) (oddCount_le B n)
    _ ≤ ∑ n ∈ Finset.range (2 ^ B), a ^ oddCount B n * b ^ (B - oddCount B n) :=
        Finset.sum_le_sum_of_subset hS
    _ = (a + b) ^ B := oddCount_gf a b B

/-- **Exponential decay from an odd-step ratio.**  If every `n ∈ S ⊆ [0, 2^B)` has
`K(n) / B ≥ p / q`, then `|S|^q (a^p b^(q-p))^B ≤ ((a + b)^q)^B` for all weights `a ≥ b`. -/
theorem card_pow_le_of_ratio (B p q a b : ℕ) (hq : 0 < q) (hpq : p ≤ q) (hab : b ≤ a)
    (S : Finset ℕ) (hS : S ⊆ Finset.range (2 ^ B))
    (hk : ∀ n ∈ S, p * B ≤ q * oddCount B n) :
    S.card ^ q * (a ^ p * b ^ (q - p)) ^ B ≤ ((a + b) ^ q) ^ B := by
  have hdm := Nat.div_add_mod (p * B + q - 1) q
  have hml := Nat.mod_lt (p * B + q - 1) hq
  have h1 : p * B ≤ q * ((p * B + q - 1) / q) := by omega
  have h2 : ∀ n ∈ S, (p * B + q - 1) / q ≤ oddCount B n := fun n hn => by
    have h := hk n hn
    have e : (oddCount B n + 1) * q = q * oddCount B n + q := by ring
    have hlt : (p * B + q - 1) / q < oddCount B n + 1 :=
      (Nat.div_lt_iff_lt_mul hq).2 (by omega)
    omega
  have h3 : (p * B + q - 1) / q ≤ B := by
    have h := Nat.mul_le_mul_right B hpq
    have e : (B + 1) * q = q * B + q := by ring
    have hlt : (p * B + q - 1) / q < B + 1 := (Nat.div_lt_iff_lt_mul hq).2 (by omega)
    omega
  have main := card_mul_le_of_oddCount_ge B ((p * B + q - 1) / q) a b hab S hS h2
  have ea : ∀ k : ℕ, (a ^ k) ^ q = a ^ (q * k) := fun k => by rw [← pow_mul, Nat.mul_comm]
  have eb : (b ^ (B - (p * B + q - 1) / q)) ^ q = b ^ (q * B - q * ((p * B + q - 1) / q)) := by
    rw [← pow_mul, Nat.mul_comm, Nat.mul_sub]
  calc S.card ^ q * (a ^ p * b ^ (q - p)) ^ B
      = S.card ^ q * (a ^ (p * B) * b ^ (q * B - p * B)) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, Nat.sub_mul]
    _ ≤ S.card ^ q * (a ^ (q * ((p * B + q - 1) / q)) *
          b ^ (q * B - q * ((p * B + q - 1) / q))) :=
        Nat.mul_le_mul_left _ (pow_mix_le a b hab h1 (Nat.mul_le_mul_left q h3))
    _ = (S.card * (a ^ ((p * B + q - 1) / q) * b ^ (B - (p * B + q - 1) / q))) ^ q := by
        rw [mul_pow, mul_pow, ea, eb]
    _ ≤ ((a + b) ^ B) ^ q := Nat.pow_le_pow_left main q
    _ = ((a + b) ^ q) ^ B := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]

/-- **Growth with a floor.**  If the first `t` states of `n` are all `≥ m`, then
`2^t m^K T^t(n) ≤ (3 m + 1)^K n`: each odd step multiplies by at most `(3 m + 1) / (2 m)`. -/
theorem growth_with_floor (m : ℕ) : ∀ (t n : ℕ), (∀ s < t, m ≤ T^[s] n) →
    2 ^ t * m ^ oddCount t n * T^[t] n ≤ (3 * m + 1) ^ oddCount t n * n
  | 0, n, _ => by simp [oddCount]
  | t + 1, n, h => by
    have ih := growth_with_floor m t (T n) (fun s hs => by
      have h' := h (s + 1) (by omega)
      rwa [Function.iterate_succ_apply] at h')
    have hn : m ≤ n := h 0 (by omega)
    rw [Function.iterate_succ_apply]
    simp only [oddCount]
    rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
    · rw [h2, Nat.zero_add]
      have hT : 2 * T n = n := by
        rw [T_even h2]
        omega
      calc 2 ^ (t + 1) * m ^ oddCount t (T n) * T^[t] (T n)
          = 2 * (2 ^ t * m ^ oddCount t (T n) * T^[t] (T n)) := by ring
        _ ≤ 2 * ((3 * m + 1) ^ oddCount t (T n) * T n) := Nat.mul_le_mul_left 2 ih
        _ = (3 * m + 1) ^ oddCount t (T n) * (2 * T n) := by ring
        _ = (3 * m + 1) ^ oddCount t (T n) * n := by rw [hT]
    · rw [h2]
      have hT : 2 * T n = 3 * n + 1 := by
        rw [T_odd h2]
        omega
      have hstep : m * (3 * n + 1) ≤ (3 * m + 1) * n := by
        have e1 : m * (3 * n + 1) = 3 * (m * n) + m := by ring
        have e2 : (3 * m + 1) * n = 3 * (m * n) + n := by ring
        omega
      calc 2 ^ (t + 1) * m ^ (1 + oddCount t (T n)) * T^[t] (T n)
          = 2 * m * (2 ^ t * m ^ oddCount t (T n) * T^[t] (T n)) := by ring
        _ ≤ 2 * m * ((3 * m + 1) ^ oddCount t (T n) * T n) := Nat.mul_le_mul_left _ ih
        _ = (3 * m + 1) ^ oddCount t (T n) * (m * (2 * T n)) := by ring
        _ = (3 * m + 1) ^ oddCount t (T n) * (m * (3 * n + 1)) := by rw [hT]
        _ ≤ (3 * m + 1) ^ oddCount t (T n) * ((3 * m + 1) * n) :=
          Nat.mul_le_mul_left _ hstep
        _ = (3 * m + 1) ^ (1 + oddCount t (T n)) * n := by ring

/-- **Terras survivors:** the `3 ≤ n < 2^B` whose first `B` shortcut steps never go below `n`.
(`n = 0, 1` survive trivially for ever, `n = 2` never does.) -/
def survivors (B : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ B)).filter fun n => 3 ≤ n ∧ ∀ t ≤ B, n ≤ T^[t] n

/-- **Coefficient survivors:** the `n < 2^B` whose first `B` steps have multiplier
`3^K / 2^B ≥ 1`, i.e. odd-step count `K ≥ B / log₂ 3`. -/
def coefficientSurvivors (B : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ B)).filter fun n => 2 ^ B ≤ 3 ^ oddCount B n

/-- A survivor's multiplier: `2^B 3^K ≤ 10^K`. -/
theorem survivor_coefficient {B n : ℕ} (h3 : 3 ≤ n) (h : ∀ t ≤ B, n ≤ T^[t] n) :
    2 ^ B * 3 ^ oddCount B n ≤ 10 ^ oddCount B n := by
  have g : 2 ^ B * 3 ^ oddCount B n * T^[B] n ≤ 10 ^ oddCount B n * n :=
    growth_with_floor 3 B n fun s hs => le_trans h3 (h s (by omega))
  exact Nat.le_of_mul_le_mul_right (le_trans (Nat.mul_le_mul_left _ (h B le_rfl)) g) (by omega)

/-- A survivor makes at least `4 B / 7` odd steps. -/
theorem survivor_oddCount {B n : ℕ} (h3 : 3 ≤ n) (h : ∀ t ≤ B, n ≤ T^[t] n) :
    4 * B ≤ 7 * oddCount B n := by
  have c := survivor_coefficient h3 h
  have h1 : (2 ^ B * 3 ^ oddCount B n) ^ 4 ≤ (10 ^ oddCount B n) ^ 4 := Nat.pow_le_pow_left c 4
  have h2 : (10 ^ oddCount B n) ^ 4 ≤ 2 ^ (7 * oddCount B n) * 3 ^ (4 * oddCount B n) := by
    rw [← pow_mul, Nat.mul_comm (oddCount B n) 4, pow_mul 10 4, pow_mul 2 7, pow_mul 3 4,
      ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) _
  have h4 : 2 ^ (4 * B) * 3 ^ (4 * oddCount B n) ≤
      2 ^ (7 * oddCount B n) * 3 ^ (4 * oddCount B n) := by
    calc 2 ^ (4 * B) * 3 ^ (4 * oddCount B n) = (2 ^ B * 3 ^ oddCount B n) ^ 4 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm B 4, Nat.mul_comm (oddCount B n) 4]
      _ ≤ _ := le_trans h1 h2
  exact (Nat.pow_le_pow_iff_right (by omega)).1 (Nat.le_of_mul_le_mul_right h4 (by positivity))

/-- A coefficient survivor makes at least `5 B / 8` odd steps (`3^5 < 2^8`). -/
theorem coefficient_oddCount {B K : ℕ} (h : 2 ^ B ≤ 3 ^ K) : 5 * B ≤ 8 * K := by
  have h1 : (2 ^ B) ^ 5 ≤ (3 ^ K) ^ 5 := Nat.pow_le_pow_left h 5
  have h2 : (3 ^ K) ^ 5 ≤ 2 ^ (8 * K) := by
    rw [← pow_mul, Nat.mul_comm K 5, pow_mul 3 5, pow_mul 2 8]
    exact Nat.pow_le_pow_left (by norm_num) _
  have h3 : 2 ^ (5 * B) ≤ 2 ^ (8 * K) := by
    calc 2 ^ (5 * B) = (2 ^ B) ^ 5 := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ _ := le_trans h1 h2
  exact (Nat.pow_le_pow_iff_right (by omega)).1 h3

/-- **Counting form of the horizon wall (true survivors).**
`#survivors(B)^7 · 6912^B ≤ 823543^B`, i.e.
`(#survivors(B) / 2^B)^7 ≤ (823543 / 884736)^B`: the proportion of `n < 2^B` that stay `≥ n`
for `B` steps decays at least like `0.98982^B`. -/
theorem terras_survivors_exp_decay (B : ℕ) :
    (survivors B).card ^ 7 * 6912 ^ B ≤ 823543 ^ B := by
  have h := card_pow_le_of_ratio B 4 7 4 3 (by omega) (by omega) (by omega) (survivors B)
    (Finset.filter_subset _ _) fun n hn => by
      obtain ⟨-, h3, hs⟩ := Finset.mem_filter.1 hn
      exact survivor_oddCount h3 hs
  have e1 : (4 ^ 4 * 3 ^ (7 - 4) : ℕ) = 6912 := by norm_num
  have e2 : ((4 + 3) ^ 7 : ℕ) = 823543 := by norm_num
  rwa [e1, e2] at h

/-- **Counting form of the horizon wall (coefficient survivors).**
`#{n < 2^B : 3^K(n) ≥ 2^B}^8 · 84375^B ≤ 16777216^B`, i.e. the proportion of `n < 2^B` with
odd-step count `K > B / log₂ 3` is at most `(65536 / 84375)^(B/8) ≈ 0.96891^B`. -/
theorem coefficient_survivors_exp_decay (B : ℕ) :
    (coefficientSurvivors B).card ^ 8 * 84375 ^ B ≤ 16777216 ^ B := by
  have h := card_pow_le_of_ratio B 5 8 5 3 (by omega) (by omega) (by omega)
    (coefficientSurvivors B) (Finset.filter_subset _ _) fun n hn =>
      coefficient_oddCount (Finset.mem_filter.1 hn).2
  have e1 : (5 ^ 5 * 3 ^ (8 - 5) : ℕ) = 84375 := by norm_num
  have e2 : ((5 + 3) ^ 8 : ℕ) = 16777216 := by norm_num
  rwa [e1, e2] at h

end Collatz.Wave13B

/-! ## Axiom audit -/

#print axioms Collatz.Wave13B.T_even
#print axioms Collatz.Wave13B.T_odd
#print axioms Collatz.Wave13B.iter_add
#print axioms Collatz.Wave13B.T_eq_iter
#print axioms Collatz.Wave13B.T_iterate_eq_iter
#print axioms Collatz.Wave13B.iterate_after
#print axioms Collatz.Wave13B.oddCount_le
#print axioms Collatz.Wave13B.oddCount_add
#print axioms Collatz.Wave13B.T_add_two_mul
#print axioms Collatz.Wave13B.shadow_tracking
#print axioms Collatz.Wave13B.oddCount_shadow
#print axioms Collatz.Wave13B.shadow_parity
#print axioms Collatz.Wave13B.T_iterate_two_pow_mul
#print axioms Collatz.Wave13B.T_iterate_halving
#print axioms Collatz.Wave13B.T_iterate_two_pow
#print axioms Collatz.Wave13B.mersenne_shadow
#print axioms Collatz.Wave13B.mersenne_escape
#print axioms Collatz.Wave13B.nine_pow_mod_eight
#print axioms Collatz.Wave13B.three_pow_odd_mod_eight
#print axioms Collatz.Wave13B.v2_three_pow_sub_one_odd
#print axioms Collatz.Wave13B.v2_three_pow_sub_one_even
#print axioms Collatz.Wave13B.crash_exact
#print axioms Collatz.Wave13B.mersenne_crash
#print axioms Collatz.Wave13B.mersenne_crash_odd
#print axioms Collatz.Wave13B.mersenne_crash_even
#print axioms Collatz.Wave13B.mersenne_merge_odd
#print axioms Collatz.Wave13B.mersenne_odd_double_crash
#print axioms Collatz.Wave13B.three_pow_two_pow
#print axioms Collatz.Wave13B.one_add_mul_pow
#print axioms Collatz.Wave13B.three_pow_period
#print axioms Collatz.Wave13B.post_crash_residue
#print axioms Collatz.Wave13B.post_crash_mod_eight
#print axioms Collatz.Wave13B.second_crash_of_mod_eight
#print axioms Collatz.Wave13B.post_escape_parity_periodic
#print axioms Collatz.Wave13B.merge_persists
#print axioms Collatz.Wave13B.affine_pair_coalescence
#print axioms Collatz.Wave13B.affine_pair_merge_rigid
#print axioms Collatz.Wave13B.ClassMerge.merges
#print axioms Collatz.Wave13B.classMerge_add
#print axioms Collatz.Wave13B.classMerge_mono
#print axioms Collatz.Wave13B.periodic_shift
#print axioms Collatz.Wave13B.card_filter_periodic
#print axioms Collatz.Wave13B.merge_density_exact
#print axioms Collatz.Wave13B.mergeCount_table
#print axioms Collatz.Wave13B.first_level_merge
#print axioms Collatz.Wave13B.mersenne_merge_of_class
#print axioms Collatz.Wave13B.mersenne_merge_30_mod_64
#print axioms Collatz.Wave13B.mersenne_merge_78_mod_128
#print axioms Collatz.Wave13B.mersenne_merge_110_mod_256
#print axioms Collatz.Wave13B.mersenne_merge_198_mod_256
#print axioms Collatz.Wave13B.mersenne_merge_29_mod_64_gap_three
#print axioms Collatz.Wave13B.three_pow_succ_sub_one
#print axioms Collatz.Wave13B.mersenne_merge_of_classMerge
#print axioms Collatz.Wave13B.classMerge_mersenne_periodic
#print axioms Collatz.Wave13B.mersenne_certified_density
#print axioms Collatz.Wave13B.mersenne_certified_table
#print axioms Collatz.Wave13B.iterate_one_two
#print axioms Collatz.Wave13B.pair_after_crash
#print axioms Collatz.Wave13B.mersenne_even_post_crash_relation
#print axioms Collatz.Wave13B.mersenne_even_post_crash_step
#print axioms Collatz.Wave13B.mersenne_two_mod_four_post_crash
#print axioms Collatz.Wave13B.Tz_natCast
#print axioms Collatz.Wave13B.Tz_iterate_natCast
#print axioms Collatz.Wave13B.Tz_neg
#print axioms Collatz.Wave13B.Tz_iterate_neg
#print axioms Collatz.Wave13B.affine_pair_sign_blind
#print axioms Collatz.Wave13B.follows_iff
#print axioms Collatz.Wave13B.follows_shadow
#print axioms Collatz.Wave13B.oddCount_of_follows
#print axioms Collatz.Wave13B.four_pow_mod_three
#print axioms Collatz.Wave13B.exists_follower
#print axioms Collatz.Wave13B.T_mod_three
#print axioms Collatz.Wave13B.iterate_mod_three
#print axioms Collatz.Wave13B.iterate_mod_three_of_oddCount
#print axioms Collatz.Wave13B.exists_two_pow_cong
#print axioms Collatz.Wave13B.every_word_reaches_one_above
#print axioms Collatz.Wave13B.every_word_reaches_one
#print axioms Collatz.Wave13B.three_pow_mod_two
#print axioms Collatz.Wave13B.oddCount_succ_split
#print axioms Collatz.Wave13B.oddCount_succ_shift
#print axioms Collatz.Wave13B.oddCount_gf
#print axioms Collatz.Wave13B.card_oddCount_eq
#print axioms Collatz.Wave13B.pow_mix_le
#print axioms Collatz.Wave13B.card_mul_le_of_oddCount_ge
#print axioms Collatz.Wave13B.card_pow_le_of_ratio
#print axioms Collatz.Wave13B.growth_with_floor
#print axioms Collatz.Wave13B.survivor_coefficient
#print axioms Collatz.Wave13B.survivor_oddCount
#print axioms Collatz.Wave13B.coefficient_oddCount
#print axioms Collatz.Wave13B.terras_survivors_exp_decay
#print axioms Collatz.Wave13B.coefficient_survivors_exp_decay
