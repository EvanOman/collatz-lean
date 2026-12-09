import Collatz.Wave13.TwoSwitchCollisionsAndValleyForcing
import Collatz.Wave13.Wave13RedTeam

/-!
# Wave 14E: $g$-fold cyclotomic descent, kernel-certified SLP aperiodicity, and high-spread forcing

Three pillars extending Waves 12E, 13D, and 13E:

1. **$g$-fold cyclotomic descent & primitivity classification** (`geomSum`, `cyclotomicWord`,
   `gfold_cyclotomic_switch`, `gfold_cyclotomic_collision_iff`, `gfold_cyclotomic_divisor_descent`,
   `masked_cyclotomic_switch_diff`, `uniform_switch_primitivity_iff_of_coprime`,
   `masked_switch_primitivity_iff_of_coprime`, `uniform_switch_destroys_primitivity_noncoprime`):
   generalizes Wave 13D's `half_period_collision_iff` (`g = 2`, factor `2^s + 3^k`) to arbitrary
   `g`-fold cyclotomic switches with factor `Q_g(2^s, 3^k) = geomSum g (2^s) (3^k)`, and
   classifies exactly which multi-site switches preserve primitivity vs. force periodicity
   (including a sharp non-coprime counterexample at `g = 3, s = 8, k = 4`, length `24`).

2. **Kernel-certified SLP aperiodicity (`slpGet`, `slp_primitive_*`)**:
   extends the straight-line program evaluators of Waves 12E/13E with an exact `O(|p|)`
   random-access bit extractor `slpGet` (`slpGet_eq : slpGet p pos = (slpWord p)[pos]?`) and a
   prime-divisor primitivity criterion (`isPrimitive_of_coprime_base_iff`), simultaneously
   kernel-certifying **aperiodicity + Bařina floor `≥ 2^71` + prime cancellation** on
   `g = 4` (`progN23G4`, `progN27G4`, up to `7.33 * 10^13` letters) and a fresh dual-prime
   `g = 6` (`progN23G6`, `1.30 * 10^12` letters) Bařina-scale switched SLP witness.

3. **High-spread `3n + d` arc bounds & small-`d` square-window champions**:
   proves universal exact arc-growth (`2^k (y + d) ≤ 3^k (x + d)`) and arc-fall
   (`3^k x ≤ 2^s y`) inequalities, derives the sharp Bařina-scale square-window-escape minimums
   (`k_climb ≥ 122`, `s_fall ≥ 72`, `S ≥ 194` for any `3n + 1` cycle above `2^71` escaping
   `[N, N^2)`), and kernel-verifies the small-`d` spread champions (`d = 11` rational escape
   with `min > d`, `d = 19` integer escape with `min > 1`, `d = 307` closest runner-up below
   Wave 13D's `d = 439`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace Collatz.Wave14E

open Collatz.Wave1.AdversarialBarriers Collatz.Wave12E Collatz.Wave13E Collatz.Wave13D
open Collatz.Theory Collatz.Wave12.RedTeam

/-! ## 1. Primitivity, rotational periods, and coprime-base period forcing -/

/-- A nonempty parity word is primitive (aperiodic) iff no proper positive rotation fixes it. -/
def IsPrimitive (w : List Bool) : Prop :=
  0 < w.length ∧ ∀ t, 0 < t → t < w.length → w.rotate t ≠ w

theorem rotate_period_add {α : Type*} (w : List α) (a b : ℕ)
    (ha : w.rotate a = w) (hb : w.rotate b = w) : w.rotate (a + b) = w := by
  rw [← List.rotate_rotate, ha, hb]

theorem rotate_period_mul {α : Type*} (w : List α) (a : ℕ)
    (ha : w.rotate a = w) (m : ℕ) : w.rotate (m * a) = w := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul]
    exact rotate_period_add w (m * a) a ih ha

theorem rotate_period_mod {α : Type*} (w : List α) (a b : ℕ)
    (ha : w.rotate a = w) (hb : w.rotate b = w) : w.rotate (b % a) = w := by
  have hdiv : w.rotate (a * (b / a)) = w := by
    rw [Nat.mul_comm]
    exact rotate_period_mul w a ha (b / a)
  have h1 : w.rotate (a * (b / a) + b % a) = w := by
    rw [Nat.div_add_mod]
    exact hb
  rw [← List.rotate_rotate, hdiv] at h1
  exact h1

theorem rotate_period_gcd {α : Type*} (w : List α) (a b : ℕ)
    (ha : w.rotate a = w) (hb : w.rotate b = w) : w.rotate (Nat.gcd a b) = w := by
  induction a, b using Nat.gcd.induction with
  | H0 b => simpa using hb
  | H1 a b ha0 ih =>
    rw [Nat.gcd_rec]
    exact ih (rotate_period_mod w a b ha hb) ha

/-- Primitivity is equivalent to having no proper *divisor* period `t ∣ w.length`. -/
theorem isPrimitive_iff_dvd (w : List Bool) (hpos : 0 < w.length) :
    IsPrimitive w ↔ ∀ t, 0 < t → t < w.length → t ∣ w.length → w.rotate t ≠ w := by
  constructor
  · intro ⟨_, hprim⟩ t ht hlt _
    exact hprim t ht hlt
  · intro hdvd
    refine ⟨hpos, fun t ht hlt hrot => ?_⟩
    set g := Nat.gcd t w.length with hg
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left w.length ht
    have hg_dvd_t : g ∣ t := Nat.gcd_dvd_left t w.length
    have hg_dvd_len : g ∣ w.length := Nat.gcd_dvd_right t w.length
    have hg_lt : g < w.length := lt_of_le_of_lt (Nat.le_of_dvd ht hg_dvd_t) hlt
    have hg_rot : w.rotate g = w := rotate_period_gcd w t w.length hrot (List.rotate_length w)
    exact hdvd g hg_pos hg_lt hg_dvd_len hg_rot

/-- If `w` is invariant under rotation by `t` and `t ∣ w.length`, then `w` is the concatenation
of `w.length / t` copies of `w.take t`. -/
theorem word_eq_replicate_of_rotate {α : Type*} (w : List α) (t : ℕ)
    (hdvd : t ∣ w.length) (hrot : w.rotate t = w) :
    w = (List.replicate (w.length / t) (w.take t)).flatten := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hlen : w.length = 0 := zero_dvd_iff.mp hdvd
    have hw : w = [] := List.length_eq_zero_iff.mp hlen
    subst hw
    simp
  · obtain ⟨q, hq⟩ := hdvd
    have hdiv : w.length / t = q := by
      rw [hq, Nat.mul_div_cancel_left q ht]
    rw [hdiv]
    suffices haux : ∀ n (l : List α), l.length = n * t → l.rotate t = l →
        l = (List.replicate n (l.take t)).flatten by
      exact haux q w (by rw [hq, Nat.mul_comm]) hrot
    intro n
    induction n with
    | zero =>
      intro l hl _
      have : l = [] := List.length_eq_zero_iff.mp (by simpa using hl)
      subst this
      simp
    | succ n ih =>
      intro l hl hrl
      have hle : t ≤ l.length := by rw [hl, Nat.succ_mul]; omega
      have hsplit : l = l.take t ++ l.drop t := (List.take_append_drop t l).symm
      have hrot' : l.drop t ++ l.take t = l := by
        rw [← List.rotate_eq_drop_append_take hle]
        exact hrl
      have hdl : (l.drop t).length = n * t := by
        rw [List.length_drop, hl, Nat.succ_mul]
        omega
      cases n with
      | zero =>
        have hd0 : l.drop t = [] := List.length_eq_zero_iff.mp (by simpa using hdl)
        rw [List.replicate_one, List.flatten_singleton]
        simpa [hd0] using hsplit
      | succ m =>
        have htle : t ≤ (l.drop t).length := by rw [hdl, Nat.succ_mul]; omega
        have htake_eq : (l.drop t).take t = l.take t := by
          have h1 : (l.drop t ++ l.take t).take t = l.take t := by rw [hrot']
          rw [List.take_append_of_le_length htle] at h1
          exact h1
        have hd_rot : (l.drop t).rotate t = l.drop t := by
          have h1 : (l.drop t).drop t ++ (l.drop t).take t = (l.drop t).rotate t :=
            (List.rotate_eq_drop_append_take htle).symm
          have h2 : l = l.take t ++ ((l.drop t).take t ++ (l.drop t).drop t) := by
            rw [List.take_append_drop]
            exact hsplit
          have h4 : l.take t ++ ((l.drop t).drop t ++ (l.drop t).take t) =
              l.take t ++ ((l.drop t).take t ++ (l.drop t).drop t) := by
            rw [← h2]
            calc l.take t ++ ((l.drop t).drop t ++ (l.drop t).take t)
                = (l.drop t).take t ++ (l.drop t).drop t ++ (l.drop t).take t := by
                  rw [htake_eq, List.append_assoc]
              _ = l.drop t ++ l.take t := by rw [List.take_append_drop, htake_eq]
              _ = l := hrot'
          have h5 : (l.drop t).drop t ++ (l.drop t).take t =
              (l.drop t).take t ++ (l.drop t).drop t := List.append_inj_right h4 rfl
          rw [← h1, h5, List.take_append_drop]
        have hrec := ih (l.drop t) hdl hd_rot
        rw [htake_eq] at hrec
        rw [List.replicate_succ, List.flatten_cons]
        conv_lhs => rw [hsplit]
        rw [hrec]

/-- **Coprime-base period theorem.** If a word `w` has signature `(g * k, g * s)` with
`Nat.Coprime k s` (`0 < g`, `0 < s`), then every divisor period `t ∣ g * s` of `w` is a
multiple of `s`: `∃ r, r ∣ g ∧ t = r * s`. -/
theorem period_of_coprime_base (w : List Bool) (g s k t : ℕ) (hg : 0 < g) (hs : 0 < s)
    (hco : Nat.Coprime k s) (hlen : w.length = g * s) (hcnt : w.count true = g * k)
    (ht : t ∣ g * s) (hrot : w.rotate t = w) : ∃ r, r ∣ g ∧ t = r * s := by
  have hrep := word_eq_replicate_of_rotate w t (by rwa [hlen]) hrot
  set d := w.length / t with hd_def
  set u := w.take t with hu_def
  have hdt : d * t = g * s := by
    rw [hd_def, hlen]
    exact Nat.div_mul_cancel ht
  have hcount : w.count true = d * u.count true := by
    conv_lhs => rw [hrep]
    rw [flatten_count_of_uniform (u.count true) _ (fun b hb => by rw [List.eq_of_mem_replicate hb]),
      List.length_replicate]
  have hd_dvd_gs : d ∣ g * s := ⟨t, by linarith⟩
  have hd_dvd_gk : d ∣ g * k := ⟨u.count true, by rw [← hcount, hcnt]⟩
  have hd_dvd_g : d ∣ g := by
    have hgcd : d ∣ Nat.gcd (g * k) (g * s) := Nat.dvd_gcd hd_dvd_gk hd_dvd_gs
    rw [Nat.gcd_mul_left, hco.gcd_eq_one, Nat.mul_one] at hgcd
    exact hgcd
  obtain ⟨r, hr⟩ := hd_dvd_g
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
    rw [hd0, zero_mul] at hdt
    exact absurd hdt.symm (Nat.mul_pos hg hs).ne'
  have ht_eq : t = r * s := by
    have : d * t = d * (r * s) := by
      calc d * t = g * s := hdt
        _ = d * r * s := by rw [hr]
        _ = d * (r * s) := by ring
    exact Nat.eq_of_mul_eq_mul_left hd_pos this
  exact ⟨r, ⟨d, by linarith⟩, ht_eq⟩

/-- **Exact prime-divisor primitivity criterion.** For a word of signature `(g * k, g * s)` with
`Nat.Coprime k s` (`0 < g`, `0 < s`), `IsPrimitive w` holds if and only if for every prime
`p ∣ g`, rotating by `(g / p) * s` does not fix `w`. -/
theorem isPrimitive_of_coprime_base_iff (w : List Bool) (g s k : ℕ) (hg : 0 < g) (hs : 0 < s)
    (hco : Nat.Coprime k s) (hlen : w.length = g * s) (hcnt : w.count true = g * k) :
    IsPrimitive w ↔ ∀ p, Nat.Prime p → p ∣ g → w.rotate ((g / p) * s) ≠ w := by
  have hpos : 0 < w.length := by rw [hlen]; exact Nat.mul_pos hg hs
  rw [isPrimitive_iff_dvd w hpos]
  constructor
  · intro h p hp hpg hrot
    have hgp_pos : 0 < g / p := Nat.div_pos (Nat.le_of_dvd hg hpg) hp.pos
    have hgp_lt : g / p < g := Nat.div_lt_self hg hp.one_lt
    have ht_pos : 0 < (g / p) * s := Nat.mul_pos hgp_pos hs
    have ht_lt : (g / p) * s < w.length := by
      rw [hlen]
      exact Nat.mul_lt_mul_of_pos_right hgp_lt hs
    have ht_dvd : (g / p) * s ∣ w.length := by
      rw [hlen]
      exact Nat.mul_dvd_mul_right (Nat.div_dvd_of_dvd hpg) s
    exact h _ ht_pos ht_lt ht_dvd hrot
  · intro hprime t ht hlt hdvd hrot
    obtain ⟨r, hrg, rfl⟩ :=
      period_of_coprime_base w g s k t hg hs hco hlen hcnt (by rwa [← hlen]) hrot
    have hr_lt : r < g := by
      rw [hlen] at hlt
      exact Nat.lt_of_mul_lt_mul_right hlt
    obtain ⟨m, hm⟩ := hrg
    have hm_gt1 : 1 < m := by
      by_contra hle
      have hm_le : m ≤ 1 := by omega
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · simp at hm; omega
      · have : m = 1 := by omega
        subst this
        simp at hm
        omega
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hpg : p ∣ g := dvd_trans hpm ⟨r, by linarith⟩
    obtain ⟨q, hq⟩ := hpm
    have hgp : g / p = r * q := by
      have hg_eq : g = p * (r * q) := by
        calc g = r * m := hm
          _ = r * (p * q) := by rw [hq]
          _ = p * (r * q) := by ring
      rw [hg_eq, Nat.mul_div_cancel_left _ hp.pos]
    have hrot_gp : w.rotate ((g / p) * s) = w := by
      rw [hgp, show r * q * s = q * (r * s) by ring]
      exact rotate_period_mul w (r * s) hrot q
    exact hprime p hp hpg hrot_gp

/-- `g = 1` specialization: any word of coprime signature `(k, s)` with `0 < s` is primitive. -/
theorem isPrimitive_of_coprime_signature (w : List Bool) (s k : ℕ) (hs : 0 < s)
    (hco : Nat.Coprime k s) (hlen : w.length = s) (hcnt : w.count true = k) : IsPrimitive w := by
  rw [isPrimitive_of_coprime_base_iff w 1 s k (by decide) hs hco (by simpa using hlen)
    (by simpa using hcnt)]
  intro p hp hp1
  exact absurd (Nat.dvd_one.mp hp1) hp.ne_one

/-- `g = 2` specialization of the coprime-base primitivity criterion. -/
theorem isPrimitive_g2_iff (w : List Bool) (s k : ℕ) (hs : 0 < s) (hco : Nat.Coprime k s)
    (hlen : w.length = 2 * s) (hcnt : w.count true = 2 * k) :
    IsPrimitive w ↔ w.rotate s ≠ w := by
  rw [isPrimitive_of_coprime_base_iff w 2 s k (by decide) hs hco hlen hcnt]
  constructor
  · intro h
    simpa using h 2 Nat.prime_two (dvd_refl 2)
  · intro h p hp hp2
    have hp_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    subst hp_eq
    simpa using h

/-- `g = 4` specialization: only the half-period shift `2 * s` needs to be checked. -/
theorem isPrimitive_g4_iff (w : List Bool) (s k : ℕ) (hs : 0 < s) (hco : Nat.Coprime k s)
    (hlen : w.length = 4 * s) (hcnt : w.count true = 4 * k) :
    IsPrimitive w ↔ w.rotate (2 * s) ≠ w := by
  rw [isPrimitive_of_coprime_base_iff w 4 s k (by decide) hs hco hlen hcnt]
  constructor
  · intro h
    simpa using h 2 Nat.prime_two (by decide)
  · intro h p hp hp4
    have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hp4)
    have hp_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    subst hp_eq
    simpa using h

/-- `g = 6` specialization: checking shifts `3 * s` (`p = 2`) and `2 * s` (`p = 3`) suffices. -/
theorem isPrimitive_g6_iff (w : List Bool) (s k : ℕ) (hs : 0 < s) (hco : Nat.Coprime k s)
    (hlen : w.length = 6 * s) (hcnt : w.count true = 6 * k) :
    IsPrimitive w ↔ w.rotate (3 * s) ≠ w ∧ w.rotate (2 * s) ≠ w := by
  rw [isPrimitive_of_coprime_base_iff w 6 s k (by decide) hs hco hlen hcnt]
  constructor
  · intro h
    exact ⟨by simpa using h 2 Nat.prime_two (by decide),
      by simpa using h 3 Nat.prime_three (by decide)⟩
  · intro ⟨h2, h3⟩ p hp hp6
    have hp23 : p ∣ 2 ∨ p ∣ 3 := hp.dvd_mul.mp (show p ∣ 2 * 3 by simpa using hp6)
    rcases hp23 with h | h
    · have hp_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
      subst hp_eq
      simpa using h2
    · have hp_eq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
      subst hp_eq
      simpa using h3

/-! ## 2. Pillar 1: $g$-fold cyclotomic descent & primitivity classification -/

/-- The geometric / cyclotomic quotient `Q_g(x, y) = ∑_{r=0}^{g-1} x^r y^{g-1-r}`. -/
def geomSum (g x y : ℕ) : ℕ :=
  ∑ r ∈ Finset.range g, x ^ r * y ^ (g - 1 - r)

theorem geomSum_zero (x y : ℕ) : geomSum 0 x y = 0 := by simp [geomSum]

theorem geomSum_one (x y : ℕ) : geomSum 1 x y = 1 := by simp [geomSum]

theorem geomSum_two (x y : ℕ) : geomSum 2 x y = y + x := by
  simp [geomSum, Finset.sum_range_succ]

theorem geomSum_succ (g x y : ℕ) : geomSum (g + 1) x y = y ^ g + x * geomSum g x y := by
  unfold geomSum
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, one_mul, Nat.sub_zero, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [pow_succ', show g + 1 - 1 - (r + 1) = g - 1 - r by omega]
  ring

theorem geomSum_mul_sub (g x y : ℕ) :
    ((x : ℤ) - y) * geomSum g x y = (x : ℤ) ^ g - (y : ℤ) ^ g := by
  induction g with
  | zero => simp [geomSum_zero]
  | succ g ih =>
    rw [geomSum_succ]
    push_cast
    calc ((x : ℤ) - y) * ((y : ℤ) ^ g + x * geomSum g x y)
        = (x : ℤ) * (((x : ℤ) - y) * geomSum g x y) + ((x : ℤ) - y) * (y : ℤ) ^ g := by ring
      _ = (x : ℤ) * ((x : ℤ) ^ g - (y : ℤ) ^ g) + ((x : ℤ) - y) * (y : ℤ) ^ g := by rw [ih]
      _ = (x : ℤ) ^ (g + 1) - (y : ℤ) ^ (g + 1) := by rw [pow_succ', pow_succ']; ring

theorem geomSum_pos (g x y : ℕ) (hg : 0 < g) (hx : 0 < x) : 0 < geomSum g x y := by
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  induction g' with
  | zero => simp [geomSum_one]
  | succ g' ih =>
    rw [geomSum_succ]
    have : 0 < x * geomSum (g' + 1) x y := Nat.mul_pos hx (ih (Nat.succ_pos g'))
    omega

/-- `C(b^g) = Q_g(2^|b|, 3^k(b)) * C(b)`. -/
theorem ghostSum_replicate (g : ℕ) (b : List Bool) :
    ghostSum (List.replicate g b).flatten =
      geomSum g (2 ^ b.length) (3 ^ b.count true) * ghostSum b := by
  induction g with
  | zero => simp [ghostSum, geomSum_zero]
  | succ g ih =>
    rw [List.replicate_succ, List.flatten_cons, ghostSum_append, ih, geomSum_succ]
    have hcnt : (List.replicate g b).flatten.count true = g * b.count true := by
      rw [flatten_count_of_uniform (b.count true) _ (fun x hx => by rw [List.eq_of_mem_replicate hx]),
        List.length_replicate]
    rw [hcnt, Nat.mul_comm g (b.count true), pow_mul]
    ring

/-- Interleave `g = ms.length + 1` copies of `a` with separator blocks `ms = [m_0, ..., m_{g-2}]`:
`a ++ m_0 ++ a ++ m_1 ++ ... ++ m_{g-2} ++ a`. For `ms = [m]` (`g = 2`) this is `a ++ m ++ a`. -/
def cyclotomicWord (a : List Bool) (ms : List (List Bool)) : List Bool :=
  (ms.map (a ++ ·)).flatten ++ a

/-- `g = ms.length` full blocks `a ++ m_r`, used for circular primitivity analysis. -/
def cyclotomicBlocks (a : List Bool) (ms : List (List Bool)) : List Bool :=
  (ms.map (a ++ ·)).flatten

/-- Selectively replace `a` by `a'` at block `r` iff `mask[r] = true`. -/
def maskedSwitch (a a' : List Bool) (ms : List (List Bool)) (mask : List Bool) : List Bool :=
  ((ms.zip mask).map (fun p => (if p.2 then a' else a) ++ p.1)).flatten

theorem cyclotomicWord_length (a : List Bool) (ms : List (List Bool)) (s_m : ℕ)
    (hm : ∀ m ∈ ms, m.length = s_m) :
    (cyclotomicWord a ms).length = ms.length * (a.length + s_m) + a.length := by
  unfold cyclotomicWord
  rw [List.length_append,
    flatten_length_of_uniform (a.length + s_m) (ms.map (a ++ ·)) (fun b hb => by
      obtain ⟨m, hmem, rfl⟩ := List.mem_map.mp hb
      rw [List.length_append, hm m hmem]),
    List.length_map]

theorem cyclotomicWord_count (a : List Bool) (ms : List (List Bool)) (k_m : ℕ)
    (hm : ∀ m ∈ ms, m.count true = k_m) :
    (cyclotomicWord a ms).count true = ms.length * (a.count true + k_m) + a.count true := by
  unfold cyclotomicWord
  rw [List.count_append,
    flatten_count_of_uniform (a.count true + k_m) (ms.map (a ++ ·)) (fun b hb => by
      obtain ⟨m, hmem, rfl⟩ := List.mem_map.mp hb
      rw [List.count_append, hm m hmem]),
    List.length_map]

private theorem cyclotomicWord_diff (a a' : List Bool) (ms : List (List Bool)) (s_m k_m : ℕ)
    (hla : a'.length = a.length) (hca : a'.count true = a.count true)
    (hm : ∀ m ∈ ms, m.length = s_m ∧ m.count true = k_m) :
    (ghostSum (cyclotomicWord a' ms) : ℤ) - ghostSum (cyclotomicWord a ms) =
      geomSum (ms.length + 1) (2 ^ (a.length + s_m)) (3 ^ (a.count true + k_m)) *
        ((ghostSum a' : ℤ) - ghostSum a) := by
  induction ms with
  | nil =>
    simp [cyclotomicWord, geomSum_one]
  | cons m ms ih =>
    have hm0 := hm m (by simp)
    have hms : ∀ x ∈ ms, x.length = s_m ∧ x.count true = k_m := fun x hx => hm x (by simp [hx])
    have hrec := ih hms
    have h1 : cyclotomicWord a (m :: ms) = (a ++ m) ++ cyclotomicWord a ms := by
      simp [cyclotomicWord, List.append_assoc]
    have h2 : cyclotomicWord a' (m :: ms) = (a' ++ m) ++ cyclotomicWord a' ms := by
      simp [cyclotomicWord, List.append_assoc]
    have hcl : (cyclotomicWord a ms).count true = ms.length * (a.count true + k_m) + a.count true :=
      cyclotomicWord_count a ms k_m (fun x hx => (hms x hx).2)
    have hcl' : (cyclotomicWord a' ms).count true =
        ms.length * (a.count true + k_m) + a.count true := by
      rw [cyclotomicWord_count a' ms k_m (fun x hx => (hms x hx).2), hca]
    rw [h1, h2, ghostSum_append, ghostSum_append, ghostSum_append, ghostSum_append,
      List.length_append, List.length_append, hla, hm0.1, hm0.2, hcl, hcl',
      List.length_cons, geomSum_succ]
    push_cast
    have hexp : (3 : ℤ) ^ (ms.length * (a.count true + k_m) + a.count true) * (3 : ℤ) ^ k_m =
        ((3 : ℤ) ^ (a.count true + k_m)) ^ (ms.length + 1) := by
      rw [← pow_add, ← pow_mul]
      congr 1
      ring
    calc ((3 : ℤ) ^ (ms.length * (a.count true + k_m) + a.count true) *
            ((3 : ℤ) ^ k_m * ghostSum a' + 2 ^ a.length * ghostSum m) +
            2 ^ (a.length + s_m) * ghostSum (cyclotomicWord a' ms)) -
          ((3 : ℤ) ^ (ms.length * (a.count true + k_m) + a.count true) *
            ((3 : ℤ) ^ k_m * ghostSum a + 2 ^ a.length * ghostSum m) +
            2 ^ (a.length + s_m) * ghostSum (cyclotomicWord a ms))
        = (3 : ℤ) ^ (ms.length * (a.count true + k_m) + a.count true) * (3 : ℤ) ^ k_m *
            ((ghostSum a' : ℤ) - ghostSum a) +
          2 ^ (a.length + s_m) *
            ((ghostSum (cyclotomicWord a' ms) : ℤ) - ghostSum (cyclotomicWord a ms)) := by ring
      _ = ((3 : ℤ) ^ (a.count true + k_m)) ^ (ms.length + 1) * ((ghostSum a' : ℤ) - ghostSum a) +
          2 ^ (a.length + s_m) *
            (geomSum (ms.length + 1) (2 ^ (a.length + s_m)) (3 ^ (a.count true + k_m)) *
              ((ghostSum a' : ℤ) - ghostSum a)) := by rw [hexp, hrec]
      _ = (((3 : ℤ) ^ (a.count true + k_m)) ^ (ms.length + 1) +
            2 ^ (a.length + s_m) *
              geomSum (ms.length + 1) (2 ^ (a.length + s_m)) (3 ^ (a.count true + k_m))) *
            ((ghostSum a' : ℤ) - ghostSum a) := by ring

/-- **`g`-fold cyclotomic switch identity.** Replacing `a` by `a'` at `g = ms.length + 1` sites
equally spaced by signature `(k, s) = (k(a) + k_m, |a| + s_m)` moves the numerator by a multiple
of `Q_g(2^s, 3^k)`. For `ms = [m]` (`g = 2`) this is Wave 13D's `half_period_double_switch`. -/
theorem gfold_cyclotomic_switch (p a a' t : List Bool) (ms : List (List Bool)) (s_m k_m : ℕ)
    (hla : a'.length = a.length) (hca : a'.count true = a.count true)
    (hm : ∀ m ∈ ms, m.length = s_m ∧ m.count true = k_m) :
    (ghostSum (p ++ cyclotomicWord a' ms ++ t) : ℤ) -
        ghostSum (p ++ cyclotomicWord a ms ++ t) =
      2 ^ p.length * 3 ^ t.count true *
        (geomSum (ms.length + 1) (2 ^ (a.length + s_m)) (3 ^ (a.count true + k_m)) *
          ((ghostSum a' : ℤ) - ghostSum a)) := by
  have hl : (cyclotomicWord a' ms).length = (cyclotomicWord a ms).length := by
    rw [cyclotomicWord_length a' ms s_m (fun m h => (hm m h).1),
      cyclotomicWord_length a ms s_m (fun m h => (hm m h).1), hla]
  have hc : (cyclotomicWord a' ms).count true = (cyclotomicWord a ms).count true := by
    rw [cyclotomicWord_count a' ms k_m (fun m h => (hm m h).2),
      cyclotomicWord_count a ms k_m (fun m h => (hm m h).2), hca]
  rw [window_identity p (cyclotomicWord a ms) (cyclotomicWord a' ms) t hl hc,
    cyclotomicWord_diff a a' ms s_m k_m hla hca hm]

/-- **Exact `g`-fold cyclotomic collision threshold (generalizing `half_period_collision_iff`).**
On a word with `g = ms.length + 1` sites equally spaced by `(k, s)` (`k > 0`, `3^k < 2^s`),
if `D_g = 2^(g*s) - 3^(g*k)` divides the pre-switch numerator, then `D_g` divides the
`g`-fold-switched numerator **iff** the base denominator `2^s - 3^k` divides the single-site
commutator `C(a') - C(a)`. -/
theorem gfold_cyclotomic_collision_iff (p a a' t : List Bool) (ms : List (List Bool))
    (s_m k_m : ℕ) (hla : a'.length = a.length) (hca : a'.count true = a.count true)
    (hm : ∀ m ∈ ms, m.length = s_m ∧ m.count true = k_m)
    (hk : 0 < a.count true + k_m) (hlt : 3 ^ (a.count true + k_m) < 2 ^ (a.length + s_m))
    (h1 : (2 ^ ((ms.length + 1) * (a.length + s_m)) -
        3 ^ ((ms.length + 1) * (a.count true + k_m))) ∣
      ghostSum (p ++ cyclotomicWord a ms ++ t)) :
    (2 ^ ((ms.length + 1) * (a.length + s_m)) -
        3 ^ ((ms.length + 1) * (a.count true + k_m))) ∣
        ghostSum (p ++ cyclotomicWord a' ms ++ t) ↔
      (((2 ^ (a.length + s_m) - 3 ^ (a.count true + k_m) : ℕ) : ℤ) ∣
        (ghostSum a' : ℤ) - ghostSum a) := by
  set g := ms.length + 1 with hg_def
  set s := a.length + s_m with hs_def
  set k := a.count true + k_m with hk_def
  have hg0 : 0 < g := Nat.succ_pos _
  have hs0 : 0 < s := by
    by_contra h0
    have hs' : s = 0 := by omega
    rw [hs'] at hlt
    have : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by decide)
    omega
  have hpow : 3 ^ (g * k) < 2 ^ (g * s) := by
    rw [Nat.mul_comm g k, Nat.mul_comm g s, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left hlt (by omega)
  obtain ⟨hD2, hD3⟩ := coprime_denominator (g * s) (g * k) (Nat.mul_pos hg0 hs0)
    (Nat.mul_pos hg0 hk) hpow
  set D := 2 ^ (g * s) - 3 ^ (g * k) with hD_def
  have hfac : (D : ℤ) = ((2 ^ s - 3 ^ k : ℕ) : ℤ) * (geomSum g (2 ^ s) (3 ^ k) : ℤ) := by
    have hgm := geomSum_mul_sub g (2 ^ s) (3 ^ k)
    push_cast at hgm
    have h1' : (D : ℤ) = (2 : ℤ) ^ (g * s) - (3 : ℤ) ^ (g * k) := by
      rw [hD_def, Nat.cast_sub hpow.le]
      push_cast
      rfl
    have h2' : ((2 ^ s - 3 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ s - (3 : ℤ) ^ k := by
      rw [Nat.cast_sub hlt.le]
      push_cast
      rfl
    rw [h1', h2', hgm, Nat.mul_comm g s, Nat.mul_comm g k, pow_mul, pow_mul]
  have hco : IsCoprime (D : ℤ) ((2 : ℤ) ^ p.length * 3 ^ t.count true) := by
    have : Nat.Coprime D (2 ^ p.length * 3 ^ t.count true) :=
      Nat.Coprime.mul_right (Nat.Coprime.pow_right p.length hD2)
        (Nat.Coprime.pow_right (t.count true) hD3)
    have hZ := Nat.isCoprime_iff_coprime.mpr this
    push_cast at hZ
    exact hZ
  have hQpos : (0 : ℤ) < geomSum g (2 ^ s) (3 ^ k) := by
    exact_mod_cast geomSum_pos g (2 ^ s) (3 ^ k) hg0 (Nat.pos_of_ne_zero (by positivity))
  have hid := gfold_cyclotomic_switch p a a' t ms s_m k_m hla hca hm
  constructor
  · intro h2
    have hsub : (D : ℤ) ∣ (ghostSum (p ++ cyclotomicWord a' ms ++ t) : ℤ) -
        ghostSum (p ++ cyclotomicWord a ms ++ t) :=
      dvd_sub (Int.natCast_dvd_natCast.mpr h2) (Int.natCast_dvd_natCast.mpr h1)
    rw [hid] at hsub
    have hq := hco.dvd_of_dvd_mul_left hsub
    rw [hfac, mul_comm (geomSum g (2 ^ s) (3 ^ k) : ℤ)] at hq
    exact (mul_dvd_mul_iff_right hQpos.ne').mp hq
  · intro hcomm
    have hq : (D : ℤ) ∣ (geomSum g (2 ^ s) (3 ^ k) : ℤ) * ((ghostSum a' : ℤ) - ghostSum a) := by
      rw [hfac, mul_comm (geomSum g (2 ^ s) (3 ^ k) : ℤ)]
      exact mul_dvd_mul_right hcomm _
    have hsub : (D : ℤ) ∣ (ghostSum (p ++ cyclotomicWord a' ms ++ t) : ℤ) -
        ghostSum (p ++ cyclotomicWord a ms ++ t) := by
      rw [hid]
      exact dvd_mul_of_dvd_right hq _
    have hsum : (D : ℤ) ∣ (ghostSum (p ++ cyclotomicWord a' ms ++ t) : ℤ) := by
      have := dvd_add hsub (Int.natCast_dvd_natCast.mpr h1)
      simpa using this
    exact Int.natCast_dvd_natCast.mp hsum

/-- **Divisor / sub-period cyclotomic descent.** On a `(d * h * k, d * h * s)` word, switching
across `h` sites spaced by `(d * k, d * s)` collapses collision mod `2^(d*h*s) - 3^(d*h*k)`
to `(2^(d*s) - 3^(d*k)) ∣ (C(a') - C(a))`. -/
theorem gfold_cyclotomic_divisor_descent (p a a' t : List Bool) (ms : List (List Bool))
    (d s k : ℕ) (hd : 0 < d) (hk : 0 < k) (hlt : 3 ^ k < 2 ^ s)
    (hla : a'.length = a.length) (hca : a'.count true = a.count true)
    (hal : a.length ≤ d * s) (hac : a.count true ≤ d * k)
    (hm : ∀ m ∈ ms, m.length = d * s - a.length ∧ m.count true = d * k - a.count true)
    (h1 : (2 ^ ((ms.length + 1) * (d * s)) - 3 ^ ((ms.length + 1) * (d * k))) ∣
      ghostSum (p ++ cyclotomicWord a ms ++ t)) :
    (2 ^ ((ms.length + 1) * (d * s)) - 3 ^ ((ms.length + 1) * (d * k))) ∣
        ghostSum (p ++ cyclotomicWord a' ms ++ t) ↔
      (((2 ^ (d * s) - 3 ^ (d * k) : ℕ) : ℤ) ∣ (ghostSum a' : ℤ) - ghostSum a) := by
  have hs_eq : a.length + (d * s - a.length) = d * s := by omega
  have hk_eq : a.count true + (d * k - a.count true) = d * k := by omega
  have hlt_d : 3 ^ (d * k) < 2 ^ (d * s) := by
    rw [Nat.mul_comm d k, Nat.mul_comm d s, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left hlt (by omega)
  have hres := gfold_cyclotomic_collision_iff p a a' t ms (d * s - a.length) (d * k - a.count true)
    hla hca hm (by rw [hk_eq]; exact Nat.mul_pos hd hk) (by rw [hs_eq, hk_eq]; exact hlt_d)
    (by rw [hs_eq, hk_eq]; exact h1)
  rwa [hs_eq, hk_eq] at hres

/-- **Exact masked multi-site switch displacement.** Switching `a ↦ a'` only at sites `r` where
`mask[r] = true` (among `g` blocks of uniform signature `(k, s)`) moves `C` by
`3^k_m * (C(a') - C(a)) * ∑_{r : mask[r]=true} (2^s)^r (3^k)^{g-1-r}`: breaking the `Q_g`
factor whenever `mask` is neither all-false nor all-true. -/
theorem masked_cyclotomic_switch_diff (a a' : List Bool) (ms : List (List Bool))
    (mask : List Bool) (s_m k_m : ℕ) (hla : a'.length = a.length) (hca : a'.count true = a.count true)
    (hlen_m : mask.length = ms.length) (hm : ∀ m ∈ ms, m.length = s_m ∧ m.count true = k_m) :
    (ghostSum (maskedSwitch a a' ms mask) : ℤ) - ghostSum (cyclotomicBlocks a ms) =
      3 ^ k_m * ((ghostSum a' : ℤ) - ghostSum a) *
        ∑ r ∈ Finset.range ms.length,
          if mask.getD r false then
            ((2 ^ (a.length + s_m) : ℤ) ^ r * (3 ^ (a.count true + k_m) : ℤ) ^ (ms.length - 1 - r))
          else 0 := by
  unfold maskedSwitch cyclotomicBlocks
  set s := a.length + s_m
  set k := a.count true + k_m
  set bs1 := (ms.zip mask).map (fun p => (if p.2 then a' else a) ++ p.1)
  set bs0 := ms.map (a ++ ·)
  have hbs1_len : bs1.length = ms.length := by simp [bs1, List.length_zip, hlen_m]
  have hbs0_len : bs0.length = ms.length := by simp [bs0]
  have hu1 : ∀ b ∈ bs1, b.length = s := by
    intro b hb
    obtain ⟨⟨m, fl⟩, hmem, rfl⟩ := List.mem_map.mp hb
    have hm' := (hm m (List.of_mem_zip hmem).1).1
    cases fl <;> simp [s, hla, hm']
  have hc1 : ∀ b ∈ bs1, b.count true = k := by
    intro b hb
    obtain ⟨⟨m, fl⟩, hmem, rfl⟩ := List.mem_map.mp hb
    have hm' := (hm m (List.of_mem_zip hmem).1).2
    cases fl <;> simp [k, hca, hm']
  have hu0 : ∀ b ∈ bs0, b.length = s := by
    intro b hb
    obtain ⟨m, hmem, rfl⟩ := List.mem_map.mp hb
    simp [s, (hm m hmem).1]
  have hc0 : ∀ b ∈ bs0, b.count true = k := by
    intro b hb
    obtain ⟨m, hmem, rfl⟩ := List.mem_map.mp hb
    simp [k, (hm m hmem).2]
  rw [unbalanced_reduces_to_balanced k s bs1 hu1 hc1,
    unbalanced_reduces_to_balanced k s bs0 hu0 hc0, hbs1_len, hbs0_len]
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hr' : r < ms.length := Finset.mem_range.mp hr
  have hr_m : r < mask.length := by omega
  have hget1 : bs1.getD r [] = (if mask[r] then a' else a) ++ ms[r] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r < bs1.length)]
    simp [bs1]
  have hget0 : bs0.getD r [] = a ++ ms[r] := by
    simp only [bs0, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hr', Option.map_some, Option.getD_some]
  have hmask : mask.getD r false = mask[r] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_m]
  have hmk : (ms[r]).count true = k_m := (hm ms[r] (List.getElem_mem hr')).2
  rw [hget1, hget0, hmask]
  cases mask[r]
  · simp
  · simp only [↓reduceIte, ghostSum_append, hla, hmk]
    push_cast
    ring

/-! ### Primitivity under uniform and masked $g$-fold switches -/

private theorem flatten_injective_of_uniform {α : Type*} (s : ℕ) (hs : 0 < s)
    (bs₁ bs₂ : List (List α))
    (h1 : ∀ b ∈ bs₁, b.length = s) (h2 : ∀ b ∈ bs₂, b.length = s)
    (heq : bs₁.flatten = bs₂.flatten) : bs₁ = bs₂ := by
  induction bs₁ generalizing bs₂ with
  | nil =>
    cases bs₂ with
    | nil => rfl
    | cons b bs₂ =>
      simp only [List.flatten_nil, List.flatten_cons] at heq
      have hlen := congrArg List.length heq
      simp only [List.length_nil, List.length_append] at hlen
      have hbs : b.length = s := h2 b (by simp)
      omega
  | cons b₁ bs₁ ih =>
    cases bs₂ with
    | nil =>
      simp only [List.flatten_nil, List.flatten_cons] at heq
      have hlen := congrArg List.length heq
      simp only [List.length_nil, List.length_append] at hlen
      have hbs : b₁.length = s := h1 b₁ (by simp)
      omega
    | cons b₂ bs₂ =>
      simp only [List.flatten_cons] at heq
      have hlen : b₁.length = b₂.length := by
        rw [h1 b₁ (by simp), h2 b₂ (by simp)]
      obtain ⟨hb, hrest⟩ := List.append_inj heq hlen
      rw [hb, ih bs₂ (fun x hx => h1 x (by simp [hx])) (fun x hx => h2 x (by simp [hx])) hrest]

private theorem rotate_flatten_uniform {α : Type*} (s : ℕ) (bs : List (List α))
    (h : ∀ b ∈ bs, b.length = s) (r : ℕ) :
    bs.flatten.rotate (r * s) = (bs.rotate r).flatten := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul, ← List.rotate_rotate, ih]
    have hrot : ∀ b ∈ bs.rotate r, b.length = s := fun b hb => h b ((List.mem_rotate).mp hb)
    have hstep : ∀ (cs : List (List α)), (∀ b ∈ cs, b.length = s) →
        cs.flatten.rotate s = (cs.rotate 1).flatten := by
      intro cs hcs
      cases cs with
      | nil => simp
      | cons c rest =>
        have hc : c.length = s := hcs c (by simp)
        rw [List.flatten_cons, ← hc, List.rotate_append_length_eq, List.rotate_cons_succ,
          List.rotate_zero, List.flatten_append, List.flatten_singleton]
    rw [hstep (bs.rotate r) hrot, List.rotate_rotate]

private theorem flatten_rotate_iff {α : Type*} (s : ℕ) (hs : 0 < s) (bs : List (List α))
    (h : ∀ b ∈ bs, b.length = s) (r : ℕ) :
    bs.flatten.rotate (r * s) = bs.flatten ↔ bs.rotate r = bs := by
  rw [rotate_flatten_uniform s bs h r]
  constructor
  · intro heq
    exact flatten_injective_of_uniform s hs (bs.rotate r) bs
      (fun b hb => h b ((List.mem_rotate).mp hb)) h heq
  · intro heq
    rw [heq]

/-- **Exact block-period preservation under uniform `g`-fold switches.**
If `ms` has uniform length `s_m` and `|a'| = |a|`, `s = |a| + s_m > 0`, then for every `r`,
the `g`-block word `cyclotomicBlocks a' ms` is fixed by rotation `r * s` iff `cyclotomicBlocks a ms`
is, iff `ms.rotate r = ms`. -/
theorem uniform_switch_block_period_iff (a a' : List Bool) (ms : List (List Bool)) (s_m : ℕ)
    (hla : a'.length = a.length) (hs : 0 < a.length + s_m) (hm : ∀ m ∈ ms, m.length = s_m)
    (r : ℕ) :
    (cyclotomicBlocks a' ms).rotate (r * (a.length + s_m)) = cyclotomicBlocks a' ms ↔
      (cyclotomicBlocks a ms).rotate (r * (a.length + s_m)) = cyclotomicBlocks a ms := by
  unfold cyclotomicBlocks
  have h1 : ∀ b ∈ ms.map (a' ++ ·), b.length = a.length + s_m := by
    intro b hb
    obtain ⟨m, hmem, rfl⟩ := List.mem_map.mp hb
    rw [List.length_append, hla, hm m hmem]
  have h0 : ∀ b ∈ ms.map (a ++ ·), b.length = a.length + s_m := by
    intro b hb
    obtain ⟨m, hmem, rfl⟩ := List.mem_map.mp hb
    rw [List.length_append, hm m hmem]
  rw [flatten_rotate_iff (a.length + s_m) hs _ h1 r, flatten_rotate_iff (a.length + s_m) hs _ h0 r,
    ← List.map_rotate, ← List.map_rotate]
  have hinj1 : Function.Injective (a' ++ ·) := fun _ _ h => by simpa using h
  have hinj0 : Function.Injective (a ++ ·) := fun _ _ h => by simpa using h
  rw [(List.map_injective_iff.mpr hinj1).eq_iff, (List.map_injective_iff.mpr hinj0).eq_iff]

/-- **Uniform `g`-fold switch on a periodic word forces periodicity.**
Applying the same switch `a ↦ a'` across all `g ≥ 2` copies of `a ++ m` produces a word of
period `|a| + |m|`, hence never primitive. -/
theorem uniform_switch_forces_periodicity (a a' m : List Bool) (g : ℕ) (hg : 2 ≤ g)
    (hla : a'.length = a.length) (hs : 0 < a.length + m.length) :
    (cyclotomicBlocks a' (List.replicate g m)).rotate (a.length + m.length) =
        cyclotomicBlocks a' (List.replicate g m) ∧
      ¬ IsPrimitive (cyclotomicBlocks a' (List.replicate g m)) := by
  have hm : ∀ x ∈ List.replicate g m, x.length = m.length := fun x hx => by
    rw [List.eq_of_mem_replicate hx]
  have h1 : ∀ b ∈ (List.replicate g m).map (a' ++ ·), b.length = a.length + m.length := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    rw [List.length_append, hla, hm x hx]
  have hrot : (cyclotomicBlocks a' (List.replicate g m)).rotate (a.length + m.length) =
      cyclotomicBlocks a' (List.replicate g m) := by
    have h := (flatten_rotate_iff (a.length + m.length) hs _ h1 1).mpr (by
      rw [List.map_replicate, List.rotate_replicate])
    simpa [cyclotomicBlocks] using h
  refine ⟨hrot, fun hprim => ?_⟩
  have hlen : (cyclotomicBlocks a' (List.replicate g m)).length = g * (a.length + m.length) := by
    unfold cyclotomicBlocks
    rw [flatten_length_of_uniform (a.length + m.length) _ h1, List.length_map, List.length_replicate]
  have hlt : a.length + m.length < (cyclotomicBlocks a' (List.replicate g m)).length := by
    rw [hlen]
    nlinarith
  exact hprim.2 (a.length + m.length) hs hlt hrot

/-- **Exact primitivity preservation for uniform `g`-fold switches on a coprime base.**
If `ms` has `g > 0` blocks of uniform signature `(k_m, s_m)` and `Nat.Coprime (k(a)+k_m) (|a|+s_m)`,
then a uniform `g`-fold switch `a ↦ a'` preserves primitivity **iff** the original word was
primitive. -/
theorem uniform_switch_primitivity_iff_of_coprime (a a' : List Bool) (ms : List (List Bool))
    (s_m k_m : ℕ) (hg : 0 < ms.length) (hs : 0 < a.length + s_m)
    (hco : Nat.Coprime (a.count true + k_m) (a.length + s_m))
    (hla : a'.length = a.length) (hca : a'.count true = a.count true)
    (hm : ∀ m ∈ ms, m.length = s_m ∧ m.count true = k_m) :
    IsPrimitive (cyclotomicBlocks a' ms) ↔ IsPrimitive (cyclotomicBlocks a ms) := by
  have hl' : (cyclotomicBlocks a' ms).length = ms.length * (a.length + s_m) := by
    unfold cyclotomicBlocks
    rw [flatten_length_of_uniform (a.length + s_m) _ (fun b hb => by
      obtain ⟨m, hmem, rfl⟩ := List.mem_map.mp hb
      rw [List.length_append, hla, (hm m hmem).1]), List.length_map]
  have hc' : (cyclotomicBlocks a' ms).count true = ms.length * (a.count true + k_m) := by
    unfold cyclotomicBlocks
    rw [flatten_count_of_uniform (a.count true + k_m) _ (fun b hb => by
      obtain ⟨m, hmem, rfl⟩ := List.mem_map.mp hb
      rw [List.count_append, hca, (hm m hmem).2]), List.length_map]
  have hl : (cyclotomicBlocks a ms).length = ms.length * (a.length + s_m) := by
    unfold cyclotomicBlocks
    rw [flatten_length_of_uniform (a.length + s_m) _ (fun b hb => by
      obtain ⟨m, hmem, rfl⟩ := List.mem_map.mp hb
      rw [List.length_append, (hm m hmem).1]), List.length_map]
  have hc : (cyclotomicBlocks a ms).count true = ms.length * (a.count true + k_m) := by
    unfold cyclotomicBlocks
    rw [flatten_count_of_uniform (a.count true + k_m) _ (fun b hb => by
      obtain ⟨m, hmem, rfl⟩ := List.mem_map.mp hb
      rw [List.count_append, (hm m hmem).2]), List.length_map]
  rw [isPrimitive_of_coprime_base_iff _ ms.length (a.length + s_m) (a.count true + k_m)
      hg hs hco hl' hc',
    isPrimitive_of_coprime_base_iff _ ms.length (a.length + s_m) (a.count true + k_m)
      hg hs hco hl hc]
  apply forall_congr'
  intro p
  apply imp_congr_right
  intro _
  apply imp_congr_right
  intro _
  exact not_congr (uniform_switch_block_period_iff a a' ms s_m hla hs (fun m h => (hm m h).1) _)

/-- **Exact primitivity classification for masked multi-site switches on a periodic coprime base.**
Starting from `g` identical blocks `a ++ m` with `Nat.Coprime (k(a)+k(m)) (|a|+|m|)`, switching
`a ↦ a'` (`a ≠ a'`) at the sites specified by `mask` produces a primitive word **iff** `mask`
itself is primitive. -/
theorem masked_switch_primitivity_iff_of_coprime (a a' m : List Bool) (mask : List Bool)
    (hg : 0 < mask.length) (hs : 0 < a.length + m.length)
    (hco : Nat.Coprime (a.count true + m.count true) (a.length + m.length))
    (hla : a'.length = a.length) (hca : a'.count true = a.count true) (hne : a ≠ a') :
    IsPrimitive (maskedSwitch a a' (List.replicate mask.length m) mask) ↔ IsPrimitive mask := by
  set g := mask.length
  set s := a.length + m.length
  set k := a.count true + m.count true
  set f : Bool → List Bool := fun b => (if b then a' else a) ++ m
  have hf_eq : maskedSwitch a a' (List.replicate g m) mask = (mask.map f).flatten := by
    unfold maskedSwitch
    congr 1
    clear * -
    suffices ∀ (n : ℕ) (l : List Bool), l.length = n →
        ((List.replicate n m).zip l).map (fun p => (if p.2 then a' else a) ++ p.1) =
          l.map (fun b => (if b then a' else a) ++ m) by
      exact this mask.length mask rfl
    intro n
    induction n with
    | zero =>
      intro l hl
      have : l = [] := List.length_eq_zero_iff.mp hl
      subst this
      simp
    | succ n ih =>
      intro l hl
      cases l with
      | nil => simp at hl
      | cons b rest =>
        simp only [List.replicate_succ, List.zip_cons_cons, List.map_cons]
        congr 1
        exact ih rest (by simpa using hl)
  have hf_len : ∀ b ∈ mask.map f, b.length = s := by
    intro b hb
    obtain ⟨fl, _, rfl⟩ := List.mem_map.mp hb
    cases fl <;> simp [f, s, hla]
  have hf_cnt : ∀ b ∈ mask.map f, b.count true = k := by
    intro b hb
    obtain ⟨fl, _, rfl⟩ := List.mem_map.mp hb
    cases fl <;> simp [f, k, hca]
  have hf_inj : Function.Injective f := by
    intro b₁ b₂ h
    cases b₁ <;> cases b₂
    · rfl
    · simp only [f, Bool.false_eq_true, ↓reduceIte] at h
      exact absurd (show a = a' by simpa using h) hne
    · simp only [f, Bool.false_eq_true, ↓reduceIte] at h
      exact absurd (show a' = a by simpa using h).symm hne
    · rfl
  have hlen : (mask.map f).flatten.length = g * s := by
    rw [flatten_length_of_uniform s _ hf_len, List.length_map]
  have hcnt : (mask.map f).flatten.count true = g * k := by
    rw [flatten_count_of_uniform k _ hf_cnt, List.length_map]
  rw [hf_eq, isPrimitive_of_coprime_base_iff _ g s k hg hs hco hlen hcnt, isPrimitive_iff_dvd mask hg]
  constructor
  · intro h t ht hlt hdvd hrot
    obtain ⟨q, hq⟩ := hdvd
    have hq_gt1 : 1 < q := by
      by_contra hle
      have hq_le : q ≤ 1 := by omega
      rcases Nat.eq_zero_or_pos q with rfl | hq0
      · rw [mul_zero] at hq
        omega
      · have hq1 : q = 1 := by omega
        subst hq1
        rw [Nat.mul_one] at hq
        omega
    obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
    have hpg : p ∣ g := dvd_trans hpq ⟨t, by linarith⟩
    obtain ⟨r, hr⟩ := hpq
    have hgp : g / p = r * t := by
      have hg_eq : g = p * (r * t) := by
        calc g = t * q := hq
          _ = t * (p * r) := by rw [hr]
          _ = p * (r * t) := by ring
      rw [hg_eq, Nat.mul_div_cancel_left _ hp.pos]
    have hmask_gp : mask.rotate (g / p) = mask := by
      rw [hgp]
      exact rotate_period_mul mask t hrot r
    have hword_gp : (mask.map f).flatten.rotate ((g / p) * s) = (mask.map f).flatten := by
      rw [flatten_rotate_iff s hs _ hf_len, ← List.map_rotate, hmask_gp]
    exact h p hp hpg hword_gp
  · intro h p hp hpg hword_gp
    rw [flatten_rotate_iff s hs _ hf_len, ← List.map_rotate,
      (List.map_injective_iff.mpr hf_inj).eq_iff] at hword_gp
    have hgp_pos : 0 < g / p := Nat.div_pos (Nat.le_of_dvd hg hpg) hp.pos
    have hgp_lt : g / p < g := Nat.div_lt_self hg hp.one_lt
    have hgp_dvd : g / p ∣ g := Nat.div_dvd_of_dvd hpg
    exact h (g / p) hgp_pos hgp_lt hgp_dvd hword_gp

/-- **Single-site switch breaks periodicity:** switching `a ↦ a'` (`a ≠ a'`) at exactly one of
`g ≥ 2` identical copies of a coprime-signature block ALWAYS produces a primitive word. -/
theorem single_site_switch_primitive (a a' m : List Bool) (g : ℕ) (hg : 2 ≤ g)
    (hs : 0 < a.length + m.length)
    (hco : Nat.Coprime (a.count true + m.count true) (a.length + m.length))
    (hla : a'.length = a.length) (hca : a'.count true = a.count true) (hne : a ≠ a') :
    IsPrimitive (maskedSwitch a a' (List.replicate g m) (true :: List.replicate (g - 1) false)) := by
  set mask := true :: List.replicate (g - 1) false with hmask_def
  have hmlen : mask.length = g := by simp [hmask_def]; omega
  rw [← hmlen, masked_switch_primitivity_iff_of_coprime a a' m mask (by omega) hs hco hla hca hne]
  refine ⟨by omega, fun t ht hlt hrot => ?_⟩
  -- In `mask`, index 0 is `true` and every index `i` with `1 ≤ i < g` is `false`.
  -- So `(mask.rotate t)[0]? = mask[t]? = some false`, whereas `mask[0]? = some true`.
  have hget0 : mask[0]? = some true := by simp [hmask_def]
  have hget_t : mask[t]? = some false := by
    have ht' : t - 1 < g - 1 := by omega
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    simp [hmask_def, show t' < g - 1 by omega]
  have hrot0 : (mask.rotate t)[0]? = mask[t]? := by
    rw [List.rotate_eq_drop_append_take hlt.le,
      List.getElem?_append_left (by rw [List.length_drop]; omega), List.getElem?_drop, Nat.add_zero]
  rw [hrot] at hrot0
  rw [hget0, hget_t] at hrot0
  exact absurd hrot0 (by decide)

/-- **Periodic mask forces periodicity:** if `mask.rotate r = mask` (`0 < r < g`), then the
masked switch on `g` identical blocks is ALWAYS `r * s`-periodic (hence non-primitive). -/
theorem periodic_mask_forces_periodicity (a a' m : List Bool) (mask : List Bool) (r : ℕ)
    (hr0 : 0 < r) (hrlt : r < mask.length) (hs : 0 < a.length + m.length)
    (hla : a'.length = a.length) (hrot : mask.rotate r = mask) :
    (maskedSwitch a a' (List.replicate mask.length m) mask).rotate (r * (a.length + m.length)) =
        maskedSwitch a a' (List.replicate mask.length m) mask ∧
      ¬ IsPrimitive (maskedSwitch a a' (List.replicate mask.length m) mask) := by
  set f : Bool → List Bool := fun b => (if b then a' else a) ++ m
  have hf_eq : maskedSwitch a a' (List.replicate mask.length m) mask = (mask.map f).flatten := by
    unfold maskedSwitch
    congr 1
    suffices ∀ (n : ℕ) (l : List Bool), l.length = n →
        ((List.replicate n m).zip l).map (fun p => (if p.2 then a' else a) ++ p.1) =
          l.map f by
      exact this mask.length mask rfl
    intro n
    induction n with
    | zero =>
      intro l hl
      have : l = [] := List.length_eq_zero_iff.mp hl
      subst this
      simp
    | succ n ih =>
      intro l hl
      cases l with
      | nil => simp at hl
      | cons b rest =>
        simp only [List.replicate_succ, List.zip_cons_cons, List.map_cons]
        congr 1
        exact ih rest (by simpa using hl)
  have hf_len : ∀ b ∈ mask.map f, b.length = a.length + m.length := by
    intro b hb
    obtain ⟨fl, _, rfl⟩ := List.mem_map.mp hb
    cases fl <;> simp [f, hla]
  rw [hf_eq]
  have hrot_w : (mask.map f).flatten.rotate (r * (a.length + m.length)) = (mask.map f).flatten := by
    rw [flatten_rotate_iff (a.length + m.length) hs _ hf_len r, ← List.map_rotate, hrot]
  refine ⟨hrot_w, fun hprim => ?_⟩
  have hlen : (mask.map f).flatten.length = mask.length * (a.length + m.length) := by
    rw [flatten_length_of_uniform (a.length + m.length) _ hf_len, List.length_map]
  have hpos : 0 < r * (a.length + m.length) := Nat.mul_pos hr0 hs
  have hlt : r * (a.length + m.length) < (mask.map f).flatten.length := by
    rw [hlen]
    exact Nat.mul_lt_mul_of_pos_right hrlt hs
  exact hprim.2 _ hpos hlt hrot_w

/-- **Sharpness: without `Nat.Coprime k s`, a uniform `g`-fold switch can destroy primitivity.**
At `g = 3, s = 8, k = 4` (`gcd(4, 8) = 4`), `w = cyclotomicBlocks [1,0] [m₀, m₁, m₂]` (length 24)
is primitive, while the uniform 3-fold switch `w' = cyclotomicBlocks [0,1] [m₀, m₁, m₂]` has
period `12` (`¬ IsPrimitive w'`). -/
theorem uniform_switch_destroys_primitivity_noncoprime :
    let a  := [true, false]
    let a' := [false, true]
    let m₀ := [true, false, false, true, false, true]
    let m₁ := [true, false, false, true, true, false]
    let m₂ := [false, true, false, true, true, false]
    let ms := [m₀, m₁, m₂]
    (∀ m ∈ ms, m.length = 6 ∧ m.count true = 3) ∧
      (cyclotomicBlocks a ms).length = 24 ∧
      (cyclotomicBlocks a ms).count true = 12 ∧
      IsPrimitive (cyclotomicBlocks a ms) ∧
      (cyclotomicBlocks a' ms).rotate 12 = cyclotomicBlocks a' ms ∧
      ¬ IsPrimitive (cyclotomicBlocks a' ms) := by
  intro a a' m₀ m₁ m₂ ms
  have hprim : IsPrimitive (cyclotomicBlocks a ms) := by
    rw [isPrimitive_iff_dvd _ (by decide)]
    intro t ht hlt hdvd
    have hcases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 6 ∨ t = 8 ∨ t = 12 := by
      have h24 : (cyclotomicBlocks a ms).length = 24 := by decide
      rw [h24] at hlt hdvd
      have hmem : t ∈ (List.range 24).filter (fun x => decide (0 < x ∧ x ∣ 24)) := by
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨hlt, ht, hdvd⟩
      have hlist : (List.range 24).filter (fun x => decide (0 < x ∧ x ∣ 24)) =
          [1, 2, 3, 4, 6, 8, 12] := by decide
      rw [hlist] at hmem
      simpa using hmem
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hrot12 : (cyclotomicBlocks a' ms).rotate 12 = cyclotomicBlocks a' ms := by decide
  refine ⟨by decide, by decide, by decide, hprim, hrot12, fun h => ?_⟩
  exact h.2 12 (by decide) (by decide) hrot12

/-! ## 3. Pillar 2: Kernel-certified SLP aperiodicity (`slpGet` & Bařina `g > 1` witnesses) -/

/-- Run a straight-line program recording `(length, instruction)` at each node without expanding
any word. -/
def runLenIns : List Ins → List (ℕ × Ins) → List (ℕ × Ins)
  | [], env => env
  | .bit b :: p, env => runLenIns p ((1, .bit b) :: env)
  | .cat i j :: p, env =>
    let li := (env.getD i (0, .bit false)).1
    let lj := (env.getD j (0, .bit false)).1
    runLenIns p ((li + lj, .cat i j) :: env)

/-- Fuel-bounded structural random-access bit lookup on a `runLenIns` environment. -/
def getAtFuel : ℕ → List (ℕ × Ins) → ℕ → Option Bool
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | _ + 1, (_, .bit b) :: _, pos => if pos == 0 then some b else none
  | fuel + 1, (_, .cat i j) :: rest, pos =>
    let li := (rest.getD i (0, .bit false)).1
    if pos < li then
      getAtFuel fuel (rest.drop i) pos
    else
      getAtFuel fuel (rest.drop j) (pos - li)

/-- Exact `O(|p|)` random-access bit extractor on a straight-line program `p : List Ins`. -/
def slpGet (p : List Ins) (pos : ℕ) : Option Bool :=
  let env := runLenIns p []
  getAtFuel env.length env pos

/-- Soundness invariant coupling a `runLenIns` node stack with the expanded `runWords` stack. -/
inductive EnvSound : List (ℕ × Ins) → List (List Bool) → Prop
  | nil : EnvSound [] []
  | bit (b : Bool) {envL envW} :
      EnvSound envL envW → EnvSound ((1, .bit b) :: envL) ([b] :: envW)
  | cat (i j : ℕ) {envL envW} :
      EnvSound envL envW →
      EnvSound (((envL.getD i (0, .bit false)).1 + (envL.getD j (0, .bit false)).1,
          .cat i j) :: envL)
        ((envW.getD i [] ++ envW.getD j []) :: envW)

private theorem EnvSound.getD_fst {envL envW} (h : EnvSound envL envW) :
    ∀ k, (envL.getD k (0, .bit false)).1 = (envW.getD k []).length := by
  induction h with
  | nil => intro k; simp
  | bit b h ih =>
    intro k
    cases k with
    | zero => simp
    | succ k => simp only [List.getD_cons_succ]; exact ih k
  | cat i j h ih =>
    intro k
    cases k with
    | zero =>
      simp only [List.getD_cons_zero, List.length_append]
      rw [ih i, ih j]
    | succ k => simp only [List.getD_cons_succ]; exact ih k

private theorem EnvSound.drop {envL envW} (h : EnvSound envL envW) :
    ∀ k, EnvSound (envL.drop k) (envW.drop k) := by
  induction h with
  | nil => intro k; simp [EnvSound.nil]
  | bit b h ih =>
    intro k
    cases k with
    | zero => exact EnvSound.bit b h
    | succ k => simp only [List.drop_succ_cons]; exact ih k
  | cat i j h ih =>
    intro k
    cases k with
    | zero => exact EnvSound.cat i j h
    | succ k => simp only [List.drop_succ_cons]; exact ih k

private theorem headD_drop_eq_getD {α : Type*} (l : List α) (d : α) (k : ℕ) :
    (l.drop k).headD d = l.getD k d := by
  induction l generalizing k with
  | nil => simp
  | cons a t ih =>
    cases k with
    | zero => simp
    | succ k => simp only [List.drop_succ_cons, List.getD_cons_succ]; exact ih k

theorem EnvSound.runLenIns (p : List Ins) {envL envW} (h : EnvSound envL envW) :
    EnvSound (Collatz.Wave14E.runLenIns p envL) (runWords p envW) := by
  induction p generalizing envL envW with
  | nil => exact h
  | cons ins p ih =>
    cases ins with
    | bit b => exact ih (EnvSound.bit b h)
    | cat i j => exact ih (EnvSound.cat i j h)

theorem getAtFuel_eq (fuel : ℕ) :
    ∀ {envL envW} (pos : ℕ), EnvSound envL envW → envL.length ≤ fuel →
      getAtFuel fuel envL pos = (envW.headD [])[pos]? := by
  induction fuel with
  | zero =>
    intro envL envW pos h hlen
    cases h with
    | nil => simp [getAtFuel]
    | bit _ _ => simp at hlen
    | cat _ _ _ => simp at hlen
  | succ fuel ih =>
    intro envL envW pos h hlen
    cases h with
    | nil => simp [getAtFuel]
    | bit b h' =>
      cases pos with
      | zero => simp [getAtFuel]
      | succ pos => simp [getAtFuel]
    | cat i j h' =>
      rename_i restL restW
      simp only [getAtFuel, List.headD_cons]
      have hli : (restL.getD i (0, .bit false)).1 = (restW.getD i []).length := h'.getD_fst i
      have hrest_le : restL.length ≤ fuel := by
        simp only [List.length_cons] at hlen
        omega
      split_ifs with hlt
      · have hlt' : pos < (restW.getD i []).length := by omega
        rw [ih pos (h'.drop i) (by rw [List.length_drop]; omega),
          headD_drop_eq_getD, List.getElem?_append_left hlt']
      · have hge' : (restW.getD i []).length ≤ pos := by omega
        rw [hli, ih (pos - (restW.getD i []).length) (h'.drop j)
            (by rw [List.length_drop]; omega),
          headD_drop_eq_getD, List.getElem?_append_right hge']

/-- **Exact soundness of the SLP bit extractor:** `slpGet p pos = (slpWord p)[pos]?` for every
straight-line program `p` and every index `pos : ℕ`, with zero word expansion. -/
theorem slpGet_eq (p : List Ins) (pos : ℕ) : slpGet p pos = (slpWord p)[pos]? := by
  unfold slpGet slpWord
  exact getAtFuel_eq (runLenIns p []).length pos (EnvSound.runLenIns p EnvSound.nil) (le_refl _)

/-- Indexing a rotated list: for `pos < w.length`, `(w.rotate t)[pos]? = w[(pos + t) % w.length]?`. -/
theorem getElem?_rotate {α : Type*} (w : List α) (t pos : ℕ) (hpos : pos < w.length) :
    (w.rotate t)[pos]? = w[(pos + t) % w.length]? := by
  have hS : 0 < w.length := lt_of_le_of_lt (Nat.zero_le pos) hpos
  rw [← List.rotate_mod]
  set r := t % w.length with hr_def
  have hr_lt : r < w.length := Nat.mod_lt t hS
  rw [List.rotate_eq_drop_append_take hr_lt.le]
  have hmod_eq : (pos + t) % w.length = (pos + r) % w.length := by
    rw [hr_def, Nat.add_mod, Nat.add_mod pos (t % w.length), Nat.mod_mod]
  rw [hmod_eq]
  by_cases hlt : pos < w.length - r
  · have hdl : pos < (w.drop r).length := by rw [List.length_drop]; omega
    rw [List.getElem?_append_left hdl, List.getElem?_drop, Nat.add_comm r pos,
      Nat.mod_eq_of_lt (by omega)]
  · have hdl : (w.drop r).length ≤ pos := by rw [List.length_drop]; omega
    rw [List.getElem?_append_right hdl, List.length_drop,
      List.getElem?_take_of_lt (by omega)]
    congr 1
    have hsum : pos + r = (pos - (w.length - r)) + w.length := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Two differing bit positions `t` apart refute `w.rotate t = w`. -/
theorem not_rotate_of_getElem?_ne (w : List Bool) (t pos : ℕ) (b₁ b₂ : Bool)
    (hpos : pos < w.length) (h1 : w[pos]? = some b₁)
    (h2 : w[(pos + t) % w.length]? = some b₂) (hne : b₁ ≠ b₂) : w.rotate t ≠ w := by
  intro hrot
  have h := getElem?_rotate w t pos hpos
  rw [hrot, h1, h2] at h
  exact hne (Option.some.inj h)

/-- Decidable single-shift refutation check on an SLP `p` of length `S`. -/
def slpShiftCheck (p : List Ins) (S t pos : ℕ) : Bool :=
  let env := runLenIns p []
  let b1 := getAtFuel env.length env pos
  let b2 := getAtFuel env.length env ((pos + t) % S)
  decide (pos < S) && b1.isSome && b2.isSome && (b1 != b2)

/-- **Kernel-checkable shift refutation for an SLP.** -/
theorem slp_not_rotate_of_witness (p : List Ins) (S t pos : ℕ) (hlen : (slpWord p).length = S)
    (hchk : slpShiftCheck p S t pos = true) : (slpWord p).rotate t ≠ slpWord p := by
  simp only [slpShiftCheck, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hchk
  obtain ⟨⟨⟨hpos, hb1⟩, hb2⟩, hne⟩ := hchk
  have he1 : getAtFuel (runLenIns p []).length (runLenIns p []) pos = (slpWord p)[pos]? :=
    slpGet_eq p pos
  have he2 : getAtFuel (runLenIns p []).length (runLenIns p []) ((pos + t) % S) =
      (slpWord p)[(pos + t) % S]? := slpGet_eq p ((pos + t) % S)
  rw [he1] at hb1 hne
  rw [he2] at hb2 hne
  obtain ⟨b₁, h1⟩ := Option.isSome_iff_exists.mp hb1
  obtain ⟨b₂, h2⟩ := Option.isSome_iff_exists.mp hb2
  rw [h1, h2] at hne
  apply not_rotate_of_getElem?_ne (slpWord p) t pos b₁ b₂ (by omega) h1 (by rwa [hlen])
  intro heq
  apply hne
  rw [heq]

/-- **Kernel-checkable `g = 2` SLP primitivity.** -/
theorem slp_primitive_g2 (p : List Ins) (s k pos : ℕ) (hs : 0 < s) (hco : Nat.Coprime k s)
    (hlen : (slpWord p).length = 2 * s) (hcnt : (slpWord p).count true = 2 * k)
    (hchk : slpShiftCheck p (2 * s) s pos = true) : IsPrimitive (slpWord p) :=
  (isPrimitive_g2_iff (slpWord p) s k hs hco hlen hcnt).mpr
    (slp_not_rotate_of_witness p (2 * s) s pos hlen hchk)

/-- **Kernel-checkable `g = 4` SLP primitivity:** one witness index suffices for all divisors of `4`. -/
theorem slp_primitive_g4 (p : List Ins) (s k pos : ℕ) (hs : 0 < s) (hco : Nat.Coprime k s)
    (hlen : (slpWord p).length = 4 * s) (hcnt : (slpWord p).count true = 4 * k)
    (hchk : slpShiftCheck p (4 * s) (2 * s) pos = true) : IsPrimitive (slpWord p) :=
  (isPrimitive_g4_iff (slpWord p) s k hs hco hlen hcnt).mpr
    (slp_not_rotate_of_witness p (4 * s) (2 * s) pos hlen hchk)

/-- **Kernel-checkable `g = 6` SLP primitivity:** two witness indices (for `p = 2` and `p = 3`)
certify primitivity across all proper shifts of `6 * s`. -/
theorem slp_primitive_g6 (p : List Ins) (s k pos2 pos3 : ℕ) (hs : 0 < s) (hco : Nat.Coprime k s)
    (hlen : (slpWord p).length = 6 * s) (hcnt : (slpWord p).count true = 6 * k)
    (hchk2 : slpShiftCheck p (6 * s) (3 * s) pos2 = true)
    (hchk3 : slpShiftCheck p (6 * s) (2 * s) pos3 = true) : IsPrimitive (slpWord p) :=
  (isPrimitive_g6_iff (slpWord p) s k hs hco hlen hcnt).mpr
    ⟨slp_not_rotate_of_witness p (6 * s) (3 * s) pos2 hlen hchk2,
     slp_not_rotate_of_witness p (6 * s) (2 * s) pos3 hlen hchk3⟩

/-- **Algebraic `Q_d` non-periodicity obstruction:** if `w` has length `d * t`, odd count
`d * kt`, and period `t`, then `Q_d(2^t, 3^kt)` divides `C(w)`. Contrapositively, any modulus `q`
dividing `Q_d(2^t, 3^kt)` that does not divide `C(w)` refutes `w.rotate t = w`. -/
theorem not_rotate_of_Q_non_dvd (w : List Bool) (d t kt q : ℕ) (hd : 0 < d) (ht : 0 < t)
    (hlen : w.length = d * t) (hcnt : w.count true = d * kt)
    (hqQ : q ∣ geomSum d (2 ^ t) (3 ^ kt)) (hqC : ¬ q ∣ ghostSum w) : w.rotate t ≠ w := by
  intro hrot
  have ht_dvd : t ∣ w.length := ⟨d, by linarith⟩
  have hrep := word_eq_replicate_of_rotate w t ht_dvd hrot
  have hdiv : w.length / t = d := by rw [hlen, Nat.mul_div_cancel d ht]
  rw [hdiv] at hrep
  set u := w.take t with hu_def
  have hul : u.length = t := by
    rw [hu_def, List.length_take]
    have : t ≤ w.length := by rw [hlen]; exact Nat.le_mul_of_pos_left t hd
    exact Nat.min_eq_left this
  have huc : u.count true = kt := by
    have h1 : w.count true = d * u.count true := by
      conv_lhs => rw [hrep]
      rw [flatten_count_of_uniform (u.count true) _ (fun b hb => by rw [List.eq_of_mem_replicate hb]),
        List.length_replicate]
    rw [hcnt] at h1
    exact (Nat.eq_of_mul_eq_mul_left hd h1).symm
  have hC : ghostSum w = geomSum d (2 ^ t) (3 ^ kt) * ghostSum u := by
    conv_lhs => rw [hrep]
    rw [ghostSum_replicate, hul, huc]
  exact hqC (hC ▸ dvd_mul_of_dvd_left hqQ (ghostSum u))

/-! ### Simultaneous kernel certification (Aperiodicity + Bařina Floor ≥ `2^71` + Prime Cancellation) -/

private theorem mul_pow_mono (a b D : ℕ) (h : a ≤ b) : 2 ^ a * D ≤ 2 ^ b * D :=
  Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by decide) h)

/-- **Simultaneous kernel certification of `progN23G4` (`n = 23`, `g = 4`, `S = 871,907,178,468`):**
exact signature, `IsPrimitive` (aperiodic, refuted at `pos = 548`), rational cycle floor
`≥ 2^74 ≥ 2^71`, and full prime cancellation `M ∣ C(w)` and `M ∣ 2^S - 3^K`. -/
theorem barina_n23_g4_certified_aperiodic :
    let w := slpWord progN23G4
    let S := 4 * 217976794617
    let K := 4 * 137528045312
    let M := 5 * 61 * 67 * 137 * 613 * 7366361
    w.length = S ∧ w.count true = K ∧ IsPrimitive w ∧
      M ∣ ghostSum w ∧ (M : ℤ) ∣ 2 ^ S - 3 ^ K ∧ 3 ^ K < 2 ^ S ∧
      ∀ j, 2 ^ 71 * (2 ^ S - 3 ^ K) ≤ (ghostStep (2 ^ S - 3 ^ K))^[j] (ghostSum w) := by
  have hk := barina_n23_g4_knapsack_witness
  have hf := barina_wave12_witness_floors.2.1
  have hS : 871907178468 = 4 * 217976794617 := by decide
  have hK : 550112181248 = 4 * 137528045312 := by decide
  rw [hS, hK] at hf
  have hp : IsPrimitive (slpWord progN23G4) :=
    slp_primitive_g4 progN23G4 217976794617 137528045312 548 (by decide) (by decide)
      hk.1 hk.2.1 (by decide +kernel)
  exact ⟨hk.1, hk.2.1, hp, hk.2.2.1, hk.2.2.2, hf.1, fun j =>
    le_trans (mul_pow_mono 71 74 _ (by decide)) (hf.2 j)⟩

/-- **Simultaneous kernel certification of `progN27G4` (`n = 27`, `g = 4`, `S = 73,362,960,762,816`):**
73-trillion-letter switched SLP with kernel-certified `IsPrimitive` (aperiodic, refuted at
`pos = 231`), rational cycle floor `≥ 2^87 ≥ 2^71`, and 75-bit prime cancellation across
`Φ_1`, `Φ_2`, and `Φ_4`. -/
theorem barina_n27_g4_certified_aperiodic :
    let w := slpWord progN27G4
    let S := 4 * 18340740190704
    let K := 4 * 11571718688839
    let M := 5 * 23 * 61 * 73 * 563 * 787 * 1907 * 2389 * 18661
    w.length = S ∧ w.count true = K ∧ IsPrimitive w ∧
      M ∣ ghostSum w ∧ (M : ℤ) ∣ 2 ^ S - 3 ^ K ∧ 3 ^ K < 2 ^ S ∧
      ∀ j, 2 ^ 71 * (2 ^ S - 3 ^ K) ≤ (ghostStep (2 ^ S - 3 ^ K))^[j] (ghostSum w) := by
  have hk := barina_n27_g4_knapsack_witness
  have hf := barina_wave12_witness_floors.2.2
  have hS : 73362960762816 = 4 * 18340740190704 := by decide
  have hK : 46286874755356 = 4 * 11571718688839 := by decide
  rw [hS, hK] at hf
  have hp : IsPrimitive (slpWord progN27G4) :=
    slp_primitive_g4 progN27G4 18340740190704 11571718688839 231 (by decide) (by decide)
      hk.1 hk.2.1 (by decide +kernel)
  exact ⟨hk.1, hk.2.1, hp, hk.2.2.1, hk.2.2.2, hf.1, fun j =>
    le_trans (mul_pow_mono 71 87 _ (by decide)) (hf.2 j)⟩

/-- Fresh multi-prime `g = 6` Bařina-scale switched SLP at convergent `n = 23`
(`S = 6 * 217,976,794,617 = 1,307,860,767,702`, 505 instructions, cancelling every prime
`< 2^25` of `2^(6S) - 3^(6K)` across `Φ_2` and `Φ_3`). -/
private noncomputable def progN23G6 : List Ins := [
  .bit true, .bit false, .cat 1 0, .cat 0 2, .cat 0 0, .cat 1 1, .cat 0 3, .cat 2 0,
  .cat 0 5, .cat 2 2, .cat 0 6, .cat 7 0, .cat 3 0, .cat 2 6, .cat 1 0, .cat 0 4,
  .cat 5 5, .cat 6 0, .cat 0 11, .cat 0 8, .cat 0 0, .cat 0 0, .cat 6 0, .cat 0 4,
  .cat 4 4, .cat 0 0, .cat 6 0, .cat 0 8, .cat 4 0, .cat 0 9, .cat 26 26, .cat 0 24,
  .cat 0 29, .cat 22 29, .cat 1 0, .cat 24 28, .cat 1 0, .cat 10 0, .cat 0 10, .cat 0 19,
  .cat 10 0, .cat 13 13, .cat 0 22, .cat 0 0, .cat 0 0, .cat 2 0, .cat 1 1, .cat 0 0,
  .cat 2 0, .cat 8 0, .cat 0 22, .cat 8 8, .cat 9 0, .cat 1 1, .cat 1 0, .cat 1 1,
  .cat 0 0, .cat 2 0, .cat 0 30, .cat 8 0, .cat 0 17, .cat 2 2, .cat 0 19, .cat 2 0,
  .cat 0 5, .cat 0 2, .cat 3 3, .cat 0 8, .cat 2 0, .cat 1 6, .cat 0 2, .cat 0 0,
  .cat 0 0, .cat 1 0, .cat 1 1, .cat 0 0, .cat 2 0, .cat 1 1, .cat 1 0, .cat 10 0,
  .cat 0 10, .cat 0 10, .cat 11 11, .cat 12 0, .cat 1 1, .cat 1 0, .cat 1 1, .cat 0 0,
  .cat 2 0, .cat 1 1, .cat 1 0, .cat 0 21, .cat 0 21, .cat 0 0, .cat 1 0, .cat 13 0,
  .cat 0 4, .cat 4 4, .cat 0 0, .cat 0 7, .cat 0 0, .cat 4 0, .cat 0 9, .cat 0 3,
  .cat 4 4, .cat 5 0, .cat 0 13, .cat 3 0, .cat 1 8, .cat 0 2, .cat 0 0, .cat 0 0,
  .cat 1 0, .cat 1 1, .cat 1 0, .cat 7 0, .cat 0 7, .cat 0 7, .cat 8 8, .cat 9 0,
  .cat 1 1, .cat 1 0, .cat 1 1, .cat 1 0, .cat 0 15, .cat 0 15, .cat 0 0, .cat 0 0,
  .cat 0 0, .cat 11 0, .cat 0 5, .cat 5 5, .cat 0 0, .cat 0 0, .cat 8 0, .cat 0 10,
  .cat 5 0, .cat 0 11, .cat 131 131, .cat 135 128, .cat 1 0, .cat 134 130, .cat 1 0, .cat 0 132,
  .cat 124 0, .cat 125 125, .cat 126 0, .cat 2 0, .cat 0 129, .cat 142 142, .cat 139 146, .cat 1 0,
  .cat 145 141, .cat 1 0, .cat 0 143, .cat 135 0, .cat 136 136, .cat 137 0, .cat 2 0, .cat 0 140,
  .cat 11 0, .cat 0 141, .cat 119 119, .cat 0 0, .cat 1 0, .cat 1 1, .cat 0 0, .cat 2 0,
  .cat 6 0, .cat 0 141, .cat 0 111, .cat 0 128, .cat 0 109, .cat 0 114, .cat 0 111, .cat 0 107,
  .cat 105 105, .cat 0 0, .cat 1 0, .cat 1 1, .cat 0 0, .cat 2 0, .cat 1 1, .cat 1 0,
  .cat 8 0, .cat 0 115, .cat 0 115, .cat 94 94, .cat 95 0, .cat 2 0, .cat 0 98, .cat 91 91,
  .cat 1 0, .cat 0 100, .cat 0 94, .cat 0 88, .cat 86 86, .cat 0 0, .cat 1 0, .cat 1 1,
  .cat 1 0, .cat 5 0, .cat 0 93, .cat 0 93, .cat 78 78, .cat 0 0, .cat 0 0, .cat 3 0,
  .cat 0 83, .cat 0 73, .cat 0 84, .cat 73 0, .cat 192 192, .cat 209 209, .cat 0 207, .cat 0 212,
  .cat 205 212, .cat 1 0, .cat 211 207, .cat 1 0, .cat 0 209, .cat 8 0, .cat 202 202, .cat 1 0,
  .cat 0 205, .cat 205 205, .cat 6 215, .cat 1 0, .cat 208 208, .cat 1 0, .cat 0 211, .cat 6 0,
  .cat 0 212, .cat 226 226, .cat 223 230, .cat 1 0, .cat 225 229, .cat 1 0, .cat 0 227, .cat 219 0,
  .cat 220 220, .cat 221 0, .cat 2 0, .cat 0 224, .cat 0 216, .cat 0 225, .cat 13 0, .cat 204 204,
  .cat 0 0, .cat 206 0, .cat 1 1, .cat 0 0, .cat 2 0, .cat 6 0, .cat 0 226, .cat 0 196,
  .cat 0 213, .cat 0 194, .cat 0 199, .cat 0 196, .cat 0 192, .cat 190 190, .cat 0 0, .cat 1 0,
  .cat 1 1, .cat 0 0, .cat 2 0, .cat 1 1, .cat 1 0, .cat 8 0, .cat 0 200, .cat 0 200,
  .cat 179 179, .cat 180 0, .cat 2 0, .cat 0 183, .cat 176 176, .cat 1 0, .cat 0 185, .cat 0 179,
  .cat 0 173, .cat 171 171, .cat 0 0, .cat 1 0, .cat 1 1, .cat 1 0, .cat 5 0, .cat 0 178,
  .cat 0 178, .cat 163 163, .cat 0 0, .cat 0 0, .cat 3 0, .cat 0 168, .cat 0 158, .cat 0 169,
  .cat 84 0, .cat 277 277, .cat 278 0, .cat 284 288, .cat 1 0, .cat 0 281, .cat 0 283, .cat 283 283,
  .cat 284 0, .cat 301 301, .cat 0 299, .cat 0 304, .cat 304 297, .cat 1 0, .cat 303 299, .cat 1 0,
  .cat 0 301, .cat 8 0, .cat 0 294, .cat 0 296, .cat 13 0, .cat 0 297, .cat 298 298, .cat 304 308,
  .cat 1 0, .cat 301 301, .cat 1 0, .cat 0 304, .cat 0 296, .cat 0 305, .cat 8 0, .cat 284 284,
  .cat 0 0, .cat 286 0, .cat 1 1, .cat 0 0, .cat 2 0, .cat 6 0, .cat 0 306, .cat 0 276,
  .cat 0 293, .cat 0 274, .cat 0 279, .cat 0 276, .cat 0 272, .cat 270 270, .cat 0 0, .cat 1 0,
  .cat 1 1, .cat 0 0, .cat 2 0, .cat 1 1, .cat 1 0, .cat 8 0, .cat 0 280, .cat 0 280,
  .cat 259 259, .cat 260 0, .cat 2 0, .cat 0 263, .cat 256 256, .cat 1 0, .cat 0 265, .cat 0 259,
  .cat 0 253, .cat 251 251, .cat 0 0, .cat 1 0, .cat 1 1, .cat 1 0, .cat 5 0, .cat 0 258,
  .cat 0 258, .cat 243 243, .cat 0 0, .cat 0 0, .cat 3 0, .cat 0 248, .cat 0 238, .cat 0 249,
  .cat 79 0, .cat 357 357, .cat 0 0, .cat 364 368, .cat 1 0, .cat 0 362, .cat 354 0, .cat 0 363,
  .cat 364 364, .cat 365 0, .cat 148 375, .cat 1 0, .cat 0 368, .cat 0 370, .cat 0 362, .cat 0 371,
  .cat 8 0, .cat 350 350, .cat 0 0, .cat 352 0, .cat 1 1, .cat 0 0, .cat 2 0, .cat 6 0,
  .cat 0 372, .cat 0 342, .cat 0 359, .cat 0 340, .cat 0 345, .cat 0 342, .cat 0 338, .cat 336 336,
  .cat 0 0, .cat 1 0, .cat 1 1, .cat 0 0, .cat 2 0, .cat 1 1, .cat 1 0, .cat 8 0,
  .cat 0 346, .cat 0 346, .cat 325 325, .cat 326 0, .cat 2 0, .cat 0 329, .cat 322 322, .cat 1 0,
  .cat 0 331, .cat 0 325, .cat 0 319, .cat 317 317, .cat 0 0, .cat 1 0, .cat 1 1, .cat 1 0,
  .cat 5 0, .cat 0 324, .cat 0 324, .cat 309 309, .cat 0 0, .cat 0 0, .cat 3 0, .cat 0 314,
  .cat 0 304, .cat 0 315, .cat 65 0, .cat 416 428, .cat 417 206, .cat 1 0, .cat 0 426, .cat 427 427,
  .cat 0 0, .cat 412 438, .cat 1 0, .cat 0 432, .cat 0 424, .cat 0 433, .cat 7 0, .cat 412 412,
  .cat 0 0, .cat 414 0, .cat 1 1, .cat 0 0, .cat 2 0, .cat 6 0, .cat 0 434, .cat 0 404,
  .cat 0 421, .cat 0 402, .cat 0 407, .cat 0 404, .cat 0 400, .cat 398 398, .cat 0 0, .cat 1 0,
  .cat 1 1, .cat 0 0, .cat 2 0, .cat 1 1, .cat 1 0, .cat 8 0, .cat 0 408, .cat 0 408,
  .cat 387 387, .cat 388 0, .cat 2 0, .cat 0 391, .cat 384 384, .cat 1 0, .cat 0 393, .cat 0 387,
  .cat 0 381, .cat 379 379, .cat 0 0, .cat 1 0, .cat 1 1, .cat 1 0, .cat 5 0, .cat 0 386,
  .cat 0 386, .cat 371 371, .cat 0 0, .cat 0 0, .cat 3 0, .cat 0 376, .cat 0 366, .cat 0 377,
  .cat 61 0]

/-- **Simultaneous dual-prime kernel certification of `progN23G6` (`n = 23`, `g = 6`,
`S = 1,307,860,767,702`):** composite `g = 2 * 3` witness simultaneously certified in Lean's
kernel for **aperiodicity** (`IsPrimitive`, refuting both `p = 2` shift `3 * S_23` and `p = 3`
shift `2 * S_23` at `pos = 9`), **Bařina floor `≥ 2^74 ≥ 2^71`**, and **full prime cancellation**
of every prime `< 2^25` dividing `2^(6S) - 3^(6K)` (`M = 7 * 67 * 73 * 425857`). -/
theorem barina_n23_g6_certified_aperiodic :
    let w := slpWord progN23G6
    let S := 6 * 217976794617
    let K := 6 * 137528045312
    let M := 7 * 67 * 73 * 425857
    w.length = S ∧ w.count true = K ∧ IsPrimitive w ∧
      M ∣ ghostSum w ∧ (M : ℤ) ∣ 2 ^ S - 3 ^ K ∧ 3 ^ K < 2 ^ S ∧
      ∀ j, 2 ^ 74 * (2 ^ S - 3 ^ K) ≤ (ghostStep (2 ^ S - 3 ^ K))^[j] (ghostSum w) := by
  have hk := slp_certificate (7 * 67 * 73 * 425857) (6 * 217976794617) (6 * 137528045312)
    4527415544 progN23G6 (by decide +kernel)
  have hf := slp_floor 256 (2 ^ 74) (6 * 217976794617) (6 * 137528045312) progN23G6
    (by decide +kernel)
  have hp : IsPrimitive (slpWord progN23G6) :=
    slp_primitive_g6 progN23G6 217976794617 137528045312 9 9 (by decide) (by decide)
      hk.1 hk.2.1 (by decide +kernel) (by decide +kernel)
  exact ⟨hk.1, hk.2.1, hp, hk.2.2.1, hk.2.2.2, hf.2.2.1, hf.2.2.2⟩

/-! ## 4. Pillar 3: High-spread `3n + d` arc bounds & small-`d` square-window champions -/

/-- **Universal exact arc-growth bound:** along any trace `w` of `3n + d` (`d` odd) from `x` to
`y`, `2 ^ k * (y + d) ≤ 3 ^ k * (x + d)`, where `k = w.count true`. -/
theorem arc_growth_bound (d : ℕ) (hd : d % 2 = 1) (w : List Bool) (x y : ℕ)
    (htr : ghostTrace d w x y) :
    2 ^ w.count true * (y + d) ≤ 3 ^ w.count true * (x + d) := by
  induction w generalizing x with
  | nil =>
    have hxy : x = y := htr
    simp [hxy]
  | cons b t ih =>
    obtain ⟨hb, ht⟩ := htr
    have hrec := ih _ ht
    cases b with
    | false =>
      have hx : x % 2 = 0 := by simpa using hb
      have hstep : ghostStep d x ≤ x := by
        unfold ghostStep
        split <;> omega
      simp only [List.count_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact le_trans hrec (Nat.mul_le_mul_left _ (Nat.add_le_add_right hstep d))
    | true =>
      have hx : x % 2 = 1 := by simpa using hb
      have hstep : 2 * (ghostStep d x + d) = 3 * (x + d) := by
        unfold ghostStep
        split <;> omega
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, pow_succ]
      calc 2 ^ t.count true * 2 * (y + d)
          = 2 * (2 ^ t.count true * (y + d)) := by ring
        _ ≤ 2 * (3 ^ t.count true * (ghostStep d x + d)) := Nat.mul_le_mul_left 2 hrec
        _ = 3 ^ t.count true * (2 * (ghostStep d x + d)) := by ring
        _ = 3 ^ t.count true * (3 * (x + d)) := by rw [hstep]
        _ = 3 ^ t.count true * 3 * (x + d) := by ring

/-- **Universal exact arc-fall bound:** along any trace `w` of `3n + d` (`d` odd) from `x` to `y`,
`3 ^ k * x ≤ 2 ^ s * y`. -/
theorem arc_fall_bound (d : ℕ) (hd : d % 2 = 1) (w : List Bool) (x y : ℕ)
    (htr : ghostTrace d w x y) :
    3 ^ w.count true * x ≤ 2 ^ w.length * y := by
  have heq := ghostTrace_equation d hd w x y htr
  omega

/-- **Sharp Bařina-scale square-escape climb lower bound:** any `3n + 1` trace climbing from
`x ≥ 2^71` to `y ≥ x^2` must contain at least **122** odd steps (`3^121 * (2^71 + 1) <
2^121 * (2^142 + 1)`). -/
theorem square_escape_climb_lower (w : List Bool) (x y : ℕ)
    (hx : 2 ^ 71 ≤ x) (hy : x ^ 2 ≤ y) (htr : ghostTrace 1 w x y) :
    122 ≤ w.count true := by
  have hgrow := arc_growth_bound 1 (by decide) w x y htr
  have h1 : 2 ^ w.count true * (x ^ 2 + 1) ≤ 3 ^ w.count true * (x + 1) :=
    le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hy 1)) hgrow
  have hratio : 2 ^ 71 * (x + 1) ≤ x ^ 2 + 1 + 2 ^ 71 := by
    nlinarith
  -- Cleaner direct monotone step: `(x^2 + 1) / (x + 1) ≥ (2^142 + 1) / (2^71 + 1)` since `x ≥ 2^71`
  have hmono : (2 ^ 142 + 1) * (x + 1) ≤ (x ^ 2 + 1) * (2 ^ 71 + 1) := by
    have hsq : (2 ^ 71 : ℕ) ^ 2 = 2 ^ 142 := by norm_num
    nlinarith
  have h2 : 2 ^ w.count true * (2 ^ 142 + 1) ≤ 3 ^ w.count true * (2 ^ 71 + 1) := by
    have hmul : 2 ^ w.count true * (2 ^ 142 + 1) * (x + 1) ≤
        3 ^ w.count true * (2 ^ 71 + 1) * (x + 1) := by
      calc 2 ^ w.count true * (2 ^ 142 + 1) * (x + 1)
          = 2 ^ w.count true * ((2 ^ 142 + 1) * (x + 1)) := by ring
        _ ≤ 2 ^ w.count true * ((x ^ 2 + 1) * (2 ^ 71 + 1)) := Nat.mul_le_mul_left _ hmono
        _ = (2 ^ w.count true * (x ^ 2 + 1)) * (2 ^ 71 + 1) := by ring
        _ ≤ (3 ^ w.count true * (x + 1)) * (2 ^ 71 + 1) := Nat.mul_le_mul_right _ h1
        _ = 3 ^ w.count true * (2 ^ 71 + 1) * (x + 1) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  by_contra hlt
  have hk_le : w.count true ≤ 121 := by omega
  have hpow_le : 3 ^ w.count true * 2 ^ 121 ≤ 3 ^ 121 * 2 ^ w.count true := by
    obtain ⟨d, hd⟩ : ∃ d, 121 = w.count true + d := ⟨121 - w.count true, by omega⟩
    rw [hd, pow_add, pow_add]
    have h23 : 2 ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by decide) d
    calc 3 ^ w.count true * (2 ^ w.count true * 2 ^ d)
        = 3 ^ w.count true * 2 ^ w.count true * 2 ^ d := by ring
      _ ≤ 3 ^ w.count true * 2 ^ w.count true * 3 ^ d := Nat.mul_le_mul_left _ h23
      _ = 3 ^ w.count true * 3 ^ d * 2 ^ w.count true := by ring
  have hsharp : 3 ^ 121 * (2 ^ 71 + 1) < 2 ^ 121 * (2 ^ 142 + 1) := by decide
  have hbad : 2 ^ w.count true * (2 ^ 121 * (2 ^ 142 + 1)) ≤
      2 ^ w.count true * (3 ^ 121 * (2 ^ 71 + 1)) := by
    calc 2 ^ w.count true * (2 ^ 121 * (2 ^ 142 + 1))
        = (2 ^ w.count true * (2 ^ 142 + 1)) * 2 ^ 121 := by ring
      _ ≤ (3 ^ w.count true * (2 ^ 71 + 1)) * 2 ^ 121 := Nat.mul_le_mul_right _ h2
      _ = (3 ^ w.count true * 2 ^ 121) * (2 ^ 71 + 1) := by ring
      _ ≤ (3 ^ 121 * 2 ^ w.count true) * (2 ^ 71 + 1) := Nat.mul_le_mul_right _ hpow_le
      _ = 2 ^ w.count true * (3 ^ 121 * (2 ^ 71 + 1)) := by ring
  have hlt' := Nat.mul_lt_mul_of_pos_left hsharp (Nat.pos_of_ne_zero (by positivity : 2 ^ w.count true ≠ 0))
  omega

/-- **Sharp Bařina-scale square-escape fall lower bound:** any `3n + 1` return trace from
`y ≥ x^2` back to `x ≥ 2^71` satisfies `3 ^ w.count true * 2 ^ 71 ≤ 2 ^ w.length` and, when
`w` contains at least one odd step (or strictly `y > x^2`), `72 ≤ w.length`. -/
theorem square_escape_fall_lower (w : List Bool) (x y : ℕ)
    (hx : 2 ^ 71 ≤ x) (hy : x ^ 2 ≤ y) (htr : ghostTrace 1 w y x) :
    3 ^ w.count true * 2 ^ 71 ≤ 2 ^ w.length ∧ (0 < w.count true → 72 ≤ w.length) := by
  have hfall := arc_fall_bound 1 (by decide) w y x htr
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have h1 : 3 ^ w.count true * x * x ≤ 2 ^ w.length * x := by
    calc 3 ^ w.count true * x * x = 3 ^ w.count true * x ^ 2 := by ring
      _ ≤ 3 ^ w.count true * y := Nat.mul_le_mul_left _ hy
      _ ≤ 2 ^ w.length * x := hfall
  have h2 : 3 ^ w.count true * x ≤ 2 ^ w.length := Nat.le_of_mul_le_mul_right h1 hx0
  have h3 : 3 ^ w.count true * 2 ^ 71 ≤ 2 ^ w.length :=
    le_trans (Nat.mul_le_mul_left _ hx) h2
  refine ⟨h3, fun hk => ?_⟩
  have h3k : 3 ≤ 3 ^ w.count true := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ w.count true := Nat.pow_le_pow_right (by decide) hk
  have hpow : 2 ^ 72 < 2 ^ w.length := by
    calc 2 ^ 72 = 2 * 2 ^ 71 := by norm_num
      _ < 3 * 2 ^ 71 := by omega
      _ ≤ 3 ^ w.count true * 2 ^ 71 := Nat.mul_le_mul_right _ h3k
      _ ≤ 2 ^ w.length := h3
  have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  omega

/-- **Minimum total length of a Bařina-scale square-window-escaping `3n + 1` cycle:**
combining the climbing arc (`w₁`) and falling arc (`w₂`), any cycle with `x ≥ 2^71`, `y ≥ x^2`,
and `0 < w₂.count true` has `122 ≤ (w₁ ++ w₂).count true` and `194 ≤ (w₁ ++ w₂).length`. -/
theorem square_escape_cycle_min_length (w₁ w₂ : List Bool) (x y : ℕ)
    (hx : 2 ^ 71 ≤ x) (hy : x ^ 2 ≤ y)
    (h1 : ghostTrace 1 w₁ x y) (h2 : ghostTrace 1 w₂ y x) (hk2 : 0 < w₂.count true) :
    122 ≤ (w₁ ++ w₂).count true ∧ 194 ≤ (w₁ ++ w₂).length := by
  have hc := square_escape_climb_lower w₁ x y hx hy h1
  have hf := (square_escape_fall_lower w₂ x y hx hy h2).2 hk2
  have hl1 : w₁.count true ≤ w₁.length := List.count_le_length
  simp only [List.count_append, List.length_append]
  omega

/-! ### Small-`d` spread champions (`d = 11`, `d = 19`, `d = 307`) -/

/-- **Smallest odd `d` with a rational square-window escape having `min > d`:**
`3n + 11` has a primitive 4-circuit cycle (`(K, S) = (8, 14)`) with valleys `[13, 35, 29, 31]`,
`min = 13 > 11` and `13^2 = 169 < 385 = 35 * 11` (strictly smaller `d` than Wave 13D's `d = 13`). -/
theorem plus11_escapes_rational_square_window :
    let cs : List Circuit := [⟨3, 1⟩, ⟨1, 1⟩, ⟨3, 2⟩, ⟨1, 2⟩]
    DPath 11 13 cs 13 ∧ cs.length = 4 ∧ circuitOdds cs = 8 ∧ circuitSteps cs = 14 ∧
      Nat.Coprime 13 11 ∧ dValleys 11 13 cs = [13, 35, 29, 31] ∧
      11 < 13 ∧ 13 ^ 2 < 35 * 11 := by
  intro cs
  refine ⟨dRun_sound 11 cs 13 13 (by decide +kernel), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    decide +kernel

/-- **Smallest odd `d` with an integer square-window escape having `min > 1`:**
if the condition `min > d` is relaxed to `min > 1`, `3n + 19` admits a primitive 3-circuit cycle
(`(K, S) = (5, 11)`) with valleys `[5, 31, 7]`, `5 > 1` and `5^2 = 25 < 31`. -/
theorem plus19_escapes_integer_square_window_below_d :
    let cs : List Circuit := [⟨3, 1⟩, ⟨1, 3⟩, ⟨1, 2⟩]
    DPath 19 5 cs 5 ∧ cs.length = 3 ∧ circuitOdds cs = 5 ∧ circuitSteps cs = 11 ∧
      Nat.Coprime 5 19 ∧ dValleys 19 5 cs = [5, 31, 7] ∧
      1 < 5 ∧ 5 ^ 2 < 31 := by
  intro cs
  refine ⟨dRun_sound 19 cs 5 5 (by decide +kernel), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    decide +kernel

/-- The 17 circuits of the `3n + 307` cycle through `353` (closest integer runner-up below `439`). -/
def cs307 : List Circuit :=
  [⟨2, 1⟩, ⟨7, 1⟩, ⟨7, 2⟩, ⟨1, 1⟩, ⟨2, 2⟩, ⟨2, 1⟩, ⟨6, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩,
   ⟨3, 1⟩, ⟨3, 8⟩, ⟨4, 1⟩, ⟨4, 1⟩, ⟨2, 2⟩, ⟨1, 2⟩, ⟨1, 2⟩, ⟨1, 2⟩]

/-- **Closest integer square-window runner-up below `d = 439`:**
`3n + 307` has a primitive 17-circuit cycle (`(K, S) = (48, 78)`) with `min = 353 > 307` and
`max = 93,523`, reaching `93,523 / 353^2 = 93,523 / 124,609 > 3/4` without crossing `353^2`. -/
theorem plus307_closest_below_439 :
    DPath 307 353 cs307 353 ∧ cs307.length = 17 ∧ circuitOdds cs307 = 48 ∧
      circuitSteps cs307 = 78 ∧ Nat.Coprime 353 307 ∧ 307 < 353 ∧
      (∀ v ∈ dValleys 307 353 cs307, 353 ≤ v) ∧ 93523 ∈ dValleys 307 353 cs307 ∧
      3 * 353 ^ 2 < 4 * 93523 ∧ 93523 < 353 ^ 2 := by
  refine ⟨dRun_sound 307 cs307 353 353 (by decide +kernel), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    decide +kernel

end Collatz.Wave14E

/-! ## Axiom audit -/

#print axioms Collatz.Wave14E.rotate_period_add
#print axioms Collatz.Wave14E.rotate_period_mul
#print axioms Collatz.Wave14E.rotate_period_mod
#print axioms Collatz.Wave14E.rotate_period_gcd
#print axioms Collatz.Wave14E.isPrimitive_iff_dvd
#print axioms Collatz.Wave14E.word_eq_replicate_of_rotate
#print axioms Collatz.Wave14E.period_of_coprime_base
#print axioms Collatz.Wave14E.isPrimitive_of_coprime_base_iff
#print axioms Collatz.Wave14E.isPrimitive_of_coprime_signature
#print axioms Collatz.Wave14E.isPrimitive_g2_iff
#print axioms Collatz.Wave14E.isPrimitive_g4_iff
#print axioms Collatz.Wave14E.isPrimitive_g6_iff
#print axioms Collatz.Wave14E.geomSum_zero
#print axioms Collatz.Wave14E.geomSum_one
#print axioms Collatz.Wave14E.geomSum_two
#print axioms Collatz.Wave14E.geomSum_succ
#print axioms Collatz.Wave14E.geomSum_mul_sub
#print axioms Collatz.Wave14E.geomSum_pos
#print axioms Collatz.Wave14E.ghostSum_replicate
#print axioms Collatz.Wave14E.cyclotomicWord_length
#print axioms Collatz.Wave14E.cyclotomicWord_count
#print axioms Collatz.Wave14E.gfold_cyclotomic_switch
#print axioms Collatz.Wave14E.gfold_cyclotomic_collision_iff
#print axioms Collatz.Wave14E.gfold_cyclotomic_divisor_descent
#print axioms Collatz.Wave14E.masked_cyclotomic_switch_diff
#print axioms Collatz.Wave14E.uniform_switch_block_period_iff
#print axioms Collatz.Wave14E.uniform_switch_forces_periodicity
#print axioms Collatz.Wave14E.uniform_switch_primitivity_iff_of_coprime
#print axioms Collatz.Wave14E.masked_switch_primitivity_iff_of_coprime
#print axioms Collatz.Wave14E.single_site_switch_primitive
#print axioms Collatz.Wave14E.periodic_mask_forces_periodicity
#print axioms Collatz.Wave14E.uniform_switch_destroys_primitivity_noncoprime
#print axioms Collatz.Wave14E.EnvSound.runLenIns
#print axioms Collatz.Wave14E.getAtFuel_eq
#print axioms Collatz.Wave14E.slpGet_eq
#print axioms Collatz.Wave14E.getElem?_rotate
#print axioms Collatz.Wave14E.not_rotate_of_getElem?_ne
#print axioms Collatz.Wave14E.slp_not_rotate_of_witness
#print axioms Collatz.Wave14E.slp_primitive_g2
#print axioms Collatz.Wave14E.slp_primitive_g4
#print axioms Collatz.Wave14E.slp_primitive_g6
#print axioms Collatz.Wave14E.not_rotate_of_Q_non_dvd
#print axioms Collatz.Wave14E.barina_n23_g4_certified_aperiodic
#print axioms Collatz.Wave14E.barina_n27_g4_certified_aperiodic
#print axioms Collatz.Wave14E.barina_n23_g6_certified_aperiodic
#print axioms Collatz.Wave14E.arc_growth_bound
#print axioms Collatz.Wave14E.arc_fall_bound
#print axioms Collatz.Wave14E.square_escape_climb_lower
#print axioms Collatz.Wave14E.square_escape_fall_lower
#print axioms Collatz.Wave14E.square_escape_cycle_min_length
#print axioms Collatz.Wave14E.plus11_escapes_rational_square_window
#print axioms Collatz.Wave14E.plus19_escapes_integer_square_window_below_d
#print axioms Collatz.Wave14E.plus307_closest_below_439
