import Collatz.Statement

namespace Collatz.Wave1.AdelicSpectral

/-- One compressed step. The even step following an odd standard step is included. -/
def T (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def trajectory : Nat → Nat → Nat
  | 0, n => n
  | m + 1, n => T (trajectory m n)

/-- The bit at time `i`, in chronological order starting at zero. -/
def bit (i n : Nat) : Bool := decide (trajectory i n % 2 = 1)

/-- Number of odd steps and affine numerator offset in the first `m` steps. -/
def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, n => if trajectory m n % 2 = 0 then oddCount m n else oddCount m n + 1

def offset : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, n =>
    if trajectory m n % 2 = 0 then offset m n else 3 * offset m n + 2 ^ m

private theorem twice_T (n : Nat) :
    2 * T n = if n % 2 = 0 then n else 3 * n + 1 := by
  unfold T
  split <;> omega

private theorem iter_add (a b n : Nat) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => simpa [Nat.succ_add, Collatz.iter] using ih (Collatz.step n)

/-- Exactly one extra standard step for each odd compressed step. -/
theorem trajectory_eq_iter (m n : Nat) :
    trajectory m n = Collatz.iter (m + oddCount m n) n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases h : trajectory m n % 2 = 0
    · simp only [oddCount, ite_eq_left h, trajectory]
      rw [show m + 1 + oddCount m n = (m + oddCount m n) + 1 by omega, iter_add, ← ih]
      simp [Collatz.iter, Collatz.step, T, h]
    · simp only [oddCount, ite_eq_right h, trajectory]
      rw [show m + 1 + (oddCount m n + 1) = (m + oddCount m n) + 2 by omega, iter_add, ← ih]
      have he : (3 * trajectory m n + 1) % 2 = 0 := by omega
      simp [Collatz.iter, Collatz.step, T, h, he]

private theorem trajectory_succ_start (k n : Nat) : trajectory (k + 1) n = trajectory k (T n) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg T ih

/-- Hitting one has exactly the same meaning for compressed and standard iterations. -/
theorem reaches_one_iff (n : Nat) :
    (∃ m, trajectory m n = 1) ↔ ∃ k, Collatz.iter k n = 1 := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m + oddCount m n, (trajectory_eq_iter m n).symm.trans hm⟩
  · rintro ⟨k, hk⟩
    induction k using Nat.strongRecOn generalizing n with
    | ind k ih =>
      cases k with
      | zero => exact ⟨0, hk⟩
      | succ k =>
        suffices h : ∃ m, trajectory m (T n) = 1 by
          obtain ⟨m, hm⟩ := h
          exact ⟨m + 1, (trajectory_succ_start m n).trans hm⟩
        by_cases he : n % 2 = 0
        · apply ih k (by omega)
          simpa [Collatz.iter, Collatz.step, T, he] using hk
        · have he' : (3 * n + 1) % 2 = 0 := by omega
          cases k with
          | zero => simp [Collatz.iter, Collatz.step, he] at hk; omega
          | succ j =>
            apply ih j (by omega)
            simpa [Collatz.iter, Collatz.step, T, he, he'] using hk

theorem conjecture_iff_compressed :
    Collatz.Conjecture ↔ ∀ n : Nat, 0 < n → ∃ m, trajectory m n = 1 :=
  ⟨fun h n hn => (reaches_one_iff n).mpr (h n hn),
   fun h n hn => (reaches_one_iff n).mp (h n hn)⟩

/-- Denominator-free affine iterate formula. -/
theorem affine_numerator (m n : Nat) :
    2 ^ m * trajectory m n = 3 ^ oddCount m n * n + offset m n := by
  induction m with
  | zero => simp [trajectory, oddCount, offset]
  | succ m ih =>
    rw [Nat.pow_succ, Nat.mul_assoc, trajectory, twice_T]
    by_cases h : trajectory m n % 2 = 0
    · simpa [oddCount, offset, h] using ih
    · simp only [h, ite_false, oddCount, offset, Nat.pow_succ]
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (2 ^ m) 3, ih, Nat.mul_add]
      ac_rfl

theorem affine_formula (m n : Nat) :
    trajectory m n = (3 ^ oddCount m n * n + offset m n) / 2 ^ m := by
  rw [← affine_numerator, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]

private theorem T_add_even (n k : Nat) :
    T (n + 2 * k) = T n + (if n % 2 = 0 then k else 3 * k) := by
  unfold T
  have h : (n + 2 * k) % 2 = n % 2 := by omega
  rw [h]
  split <;> omega

/-- Lifting the input by a cylinder modulus preserves its odd count and translates its endpoint. -/
theorem cylinder_lift (m n k : Nat) :
    oddCount m (n + 2 ^ m * k) = oddCount m n ∧
    trajectory m (n + 2 ^ m * k) = trajectory m n + 3 ^ oddCount m n * k := by
  induction m generalizing k with
  | zero => simp [oddCount, trajectory]
  | succ m ih =>
    rw [Nat.pow_succ, Nat.mul_assoc]
    obtain ⟨hc, ht⟩ := ih (2 * k)
    have he : trajectory m (n + 2 ^ m * (2 * k)) % 2 = trajectory m n % 2 := by
      rw [ht, Nat.mul_left_comm (3 ^ oddCount m n) 2]
      omega
    constructor
    · simp only [oddCount, he, hc]
    · simp only [trajectory, ht]
      rw [Nat.mul_left_comm (3 ^ oddCount m n) 2, T_add_even]
      by_cases h : trajectory m n % 2 = 0
      · simp [oddCount, h]
      · simp [oddCount, h, Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm]

theorem modular_periodicity (m n k : Nat) :
    trajectory m (n + 2 ^ m * k) = trajectory m n + 3 ^ oddCount m n * k :=
  (cylinder_lift m n k).2

private theorem odd_weight (j : Nat) : 3 ^ j % 2 = 1 := by
  rw [Nat.pow_mod]
  simp

private theorem bit_lift {i m : Nat} (hi : i < m) (n k : Nat) :
    bit i (n + 2 ^ m * k) = bit i n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  unfold bit
  rw [Nat.pow_add, Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc, modular_periodicity,
    Nat.mul_left_comm (3 ^ oddCount i n) 2]
  rw [show (trajectory i n + 2 * (3 ^ oddCount i n * (2 ^ d * k))) % 2 =
    trajectory i n % 2 by omega]

private theorem bit_flip (i n : Nat) : bit i (n + 2 ^ i) = !bit i n := by
  have ht := modular_periodicity i n 1
  simp only [Nat.mul_one] at ht
  have hw := odd_weight (oddCount i n)
  unfold bit
  rw [ht]
  by_cases h : trajectory i n % 2 = 1
  · simp [h, show (trajectory i n + 3 ^ oddCount i n) % 2 ≠ 1 by omega]
  · simp [h, show (trajectory i n + 3 ^ oddCount i n) % 2 = 1 by omega]

/-- Finite parity vector on canonical representatives modulo `2^m`. -/
def Q (m : Nat) (n : Fin (2 ^ m)) (i : Fin m) : Bool := bit i.val n.val

/-- Every chronological word designates exactly one representative below `2^m`. -/
private theorem unique_prefix (m : Nat) (w : Fin m → Bool) :
    ∃ r : Fin (2 ^ m), Q m r = w ∧ ∀ s, Q m s = w → s = r := by
  induction m with
  | zero =>
    refine ⟨⟨0, by decide⟩, funext (fun i => Fin.elim0 i), ?_⟩
    intro s _
    apply Fin.ext
    have hs := s.isLt
    change s.val < 1 at hs
    change s.val = 0
    omega
  | succ m ih =>
    obtain ⟨r, hr, hu⟩ := ih (fun i => w i.castSucc)
    let p := 2 ^ m
    have hp : 0 < p := Nat.pow_pos (by decide)
    have hrp : r.val < p := r.isLt
    let a : Fin (2 ^ (m + 1)) := ⟨r.val, by rw [Nat.pow_succ]; change r.val < p * 2; omega⟩
    let b : Fin (2 ^ (m + 1)) :=
      ⟨r.val + p, by rw [Nat.pow_succ]; change r.val + p < p * 2; omega⟩
    have headA (i : Fin m) : Q (m + 1) a i.castSucc = w i.castSucc := congrFun hr i
    have headB (i : Fin m) : Q (m + 1) b i.castSucc = w i.castSucc := by
      have h := bit_lift i.isLt r.val 1
      simp only [Nat.mul_one] at h
      exact h.trans (headA i)
    have flip : Q (m + 1) b (Fin.last m) = !Q (m + 1) a (Fin.last m) := bit_flip m r.val
    have alternatives (s : Fin (2 ^ (m + 1))) (hs : Q (m + 1) s = w) : s = a ∨ s = b := by
      let t : Fin (2 ^ m) := ⟨s.val % p, Nat.mod_lt _ hp⟩
      have ht : Q m t = fun i => w i.castSucc := by
        funext i
        have h := bit_lift i.isLt (s.val % p) (s.val / p)
        change bit i.val (s.val % p + p * (s.val / p)) = _ at h
        rw [Nat.mod_add_div] at h
        exact h.symm.trans (congrFun hs i.castSucc)
      have htr : s.val % p = r.val := congrArg Fin.val (hu t ht)
      have hsp : s.val < p * 2 := by simpa [Nat.pow_succ, p] using s.isLt
      by_cases h : s.val < p
      · left
        apply Fin.ext
        exact (Nat.mod_eq_of_lt h).symm.trans htr
      · right
        apply Fin.ext
        change s.val = r.val + p
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at htr
        omega
    by_cases lastA : Q (m + 1) a (Fin.last m) = w (Fin.last m)
    · refine ⟨a, funext (Fin.lastCases lastA headA), ?_⟩
      intro s hs
      rcases alternatives s hs with h | rfl
      · exact h
      · have hb := congrFun hs (Fin.last m)
        simp [flip, lastA] at hb
    · have lastB : Q (m + 1) b (Fin.last m) = w (Fin.last m) := by
        rw [flip]
        cases ha : Q (m + 1) a (Fin.last m) <;> cases hw : w (Fin.last m) <;> simp_all
      refine ⟨b, funext (Fin.lastCases lastB headB), ?_⟩
      intro s hs
      rcases alternatives s hs with rfl | h
      · exact (lastA (congrFun hs (Fin.last m))).elim
      · exact h

theorem ParityBijection (m : Nat) :
    Function.Injective (Q m) ∧ Function.Surjective (Q m) := by
  constructor
  · intro a b h
    obtain ⟨r, _, hr⟩ := unique_prefix m (Q m b)
    exact (hr a h).trans (hr b rfl).symm
  · intro w
    obtain ⟨r, hr, _⟩ := unique_prefix m w
    exact ⟨r, hr⟩

/-- A necessary and sufficient integer equation for periodicity of a natural starting value. -/
theorem periodic_iff (m n : Nat) :
    trajectory m n = n ↔ 2 ^ m * n = 3 ^ oddCount m n * n + offset m n := by
  rw [← affine_numerator]
  exact ⟨fun h => by rw [h], fun h => (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h).symm⟩

#print axioms trajectory_eq_iter
#print axioms reaches_one_iff
#print axioms conjecture_iff_compressed
#print axioms affine_numerator
#print axioms affine_formula
#print axioms cylinder_lift
#print axioms modular_periodicity
#print axioms ParityBijection
#print axioms periodic_iff

end Collatz.Wave1.AdelicSpectral

namespace Collatz.Wave1.AdelicSpectral.RationalWords

/-- Multiplier and offset in the numerator after the chronological parity word. -/
def wordMul : List Bool → Int
  | [] => 1
  | false :: w => wordMul w
  | true :: w => 3 * wordMul w

def wordAdd : List Bool → Int
  | [] => 0
  | false :: w => 2 * wordAdd w
  | true :: w => wordMul w + 2 * wordAdd w

/-- With the fixed odd denominator d, x/d follows w and ends at y/d.
    The rational is represented by its numerator; reduction to lowest terms is unnecessary. -/
def follows : List Bool → Int → Int → Int → Prop
  | [], _, x, y => x = y
  | false :: w, d, x, y => x % 2 = 0 ∧ follows w d (x / 2) y
  | true :: w, d, x, y => x % 2 = 1 ∧ follows w d ((3*x + d) / 2) y

theorem wordMul_eq (w : List Bool) : wordMul w = (3 : Int) ^ w.count true := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;> simp [wordMul, ih, Int.pow_succ, Int.mul_comm]

private theorem mul_odd (w : List Bool) : wordMul w % 2 = 1 := by
  induction w with
  | nil => decide
  | cons b w ih => cases b <;> simp only [wordMul] <;> omega

private theorem halve_iff (a v z t : Int) (ha : a % 2 = 1) :
    2*z = a*v + 2*t ↔ v % 2 = 0 ∧ z = a*(v/2) + t := by
  constructor
  · intro he
    have hv : v % 2 = 0 := by
      have heven : a*v % 2 = 0 := by omega
      rwa [Int.mul_emod, ha, Int.one_mul, Int.emod_emod] at heven
    have h2 : v = 2*(v/2) := by omega
    constructor
    · exact hv
    · grind
  · rintro ⟨hv, hz⟩
    have h2 : v = 2*(v/2) := by omega
    grind

/-- A finite parity word is equivalent to one affine equation on numerators. -/
theorem follows_iff (w : List Bool) (d x y : Int) (hd : d % 2 = 1) :
    follows w d x y ↔ (2 : Int)^w.length * y = wordMul w * x + wordAdd w * d := by
  induction w generalizing x with
  | nil => simp [follows, wordMul, wordAdd, eq_comm]
  | cons b w ih =>
    cases b with
    | false =>
      simp only [follows, ih, List.length_cons, Int.pow_succ, wordMul, wordAdd]
      have h := halve_iff (wordMul w) x ((2 : Int)^w.length * y) (wordAdd w * d) (mul_odd w)
      grind
    | true =>
      simp only [follows, ih, List.length_cons, Int.pow_succ, wordMul, wordAdd]
      have h := halve_iff (wordMul w) (3*x+d) ((2 : Int)^w.length * y)
        (wordAdd w * d) (mul_odd w)
      have hp : x % 2 = 1 ↔ (3*x+d) % 2 = 0 := by omega
      grind

/-- Cross-multiplied equation for returning after the prescribed steps. For a
    nonempty word the rational value is wordAdd w / (2^|w| - wordMul w). -/
theorem periodic_iff (w : List Bool) (d x : Int) (hd : d % 2 = 1) :
    follows w d x x ↔ ((2 : Int)^w.length - wordMul w) * x = wordAdd w * d := by
  rw [follows_iff w d x x hd]
  grind

/-- The displayed denominator is odd for every nonempty word. -/
theorem period_denom_odd (w : List Bool) (hw : w ≠ []) :
    ((2 : Int)^w.length - wordMul w) % 2 = 1 := by
  cases w with
  | nil => contradiction
  | cons b w =>
    have h := mul_odd (b :: w)
    rw [List.length_cons, Int.pow_succ]
    omega

/-- Every nonempty word gives an actual periodic rational in Z₂, including words
    that are repetitions; the least period can divide the length. -/
theorem periodic_witness (w : List Bool) (hw : w ≠ []) :
    follows w ((2 : Int)^w.length - wordMul w) (wordAdd w) (wordAdd w) := by
  rw [periodic_iff _ _ _ (period_denom_odd w hw)]
  exact Int.mul_comm _ _

/-- For any two representatives of a periodic point with this nonempty word, the
    fractions agree. This also covers negative and nonreduced odd denominators. -/
theorem periodic_unique (w : List Bool) (hw : w ≠ []) (d e x y : Int)
    (hd : d % 2 = 1) (he : e % 2 = 1) (hx : follows w d x x) (hy : follows w e y y) :
    x * e = y * d := by
  let D := (2 : Int)^w.length - wordMul w
  have hD : D ≠ 0 := by have h := period_denom_odd w hw; change D % 2 = 1 at h; omega
  have hX : D * x = wordAdd w * d := (periodic_iff w d x hd).mp hx
  have hY : D * y = wordAdd w * e := (periodic_iff w e y he).mp hy
  apply Int.eq_of_mul_eq_mul_left hD
  calc D * (x * e) = (D * x) * e := (Int.mul_assoc ..).symm
       _ = (wordAdd w * d) * e := by rw [hX]
       _ = (wordAdd w * e) * d := by grind
       _ = D * (y * d) := by rw [← hY, Int.mul_assoc]

/-- The numerator model at denominator one includes every finite compressed natural orbit. -/
theorem follows_nat_trajectory (m n : Nat) :
    ∃ w : List Bool, w.length = m ∧ follows w 1 n (trajectory m n) := by
  induction m generalizing n with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ m ih =>
    obtain ⟨w, hw, hf⟩ := ih (T n)
    rw [trajectory_succ_start]
    by_cases h : n % 2 = 0
    · refine ⟨false :: w, by simp [hw], ?_⟩
      simp only [follows]
      constructor
      · omega
      · have hc : (n : Int)/2 = (T n : Nat) := by simp [T, h]
        rwa [hc]
    · refine ⟨true :: w, by simp [hw], ?_⟩
      simp only [follows]
      constructor
      · omega
      · have hc : (3*(n : Int)+1)/2 = (T n : Nat) := by simp [T, h]
        rwa [hc]

#print axioms follows_nat_trajectory
#print axioms wordMul_eq
#print axioms follows_iff
#print axioms periodic_iff
#print axioms period_denom_odd
#print axioms periodic_witness
#print axioms periodic_unique

end Collatz.Wave1.AdelicSpectral.RationalWords

namespace Collatz.Wave1.AdelicSpectral

/-- Every input congruent to `−1` modulo `2^m` follows the all-odd branch for the
    first `m` steps. The endpoint identity holds at every time up through `m`. -/
theorem all_odd_shadow (m k j : Nat) (hj : j ≤ m) :
    trajectory j (2 ^ m * (k + 1) - 1) + 1 = 3 ^ j * 2 ^ (m - j) * (k + 1) ∧
    oddCount j (2 ^ m * (k + 1) - 1) = j := by
  let n := 2 ^ m * (k + 1) - 1
  change trajectory j n + 1 = _ ∧ oddCount j n = j
  induction j with
  | zero =>
    have hpos : 0 < 2 ^ m * (k + 1) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    simp [trajectory, oddCount, n, Nat.sub_add_cancel hpos]
  | succ j ih =>
    obtain ⟨ht, hc⟩ := ih (by omega)
    let u := 3 ^ j * 2 ^ (m - (j + 1)) * (k + 1)
    have he : trajectory j n + 1 = 2 * u := by
      calc
        trajectory j n + 1 = 3 ^ j * 2 ^ (m - j) * (k + 1) := ht
        _ = 2 * u := by
          rw [show m - j = (m - (j + 1)) + 1 by omega, Nat.pow_succ]
          dsimp [u]
          ac_rfl
    have hodd : trajectory j n % 2 ≠ 0 := by omega
    have hT := twice_T (trajectory j n)
    rw [ite_eq_right hodd] at hT
    constructor
    · calc
        trajectory (j + 1) n + 1 = 3 * u := by change T (trajectory j n) + 1 = 3 * u; omega
        _ = _ := by rw [Nat.pow_succ]; dsimp [u]; ac_rfl
    · simp [oddCount, hodd, hc]

/-- At every finite horizon and above every threshold there is a positive starting
    integer whose compressed orbit increases strictly on every step of that horizon. -/
theorem arbitrarily_large_increasing_prefixes (m bound : Nat) :
    ∃ n : Nat, bound < n ∧ oddCount m n = m ∧
      ∀ j, j < m → trajectory j n < trajectory (j + 1) n := by
  let k := bound + 1
  let n := 2 ^ m * (k + 1) - 1
  have hp : k + 1 ≤ 2 ^ m * (k + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  refine ⟨n, ?_, (all_odd_shadow m k m (Nat.le_refl _)).2, ?_⟩
  · dsimp [n, k] at *
    omega
  · intro j hj
    have hjc : oddCount j n = j := (all_odd_shadow m k j (by omega)).2
    have hsc : oddCount (j + 1) n = j + 1 := (all_odd_shadow m k (j + 1) hj).2
    have hodd : trajectory j n % 2 ≠ 0 := by
      intro h
      simp [oddCount, h, hjc] at hsc
    have hT := twice_T (trajectory j n)
    rw [ite_eq_right hodd] at hT
    change trajectory j n < T (trajectory j n)
    omega

#print axioms all_odd_shadow
#print axioms arbitrarily_large_increasing_prefixes

end Collatz.Wave1.AdelicSpectral
