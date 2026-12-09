import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Sum
import Collatz.Wave1.AdelicSpectral
import Collatz.Wave1.AdversarialBarriers
import Collatz.Theory.SyracuseAndCircuits

/-! Exact arithmetic for fixed-count parity perturbations and integer arc gluing.
Bits are chronological shortcut steps. Every true bit includes one compulsory halving.
-/
namespace Collatz.Wave5.CycleForcingLatticeAndGluing

open Collatz.Wave1.AdelicSpectral.RationalWords
open Collatz.Wave1.AdversarialBarriers

private theorem mul_append (u v : List Bool) :
    wordMul (u ++ v) = wordMul u * wordMul v := by
  simp [wordMul_eq, List.count_append, pow_add]

private theorem add_append (u v : List Bool) :
    wordAdd (u ++ v) = wordAdd u * wordMul v + 2^u.length * wordAdd v := by
  induction u with
  | nil => simp [wordAdd]
  | cons b u ih =>
    cases b <;> simp only [List.cons_append, wordAdd, mul_append, List.length_cons, pow_succ, ih] <;> ring

/-- Transfer one even step from just after the intervening block to just before it.
At circuit boundaries this increases the first fall and decreases the second.
The unchanged suffix multiplies the shift by its odd-step multiplier. -/
theorem fall_shift_delta_exact (u block v : List Bool) :
    wordAdd (u ++ [false] ++ block ++ v) - wordAdd (u ++ block ++ [false] ++ v) =
      2^u.length * wordAdd block * 3^(v.count true) := by
  simp only [add_append, List.length_append, List.length_cons, List.length_nil,
    wordAdd, wordMul, pow_add, wordMul_eq]
  ring

/-- Moving one odd bit one slot later doubles its own summand. -/
theorem swap_delta_exact (u v : List Bool) :
    wordAdd (u ++ [false, true] ++ v) - wordAdd (u ++ [true, false] ++ v) =
      2^u.length * 3^(v.count true) := by
  simpa [wordAdd, wordMul] using fall_shift_delta_exact u [true] v

/-- Replacing the contents of one block preserves its timing and its odd count.
A list of these records encodes disjoint edits in chronological order. Fixed
separators may be represented by two identical alternatives. -/
structure Patch where
  base : List Bool
  alt : List Bool
  sameLength : alt.length = base.length
  sameOdds : alt.count true = base.count true
  selected : Bool

def patchWord (enable : Bool) (ps : List Patch) : List Bool :=
  ps.flatMap fun p => if enable && p.selected then p.alt else p.base

/-- Signed sum of selected local increments. Each term gets the factor of three
from the later blocks and all factors of two from the preceding blocks. -/
def knapsackDelta : List Patch → ℤ
  | [] => 0
  | p :: ps =>
    (if p.selected then wordAdd p.alt - wordAdd p.base else 0) * wordMul (patchWord false ps) +
      2^p.base.length * knapsackDelta ps

private theorem patch_mul (ps : List Patch) : wordMul (patchWord true ps) = wordMul (patchWord false ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change wordMul ((if true && p.selected then p.alt else p.base) ++ patchWord true ps) =
      wordMul (p.base ++ patchWord false ps)
    simp only [mul_append, ih]
    cases p.selected <;> simp [wordMul_eq, p.sameOdds]

theorem patch_numerator (ps : List Patch) :
    wordAdd (patchWord true ps) = wordAdd (patchWord false ps) + knapsackDelta ps := by
  induction ps with
  | nil => simp [patchWord, wordAdd, knapsackDelta]
  | cons p ps ih =>
    change wordAdd ((if true && p.selected then p.alt else p.base) ++ patchWord true ps) =
      wordAdd (p.base ++ patchWord false ps) + knapsackDelta (p :: ps)
    simp only [add_append, ih, patch_mul, knapsackDelta]
    cases p.selected <;> simp [p.sameLength] <;> ring

private theorem raw_add (a b n : ℕ) : iter (a+b) n = iter b (iter a n) := by
  induction a generalizing n with
  | zero => simp [iter]
  | succ a ih => simp [Nat.succ_add, iter, ih]

private theorem follows_raw {w : List Bool} {x y : ℕ} (h : follows w 1 x y) :
    iter (w.length + w.count true) x = y := by
  induction w generalizing x with
  | nil => simpa [follows, iter] using h
  | cons b w ih =>
    cases b with
    | false =>
      obtain ⟨even, rest⟩ := h
      have hn : x % 2 = 0 := by omega
      have tail : follows w 1 (x/2 : ℕ) y := by exact_mod_cast rest
      simpa [List.count_cons, Nat.succ_add, iter, step, hn] using ih tail
    | true =>
      obtain ⟨odd, rest⟩ := h
      have hn : x % 2 ≠ 0 := by omega
      have he : (3*x+1) % 2 = 0 := by omega
      have tail : follows w 1 ((3*x+1)/2 : ℕ) y := by exact_mod_cast rest
      rw [show (true :: w).length + (true :: w).count true =
        (w.length + w.count true) + 2 by simp; omega]
      simpa only [iter, step, hn, ite_false, he, ite_true] using ih tail

private theorem small_closed {n : ℕ} (k : ℕ) (hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 4) :
    iter k n = 0 ∨ iter k n = 1 ∨ iter k n = 2 ∨ iter k n = 4 := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    apply ih
    rcases hn with rfl | rfl | rfl | rfl <;> decide

private theorem avoids {x p : ℕ} (hodd : x % 2 = 1) (hx : 1 < x) (ret : iter p x = x)
    (i : ℕ) (hi : i < p) : 1 < iter i x := by
  by_contra! bad
  have small := small_closed (p-i) (n:=iter i x) (by omega)
  rw [← raw_add, Nat.add_sub_of_le hi.le, ret] at small
  omega

/-- The fixed-count binary word enforces distinct, ordered odd positions by
construction. Anchoring at a true bit allows the strict numerator bound to
exclude the trivial orbit. The left side contains full ordinary-step closure
and avoidance of one at every raw time in the period. -/
theorem cycle_iff_modular_knapsack (ps : List Patch)
    (anchor : (patchWord true ps).head? = some true)
    (gap : 0 < (2 : ℤ)^(patchWord true ps).length - wordMul (patchWord true ps)) :
    let w := patchWord true ps
    let D := (2 : ℤ)^w.length - wordMul w
    let N := wordAdd (patchWord false ps) + knapsackDelta ps
    (∃ x : ℕ, 1 < x ∧ x % 2 = 1 ∧ follows w 1 x x ∧ iter (w.length+w.count true) x = x ∧
      ∀ i < w.length+w.count true, 1 < iter i x) ↔ D ∣ N ∧ D < N := by
  dsimp only
  rw [← patch_numerator]
  let w := patchWord true ps
  let D := (2 : ℤ)^w.length - wordMul w
  change (∃ x : ℕ, 1 < x ∧ x % 2 = 1 ∧ follows w 1 x x ∧ _ ∧ _) ↔ D ∣ wordAdd w ∧ D < wordAdd w
  change 0 < D at gap
  constructor
  · rintro ⟨x, hx, _, hf, _, _⟩
    have eqn : D * x = wordAdd w := by simpa [D] using (periodic_iff w 1 x (by decide)).mp hf
    refine ⟨⟨x, eqn.symm⟩, ?_⟩
    rw [← eqn]
    have hx' : (1 : ℤ) < x := by exact_mod_cast hx
    simpa using mul_lt_mul_of_pos_left hx' gap
  · rintro ⟨⟨z, hz⟩, hlarge⟩
    have hbig : 1 < z := by
      rw [hz] at hlarge
      by_contra! tiny
      have := mul_le_mul_of_nonneg_left tiny gap.le
      linarith
    let x := z.toNat
    have hx : (x : ℤ) = z := Int.toNat_of_nonneg (by omega)
    have hxn : 1 < x := by omega
    have hf : follows w 1 x x := (periodic_iff w 1 _ (by decide)).mpr (by
      change D * (x : ℤ) = wordAdd w * 1
      rw [hx, hz, mul_one])
    have hodd : x % 2 = 1 := by
      change w.head? = some true at anchor
      cases e : w with
      | nil => simp [e] at anchor
      | cons b bs =>
        have : b = true := by simpa [e] using anchor
        rw [e, this] at hf
        have := hf.1
        omega
    exact ⟨x, hxn, hodd, hf, follows_raw hf, avoids hodd hxn (follows_raw hf)⟩

private theorem glue_core {a b e f c d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (cop : Nat.Coprime a f) (gap : b*f < a*e) (num : 0 < f*c+a*d) :
    (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ a*y = b*x+c ∧ e*x = f*y+d) ↔
      (a*e-b*f) ∣ (f*c+a*d) := by
  have hsum := Nat.sub_add_cancel gap.le
  constructor
  · rintro ⟨x,y,_,_,one,two⟩
    refine ⟨x, ?_⟩
    have mix : a*e*x = b*f*x + (f*c+a*d) := by
      calc a*e*x = a*(e*x) := by ring
           _ = f*(a*y)+a*d := by rw [two]; ring
           _ = _ := by rw [one]; ring
    have := congrArg (· * x) hsum
    simp only [Nat.add_mul] at this
    omega
  · rintro ⟨x,hx⟩
    have xpos : 0 < x := by
      by_contra! hn
      rw [Nat.eq_zero_of_le_zero hn, Nat.mul_zero] at hx
      omega
    have mix : a*e*x = b*f*x+(f*c+a*d) := by
      rw [hx, ← Nat.add_mul, Nat.add_comm, hsum]
    have rearr : a*(e*x) = f*(b*x+c)+a*d := by
      calc _ = a*e*x := by ring
           _ = _ := by rw [mix]; ring
    have dvd : a ∣ f*(b*x+c) := by
      apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right a d)).mpr
      exact ⟨e*x, rearr.symm⟩
    obtain ⟨y,hy⟩ := cop.dvd_of_dvd_mul_left dvd
    have ypos : 0 < y := by
      have h := Nat.mul_pos hb xpos
      by_contra! hn
      simp [Nat.eq_zero_of_le_zero hn] at hy
      omega
    refine ⟨x,y,xpos,ypos,hy.symm, Nat.eq_of_mul_eq_mul_left ha ?_⟩
    calc a*(e*x) = f*(b*x+c)+a*d := rearr
         _ = a*(f*y+d) := by rw [hy]; ring

/-- Arbitrary positive affine arc cycles. Cancellation of the second multiplier
modulo the first power of two constructs the integral midpoint. The numerator
hypothesis removes the all-zero fixed point. For realizable parity arcs,
`follows_iff` turns the two affine equations into both exact itineraries. -/
theorem two_arc_gluing_iff_cycle (k₁ s₁ c₁ k₂ s₂ c₂ : ℕ)
    (gap : 3^(k₁+k₂) < 2^(s₁+s₂)) (num : 0 < 3^k₂*c₁ + 2^s₁*c₂) :
    (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2^s₁*y = 3^k₁*x+c₁ ∧ 2^s₂*x = 3^k₂*y+c₂) ↔
    (2^(s₁+s₂)-3^(k₁+k₂)) ∣ (3^k₂*c₁+2^s₁*c₂) := by
  rw [pow_add, pow_add] at gap ⊢
  exact glue_core (by positivity) (by positivity) ((by decide : Nat.Coprime 2 3).pow _ _) gap num

/-- A tilted binomial term bounds the entire fixed-weight language using just
integer arithmetic. Positive tilts near the observed odd fraction capture the
entropy deficit without any approximation to a logarithm. -/
theorem word_capacity_bound (S K a b : ℕ) (h : K ≤ S) :
    a^K * b^(S-K) * S.choose K ≤ (a+b)^S := by
  rw [add_pow]
  exact Finset.single_le_sum (f := fun m => a^m * b^(S-m) * S.choose m) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

set_option exponentiation.threshold 30000 in
/-- A finite density deficit for the requested upper convergent: even after
allowing all fixed-weight words, the full modulus is larger by 1219 bits. -/
theorem full_modulus_capacity_15601 :
    2^1219 * Nat.choose 24727 15601 < 2^24727 - 3^15601 := by
  let t : ℕ := 5^15601 * 3^(24727-15601)
  have h : t * Nat.choose 24727 15601 ≤ 8^24727 := word_capacity_bound _ _ 5 3 (by decide)
  have hc : 2^1219 * 8^24727 < t*(2^24727-3^15601) := by decide +kernel
  apply Nat.lt_of_mul_lt_mul_left (a := t)
  calc t*(2^1219 * Nat.choose 24727 15601) = 2^1219*(t*Nat.choose 24727 15601) := by ring
       _ ≤ 2^1219 * 8^24727 := Nat.mul_le_mul_left _ h
       _ < _ := hc

/-- The signed offset may be negative. Every ordinary time in a least period
has its value checked against 1, and the first return time is checked as well. -/
def ControlReplay (d x : ℤ) (p : ℕ) : Prop :=
  0 < p ∧ controlIter (signedControl d) p x = x ∧
    ∀ i : Fin p, 1 < controlIter (signedControl d) i x ∧
      (0 < i.val → controlIter (signedControl d) i x ≠ x)

private instance (d x : ℤ) (p : ℕ) : Decidable (ControlReplay d x p) := by
  unfold ControlReplay
  infer_instance

theorem lattice_control_replays :
    ControlReplay (-1) 17 18 ∧ ControlReplay 5 19 8 ∧ ControlReplay 13 211 13 ∧
    ControlReplay 29 3811 106 ∧ ControlReplay (13*(2^255+1)) (211*(2^255+1)) 13 := by
  decide +kernel

open Collatz.Theory

def circuitBits (cs : List Circuit) : List Bool :=
  cs.flatMap fun c => List.replicate c.rise true ++ List.replicate c.fall false

private theorem rise_add (k : ℕ) : wordAdd (List.replicate k true) = (3:ℤ)^k - 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, wordAdd, wordMul_eq, List.count_replicate_self, ih, pow_succ]
    ring

private theorem fall_add (k : ℕ) : wordAdd (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, wordAdd, ih]

private theorem circuit_coeff (cs : List Circuit) :
    (circuitBits cs).length = circuitSteps cs ∧
    (circuitBits cs).count true = circuitOdds cs ∧
    wordAdd (circuitBits cs) = circuitOffset cs := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    change _ ∧ _ ∧ wordAdd ((List.replicate c.rise true ++ List.replicate c.fall false) ++
      circuitBits cs) = circuitOffset (c :: cs)
    rw [add_append, add_append, wordMul_eq, wordMul_eq, rise_add, fall_add, ih.2.2, ih.2.1]
    have hle : 2^c.rise ≤ 3^c.rise := Nat.pow_le_pow_left (by decide) _
    simpa [circuitBits, circuitOdds, circuitSteps, circuitOffset, List.count_replicate,
      Nat.cast_sub hle, mul_comm, Nat.add_assoc, ih.1, ih.2.1] using
      (show (circuitBits cs).length = circuitSteps cs ∧
         (circuitBits cs).count true = circuitOdds cs from ⟨ih.1,ih.2.1⟩)

/-- Run lengths share a signed boundary adjustment: f(next)-f(now).
The second branch encodes a decrease from the base fall. -/
def flag (i : ℕ) : ℕ := if i % 8 = 2 ∨ i % 50 = 1 then 1 else 0

def markedCircuits (k s : ℕ) : List Circuit :=
  (List.range 200).map fun i => ⟨k, (s-k)+flag (i+1)-flag i⟩

def markedDen : ℕ := 2^1000-3^600

def reducedDen : ℕ :=
  5010185091508299470705275710639671248110249618134846650805998735440485503221364177375

set_option maxRecDepth 16384 in
/-- This 200-circuit word cancels a 719-bit gcd. The reduced fixed point is
strictly fractional and follows its entire prescribed parity itinerary. -/
theorem marked_rational_cycle :
    let cs := markedCircuits 3 5
    let g := Nat.gcd markedDen (circuitOffset cs)
    cs.length = 200 ∧ circuitSteps cs = 1000 ∧ circuitOdds cs = 600 ∧
      (∀ c ∈ cs, 0 < c.rise ∧ 0 < c.fall) ∧
      2^718 ≤ g ∧ g < 2^719 ∧ markedDen = g * reducedDen ∧ 1 < reducedDen ∧
      follows (circuitBits cs) reducedDen (↑(circuitOffset cs / g)) (↑(circuitOffset cs / g)) := by
  dsimp only
  let cs := markedCircuits 3 5
  let g := Nat.gcd markedDen (circuitOffset cs)
  have hlen : cs.length = 200 := by decide +kernel
  have hS : circuitSteps cs = 1000 := by decide +kernel
  have hK : circuitOdds cs = 600 := by decide +kernel
  have hv : ∀ c ∈ cs, 0 < c.rise ∧ 0 < c.fall := by decide +kernel
  refine ⟨hlen,hS,hK,hv,by decide +kernel,by decide +kernel,by decide +kernel,by decide,?_⟩
  change follows (circuitBits cs) reducedDen (↑(circuitOffset cs/g)) (↑(circuitOffset cs/g))
  rw [periodic_iff _ _ _ (by decide), wordMul_eq, (circuit_coeff cs).1, (circuit_coeff cs).2.1,
    (circuit_coeff cs).2.2, hS, hK]
  decide +kernel

/-! Relative power intervals. These compute enclosing integers for q * 3^k / 2^s.
Only the exponents and scaled interval endpoints enter the numerical certificate. -/
private def powerBounds (q : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _ => (q,q)
  | n+1, k, s =>
    let (lo,hi) := powerBounds q n (k/2) (s/2)
    let a := 3^(k%2)
    let den := q*2^(s%2)
    (lo^2*a/den, hi^2*a/den+1)

private theorem square_bounds {q a b x y l u lo hi : ℕ} (hq : 0 < q)
    (left : lo*y ≤ q*x) (right : q*x ≤ hi*y)
    (down : l*(q*b) ≤ lo^2*a) (up : hi^2*a ≤ u*(q*b)) :
    l*(y^2*b) ≤ q*(x^2*a) ∧ q*(x^2*a) ≤ u*(y^2*b) := by
  constructor <;> apply Nat.le_of_mul_le_mul_left _ hq
  · calc q*(l*(y^2*b)) = (l*(q*b))*y^2 := by ring
         _ ≤ (lo^2*a)*y^2 := Nat.mul_le_mul_right _ down
         _ = (lo*y)^2*a := by ring
         _ ≤ (q*x)^2*a := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left left _)
         _ = _ := by ring
  · calc q*(q*(x^2*a)) = (q*x)^2*a := by ring
         _ ≤ (hi*y)^2*a := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left right _)
         _ = (hi^2*a)*y^2 := by ring
         _ ≤ (u*(q*b))*y^2 := Nat.mul_le_mul_right _ up
         _ = _ := by ring

private theorem bounds_sound (q n k s : ℕ) (hq : 0 < q) (hk : k < 2^n) (hs : s < 2^n) :
    (powerBounds q n k s).1*2^s ≤ q*3^k ∧ q*3^k ≤ (powerBounds q n k s).2*2^s := by
  induction n generalizing k s with
  | zero =>
    have : k = 0 := by simpa using hk
    have : s = 0 := by simpa using hs
    simp [*, powerBounds]
  | succ n ih =>
    rw [pow_succ] at hk hs
    obtain ⟨hl,hu⟩ := ih (k/2) (s/2) (by omega) (by omega)
    have hden : 0 < q*2^(s%2) := by positivity
    have hsplit (a j : ℕ) : a^j = (a^(j/2))^2 * a^(j%2) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have h := square_bounds (a:=3^(k%2)) (b:=2^(s%2)) hq hl hu
      (Nat.div_mul_le_self _ _) (by
        rw [Nat.mul_comm _ (q*2^(s%2))]
        exact Nat.le_of_lt (Nat.lt_mul_div_succ _ hden))
    rw [hsplit 2 s, hsplit 3 k]
    exact h

def giantK : ℕ := 2438425051595107335801557824
def giantS : ℕ := 3864812267597295609689840565

private theorem ratio_cert (q n k s : ℕ) (hq : 0 < q) (hk : k < 2^n) (hs : s < 2^n)
    (ceil : (powerBounds q n k s).2 < q)
    (floor : q*2^90 < (2^90+1)*(powerBounds q n k s).1) :
    3^k < 2^s ∧ 2^90 * 2^s < (2^90+1)*3^k := by
  have ⟨lo,hi⟩ := bounds_sound q n k s hq hk hs
  constructor
  · exact Nat.lt_of_mul_lt_mul_left (hi.trans_lt (Nat.mul_lt_mul_of_pos_right ceil (by positivity)))
  · apply Nat.lt_of_mul_lt_mul_left (a:=q)
    calc q*(2^90*2^s) = (q*2^90)*2^s := by ring
         _ < ((2^90+1)*(powerBounds q n k s).1)*2^s := Nat.mul_lt_mul_of_pos_right floor (by positivity)
         _ = (2^90+1)*((powerBounds q n k s).1*2^s) := by ring
         _ ≤ (2^90+1)*(q*3^k) := Nat.mul_le_mul_left _ lo
         _ = _ := by ring

/-- A certified two-sided directed power approximation at a 92-bit exponent.
The gap relative to 3^k is strictly below 2^(-90). -/
theorem giant_power_gap : 3^giantK < (2:ℕ)^giantS ∧
    2^90 * 2^giantS < (2^90+1)*3^giantK :=
  ratio_cert (2^220) 96 giantK giantS (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

private theorem flag_period (i : ℕ) : flag (i+200) = flag i := by
  simp [flag, Nat.add_mod]

private theorem flag_le (i : ℕ) : flag i ≤ 1 := by unfold flag; split <;> decide

def markedWeight (i : ℕ) : ℤ := 2^flag i

private theorem weight_bounds (i : ℕ) : 1 ≤ markedWeight i ∧ markedWeight i ≤ 2 := by
  unfold markedWeight flag
  split <;> decide

/-- Homogeneous polynomial evaluated before any cancellation. -/
def markedSum {R : Type*} [CommRing R] (a b : R) : ℕ → ℕ → R
  | 0, _ => 0
  | n+1, i => a*markedSum a b n i + b^n * (2: R)^flag (i+n)

private theorem markedSum_period (a b : ℤ) (n i : ℕ) :
    markedSum a b n (i+200) = markedSum a b n i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [markedSum, ih, show i+200+n=i+n+200 by omega, flag_period]

private theorem markedSum_step (a b : ℤ) (n i : ℕ) :
    b*markedSum a b n (i+1) + a^n*markedWeight i =
      a*markedSum a b n i + b^n*markedWeight (i+n) := by
  induction n with
  | zero => simp [markedSum]
  | succ n ih =>
    simp only [markedSum, pow_succ, markedWeight, show i+1+n = i+(n+1) by omega]
    unfold markedWeight at ih
    linear_combination a*ih

private theorem markedSum_floor (a b : ℤ) (ha : 0 ≤ a) (hb : a < b) (n i : ℕ) :
    b^n-a^n ≤ (b-a)*markedSum a b n i := by
  induction n with
  | zero => simp [markedSum]
  | succ n ih =>
    have u := (weight_bounds (i+n)).1
    have hpos : 0 ≤ (b-a)*b^n := mul_nonneg (by omega) (pow_nonneg (by omega) _)
    have h₁ := mul_le_mul_of_nonneg_left ih ha
    have h₂ := mul_le_mul_of_nonneg_left u hpos
    simp only [markedSum, pow_succ]
    change b^n*b-a^n*a ≤ (b-a)*(a*markedSum a b n i + b^n*markedWeight (i+n))
    linarith only [show a*(b^n-a^n) + (b-a)*b^n ≤
      a*((b-a)*markedSum a b n i) + (b-a)*b^n*markedWeight (i+n) by
        simpa only [mul_one] using add_le_add h₁ h₂]

private theorem giant_ineq {k s : ℕ} (hk : 2 ≤ k)
    (gap : (3:ℕ)^k < 2^s) (near : (2:ℕ)^90*2^s < (2^90+1)*3^k) :
    (3:ℤ)^k < 2^s ∧ 2^83 * ((2:ℤ)^s-3^k) < 3^k-2^k := by
  have hgap : (3:ℤ)^k < 2^s := by exact_mod_cast gap
  have hnear : (2:ℤ)^90*2^s < (2^90+1)*3^k := by exact_mod_cast near
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  have hpow : (2:ℤ)^j ≤ 3^j := by gcongr; norm_num
  simp only [pow_add] at hnear ⊢
  constructor
  · simpa only [pow_add] using hgap
  · norm_num1 at hnear ⊢
    linarith

/-- The actual fixed points at the 200 cuts, represented with a common factor D
in their denominators. Rotate the phase i to obtain the next fixed point. -/
def markedValley (k s i : ℕ) : ℚ :=
  ((((3:ℤ)^k-2^k)*markedSum ((3:ℤ)^k) (2^s) 200 i : ℤ) : ℚ) /
    (((((2:ℤ)^s)^200-((3:ℤ)^k)^200)*markedWeight i : ℤ) : ℚ)

private theorem marked_valleys {k s : ℕ} (ks : k+2 ≤ s) (hk : 2 ≤ k)
    (gap : (3:ℕ)^k < 2^s) (near : (2:ℕ)^90*2^s < (2^90+1)*3^k) (i : ℕ) :
    markedValley k s (i+200) = markedValley k s i ∧ (2:ℚ)^82 < markedValley k s i ∧
    (2:ℚ)^(k+((s-k)+flag (i+1)-flag i))*markedValley k s (i+1) =
      3^k*markedValley k s i + (3^k-2^k) := by
  have ⟨hab,hhigh⟩ := giant_ineq hk gap near
  let a : ℤ := 3^k
  let b : ℤ := 2^s
  let c : ℤ := a-2^k
  let D : ℤ := b^200-a^200
  let u := markedWeight i
  let v := markedWeight (i+1)
  let P := markedSum a b 200 i
  let T := markedSum a b 200 (i+1)
  change a < b at hab
  change 2^83*(b-a) < c at hhigh
  have ha : 0 < a := by dsimp [a]; positivity
  have hD : 0 < D := sub_pos.mpr (pow_lt_pow_left₀ hab ha.le (by decide))
  have hu := weight_bounds i
  have hv := weight_bounds (i+1)
  have hc : 0 < c := by linarith
  have hsum : D ≤ (b-a)*P := markedSum_floor a b ha.le hab 200 i
  have hP : 0 < P := pos_of_mul_pos_right (hD.trans_le hsum) (by omega)
  have hi : 2^82*(D*u) < c*P := by
    have upper := mul_le_mul_of_nonneg_left hu.2 (show 0 ≤ 2^82*D by positivity)
    have lower := mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℤ) ≤ 2^83)
    have strict := mul_lt_mul_of_pos_right hhigh hP
    dsimp only [u]
    linarith only [upper,lower,strict]
  have edge := markedSum_step a b 200 i
  change b*T + a^200*u = a*P + b^200*markedWeight (i+200) at edge
  rw [markedWeight, flag_period] at edge
  change b*T+a^200*u = a*P+b^200*u at edge
  have recur : b*T = a*P + D*u := by dsimp [D]; linarith only [edge]
  have ui : (0:ℚ) < u := by exact_mod_cast (show (0:ℤ) < u by dsimp [u]; omega)
  have vi : (0:ℚ) < v := by exact_mod_cast (show (0:ℤ) < v by dsimp [v]; omega)
  have Di : (0:ℚ) < D := by exact_mod_cast hD
  have ai : (a:ℚ) = 3^k := by simp [a]
  have ci : (c:ℚ) = 3^k-2^k := by simp [c,a]
  have eqN : k+((s-k)+flag (i+1)-flag i)+flag i = s+flag (i+1) := by
    have := flag_le i
    omega
  have powers : (2:ℚ)^(k+((s-k)+flag (i+1)-flag i))*(u:ℚ) = (b:ℚ)*v := by
    simp only [u,v,markedWeight,b,Int.cast_pow,Int.cast_ofNat,← pow_add,eqN]
  refine ⟨?_,?_,?_⟩
  · simp [markedValley,markedSum_period,markedWeight,flag_period]
  · change (2:ℚ)^82 < (↑(c*P):ℚ)/↑(D*u)
    apply (lt_div_iff₀ (by exact_mod_cast mul_pos hD (show 0 < u by omega))).mpr
    exact_mod_cast hi
  · change _ * ((↑(c*T):ℚ)/↑(D*v)) = 3^k*((↑(c*P):ℚ)/↑(D*u))+(3^k-2^k)
    rw [← ci, ← ai]
    push_cast
    field_simp
    have recur' : (b:ℚ)*T = (a:ℚ)*P+(D:ℚ)*u := by exact_mod_cast recur
    linear_combination (T:ℚ)*powers + (v:ℚ)*recur'

/-- At every cut this particular closed positive rational affine path clears
the requested floor. Its 200 positive rise/fall pairs are maximal shortcut runs. -/
theorem giant_marked_valleys (i : ℕ) :
    markedValley giantK giantS (i+200) = markedValley giantK giantS i ∧
    (2:ℚ)^82 < markedValley giantK giantS i ∧
    (2:ℚ)^(giantK+((giantS-giantK)+flag (i+1)-flag i))*markedValley giantK giantS (i+1) =
      3^giantK*markedValley giantK giantS i + (3^giantK-2^giantK) :=
  marked_valleys (by decide) (by decide) giant_power_gap.1 giant_power_gap.2 i

private theorem markedSum_cast (a b : ℤ) (n i : ℕ) :
    ((markedSum a b n i : ℤ) : ZMod 11) = markedSum (a : ZMod 11) (b : ZMod 11) n i := by
  induction n with
  | zero => simp [markedSum]
  | succ n ih => simp [markedSum, ih]

private theorem residue_power (z : ZMod 11) (k r : ℕ) (hz : z^10 = 1) (hr : k%10=r) :
    z^k = z^r := by
  calc z^k = z^(10*(k/10)+k%10) := by rw [Nat.div_add_mod]
       _ = _ := by rw [pow_add,pow_mul,hz,one_pow,one_mul,hr]

private theorem marked_fractional (k s : ℕ) (gap : (3:ℕ)^k < 2^s)
    (ka : (3 : ZMod 11)^k = 4) (sb : (2 : ZMod 11)^s = 10)
    (kc : (2 : ZMod 11)^k = 5) (z : ℤ) : markedValley k s 0 ≠ z := by
  let a : ℤ := 3^k
  let b : ℤ := 2^s
  let N := (a-2^k)*markedSum a b 200 0
  let D := (b^200-a^200)*markedWeight 0
  have hgap : a < b := by dsimp [a,b]; exact_mod_cast gap
  have hD : D ≠ 0 := by
    have : 0 < b^200-a^200 := sub_pos.mpr (pow_lt_pow_left₀ hgap (by dsimp [a]; positivity) (by decide))
    exact (mul_pos this (by decide : 0 < markedWeight 0)).ne'
  intro eqn
  change (N : ℚ)/(D : ℚ) = z at eqn
  have eq₁ : N = z * D := by exact_mod_cast (div_eq_iff (by exact_mod_cast hD : (D : ℚ) ≠ 0)).mp eqn
  have eq₂ := congrArg (fun t : ℤ => (t : ZMod 11)) eq₁
  have modN : (N : ZMod 11) = 3 := by
    simp only [N, Int.cast_mul,Int.cast_sub, Int.cast_pow, markedSum_cast, a,b,Int.cast_ofNat,ka,sb,kc]
    decide +kernel
  have modD : (D : ZMod 11) = 0 := by
    simp only [D,Int.cast_mul,Int.cast_sub,Int.cast_pow,a,b,Int.cast_ofNat,ka,sb]
    have : (10:ZMod 11)^200-4^200=0 := by decide +kernel
    rw [this, zero_mul]
  simp only [modN, Int.cast_mul, modD, mul_zero] at eq₂
  exact (by decide : (3:ZMod 11) ≠ 0) eq₂

/-- The high-floor rational orbit fails integrality at its starting valley modulo 11. -/
theorem giant_marked_nonintegral (z : ℤ) : markedValley giantK giantS 0 ≠ z :=
  marked_fractional giantK giantS giant_power_gap.1
    ((residue_power 3 _ 4 (by decide) (by decide)).trans (by decide))
    ((residue_power 2 _ 5 (by decide) (by decide)).trans (by decide))
    ((residue_power 2 _ 4 (by decide) (by decide)).trans (by decide)) z

/-- No proper rotation of the 200 circular boundary differences fixes the fall word. -/
theorem marked_falls_primitive : ∀ j : Fin 200, 0 < j.val → ∃ i : Fin 200,
    (flag (i.val+1) : ℤ) - flag i.val ≠
      (flag (i.val+j.val+1) : ℤ) - flag (i.val+j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The larger finite specialization cancels a 9360-bit gcd and leaves a proper fraction. -/
theorem marked_gcd_41 :
    let cs := markedCircuits 41 65
    let d := 2^13000 - 3^8200
    let g := Nat.gcd d (circuitOffset cs)
    cs.length = 200 ∧ circuitOdds cs = 8200 ∧ circuitSteps cs = 13000 ∧
      2^9359 ≤ g ∧ g < 2^9360 ∧ 1 < d/g := by decide +kernel

private theorem affine_chain (cs : List Circuit) (i : ℕ) (X : ℕ → ℚ)
    (steps : ∀ j c, cs[j]? = some c →
      2^(c.rise+c.fall)*X (i+j+1) = 3^c.rise*X (i+j)+(3^c.rise-2^c.rise)) :
    2^(circuitSteps cs)*X (i+cs.length) =
      3^(circuitOdds cs)*X i + (circuitOffset cs : ℚ) := by
  induction cs generalizing i with
  | nil => simp [circuitOffset,circuitOdds,circuitSteps]
  | cons c cs ih =>
    have one := steps 0 c rfl
    simp only [Nat.add_zero] at one
    have tail := ih (i+1) (by
      intro j d hd
      simpa only [show i+1+j = i+(j+1) by omega] using steps (j+1) d hd)
    have ht : 2^c.rise ≤ 3^c.rise := Nat.pow_le_pow_left (by decide) _
    change (2:ℚ)^((c.rise+c.fall)+circuitSteps cs)*X (i+(cs.length+1)) =
      3^(c.rise+circuitOdds cs)*X i + (↑(3^(circuitOdds cs)*(3^c.rise-2^c.rise)+
        2^(c.rise+c.fall)*circuitOffset cs) : ℚ)
    rw [show i+(cs.length+1) = i+1+cs.length by omega]
    push_cast [Nat.cast_sub ht]
    linear_combination (2:ℚ)^(c.rise+c.fall)*tail + (3:ℚ)^(circuitOdds cs)*one

private theorem marked_word {k s : ℕ} (hk : 0 < k) (X : ℕ → ℚ) (closed : X 200 = X 0)
    (stepEq : ∀ i, 2^(k+(s-k+flag (i+1)-flag i))*X (i+1) = 3^k*X i+(3^k-2^k)) :
    let w := circuitBits (markedCircuits k s)
    let D := (2:ℤ)^w.length - wordMul w
    follows w D (wordAdd w) (wordAdd w) ∧ (wordAdd w : ℚ)/(D:ℚ) = X 0 := by
  let cs := markedCircuits k s
  let w := circuitBits cs
  have hc : cs.length = 200 := by simp [cs,markedCircuits]
  have hw : w ≠ [] := by
    intro h
    have hm : (⟨k, s-k+flag 1-flag 0⟩ : Circuit) ∈ cs := by
      apply List.mem_map.mpr
      exact ⟨0,by decide,rfl⟩
    have hnil := List.flatMap_eq_nil_iff.mp h _ hm
    have hlen := congrArg List.length hnil
    simp at hlen
    omega
  refine ⟨periodic_witness w hw,?_⟩
  have hd := period_denom_odd w hw
  have hne : (2:ℤ)^w.length - wordMul w ≠ 0 := by omega
  have eqn := affine_chain cs 0 X (by
    intro j c hj
    have lim : j < 200 := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      omega
    have ec : (markedCircuits k s)[j]? = some ⟨k, s-k+flag (j+1)-flag j⟩ := by
      simp [markedCircuits,List.getElem?_map,List.getElem?_range lim]
    have := Option.some.inj (hj.symm.trans ec)
    subst c
    simpa only [Nat.zero_add] using stepEq j)
  rw [Nat.zero_add,hc,closed] at eqn
  change (wordAdd w : ℚ)/(↑((2:ℤ)^w.length-wordMul w):ℚ) = X 0
  apply (div_eq_iff (by exact_mod_cast hne : (↑((2:ℤ)^w.length-wordMul w):ℚ) ≠ 0)).mpr
  dsimp only [w]
  rw [wordMul_eq,(circuit_coeff cs).1,(circuit_coeff cs).2.1,(circuit_coeff cs).2.2]
  push_cast
  linarith only [eqn]

/-- The giant affine fixed point is the rational point following the actual
concatenated 200-circuit shortcut word, in the odd-denominator numerator model. -/
theorem giant_marked_parity :
    let w := circuitBits (markedCircuits giantK giantS)
    let D := (2:ℤ)^w.length-wordMul w
    follows w D (wordAdd w) (wordAdd w) ∧
      (wordAdd w : ℚ)/(D:ℚ) = markedValley giantK giantS 0 :=
  marked_word (by decide) (markedValley giantK giantS) (giant_marked_valleys 0).1
    (fun i => (giant_marked_valleys i).2.2)

/-- Concrete outgoing parity trace, unique bounded CRT representative and first
failed incoming ternary digit. The upper bound is a parameter of the CRT test. -/
def RampCut (x y : ℕ) (cs : List Circuit) (d t r₂ r₃ L h rem : ℕ) : Prop :=
  2^82 < x ∧ x % 2^d = r₂ ∧ x % 3^t = r₃ ∧
    follows (circuitBits cs) 1 x y ∧ iter (circuitTicks cs) x = y ∧
    (2^L*x+1) % 3^h = rem ∧
    ∀ z < 5296673413428764729312537490, z % 2^d = r₂ → z % 3^t = r₃ → z = x

private theorem ramp_mod (L x m r : ℕ) (h : (Nat.powMod 2 L m*x+1)%m = r) :
    (2^L*x+1)%m = r := by
  have e : Nat.powMod 2 L m ≡ 2^L [MOD m] := by simp [Nat.ModEq,Nat.powMod_def]
  have reduced : (2^L*x+1)%m = (Nat.powMod 2 L m*x+1)%m := ((e.mul_right x).add_right 1).symm
  exact reduced.trans h

private theorem cut_unique (d t x cap r₂ r₃ : ℕ) (hd : x % 2^d = r₂) (ht : x % 3^t = r₃)
    (hx : x < cap) (hm : cap ≤ 2^d * 3^t) :
    ∀ z < cap, z % 2^d = r₂ → z % 3^t = r₃ → z = x := by
  intro z hz h₂ h₃
  have cop := (by decide : Nat.Coprime 2 3).pow d t
  exact ((Nat.modEq_and_modEq_iff_modEq_mul cop).mp
    ⟨h₂.trans hd.symm,h₃.trans ht.symm⟩).eq_of_lt_of_lt (hz.trans_le hm) (hx.trans_le hm)

/-- Two tall integer starts have four actual outgoing circuits, then fail the
incoming condition at the first extra nonzero ternary digit (60 and 59). -/
theorem heterogeneous_cut_failures :
    RampCut 38685626227676764676873471 146694041578564789766833244225
      [⟨8,2⟩,⟨8,2⟩,⟨9,2⟩,⟨9,2⟩] 43 31 8631086275839 328668593931491
      238728475000536782641043155462 60 (3^59) ∧
    RampCut 38685626228498017459846655 1670936817391311687112957266893
      [⟨9,2⟩,⟨9,2⟩,⟨11,2⟩,⟨11,2⟩] 49 28 266933915827711 6081754156625
      285250065333784269075653464826 59 (2*3^58) := by
  constructor <;> unfold RampCut <;>
    refine ⟨by decide, by decide, by decide, (follows_iff _ _ _ _ (by decide)).mpr (by decide +kernel),
      by decide +kernel, ramp_mod _ _ _ _ (by decide +kernel),
      cut_unique _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)⟩

/-! The 200-circuit mask splits into periods 8 and 50. The same homogeneous
factor of degree 144 divides the modulus and both contributions to the offset. -/

private def moment (u : ℕ → ℤ) (a b : ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n+1, i => a*moment u a b n i + b^n*u (i+n)

private theorem moment_append (u : ℕ → ℤ) (a b : ℤ) (n h i : ℕ) :
    moment u a b (n+h) i = a^h*moment u a b n i + b^n*moment u a b h (i+n) := by
  induction h with
  | zero => simp [moment]
  | succ h ih =>
    change a*moment u a b (n+h) i + b^(n+h)*u (i+(n+h)) =
      a^(h+1)*moment u a b n i + b^n*(a*moment u a b h (i+n) + b^h*u ((i+n)+h))
    rw [ih,pow_add,pow_succ,Nat.add_assoc]
    ring

private theorem moment_period {u : ℕ → ℤ} {h : ℕ} (period : ∀ i, u (i+h) = u i)
    (a b : ℤ) (n i : ℕ) : moment u a b n (i+h) = moment u a b n i := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [moment, ih, show i+h+n = i+n+h by omega,period]

private theorem periodic_factor {u : ℕ → ℤ} {h : ℕ} (p : ∀ i, u (i+h) = u i)
    (p' : ∀ i, u (i+200) = u i) {a b F Q : ℤ} (nonzero : b^h-a^h ≠ 0)
    (factor : b^200-a^200 = (b^h-a^h)*(F*Q)) : F ∣ moment u a b 200 0 := by
  have t := moment_append u a b 200 h 0
  have s := moment_append u a b h 200 0
  rw [Nat.zero_add, Nat.add_comm 200 h, moment_period p' a b h 0] at t
  rw [moment_period p a b 200 0] at s
  have commutation : (b^h-a^h)*moment u a b 200 0 = (b^200-a^200)*moment u a b h 0 := by
    linarith only [t,s]
  refine ⟨Q*moment u a b h 0, mul_left_cancel₀ nonzero ?_⟩
  rw [commutation,factor]; ring

private def geom (x y : ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => y*geom x y n+x^n

private theorem geom_eq (x y : ℤ) (n : ℕ) :
    (x-y)*geom x y n = x^n-y^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih => simp only [geom,pow_succ]; linear_combination y*ih

private def alt25 (x y : ℤ) := geom x (-y) 25

private theorem alt25_eq (x y : ℤ) : (x+y)*alt25 x y = x^25+y^25 := by
  change (x+y)*geom x (-y) 25 = _
  rw [← sub_neg_eq_add, geom_eq]
  ring

private theorem alt25_lower {x y : ℤ} (hy : 0 < y) (hlt : y < x) :
    x^24 < 2*alt25 x y := by
  have hx : 0 < x := by omega
  have ident := alt25_eq x y
  have pos : 0 < alt25 x y := pos_of_mul_pos_right (by rw [ident]; positivity) (by omega)
  apply lt_of_mul_lt_mul_left (a:=x) _ hx.le
  calc x*x^24 = x^25 := by ring
       _ ≤ x^25+y^25 := le_add_of_nonneg_right (pow_nonneg hy.le _)
       _ = (x+y)*alt25 x y := ident.symm
       _ < _ := by linarith only [mul_lt_mul_of_pos_right (show x+y < 2*x by omega) pos]

private def everyEight (i : ℕ) : ℤ := if i%8=2 then 2 else 1
private def everyFifty (i : ℕ) : ℤ := if i%50=1 then 1 else 0

private theorem markedSum_split (a b : ℤ) (n i : ℕ) :
    markedSum a b n i = moment everyEight a b n i + moment everyFifty a b n i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have split (j : ℕ) : (2:ℤ)^flag j = everyEight j + everyFifty j := by
      unfold flag everyEight everyFifty
      split_ifs <;> first | decide | omega
    simp only [markedSum,moment,ih,split]; ring

private theorem marked_factor {a b : ℤ} (ha : 0 < a) (hab : a < b) :
    let F := alt25 (b^2) (a^2)*alt25 (b^4) (a^4)
    F ∣ b^200-a^200 ∧ F ∣ markedSum a b 200 0 ∧ b^144 < 4*F := by
  let F := alt25 (b^2) (a^2)*alt25 (b^4) (a^4)
  let z := (b^2+a^2)*(b^4+a^4)
  let q := geom (b^2) (a^2) 25
  have factor_alt : F*z = (b^50+a^50)*(b^100+a^100) := by
    calc F*z = ((b^2+a^2)*alt25 (b^2) (a^2))*((b^4+a^4)*alt25 (b^4) (a^4)) := by dsimp [F,z]; ring
         _ = _ := by rw [alt25_eq,alt25_eq]; ring
  have g : (b^2-a^2)*q = b^50-a^50 := by
    change (b^2-a^2)*geom (b^2) (a^2) 25 = _
    rw [geom_eq]
    ring
  have f50 : b^200-a^200 = (b^50-a^50)*(F*z) := by rw [factor_alt]; ring
  have f8 : b^200-a^200 = (b^8-a^8)*(F*q) := by
    rw [f50,← g]
    dsimp only [z]
    ring
  have diff (h : ℕ) (hh : h ≠ 0) : b^h-a^h ≠ 0 := (sub_pos.mpr (pow_lt_pow_left₀ hab ha.le hh)).ne'
  have e₈ : F ∣ moment everyEight a b 200 0 := periodic_factor (h:=8)
    (by intro i; simp [everyEight]) (by intro i; simp [everyEight,Nat.add_mod])
    (diff _ (by decide)) f8
  have e₅₀ : F ∣ moment everyFifty a b 200 0 := periodic_factor (h:=50)
    (by intro i; simp [everyFifty]) (by intro i; simp [everyFifty,Nat.add_mod])
    (diff _ (by decide)) f50
  refine ⟨⟨(b^50-a^50)*z,by rw [f50]; ring⟩, markedSum_split a b 200 0 ▸ dvd_add e₈ e₅₀, ?_⟩
  have e₂ := alt25_lower (pow_pos ha 2) (pow_lt_pow_left₀ hab ha.le (by decide : 2 ≠ 0))
  have e₄ := alt25_lower (pow_pos ha 4) (pow_lt_pow_left₀ hab ha.le (by decide : 4 ≠ 0))
  have hb : 0 < b := ha.trans hab
  calc b^144 = (b^2)^24*(b^4)^24 := by ring
       _ < (2*alt25 (b^2) (a^2))*(2*alt25 (b^4) (a^4)) :=
         (mul_lt_mul_of_pos_right e₂ (by positivity)).trans
           (mul_lt_mul_of_pos_left e₄ ((by positivity : 0 < (b^2)^24).trans e₂))
       _ = _ := by ring

/-- The exact giant marked denominator and the numerator at its initial cut
both have a common factor F > (2^s)^144/4. This is a deterministic cancellation
of approximately 72 percent of the full 200-circuit bit budget. -/
theorem giant_marked_common_factor :
    let a := (3:ℤ)^giantK
    let b := (2:ℤ)^giantS
    ∃ F : ℤ, F ∣ b^200-a^200 ∧ F ∣ (a-2^giantK)*markedSum a b 200 0 ∧ b^144 < 4*F := by
  let a := (3:ℤ)^giantK
  let b := (2:ℤ)^giantS
  have castGap (k s : ℕ) (h : (3:ℕ)^k < 2^s) : (3:ℤ)^k < 2^s := by exact_mod_cast h
  have hab : a < b := castGap giantK giantS giant_power_gap.1
  have ⟨d,n,size⟩ := marked_factor (show 0 < a by dsimp [a]; positivity) hab
  exact ⟨_, d, dvd_mul_of_dvd_right n _, size⟩

#print axioms fall_shift_delta_exact
#print axioms swap_delta_exact
#print axioms patch_numerator
#print axioms cycle_iff_modular_knapsack
#print axioms two_arc_gluing_iff_cycle
#print axioms word_capacity_bound
#print axioms full_modulus_capacity_15601
#print axioms lattice_control_replays
#print axioms marked_rational_cycle
#print axioms giant_power_gap
#print axioms giant_marked_valleys
#print axioms giant_marked_nonintegral
#print axioms marked_falls_primitive
#print axioms marked_gcd_41
#print axioms giant_marked_parity
#print axioms heterogeneous_cut_failures
#print axioms giant_marked_common_factor

end Collatz.Wave5.CycleForcingLatticeAndGluing
