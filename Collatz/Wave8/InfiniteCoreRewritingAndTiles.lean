import Collatz.Wave7.NonMonotoneRewritingAndNineTiles
import Mathlib.Data.Nat.PadicValNat

/-! # Arithmetic rewrite guards, legal block gaps and no-omission joins -/

-- BEGIN JOIN

namespace Collatz.Wave8.PageJoin

open Collatz.Wave5.TileHeight
open Collatz.Wave1.AdelicSpectral (offset)

private abbrev B : ℤ := 134217728
private abbrev M : ℤ := 387420489

/-- The integer inverse of the tile gain modulo the nine-tile period.
Reducing the same inverse modulo any smaller tile period gives its inverse there. -/
def gainInv : ℤ := 11838012677902913342018710152197316543905611680844491574966538529810034937

/-- The individual nonnegative representatives used by the joins. -/
def term (period : ℤ) (n i : ℕ) : ℤ :=
  (-(offset 27 (tileSource n i) : ℤ) * B^i * gainInv^(i+1)) % period

/-- Sum a consecutive slice, starting at index `a`. -/
def slice (f : ℕ → ℤ) (a k : ℕ) : ℤ := ∑ i ∈ Finset.range k, f (a+i)

attribute [local irreducible] tileSource offset

private theorem telescope {n J : ℕ} (hn : 0 < n) (hs : Survives n J)
    {P : ℤ} (inv : M * gainInv ≡ 1 [ZMOD P]) (k : ℕ) (hk : k ≤ J) :
    slice (term P n) 0 k + B^k * gainInv^k * (tileSource n k : ℤ) ≡ n [ZMOD P] := by
  induction k with
  | zero => simp [slice, tileSource, Collatz.Wave1.AdelicSpectral.trajectory]
  | succ k ih =>
    have step : B * (tileSource n (k+1) : ℤ) =
        M * (tileSource n k : ℤ) + (offset 27 (tileSource n k) : ℤ) := by
      have e := (survivor_segment hn hs).step k (by omega)
      change 134217728 * tileSource n (k+1) = 387420489 * tileSource n k + _ at e
      have ce := congrArg (Nat.cast : ℕ → ℤ) e
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using ce
    have one := inv.mul_left (B^k * gainInv^k * (tileSource n k : ℤ))
    have unroll : slice (term P n) 0 (k+1) =
        slice (term P n) 0 k + term P n k := by simp [slice, Finset.sum_range_succ]
    rw [unroll, add_assoc]
    apply Int.ModEq.trans _ (ih (by omega))
    apply Int.ModEq.add_left
    unfold term
    refine ((Int.mod_modEq _ P).add_right _).trans ?_
    calc
      _ = B^k * gainInv^k * (B * (tileSource n (k+1) : ℤ) -
          (offset 27 (tileSource n k) : ℤ)) * gainInv := by simp only [pow_succ]; ring
      _ = B^k * gainInv^k * (tileSource n k : ℤ) * (M * gainInv) := by rw [step]; ring
      _ ≡ _ [ZMOD P] := by simpa only [mul_one] using one

private theorem slice_floor {T : ℤ} (ht : 0 < T) (f : ℕ → ℤ) (a k : ℕ) :
    0 ≤ slice f a k - T * slice (fun i => f i / T) a k ∧
    slice f a k - T * slice (fun i => f i / T) a k ≤ (k : ℤ)*(T-1) := by
  induction k with
  | zero => simp [slice]
  | succ k ih =>
    have e := Int.emod_add_mul_ediv (f (a+k)) T
    have lo := Int.emod_nonneg (f (a+k)) ht.ne'
    have hi := Int.emod_lt_of_pos (f (a+k)) ht
    simp only [slice, Finset.sum_range_succ, Int.natCast_succ, mul_add, add_mul, one_mul] at *
    constructor <;> linarith

private theorem split_eight (f : ℕ → ℤ) :
    slice f 0 8 = slice f 0 4 + slice f 4 4 := by
  simpa [slice, Nat.add_comm] using Finset.sum_range_add f 4 4

/-- Dropping eight low limbs loses a carry in 0 through 7. The result is a
signed representative, so this statement covers both ends of the machine circle. -/
theorem eight_limb_window {T W C x : ℤ} (ht : 0 < T) (hx : 0 ≤ x) (bound : x < T*W)
    (a : ℕ → ℤ) (matchSum : slice a 0 8 ≡ x [ZMOD T*C]) :
    ∃ z : ℤ, -7 ≤ z ∧ z < W ∧
      slice (fun i => a i/T) 0 4 + slice (fun i => a i/T) 4 4 ≡ z [ZMOD C] := by
  obtain ⟨q,hq⟩ := Int.modEq_iff_add_fac.mp matchSum.symm
  let u := slice (fun i => a i/T) 0 8
  let z := u-C*q
  have rem := slice_floor ht a 0 8
  change 0 ≤ slice a 0 8 - T*u ∧ slice a 0 8 - T*u ≤ 8*(T-1) at rem
  have e : slice a 0 8 - T*u = x-T*z := by dsimp [z]; rw [hq]; ring
  rw [e] at rem
  refine ⟨z, ?_, ?_, ?_⟩
  · by_contra! low
    have := mul_le_mul_of_nonneg_left (show z ≤ -8 by omega) ht.le
    linarith
  · by_contra! high
    have := mul_le_mul_of_nonneg_left high ht.le
    linarith
  · rw [← split_eight]
    exact Int.modEq_iff_add_fac.mpr ⟨-q, by dsimp [z,u]; ring⟩

/-- The three right-page indices for a signed window, including rollover at
page zero. Page width is W and N is the number of pages. -/
theorem three_wrap_pages {W N C l r z : ℤ} (width : 7 ≤ W) (align : W*N ∣ C)
    (lo : -7 ≤ z) (hi : z < W) (arc : l+r ≡ z [ZMOD C]) :
    ∃ j : ℤ, 0 ≤ j ∧ j ≤ 2 ∧ r/W ≡ -(l/W)-j [ZMOD N] := by
  obtain ⟨d,hd⟩ := align
  obtain ⟨q,hq⟩ := Int.modEq_iff_add_fac.mp arc.symm
  have wl : 0 < W := by omega
  let t := l/W+r/W-N*(d*q)
  have eqn : W*t + l%W+r%W = z := by
    dsimp [t]
    linear_combination (norm := ring) (Int.emod_add_mul_ediv l W) +
      (Int.emod_add_mul_ediv r W) + hq + q*hd
  have h₀ := Int.emod_nonneg l wl.ne'
  have h₁ := Int.emod_nonneg r wl.ne'
  have h₂ := Int.emod_lt_of_pos l wl
  have h₃ := Int.emod_lt_of_pos r wl
  refine ⟨-t, ?_, ?_, Int.modEq_iff_add_fac.mpr ⟨-(d*q), ?_⟩⟩
  · by_contra! neg
    have := mul_le_mul_of_nonneg_left (show 1 ≤ t by omega) wl.le
    linarith
  · by_contra! big
    have := mul_le_mul_of_nonneg_left (show t ≤ -3 by omega) wl.le
    linarith
  · dsimp [t]; ring

/-- Every actual positive depth-nine survivor under the cutoff passes the
eight-term circular-limb and wraparound-page filters, using its own eight tiles.
T, W, C are respectively the chop unit, cutoff in chop units, and limb modulus. -/
theorem survivor_eight_join {n : ℕ} (hn : 0 < n) (hs : Survives n 9)
    {T W C N : ℤ} (ht : 0 < T) (bound : (n : ℤ) < T*W)
    (fits : T*C ∣ B^8) (width : 7 ≤ W) (align : W*N ∣ C) :
    let a := term (B^9) n
    let l := slice (fun i => a i/T) 0 4 % C
    let r := slice (fun i => a i/T) 4 4 % C
    ∃ z : ℤ, -7 ≤ z ∧ z < W ∧ l+r ≡ z [ZMOD C] ∧
      ∃ j : ℤ, 0 ≤ j ∧ j ≤ 2 ∧ r/W ≡ -(l/W)-j [ZMOD N] := by
  dsimp only
  have tel := telescope hn hs (P := B^9) (by decide) 8 (by decide)
  have div9 : T*C ∣ B^9 := fits.trans (by decide : B^8 ∣ B^9)
  have vanish : T*C ∣ B^8 * gainInv^8 * (tileSource n 8 : ℤ) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left fits _) _
  have matched := ((Int.ModEq.refl (slice (term (B^9) n) 0 8)).add
    vanish.modEq_zero_int).symm.trans (tel.of_dvd div9)
  obtain ⟨z,lo,hi,arc⟩ := eight_limb_window ht (Int.natCast_nonneg n) bound
    (term (B^9) n) (by simpa using matched)
  have both := ((Int.mod_modEq _ C).add (Int.mod_modEq _ C)).trans arc
  exact ⟨z,lo,hi,both,three_wrap_pages width align lo hi both⟩



/-- The exact unsigned acceptance test at h = 147, with the original 64-bit
limb, chop at bit 143, and 22 middle page bits. -/
theorem eight_join_147 {n : ℕ} (hn : 0 < n) (hs : Survives n 9) (cut : n < 2^147) :
    let a := term (B^9) n
    let l := slice (fun i => a i/2^143) 0 4 % 2^64
    let r := slice (fun i => a i/2^143) 4 4 % 2^64
    let m := (l+r)%2^64
    (m < 16 ∨ 2^64-7 ≤ m) ∧
      (r/16 ≡ -(l/16)-2 [ZMOD 2^22] ∨
       r/16 ≡ -(l/16)-1 [ZMOD 2^22] ∨ r/16 ≡ -(l/16) [ZMOD 2^22]) := by
  have bound : (n : ℤ) < (2:ℤ)^143*16 := by norm_num1 at cut ⊢; omega
  obtain ⟨z,lo,hi,arc,j,jlo,jhi,page⟩ := survivor_eight_join hn hs
    (T := 2^143) (W := 16) (C := 2^64) (N := 2^22) (by decide) bound
    (by decide) (by decide) (by decide)
  dsimp only
  constructor
  · change _ % 2^64 = z % 2^64 at arc
    rw [arc]
    norm_num1; omega
  · interval_cases j
    · exact Or.inr (Or.inr (by simpa only [sub_zero] using page))
    · exact Or.inr (Or.inl page)
    · exact Or.inl page

/-- Middle-bit and high-bit sums of a three-term side, before marginal reduction. -/
def triple (f : ℕ → ℤ) (unit : ℤ) := slice (fun i => f i / unit) 0 3

def signedLeft (a : ℕ → ℤ) (i : ℕ) :=
  if i = 0 then (a i - 8*B^6) % B^8 else a i

def signedRight (a : ℕ → ℤ) (i : ℕ) := (-a (3+i)) % B^8

/-- The six-term page belongs to the negated right triple. It is independent of h. -/
def projectedPage (r : ℕ → ℤ) := (triple r (2^110) % 2^56) / 2^44

private theorem shifted_sum (a : ℕ → ℤ) :
    slice (signedLeft a) 0 3 - slice (signedRight a) 0 3 ≡
      slice a 0 6 - 8*B^6 [ZMOD B^8] := by
  have L := ((Int.mod_modEq (a 0-8*B^6) (B^8)).add_right (a 1)).add_right (a 2)
  have R := ((Int.mod_modEq (-a 3) (B^8)).add (Int.mod_modEq (-a 4) (B^8))).add
    (Int.mod_modEq (-a 5) (B^8))
  convert L.sub R using 1
  · simp [slice, signedLeft, signedRight, Finset.sum_range_succ]
  · simp [slice, Finset.sum_range_succ]; ring

private theorem six_origin {n : ℕ} (hn : 0 < n) (hs : Survives n 9)
    (bound : (n : ℤ) < 2^148) :
    let a := term (B^8) n
    let q := slice a 0 6 / B^6
    slice a 0 6 = n + B^6*q ∧ (tileSource n 6 : ℤ) ≡ -M^6*q [ZMOD B^2] := by
  dsimp only
  have tel := telescope hn hs (P := B^8) (by decide) 6 (by decide)
  obtain ⟨t,ht⟩ := Int.modEq_iff_add_fac.mp tel.symm
  let x : ℤ := tileSource n 6
  let q := B^2*t-gainInv^6*x
  have e : slice (term (B^8) n) 0 6 = n + B^6*q := by
    dsimp [q,x]; linear_combination ht
  have quot : slice (term (B^8) n) 0 6 / B^6 = q := by
    rw [e]; norm_num1 at bound ⊢; omega
  rw [quot]
  refine ⟨e, Int.modEq_iff_dvd.mpr ?_⟩
  have ident : ((M*gainInv)^6 - 1) = B^2 * (((M*gainInv)^6-1) / B^2) := by decide
  refine ⟨-M^6*t + (((M*gainInv)^6-1) / B^2)*x, ?_⟩
  change -M^6*q-x = _
  dsimp [q]
  linear_combination x*ident

/-- The projected six-term implementation compares two signed triples. Its
middle-bit window has three units of padding on each side. At this height the
upper-limb division anchored at the right page predicts the quotient modulo B². -/
theorem projected_triples {n q H : ℤ} (l r : ℕ → ℤ) (hn : 0 ≤ n)
    (below : n < 2^110*H) (height : H ≤ 2^38) (marker : q % 16 = 8)
    (exactSum : slice l 0 3 - slice r 0 3 ≡ n + B^6*(q-8) [ZMOD B^8]) :
    let lk := triple l (2^110)
    let rk := triple r (2^110)
    let anchor := (4*projectedPage r)%1024
    let rounded (f : ℕ → ℤ) := ((triple f (2^152)-anchor+512)%2^64)/1024
    (∃ z : ℤ, -3 ≤ z ∧ z ≤ H+3 ∧ lk-rk ≡ z [ZMOD 2^56]) ∧
      rounded l - rounded r + 8 ≡ q [ZMOD B^2] := by
  dsimp only
  obtain ⟨t,ht⟩ := Int.modEq_iff_add_fac.mp exactSum.symm
  let k := q-8+B^2*t
  have e : slice l 0 3 - slice r 0 3 = n+B^6*k := by
    dsimp [k]; linear_combination ht
  have mult : 16 ∣ k := by dsimp [k]; norm_num1; omega
  have lr (f : ℕ → ℤ) (u : ℤ) (hu : 0 < u) :
      0 ≤ slice f 0 3 - u * triple f u ∧ slice f 0 3 - u * triple f u ≤ 3*(u-1) :=
    slice_floor hu f 0 3
  have ml := lr l (2^110) (by decide)
  have mr := lr r (2^110) (by decide)
  have tl := lr l (2^152) (by decide)
  have tr := lr r (2^152) (by decide)
  let mid := triple l (2^110)-triple r (2^110)
  let anchor := (4*projectedPage r)%1024
  let j := triple r (2^110) / 2^52
  constructor
  · obtain ⟨v,hv⟩ := mult
    refine ⟨mid - 2^56*v, ?_, ?_, Int.modEq_iff_add_fac.mpr ⟨-v, by dsimp [mid]; ring⟩⟩
    all_goals dsimp only [mid]; norm_num1 at e below ml mr hv ⊢; omega
  · have rightApprox :
        -3 ≤ triple r (2^152)-anchor-1024*j ∧ triple r (2^152)-anchor-1024*j ≤ 5 := by
      dsimp [anchor, projectedPage, j]
      norm_num1 at mr tr ⊢
      omega
    have diffApprox :
        -3 ≤ triple l (2^152)-triple r (2^152)-1024*k ∧
        triple l (2^152)-triple r (2^152)-1024*k ≤ 4 := by
      norm_num1 at tl tr e below height ⊢
      omega
    change (((triple l (2^152)-anchor+512)%2^64)/1024 -
      ((triple r (2^152)-anchor+512)%2^64)/1024 + 8) ≡ q [ZMOD B^2]
    have rightRound : (triple r (2^152)-anchor+512)/1024 = j := by omega
    have leftRound : (triple l (2^152)-anchor+512)/1024 = j+k := by omega
    have wrap (v : ℤ) : (v % 2^64)/1024 = (v/1024)%(B^2) := by norm_num1; omega
    rw [wrap, wrap, leftRound, rightRound]
    have red := (((Int.mod_modEq (j+k) (B^2)).sub (Int.mod_modEq j (B^2))).add_right 8)
    refine red.trans (Int.modEq_iff_add_fac.mpr ⟨-t, ?_⟩)
    dsimp [k]; ring

end Collatz.Wave8.PageJoin

-- END JOIN

-- BEGIN GUARDS

namespace Collatz.Wave8.Guards

open Collatz.Wave1.AdelicSpectral (T trajectory)
open Collatz.Wave2.Rewriting Collatz.Wave2.Rewriting.Digit
open Collatz.Wave4.RewritingAndTiles.Matrices
open Collatz.Wave6.PrefixGuard
open Collatz.Wave7.Adaptive

/-- Strip all binary zeroes after one shortcut at the current odd core. -/
def nextCore (c : ℕ) := (T c).divMaxPow 2

/-- Stop at either anchor, or reject at the first nondecreasing odd-core step. -/
def tree (c : ℕ) : Bool :=
  if c = 487 ∨ c = 731 then true
  else if _h : nextCore c < c then tree (nextCore c) else false
termination_by c

def arithmeticGuard (n : ℕ) := tree (n.divMaxPow 2)

def Guarded (h : ℕ) (u v : Word) : Prop :=
  Extended h u v ∨ (TaggedStep 8 u v ∧ arithmeticGuard (value u) = true)

private theorem core_eq {c : ℕ} (odd : c % 2 = 1) : c.divMaxPow 2 = c := by
  have pos : 0 < c := by omega
  have eqn := Nat.divMaxPow_mul_pow_padicValNat 2 c
  cases he : padicValNat 2 c with
  | zero => simpa [he] using eqn
  | succ k =>
    rw [he,pow_succ,← Nat.mul_assoc] at eqn
    omega

theorem guard_on_ray (a c : ℕ) (odd : c % 2 = 1) :
    arithmeticGuard (2^a*c) = tree c := by
  simp [arithmeticGuard,core_eq odd]

private theorem from_next (k n : ℕ) : trajectory (k+1) n = trajectory k (T n) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg T ih

private theorem pass_twos (a k c : ℕ) : trajectory (a+k) (2^a*c) = trajectory k c := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, from_next, pow_succ, show 2^a*2*c = 2*(2^a*c) by ring]
    simpa [T] using ih

private theorem hits_from_core {n : ℕ} (hit : ∃ k, trajectory k (n.divMaxPow 2) = 1) :
    ∃ k, trajectory k n = 1 := by
  obtain ⟨k,hk⟩ := hit
  let a := padicValNat 2 n
  have he : 2^a*n.divMaxPow 2 = n := by
    rw [Nat.mul_comm]; exact Nat.divMaxPow_mul_pow_padicValNat 2 n
  exact ⟨a+k, he ▸ (pass_twos a k (n.divMaxPow 2)).trans hk⟩

private theorem tree_hits (c : ℕ) (ok : tree c = true) : ∃ k, trajectory k c = 1 := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    by_cases anchor : c = 487 ∨ c = 731
    · rcases anchor with rfl | rfl
      · exact ⟨90,by decide +kernel⟩
      · exact ⟨89,by decide +kernel⟩
    · rw [tree,ite_eq_right anchor] at ok
      split at ok
      · rename_i drop
        obtain ⟨k,hk⟩ := hits_from_core (n := T c) (ih _ drop ok)
        exact ⟨k+1,(from_next k c).trans hk⟩
      · contradiction

private theorem full_accessible (k : ℕ) (w : Word) (hk : trajectory k (value w) = 1) :
    Acc (fun v u => Rewrite u v) w := by
  induction k generalizing w with
  | zero =>
    have atOne : value w = 1 := hk
    clear hk
    induction w using (measure conversionWeight).wf.induction with
    | h u ih =>
      constructor
      intro v step
      rcases rewrite_sound step with ⟨eqn,drop⟩ | ⟨gt,_⟩
      · exact ih v drop (eqn.trans atOne)
      · omega
  | succ k ih =>
    induction w using (measure conversionWeight).wf.induction with
    | h u lower =>
      constructor
      intro v step
      rcases rewrite_sound step with ⟨eqn,drop⟩ | ⟨_,next⟩
      · exact lower v drop (eqn.symm ▸ hk)
      · exact ih v (by rwa [from_next, ← next] at hk)

private theorem guarded_sub {h u v} (edge : Guarded h u v) : Rewrite u v := by
  apply rewrite_iff_tagged.mpr
  rcases edge with (((⟨j,st,_⟩ | ⟨st,_⟩) | hp) | ⟨st,_⟩) | ⟨st,_⟩
  · exact ⟨j,st⟩
  · exact ⟨_,st⟩
  · exact ⟨_,marked_prefix_tag hp⟩
  · exact ⟨_,st⟩
  · exact ⟨_,st⟩

/-- Works for arbitrary scheduling, including all old permissions. -/
theorem guarded_terminates (h : ℕ) : WellFounded (fun v u => Guarded h u v) := by
  constructor
  intro w
  induction w using (extended_terminates h).induction with
  | h u ih =>
    by_cases ok : arithmeticGuard (value u) = true
    · obtain ⟨k,hk⟩ := hits_from_core (tree_hits _ ok)
      exact Subrelation.accessible (fun {_ _} e => guarded_sub e) (full_accessible k u hk)
    · constructor
      rintro v (old | ⟨_,yes⟩)
      · exact ih v old
      · contradiction

/-- The old counterexample gives a new firing at every exponent. -/
theorem strict_extension (a : ℕ) :
    (∀ u v, Extended 80 u v → Guarded 80 u v) ∧
    ∃ u v, value u = 2^a*487 ∧ TaggedStep 8 u v ∧ Guarded 80 u v ∧ ¬Extended 80 u v := by
  obtain ⟨u,v,hu,tag,miss,_⟩ := residual_487 a
  refine ⟨fun _ _ => Or.inl,u,v,hu,tag,Or.inr ⟨tag,?_⟩,miss⟩
  rw [hu,guard_on_ray a 487 (by decide),tree]; simp

/-- On the complete class one modulo four, the intercept prevents strict descent only at one. -/
theorem two_step_contraction (m : ℕ) :
    trajectory 2 (4*m+1) = 3*m+1 ∧ (trajectory 2 (4*m+1) < 4*m+1 ↔ 0 < m) := by
  have h₁ : T (4*m+1) = 6*m+2 := by unfold T; split <;> omega
  have h₂ : T (6*m+2) = 3*m+1 := by unfold T; split <;> omega
  change T (T (4*m+1)) = _ ∧ (T (T (4*m+1)) < _ ↔ _)
  rw [h₁,h₂]
  omega

/-- A two-shortcut descent can be followed by a larger guarded odd core.
This refutes strict decrease between successive visits to the proposed dyadic class. -/
theorem contracting_class_obstruction :
    9 % 4 = 1 ∧ trajectory 2 9 = 7 ∧ 7 < 9 ∧
    trajectory 4 9 = 17 ∧ 17 % 4 = 1 ∧ 9 < 17 ∧
    (∀ i : Fin 4, 0 < i.val → ((trajectory i.val 9).divMaxPow 2) % 4 ≠ 1) := by
  decide +kernel


/-- Continue only through strict odd-core descents and stop upon reaching an anchor. -/
def Down (c d : ℕ) : Prop := ¬(c = 487 ∨ c = 731) ∧ d = nextCore c ∧ d < c

/-- Exact arithmetic classification of the rays rejected by the new permission. -/
theorem residual_ray_iff (a c : ℕ) (odd : c % 2 = 1) :
    arithmeticGuard (2^a*c) = false ↔
      ∃ z, Relation.ReflTransGen Down c z ∧ ¬(z = 487 ∨ z = 731) ∧ z ≤ nextCore z := by
  rw [guard_on_ray a c odd]
  constructor
  · intro stop
    induction c using Nat.strongRecOn with
    | ind c ih =>
      by_cases atAnchor : c = 487 ∨ c = 731
      · rw [tree,ite_eq_left atAnchor] at stop; contradiction
      · by_cases drop : nextCore c < c
        · rw [tree,ite_eq_right atAnchor,dite_eq_left drop] at stop
          obtain ⟨z,path,hz,hle⟩ := ih _ drop (by
            have hp : T c ≠ 0 := by unfold T; split <;> omega
            have := Nat.not_dvd_divMaxPow (p := 2) (by decide) hp
            unfold nextCore; omega) stop
          exact ⟨z, path.head ⟨atAnchor,rfl,drop⟩,hz,hle⟩
        · exact ⟨c,.refl,atAnchor,by omega⟩
  · rintro ⟨z,path,hz,hle⟩
    have same : tree c = tree z := by
      clear hz hle
      induction path with
      | refl => rfl
      | tail _ edge ih =>
        obtain ⟨anchor,rfl,drop⟩ := edge
        exact ih.trans (by rw [tree,ite_eq_right anchor,dite_eq_left drop])
    rw [same,tree,ite_eq_right hz,dite_eq_right (by omega)]

/-- The inverse exponent ensures that each new odd core stays one modulo three. -/
private def inverseExponent (c : ℕ) := if c % 9 = 1 then 8 else if c % 9 = 4 then 6 else 4
private def inverseCore (c : ℕ) := (2^(inverseExponent c)*c-1)/3

/-- An explicit increasing sequence generated using only residues and integer arithmetic. -/
def tower : ℕ → ℕ
  | 0 => 487
  | j+1 => inverseCore (tower j)

private theorem inverse_data {c : ℕ} (pos : 0 < c) (unit : c % 3 = 1) :
    let b := inverseCore c
    let e := inverseExponent c
    b%2 = 1 ∧ b%3 = 1 ∧ c < b ∧ 0 < e ∧ 3*b+1 = 2^e*c ∧ b < 2^(e-1)*c := by
  simp only [inverseCore,inverseExponent]
  split <;> (try split) <;> norm_num <;> omega

private theorem log_twos (a c : ℕ) (pos : 0 < c) :
    (2^a*c).log2 = a+c.log2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ,show 2^a*2*c = 2*(2^a*c) by ring,Nat.log2_two_mul (by positivity),ih]
    omega

private theorem earlier_miss {f k n : ℕ} (miss : first? k n = none) (le : f ≤ k) :
    first? f n = none := by
  induction f generalizing k n with
  | zero => rfl
  | succ f ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    by_cases one : n = 1
    · simp [first?,one] at miss
    · simp [first?,one] at miss ⊢
      exact ih miss (by omega)

private theorem pad_miss (a k c : ℕ) (pos : 0 < c) (miss : first? k c = none) :
    first? (a+k) (2^a*c) = none := by
  induction a with
  | zero => simpa using miss
  | succ a ih =>
    have hp : 0 < 2^a*c := by positivity
    rw [Nat.succ_add,pow_succ,show 2^a*2*c = 2*(2^a*c) by ring,first?,
      ite_eq_right (by omega),show T (2*(2^a*c)) = 2^a*c by simp [T],ih]
    rfl

private theorem tower_data (j : ℕ) :
    let c := tower j
    j+487 ≤ c ∧ c%2 = 1 ∧ c%3 = 1 ∧ tree c = true ∧ first? (80+j+c.log2) c = none := by
  induction j with
  | zero =>
    refine ⟨by decide,by decide,by decide,?_,by decide +kernel⟩
    rw [tower,tree]; simp
  | succ j ih =>
    let c := tower j
    let b := inverseCore c
    let e := inverseExponent c
    obtain ⟨lower,odd,unit,ok,miss⟩ := ih
    change j+487 ≤ c at lower
    change c%2 = 1 at odd
    change c%3 = 1 at unit
    change tree c = true at ok
    change first? (80+j+c.log2) c = none at miss
    obtain ⟨bo,bu,up,ep,eqn,small⟩ := inverse_data (by omega : 0<c) unit
    change b%2 = 1 at bo
    change b%3 = 1 at bu
    change c < b at up
    change 0 < e at ep
    change 3*b+1 = 2^e*c at eqn
    change b < 2^(e-1)*c at small
    obtain ⟨d,ed⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
    rw [ed,pow_succ] at eqn
    rw [ed,Nat.add_one_sub_one] at small
    have tb : T b = 2^d*c := by
      rw [T,ite_eq_right (by omega),eqn]
      rw [show 2^d*2*c = 2*(2^d*c) by ring]
      omega
    have branch : nextCore b = c := by simp [nextCore,tb,core_eq odd]
    change j+1+487 ≤ b ∧ b%2 = 1 ∧ b%3 = 1 ∧ tree b = true ∧
      first? (80+(j+1)+b.log2) b = none
    refine ⟨by omega,bo,bu,?_,?_⟩
    · rw [tree]
      split
      · rfl
      · simp [branch,up,ok]
    · have logbound : b.log2 ≤ (2^d*c).log2 :=
        (Nat.le_log2 (by omega : 2^d*c ≠ 0)).mpr ((Nat.log2_self_le (by omega)).trans small.le)
      rw [log_twos d c (by omega)] at logbound
      have no : first? ((d+(80+j+c.log2))+1) b = none := by
        rw [first?, ite_eq_right (by omega), tb, pad_miss _ _ _ (by omega) miss]; rfl
      exact earlier_miss no (by omega)

/-- No finite core set or fixed adaptive allowance contains the arithmetic tree.
Every spelling on every dyadic ray of the displayed tower receives the new permission. -/
theorem unbounded_guarded_rays (h j a : ℕ) (room : h ≤ 80+j) :
    let c := tower j
    j+487 ≤ c ∧ c%2 = 1 ∧ c%3 = 1 ∧ timed h (2^a*c) = none ∧
      arithmeticGuard (2^a*c) = true ∧
      ∀ u v, value u = 2^a*c → TaggedStep 8 u v → Guarded h u v := by
  obtain ⟨lower,odd,unit,ok,miss⟩ := tower_data j
  have pos : 0 < tower j := by omega
  have yes := (guard_on_ray a _ odd).trans ok
  have no : timed h (tower j) = none := earlier_miss miss (by omega)
  exact ⟨lower,odd,unit,by rw [timed_dyadic h a _ pos,no]; rfl,yes,
    fun _ _ hu tag => Or.inr ⟨tag,hu.symm ▸ yes⟩⟩


/-- At 32 through 63 use, respectively, two ternary digits, one ternary
then two binary digits, or four binary digits after the shared leading zero. -/
private def smallContext (n : ℕ) : Word :=
  if n < 36 then [ter (Fin.ofNat 3 n),ter (Fin.ofNat 3 (n/3))]
  else if n < 48 then [bin (Fin.ofNat 2 n),bin (Fin.ofNat 2 (n/2)),ter (Fin.ofNat 3 (n/4))]
  else [bin (Fin.ofNat 2 n),bin (Fin.ofNat 2 (n/2)),bin (Fin.ofNat 2 (n/4)),bin (Fin.ofNat 2 (n/8))]

private theorem spellable (n : ℕ) (lo : 32 ≤ n) : ∃ p : Word,
    value (p++[ter 0]) = n ∧ ¬ List.IsSuffix [ter 0,bin 0] p := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < 64
    · have base : ∀ i : Fin 32,
          let p := smallContext (i.val+32)
          value (p++[ter 0]) = i.val+32 ∧ ¬ List.IsSuffix [ter 0,bin 0] p := by decide +kernel
      let i : Fin 32 := ⟨n-32,by omega⟩
      have hi : i.val+32 = n := by dsimp [i]; omega
      exact ⟨_,hi ▸ base i⟩
    · obtain ⟨p,he,safe⟩ := ih (n/2) (by omega) (by omega)
      refine ⟨bin (Fin.ofNat 2 n)::p,?_,?_⟩
      · simp only [List.cons_append,value,he,Fin.val_ofNat]; omega
      · rintro ⟨s,hs⟩
        cases s with
        | nil => cases hs
        | cons e s => exact safe ⟨s,(List.cons.inj hs).2⟩

private theorem tag_uniqueness {k u v} (st : TaggedStep k u v)
    (hu : u.getLast? = some (ter 0)) (hv : v.getLast? = some (bin 1)) : k = 8 := by
  have cv {j x y} (h : TaggedConvert j x y) :
      x ≠ [] ∧ y ≠ [] ∧ (x.getLast? = some (ter 0) → y.getLast? = some (bin 1) → j=8) := by
    induction h with
    | swap i d w =>
      refine ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _,?_⟩
      cases w <;> simp_all
    | leading d => fin_cases d <;> decide
    | outer _ _ ih =>
      exact ⟨List.cons_ne_nil _ _,List.cons_ne_nil _ _,by
        simpa only [List.getLast?_cons_of_ne_nil ih.1, List.getLast?_cons_of_ne_nil ih.2.1]
          using ih.2.2⟩
  cases st with
  | even => cases v <;> simp_all
  | odd w => cases w <;> simp_all
  | convert h => exact (cv h).2.2 hu hv

private theorem actual_edge {n : ℕ} (lo : 32 ≤ n) (unit : n % 3 ≠ 0)
    (outside : ¬Collatz.Wave6.ConeGuard.InCone n) :
    ∃ u v, value u = n ∧ TaggedStep 8 u v ∧ ¬Combined u v := by
  obtain ⟨p,he,safe⟩ := spellable n lo
  have mark : TaggedConvert 8 (p++[ter 0]) (p++[bin 1]) := by
    clear he safe
    induction p with
    | nil => exact .leading 0
    | cons d p ih => exact .outer d ih
  refine ⟨_,_,he,.convert mark,?_⟩
  rintro ((⟨k,st,hk|hd⟩ | ⟨_,hc⟩) | ⟨q,hp,_⟩)
  · exact hk (tag_uniqueness st (by simp) (by simp))
  · exact unit (he ▸ hd)
  · exact outside (he ▸ hc)
  · exact safe ⟨q,List.append_cancel_right (show q++[ter 0,bin 0]++[ter 0] = p++[ter 0] by
      simpa [List.append_assoc] using hp.symm)⟩

private theorem missed_iff (h n : ℕ) (lo : 32 ≤ n) :
    (∃ u v, value u = n ∧ TaggedStep 8 u v ∧ ¬Guarded h u v) ↔
    n%3 ≠ 0 ∧ ¬Collatz.Wave6.ConeGuard.InCone n ∧
      timed h n = none ∧ arithmeticGuard n = false := by
  constructor
  · rintro ⟨u,v,hu,tag,no⟩
    subst n
    refine ⟨fun m => no (Or.inl (Or.inl (Or.inl (Or.inl ⟨8,tag,Or.inr m⟩)))),
      fun cone => no (Or.inl (Or.inl (Or.inl (Or.inr ⟨tag,cone⟩)))),?_,?_⟩
    · cases hm : timed h (value u) with
      | none => rfl
      | some t => exact (no (Or.inl (Or.inr ⟨tag,by simp [hm]⟩))).elim
    · cases hg : arithmeticGuard (value u) with
      | false => rfl
      | true => exact (no (Or.inr ⟨tag,hg⟩)).elim
  · rintro ⟨unit,cone,miss,reject⟩
    obtain ⟨u,v,hu,tag,outside⟩ := actual_edge lo unit cone
    refine ⟨u,v,hu,tag,?_⟩
    rintro ((old | ⟨_,hit⟩) | ⟨_,ok⟩)
    · exact outside old
    · simp [hu,miss] at hit
    · simp [hu,reject] at ok

/-- Exact classification for the entire union. A residual core has a blocked
spelling at *each* exponent above the small-numeral cutoff. -/
theorem blocked_firing_iff (h a c : ℕ) (odd : c%2 = 1) (lo : 32 ≤ 2^a*c) :
    (∃ u v, value u = 2^a*c ∧ TaggedStep 8 u v ∧ ¬Guarded h u v) ↔
    c%3 ≠ 0 ∧ ¬Collatz.Wave6.ConeGuard.InCone c ∧ timed h c = none ∧ tree c = false := by
  have mod3 (k : ℕ) : (2^k*c)%3 ≠ 0 ↔ c%3 ≠ 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,show 2^k*2*c = 2*(2^k*c) by ring,← ih]; omega
  have cone : Collatz.Wave6.ConeGuard.InCone (2^a*c) ↔ Collatz.Wave6.ConeGuard.InCone c := by
    constructor
    · rintro ⟨b,k,z,he,hz,cert⟩
      have same := congrArg (fun n : ℕ => n.divMaxPow 2) he
      simp only [Nat.divMaxPow_base_pow_mul (by decide : 2≠0),core_eq odd,core_eq hz] at same
      exact ⟨0,k,c,by simp,odd,same ▸ cert⟩
    · rintro ⟨b,k,z,he,hz,cert⟩
      exact ⟨a+b,k,z,by rw [he,pow_add,Nat.mul_assoc],hz,cert⟩
  rw [missed_iff h _ lo,mod3,cone,guard_on_ray a c odd,timed_dyadic h a c (by omega)]
  simp

/-- At the Wave 7C allowance 80 every positive value below 32 is already captured,
so the classification applies from exponent zero on *every* odd-core ray. -/
theorem blocked_firing_80_iff (a c : ℕ) (odd : c%2 = 1) :
    (∃ u v, value u = 2^a*c ∧ TaggedStep 8 u v ∧ ¬Guarded 80 u v) ↔
    c%3 ≠ 0 ∧ ¬Collatz.Wave6.ConeGuard.InCone c ∧ timed 80 c = none ∧ tree c = false := by
  by_cases lo : 32 ≤ 2^a*c
  · exact blocked_firing_iff 80 a c odd lo
  have small : ∀ i : Fin 32, i.val ≠ 0 → (timed 80 i.val).isSome = true := by decide +kernel
  have powerPos : 1 ≤ (2:ℕ)^a := Nat.one_le_pow _ _ (by decide)
  have hc : c < 32 := by nlinarith
  have hit := small ⟨c,hc⟩ (show c ≠ 0 by omega)
  change (timed 80 c).isSome = true at hit
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp hit
  have allHit : (timed 80 (2^a*c)).isSome = true := by
    rw [timed_dyadic 80 a c (by omega),ht]; rfl
  constructor
  · rintro ⟨u,v,hu,tag,miss⟩
    exact (miss (Or.inl (Or.inr ⟨tag, hu.symm ▸ allHit⟩))).elim
  · rintro ⟨_,_,miss,_⟩
    simp [ht] at miss

/-- The very next odd unit after 487 is an explicit residual ray at allowance 80. -/
theorem residual_491 (a : ℕ) :
    ∃ u v, value u = 2^a*491 ∧ TaggedStep 8 u v ∧ ¬Guarded 80 u v := by
  apply (blocked_firing_80_iff a 491 (by decide)).mpr
  refine ⟨by decide,?_,by decide +kernel,?_⟩
  · rintro ⟨b,k,z,he,hz,cert⟩
    have same := congrArg (fun n : ℕ => n.divMaxPow 2) he
    simp only [Nat.divMaxPow_base_pow_mul (by decide : 2≠0),core_eq hz] at same
    have ez : z=491 := same.symm.trans (core_eq (by decide : 491%2=1))
    subst z
    cases k with
    | zero => norm_num at cert
    | succ k => rw [pow_succ] at cert; omega
  · rw [tree]; decide +kernel

private theorem tower_next (j : ℕ) : nextCore (tower (j+1)) = tower j := by
  obtain ⟨lo,odd,unit,_⟩ := tower_data j
  obtain ⟨bo,_,_,ep,eqn,_⟩ := inverse_data (by omega : 0 < tower j) unit
  obtain ⟨d,ed⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
  rw [ed,pow_succ] at eqn
  have tb : T (inverseCore (tower j)) = 2^d*tower j := by
    rw [T,ite_eq_right (by omega),eqn]
    rw [show 2^d*2*tower j = 2*(2^d*tower j) by ring]
    omega
  simp [nextCore,tower,tb,core_eq odd]

/-- Every displayed ray contains a concrete firing outside *all* old permissions,
even when the old allowance is chosen before the core. -/
theorem fresh_tower_firings (h j a : ℕ) (room : h ≤ 80+j) :
    ∃ u v, value u = 2^a*tower j ∧ TaggedStep 8 u v ∧
      Guarded h u v ∧ ¬ Extended h u v := by
  obtain ⟨lower,odd,unit,miss,_,allWords⟩ := unbounded_guarded_rays h j a room
  have powerPos : 1 ≤ (2:ℕ)^a := Nat.one_le_pow _ _ (by decide)
  have lo : 32 ≤ 2^a*tower j := by nlinarith
  have primeToThree (k : ℕ) : (2^k*tower j)%3 ≠ 0 := by
    induction k with
    | zero => simpa using (show tower j % 3 ≠ 0 by omega)
    | succ k ih => rw [pow_succ,show 2^k*2*tower j = 2*(2^k*tower j) by ring]; omega
  have notOne : nextCore (tower j) ≠ 1 := by
    cases j with
    | zero => decide +kernel
    | succ j => rw [tower_next]; have := (tower_data j).1; omega
  have outside : ¬ Collatz.Wave6.ConeGuard.InCone (2^a*tower j) := by
    rintro ⟨b,k,z,he,hz,cert⟩
    have same := congrArg (fun n : ℕ => n.divMaxPow 2) he
    simp only [Nat.divMaxPow_base_pow_mul (by decide : 2 ≠ 0),core_eq odd,core_eq hz] at same
    subst z
    have t : T (tower j) = 2^k := by rw [T,ite_eq_right (by omega),cert]; omega
    exact notOne (by simp [nextCore,t])
  obtain ⟨u,v,hu,tag,old⟩ := actual_edge lo (primeToThree a) outside
  refine ⟨u,v,hu,tag,allWords _ _ hu tag,?_⟩
  rintro (st | ⟨_,captured⟩)
  · exact old st
  · simp [hu,miss] at captured


section
local notation "F" => bin 0
local notation "I" => bin 1
local notation "Z" => ter 0
local notation "U" => ter 1
local notation "D" => ter 2

/-- Actual marked return through ten unmarked rewrites. Both endpoints are odd
and one modulo four; the first two shortcuts already descend from 25 to 19. -/
theorem increasing_marked_return :
    ∃ u v x y, TaggedStep 8 u v ∧ Relation.ReflTransGen (Except 8) v x ∧
      TaggedStep 8 x y ∧ value u = 25 ∧ value x = 29 ∧ trajectory 2 (value u) = 19 := by
  refine ⟨[I,F,F,Z],[I,F,F,I],[I,F,I,Z],[I,F,I,I],
    .convert (.outer _ (.outer _ (.outer _ (.leading 0)))),?_,
    .convert (.outer _ (.outer _ (.outer _ (.leading 0)))),rfl,rfl,rfl⟩
  apply Relation.ReflTransGen.head (show Except 8 [I,F,F,I] [D,F,F,I] from
    ⟨1,by decide,.odd _⟩)
  apply Relation.ReflTransGen.head (show Except 8 [D,F,F,I] [F,U,F,I] from
    ⟨4,by decide,.convert (.swap 0 2 [F,I])⟩)
  apply Relation.ReflTransGen.head (show Except 8 [F,U,F,I] [U,F,I] from
    ⟨0,by decide,.even _⟩)
  apply Relation.ReflTransGen.head (show Except 8 [U,F,I] [I,Z,I] from
    ⟨3,by decide,.convert (.swap 0 1 [I])⟩)
  apply Relation.ReflTransGen.head (show Except 8 [I,Z,I] [D,Z,I] from
    ⟨1,by decide,.odd _⟩)
  apply Relation.ReflTransGen.head (show Except 8 [D,Z,I] [D,I,U] from
    ⟨5,by decide,.convert (.outer _ (.swap 1 0 []))⟩)
  apply Relation.ReflTransGen.head (show Except 8 [D,I,U] [I,D,U] from
    ⟨7,by decide,.convert (.swap 1 2 [U])⟩)
  apply Relation.ReflTransGen.head (show Except 8 [I,D,U] [I,D,F,F] from
    ⟨9,by decide,.convert (.outer _ (.outer _ (.leading 1)))⟩)
  apply Relation.ReflTransGen.head (show Except 8 [I,D,F,F] [I,F,U,F] from
    ⟨4,by decide,.convert (.outer _ (.swap 0 2 [F]))⟩)
  apply Relation.ReflTransGen.head (show Except 8 [I,F,U,F] [I,F,I,Z] from
    ⟨3,by decide,.convert (.outer _ (.outer _ (.swap 0 1 [])))⟩)
  exact .refl
end

end Collatz.Wave8.Guards

-- END GUARDS

-- BEGIN GRAMMAR
namespace Collatz.Wave8.Grammar

open Collatz.Wave1.AdelicSpectral
open Collatz.Wave5.TileHeight
open Collatz.Wave6.TileSpacing
open Collatz.Wave6.Eight (sourceKey)
open Collatz.Wave7.BlockSpread


/-- The sorted 27-bit sources. Each row is replayed through the original grammar below;
completeness follows from the verified alphabet cardinality and the parity bijection. -/
private def row00 : List ℕ :=
  [17208, 25816, 54488, 255288, 288600, 291912, 381816, 432904,
   572728, 623480, 656088, 831304, 956280, 984136, 1018232, 1077112,
   1107160, 1229624, 1303416, 1339768, 1409912, 1432520, 1507272, 1660744,
   1671000, 1726424, 1844440, 1879880, 1955128, 1958712, 2004856, 2059608]
private def row01 : List ℕ :=
  [2068344, 2114872, 2232184, 2326904, 2458488, 2589640, 2775608, 2854776,
   2876280, 2925272, 2932696, 2971608, 3003704, 3007288, 3102520, 3153672,
   3258168, 3280760, 3300920, 3315576, 3408840, 3582408, 3687736, 3695832,
   3751896, 3790712, 3855224, 3872568, 3903352, 3937496, 3941640, 4004936]
private def row02 : List ℕ :=
  [4030216, 4030296, 4052952, 4146040, 4314424, 4332248, 4374344, 4387912,
   4539704, 4547384, 4591480, 4617432, 4625720, 4653784, 4723928, 4790232,
   4821368, 4902776, 4921144, 4973368, 5166968, 5194616, 5226312, 5249992,
   5428088, 5543752, 5546808, 5604216, 5627848, 5640920, 5743416, 5772504]
private def row03 : List ℕ :=
  [5782840, 5809976, 6030168, 6079432, 6190296, 6203960, 6298568, 6349688,
   6641624, 6660920, 6743352, 6842744, 6887224, 6926152, 7016824, 7049080,
   7085896, 7161144, 7169240, 7180664, 7354168, 7460056, 7509880, 7563224,
   7579448, 7594872, 7635512, 7673720, 7746632, 7791928, 7974728, 8065400]
private def row04 : List ℕ :=
  [8135384, 8142136, 8271944, 8296312, 8406328, 8508632, 8658760, 8674264,
   8676216, 8722296, 8742104, 8750936, 8755768, 8785784, 8880504, 8918232,
   9045256, 9136088, 9285448, 9344888, 9465720, 9510728, 9524536, 9572216,
   9596744, 9656120, 9663704, 9728376, 9962440, 9967416, 9988056, 10033016]
private def row05 : List ℕ :=
  [10059608, 10115032, 10156760, 10200888, 10201464, 10256952, 10299960, 10330840,
   10343736, 10344312, 10494680, 10525240, 10620792, 10632968, 10645880, 10753864,
   10871672, 10908888, 11015992, 11038584, 11100984, 11174984, 11264824, 11264888,
   11344840, 11379416, 11420472, 11486072, 11683128, 11687896, 11714376, 11890552]
private def row06 : List ℕ :=
  [11971016, 11990232, 12034872, 12076344, 12132168, 12194520, 12308344, 12326712,
   12393416, 12412728, 12490616, 12534648, 12583480, 12606536, 12609496, 12762952,
   12838200, 12997496, 13014328, 13042392, 13083448, 13113160, 13146680, 13178680,
   13209976, 13320760, 13356920, 13377352, 13515480, 13704136, 13766520, 13816696]
private def row07 : List ℕ :=
  [13854680, 13886776, 13959896, 14015432, 14090184, 14171448, 14185688, 14227320,
   14356856, 14495560, 14511992, 14575448, 14578904, 14642520, 14738296, 14800088,
   14899976, 14936024, 15013752, 15049528, 15172552, 15197496, 15227976, 15270984,
   15305080, 15314760, 15358520, 15405432, 15496264, 15515608, 15516472, 15549752]
private def row08 : List ℕ :=
  [15680376, 15757176, 15848664, 15883832, 16019832, 16062328, 16181624, 16311512,
   16523992, 16524552, 16604472, 16613208, 16654152, 16693048, 16838520, 16897336,
   17007480, 17047368, 17122616, 17130712, 17131480, 17524696, 17531848, 17554504,
   17670872, 17749880, 17809224, 17818424, 17934168, 17985352, 18052312, 18117704]
private def row09 : List ℕ :=
  [18129720, 18291784, 18356024, 18462520, 18551160, 18589496, 18619096, 18645560,
   18719448, 18798456, 18857800, 18914248, 18973560, 18994392, 19033976, 19071352,
   19142472, 19178296, 19208056, 19234568, 19257304, 19333848, 19427192, 19495640,
   19579736, 19625176, 19638840, 19648376, 19732280, 19733448, 19763576, 19914696]
private def row10 : List ℕ :=
  [20076504, 20162360, 20168520, 20218424, 20317016, 20321496, 20329544, 20407608,
   20418424, 20489016, 20520776, 20696952, 20725048, 20854856, 20998104, 21014328,
   21083960, 21226808, 21257176, 21340984, 21408312, 21535288, 21575496, 21856008,
   21865176, 21868360, 22093640, 22107448, 22239032, 22287576, 22385368, 22404040]
private def row11 : List ℕ :=
  [22570968, 22603064, 22784376, 22900600, 23037784, 23077592, 23108152, 23167352,
   23228792, 23273416, 23287608, 23561160, 23616584, 23635768, 23683896, 23825752,
   23842680, 23880568, 23904216, 23914328, 23960120, 24029752, 24080760, 24182536,
   24272440, 24277368, 24473464, 24598328, 24609864, 24732472, 24855352, 24880952]
private def row12 : List ℕ :=
  [24909624, 24919816, 25089912, 25169784, 25189448, 25194872, 25265016, 25378632,
   25511224, 25580408, 25696072, 25859960, 25962296, 25994184, 26043192, 26098392,
   26106312, 26138488, 26155992, 26197832, 26287048, 26379336, 26481368, 26506312,
   26518328, 26526072, 26542808, 26581560, 26624824, 26699576, 26709880, 26804056]
private def row13 : List ℕ :=
  [27078472, 27083640, 27120504, 27135864, 27194584, 27394776, 27482888, 27574088,
   27591384, 27780408, 27787832, 27826744, 27894584, 28013784, 28079176, 28377032,
   28508888, 28546936, 28550968, 28579032, 28607032, 28697464, 28792632, 28894424,
   28908088, 28929368, 28931144, 29000776, 29049720, 29187384, 29243464, 29246264]
private def row14 : List ℕ :=
  [29284216, 29437768, 29459320, 29472568, 29508920, 29579064, 29645368, 29645784,
   29840088, 29954424, 30114760, 30140376, 30237496, 30244616, 30397656, 30401336,
   30434520, 30482248, 30490584, 30496056, 30517080, 30568824, 30611320, 30627640,
   30811400, 30900056, 30904184, 30959576, 31023928, 31045432, 31385976, 31449912]
private def row15 : List ℕ :=
  [31496760, 31497160, 31552584, 31617400, 31817480, 31840216, 31885768, 32011480,
   32024376, 32042872, 32072504, 32151416, 32211832, 32315192, 32363736, 32418360,
   32506232, 32577400, 32751432, 32758856, 32760632, 32773336, 32797768, 32862072,
   32990520, 33071928, 33268440, 33363768, 33380312, 33427320, 33529400, 33578056]
private def row16 : List ℕ :=
  [33583480, 33597240, 33773368, 33856456, 33879112, 33882840, 33969016, 33991224,
   34007416, 34050424, 34158408, 34258776, 34275704, 34479944, 34518840, 34616392,
   34699992, 34784088, 34833272, 34843192, 34931416, 34957272, 34970168, 35011896,
   35185976, 35218232, 35245944, 35341176, 35349816, 35467080, 35525848, 35764024]
private def row17 : List ℕ :=
  [35820248, 35856328, 35871496, 36234552, 36333944, 36345720, 36408664, 36463480,
   36467784, 36543032, 36663672, 36845368, 36859768, 36897144, 36897496, 36954936,
   37071224, 37086072, 37212024, 37283032, 37321432, 37364440, 37389384, 37464632,
   37589720, 37634872, 37712248, 37741368, 37897528, 37961544, 37984120, 38003576]
private def row18 : List ℕ :=
  [38147288, 38370616, 38500424, 38577096, 38655192, 38709816, 38738904, 38789944,
   38815032, 38868856, 38962248, 39022968, 39040824, 39108984, 39118680, 39207736,
   39386888, 39434040, 39535480, 39647960, 39703416, 39777496, 39791160, 39814216,
   39874936, 39885768, 39941192, 39977688, 39982920, 40059704, 40157000, 40206088]
private def row19 : List ℕ :=
  [40211160, 40228824, 40238936, 40320840, 40370744, 40374136, 40385240, 40400088,
   40477496, 40518520, 40555384, 40687480, 40703800, 40751992, 41026264, 41098200,
   41166648, 41205576, 41317592, 41379128, 41514056, 41526072, 41740120, 41935672,
   41985848, 41986616, 42008408, 42020680, 42287992, 42336984, 42379832, 42396024]
private def row20 : List ℕ :=
  [42423000, 42435656, 42526008, 42653560, 42681144, 42723288, 42849496, 42868552,
   42907448, 42995576, 43017432, 43063160, 43073496, 43188952, 43221880, 43225976,
   43341640, 43345880, 43377528, 43389304, 43474232, 43503480, 43574584, 43680840,
   43781080, 43786056, 43832536, 43869400, 43926328, 43968888, 44066008, 44066648]
private def row21 : List ℕ :=
  [44112440, 44122072, 44188984, 44263384, 44350776, 44401608, 44468680, 44480312,
   44625784, 44629848, 44762184, 44794744, 44803928, 44852088, 44909432, 44931640,
   45007672, 45052280, 45128456, 45158776, 45176632, 45248376, 45285752, 45341768,
   45432792, 45602008, 45710040, 45815672, 45853240, 45963224, 46112312, 46165880]
private def row22 : List ℕ :=
  [46350152, 46428536, 46439368, 46535896, 46539992, 46691544, 46703320, 46720312,
   46815192, 46841688, 46858616, 46957640, 47011800, 47043448, 47127512, 47142712,
   47203128, 47240504, 47282904, 47350856, 47367000, 47426104, 47497032, 47596344,
   47697784, 47710584, 47760328, 47780216, 47817528, 47932728, 48092024, 48108760]
private def row23 : List ℕ :=
  [48166104, 48223448, 48366296, 48437112, 48445256, 48472792, 48545608, 48587576,
   48599768, 48680824, 48759352, 48866104, 48945016, 49083464, 49160008, 49321800,
   49405896, 49485784, 49513336, 49560536, 49637336, 49742552, 49902664, 50128728,
   50143176, 50172632, 50332024, 50357464, 50450296, 50586488, 50642904, 50695512]
private def row24 : List ℕ :=
  [50824264, 50953528, 51011128, 51024600, 51069752, 51083336, 51111896, 51336504,
   51384184, 51397944, 51406040, 51438456, 51462104, 51538296, 51539832, 51577208,
   51605880, 51635064, 51691336, 51701592, 52011832, 52049720, 52139896, 52211528,
   52249912, 52357496, 52397128, 52446520, 52642616, 52658552, 52790136, 52827352]
private def row25 : List ℕ :=
  [52863944, 52868920, 52903752, 52957048, 53014392, 53018456, 53071736, 53138296,
   53139320, 53183352, 53298040, 53303256, 53338936, 53364024, 53395832, 53434168,
   53646040, 53651912, 53681112, 53730376, 53740488, 53749560, 53900504, 54122360,
   54186872, 54235000, 54351832, 54500920, 54591320, 54695224, 54752472, 54852312]
private def row26 : List ℕ :=
  [54870904, 54879032, 54891224, 54919896, 54949080, 54995512, 55247224, 55252792,
   55289656, 55305016, 55345720, 55443288, 55497592, 55671512, 55722872, 55755608,
   55808888, 55814712, 55891832, 55924552, 55972568, 55982152, 56104152, 56168824,
   56307528, 56368968, 56452312, 56497368, 56612056, 56630216, 56695352, 56709848]
private def row27 : List ℕ :=
  [56825720, 56846296, 56866616, 57218872, 57220936, 57417544, 57500888, 57628472,
   57675640, 57698264, 57711368, 57741688, 57894872, 57926520, 58015704, 58016312,
   58064728, 58123576, 58184920, 58235448, 58335048, 58344312, 58398584, 58513272,
   58561240, 58593656, 58720632, 58737976, 58748792, 58755528, 58811608, 58975096]
private def row28 : List ℕ :=
  [59011448, 59036888, 59073336, 59122904, 59271000, 59309912, 59398104, 59471944,
   59555128, 59589496, 59600760, 59666248, 59676536, 59786552, 59797368, 59812408,
   59966536, 60060024, 60090200, 60212024, 60293496, 60316744, 60343240, 60358408,
   60380984, 60391256, 60446680, 60528504, 60675384, 60707704, 60726216, 60785736]
private def row29 : List ℕ :=
  [60952440, 61031224, 61055704, 61128536, 61215096, 61240536, 61345656, 61460344,
   61526904, 61596472, 61658328, 61666376, 61752632, 61757400, 61907672, 62034648,
   62068696, 62138168, 62143448, 62176568, 62219576, 62289112, 62325464, 62444856,
   62460280, 62610184, 62866296, 62903512, 62979928, 62987336, 63002424, 63033208]
private def row30 : List ℕ :=
  [63094600, 63117176, 63206472, 63225816, 63259512, 63374040, 63415096, 63510328,
   63541624, 63594040, 63607512, 63709000, 63885176, 64021368, 64021720, 64084936,
   64121208, 64186328, 64197496, 64503096, 64526152, 64529112, 64610248, 64632632,
   64757576, 64783432, 64832824, 64840920, 65012568, 65028920, 65066296, 65069944]
private def row31 : List ℕ :=
  [65083960, 65234904, 65240376, 65255224, 65381176, 65585112, 65646408, 65737080,
   65774296, 65790776, 65881400, 65953336, 66088824, 66099976, 66130296, 66172728,
   66180312, 66234824, 66351480, 66380664, 66393976, 66453336, 66506616, 66573528,
   66723656, 66732920, 66787192, 66819960, 66855640, 66901880, 66944776, 66967512]
private def row32 : List ℕ :=
  [67137400, 67147592, 67190600, 67192120, 67278136, 67335384, 67400056, 67415880,
   67435224, 67511512, 67578424, 67704632, 67751800, 67862904, 67872568, 67928632,
   67967960, 68026200, 68044088, 68080504, 68201016, 68305784, 68383960, 68474744,
   68543288, 68565064, 68636216, 68682104, 68687672, 68724536, 68921144, 68944840]
private def row33 : List ℕ :=
  [68977208, 69051096, 69118520, 69326712, 69444312, 69474120, 69603704, 69615368,
   69665496, 69694680, 69803848, 70037320, 70046936, 70054984, 70065096, 70211400,
   70281176, 70287928, 70457144, 70457304, 70545784, 70565176, 70599224, 70615928,
   70714072, 70818360, 70852424, 70924360, 71028600, 71164728, 71176568, 71176920]
private def row34 : List ℕ :=
  [71326680, 71329752, 71391032, 71394520, 71395128, 71421816, 71546680, 71558456,
   71566280, 71590776, 71614424, 71619800, 71670328, 71672632, 71834568, 71866936,
   71948152, 71982648, 71996120, 72060792, 72138040, 72163144, 72183672, 72249160,
   72322936, 72409976, 72509816, 72549448, 72640472, 72794936, 72899656, 72917720]
private def row35 : List ℕ :=
  [72963896, 73015112, 73021240, 73078584, 73172040, 73193336, 73221432, 73232248,
   73290616, 73327928, 73417528, 73454904, 73607240, 73786232, 73859800, 73892808,
   73929944, 73948232, 74047448, 74089544, 74335032, 74340312, 74340920, 74415672,
   74456008, 74490584, 74492472, 74542968, 74597688, 74630088, 74895224, 74904792]
private def row36 : List ℕ :=
  [75027768, 75193096, 75212600, 75258952, 75498040, 75506952, 75536200, 75570248,
   75595608, 75649912, 75723992, 75789384, 75823832, 75866936, 75879736, 75949368,
   75967032, 76261176, 76317240, 76414808, 76430296, 76468088, 76470136, 76529480,
   76604632, 76641352, 76667848, 76694392, 76837960, 76849976, 76863352, 76953672]
private def row37 : List ℕ :=
  [77100248, 77109064, 77193160, 77502328, 77552392, 77595480, 77682488, 77764472,
   77850584, 78158392, 78168024, 78192456, 78298952, 78425928, 78501176, 78536248,
   78619448, 78669784, 78745976, 78755640, 78778232, 78963576, 78963928, 78987832,
   79096184, 79206968, 79311944, 79386696, 79463496, 79527688, 79550424, 79553336]
private def row38 : List ℕ :=
  [79565176, 79568712, 79607608, 79707448, 79708984, 79746360, 79753080, 79775032,
   79804216, 79922040, 79954888, 79998792, 80008408, 80046040, 80235272, 80242520,
   80315256, 80336760, 80445816, 80449400, 80469064, 80521672, 80526648, 80572280,
   80576264, 80692088, 80827704, 80850760, 80920392, 80938056, 80959288, 81126200]
private def row39 : List ℕ :=
  [81183544, 81240888, 81288264, 81307448, 81352504, 81467192, 81527752, 81564984,
   81679224, 81701432, 81760120, 81766776, 81886984, 81909624, 81909720, 81948536,
   81949048, 81985912, 82059992, 82198280, 82277592, 82356024, 82404152, 82410200,
   82494296, 82553400, 82750008, 82844616, 82870840, 82879192, 83040056, 83129416]
private def row40 : List ℕ :=
  [83236056, 83416376, 83472200, 83507272, 83562872, 83581704, 83629272, 83666744,
   83759832, 83892024, 83909592, 83915128, 83958856, 83978040, 84006104, 84173688,
   84177992, 84219768, 84253240, 84337976, 84417480, 84678472, 84717384, 84746056,
   84856696, 84993240, 85080792, 85223384, 85263064, 85269448, 85295992, 85299928]
private def row41 : List ℕ :=
  [85301816, 85497672, 85581768, 85798728, 85844792, 85890936, 85910840, 85984088,
   86014728, 86095672, 86369144, 86513464, 86532984, 86536008, 86612536, 86630360,
   86672456, 86740856, 86762808, 86828888, 86876888, 86889784, 86917944, 86923832,
   86998584, 87097096, 87125880, 87144248, 87180600, 87201656, 87229144, 87417720]
private def row42 : List ℕ :=
  [87487704, 87524424, 87721032, 87758648, 87769912, 87841864, 87890888, 87916296,
   87939032, 87966520, 88080952, 88084344, 88089864, 88178520, 88229176, 88232824,
   88315768, 88387400, 88462648, 88477560, 88610008, 88834424, 88854392, 88876856,
   89041464, 89072648, 89080696, 89097160, 89121592, 89136072, 89309000, 89384248]
private def row43 : List ℕ :=
  [89499480, 89514808, 89629496, 89683160, 89696056, 89718616, 89847000, 89916360,
   89998200, 90090040, 90135304, 90206584, 90217416, 90272840, 90298232, 90433496,
   90440248, 90586888, 90629432, 90731736, 90881864, 90954696, 91035448, 91202360,
   91328888, 91428664, 91546840, 91583560, 91679096, 91710776, 91733832, 91822648]
private def row44 : List ℕ :=
  [91860808, 91894856, 91951480, 91969608, 92054328, 92148440, 92151624, 92182392,
   92190520, 92290360, 92335992, 92366648, 92394712, 92454872, 92504952, 92510072,
   92562296, 92628952, 92727672, 92792792, 92806088, 92823096, 92868984, 93051976,
   93200200, 93239096, 93312216, 93433672, 93458296, 93520600, 93525880, 93553528]
private def row45 : List ℕ :=
  [93677528, 93709176, 93906232, 93919096, 94012488, 94038392, 94257976, 94295928,
   94299448, 94349688, 94355272, 94400888, 94469896, 94471032, 94492632, 94520632,
   94531448, 94549816, 94568824, 94642904, 94675768, 94695288, 94757752, 94838728,
   94852104, 94902072, 94993112, 95061064, 95077208, 95136312, 95265496, 95306552]
private def row46 : List ℕ :=
  [95312440, 95372152, 95383928, 95391064, 95411272, 95420792, 95569208, 95580024,
   95600456, 95617400, 95818968, 95876312, 95915896, 95920952, 96032056, 96041688,
   96181816, 96183000, 96184888, 96249656, 96279496, 96469560, 96474936, 96478472,
   96567128, 96681800, 96793672, 96851256, 96867544, 97023192, 97153400, 97243000]
private def row47 : List ℕ :=
  [97261384, 97352408, 97436504, 97459160, 97495608, 97663704, 97714904, 97772856,
   97785048, 97794120, 97852360, 97882840, 97903480, 98071768, 98091384, 98160504,
   98196440, 98242936, 98423672, 98597640, 98686168, 98697944, 98714936, 98734808,
   98785080, 98822104, 98877256, 98899832, 98902584, 98931416, 99115896, 99195448]
private def row48 : List ℕ :=
  [99197752, 99248504, 99270472, 99345720, 99411800, 99491656, 99590968, 99680008,
   99717496, 99759928, 99774840, 99844984, 99968984, 100067704, 100107336, 100119384,
   100229944, 100283464, 100352824, 100460376, 100467416, 100492088, 100540232, 100579128,
   100667256, 100678968, 100724600, 100893560, 100917208, 101003080, 101017560, 101152840]
private def row49 : List ℕ :=
  [101155912, 101217496, 101285432, 101357432, 101401400, 101405400, 101440584, 101459768,
   101556952, 101715832, 101737688, 101771096, 101793752, 101822280, 101871480, 101908856,
   101955384, 102039304, 102082392, 102301528, 102429912, 102466632, 102519672, 102562520,
   102581112, 102633336, 102684536, 102705720, 102712120, 102738296, 102743880, 102859640]
private def row50 : List ℕ :=
  [102920056, 102957432, 103023160, 103031512, 103064376, 103088856, 103153496, 103159000,
   103350104, 103381720, 103433080, 103465816, 103524920, 103534456, 103602040, 103629688,
   103685960, 103819064, 103873608, 104163288, 104166472, 104207576, 104304504, 104316744,
   104405560, 104422152, 104547192, 104637240, 104683480, 104863544, 104901176, 105222872]
private def row51 : List ℕ :=
  [105375704, 105421768, 105451896, 105649992, 105824088, 105833688, 105878392, 105895128,
   105898840, 106052312, 106065784, 106108792, 106173656, 106240968, 106256456, 106271448,
   106303864, 106500472, 106621304, 106747096, 106764856, 106915128, 106943704, 106947384,
   106981208, 107132728, 107157368, 107265336, 107278200, 107421640, 107435016, 107676744]
private def row52 : List ℕ :=
  [107734328, 107800408, 107861208, 107922232, 107973976, 107994184, 108003704, 108007288,
   108068616, 108074872, 108091192, 108163448, 108484408, 108495944, 108614968, 108618552,
   108741432, 108764728, 108765912, 108779480, 108861240, 108975992, 109052280, 109055864,
   109151096, 109192408, 109306744, 109376584, 109617880, 109641560, 109736312, 109746040]
private def row53 : List ℕ :=
  [109848376, 109872200, 109921144, 109929272, 109935320, 109935928, 110019416, 110068680,
   110078520, 110117688, 110118200, 110155064, 110363000, 110471000, 110501640, 110588280,
   110595960, 110613768, 110674296, 110690136, 110860152, 110969720, 111021944, 111317720,
   111477464, 111485496, 111595384, 111732024, 111735880, 111791992, 111831416, 111858552]
private def row54 : List ℕ :=
  [111886152, 112084280, 112138200, 112236360, 112320456, 112342840, 112366296, 112465112,
   112620760, 112663512, 112705352, 112709496, 112791928, 112794168, 112884488, 112935800,
   113025848, 113050328, 113209720, 113235160, 113402744, 113448824, 113465144, 113585992,
   113628024, 113677016, 113735752, 113840504, 113902296, 113988312, 114190712, 114283736]
private def row55 : List ℕ :=
  [114354008, 114454904, 114497400, 114538296, 114622216, 114702136, 114906952, 114910008,
   115049544, 115089224, 115126088, 115145432, 115172568, 115288632, 115295032, 115566552,
   115573112, 115586872, 115704696, 115736408, 115810248, 116015992, 116037496, 116105944,
   116184952, 116249464, 116249816, 116253496, 116362584, 116392312, 116393224, 116401976]
private def row56 : List ℕ :=
  [116456520, 116463480, 116523736, 116646712, 116655048, 116703048, 116716760, 116784984,
   116942040, 116998104, 117003576, 117023544, 117036920, 117055304, 117064568, 117149560,
   117151608, 117154520, 117233528, 117249848, 117310008, 117313400, 117469048, 117484088,
   117504728, 117647928, 117731704, 117765192, 117768920, 118004680, 118083448, 118095704]
private def row57 : List ℕ :=
  [118118360, 118124920, 118151032, 118167352, 118375288, 118375736, 118407000, 118461304,
   118481752, 118532664, 118886776, 118887128, 119018712, 119062904, 119132024, 119227256,
   119325640, 119330008, 119347768, 119498040, 119544776, 119563480, 119564120, 119619544,
   119662552, 119706328, 119848248, 119887832, 119935352, 120120632, 120220024, 120259656]
private def row58 : List ℕ :=
  [120363784, 120378584, 120505144, 120668728, 120674104, 120731448, 120896824, 121038136,
   121045720, 121098104, 121246072, 121345912, 121438936, 121565048, 121598328, 121627448,
   121689304, 121721864, 121722680, 121775320, 121878328, 121923416, 121946072, 121974600,
   122200792, 122207544, 122281032, 122314296, 122376920, 122455112, 122509272, 122518840]
private def row59 : List ℕ :=
  [122541272, 122570040, 122591096, 122618952, 122640184, 122653048, 122700600, 122737976,
   122741624, 122754936, 122864440, 122926904, 122945912, 123051576, 123084552, 123171192,
   123249368, 123305816, 123346760, 123503688, 123524984, 123534040, 123553080, 123589944,
   123677240, 123749176, 123786552, 123867000, 124085048, 124125016, 124178296, 124306264]
private def row60 : List ℕ :=
  [124318792, 124404600, 124469064, 124511096, 124560088, 124573560, 124638072, 124721112,
   124819272, 124824120, 124903368, 124912344, 125091656, 125217224, 125226872, 125246424,
   125322552, 125412152, 125639752, 125772344, 125780856, 125867848, 125872696, 125967064,
   126009160, 126055640, 126072632, 126210936, 126259928, 126260536, 126329656, 126393288]
private def row61 : List ℕ :=
  [126412088, 126456184, 126485208, 126537592, 126539640, 126592824, 126648888, 126773624,
   126795608, 127062904, 127132536, 127178568, 127262664, 127275384, 127285048, 127285320,
   127389560, 127417656, 127489864, 127541064, 127664984, 127709000, 127718616, 127825112,
   127886648, 127943992, 127952088, 127952728, 128008152, 128014136, 128022600, 128156024]
private def row62 : List ℕ :=
  [128236856, 128287608, 128524104, 128560968, 128648264, 128651640, 128757576, 128836408,
   128893752, 128909064, 128976136, 129001432, 129018424, 129062712, 129094872, 129237960,
   129308536, 129336184, 129524952, 129538616, 129581016, 129619832, 129684344, 129732472,
   129770200, 129795144, 129884984, 129945544, 130040632, 130078008, 130087640, 130230840]
private def row63 : List ℕ :=
  [130286536, 130293576, 130376920, 130385752, 130446552, 130497880, 130515320, 130589400,
   130646904, 130668408, 130678616, 130688824, 130743368, 130750264, 130770904, 130781048,
   130802488, 130843720, 130897880, 130903928, 130907448, 130929528, 130958200, 131028792,
   131089208, 131126584, 131231560, 131383112, 131470040, 131559800, 131597256, 131601624]
private def row64 : List ℕ :=
  [131602232, 131619912, 131703608, 131798840, 131908552, 131965656, 131979128, 132010872,
   132091768, 132127688, 132267784, 132388680, 132470744, 132473656, 132566904, 132650200,
   132673400, 132716344, 132748152, 132768600, 132831096, 132857672, 132915016, 132979656,
   132998360, 133176264, 133207880, 133251640, 133291976, 133322712, 133392344, 133621048]
private def row65 : List ℕ :=
  [133634616, 133635032, 133828984, 133829336, 133913352, 133943160, 133960920, 133989448,
   134047544]

private def residues : List ℕ :=
  row00 ++ row01 ++ row02 ++ row03 ++ row04 ++ row05 ++ row06 ++ row07 ++
  row08 ++ row09 ++ row10 ++ row11 ++ row12 ++ row13 ++ row14 ++ row15 ++
  row16 ++ row17 ++ row18 ++ row19 ++ row20 ++ row21 ++ row22 ++ row23 ++
  row24 ++ row25 ++ row26 ++ row27 ++ row28 ++ row29 ++ row30 ++ row31 ++
  row32 ++ row33 ++ row34 ++ row35 ++ row36 ++ row37 ++ row38 ++ row39 ++
  row40 ++ row41 ++ row42 ++ row43 ++ row44 ++ row45 ++ row46 ++ row47 ++
  row48 ++ row49 ++ row50 ++ row51 ++ row52 ++ row53 ++ row54 ++ row55 ++
  row56 ++ row57 ++ row58 ++ row59 ++ row60 ++ row61 ++ row62 ++ row63 ++
  row64 ++ row65

private def rowValid (xs : List ℕ) := xs.all (fun r => decide (r < base) && alphabetWord (sourceWord r))

private theorem valid_append (xs ys : List ℕ) : rowValid (xs ++ ys) = (rowValid xs && rowValid ys) :=
  List.all_append

section
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
private theorem valid00 : rowValid row00 = true := by decide +kernel
private theorem valid01 : rowValid row01 = true := by decide +kernel
private theorem valid02 : rowValid row02 = true := by decide +kernel
private theorem valid03 : rowValid row03 = true := by decide +kernel
private theorem valid04 : rowValid row04 = true := by decide +kernel
private theorem valid05 : rowValid row05 = true := by decide +kernel
private theorem valid06 : rowValid row06 = true := by decide +kernel
private theorem valid07 : rowValid row07 = true := by decide +kernel
private theorem valid08 : rowValid row08 = true := by decide +kernel
private theorem valid09 : rowValid row09 = true := by decide +kernel
private theorem valid10 : rowValid row10 = true := by decide +kernel
private theorem valid11 : rowValid row11 = true := by decide +kernel
private theorem valid12 : rowValid row12 = true := by decide +kernel
private theorem valid13 : rowValid row13 = true := by decide +kernel
private theorem valid14 : rowValid row14 = true := by decide +kernel
private theorem valid15 : rowValid row15 = true := by decide +kernel
private theorem valid16 : rowValid row16 = true := by decide +kernel
private theorem valid17 : rowValid row17 = true := by decide +kernel
private theorem valid18 : rowValid row18 = true := by decide +kernel
private theorem valid19 : rowValid row19 = true := by decide +kernel
private theorem valid20 : rowValid row20 = true := by decide +kernel
private theorem valid21 : rowValid row21 = true := by decide +kernel
private theorem valid22 : rowValid row22 = true := by decide +kernel
private theorem valid23 : rowValid row23 = true := by decide +kernel
private theorem valid24 : rowValid row24 = true := by decide +kernel
private theorem valid25 : rowValid row25 = true := by decide +kernel
private theorem valid26 : rowValid row26 = true := by decide +kernel
private theorem valid27 : rowValid row27 = true := by decide +kernel
private theorem valid28 : rowValid row28 = true := by decide +kernel
private theorem valid29 : rowValid row29 = true := by decide +kernel
private theorem valid30 : rowValid row30 = true := by decide +kernel
private theorem valid31 : rowValid row31 = true := by decide +kernel
private theorem valid32 : rowValid row32 = true := by decide +kernel
private theorem valid33 : rowValid row33 = true := by decide +kernel
private theorem valid34 : rowValid row34 = true := by decide +kernel
private theorem valid35 : rowValid row35 = true := by decide +kernel
private theorem valid36 : rowValid row36 = true := by decide +kernel
private theorem valid37 : rowValid row37 = true := by decide +kernel
private theorem valid38 : rowValid row38 = true := by decide +kernel
private theorem valid39 : rowValid row39 = true := by decide +kernel
private theorem valid40 : rowValid row40 = true := by decide +kernel
private theorem valid41 : rowValid row41 = true := by decide +kernel
private theorem valid42 : rowValid row42 = true := by decide +kernel
private theorem valid43 : rowValid row43 = true := by decide +kernel
private theorem valid44 : rowValid row44 = true := by decide +kernel
private theorem valid45 : rowValid row45 = true := by decide +kernel
private theorem valid46 : rowValid row46 = true := by decide +kernel
private theorem valid47 : rowValid row47 = true := by decide +kernel
private theorem valid48 : rowValid row48 = true := by decide +kernel
private theorem valid49 : rowValid row49 = true := by decide +kernel
private theorem valid50 : rowValid row50 = true := by decide +kernel
private theorem valid51 : rowValid row51 = true := by decide +kernel
private theorem valid52 : rowValid row52 = true := by decide +kernel
private theorem valid53 : rowValid row53 = true := by decide +kernel
private theorem valid54 : rowValid row54 = true := by decide +kernel
private theorem valid55 : rowValid row55 = true := by decide +kernel
private theorem valid56 : rowValid row56 = true := by decide +kernel
private theorem valid57 : rowValid row57 = true := by decide +kernel
private theorem valid58 : rowValid row58 = true := by decide +kernel
private theorem valid59 : rowValid row59 = true := by decide +kernel
private theorem valid60 : rowValid row60 = true := by decide +kernel
private theorem valid61 : rowValid row61 = true := by decide +kernel
private theorem valid62 : rowValid row62 = true := by decide +kernel
private theorem valid63 : rowValid row63 = true := by decide +kernel
private theorem valid64 : rowValid row64 = true := by decide +kernel
private theorem valid65 : rowValid row65 = true := by decide +kernel

end

private theorem all_valid : rowValid residues = true := by
  simp only [residues,valid_append,valid00,valid01,valid02,valid03,valid04,valid05,valid06,valid07,valid08,valid09,
    valid10,valid11,valid12,valid13,valid14,valid15,valid16,valid17,valid18,valid19,
    valid20,valid21,valid22,valid23,valid24,valid25,valid26,valid27,valid28,valid29,
    valid30,valid31,valid32,valid33,valid34,valid35,valid36,valid37,valid38,valid39,
    valid40,valid41,valid42,valid43,valid44,valid45,valid46,valid47,valid48,valid49,
    valid50,valid51,valid52,valid53,valid54,valid55,valid56,valid57,valid58,valid59,
    valid60,valid61,valid62,valid63,valid64,valid65,Bool.and_self]

private def gapCheck (a b : ℕ) : List ℕ → Bool
  | [] => true
  | c::cs => decide (b+64 ≤ c ∧ a+3072 ≤ c) && gapCheck b c cs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem distances : gapCheck 0 0 residues = true := by decide +kernel

attribute [local irreducible] residues

private theorem checked_gaps (xs : List ℕ) (a b : ℕ) (hab : a ≤ b)
    (check : gapCheck a b xs = true) :
    (∀ c ∈ xs, b+64 ≤ c ∧ a+3072 ≤ c) ∧
    (∀ c ∈ xs, ∀ d ∈ xs, c < d → b+3072 ≤ d) ∧
    (∀ c ∈ xs, ∀ d ∈ xs, c < d → c+64 ≤ d) ∧
    (∀ c ∈ xs, ∀ d ∈ xs, ∀ e ∈ xs, c < d → d < e → c+3072 ≤ e) := by
  induction xs generalizing a b with
  | nil => simp
  | cons z xs ih =>
    simp only [gapCheck,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨⟨bz,az⟩,tail⟩ := check
    obtain ⟨first,second,third,fourth⟩ := ih b z (by omega) tail
    have large {x : ℕ} (hx : x ∈ xs) : z < x := by have := (first _ hx).1; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with ex|hx
      · omega
      · obtain ⟨hb,ha⟩ := first _ hx
        omega
    · intro x hx y hy xy
      rcases List.mem_cons.mp hy with ey|hy
      · rcases List.mem_cons.mp hx with ex|hx
        · omega
        · have := large hx; omega
      · exact (first _ hy).2
    · intro x hx y hy xy
      rcases List.mem_cons.mp hy with ey|hy
      · rcases List.mem_cons.mp hx with ex|hx
        · omega
        · have := large hx; omega
      · rcases List.mem_cons.mp hx with ex|hx
        · have := (first _ hy).1; omega
        · exact third _ hx _ hy xy
    · intro x hx y hy e he xy ye
      rcases List.mem_cons.mp hy with ey|hy
      · rcases List.mem_cons.mp hx with ex|hx
        · omega
        · have := large hx; omega
      · rcases List.mem_cons.mp he with ee|he
        · have := large hy; omega
        · rcases List.mem_cons.mp hx with ex|hx
          · have := second _ hy _ he ye; omega
          · exact fourth _ hx _ hy _ he xy ye

private noncomputable def residueAlphabet : Finset ℕ :=
  tileAlphabet.map ((Equiv.ofBijective (Q 27) (ParityBijection 27)).symm.toEmbedding.trans
    Fin.valEmbedding)

private theorem legal_to_alphabet {r : ℕ} (hr : r < base)
    (hw : alphabetWord (sourceWord r) = true) : r ∈ residueAlphabet := by
  let t : Fin (2^27) := ⟨r,hr⟩
  refine Finset.mem_map.mpr ⟨Q 27 t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · have spelling : List.ofFn (Q 27 t) = sourceWord r := by
      apply List.ext_getElem (by simp [sourceWord])
      intro i hi₁ hi₂
      simp only [List.getElem_ofFn,sourceWord,List.getElem_map,List.getElem_range,Q,t]
    rwa [spelling]
  · change ((Equiv.ofBijective (Q 27) (ParityBijection 27)).symm
      ((Equiv.ofBijective (Q 27) (ParityBijection 27)) t)).val = r
    rw [Equiv.symm_apply_apply]

private theorem spell_mod (n : ℕ) : sourceWord (n%base) = sourceWord n := by
  apply List.map_congr_left
  intro i hi
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ 27 from List.mem_range.mp hi)
  let r := n%base
  let q := 2^d*(n/base)
  have form : r + 2^i*(2*q) = n := by
    calc
      r+2^i*(2*q) = r+2^(i+1+d)*(n/base) := by simp only [pow_add,pow_one,q]; ring
      _ = n := by rw [← hd]; exact Nat.mod_add_div _ _
  have tr := modular_periodicity i r (2*q)
  rw [form] at tr
  change decide (trajectory i r % 2 = 1) = decide (trajectory i n % 2 = 1)
  rw [tr, Nat.mul_left_comm (3^oddCount i r) 2, Nat.add_mul_mod_self_left]

set_option maxRecDepth 10000 in
private theorem in_residues {n : ℕ} (legal : alphabetWord (sourceWord n) = true) :
    n%base ∈ residues := by
  have nd (xs : List ℕ) (a b : ℕ) (ab : a ≤ b) (h : gapCheck a b xs = true) : xs.Nodup := by
    induction xs generalizing a b with
    | nil => simp
    | cons z xs ih =>
      simp only [gapCheck,Bool.and_eq_true,decide_eq_true_eq] at h
      have bz : b ≤ z := by have := h.1.1; omega
      refine List.nodup_cons.mpr ⟨?_,ih b z bz h.2⟩
      intro mem
      have := ((checked_gaps xs b z bz h.2).1 z mem).1
      omega
  have eqn : residues.toFinset = residueAlphabet := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have ok := List.all_eq_true.mp all_valid x (List.mem_toFinset.mp hx)
      obtain ⟨small,word⟩ := Bool.and_eq_true_iff.mp ok
      exact legal_to_alphabet (of_decide_eq_true small) word
    · rw [List.toFinset_card_of_nodup (nd residues 0 0 (by decide) distances),
        residueAlphabet, Finset.card_map, Collatz.Wave7.AlphabetCount.alphabet_card]
      exact (by decide +kernel : 2089 ≤ residues.length)
  have hw : alphabetWord (sourceWord (n%base)) = true := by rwa [spell_mod]
  apply List.mem_toFinset.mp
  rw [eqn]
  exact legal_to_alphabet (Nat.mod_lt _ (by decide)) hw

set_option maxRecDepth 10000 in
/-- The marker and the first nonempty run fix all four low source bits. -/
theorem legal_mod_sixteen {n : ℕ} (h : alphabetWord (sourceWord n) = true) : n % 16 = 8 := by
  have all : residues.all (fun r => decide (r%16 = 8)) = true := by decide +kernel
  have hr := of_decide_eq_true (List.all_eq_true.mp all _ (in_residues h))
  rwa [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ base)] at hr

open Collatz.Wave4.RewritingAndTiles.Tiles (rate window_geometry prefix_window_iff)

/-- Each finite row asks for the original grammar, its two offset bounds and its affine step. -/
abbrev TileChecks (n J : ℕ) := ∀ i : Fin J,
  let x := tileSource n i
  alphabetWord (sourceWord x) = true ∧
    base * tileSource n (i.val+1) = gain*x + offset 27 x ∧
    4147566280 ≤ offset 27 x ∧ offset 27 x ≤ 14836183480

theorem survives_of_tile_checks {n J : ℕ} (h : TileChecks n J) : Survives n J := by
  let x := tileSource n
  let c := fun i => offset 27 (x i)
  have eqn (i : ℕ) (hi : i < J) : base*x (i+1) = gain*x i+c i := (h ⟨i,hi⟩).2.1
  refine ⟨fun i hi => (h ⟨i,hi⟩).1, fun i hi => ⟨_, (eqn i hi).symm⟩, ?_, ?_⟩
  · intro i hi
    change Nat.ModEq 243 (base*x (i+1)) (c i)
    rw [eqn i hi]
    have hz : Nat.ModEq 243 (gain*x i) 0 :=
      (dvd_mul_of_dvd_left (by decide : 243 ∣ gain) _).modEq_zero_nat
    simpa using hz.add (Nat.ModEq.refl (c i))
  · have lo (i : ℕ) (hi : i < J) : 253202761*sharpLo ≤ c i := by
      rw [show 253202761*sharpLo = 4147566280 by norm_num [sharpLo]]
      exact_mod_cast (h ⟨i,hi⟩).2.2.1
    have hi (i : ℕ) (hj : i < J) : (c i : ℝ) ≤ 253202761*sharpHi := by
      rw [show 253202761*sharpHi = 14836183480 by norm_num [sharpHi]]
      exact_mod_cast (h ⟨i,hj⟩).2.2.2
    refine ⟨((x J : ℝ)+sharpLo)/rate^J, (prefix_window_iff x c J eqn lo hi).mpr ?_⟩
    rw [(window_geometry sharpLo sharpHi J (x J)).1]
    exact ⟨le_rfl, div_le_div_of_nonneg_right (add_le_add_right (by norm_num [sharpLo,sharpHi]) _)
      (by positivity [show 0 < rate by norm_num [rate]])⟩

private theorem legal_key {n J i k : ℕ} (hn : 0 < n) (hs : Survives n J)
    (hk : 0 < k) (room : i+k ≤ J) : sourceKey n i k % base ∈ residues := by
  have eqn : sourceKey n i k = tileSource n i % base^k :=
    block_key_at (survivor_segment hn hs) i k room
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [eqn, Nat.mod_mod_of_dvd _ (show base ∣ base^(m+1) from ⟨base^m,pow_succ' _ _⟩)]
  exact in_residues (hs.1 _ (by omega))

private theorem pair_gap {x y : ℕ} (hx : x%base ∈ residues) (hy : y%base ∈ residues)
    (xy : x < y) : x+64 ≤ y := by
  obtain ⟨first,_,pairwise,_⟩ := checked_gaps residues 0 0 (by decide) distances
  have floor := (first _ hy).2
  have same := pairwise _ hx _ hy
  simp only [base] at floor same
  by_cases h : x / 134217728 = y / 134217728
  · have := same (by omega)
    omega
  · omega

private theorem triple_gap {x y z : ℕ} (hx : x%base ∈ residues) (hy : y%base ∈ residues)
    (hz : z%base ∈ residues) (xy : x < y) (yz : y < z) : x+3072 ≤ z := by
  obtain ⟨first,_,_,triple⟩ := checked_gaps residues 0 0 (by decide) distances
  have floor := (first _ hz).2
  have same := triple _ hx _ hy _ hz
  simp only [base] at floor same
  by_cases h : x / 134217728 = z / 134217728
  · have := same (by omega) (by omega)
    omega
  · omega

/-- Every increasing pair of complete positive-length keys is separated by at least 64.
Every increasing triple spans at least 3072, even if it crosses a tile period. -/
theorem increasing_key_gaps {n J k : ℕ} (hn : 0 < n) (hs : Survives n J) (hk : 0 < k) :
    (∀ i j, i+k ≤ J → j+k ≤ J → sourceKey n i k < sourceKey n j k →
      sourceKey n i k+64 ≤ sourceKey n j k) ∧
    (∀ i j l, i+k ≤ J → j+k ≤ J → l+k ≤ J →
      sourceKey n i k < sourceKey n j k → sourceKey n j k < sourceKey n l k →
      sourceKey n i k+3072 ≤ sourceKey n l k) :=
  ⟨fun _ _ hi hj => pair_gap (legal_key hn hs hk hi) (legal_key hn hs hk hj),
   fun _ _ _ hi hj hl => triple_gap (legal_key hn hs hk hi) (legal_key hn hs hk hj)
     (legal_key hn hs hk hl)⟩

/-- Tile grammar forces quantitative spread on every increasing prefix. -/
theorem increasing_prefix_spread {n J k t : ℕ} (hn : 0 < n) (hs : Survives n J)
    (hk : 0 < k) (room : t+k ≤ J)
    (inc : ∀ i < t, sourceKey n i k < sourceKey n (i+1) k) :
    sourceKey n 0 k + 3072*(t/2) + 64*(t%2) ≤ sourceKey n t k := by
  obtain ⟨pairs,triples⟩ := increasing_key_gaps hn hs hk
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _|_ |t
    · simp
    · simpa using pairs 0 1 (by omega) room (inc 0 (by decide))
    · have prev := ih t (by omega) (by omega) (fun i hi => inc i (by omega))
      have step := triples t (t+1) (t+2) (by omega) (by omega) room
        (inc t (by omega)) (inc (t+1) (by omega))
      change sourceKey n 0 k + 3072*((t+2)/2) + 64*((t+2)%2) ≤ sourceKey n (t+2) k
      rw [show (t+2)/2 = t/2+1 by omega, show (t+2)%2 = t%2 by omega, Nat.mul_add, Nat.mul_one]
      calc
        _ = (sourceKey n 0 k + 3072*(t/2) + 64*(t%2)) + 3072 := by omega
        _ ≤ sourceKey n t k + 3072 := Nat.add_le_add_right prev _
        _ ≤ _ := step

set_option maxRecDepth 12000 in
/-- Both constants are attained at consecutive positions of actual positive survivors.
The first three unwrapped centers of the Wave 7C relaxation span only 512. -/
theorem sharp_spread_examples :
    (Survives 10162307634815800 2 ∧ sourceKey 10162307634815800 0 1 + 64 =
      sourceKey 10162307634815800 1 1) ∧
    (Survives 839612899587239859428920 3 ∧
      sourceKey 839612899587239859428920 0 1 < sourceKey 839612899587239859428920 1 1 ∧
      sourceKey 839612899587239859428920 1 1 < sourceKey 839612899587239859428920 2 1 ∧
      sourceKey 839612899587239859428920 0 1 + 3072 = sourceKey 839612899587239859428920 2 1) ∧
    relaxedCenter 2 - relaxedCenter 0 = 512 := by
  have replay (n J : ℕ) (hn : 0 < n) (hs : Survives n J) (i : ℕ) (hi : i+1 ≤ J) :
      sourceKey n i 1 = tileSource n i % base := by
    rw [sourceKey,block_key_at (survivor_segment hn hs) i 1 hi,pow_one]
  have a := @survives_of_tile_checks 10162307634815800 2 (by decide +kernel)
  have b := @survives_of_tile_checks 839612899587239859428920 3 (by decide +kernel)
  refine ⟨⟨a,?_⟩, ⟨b,?_⟩,by decide⟩
  · rw [replay _ _ (by decide) a 0 (by decide),replay _ _ (by decide) a 1 (by decide)]
    decide
  · rw [replay _ _ (by decide) b 0 (by decide),replay _ _ (by decide) b 1 (by decide),
      replay _ _ (by decide) b 2 (by decide)]
    decide

private theorem key_value {n J : ℕ} (hn : 0 < n) (hs : Survives n J)
    (i k : ℕ) (room : i+k ≤ J) : sourceKey n i k = tileSource n i % base^k :=
  block_key_at (survivor_segment hn hs) i k room

set_option maxRecDepth 12000 in
private theorem seven_at_zero :
    sourceKey Collatz.Wave6.Eight.seed 0 7 = 485977965229965824089369059987345297272 :=
  (key_value (by decide : 0 < Collatz.Wave6.Eight.seed) Collatz.Wave6.Eight.eight_tile_witness.2.2.1 0 7 (by decide)).trans
    (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem seven_at_one :
    sourceKey Collatz.Wave6.Eight.seed 1 7 = 1402779079471665300592715598059949643064 :=
  (key_value (by decide : 0 < Collatz.Wave6.Eight.seed) Collatz.Wave6.Eight.eight_tile_witness.2.2.1 1 7 (by decide)).trans
    (by decide +kernel)

private theorem relaxed_at (i : ℕ) (h : i+3 ≤ 5) :
    blockKey 3 (blockOffset relaxedOffset i 3) = relaxedCenter i % base^3 :=
  block_key_at (relaxed_windows 5).2.2.1 i 3 h

set_option maxRecDepth 12000 in
private theorem relaxed_at_zero : blockKey 3 (blockOffset relaxedOffset 0 3) = 40 :=
  (relaxed_at 0 (by decide)).trans (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem relaxed_at_one : blockKey 3 (blockOffset relaxedOffset 1 3) = 168 :=
  (relaxed_at 1 (by decide)).trans (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem relaxed_at_two : blockKey 3 (blockOffset relaxedOffset 2 3) = 552 :=
  (relaxed_at 2 (by decide)).trans (by decide +kernel)

set_option maxRecDepth 12000 in
/-- The same key definition on the center-40 relaxation violates the three-key bound. -/
theorem relaxed_three_keys :
    let K := fun i => blockKey 3 (blockOffset relaxedOffset i 3)
    K 0 < K 1 ∧ K 1 < K 2 ∧ K 2-K 0 = 512 := by
  have numeric (x y z : ℕ) (hx : x = 40) (hy : y = 168) (hz : z = 552) :
      x < y ∧ y < z ∧ z-x = 512 := by omega
  exact numeric _ _ _ relaxed_at_zero relaxed_at_one relaxed_at_two

set_option maxRecDepth 12000 in
/-- The sharp seven-block denominator on the eight-tile witness meets the new bound. -/
theorem eight_tile_spread_check (Q : ℕ) :
    sourceKey Collatz.Wave6.Eight.seed 1 7 - sourceKey Collatz.Wave6.Eight.seed 0 7 =
      916801114241699476503346538072604345792 ∧
    (EarlyCertificate (fun i => sourceKey Collatz.Wave6.Eight.seed i 7) 1 (base^7) Q (2^188)
      ↔ 427921445957404409 ≤ Q) := by
  have numeric (x y : ℕ) (hx : x = 485977965229965824089369059987345297272)
      (hy : y = 1402779079471665300592715598059949643064) :
      y-x = 916801114241699476503346538072604345792 := by omega
  exact ⟨numeric _ _ seven_at_zero seven_at_one,eight_seven_block_threshold Q⟩

end Collatz.Wave8.Grammar
-- END GRAMMAR

namespace Collatz.Wave8.PageJoin

open Collatz.Wave5.TileHeight
open Collatz.Wave1.AdelicSpectral (offset)

attribute [local irreducible] tileSource offset

/-- Apply the right page's common anchor to the three upper limbs, with the
unsigned 64-bit wrap before the logical right shift. -/
def roundedTop (f : ℕ → ℤ) (page : ℤ) :=
  ((triple f (2^152) - (4*page)%1024 + 512) % 2^64) / 1024


private theorem cast_marker (x : ℕ) (mark : x%16=8) : (x : ℤ)%16=8 := by exact_mod_cast mark

private theorem quotient_marker {x q : ℤ} (mark : x%16 = 8)
    (endpoint : x ≡ -M^6*q [ZMOD B^2]) : q%16 = 8 := by
  have small := (endpoint.of_dvd (by decide : (16 : ℤ) ∣ B^2)).trans
    ((by decide : -M^6 ≡ (-1 : ℤ) [ZMOD 16]).mul_right q)
  change x%16 = (-1*q)%16 at small
  rw [neg_one_mul] at small
  omega

private theorem endpoint_step {w x c y : ℤ} (hw : w ≡ x [ZMOD B^2])
    (e : B*y = M*x+c) : (M*w+c)/B ≡ y [ZMOD B] := by
  obtain ⟨t,ht⟩ := Int.modEq_iff_add_fac.mp hw.symm
  have f : M*w+c = B*(y + B*(M*t)) := by linear_combination M*ht-e
  rw [f, Int.mul_ediv_cancel_left _ (by decide : B ≠ 0)]
  exact Int.modEq_iff_add_fac.mpr ⟨-(M*t),by ring⟩

/-- On every genuine depth-nine survivor, the projected six-term join visits
the right page, includes the left middle key in its search window, predicts
the seventh source, and predicts the eighth source after one affine step. -/
theorem survivor_projected_join {n : ℕ} (hn : 0 < n) (hs : Survives n 9)
    {H : ℤ} (cutoff : (n : ℤ) < 2^110*H) (height : H ≤ 2^38) :
    let a := term (B^8) n
    let l := signedLeft a
    let r := signedRight a
    let p := projectedPage r
    let u := -M^6*(roundedTop l p + 8)
    let v := -M^6*roundedTop r p
    0 ≤ p ∧ p < 4096 ∧
    (∃ z : ℤ, -3 ≤ z ∧ z ≤ H+3 ∧ triple l (2^110)-triple r (2^110) ≡ z [ZMOD 2^56]) ∧
    u-v ≡ (tileSource n 6 : ℤ) [ZMOD B^2] ∧
    (M*(u-v) + (offset 27 (tileSource n 6) : ℤ))/B ≡ (tileSource n 7 : ℤ) [ZMOD B] := by
  let a := term (B^8) n
  let l := signedLeft a
  let r := signedRight a
  let p := projectedPage r
  let q := slice a 0 6 / B^6
  let u := -M^6*(roundedTop l p+8)
  let v := -M^6*roundedTop r p
  change 0 ≤ p ∧ p < 4096 ∧ _ ∧ u-v ≡ _ [ZMOD B^2] ∧ _ ≡ _ [ZMOD B]
  obtain ⟨origin,endpoint⟩ := six_origin hn hs (by norm_num1 at cutoff height ⊢; omega)
  change slice a 0 6 = n+B^6*q at origin
  change (tileSource n 6 : ℤ) ≡ -M^6*q [ZMOD B^2] at endpoint
  have mark : (tileSource n 6 : ℤ)%16 = 8 := by
    exact cast_marker _ (@Grammar.legal_mod_sixteen (tileSource n 6) (hs.1 6 (by decide)))
  have markQ : q%16=8 := quotient_marker mark endpoint
  have sh := shifted_sum a
  rw [origin] at sh
  have signed : slice l 0 3 - slice r 0 3 ≡ n + B^6*(q-8) [ZMOD B^8] := by
    convert sh using 1
    ring
  obtain ⟨arc,predict⟩ := projected_triples l r (Int.natCast_nonneg n) cutoff height markQ signed
  change roundedTop l p - roundedTop r p + 8 ≡ q [ZMOD B^2] at predict
  have endCorrect : u-v ≡ (tileSource n 6 : ℤ) [ZMOD B^2] := by
    refine Int.ModEq.trans ?_ endpoint.symm
    convert predict.mul_left (-M^6) using 1
    dsimp only [u,v]
    ring
  have pg : 0 ≤ p ∧ p < 4096 := by dsimp [p,projectedPage]; omega
  refine ⟨pg.1,pg.2,arc,endCorrect,?_⟩
  have st := (survivor_segment hn hs).step 6 (by decide)
  change 134217728 * tileSource n 7 = 387420489 * tileSource n 6 + _ at st
  have e : B*(tileSource n 7 : ℤ) = M*(tileSource n 6 : ℤ) + (offset 27 (tileSource n 6) : ℤ) := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → ℤ) st
  exact endpoint_step endCorrect e

/-- The seventh-source projection index tests the correct bucket, even when
adding eight to the low nibble of the right side makes a carry. -/
theorem projection_bucket {u v x P : ℤ} (mark : x%16 = 8)
    (align : 16*P ∣ B^2) (hit : u-v ≡ x [ZMOD B^2]) :
    u/16 ≡ (v+8)/16 + x/16 [ZMOD P] := by
  obtain ⟨t,ht⟩ := Int.modEq_iff_add_fac.mp (hit.of_dvd align).symm
  have decomp : x = 8 + 16*(x/16) := by omega
  have eu : u = (v+8) + 16*(x/16+P*t) := by linear_combination ht + decomp
  rw [eu, Int.add_mul_ediv_left _ _ (by decide : (16 : ℤ) ≠ 0)]
  exact Int.modEq_iff_add_fac.mpr ⟨-t,by ring⟩

end Collatz.Wave8.PageJoin

/-! ## Kernel dependencies -/
-- AUDIT GUARDS
#print axioms Collatz.Wave8.Guards.guard_on_ray
#print axioms Collatz.Wave8.Guards.guarded_terminates
#print axioms Collatz.Wave8.Guards.strict_extension
#print axioms Collatz.Wave8.Guards.two_step_contraction
#print axioms Collatz.Wave8.Guards.contracting_class_obstruction
#print axioms Collatz.Wave8.Guards.residual_ray_iff
#print axioms Collatz.Wave8.Guards.unbounded_guarded_rays
#print axioms Collatz.Wave8.Guards.blocked_firing_iff
#print axioms Collatz.Wave8.Guards.blocked_firing_80_iff
#print axioms Collatz.Wave8.Guards.residual_491
#print axioms Collatz.Wave8.Guards.fresh_tower_firings
#print axioms Collatz.Wave8.Guards.increasing_marked_return
-- AUDIT GRAMMAR
#print axioms Collatz.Wave8.Grammar.legal_mod_sixteen
#print axioms Collatz.Wave8.Grammar.survives_of_tile_checks
#print axioms Collatz.Wave8.Grammar.increasing_key_gaps
#print axioms Collatz.Wave8.Grammar.increasing_prefix_spread
#print axioms Collatz.Wave8.Grammar.sharp_spread_examples
#print axioms Collatz.Wave8.Grammar.relaxed_three_keys
#print axioms Collatz.Wave8.Grammar.eight_tile_spread_check
-- AUDIT JOIN
#print axioms Collatz.Wave8.PageJoin.eight_limb_window
#print axioms Collatz.Wave8.PageJoin.three_wrap_pages
#print axioms Collatz.Wave8.PageJoin.survivor_eight_join
#print axioms Collatz.Wave8.PageJoin.eight_join_147
#print axioms Collatz.Wave8.PageJoin.projected_triples
#print axioms Collatz.Wave8.PageJoin.survivor_projected_join
#print axioms Collatz.Wave8.PageJoin.projection_bucket
