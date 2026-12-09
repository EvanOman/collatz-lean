import Std
import Collatz.Wave1.ReverseTree
import Collatz.Wave1.AdversarialBarriers
import Collatz.Wave1.AdelicSpectral

/-! Adaptive joins, arithmetic progression reduction, coalescence, and mixed-radix rewriting.
All references to the conjecture use the standard map in `Collatz.Statement`.
-/

namespace Collatz.Wave2.Adaptive

open Collatz.Wave1.ReverseTree

private theorem odd_three (k : Nat) : 3^k % 2 = 1 := by
  rw [Nat.pow_mod]
  simp

/-- Binary lifting with a lower bound on the multiplier. -/
private theorem lift_odd (a r N h : Nat) (ha : a % 2 = 1) :
    ∃ q t, N < q ∧ a*q = r + 2^h*t := by
  induction h with
  | zero =>
    let q := N+r+1
    have hq : r ≤ a*q := by
      have := Nat.mul_le_mul_right q (show 1 ≤ a by omega)
      simp at this
      dsimp [q] at *
      omega
    exact ⟨q, a*q-r, by dsimp [q]; omega, by simp; omega⟩
  | succ h ih =>
    obtain ⟨q,t,hq,he⟩ := ih
    by_cases ht : t % 2 = 0
    · refine ⟨q,t/2,hq,?_⟩
      rw [he,Nat.pow_succ,Nat.mul_assoc,show 2*(t/2) = t by omega]
    · refine ⟨q+2^h,(t+a)/2,Nat.lt_of_lt_of_le hq (Nat.le_add_right _ _),?_⟩
      rw [Nat.mul_add,he,Nat.pow_succ,Nat.mul_assoc,show 2*((t+a)/2)=t+a by omega,
        Nat.mul_add,Nat.add_assoc,Nat.mul_comm a]

/-- Set a dyadic target for the post-climb numerator independently of the
required ternary divisibility of the starting seed. -/
theorem mixed_cylinder_independent (k d h r N : Nat) (hh : 0 < h) (hr : r % 2 = 1) :
    ∃ n m z, N < n ∧ 3^d ∣ n ∧ n + 1 = 2^k*m ∧ m % 2 = 1 ∧ 3^k*m = r + 2^h*z := by
  obtain ⟨b,v,hb,hv⟩ := lift_odd (3^k) r 0 h (odd_three k)
  have hbase := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^k) hb
  obtain ⟨q,t,hq,ht⟩ := lift_odd (3^d) (2^k*b-1) N (k+h) (odd_three d)
  let m := b+2^h*t
  have hn : 3^d*q+1 = 2^k*m := by
    dsimp [m]
    rw [ht,Nat.pow_add,Nat.mul_add,Nat.mul_assoc]
    omega
  have hm : 3^k*m = r+2^h*(v+3^k*t) := by
    dsimp [m]
    rw [Nat.mul_add,hv,Nat.mul_add,Nat.add_assoc]
    ac_rfl
  have heven : 2^h % 2 = 0 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    simp [Nat.pow_succ]
  have hpar := congrArg (· % 2) hm
  change (3^k*m)%2 = (r+2^h*(v+3^k*t))%2 at hpar
  rw [Nat.mul_mod (3^k),odd_three,Nat.add_mod r,Nat.mul_mod (2^h) (v+3^k*t),heven,hr] at hpar
  have hlarge := Nat.mul_le_mul_right q (Nat.pow_pos (by decide : 0 < 3) : 0 < 3^d)
  exact ⟨3^d*q,m,v+3^k*t,by simp at hlarge; omega,⟨q,rfl⟩,hn,by simpa using hpar,hm⟩

/-- Every odd post-climb residue occurs on arbitrarily large members of the
Wave 1 mixed barrier of order k. -/
theorem mixed_cylinder (k h r N : Nat) (hh : 0 < h) (hr : r % 2 = 1) :
    ∃ n m z, N < n ∧ 3^k ∣ n ∧ n + 1 = 2^k*m ∧ m % 2 = 1 ∧ 3^k*m = r + 2^h*z :=
  mixed_cylinder_independent k k h r N hh hr

private theorem append_short (k e n : Nat) :
    shortIter (k+e) n = shortIter e (shortIter k n) := by
  induction k generalizing n with
  | zero => simp [shortIter]
  | succ k ih => simpa [Nat.succ_add,shortIter] using ih (short n)

private theorem bridge_short (k n : Nat) :
    shortIter k n = Wave1.AdversarialBarriers.shortIter k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => exact ih (short n)

private theorem climb {n k m : Nat} (hs : n+1=2^k*m) :
    shortIter k n = 3^k*m-1 := by
  have hm : 0 < m := by cases m <;> simp_all
  rw [bridge_short,show n = 2^k*m-1 by omega,
    Wave1.AdversarialBarriers.allOdd_formula k k m hm (by omega)]
  simp

private theorem halve (e u : Nat) : shortIter e (2^e*u) = u := by
  induction e generalizing u with
  | zero => simp [shortIter]
  | succ e ih =>
    rw [Nat.pow_succ,Nat.mul_right_comm,shortIter]
    simpa [short] using ih u

/-- Exact endpoint of a climb followed by e compulsory halvings. -/
theorem block_endpoint {n k m e u : Nat} (hstart : n+1 = 2^k*m)
    (hpeak : 3^k*m = 1+2^e*u) : shortIter (k+e) n = u := by
  rw [append_short,climb hstart,hpeak,show 1+2^e*u-1 = 2^e*u by omega,halve]

/-- Exact survival criterion up to the last prescribed halving. When u is
odd, this covers the complete first odd run and ensuing even run. -/
theorem block_residual_iff {n k m e u : Nat} (hstart : n+1 = 2^k*m)
    (hpeak : 3^k*m = 1+2^e*u) :
    (∀ j, j ≤ k+e → n ≤ shortIter j n) ↔ 2^e*n+1 ≤ 3^k*m := by
  have hp : 0 < 2^e := Nat.pow_pos (by decide)
  have hcrit : (2^e*n+1 ≤ 3^k*m) ↔ n ≤ u := by
    rw [hpeak]
    constructor
    · intro h
      exact (Nat.mul_le_mul_left_iff hp).1 (by omega)
    · intro h
      have := Nat.mul_le_mul_left (2^e) h
      omega
  rw [hcrit]
  constructor
  · intro h
    simpa [block_endpoint hstart hpeak] using h (k+e) (Nat.le_refl _)
  · intro h j hj
    by_cases hjk : j ≤ k
    · exact all_odd_prefix k n ⟨m,hstart⟩ j hjk
    · let d := j-k
      have hd : d ≤ e := by dsimp [d]; omega
      have hpe : 3^k*m = 1+2^d*(2^(e-d)*u) := by
        rw [← Nat.mul_assoc,← Nat.pow_add,show d+(e-d)=e by omega,hpeak]
      have hbound := Nat.mul_le_mul_right u (Nat.pow_pos (by decide : 0<2) : 0<2^(e-d))
      rw [show j = k+d by dsimp [d]; omega,block_endpoint hstart hpe]
      simp at hbound
      omega

/-- For every positive climb length, arbitrarily large mixed-barrier inputs have
a positive smaller joining seed on clock zero at shortcut time exactly 2k. -/
theorem adaptive_join_family (k N : Nat) (hk : 0 < k) :
    ∃ n m u, N < n ∧ 3^k ∣ n ∧ n+1 = 2^k*m ∧ m%2 = 1 ∧
      0 < u ∧ u < n ∧ shortIter (k+k) n = u ∧ JoinsSmaller n := by
  let a := 2^k
  have ha : 0 < a := Nat.pow_pos (by decide)
  obtain ⟨n,m,u,hn,h3,hs,hm,he⟩ := mixed_cylinder k k 1 (N+a*a) hk (by decide)
  have hbig : a < m := (Nat.mul_lt_mul_left ha).1 (by change a*a < 2^k*m; omega)
  have hc : 3^k < a*a := by
    change 3^k < 2^k*2^k
    rw [← Nat.mul_pow]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  have hgap := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hc)
  rw [Nat.succ_mul,Nat.mul_assoc] at hgap
  have hs' : a*(2^k*m) = a*n + a := by rw [← hs,Nat.mul_add,Nat.mul_one]
  change a*(a*m) = a*n+a at hs'
  have hsmall : u < n := (Nat.mul_lt_mul_left ha).1 (by change 3^k*m=1+a*u at he; omega)
  have hp := Nat.mul_le_mul_right m (Nat.pow_pos (by decide : 0<3) : 0<3^k)
  have hu : 0 < u := by
    by_cases h : u = 0
    · rw [h,Nat.mul_zero] at he
      simp at hp
      omega
    · omega
  have hiter := block_endpoint hs he
  obtain ⟨j,_,hj⟩ := shortIter_standard (k+k) n
  exact ⟨n,m,u,by omega,h3,hs,hm,hu,hsmall,hiter,u,hu,hsmall,j,0,hj.symm.trans hiter⟩

/-- A positive integer with its exact factor of two displayed. -/
def TwoExact (e x : Nat) : Prop := ∃ u, u%2 = 1 ∧ x = 2^e*u

theorem twoExact_iff_mod (e x : Nat) :
    TwoExact e x ↔ x % 2^(e+1) = 2^e := by
  have hp : 0 < 2^e := Nat.pow_pos (by decide)
  rw [Nat.pow_succ]
  constructor
  · rintro ⟨u,hu,rfl⟩
    rw [show u = 2*(u/2)+1 by omega,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc]
    apply Nat.mod_eq_iff.mpr
    exact Or.inr ⟨by omega,u/2, rfl⟩
  · intro he
    rcases Nat.mod_eq_iff.mp he with h | ⟨_,q,hq⟩
    · omega
    · refine ⟨2*q+1,by omega,?_⟩
      rw [hq,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]

/-- If X = 3^k*m is the post-climb numerator, ONE halving and then
exactly L odd inputs is one dyadic condition on X+1 (L positive). -/
theorem second_run_iff (x L : Nat) (hx : 0 < x) (hL : 0 < L) :
    TwoExact 1 (x-1) ∧ TwoExact L ((x-1)/2+1) ↔ TwoExact (L+1) (x+1) := by
  have hEven : 2^L % 2 = 0 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
    simp [Nat.pow_succ]
  constructor
  · rintro ⟨⟨v,hv,he⟩,⟨u,hu,hs⟩⟩
    refine ⟨u,hu,?_⟩
    rw [Nat.pow_succ,Nat.mul_right_comm]
    simp at he
    omega
  · rintro ⟨u,hu,hs⟩
    rw [Nat.pow_succ,Nat.mul_right_comm] at hs
    have hpar : (2^L*u)%2=0 := by rw [Nat.mul_mod,hEven]; simp
    exact ⟨⟨2^L*u-1,by omega,by simp; omega⟩,⟨u,hu,by omega⟩⟩

private theorem twice_dyadic (k : Nat) (hk : 2 ≤ k) : 2*2^k ≤ 3^k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => decide
  | succ d ih =>
    rw [Nat.add_succ,Nat.pow_succ,Nat.pow_succ]
    omega

/-- At each fixed k ≥ 2 both mixed divisibilities can coexist with a single
halving and an arbitrarily long exact second climb. No drop occurs up to its
end. -/
theorem second_run_family (k L N : Nat) (hk : 2 ≤ k) (hL : 0 < L) :
    ∃ n m, N < n ∧ 3^k ∣ n ∧ n+1=2^k*m ∧ m%2=1 ∧
      TwoExact 1 (3^k*m-1) ∧ TwoExact L ((3^k*m-1)/2+1) ∧
      (∀ j, j ≤ k+1+L → n ≤ shortIter j n) := by
  let a := 2^(L+1)
  have ha : 0 < a := Nat.pow_pos (by decide)
  have had : a = 2^L*2 := Nat.pow_succ ..
  obtain ⟨n,m,z,hn,h3,hs,hm,he⟩ := mixed_cylinder k (L+1+1) (a-1) N (by omega) (by omega)
  have hxx : 3^k*m+1 = a*(2*z+1) := by
    rw [Nat.pow_succ] at he
    change 3^k*m = a-1 + a*2*z at he
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc]
    omega
  have hx := Nat.mul_pos (Nat.pow_pos (by decide : 0<3) : 0<3^k) (show 0<m by omega)
  obtain ⟨hval,⟨u,hu,hstart⟩⟩ := (second_run_iff _ L hx hL).2 ⟨2*z+1,by omega,hxx⟩
  obtain ⟨v,hv,hv'⟩ := hval
  have hpeak : 3^k*m = 1 + 2^1*v := by simp at hv' ⊢; omega
  have hclimb : v+1=2^L*u := by simp at hv'; omega
  have hcompare : 2^1*n+1 ≤ 3^k*m := by
    have hcomp := Nat.mul_le_mul_right m (twice_dyadic k hk)
    rw [Nat.mul_assoc,← hs,Nat.mul_add] at hcomp
    simp at hcomp ⊢
    omega
  have hfirst := (block_residual_iff hs hpeak).2 hcompare
  have hseam := block_endpoint hs hpeak
  refine ⟨n,m,hn,h3,hs,hm,⟨v,hv,hv'⟩,⟨u,hu,hstart⟩,?_⟩
  intro j hj
  by_cases h : j ≤ k+1
  · exact hfirst j h
  · let d := j-(k+1)
    have hsecond := all_odd_prefix L v ⟨u,hclimb⟩ d (by dsimp [d]; omega)
    rw [show j = k+1+d by dsimp [d]; omega,append_short,hseam]
    exact Nat.le_trans (hseam ▸ hfirst (k+1) (Nat.le_refl _)) hsecond

/-- If 3^k lies between the two consecutive dyadic thresholds and m is
large, the complete even run produces a drop iff it reaches length E. -/
theorem first_valley_threshold {k e E m n u : Nat}
    (hs : n+1=2^k*m) (hx : 3^k*m=1+2^e*u) (hE : 0<E)
    (hlo : 2^(E-1)*2^k ≤ 3^k) (hhi : 3^k < 2^E*2^k) (hm : 2^E ≤ m) :
    (∃ j, j ≤ k+e ∧ shortIter j n < n) ↔ E ≤ e := by
  constructor
  · rintro ⟨j,hj,hj'⟩
    by_cases he : E ≤ e
    · exact he
    · have hc := Nat.le_trans (Nat.mul_le_mul_right (2^k)
          (Nat.pow_le_pow_right (by decide) (by omega : e ≤ E-1))) hlo
      have hb := Nat.mul_le_mul_right m hc
      rw [Nat.mul_assoc, ←hs,Nat.mul_add,Nat.mul_one] at hb
      have hp : 0 < 2^e := Nat.pow_pos (by decide)
      have bad := (block_residual_iff hs hx).mpr (by omega) j hj
      omega
  · intro he
    let v := 2^(e-E)*u
    have hpeak : 3^k*m = 1+2^E*v := by
      dsimp [v]
      rw [← Nat.mul_assoc, ←Nat.pow_add,show E+(e-E)=e by omega,hx]
    have h := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hhi)
    rw [Nat.succ_mul, Nat.mul_assoc, ← hs, Nat.mul_add, Nat.mul_one,hpeak] at h
    have : 2^E*v < 2^E*n := by omega
    exact ⟨k+E, by omega, (block_endpoint hs hpeak) ▸ Nat.lt_of_mul_lt_mul_left this⟩

#print axioms mixed_cylinder_independent
#print axioms mixed_cylinder
#print axioms block_endpoint
#print axioms block_residual_iff
#print axioms adaptive_join_family
#print axioms twoExact_iff_mod
#print axioms second_run_iff
#print axioms second_run_family
#print axioms first_valley_threshold

end Collatz.Wave2.Adaptive

namespace Collatz.Wave2.PreDrop

open Collatz.Wave1.ReverseTree

private theorem window (l : Nat) (hl : 0 < l) :
    ∃ k, l ≤ k ∧ 2^l*2^k ≤ 3^k ∧ 2*3^k < 3*(2^l*2^k) := by
  have first (b : Nat) (hb : 2^l*2^b ≤ 3^b) :
      ∃ k, 2^l*2^k ≤ 3^k ∧ 2*3^k < 3*(2^l*2^k) := by
    induction b with
    | zero =>
      have : 1 < 2^l := (Nat.pow_lt_pow_right (by decide : 1 < 2) hl)
      simp at hb
      omega
    | succ b ih =>
      by_cases hp : 2^l*2^b ≤ 3^b
      · exact ih hp
      · refine ⟨b+1,hb,?_⟩
        rw [Nat.pow_succ, Nat.pow_succ 2 b, ← Nat.mul_assoc (2^l)]
        omega
  have bound : 2^l*2^(2*l) ≤ 3^(2*l) := by
    rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide : 8 ≤ 9) l
  obtain ⟨k,hk,hu⟩ := first _ bound
  refine ⟨k,?_,hk,hu⟩
  have b := Nat.le_trans hk (Nat.pow_le_pow_left (by decide : 3 ≤ 4) k)
  rw [← Nat.pow_add, show 4 = 2^2 from rfl, ← Nat.pow_mul] at b
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp b
  omega

private theorem window_order {d a b m n y : Nat}
    (hd : 0 < d) (hl : d*b ≤ a) (hu : 2*a < 3*(d*b))
    (hm : 2*d < m) (hn : n+1=b*m) (hy : a*m=1+d*y) :
    n ≤ y ∧ 2*y < 3*n+1 := by
  have hlow := Nat.mul_le_mul_right m hl
  have h₁ : d*(n+1) = (d*b)*m := by rw [hn,Nat.mul_assoc]
  have h₂ : d*n ≤ d*y := by rw [← h₁, hy, Nat.mul_add, Nat.mul_one] at hlow; omega
  refine ⟨Nat.le_of_mul_le_mul_left h₂ hd,?_⟩
  have hhigh := Nat.mul_le_mul_right m (show 2*a+1 ≤ 3*(d*b) by omega)
  have eq : 2*(1+d*y)+m ≤ 3*(d*(n+1)) := by
    simpa only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, ← hn, hy] using hhigh
  have ds : d*(2*y) < d*(3*n+1) := by
    grind
  exact (Nat.mul_lt_mul_left hd).mp ds

private theorem even_mod (j : Nat) : 2^(2*j) % 3 = 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih]

/-- With ℓ = 2(j+1) and an unbounded initial odd run k ≥ ℓ, the larger
trajectory stays above its start all the way to its one-step smaller-seed join.
Both Wave 1 divisibility conditions hold, and the shortcut horizon is ≤ 2k. -/
theorem adaptive_join_before_drop (j N : Nat) :
    let l := 2*(j+1)
    ∃ k n m u, l ≤ k ∧ N < n ∧ 3^k ∣ n ∧ n+1 = 2^k*m ∧ m%2=1 ∧
      0 < u ∧ u < n ∧ shortIter 1 u = shortIter (k+l) n ∧
      ∀ t, t ≤ k+l → n ≤ shortIter t n := by
  let l := 2*(j+1)
  have hl : 0 < l := by dsimp [l]; omega
  obtain ⟨k, hkl, hlow, hhigh⟩ := window l hl
  obtain ⟨n,m,y,hnN,h3,hn,hm,hpeak⟩ :=
    Adaptive.mixed_cylinder k l 1 (N + 2^k*(2*2^l+3)) hl rfl
  have hlarge : 2*2^l < m := by
    apply Nat.lt_of_not_ge
    intro h
    have e := Nat.mul_le_mul_left (2^k) (Nat.le_trans h (by omega : 2*2^l ≤ 2*2^l+3))
    omega
  have hd : 0 < 2^l := Nat.pow_pos (by decide)
  obtain ⟨hy,hu⟩ := window_order hd hlow hhigh hlarge hn hpeak
  have hk : 0 < k := by omega
  have ha : 3^k%3 = 0 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    simp [Nat.pow_succ]
  have hy3 : y%3 = 2 := by
    have z := congrArg (·%3) hpeak
    have z' : 2^l % 3 = 1 := even_mod (j+1)
    rw [Nat.mul_mod, ha, Nat.zero_mul, Nat.zero_mod, Nat.add_mod,
      Nat.mul_mod (2^l), z', Nat.one_mul] at z
    omega
  let u := (2*y-1)/3
  have hmin : 1 < n := by
    have := Nat.le_mul_of_pos_left (2*2^l+3) (Nat.pow_pos (by decide : 0<2) (n := k))
    omega
  have ur : u%2 = 1 ∧ short u = y := by
    dsimp [u]
    unfold short
    split <;> omega
  have ht := Adaptive.block_endpoint hn hpeak
  refine ⟨k,n,m,u,hkl,by omega,h3,hn,hm,by dsimp [u]; omega,by dsimp [u]; omega,
    ur.2.trans ht.symm,?_⟩
  intro t hbound
  by_cases htk : t ≤ k
  · exact all_odd_prefix k n ⟨m,hn⟩ t htk
  · let e := t-k
    have hsplit : l = e+(l-e) := by dsimp [e]; omega
    have hp : 3^k*m = 1+2^e*(2^(l-e)*y) := by
      conv => lhs; rw [hpeak,hsplit,Nat.pow_add]
      rw [Nat.mul_assoc]
    have htime : t=k+e := by dsimp [e]; omega
    rw [htime,Adaptive.block_endpoint hn hp]
    exact Nat.le_trans hy (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))

#print axioms adaptive_join_before_drop

end Collatz.Wave2.PreDrop

namespace Collatz.Wave2.SecondBarrier

open Collatz.Wave1.ReverseTree

/-- The CRT makes an initial three odd steps, one even step and H further
odd steps compatible with arbitrary ternary divisibility and seed size. -/
theorem three_run_seed (H d N : Nat) :
    ∃ n, N < n ∧ 3^d ∣ n ∧ n%16 = 7 ∧
      ∀ r, r ≤ H → 2^(r+4)*(shortIter (r+4) n+1) = 3^r*(27*n+35) := by
  let D := 2^(H+1)
  have hD : D = 2^H*2 := Nat.pow_succ ..
  have hp : 0 < 2^H := Nat.pow_pos (by decide)
  obtain ⟨n,m,z,hN,hd,hn,hm,hx⟩ := Adaptive.mixed_cylinder_independent
    3 d (H+2) (D-1) N (by omega) (by omega)
  have hx' : 27*m+1 = 2^H*(2*(2*z+1)) := by
    change 27*m = D-1 + 2^(H+2)*z at hx
    rw [Nat.pow_succ] at hx
    change 27*m = D-1+D*2*z at hx
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] <;> grind
  let y := (27*m-1)/2
  have hb : 27*m = 1+2^1*y := by
    dsimp [y]
    omega
  have hy : y+1 = 2^H*(2*z+1) := by
    have h : 2^H*(2*(2*z+1)) = 2*(2^H*(2*z+1)) := by ac_rfl
    omega
  have he : shortIter 4 n = y := Adaptive.block_endpoint hn hb
  refine ⟨n,hN,hd,by change n+1=8*m at hn; omega,?_⟩
  intro r hr
  let q := 2^(H-r)*(2*z+1)
  have hqr : y+1 = 2^r*q := by
    dsimp [q]
    rw [← Nat.mul_assoc, ← Nat.pow_add, show r+(H-r)=H by omega,hy]
  have hqrpos : 0 < q := by dsimp [q]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have hc := Adaptive.climb hqr
  have hpos := Nat.mul_pos (Nat.pow_pos (by decide : 0<3) : 0<3^r) hqrpos
  have e : shortIter r y+1 = 3^r*q := by omega
  have e' : 2^r*(shortIter r y+1) = 3^r*(y+1) := by rw [e,hqr]; ac_rfl
  have hy' : 16*(y+1) = 27*n+35 := by change n+1=8*m at hn; omega
  have hclock : shortIter (r+4) n = shortIter r y := by
    rw [Nat.add_comm, Adaptive.append_short, he]
  rw [hclock, Nat.pow_add, show 2^4=16 by decide, ←hy']
  calc
    _ = 16*(2^r*(shortIter r y+1)) := by ac_rfl
    _ = _ := by rw [e']; ac_rfl

private def canonicalEndpoint (n : Nat) := if n%2=0 then n/2 else n

private theorem align (s n : Nat) : ∃ i, i ≤ s+1 ∧ shortIter i n = canonicalEndpoint (iter s n) := by
  induction s using Nat.strongRecOn generalizing n with
  | ind s ih =>
    cases s with
    | zero =>
      by_cases h : n%2=0
      · exact ⟨1,by decide,by simp [canonicalEndpoint,short,shortIter,iter,h]⟩
      · exact ⟨0,by decide,by simp [canonicalEndpoint,shortIter,iter,h]⟩
    | succ s =>
      by_cases h : n%2=0
      · obtain ⟨i,hi,he⟩ := ih s (by omega) (short n)
        exact ⟨i+1,by omega,by simpa [shortIter,iter,short,step,h] using he⟩
      · have h2 : (3*n+1)%2=0 := by omega
        cases s with
        | zero => exact ⟨1,by decide,by simp [iter,shortIter,short,canonicalEndpoint,step,h,h2]⟩
        | succ s =>
          obtain ⟨i,hi,he⟩ := ih s (by omega) (short n)
          exact ⟨i+1,by omega,by simpa [shortIter,iter,short,step,h,h2] using he⟩

private def count : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, n => count t n + (if shortIter t n % 2 = 0 then 0 else 1)

private abbrev W (t n : Nat) := 3^count t n

private theorem appendS (a b n : Nat) :
    shortIter (a+b) n = shortIter b (shortIter a n) := by
  induction a generalizing n with
  | zero => simp [shortIter]
  | succ a ih => simpa [Nat.succ_add,shortIter] using ih (short n)

private theorem snoc (t n : Nat) :
    shortIter (t+1) n = short (shortIter t n) := by simpa [shortIter] using appendS t 1 n

private theorem count_append (a b n : Nat) :
    count (a+b) n = count a n + count b (shortIter a n) := by
  induction b with
  | zero => simp [count]
  | succ b ih => simp [count,ih,appendS,Nat.add_assoc]

private theorem count_bound (t n : Nat) : count t n ≤ t := by
  induction t with
  | zero => simp [count]
  | succ t ih => unfold count; split <;> omega

private theorem W_dvd (t n : Nat) : W t n ∣ 3^t :=
  Nat.pow_dvd_pow 3 (count_bound t n)

private theorem shifted (t n : Nat) :
    W t n*(n+1) ≤ 2^t*(shortIter t n+1) ∧
      3*(2^t*(shortIter t n+1)) ≤ 3*(W t n*(n+1)) + 3^t := by
  induction t with
  | zero => simp [W,count,shortIter]
  | succ t ih =>
    let z := shortIter t n
    have hp : 0 < 2^t := Nat.pow_pos (by decide)
    have h2' : 2^t ≤ 2*3^t/3 ∨ t=0 := by
      cases t with
      | zero => exact Or.inr rfl
      | succ t =>
        left
        have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) t
        rw [Nat.pow_succ,Nat.pow_succ]
        omega
    rw [snoc]
    change W (t+1) n*(n+1) ≤ 2^(t+1)*(short z+1) ∧
      3*(2^(t+1)*(short z+1)) ≤ 3*(W (t+1) n*(n+1))+3^(t+1)
    rw [Nat.pow_succ 2,Nat.mul_assoc,Nat.pow_succ 3]
    by_cases he : shortIter t n%2=0
    · have hw : W (t+1) n = W t n := by simp [W,count,he]
      have hz : 2*(short z+1) = z+1+1 := by simp [short,z,he]; omega
      rw [hw,hz,Nat.mul_add (2^t) (z+1) 1,Nat.mul_one]
      change W t n*(n+1) ≤ 2^t*(z+1) ∧
        3*(2^t*(z+1)) ≤ 3*(W t n*(n+1))+3^t at ih
      rcases h2' with h | rfl
      · omega
      · simp [z,shortIter,W,count]; omega
    · have hw : W (t+1) n = 3*W t n := by simp [W,count,he,Nat.pow_succ,Nat.mul_comm]
      have hz : 2*(short z+1) = 3*(z+1) := by simp [short,z,he]; omega
      rw [hw,hz, Nat.mul_left_comm (2^t) 3,Nat.mul_assoc 3 (W t n)]
      change W t n*(n+1) ≤ 2^t*(z+1) ∧
        3*(2^t*(z+1)) ≤ 3*(W t n*(n+1))+3^t at ih
      omega

private theorem halving (p b : Nat) : shortIter p (2^p*b) = b := by
  induction p generalizing b with
  | zero => simp [shortIter]
  | succ p ih =>
    rw [Nat.pow_succ,Nat.mul_right_comm,shortIter]
    simpa [short] using ih b

private theorem even_count (p b : Nat) : count p (2^p*b) = 0 := by
  induction p generalizing b with
  | zero => rfl
  | succ p ih =>
    simp only [count,Nat.pow_succ,Nat.mul_assoc,ih,halving,Nat.mul_mod_right,
      ite_true,Nat.add_zero]

private theorem block (p x b : Nat) (hx : x < 2^p*b) : shortIter p x < W p x*b := by
  induction p generalizing x b with
  | zero => simpa [shortIter,W,count] using hx
  | succ p ih =>
    let f := if x%2=0 then 1 else 3
    have hw : W (p+1) x = f * W p (short x) := by
      rw [show p+1=1+p by omega]
      simp only [W,count_append,Nat.pow_add]
      by_cases hx : x%2=0 <;> simp [count,shortIter,f,hx]
    have hs : short x < 2^p*(f*b) := by
      rw [Nat.pow_succ,Nat.mul_right_comm (2^p) 2 b,Nat.mul_comm (2^p*b) 2] at hx
      have ha : 2^p*(f*b)=f*(2^p*b) := by ac_rfl
      rw [ha]; simp [short,f]; split <;> omega
    rw [shortIter,hw,Nat.mul_comm f,Nat.mul_assoc]
    exact ih _ _ hs

private theorem aligned_bounds (n z r q : Nat) (hq : n = W (r+4) z*q)
    (hy : 2^(r+4)*(shortIter (r+4) z+1)=3^r*(27*n+35)) :
    (27*3^r)*q ≤ z ∧ W (r+4) z*(z+1) ≤ (27*3^r)*n+35*3^r := by
  let b := 3^r
  let w := W (r+4) z
  obtain ⟨hl,hu⟩ := shifted (r+4) z
  rw [hy] at hl hu
  have hb : 0<b := Nat.pow_pos (by decide)
  have hw : 0<w := Nat.pow_pos (by decide)
  have hpow : 3^(r+4)=81*b := by rw [Nat.pow_add]; dsimp [b]; omega
  have hval : 3^r*(27*n+35)=(27*b)*n+35*b := by dsimp [b]; grind
  rw [hval,hpow] at hu
  rw [hval] at hl
  refine ⟨?_,hl⟩
  by_cases h : (27*b)*q ≤ z
  · exact h
  · have hc := Nat.mul_le_mul_left w (show z+1 ≤ (27*b)*q by omega)
    have hh : w*((27*b)*q)=(27*b)*n := by rw [hq]; ac_rfl
    rw [hh] at hc
    change w*(z+1) ≤ _ at hc
    change 3*((27*b)*n+35*b) ≤ 3*(w*(z+1))+81*b at hu
    omega

private theorem pow_split (a r : Nat) :
    3^a ≤ 3^r ∨ 3^(r+1) ≤ 3^a := by
  by_cases h : a ≤ r
  · exact Or.inl (Nat.pow_le_pow_right (by decide) h)
  · exact Or.inr (Nat.pow_le_pow_right (by decide) (by omega))

private theorem cube_dominates (d : Nat) (hd : 3 ≤ d) : 3*2^d ≤ 3^d := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hd
  induction p with
  | zero => decide
  | succ p ih => rw [Nat.add_succ,Nat.pow_succ,Nat.pow_succ]; omega

private theorem shorter (n m s d r : Nat) (ht : r+4=d+s) (hn : n%4=3)
    (hd : 3^s ∣ n) (hy : 2^(r+4)*(shortIter s m+1)=3^r*(27*n+35)) : n ≤ m := by
  by_cases hnm : n ≤ m
  · exact hnm
  let u := 2^d*m
  let w := W s m
  let b := 3^r
  have hb : 0<b := Nat.pow_pos (by decide)
  have hw : 0<w := Nat.pow_pos (by decide)
  have hau : shortIter (r+4) u = shortIter s m := by rw [ht,appendS,halving]
  have haw : W (r+4) u = w := by
    simp only [W,ht,count_append,u,even_count,halving,Nat.zero_add,w]
  obtain ⟨q,hq⟩ := Nat.dvd_trans (W_dvd s m) hd
  change n=w*q at hq
  obtain ⟨lo,up⟩ := aligned_bounds n u r q (by rwa [haw]) (by rwa [hau])
  rw [haw] at up
  change (27*b)*q ≤ u at lo
  change w*(u+1) ≤ (27*b)*n+35*b at up
  have hmul : w*((27*b)*q)=(27*b)*n := by rw [hq]; ac_rfl
  have hlim : w ≤ 35*b := by
    have := Nat.mul_le_mul_left w (Nat.succ_le_succ lo)
    rw [Nat.mul_succ w ((27*b)*q),hmul] at this
    change (27*b)*n+w ≤ w*(u+1) at this
    omega
  have hratio : (27*b) < 2^d*w := by
    apply Nat.lt_of_mul_lt_mul_right (a:=q)
    have hsmall := Nat.mul_lt_mul_of_pos_left (show m<n by omega)
      (Nat.pow_pos (by decide : 0<2) : 0<2^d)
    rw [Nat.mul_assoc (2^d) w q,← hq]
    exact Nat.lt_of_le_of_lt lo hsmall
  have hwb : w ≤ 3^s := Nat.pow_le_pow_right (by decide) (count_bound s m)
  by_cases hD : 3 ≤ d
  · have hcomp := Nat.mul_le_mul_right w (cube_dominates d hD)
    have hprod := Nat.mul_le_mul_left (3^d) hwb
    have hh : 3^d*3^s=81*b := by rw [← Nat.pow_add,← ht,Nat.pow_add]; dsimp [b]; omega
    rw [hh] at hprod
    rw [Nat.mul_assoc] at hcomp
    omega
  have htrip : w ≤ 27*b := by
    rcases pow_split (count s m) (r+3) with h | h
    · change 3^(count s m) ≤ 27*3^r; rw [Nat.pow_add] at h; omega
    · change 3^(r+3+1) ≤ w at h
      rw [show r+3+1=r+4 by omega,Nat.pow_add] at h
      change w ≤ 27*3^r; change w ≤ 35*3^r at hlim; omega
  rcases (show d=0 ∨ d=1 ∨ d=2 by omega) with rfl | rfl | rfl
  · simp at hratio; omega
  · simp at hratio
    have hwEq : w=27*b := by
      rcases pow_split (count s m) (r+2) with h | h
      · change w ≤ 3^(r+2) at h
        rw [Nat.pow_add] at h
        change 27*3^r < 2*w at hratio
        omega
      · change 3^(r+2+1) ≤ w at h
        rw [show r+2+1=r+3 by omega,Nat.pow_add] at h
        change w ≤ 27*3^r at htrip; change w=27*3^r; omega
    rw [← hwEq] at lo up
    rw [← hq] at lo
    have hgap : u < n+1 := by
      by_cases h : n+1 ≤ u
      · have hh := Nat.mul_le_mul_left w (show n+2 ≤ u+1 by omega)
        rw [Nat.mul_add] at hh
        omega
      · omega
    dsimp [u] at lo hgap
    omega
  · have hs2 : s=r+2 := by omega
    rw [hs2,Nat.pow_add] at hwb
    have hwEq : w=9*b := by
      rcases pow_split (count s m) (r+1) with h | h
      · change w ≤ 3^(r+1) at h
        rw [Nat.pow_add] at h
        change 27*3^r < 4*w at hratio
        omega
      · change 3^(r+1+1) ≤ w at h
        rw [show r+1+1=r+2 by omega,Nat.pow_add] at h
        change w=9*3^r; omega
    have hw3 : 27*b=3*w := by omega
    have hlo : 3*n ≤ u := by rw [hq]; rw [hw3,Nat.mul_assoc] at lo; exact lo
    have hgap : u < 3*n+3 := by
      by_cases h : 3*n+3 ≤ u
      · have hh := Nat.mul_le_mul_left w (show 3*n+4 ≤ u+1 by omega)
        have hi : w*(3*n)=(27*b)*n := by rw [hw3]; ac_rfl
        rw [Nat.mul_add,hi] at hh
        omega
      · omega
    dsimp [u] at hlo hgap
    omega

private theorem longer (n m d r : Nat) (hn : n%4=3) (hd : 3^(d+(r+4)) ∣ n)
    (ht : 3^(r+4) ∣ n) (hy : 2^(r+4)*(shortIter (d+(r+4)) m+1)=3^r*(27*n+35)) :
    n ≤ m := by
  by_cases hnm : n ≤ m
  · exact hnm
  let z := shortIter d m
  let a := W d m
  let w := W (r+4) z
  let b := 3^r
  let c := 2^d*b
  have hb : 0 < b := Nat.pow_pos (by decide)
  have hwpos : 0 < a*w := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hw : W (d+(r+4)) m = a*w := by simp [W,count_append,Nat.pow_add,a,w,z]
  obtain ⟨q,hq⟩ := Nat.dvd_trans (W_dvd (d+(r+4)) m) hd
  rw [hw] at hq
  have hqz : n=w*(a*q) := by rw [hq]; ac_rfl
  have hy' : 2^(r+4)*(shortIter (r+4) z+1)=3^r*(27*n+35) := by
    rwa [appendS] at hy
  obtain ⟨hz,_⟩ := aligned_bounds n z r (a*q) hqz hy'
  have hzm : a*((27*b)*q) ≤ shortIter d m := by
    change (27*b)*(a*q) ≤ z at hz
    rw [show a*((27*b)*q) = (27*b)*(a*q) by ac_rfl]
    exact hz
  have hlow : 2^d*((27*b)*q) ≤ m := by
    by_cases h : m < 2^d*((27*b)*q)
    · have hh := block d m _ h
      exact False.elim (Nat.not_lt_of_ge hzm hh)
    · omega
  have hbase : (27*c)*q=2^d*((27*b)*q) := by dsimp [c]; ac_rfl
  rw [← hbase] at hlow
  have hcoef : 27*c < a*w :=
    Nat.lt_of_mul_lt_mul_right (a:=q) (by rw [← hq]; omega)
  have hu := (shifted (d+(r+4)) m).1
  rw [Nat.pow_add,Nat.mul_assoc,hy,hw] at hu
  have hid : 2^d*(3^r*(27*n+35))=(27*c)*n+35*c := by dsimp [c,b]; grind
  rw [hid] at hu
  have hmul : (a*w)*((27*c)*q)=(27*c)*n := by rw [hq]; ac_rfl
  have heq : m=(27*c)*q := by
    by_cases h : (27*c)*q < m
    · have hh := Nat.mul_le_mul_left (a*w) (show (27*c)*q+2 ≤ m+1 by omega)
      rw [Nat.mul_add,hmul] at hh
      omega
    · omega
  have hrep : m = 2^d*((27*b)*q) := heq.trans hbase
  have hsame : 2^(r+4)*(shortIter (r+4) ((27*b)*q)+1) = 3^r*(27*n+35) := by
    change 2^(r+4)*(shortIter (r+4) (shortIter d m)+1)=_ at hy'
    rwa [hrep,halving] at hy'
  have h := shorter n ((27*b)*q) (r+4) 0 r (by omega) hn ht hsame
  have hsmall := Nat.mul_le_mul_right ((27*b)*q) (Nat.pow_pos (by decide : 0<2) : 0<2^d)
  rw [← hrep] at hsmall
  simp at hsmall
  omega

/-- For the OOO E O^r target a sufficiently high ternary divisibility at
the initial seed rules out every smaller incoming trajectory of length s. -/
theorem no_join (n m s r : Nat) (hn : n % 4 = 3) (hs : 3^s ∣ n) (ht : 3^(r+4) ∣ n)
    (hword : 2^(r+4)*(shortIter (r+4) n+1)=3^r*(27*n+35))
    (he : shortIter s m=shortIter (r+4) n) : n ≤ m := by
  rw [← he] at hword
  by_cases h : s ≤ r+4
  · exact shorter n m s (r+4-s) r (by omega) hn hs hword
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show r+4 ≤ s by omega)
    rw [Nat.add_comm] at hd
    subst s
    exact longer n m d r hn hs ht hword

/-- Even on the single exact stratum v₂(n+1)=3, every shortcut joining horizon
fails at arbitrarily large seeds with prescribed high ternary divisibility. -/
theorem no_uniform_horizon_at_three (H N : Nat) :
    ∃ n, N < n ∧ n%16=7 ∧ 3^(H+3) ∣ n ∧ ∀ m s t, s ≤ H → t ≤ H →
      shortIter s m = shortIter t n → n ≤ m := by
  obtain ⟨n,hN,hd,hr,hw⟩ := three_run_seed H (H+3) N
  refine ⟨n,hN,hr,hd,?_⟩
  intro m s t hs ht he
  have ds := Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega : s≤H+3)) hd
  by_cases hsmall : t ≤ 3
  · have h8 : 2^3 ∣ n+1 := (Nat.dvd_iff_mod_eq_zero).mpr (by omega)
    exact mixed_barrier n m s t (Nat.dvd_trans (Nat.pow_dvd_pow 2 hsmall) h8) ds he
  · let r := t-4
    have htime : t=r+4 := by dsimp [r]; omega
    rw [htime] at he
    exact no_join n m s r (by omega) ds
      (Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega : r+4≤H+3)) hd) (hw r (by omega)) he

/-- Standard-clock version. This rules out every finite budget that depends
only on v₂(n+1), even when the two clocks and smaller seed are chosen freely. -/
theorem no_standard_horizon_at_three (H N : Nat) :
    ∃ n, N < n ∧ n%16=7 ∧ 3^(H+4) ∣ n ∧ ∀ m s t, s ≤ H → t ≤ H →
      iter s m = iter t n → n ≤ m := by
  obtain ⟨n,hN,hr,hd,h⟩ := no_uniform_horizon_at_three (H+1) N
  refine ⟨n,hN,hr,hd,?_⟩
  intro m s t hs ht he
  obtain ⟨i,hi,hmi⟩ := align s m
  obtain ⟨j,hj,hnj⟩ := align t n
  rw [he] at hmi
  exact h m i j (by omega) (by omega) (hmi.trans hnj.symm)

#print axioms three_run_seed
#print axioms no_join
#print axioms no_uniform_horizon_at_three
#print axioms no_standard_horizon_at_three

end Collatz.Wave2.SecondBarrier

namespace Collatz.Wave2.Sieve

open Collatz.Wave1.ReverseTree

/-- The multiplier of the affine endpoint on a dyadic cylinder. -/
def gain : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, n => gain k (short n) * (if n % 2 = 0 then 1 else 3)

private theorem translate (k r q : Nat) :
    shortIter k (r + 2 ^ k * q) = shortIter k r + gain k r * q := by
  induction k generalizing r q with
  | zero => simp [shortIter, gain]
  | succ k ih =>
    let f := if r % 2 = 0 then 1 else 3
    have hs : short (r + 2 ^ (k + 1) * q) = short r + 2 ^ k * (f * q) := by
      rw [Nat.pow_add_one', Nat.mul_assoc]
      have e : (r + 2 * (2 ^ k * q)) % 2 = r % 2 := by omega
      simp only [f, short, e]
      split
      · simp only [Nat.one_mul]; omega
      · rw [Nat.mul_left_comm (2 ^ k) 3]; omega
    simp only [shortIter, hs, ih, gain, Nat.mul_assoc, f]

def minusShort (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3*n-1)/2

def minusIter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => minusIter k (minusShort n)

/-- A reflected pair on complementary residues has an endpoint sum equal to
the plus cylinder's multiplier times the number of blocks. -/
theorem reflected_sum (k r u a : Nat) (h : r + u = 2 ^ k * a) :
    shortIter k r + minusIter k u = gain k r * a := by
  induction k generalizing r u a with
  | zero => simpa [shortIter, minusIter, gain] using h
  | succ k ih =>
    let f := if r % 2 = 0 then 1 else 3
    have e : short r + minusShort u = 2 ^ k * (f * a) := by
      rw [Nat.pow_add_one', Nat.mul_assoc] at h
      simp only [short, minusShort, f]
      split <;> split <;> simp only [Nat.one_mul, Nat.mul_left_comm (2^k) 3] <;> omega
    simpa [shortIter, minusIter, gain, f, Nat.mul_assoc] using ih _ _ _ e

/-- Reflection preserves affine collisions at all block heights and reverses
the order of the two residues that determines which participant is eliminated. -/
theorem reflected_merge (k x y : Nat) (hxy : x < y) (hy : y < 2 ^ k)
    (he : shortIter k x = shortIter k y) (hg : gain k x = gain k y) (q : Nat) :
    2^k - y < 2^k - x ∧
      minusIter k ((2^k-y) + 2^k*q) = minusIter k ((2^k-x) + 2^k*q) := by
  have hx := reflected_sum k x ((2^k-x) + 2^k*q) (q+1) (by rw [Nat.mul_succ]; omega)
  have hy' := reflected_sum k y ((2^k-y) + 2^k*q) (q+1) (by rw [Nat.mul_succ]; omega)
  rw [he, hg] at hx
  omega

private theorem joinEq {n m i j : Nat} (hm : 0 < m) (hlt : m < n)
    (he : shortIter i n = shortIter j m) : JoinsSmaller n := by
  obtain ⟨a, _, ha⟩ := shortIter_standard i n
  obtain ⟨b, _, hb⟩ := shortIter_standard j m
  exact ⟨m, hm, hlt, a, b, ha.symm.trans (he.trans hb)⟩

private theorem shortPos {n : Nat} (hn : 0 < n) (i : Nat) : 0 < shortIter i n := by
  induction i generalizing n with
  | zero => exact hn
  | succ i ih => apply ih; unfold short; split <;> omega

private def drops12 (r : Nat) := classify ⟨r,4096⟩ 12 ⟨r,4096⟩ == some true

private def neighbor12 (r : Nat) : Bool := decide
  (1 < r ∧ shortIter 12 r = shortIter 12 (r-1) ∧ gain 12 r = gain 12 (r-1))

private def lifts12 : List Nat :=
  (List.range 16).flatMap fun j => residual8.map fun r => r + 256*j

/-- Refine the Wave 1 sieve by four bits, test for a strict drop through step
12, then compare the two adjacent endpoint functions. -/
def residual12 : List Nat := lifts12.filter fun r => !(drops12 r || neighbor12 r)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem residual12_count : residual12.length = 182 := by decide

private theorem memberLift {n : Nat} (h : n % 256 ∈ residual8) : n % 4096 ∈ lifts12 := by
  apply List.mem_flatMap.mpr
  exact ⟨n%4096/256, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨n%256, h, by omega⟩⟩

private theorem checkedJoin {n : Nat} (hn : 1 < n)
    (hr : n % 256 ∈ residual8) (h : n % 4096 ∉ residual12) : JoinsSmaller n := by
  let r := n % 4096
  let q := n / 4096
  have hrepr : r + 4096 * q = n := Nat.mod_add_div _ _
  have hel : drops12 r = true ∨ neighbor12 r = true := by
    by_cases hd : drops12 r = true
    · exact Or.inl hd
    by_cases hm : neighbor12 r = true
    · exact Or.inr hm
    exact False.elim (h (List.mem_filter.mpr ⟨memberLift hr, by change (!(drops12 r || neighbor12 r)) = true; simp_all⟩))
  rcases hel with hd | hm
  · have hc : classify ⟨r,4096⟩ 12 ⟨r,4096⟩ = some true := by simpa [drops12] using hd
    obtain ⟨i, _, hlt⟩ := (classify_sound _ _ 12 q true hc).mpr rfl
    change shortIter i (r+4096*q) < r+4096*q at hlt
    rw [hrepr] at hlt
    exact joinEq (shortPos (by omega) i) hlt (show shortIter i n = shortIter 0 _ from rfl)
  · obtain ⟨hp, ha, hg⟩ : 1 < r ∧ shortIter 12 r = shortIter 12 (r-1) ∧
        gain 12 r = gain 12 (r-1) := by simpa [neighbor12] using hm
    have hx := translate 12 r q
    have hy := translate 12 (r-1) q
    have hp2 : 2^12 = 4096 := rfl
    rw [hp2, hrepr, ha, hg] at hx
    rw [hp2] at hy
    exact joinEq (i := 12) (j := 12) (by omega) (by omega) (hx.trans hy.symm)

/-- One odd inverse, or an even inverse followed by two odd inverses, gives
a smaller seed on these two ternary conditions. -/
theorem ternary_unequal_join {n : Nat} (hn : 1 < n) (h : n % 3 = 2 ∨ n % 9 = 4) :
    JoinsSmaller n := by
  rcases h with h | h
  · let t := n/3
    have hn' : n = 3*t+2 := by dsimp [t]; omega
    apply joinEq (m := 2*t+1) (i := 0) (j := 1) (by omega) (by omega)
    simp only [shortIter, short]
    split <;> omega
  · let t := n/9
    have hn' : n = 9*t+4 := by dsimp [t]; omega
    apply joinEq (m := 8*t+3) (i := 0) (j := 3) (by omega) (by omega)
    simp only [shortIter, short]
    split <;> split <;> split <;> omega

theorem conjecture_iff_joint12 : Conjecture ↔ ∀ n, 1 < n → n%4096 ∈ residual12 →
    n%3 ≠ 2 → n%9 ≠ 4 → JoinsSmaller n := by
  constructor
  · exact fun h n hn _ _ _ => conjecture_iff_joins_smaller.mp h n hn
  · intro h
    apply conjecture_iff_residual8.mpr
    intro n hn h8
    by_cases hd : n%4096 ∈ residual12
    · by_cases ht : n%3 = 2 ∨ n%9 = 4
      · exact ternary_unequal_join hn ht
      · exact h n hn hd (fun a => ht (Or.inl a)) (fun a => ht (Or.inr a))
    · exact checkedJoin hn h8 hd

private theorem splitPower {k j : Nat} (h : j ≤ k) : 2^k = 2^j * 2^(k-j) := by
  rw [← Nat.pow_add]
  congr 1
  omega

private theorem plusPrefix {k j : Nat} (h : j ≤ k) (r q : Nat) :
    shortIter j (r+2^k*q) = shortIter j r + (gain j r * 2^(k-j))*q := by
  rw [splitPower h, Nat.mul_assoc, translate, Nat.mul_assoc]

private theorem minusPrefix {k j : Nat} (h : j ≤ k) {r : Nat} (hr : r ≤ 2^k) (q : Nat) :
    minusIter j (r+2^k*q) = minusIter j r + (gain j (2^k-r) * 2^(k-j))*q := by
  have h1 := reflected_sum j (2^k-r) (r+2^k*q) (2^(k-j)*(q+1)) (by
    rw [← Nat.mul_assoc, ← splitPower h, Nat.mul_succ]; omega)
  have h0 := reflected_sum j (2^k-r) r (2^(k-j)) (by rw [← splitPower h]; omega)
  rw [Nat.mul_succ, Nat.mul_add, ← Nat.mul_assoc] at h1
  omega

theorem depth_three_reflection (q : Nat) :
    shortIter 3 (5+8*q) = 2+3*q ∧ shortIter 3 (4+8*q) = 2+3*q ∧
    minusIter 3 (3+8*q) = 1+3*q ∧ minusIter 3 (4+8*q) = 1+3*q ∧
    minusShort (4+8*q) < 4+8*q := by
  refine ⟨translate 3 5 q, translate 3 4 q, ?_, ?_, ?_⟩
  · exact minusPrefix (k := 3) (j := 3) (by decide) (r := 3) (by decide) q
  · exact minusPrefix (k := 3) (j := 3) (by decide) (r := 4) (by decide) q
  · unfold minusShort; split <;> omega

/-- The larger plus seed survives six steps. Its reflected partner that is
larger in the minus pair is even and drops on the first step. -/
theorem depth_six_reflection (q : Nat) :
    shortIter 6 (15+64*q) = 20+81*q ∧ shortIter 6 (14+64*q) = 20+81*q ∧
    (∀ j ≤ 6, 15+64*q ≤ shortIter j (15+64*q)) ∧
    minusIter 6 (49+64*q) = 61+81*q ∧ minusIter 6 (50+64*q) = 61+81*q ∧
    minusShort (50+64*q) < 50+64*q := by
  refine ⟨translate 6 15 q, translate 6 14 q, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hc : ∀ i : Fin 7, 15 ≤ shortIter i 15 ∧ 64 ≤ gain i 15 * 2^(6-i.val) := by decide
    obtain ⟨hb, hs⟩ := hc ⟨j, by omega⟩
    exact (plusPrefix hj 15 q) ▸ Nat.add_le_add hb (Nat.mul_le_mul_right q hs)
  · exact minusPrefix (k := 6) (j := 6) (by decide) (r := 49) (by decide) q
  · exact minusPrefix (k := 6) (j := 6) (by decide) (r := 50) (by decide) q
  · unfold minusShort; split <;> omega

/-- A minus-sign collision which removes a genuine depth-29 survivor on the
entire indicated cylinder. The exclusion at all smaller depths is proved in
`no_effective_minus_before_twenty_nine` below. -/
theorem depth_twenty_nine_minus (q : Nat) :
    minusIter 29 (282858841+2^29*q) = 612355633+3^19*q ∧
    minusIter 29 (282858839+2^29*q) = 612355633+3^19*q ∧
    ∀ j ≤ 29, 282858841+2^29*q ≤ minusIter j (282858841+2^29*q) := by
  refine ⟨?_, ?_, ?_⟩
  · exact minusPrefix (k := 29) (j := 29) (by decide) (r := 282858841) (by decide) q
  · exact minusPrefix (k := 29) (j := 29) (by decide) (r := 282858839) (by decide) q
  · intro j hj
    have hc : ∀ i : Fin 30, 282858841 ≤ minusIter i 282858841 ∧
        2^29 ≤ gain i (2^29-282858841) * 2^(29-i.val) := by decide
    obtain ⟨hb, hs⟩ := hc ⟨j, by omega⟩
    exact (minusPrefix hj (r := 282858841) (by decide) q) ▸ Nat.add_le_add hb (Nat.mul_le_mul_right q hs)

/-- Five ternary residues survive the two explicit inverse joins. -/
def ternaryResidual : List Nat := [0,1,3,6,7]

theorem ternary_residual_exact (n : Nat) :
    n%9 ∈ ternaryResidual ↔ n%3 ≠ 2 ∧ n%9 ≠ 4 := by
  simp only [ternaryResidual, List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- The Chinese remainder index of a dyadic/ternary pair. -/
def jointIndex (r t : Nat) : Nat := r + 4096*((t+9-r%9)%9)

theorem jointIndex_spec {r t : Nat} (hr : r < 4096) (ht : t < 9) :
    jointIndex r t < 36864 ∧ jointIndex r t % 4096 = r ∧ jointIndex r t % 9 = t := by
  unfold jointIndex
  omega

theorem jointIndex_unique (n : Nat) :
    jointIndex (n%4096) (n%9) = n%36864 := by unfold jointIndex; omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem joint_residual_count :
    residual12.Nodup ∧ residual12.all (· < 4096) = true ∧
      ternaryResidual.Nodup ∧ ternaryResidual.all (· < 9) = true ∧
      residual12.length * ternaryResidual.length = 910 ∧
      residual12.length < 16 * residual8.length := by decide

/-- A uniform same-block collision requires both endpoint and slope equality. -/
theorem same_block_iff (k x y : Nat) :
    (∀ q, shortIter k (x+2^k*q) = shortIter k (y+2^k*q)) ↔
      shortIter k x = shortIter k y ∧ gain k x = gain k y := by
  constructor
  · intro h
    have hz := h 0
    simp only [Nat.mul_zero, Nat.add_zero] at hz
    have ho := h 1
    rw [translate, translate, hz, Nat.mul_one, Nat.mul_one] at ho
    omega
  · rintro ⟨he,hg⟩ q
    rw [translate, translate, he, hg]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem before_six_checked :
    ∀ k : Fin 6, ∀ y : Fin 32, ∀ x : Fin 32, x.val < y.val → y.val < 2^k.val →
      shortIter k.val x.val = shortIter k.val y.val → gain k.val x.val = gain k.val y.val →
      classify ⟨y.val,2^k.val⟩ k.val ⟨y.val,2^k.val⟩ = some true := by decide

/-- Through step five, every larger member of a uniform same-block plus
collision already drops on every lift. -/
theorem no_effective_plus_before_six {k x y : Nat} (hk : k < 6) (hxy : x < y)
    (hy : y < 2^k) (hm : ∀ a, shortIter k (x+2^k*a) = shortIter k (y+2^k*a)) (q : Nat) :
    ∃ j ≤ k, shortIter j (y+2^k*q) < y+2^k*q := by
  have hb : 2^k ≤ 32 := Nat.pow_le_pow_right (by decide) (show k ≤ 5 by omega)
  obtain ⟨he,hg⟩ := (same_block_iff k x y).mp hm
  have ht := before_six_checked ⟨k,hk⟩ ⟨y,by omega⟩ ⟨x,by omega⟩ hxy hy he hg
  exact (classify_sound _ _ _ q _ ht).mpr rfl

private def mult (x : Nat) : Nat := if x%2=0 then 1 else 3
private theorem mult_pos (x : Nat) : 0 < mult x := by unfold mult; split <;> decide
private theorem twice_minus (x : Nat) :
    2 * minusShort x + x%2 = mult x * x := by
  unfold minusShort mult
  split <;> omega

private theorem minus_shift (x a q : Nat) :
    minusShort (x + 2*(a*q)) = minusShort x + (mult x*a)*q := by
  have hr : (x+2*(a*q))%2 = x%2 := by omega
  simp only [minusShort, mult, hr]
  split
  · simp only [Nat.one_mul]; omega
  · rw [Nat.mul_assoc]; omega

-- The scale P records elapsed dyadic depth.  a,b are the affine gains on
-- the larger and smaller trajectories.  At a surviving prefix, P ≤ a.
private def Hit : Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | 0, P, a, b, x, y => P ≤ a ∧ a = b ∧ x = y
  | k+1, P, a, b, x, y => P ≤ a ∧ Hit k (2*P) (mult x*a) (mult y*b) (minusShort x) (minusShort y)

private theorem hit_of_survival (k P a b x y N : Nat) (hp : 0 < N)
    (hc : P*x ≤ a*N) (hs : ∀ i ≤ k, N ≤ minusIter i x)
    (he : minusIter k x = minusIter k y)
    (hl : minusIter k (x+a*2^k) = minusIter k (y+b*2^k)) : Hit k P a b x y := by
  have hnx : N ≤ x := hs 0 (Nat.zero_le _)
  have hpa : P ≤ a := Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.mul_le_mul_left _ hnx) hc) hp
  cases k with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one, minusIter] at he hl
    exact ⟨hpa, by omega, he⟩
  | succ k =>
    apply And.intro hpa
    apply hit_of_survival k _ _ _ _ _ N hp
    · have hh := Nat.mul_le_mul_left P (show 2*minusShort x ≤ mult x*x by have := twice_minus x; omega)
      have hr := Nat.mul_le_mul_left (mult x) hc
      calc
        _ = P*(2*minusShort x) := by ac_rfl
        _ ≤ P*(mult x*x) := hh
        _ = mult x*(P*x) := by ac_rfl
        _ ≤ mult x*(a*N) := hr
        _ = _ := by ac_rfl
    · exact fun i hi => hs (i+1) (by omega)
    · exact he
    · change minusIter k (minusShort (x+a*2^(k+1))) = minusIter k (minusShort (y+b*2^(k+1))) at hl
      simp only [Nat.pow_add_one', Nat.mul_left_comm a 2, Nat.mul_left_comm b 2, minus_shift] at hl
      exact hl

/-- The affine endpoints have the form x+a*q and y+b*q. At scale P
the cross-multiplied remaining gap ignores the common q. The credit
2*P*b amortizes odd growth against the halvings needed to keep P ≤ a. -/
private def gapOK (R P a b x y : Nat) : Prop :=
  5*P*b*x ≤ 5*P*a*y + R*a*b + 2*P*b

private instance (R P a b x y : Nat) : Decidable (gapOK R P a b x y) := by unfold gapOK; infer_instance

private theorem gap_of_hit (k P a b x y : Nat) (h : Hit k P a b x y) : gapOK k P a b x y := by
  induction k generalizing P a b x y with
  | zero =>
    obtain ⟨_,rfl,rfl⟩ := h
    simp [gapOK]
  | succ k ih =>
    obtain ⟨hpa, hnext⟩ := h
    have hh := ih _ _ _ _ _ hnext
    unfold gapOK at hh ⊢
    have hcap : 2*P ≤ mult x*a := by cases k <;> exact hnext.1
    have hloss : 5*P*b*mult y*(x%2) + 4*P*b*mult y ≤
        mult x*a*(mult y*b) + 2*P*b*(mult x*mult y) := by
      by_cases hx : x%2=0
      · have ht := Nat.mul_le_mul_left (b*mult y) hcap
        simp only [mult, hx, ite_true, Nat.one_mul, Nat.mul_zero, Nat.zero_add] at *
        grind
      · have ho : x%2=1 := by omega
        have ht := Nat.mul_le_mul_left (3*b*mult y) hpa
        simp [ho, mult] at *
        grind
    have hx := congrArg (fun z => (5*P*b*mult y)*z) (twice_minus x)
    have hy := congrArg (fun z => (5*P*a*mult x)*z) (twice_minus y)
    have hpos : 0 < mult x*mult y := Nat.mul_pos (mult_pos x) (mult_pos y)
    apply Nat.le_of_mul_le_mul_left (c := mult x*mult y) _ hpos
    grind

private structure PairLine where
  x : Nat
  a : Nat
  y : Nat
  b : Nat

private def PairLine.next (s : PairLine) (h : Nat) : PairLine :=
  let x := s.x+s.a*h
  let y := s.y+s.b*h
  ⟨minusShort x, mult x*s.a, minusShort y, mult y*s.b⟩

private def exclude (R P : Nat) (s : PairLine) : Bool :=
  if P ≤ s.a ∧ gapOK R P s.a s.b s.x s.y then
    if s.a = s.b ∧ s.x = s.y then false else
      match R with
      | 0 => true
      | t+1 => exclude t (2*P) (s.next 0) && exclude t (2*P) (s.next 1)
  else true

private theorem mult_shift (x a q : Nat) : mult (x+2*(a*q)) = mult x := by
  unfold mult
  have : (x+2*(a*q))%2=x%2 := by omega
  rw [this]

private theorem gap_base {R k P : Nat} {s : PairLine} {q : Nat} (hk : k ≤ R)
    (h : Hit k P s.a s.b (s.x+s.a*q) (s.y+s.b*q)) : gapOK R P s.a s.b s.x s.y := by
  have h1 := gap_of_hit _ _ _ _ _ _ h
  have h2 := Nat.mul_le_mul_right (s.a*s.b) hk
  unfold gapOK at *
  grind

private theorem from_lift {t P q : Nat} {s : PairLine}
    (h : Hit (t+1) P s.a s.b (s.x+s.a*q) (s.y+s.b*q)) :
    let z := s.next (q%2)
    Hit t (2*P) z.a z.b (z.x+z.a*(q/2)) (z.y+z.b*(q/2)) := by
  have he (x a : Nat) : x+a*q = (x+a*(q%2))+2*(a*(q/2)) := by
    have hq : q%2+2*(q/2)=q := by omega
    calc
      _ = x+a*(q%2+2*(q/2)) := by rw [hq]
      _ = _ := by grind
  have hh := h.2
  rw [he s.x s.a, he s.y s.b, mult_shift, mult_shift, minus_shift, minus_shift] at hh
  exact hh

private theorem exclude_sound (R P : Nat) (s : PairLine) (k q : Nat) (hk : k ≤ R)
    (h : Hit k P s.a s.b (s.x+s.a*q) (s.y+s.b*q)) : exclude R P s = false := by
  have hc : P ≤ s.a := by cases k <;> exact h.1
  have hg := gap_base hk h
  rw [exclude.eq_def, ite_eq_left ⟨hc,hg⟩]
  split
  · rfl
  next unequal =>
    cases k with
    | zero =>
      obtain ⟨_,ha,he⟩ := h
      rw [ha] at he
      exact False.elim (unequal ⟨ha,by omega⟩)
    | succ k =>
      cases R with
      | zero => omega
      | succ R =>
        have hrec := exclude_sound R (2*P) _ k (q/2) (by omega) (from_lift h)
        rcases (show q%2=0 ∨ q%2=1 by omega) with hq | hq <;> simp [hq] at hrec ⊢ <;> simp [hrec]
termination_by R

private theorem initialHit {k x y : Nat} (hxy : x < y)
    (hm : ∀ a, minusIter k (x+2^k*a) = minusIter k (y+2^k*a)) (q : Nat)
    (hs : ∀ i ≤ k, y+2^k*q ≤ minusIter i (y+2^k*q)) :
    Hit k 1 1 1 (y+2^k*q) (x+2^k*q) := by
  have hl := (hm (q+1)).symm
  simp only [Nat.mul_succ, ← Nat.add_assoc] at hl
  exact hit_of_survival _ _ _ _ _ _ (y+2^k*q) (by omega) (by simp) hs (hm q).symm (by simpa using hl)

/-- At arbitrary depth k, any uniform minus collision whose larger seed
survives on even one lift has index gap at most floor((k+2)/5). -/
theorem minus_surviving_collision_gap {k x y : Nat} (hxy : x < y)
    (hm : ∀ a, minusIter k (x+2^k*a) = minusIter k (y+2^k*a)) (q : Nat)
    (hs : ∀ i ≤ k, y+2^k*q ≤ minusIter i (y+2^k*q)) : 5*(y-x) ≤ k+2 := by
  have hg := gap_of_hit _ _ _ _ _ _ (initialHit hxy hm q hs)
  simp only [gapOK, Nat.mul_one] at hg
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem exclusion28 : ∀ d : Fin 7, 0 < d.val → exclude 28 1 ⟨d,1,0,1⟩ = true := by
  decide

/-- Through depth 28 a uniform minus-sign collision into a smaller residue
cannot remove any surviving lift. The search excludes all depths in one tree. -/
theorem no_effective_minus_before_twenty_nine {k x y : Nat} (hk : k < 29)
    (hxy : x < y) (hm : ∀ a, minusIter k (x+2^k*a) = minusIter k (y+2^k*a))
    (q : Nat) : ∃ i ≤ k, minusIter i (y+2^k*q) < y+2^k*q := by
  apply Classical.byContradiction
  intro hh
  let N := y+2^k*q
  let M := x+2^k*q
  let d := y-x
  have hs : ∀ i ≤ k, N ≤ minusIter i N := by
    intro i hi
    apply Nat.le_of_not_gt
    exact fun h => hh ⟨i,hi,h⟩
  have hpath := initialHit hxy hm q hs
  change Hit k 1 1 1 N M at hpath
  have hd : d + M = N := by dsimp [d,M,N]; omega
  have raw : 5*d ≤ k+2 := minus_surviving_collision_gap hxy hm q hs
  have hdlt : d < 7 := by omega
  have ok := exclusion28 ⟨d,hdlt⟩ (by dsimp [d]; omega)
  have bad := exclude_sound 28 1 ⟨d,1,0,1⟩ k M (by omega)
    (by change Hit k 1 1 1 (d+1*M) (0+1*M); simpa [hd] using hpath)
  simp [ok] at bad

#print axioms reflected_sum
#print axioms reflected_merge
#print axioms residual12_count
#print axioms ternary_unequal_join
#print axioms conjecture_iff_joint12
#print axioms depth_three_reflection
#print axioms depth_six_reflection
#print axioms depth_twenty_nine_minus
#print axioms ternary_residual_exact
#print axioms jointIndex_spec
#print axioms jointIndex_unique
#print axioms joint_residual_count
#print axioms same_block_iff
#print axioms no_effective_plus_before_six
#print axioms minus_surviving_collision_gap
#print axioms no_effective_minus_before_twenty_nine

end Collatz.Wave2.Sieve

namespace Collatz.Wave2.FiveControl

/-- The shortcut clock for the 5n+1 control. -/
def fiveStep (n : Nat) : Nat := if n%2=0 then n/2 else (5*n+1)/2

def fiveIter : Nat → Nat → Nat
  | 0, n => n
  | k+1, n => fiveIter k (fiveStep n)

private def gain : Nat → Nat → Nat
  | 0, _ => 1
  | k+1, n => gain k (fiveStep n) * (if n%2=0 then 1 else 5)

private theorem translate (k r q : Nat) :
    fiveIter k (r+2^k*q) = fiveIter k r + gain k r*q := by
  induction k generalizing r q with
  | zero => simp [fiveIter,gain]
  | succ k ih =>
    let f := if r%2=0 then 1 else 5
    have hstep : fiveStep (r+2^(k+1)*q) = fiveStep r + 2^k*(f*q) := by
      rw [Nat.pow_add_one',Nat.mul_assoc]
      have hpar : (r+2*(2^k*q))%2 = r%2 := by omega
      simp only [fiveStep,f,hpar]
      split
      · simp only [Nat.one_mul]; omega
      · rw [Nat.mul_left_comm (2^k) 5]; omega
    simp only [fiveIter,hstep,ih,gain,f,Nat.mul_assoc]

private theorem affinePrefix (j : Nat) (hj : j ≤ 13) (r q : Nat) :
    fiveIter j (r+8192*q) = fiveIter j r + (gain j r*2^(13-j))*q := by
  have h : 8192 = 2^j*2^(13-j) := by
    rw [← Nat.pow_add,show j+(13-j)=13 by omega]
  rw [h,Nat.mul_assoc,translate,Nat.mul_assoc]

/-- The pair meets for the first time at step 13 on every lift. The
larger member stays at least as large as its own start through that step. -/
theorem depth_thirteen_five (q : Nat) :
    fiveIter 13 (1637+8192*q) = 3123+15625*q ∧
    fiveIter 13 (1635+8192*q) = 3123+15625*q ∧
    (∀ j ≤ 13, 1637+8192*q ≤ fiveIter j (1637+8192*q)) ∧
    ∀ j < 13, fiveIter j (1635+8192*q) < fiveIter j (1637+8192*q) := by
  refine ⟨translate 13 1637 q,translate 13 1635 q,?_,?_⟩
  · intro j hj
    have hc : ∀ i : Fin 14, 1637 ≤ fiveIter i 1637 ∧
        8192 ≤ gain i 1637*2^(13-i.val) := by decide
    obtain ⟨hb,hs⟩ := hc ⟨j,by omega⟩
    rw [affinePrefix j hj]
    exact Nat.add_le_add hb (Nat.mul_le_mul_right q hs)
  · intro j hj
    have hc : ∀ i : Fin 13, fiveIter i 1635 < fiveIter i 1637 ∧
        gain i 1635*2^(13-i.val) ≤ gain i 1637*2^(13-i.val) := by decide
    obtain ⟨hb,hs⟩ := hc ⟨j,hj⟩
    rw [affinePrefix j (by omega),affinePrefix j (by omega)]
    exact Nat.add_lt_add_of_lt_of_le hb (Nat.mul_le_mul_right q hs)

#print axioms depth_thirteen_five

end Collatz.Wave2.FiveControl

namespace Collatz.Wave2.Progression

open Collatz.Wave1.ReverseTree

private def Arrives (n : Nat) : Prop :=
  ∃ k, shortIter k n = 1 ∨ shortIter k n % 27 = 20

private theorem prev {n : Nat} (h : Arrives (short n)) : Arrives n := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k+1,hk⟩

private theorem at13 (n : Nat) (h : n % 27 = 13) : Arrives n := by
  refine ⟨1, Or.inr ?_⟩
  change short n % 27 = 20
  unfold short
  split <;> omega

private theorem at26 (z : Nat) : ∀ n u, n + 1 = z*u → u % 2 = 1 →
    n % 27 = 26 → Arrives n := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    intro n u he hu hr
    apply prev
    by_cases hn : n % 2 = 0
    · apply at13
      simp [short, hn]
      omega
    · have hp : z % 2 = 0 := by
        have e := congrArg (· % 2) he
        rw [Nat.mul_mod, hu, Nat.mul_one, Nat.mod_mod] at e
        omega
      have hz : z = 2*(z/2) := by omega
      have hnz : 0 < z := by
        apply Nat.pos_of_ne_zero
        intro hzero
        rw [hzero, Nat.zero_mul] at he
        omega
      apply ih (z/2) (by omega) (short n) (3*u)
      · have hzu : z*u = 2*((z/2)*u) := by
          conv => lhs; rw [hz]
          rw [Nat.mul_assoc]
        have h3 : z/2*(3*u) = 3*((z/2)*u) := by ac_rfl
        simp [short, hn]
        omega
      · omega
      · simp [short, hn]
        omega

-- Coefficients in a decreasing rank on the unit residues outside 13, 20 and 26.
private def coeff : Nat → Nat
  | 1 | 7 | 10 | 16 | 19 | 25 => 7
  | 2 | 5 | 11 | 14 | 23 => 4
  | 4 | 22 => 3
  | 8 | 17 => 2
  | _ => 1

private def interior (n : Nat) : Prop :=
  n % 3 ≠ 0 ∧ n % 27 ≠ 13 ∧ n % 27 ≠ 20 ∧ n % 27 ≠ 26

private def rank (n : Nat) := coeff (n % 27) * n

private instance (n : Nat) : Decidable (interior n) := by unfold interior; infer_instance

private def slope (r : Nat) := if r%2=0 then 27 else 81

private theorem ray54 (r q : Nat) : short (r+54*q) = short r + slope r*q := by
  unfold short slope
  have e : (r+54*q)%2 = r%2 := by omega
  rw [e]
  split <;> omega

private theorem periodic (r q : Nat) : interior (r+27*q) ↔ interior r := by
  unfold interior
  omega

private theorem falling (n : Nat) (hn : 1 < n) (hi : interior n)
    (hs : interior (short n)) : rank (short n) < rank n := by
  let i : Fin 54 := ⟨(n-2)%54, Nat.mod_lt _ (by decide)⟩
  let r := i.val+2
  let q := (n-2)/54
  have e : n = r+54*q := by dsimp [r,q,i]; omega
  have table : ∀ j : Fin 54, let b := j.val+2; let s := short b
      interior b → interior s →
        coeff (s%27)*s < coeff (b%27)*b ∧
        coeff (s%27)*slope b ≤ coeff (b%27)*54 := by decide
  have en : n%27 = r%27 := by omega
  have ey : short n = short r + slope r*q := by rw [e, ray54]
  have hm : ∃ p, slope r*q = 27*p := by
    unfold slope
    split
    · exact ⟨q,rfl⟩
    · exact ⟨3*q,by omega⟩
  obtain ⟨p,hp⟩ := hm
  have es : short n % 27 = short r % 27 := by omega
  have hr : interior r := by
    unfold interior at *
    omega
  have ht : interior (short r) := (periodic _ p).mp (by simpa only [← hp, ← ey] using hs)
  obtain ⟨h₁,h₂⟩ := table i hr ht
  change coeff (short r % 27)*short r < coeff (r%27)*r at h₁
  change coeff (short r % 27)*slope r ≤ coeff (r%27)*54 at h₂
  unfold rank
  rw [en, es]
  conv => lhs; rw [ey, Nat.mul_add, ← Nat.mul_assoc]
  conv => rhs; rw [e, Nat.mul_add, ← Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le h₁ (Nat.mul_le_mul_right q h₂)

private theorem unit_arrives (n : Nat) (hn : 0 < n) (hunit : n % 3 ≠ 0) : Arrives n := by
  induction n using (measure rank).wf.induction with
  | h n ih =>
    by_cases h1 : n = 1
    · exact ⟨0, Or.inl h1⟩
    by_cases h13 : n % 27 = 13
    · exact at13 n h13
    by_cases h20 : n % 27 = 20
    · exact ⟨0, Or.inr h20⟩
    by_cases h26 : n % 27 = 26
    · exact at26 (n+1) n 1 (by simp) rfl h26
    have hs : 0 < short n ∧ (short n) % 3 ≠ 0 := by
      unfold short
      split <;> omega
    by_cases h13' : short n % 27 = 13
    · exact prev (at13 _ h13')
    by_cases h20' : short n % 27 = 20
    · exact prev ⟨0, Or.inr h20'⟩
    by_cases h26' : short n % 27 = 26
    · exact prev (at26 (short n+1) (short n) 1 (by simp) rfl h26')
    exact prev (ih _ (falling n (by omega) ⟨hunit,h13,h20,h26⟩
      ⟨hs.2,h13',h20',h26'⟩) hs.1 hs.2)

/-- Every positive shortcut orbit reaches the root or visits 20 modulo 27. -/
theorem hits_one_or_twenty (n : Nat) (hn : 0 < n) :
    ∃ k, shortIter k n = 1 ∨ shortIter k n % 27 = 20 := by
  change Arrives n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hu : n % 3 ≠ 0
    · exact unit_arrives n hn hu
    apply prev
    by_cases he : n % 2 = 0
    · apply ih <;> simp [short, he] <;> omega
    · apply unit_arrives <;> simp [short, he] <;> omega

private theorem append_iter (a b n : Nat) : iter (a+b) n = iter b (iter a n) := by
  induction a generalizing n with
  | zero => simp [iter]
  | succ a ih => simpa [Nat.succ_add,iter] using ih (step n)

/-- Convergence of one single progression, in the standard clock, suffices. -/
theorem conjecture_iff_twenty_mod_twentyseven :
    Conjecture ↔ ∀ n, n % 27 = 20 → ∃ k, iter k n = 1 := by
  constructor
  · intro h n hr
    exact h n (by omega)
  · intro h n hn
    obtain ⟨k, hk⟩ := hits_one_or_twenty n hn
    obtain ⟨s, _, he⟩ := shortIter_standard k n
    rw [he] at hk
    rcases hk with root | hr
    · exact ⟨s,root⟩
    · obtain ⟨t, ht⟩ := h _ hr
      exact ⟨s+t,(append_iter s t n).trans ht⟩

/-- Even trajectories entering the root cycle visit 2 modulo 9. -/
theorem visits_two_mod_nine (n : Nat) (hn : 0 < n) :
    ∃ k, iter k n % 9 = 2 := by
  obtain ⟨j, root | hr⟩ := hits_one_or_twenty n hn
  · obtain ⟨k,_,he⟩ := shortIter_standard j n
    rw [he] at root
    exact ⟨k+2,by rw [append_iter,root]; decide⟩
  · obtain ⟨k,_,he⟩ := shortIter_standard j n
    rw [he] at hr
    exact ⟨k,by omega⟩

-- Order the unit residues by the possible backward edges after deleting 2.
private def reversePhase (n : Nat) :=
  if n%9=1 then 0 else if n%9=5 then 1 else if n%9=7 then 2
  else if n%9=8 then 3 else 4

private theorem reverse_decrease {x y : Nat} (hx : x%3≠0) (hy : y%3≠0)
    (hxt : x%9≠2) (hyt : y%9≠2) (h : short y=x) :
    Prod.Lex (· < ·) (· < ·) (reversePhase y,y) (reversePhase x,x) := by
  have hres (n : Nat) (hu : n%3≠0) (ht : n%9≠2) :
      n%9=1 ∨ n%9=5 ∨ n%9=7 ∨ n%9=8 ∨ n%9=4 := by
    have e : n%9%3 = n%3 := Nat.mod_mod_of_dvd _ (by decide)
    omega
  have rx := hres x hx hxt
  have ry := hres y hy hyt
  rw [Prod.lex_def]
  simp only
  unfold short at h
  unfold reversePhase
  split at h
  all_goals (repeat' split)
  all_goals omega

/-- Every infinite backward shortcut path wholly among units modulo three
visits the progression 2 mod 9, including periodic paths. -/
theorem backward_visits_two_mod_nine (p : Nat → Nat)
    (unit : ∀ i, p i % 3 ≠ 0) (back : ∀ i, short (p (i+1)) = p i) :
    ∃ i, p i % 9 = 2 := by
  apply Classical.byContradiction
  intro h
  have avoid (i) : p i % 9 ≠ 2 := fun e => h ⟨i,e⟩
  let key := fun i => (reversePhase (p i),p i)
  have wf := InvImage.wf key (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  exact wf.induction (C := fun _ => False) 0 (fun i ih =>
    ih (i+1) (reverse_decrease (unit i) (unit (i+1)) (avoid i) (avoid (i+1)) (back i)))

/-- Forward and backward visits to the same progression. The forward clause
includes cycles and divergent orbits, and the backward clause includes every
infinite path avoiding multiples of three, as in Monks et al. -/
theorem strongly_sufficient_two_mod_nine :
    (∀ n, 0<n → ∃ k, shortIter k n % 9 = 2) ∧
    (∀ p : Nat → Nat, (∀ i, p i % 3 ≠ 0) →
      (∀ i, short (p (i+1)) = p i) → ∃ i, p i % 9 = 2) := by
  refine ⟨?_, backward_visits_two_mod_nine⟩
  intro n hn
  obtain ⟨j, h1 | h20⟩ := hits_one_or_twenty n hn
  · exact ⟨j+1, by rw [Adaptive.append_short,h1]; decide⟩
  · exact ⟨j,by omega⟩

#print axioms backward_visits_two_mod_nine
#print axioms strongly_sufficient_two_mod_nine
#print axioms hits_one_or_twenty
#print axioms conjecture_iff_twenty_mod_twentyseven
#print axioms visits_two_mod_nine

end Collatz.Wave2.Progression

namespace Collatz.Wave2.Rewriting

open Collatz.Wave1.AdelicSpectral (T trajectory conjecture_iff_compressed)

/-- Digits are stored least significant first. The fixed markers are implicit;
the empty list represents the numeral with just the leading one. -/
inductive Digit where
  | bin (i : Fin 2)
  | ter (j : Fin 3)
  deriving DecidableEq, Repr

open Digit

abbrev Word := List Digit

def value : Word → Nat
  | [] => 1
  | bin i :: w => 2 * value w + i.val
  | ter j :: w => 3 * value w + j.val

/-- The binary suffix of the number obtained from a leading ternary digit. -/
def lead (j : Fin 3) : Word :=
  match j.val with
  | 0 => [bin 1]
  | 1 => [bin 0, bin 0]
  | _ => [bin 1, bin 0]

def carry (i : Fin 2) (j : Fin 3) : Fin 3 :=
  ⟨(3 * i.val + j.val) / 2, by have := i.isLt; have := j.isLt; omega⟩

def lowBit (i : Fin 2) (j : Fin 3) : Fin 2 :=
  ⟨(3 * i.val + j.val) % 2, Nat.mod_lt _ (by decide)⟩

/-- The nine representation changes of the Yolcu–Aaronson–Heule system,
including closure under all permissible digit contexts. -/
inductive Convert : Word → Word → Prop where
  | swap (i j w) :
      Convert (ter j :: bin i :: w) (bin (lowBit i j) :: ter (carry i j) :: w)
  | leading (j) : Convert [ter j] (lead j)
  | outer (digit) {u v} : Convert u v → Convert (digit :: u) (digit :: v)

/-- The two arithmetic rules apply only at the least significant digit. -/
inductive Rewrite : Word → Word → Prop where
  | convert {u v} : Convert u v → Rewrite u v
  | even (w) : Rewrite (bin 0 :: w) w
  | odd (w) : Rewrite (bin 1 :: w) (ter 2 :: w)

def conversionWeight : Word → Nat
  | [] => 0
  | bin _ :: w => conversionWeight w + 1
  | ter _ :: w => 2 * conversionWeight w + 3

theorem conversion_sound {u v : Word} (h : Convert u v) :
    value v = value u ∧ conversionWeight v < conversionWeight u := by
  induction h with
  | swap i j w =>
    simp only [value, lowBit, carry, conversionWeight]
    omega
  | leading j =>
    have : ∀ i : Fin 3, value (lead i) = value [ter i] ∧
        conversionWeight (lead i) < conversionWeight [ter i] := by decide
    exact this j
  | outer digit h ih =>
    cases digit <;> simp only [value, conversionWeight] <;> omega

private theorem value_pos (w : Word) : 0 < value w := by
  induction w with
  | nil => decide
  | cons d w ih => cases d <;> simp only [value] <;> omega

theorem rewrite_sound {u v : Word} (h : Rewrite u v) :
    (value v = value u ∧ conversionWeight v < conversionWeight u) ∨
      (1 < value u ∧ value v = T (value u)) := by
  cases h with
  | convert h => exact .inl (conversion_sound h)
  | even _ =>
    right
    have hp := value_pos v
    simp [value, T] <;> omega
  | odd w =>
    right
    have hp := value_pos w
    simp [value, T] <;> omega

private theorem expose_ternary (j : Fin 3) (w : Word) :
    ∃ v, Convert (ter j :: w) v := by
  induction w generalizing j with
  | nil => exact ⟨_, .leading j⟩
  | cons a w ih =>
    cases a with
    | bin i => exact ⟨_, .swap i j w⟩
    | ter k =>
      obtain ⟨v, hv⟩ := ih k
      exact ⟨_, .outer _ hv⟩

theorem rewrite_progress (w : Word) : value w = 1 ∨ ∃ v, Rewrite w v := by
  cases w with
  | nil => exact .inl rfl
  | cons d w =>
    right
    cases d with
    | bin i =>
      have hi : i = 0 ∨ i = 1 := (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) i
      rcases hi with hi | hi <;> subst i
      · exact ⟨_, .even w⟩
      · exact ⟨_, .odd w⟩
    | ter j =>
      obtain ⟨v, hv⟩ := expose_ternary j w
      exact ⟨v, .convert hv⟩

private theorem represent (n : Nat) (hn : 0 < n) : ∃ w, value w = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 1
    · exact ⟨[], h.symm⟩
    obtain ⟨w, hw⟩ := ih (n / 2) (by omega) (by omega)
    exact ⟨bin ⟨n % 2, Nat.mod_lt _ (by decide)⟩ :: w, by simp only [value, hw]; omega⟩

private theorem trajectory_from_next (k n : Nat) :
    trajectory (k + 1) n = trajectory k (T n) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg T ih

/-- The relation in `Acc` points from a successor to the word it succeeds. -/
def terminatesAt (w : Word) := Acc (fun v u => Rewrite u v) w

private theorem acc_reaches {w : Word} (hw : terminatesAt w) :
    ∃ k, trajectory k (value w) = 1 := by
  induction hw with
  | intro w _ ih =>
    rcases rewrite_progress w with h | ⟨v, hv⟩
    · exact ⟨0, h⟩
    obtain ⟨k, hk⟩ := ih v hv
    rcases rewrite_sound hv with h | h
    · exact ⟨k, h.1 ▸ hk⟩
    · exact ⟨k + 1, by rw [trajectory_from_next, ← h.2, hk]⟩

private theorem reaches_acc (k : Nat) (w : Word) (hk : trajectory k (value w) = 1) :
    terminatesAt w := by
  induction k generalizing w with
  | zero =>
    have h1 : value w = 1 := hk
    cases w with
    | nil =>
      constructor
      intro v h
      cases h with
      | convert h => cases h
    | cons d w =>
      have hp := value_pos w
      cases d <;> simp only [value] at h1 <;> omega
  | succ k ih =>
    generalize he : conversionWeight w = e
    induction e using Nat.strongRecOn generalizing w with
    | ind e je =>
      constructor
      intro v hv
      rcases rewrite_sound hv with h | h
      · exact je (conversionWeight v) (by omega) v (h.1.symm ▸ hk) rfl
      · exact ih v (by rwa [trajectory_from_next, ← h.2] at hk)

/-- Strong normalization for every mixed numeral and every rule schedule is
equivalent to the frozen conjecture. The domain is the well-formed language
with one leading and one trailing marker (both implicit in `Word`). -/
theorem mixed_termination_iff_conjecture :
    (∀ w : Word, terminatesAt w) ↔ Collatz.Conjecture := by
  rw [conjecture_iff_compressed]
  constructor
  · intro h n hn
    obtain ⟨w, hw⟩ := represent n hn
    exact hw ▸ acc_reaches (h w)
  · intro h w
    obtain ⟨k, hk⟩ := h (value w) (value_pos w)
    exact reaches_acc k w hk

/-- Retain only the two swaps which consume ternary digit 1, and the leading
expansions of ternary digits 0 and 2. -/
inductive SixConvert : Word → Word → Prop where
  | swapZero (w) : SixConvert (ter 1 :: bin 0 :: w) (bin 1 :: ter 0 :: w)
  | swapOne (w) : SixConvert (ter 1 :: bin 1 :: w) (bin 0 :: ter 2 :: w)
  | leadZero : SixConvert [ter 0] [bin 1]
  | leadTwo : SixConvert [ter 2] [bin 1, bin 0]
  | outer (digit) {u v} : SixConvert u v → SixConvert (digit :: u) (digit :: v)

/-- Keep both dynamic rules. `j = 2` is the positive sign and `j = 1` the
negative sign on odd inputs. -/
inductive SixRewrite (j : Fin 3) : Word → Word → Prop where
  | convert {u v} : SixConvert u v → SixRewrite j u v
  | even (w) : SixRewrite j (bin 0 :: w) w
  | odd (w) : SixRewrite j (bin 1 :: w) (ter j :: w)

private theorem six_convert_sub {u v : Word} (h : SixConvert u v) : Convert u v := by
  induction h with
  | swapZero w => exact .swap 0 1 w
  | swapOne w => exact .swap 1 1 w
  | leadZero => exact .leading 0
  | leadTwo => exact .leading 2
  | outer d _ ih => exact .outer d ih

theorem six_plus_subsystem {u v : Word} (h : SixRewrite 2 u v) : Rewrite u v := by
  cases h with
  | even => exact .even _
  | odd => exact .odd _
  | convert h => exact .convert (six_convert_sub h)

theorem six_minus_sound {u v : Word} (h : SixRewrite 1 u v) :
    (value v = value u ∧ conversionWeight v < conversionWeight u) ∨
      (1 < value u ∧ value v =
        if value u % 2 = 0 then value u / 2 else (3 * value u - 1) / 2) := by
  cases h with
  | convert h => exact .inl (conversion_sound (six_convert_sub h))
  | even =>
    right
    have hp := value_pos v
    simp [value] <;> omega
  | odd w =>
    right
    have hp := value_pos w
    simp [value] <;> omega

/-- First coordinate for the most significant digit, second for all others. -/
def scores : Digit → Nat × Nat
  | bin i => if i = 0 then (1, 1) else (4, 1)
  | ter j => if j = 0 then (5, 0) else if j = 1 then (10, 10) else (3, 0)

def matrixWeight : Word → Nat
  | [] => 0
  | [d] => (scores d).1
  | d :: e :: w => (scores d).2 + matrixWeight (e :: w)

/-- Matrix times a column vector (score, first-position flag, constant).
The rows are (1, α−β, β), (0,0,0), (0,0,1) for digit scores (α,β). -/
def digitMatrix (d : Digit) (v : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (v.1 + ((scores d).1 - (scores d).2) * v.2.1 + (scores d).2 * v.2.2, 0, v.2.2)

def matrixProduct : Word → Nat × Nat × Nat
  | [] => (0, 1, 1)
  | d :: w => digitMatrix d (matrixProduct w)

theorem matrix_product_correct (w : Word) :
    matrixProduct w = (matrixWeight w, if w.isEmpty then 1 else 0, 1) := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    cases w with
    | nil =>
      have hg : (scores d).2 ≤ (scores d).1 := by
        cases d <;> simp only [scores] <;> split <;> simp_all <;> split <;> decide
      simp only [matrixProduct, digitMatrix, matrixWeight, List.isEmpty_cons, Bool.false_eq_true,
        ↓reduceIte, Nat.mul_one, Nat.zero_add, Prod.mk.injEq, and_true]
      omega
    | cons e w =>
      rw [matrixProduct, ih]
      simp [digitMatrix, matrixWeight, Nat.add_comm]

private theorem six_convert_strict {u v : Word} (h : SixConvert u v) :
    u ≠ [] ∧ v ≠ [] ∧ matrixWeight v < matrixWeight u := by
  induction h with
  | swapZero w | swapOne w =>
    cases w <;> simp [matrixWeight, scores] <;> omega
  | leadZero | leadTwo => decide
  | @outer d u v _ ih =>
    cases u <;> cases v <;> simp_all [matrixWeight] <;> omega

theorem six_plus_strict {u v : Word} (h : SixRewrite 2 u v) :
    matrixWeight v < matrixWeight u := by
  cases h with
  | convert h => exact (six_convert_strict h).2.2
  | even => cases v <;> simp [matrixWeight, scores]
  | odd w => cases w <;> simp [matrixWeight, scores]

theorem six_plus_terminates : WellFounded (fun v u => SixRewrite 2 u v) :=
  Subrelation.wf (fun h => six_plus_strict h) (measure matrixWeight).wf

/-- The seven local rewrites return the minus-sign numeral for 5 to itself.
Ordered backwards for use with `Acc` and `WellFounded`. -/
theorem six_minus_loop : Relation.TransGen (fun v u => SixRewrite 1 u v)
    [bin 1, bin 0] [bin 1, bin 0] := by
  have a : SixRewrite 1 [bin 1, bin 0] [ter 1, bin 0] := .odd _
  have b : SixRewrite 1 [ter 1, bin 0] [bin 1, ter 0] := .convert (.swapZero _)
  have c : SixRewrite 1 [bin 1, ter 0] [ter 1, ter 0] := .odd _
  have d : SixRewrite 1 [ter 1, ter 0] [ter 1, bin 1] := .convert (.outer _ .leadZero)
  have e : SixRewrite 1 [ter 1, bin 1] [bin 0, ter 2] := .convert (.swapOne _)
  have f : SixRewrite 1 [bin 0, ter 2] [ter 2] := .even _
  have g : SixRewrite 1 [ter 2] [bin 1, bin 0] := .convert .leadTwo
  exact ((((((Relation.TransGen.single (r := fun v u => SixRewrite 1 u v) g).tail f).tail e).tail d).tail c).tail b).tail a

private theorem acc_no_self {α : Type} {r : α → α → Prop} {x : α} (h : Acc r x) : ¬r x x := by
  induction h with
  | intro x _ ih => intro hx; exact ih x hx hx

theorem six_minus_fails : ¬WellFounded (fun v u => SixRewrite 1 u v) := by
  intro wf
  exact acc_no_self ((wf.apply _).transGen) six_minus_loop

/-- A scalar accumulator with inflationary binary zero and monotone binary
one cannot strictly orient both the odd rule and leading ternary 2.
Strictly increasing unary self-maps of the naturals are inflationary. -/
theorem scalar_two_rule_obstruction (b₀ b₁ a₂ : Nat → Nat) (z : Nat)
    (hzero : z ≤ b₀ z) (hmono : ∀ x y, x ≤ y → b₁ x ≤ b₁ y)
    (hodd : a₂ z < b₁ z) : ¬ b₁ (b₀ z) < a₂ z := by
  have := hmono z (b₀ z) hzero
  omega

#print axioms conversion_sound
#print axioms rewrite_sound
#print axioms rewrite_progress
#print axioms mixed_termination_iff_conjecture
#print axioms matrix_product_correct
#print axioms six_plus_subsystem
#print axioms six_minus_sound
#print axioms six_plus_strict
#print axioms six_plus_terminates
#print axioms six_minus_loop
#print axioms six_minus_fails
#print axioms scalar_two_rule_obstruction

end Collatz.Wave2.Rewriting

namespace Collatz.Wave2.FiniteBarrier

open Collatz.Wave1.ReverseTree

/-- Check whether all inverse paths of at most h steps from y start at or above n. -/
private def checkTree (n : Nat) : Nat → Nat → Bool
  | 0, y => decide (n ≤ y)
  | h+1, y =>
    if y < n then false
    else if 3^(h+1)*(n+1) ≤ 2^(h+1)*(y+1) then true
    else checkTree n h (2*y) &&
      (if y%3=2 then checkTree n h ((2*y-1)/3) else true)

private theorem cutoff {n h m s : Nat} (hs : s ≤ h)
    (hc : 3^h*(n+1) ≤ 2^h*(shortIter s m+1)) : n ≤ m := by
  have hh := Wave1.AdversarialBarriers.shiftedHeight_bound s m
  rw [← Adaptive.bridge_short] at hh
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_comm] at hd
  have hu : 2^h*(shortIter s m+1) ≤ 3^h*(m+1) := calc
    _ = 2^d*(2^s*(shortIter s m+1)) := by rw [hd,Nat.pow_add,Nat.mul_assoc]
    _ ≤ 2^d*(3^s*(m+1)) := Nat.mul_le_mul_left _ hh
    _ ≤ 3^d*(3^s*(m+1)) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) d)
    _ = _ := by rw [hd,Nat.pow_add,Nat.mul_assoc]
  exact Nat.le_of_succ_le_succ ((Nat.mul_le_mul_left_iff (Nat.pow_pos (by decide : 0<3) : 0<3^h)).1
    (Nat.le_trans hc hu))

private theorem tree_sound (h y n : Nat) (hc : checkTree n h y = true) :
    ∀ m s, s ≤ h → shortIter s m = y → n ≤ m := by
  induction h generalizing y with
  | zero =>
    intro m s hs he
    have h0 : s=0 := by omega
    subst s
    change m=y at he
    simpa [checkTree,he] using hc
  | succ h ih =>
    intro m s hs he
    simp only [checkTree] at hc
    split at hc
    · contradiction
    next hy =>
      split at hc
      next hcut => exact cutoff hs (he ▸ hcut)
      next _ =>
        obtain ⟨hdouble,hodd⟩ := Bool.and_eq_true_iff.mp hc
        cases s with
        | zero =>
          change m=y at he
          omega
        | succ s =>
          let z := shortIter s m
          rw [SecondBarrier.snoc] at he
          change short z=y at he
          by_cases hz : z%2=0
          · have hpre : z=2*y := by simp [short,hz] at he; omega
            exact ih _ hdouble m s (by omega) hpre
          · have hpre : y%3=2 ∧ z=(2*y-1)/3 := by simp [short,hz] at he; omega
            rw [ite_eq_left hpre.1] at hodd
            exact ih _ hodd m s (by omega) hpre.2

/-- Both initial valuations are exactly three. Every competing seed at a
meeting through shortcut time 36 on each trajectory is at least this start. -/
theorem fixed_valuations_thirty_six :
    let n := 21460838068071
    (n+1)%16=8 ∧ 27 ∣ n ∧ ¬81 ∣ n ∧
      ∀ m s t, s ≤ 36 → t ≤ 36 → shortIter s m=shortIter t n → n ≤ m := by
  let n := 21460838068071
  have hc : ∀ t : Fin 37, checkTree n 36 (shortIter t n) = true := by decide
  refine ⟨by decide,by decide,by decide,?_⟩
  intro m s t hs ht he
  exact tree_sound 36 _ n (hc ⟨t,by omega⟩) m s hs he

#print axioms fixed_valuations_thirty_six

end Collatz.Wave2.FiniteBarrier
