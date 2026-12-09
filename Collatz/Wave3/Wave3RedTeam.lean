import Collatz.Wave2.AdaptiveDescent
import Collatz.Wave2.DisproofAndMetaBarriers
import Collatz.Theory.ValuationsAndOrders
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

namespace Collatz.Wave3.RedTeam

namespace Basins

open Collatz.Wave1.AdversarialBarriers

/-- Positive starts that visit a marked point on the ordinary clock. -/
def basin (f : ℕ → ℕ) (a : ℕ) : Set ℕ := {n | 0 < n ∧ ∃ k : ℕ, f^[k] n = a}

/-- Two target visits on one orbit are ordered, even when neither target is periodic. -/
theorem comparable_of_common_start {f : ℕ → ℕ} {a b n : ℕ}
    (ha : n ∈ basin f a) (hb : n ∈ basin f b) :
    (∃ k : ℕ, f^[k] a = b) ∨ (∃ k : ℕ, f^[k] b = a) := by
  obtain ⟨_, s, hs⟩ := ha
  obtain ⟨_, t, ht⟩ := hb
  rcases le_total s t with h | h
  · left
    exact ⟨t-s, by rw [← hs, ← Function.iterate_add_apply, Nat.sub_add_cancel h, ht]⟩
  · right
    exact ⟨s-t, by rw [← ht, ← Function.iterate_add_apply, Nat.sub_add_cancel h, hs]⟩

private theorem periodic_avoids {f : ℕ → ℕ} {a b p : ℕ}
    (hp : 0 < p) (hret : f^[p] a = a)
    (htab : ∀ i : Fin p, f^[i.val] a ≠ b) : ∀ k : ℕ, f^[k] a ≠ b := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : k < p
    · exact htab ⟨k,h⟩
    · rw [show k = (k-p)+p by omega, Function.iterate_add_apply, hret]
      exact ih _ (by omega)

private theorem disjoint_periods {a b p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (ha : minusControl^[p] a = a)
    (hb : minusControl^[q] b = b) (hab : ∀ i : Fin p, minusControl^[i.val] a ≠ b)
    (hba : ∀ i : Fin q, minusControl^[i.val] b ≠ a) :
    Disjoint (basin minusControl a) (basin minusControl b) := by
  apply Set.disjoint_left.mpr
  intro n hn hm
  rcases comparable_of_common_start hn hm with ⟨k, h⟩ | ⟨k, h⟩
  · exact periodic_avoids hp ha hab k h
  · exact periodic_avoids hq hb hba k h

theorem minus_three_disjoint :
    Disjoint (basin minusControl 1) (basin minusControl 5) ∧
    Disjoint (basin minusControl 1) (basin minusControl 17) ∧
    Disjoint (basin minusControl 5) (basin minusControl 17) := by
  refine ⟨?_, ?_, ?_⟩
  · apply disjoint_periods (p := 2) (q := 5) <;> decide
  · apply disjoint_periods (p := 2) (q := 18) <;> decide
  · apply disjoint_periods (p := 5) (q := 18) <;> decide

private theorem minus_pos {n : ℕ} (hn : 0 < n) : 0 < minusControl n := by
  unfold minusControl
  split <;> omega

theorem minus_invariant (a : ℕ) (ha : a = 1 ∨ a = 5 ∨ a = 17) (n : ℕ) :
    minusControl n ∈ basin minusControl a ↔ n ∈ basin minusControl a := by
  constructor
  · rintro ⟨hn,k,hk⟩
    refine ⟨?_,k+1, by simpa only [Function.iterate_succ_apply] using hk⟩
    by_contra! hz
    have : n = 0 := by omega
    subst n
    exact (by decide : ¬ 0 < minusControl 0) hn
  · rintro ⟨hn,k,hk⟩
    refine ⟨minus_pos hn, ?_⟩
    cases k with
    | zero =>
      change n = a at hk
      subst n
      rcases ha with rfl | rfl | rfl
      · exact ⟨1, by decide⟩
      · exact ⟨4, by decide⟩
      · exact ⟨17, by decide⟩
    | succ k => exact ⟨k, hk⟩

theorem minus_doubling_ladder (k a : ℕ) :
    minusControl^[k] (2^k*a) = a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, pow_succ', Nat.mul_assoc]
    simpa [minusControl] using ih

theorem minus_ladder_mem {a : ℕ} (ha : 0 < a) (k : ℕ) :
    2^k*a ∈ basin minusControl a :=
  ⟨by positivity, k, minus_doubling_ladder k a⟩

private theorem basin_pull {f : ℕ → ℕ} {x y a : ℕ} (hx : 0 < x)
    (j : ℕ) (hj : f^[j] x = y) (hy : y ∈ basin f a) : x ∈ basin f a := by
  obtain ⟨_,k,hk⟩ := hy
  exact ⟨hx,k+j, by rw [Function.iterate_add_apply, hj, hk]⟩

private theorem minus_ternary_ancestor {a : ℕ} (ha : 0 < a) (hunit : a.Coprime 3)
    (b r : ℕ) : ∃ t : ℕ, r + 3^b*t ∈ basin minusControl a := by
  let v := r + 3^b
  have hv : 0 < v := by dsimp [v]; positivity
  have hu : (3*v-1).Coprime 3 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)]
    omega
  obtain ⟨i,hi,hi'⟩ := Collatz.Theory.two_generates_mod_pow_three (k := b+1) (by omega) hunit
  obtain ⟨j,_,hj⟩ := Collatz.Theory.two_generates_mod_pow_three (k := b+1) (by omega) hu
  let D := 2 * 3^b
  have hiD : i < D := by simpa [D] using hi
  have hD : 2^D ≡ 1 [MOD 3^(b+1)] := by
    have h := (Collatz.Theory.two_pow_mod_pow_three_eq_one_iff (k := b+1) (n := D) (by omega)).2
      (by simp [D])
    have hlarge : 1 < 3^(b+1) := Nat.one_lt_pow (by omega) (by decide)
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hlarge] using h
  let e := D-i+j + D*(3*v+1)
  have hperiod : 2^(D*(3*v+1)) ≡ 1 [MOD 3^(b+1)] := by
    simpa [pow_mul] using hD.pow (3*v+1)
  have he : 2^e*a ≡ 3*v-1 [MOD 3^(b+1)] := calc
    2^e*a ≡ 2^e*2^i [MOD 3^(b+1)] := Nat.ModEq.mul_left _ (Nat.ModEq.symm hi')
    _ = 2^D * 2^j * 2^(D*(3*v+1)) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      dsimp [e]; omega
    _ ≡ 1 * 2^j * 1 [MOD 3^(b+1)] := (hD.mul (Nat.ModEq.refl _)).mul hperiod
    _ ≡ 3*v-1 [MOD 3^(b+1)] := by simpa only [one_mul, mul_one] using (show 2^j ≡ 3*v-1 [MOD 3^(b+1)] from hj)
  have hsize : 3*v-1 ≤ 2^e*a := by
    have hDpos : 0 < D := by dsimp [D]; positivity
    have hbig := Nat.le_mul_of_pos_left (3*v+1) hDpos
    have hgrow := Nat.lt_two_pow_self (n := e)
    have hmul := Nat.le_mul_of_pos_right (2^e) ha
    dsimp [e] at *; omega
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_exists_eq_add hsize).mp he.symm
  let x := v + 3^b*q
  have hx : 0 < x := by dsimp [x]; omega
  have heq : 3*x-1 = 2^e*a := by
    rw [hq, pow_succ', Nat.mul_assoc]
    dsimp [x]; omega
  have hep : 0 < e := by dsimp [e]; omega
  have heven : 2 ∣ 2^e*a := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have hodd : x % 2 ≠ 0 := by omega
  have hmem := basin_pull (f := minusControl) hx 1 (y := 2^e*a)
    (by simpa [minusControl, hodd] using heq) (minus_ladder_mem ha e)
  exact ⟨q+1, by simpa [x,v,Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hmem⟩

/-- Each eligible minus target has a predecessor in every binary--ternary
    arithmetic progression, including progressions starting arbitrarily high. -/
theorem minus_basin_meets_progression {a : ℕ} (ha : 0 < a) (hunit : a.Coprime 3)
    (h b r : ℕ) : ∃ t : ℕ, r + 2^h*3^b*t ∈ basin minusControl a := by
  induction h generalizing b r with
  | zero => simpa using minus_ternary_ancestor ha hunit b r
  | succ h ih =>
    by_cases hr : r % 2 = 0
    · obtain ⟨t,ht⟩ := ih b (r/2)
      refine ⟨t, basin_pull (f := minusControl) (y := r/2 + 2^h*3^b*t) ?_ 1 ?_ ht⟩
      · have hpos := ht.1
        rw [pow_succ']
        simp only [Nat.mul_assoc] at hpos ⊢
        omega
      · rw [Function.iterate_one, pow_succ']
        simp only [Nat.mul_assoc]
        unfold minusControl
        split <;> omega
    · obtain ⟨t,ht⟩ := ih (b+1) ((3*r-1)/2)
      refine ⟨t, basin_pull (f := minusControl) (y := (3*r-1)/2+2^h*3^(b+1)*t)
        (by omega) 2 ?_ ht⟩
      rw [pow_succ' 2 h, pow_succ' 3 b]
      have prom : 2^h*(3*3^b)*t = 3*(2^h*3^b*t) := by ring
      rw [prom]
      change minusControl (minusControl _) = _
      simp only [Nat.mul_assoc]
      unfold minusControl
      split <;> split <;> omega

/-- No entire binary--ternary class, even after a height cutoff encoded in
    the starting representative, can belong to one of the three cycle basins. -/
theorem minus_no_residue_certificate (a h b r : ℕ) (ha : a = 1 ∨ a = 5 ∨ a = 17) :
    ∃ t : ℕ, r + 2^h*3^b*t ∉ basin minusControl a := by
  have other (x y : ℕ) (hx : 0 < x) (hu : x.Coprime 3)
      (hxy : Disjoint (basin minusControl x) (basin minusControl y)) :
      ∃ t : ℕ, r + 2^h*3^b*t ∉ basin minusControl y := by
    obtain ⟨t, ht⟩ := minus_basin_meets_progression hx hu h b r
    exact ⟨t, Set.disjoint_left.mp hxy ht⟩
  obtain ⟨h₁,h₂,_⟩ := minus_three_disjoint
  rcases ha with rfl | rfl | rfl
  · exact other 5 1 (by decide) (by decide) h₁.symm
  · exact other 1 5 (by decide) (by decide) h₁
  · exact other 1 17 (by decide) (by decide) h₂

/-- Odd unit inverse children with at most six halving steps. -/
private def children (y : ℕ) : Finset ℕ := (Finset.Icc 1 (22*y)).filter fun x =>
  x%2 = 1 ∧ x%3 ≠ 0 ∧ ∃ e : Fin 7, 3*x-1 = 2^e.val*y

private theorem children_size {y : ℕ} (hy : 0 < y) (hu : y%3 ≠ 0) :
    2 ≤ (children y).card := by
  have pair (i j : Fin 7)
      (hi : (2^i.val*y+1)%3 = 0) (hj : (2^j.val*y+1)%3 = 0)
      (hui : ((2^i.val*y+1)/3)%3 ≠ 0) (huj : ((2^j.val*y+1)/3)%3 ≠ 0)
      (h : 2^i.val*y < 2^j.val*y) (hbi : 2^i.val ≤ 64) (hbj : 2^j.val ≤ 64)
      (hei : 2 ∣ 2^i.val) (hej : 2 ∣ 2^j.val) : 2 ≤ (children y).card := by
    let a := (2^i.val*y+1)/3
    let b := (2^j.val*y+1)/3
    have hab : a ≠ b := by dsimp [a,b]; omega
    have member (k : Fin 7) (hd : (2^k.val*y+1)%3 = 0)
        (hunit : ((2^k.val*y+1)/3)%3 ≠ 0) (hbound : 2^k.val ≤ 64)
        (heven : 2 ∣ 2^k.val) : (2^k.val*y+1)/3 ∈ children y := by
      have hb := Nat.mul_le_mul_right y hbound
      have he := dvd_mul_of_dvd_left heven y
      have hp : 0 < 2^k.val*y := by positivity
      simp only [children,Finset.mem_filter,Finset.mem_Icc]
      exact ⟨⟨by omega,by omega⟩,by omega,hunit,k,by omega⟩
    have subset : ({a,b} : Finset ℕ) ⊆ children y := by
      intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact member i hi hui hbi hei
      · exact member j hj huj hbj hej
    simpa [hab] using Finset.card_le_card subset
  have r := Nat.mod_lt y (by decide : 0 < 9)
  interval_cases h : y%9
  all_goals first | omega |
    first
    | (apply pair 1 5 <;> norm_num <;> omega)
    | (apply pair 4 6 <;> norm_num <;> omega)
    | (apply pair 3 5 <;> norm_num <;> omega)
    | (apply pair 2 6 <;> norm_num <;> omega)
    | (apply pair 1 3 <;> norm_num <;> omega)
    | (apply pair 2 4 <;> norm_num <;> omega)

private theorem children_disjoint {y z : ℕ} (hy : y%2 = 1) (hz : z%2 = 1)
    (hne : y ≠ z) : Disjoint (children y) (children z) := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨_,_,_,i,hi⟩ := Finset.mem_filter.mp hx
  obtain ⟨_,_,_,j,hj⟩ := Finset.mem_filter.mp hx'
  have eq : 2^i.val*y = 2^j.val*z := hi.symm.trans hj
  have ilt := i.isLt
  have jlt := j.isLt
  interval_cases hi' : i.val <;> interval_cases hj' : j.val <;> simp_all <;> omega

/-- At each fixed odd-inverse depth the two children can be counted without
    collisions. This gives a power bound even without analytic density input. -/
theorem minus_branching_count {a : ℕ} (ha : a%2 = 1) (hu : a%3 ≠ 0) (d : ℕ) :
    ∃ S : Finset ℕ, 2^d ≤ S.card ∧
      ∀ x ∈ S, x ≤ 22^d*a ∧ x%2 = 1 ∧ x%3 ≠ 0 ∧ x ∈ basin minusControl a := by
  induction d with
  | zero => exact ⟨{a}, by simp, by
      intro x hx; simp only [Finset.mem_singleton] at hx; subst x
      exact ⟨by simp, ha, hu, by omega, 0, rfl⟩⟩
  | succ d ih =>
    obtain ⟨S,hsize,hs⟩ := ih
    refine ⟨S.biUnion children, ?_, ?_⟩
    · rw [Finset.card_biUnion (fun y hy z hz hne =>
        children_disjoint (hs y hy).2.1 (hs z hz).2.1 hne)]
      calc
        2^(d+1) = 2^d*2 := pow_succ _ _
        _ ≤ S.card*2 := Nat.mul_le_mul_right 2 hsize
        _ = ∑ _y ∈ S, 2 := by simp
        _ ≤ _ := Finset.sum_le_sum fun y hy => children_size (hs y hy).2.2.2.1 (hs y hy).2.2.1
    · intro x hx
      obtain ⟨y,hy,hxy⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hb,ho,hunit,hreach⟩ := hs y hy
      obtain ⟨hh,hodd,hmod,k,hk⟩ := Finset.mem_filter.mp hxy
      obtain ⟨hxpos,hcap⟩ := Finset.mem_Icc.mp hh
      refine ⟨?_,hodd,hmod,?_⟩
      · rw [pow_succ', Nat.mul_assoc]
        exact hcap.trans (Nat.mul_le_mul_left 22 hb)
      · apply basin_pull hxpos (k.val+1) _ hreach
        rw [Function.iterate_succ_apply]
        have hsx : minusControl x = 2^k.val*y := by simp [minusControl,hodd,hk]
        rw [hsx, minus_doubling_ladder]

/-- The finite inequality behind the upper-density gap for three disjoint basins. -/
noncomputable def sample (a X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter (· ∈ basin minusControl a)

theorem minus_count_budget (X : ℕ) :
    (sample 1 X).card + (sample 5 X).card + (sample 17 X).card ≤ X := by
  classical
  have sub (a : ℕ) : sample a X ⊆ Finset.Icc 1 X := Finset.filter_subset _ _
  have sep (a b : ℕ) (h : Disjoint (basin minusControl a) (basin minusControl b)) :
      Disjoint (sample a X) (sample b X) := Finset.disjoint_left.mpr
    (fun _ ha hb => Set.disjoint_left.mp h (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
  obtain ⟨h₁,h₂,h₃⟩ := minus_three_disjoint
  rw [← Finset.card_union_of_disjoint (sep _ _ h₁),
      ← Finset.card_union_of_disjoint (disjoint_sup_left.mpr ⟨sep _ _ h₂, sep _ _ h₃⟩)]
  simpa using Finset.card_le_card (Finset.union_subset (Finset.union_subset (sub 1) (sub 5)) (sub 17))

/-- Eventual linear counts at 5 and 17 bound the root fraction away from one. -/
theorem minus_density_gap {δ₅ δ₁₇ : ℝ} {X₅ X₁₇ : ℕ}
    (h₅ : ∀ X ≥ X₅, δ₅ * X ≤ ((sample 5 X).card : ℝ))
    (h₁₇ : ∀ X ≥ X₁₇, δ₁₇ * X ≤ ((sample 17 X).card : ℝ)) :
    ∀ X ≥ max X₅ X₁₇, ((sample 1 X).card : ℝ) ≤ (1 - δ₅ - δ₁₇) * X := by
  intro X hX
  have hb : ((sample 1 X).card : ℝ) + (sample 5 X).card + (sample 17 X).card ≤ X := by
    exact_mod_cast minus_count_budget X
  linarith [h₅ X ((le_max_left ..).trans hX), h₁₇ X ((le_max_right ..).trans hX)]

/-- A cycle's least phase can exceed the least start in its component. -/
theorem five_control_smaller_ancestor :
    5 ∈ basin (plusControl 5 1) 13 ∧
    (plusControl 5 1)^[10] 13 = 13 ∧
    ∀ i : Fin 10, 13 ≤ (plusControl 5 1)^[i.val] 13 := by
  exact ⟨⟨by decide, 2, by decide⟩, by decide, by decide⟩

/-- A whole plus basin is inherited by a target that can be exponentially
    larger. For odd k the two targets here are odd and prime to three. -/
theorem plus_climb_basin_inclusion (k : ℕ) :
    basin step (2^k-1) ⊆ basin step ((3^k-1)/2) := by
  have bridge (s n : ℕ) : Wave1.ReverseTree.shortIter s n = shortIter s n := by
    induction s generalizing n with
    | zero => rfl
    | succ s ih => exact ih _
  have raw (s n : ℕ) : step^[s] n = iter s n := by
    induction s generalizing n with
    | zero => rfl
    | succ s ih => exact ih _
  obtain ⟨j,_,hj⟩ := Wave1.ReverseTree.shortIter_standard k (2^k-1)
  have hh := allOdd_formula k k 1 (by decide) (by omega)
  simp at hh
  rw [bridge, hh] at hj
  have hp : 3^k % 2 = 1 := by rw [Nat.pow_mod]; simp
  have he : step (3^k-1) = (3^k-1)/2 := by simp [step,show (3^k-1)%2 = 0 by omega]
  rintro x ⟨hx,t,ht⟩
  exact ⟨hx, (j+1)+t, by
    rw [Function.iterate_add_apply, ht, Function.iterate_succ_apply', raw, ← hj, he]⟩

#print axioms comparable_of_common_start
#print axioms minus_three_disjoint
#print axioms minus_invariant
#print axioms minus_doubling_ladder
#print axioms minus_ladder_mem
#print axioms minus_basin_meets_progression
#print axioms minus_no_residue_certificate
#print axioms minus_branching_count
#print axioms minus_count_budget
#print axioms minus_density_gap
#print axioms five_control_smaller_ancestor
#print axioms plus_climb_basin_inclusion

end Basins

namespace Joining

open Wave1.AdelicSpectral

private theorem traj_add (a b n : Nat) :
    trajectory (a+b) n = trajectory b (trajectory a n) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg T ih

/-- A bounded replay that stops at the closed two-point orbit. -/
private def rangesOK (m u z : Nat) : Bool :=
  (z < 229*32) && (List.range 5).all (fun e =>
    !(229*2^e ≤ z && z < 230*2^e) ||
      (m == 135 && ((u == 3 && e == 1) || (u == 4 && e == 0))))

private def audit (m : Nat) : Nat → Nat → Nat → Bool
  | 0, _, z => decide (z ≤ 2)
  | h+1, u, z => z ≤ 2 || (rangesOK m u z && audit m h (u+1) (T z))

set_option maxRecDepth 8192 in
private theorem small_orbit_table : ∀ m : Fin 137, audit m 77 0 m = true := by
  decide

private theorem below_three (z k : Nat) (hz : z ≤ 2) : trajectory k z ≤ 2 := by
  induction k with
  | zero => exact hz
  | succ k ih => simp only [trajectory,T]; split <;> omega

private theorem audit_sound (h m u z k e : Nat) (ha : audit m h u z = true)
    (hl : 229*2^e ≤ trajectory k z) (hr : trajectory k z < 230*2^e) :
    m=135 ∧ ((u+k=3 ∧ e=1) ∨ (u+k=4 ∧ e=0)) := by
  have hi : 1 ≤ 2^e := Nat.one_le_two_pow
  have hz : ¬ z ≤ 2 := fun hz => by have := below_three z k hz; omega
  cases h with
  | zero => simp [audit] at ha; contradiction
  | succ h =>
    simp only [audit,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ha
    obtain ⟨hc,hn⟩ := ha.resolve_left hz
    cases k with
    | zero =>
      change 229*2^e ≤ z at hl
      change z < 230*2^e at hr
      simp only [rangesOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
      have he : e < 5 := by
        by_contra! hge
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hge
        omega
      have hv := hc.2 e (List.mem_range.mpr he)
      simpa [hl,hr] using hv
    | succ k =>
      rw [show k+1=1+k by omega,traj_add] at hl hr
      obtain ⟨a,b⟩ := audit_sound h m (u+1) (T z) k e hn hl hr
      exact ⟨a,by omega⟩

private theorem shadow_bound (s m e : Nat)
    (hl : 229*2^e ≤ trajectory s m) (hr : trajectory s m < 230*2^e) :
    135 ≤ m ∧ 16*3^oddCount s m ≤ 27*(2^s*2^e) := by
  by_cases hm : m < 137
  · obtain ⟨rfl,h⟩ := audit_sound 77 m 0 m s e (small_orbit_table ⟨m,hm⟩) hl hr
    rcases h with ⟨h,rfl⟩ | ⟨h,rfl⟩
    · have : s=3 := by omega
      subst s; decide
    · have : s=4 := by omega
      subst s; decide
  · refine ⟨by omega,?_⟩
    have hn := affine_numerator s m
    have ha := Nat.mul_le_mul_left (3^oddCount s m) (show 137 ≤ m by omega)
    have hb := Nat.mul_le_mul_left (2^s) (Nat.le_of_lt hr)
    rw [show 2^s*(230*2^e)=230*(2^s*2^e) by ring] at hb
    omega

private theorem shadow_lift (s m z v : Nat) (hz : 0 < z)
    (he : trajectory s m = z+3^s*v) :
    ∃ m₀ l, m=m₀+l ∧ trajectory s m₀=z ∧ 3^oddCount s m₀*l=2^s*(3^s*v) := by
  induction s generalizing z v with
  | zero =>
    exact ⟨z,v,by simpa [trajectory] using he,rfl,by simp [oddCount]⟩
  | succ s ih =>
    let x := trajectory s m
    change T x = _ at he
    rw [Nat.pow_succ 3] at he
    by_cases hx : x%2=0
    · have he' : trajectory s m = 2*z+3^s*(6*v) := by
        simp [T,hx] at he
        change x=_
        rw [show 3^s*(6*v)=2*(3^s*3*v) by ring]; omega
      obtain ⟨m₀,l,hm,ht,hw⟩ := ih (2*z) (6*v) (by omega) he'
      refine ⟨m₀,l,hm,by simp [trajectory,ht,T],?_⟩
      simp only [oddCount,ht,Nat.mul_mod_right,ite_true]
      rw [hw,Nat.pow_succ 2,Nat.pow_succ 3]; ring
    · have he' : 3*x+1=2*z+3*(2*(3^s*v)) := by
        simp [T,hx] at he
        rw [show 3*(2*(3^s*v))=2*(3^s*3*v) by ring]; omega
      let w := (2*z-1)/3
      have hW : 3*w+1=2*z ∧ w%2=1 ∧ 0<w := by dsimp [w]; omega
      have hprev : trajectory s m=w+3^s*(2*v) := by
        change x=_; rw [show 3^s*(2*v)=2*(3^s*v) by ring]; omega
      obtain ⟨m₀,l,hm,ht,hw⟩ := ih w (2*v) hW.2.2 hprev
      refine ⟨m₀,l,hm,by simp only [trajectory,ht,T]; rw [ite_eq_right (by omega),hW.1]; omega,?_⟩
      simp only [oddCount,ht,ite_eq_right (show ¬ w%2=0 by omega),Nat.pow_succ]
      calc
        _ = 3*(3^oddCount s m₀*l) := by ring
        _ = _ := by rw [hw]; ring

private theorem end_bound (s m e K : Nat) (hd : 3^s ∣ K)
    (hl : 2^e*(229+27*K) ≤ trajectory s m)
    (hr : trajectory s m < 2^e*(230+27*K)) : 135+16*K ≤ m := by
  obtain ⟨v,rfl⟩ := hd
  let D := 2^e*(27*(3^s*v))
  let z := trajectory s m-D
  have hp : 1 ≤ 2^e := Nat.one_le_two_pow
  rw [Nat.mul_add, Nat.mul_comm (2^e) 229] at hl
  rw [Nat.mul_add, Nat.mul_comm (2^e) 230] at hr
  have hlz : 229*2^e ≤ z := by dsimp [z,D]; omega
  have hrz : z < 230*2^e := by dsimp [z,D]; omega
  have he : trajectory s m=z+3^s*(2^e*(27*v)) := by
    rw [show 3^s*(2^e*(27*v))=D by dsimp [D]; ring]; dsimp [z,D]; omega
  obtain ⟨m₀,l,hm,ht,hw⟩ := shadow_lift s m z _ (by omega) he
  obtain ⟨h135,hW⟩ := shadow_bound s m₀ e (ht ▸ hlz) (ht ▸ hrz)
  have ha := Nat.mul_le_mul_right (16*(3^s*v)) hW
  have hId : (27*(2^s*2^e))*(16*(3^s*v)) = (16*3^oddCount s m₀)*l := by
    calc
      _ = 16*(2^s*(3^s*(2^e*(27*v)))) := by ring
      _ = _ := by rw [←hw]; ring
  rw [hId] at ha
  have hpW : 0 < 16*3^oddCount s m₀ := by positivity
  have := Nat.le_of_mul_le_mul_left ha hpW
  omega

/-- Undo incoming letters against the final all-odd block. The negative shadow
starts at -1. Its magnitude q grows by at most two on each incoming even edge. -/
private theorem peel (s m r e L q K : Nat) (hd : 3^s ∣ K)
    (hL : 2^r*L = 2^e*(230+27*K)) (hq : 0 < q) (hbound : q ≤ 2^e)
    (hx : trajectory s m+q = 3^r*L) : 135+16*K ≤ m := by
  by_cases hr : r=0
  · subst r
    simp only [pow_zero,one_mul] at hL hx
    apply end_bound s m e K hd
    · have hdif : 2^e*(230+27*K)=2^e*(229+27*K)+2^e := by ring
      omega
    · omega
  cases s with
  | zero =>
    change m+q=_ at hx
    have hpow := Nat.mul_le_mul_right L (Nat.pow_le_pow_left (by decide : 2≤3) r)
    have hdiff : 2^e*(230+27*K)=2^e*(229+27*K)+2^e := by ring
    have hge := Nat.le_mul_of_pos_left (229+27*K) (Nat.two_pow_pos e)
    omega
  | succ s =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
    let x := trajectory s m
    have hdiv := (Nat.pow_dvd_pow 3 (show s≤s+1 by omega)).trans hd
    change T x+q=_ at hx
    by_cases he : x%2=0
    · apply peel s m (j+1) (e+1) (2*L) (2*q) K hdiv
      · rw [Nat.pow_succ 2 e,show 2^(j+1)*(2*L)=2*(2^(j+1)*L) by ring,hL]; ring
      · omega
      · rw [Nat.pow_succ]; omega
      · simp [T,he] at hx
        change x+2*q=_
        rw [show 3^(j+1)*(2*L)=2*(3^(j+1)*L) by ring]; omega
    · let q' := (2*q+1)/3
      have hh : 3*(T x+q)=3*(3^j*3*L) := by rw [hx,Nat.pow_succ 3]
      have key : (2*q+1)%3=0 := by
        have hv : T x+q=3*(3^j*L) := by rw [hx,Nat.pow_succ]; ring
        simp [T,he] at hv; omega
      have hq' : 3*q'=2*q+1 ∧ 0<q' ∧ q'≤q := by dsimp [q']; omega
      apply peel s m j e (2*L) q' K hdiv
      · rw [←hL,Nat.pow_succ]; ring
      · exact hq'.2.1
      · omega
      · change x+q' = _
        simp [T,he] at hh
        rw [show 3^j*3*L=3*(3^j*L) by ring] at hh
        rw [show 3^j*(2*L)=2*(3^j*L) by ring]; omega

private theorem shadow_seed (H D N : Nat) :
    ∃ K L, N < 135+16*K ∧ 3^D ∣ K ∧ 2^H*L=230+27*K := by
  let b := Theory.crtTwoThree H (D+3) 0 230
  let P := 2^H*3^(D+3)
  let y := b+P*(230+27*(N+1))
  have hP : 0 < P := by dsimp [P]; positivity
  have hlarge : 230+27*(N+1) ≤ y := by
    have := Nat.le_mul_of_pos_left (230+27*(N+1)) hP
    dsimp [y]; omega
  obtain ⟨_,h₂,h₃⟩ := Theory.crtTwoThree_spec H (D+3) 0 230
  have hy₂ : 2^H ∣ y := by
    apply Nat.dvd_add ((Nat.dvd_iff_mod_eq_zero).mpr (by simpa [b] using h₂))
    exact ⟨3^(D+3)*(230+27*(N+1)),by dsimp [P]; ring⟩
  have hy₃ : 230 ≡ y [MOD 3^(D+3)] := by
    change 230%_= (b+P*(230+27*(N+1)))%_
    have h : P*(230+27*(N+1))=3^(D+3)*(2^H*(230+27*(N+1))) := by dsimp [P]; ring
    rw [h,Nat.add_mul_mod_self_left]; exact h₃.symm
  obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' (show 230≤y by omega)).mp hy₃
  obtain ⟨L,hL⟩ := hy₂
  have he : y=230+27*(3^D*v) := by
    rw [Nat.pow_add] at hv
    have ht : 3^D*3^3*v=27*(3^D*v) := by ring
    omega
  exact ⟨3^D*v,L,by omega,⟨v,rfl⟩,by omega⟩

private theorem all_odd (H y L : Nat) (he : y+1=2^H*L) :
    trajectory H y+1=3^H*L := by
  induction H generalizing y L with
  | zero => simpa [trajectory] using he
  | succ H ih =>
    have hu : y+1=2*(2^H*L) := by rw [he,Nat.pow_succ]; ring
    have ho : y%2≠0 := by omega
    have hr : T y+1=2^H*(3*L) := by
      simp [T,ho]; rw [show 2^H*(3*L)=3*(2^H*L) by ring]; omega
    rw [show H+1=1+H by omega,traj_add]
    change trajectory H (T y)+1=_
    rw [ih _ _ hr,pow_add]; ring

/-- Both fixed initial valuations are three. Arbitrarily large seeds defeat
every smaller seed with either shortcut clock independently at most H. -/
theorem fixed_three_no_shortcut_horizon (H N : Nat) :
    ∃ n, N<n ∧ n%16=7 ∧ 27 ∣ n ∧ ¬81 ∣ n ∧
      ∀ m s t, s≤H → t≤H → trajectory s m=trajectory t n → n≤m := by
  let D := 2*H+4
  obtain ⟨K,L,hN,hd,hL⟩ := shadow_seed H D N
  have hd4 : 81 ∣ K := (Nat.pow_dvd_pow 3 (show 4≤D by dsimp [D]; omega)).trans hd
  obtain ⟨v,hv⟩ := hd4
  let n := 135+16*K
  refine ⟨n,hN,by dsimp [n]; omega,by dsimp [n]; omega,by dsimp [n]; omega,?_⟩
  intro m s t hs ht he
  have h4 : trajectory 4 n=229+27*K := by
    exact (modular_periodicity 4 135 K)
  have hy : trajectory (4+H) n+1=3^H*L := by
    rw [traj_add,h4]
    apply all_odd
    omega
  let j := s+(4+H-t)
  have hj : j≤D := by dsimp [j,D]; omega
  have hx : trajectory j m+1=3^H*L := by
    rw [show j=s+(4+H-t) by rfl,traj_add,he,←traj_add,show t+(4+H-t)=4+H by omega,hy]
  exact peel j m H 0 L 1 K ((Nat.pow_dvd_pow 3 hj).trans hd) (by simpa using hL)
    (by decide) (by decide) hx

private def normal (x : Nat) := if x%2=0 then x/2 else x

private theorem align_raw (s n : Nat) :
    ∃ i, i≤s+1 ∧ trajectory i n=normal (iter s n) := by
  induction s using Nat.strongRecOn generalizing n with
  | ind s ih =>
    cases s with
    | zero =>
      by_cases h : n%2=0
      · exact ⟨1,by decide,by simp [normal,trajectory,T,iter,h]⟩
      · exact ⟨0,by decide,by simp [normal,trajectory,iter,h]⟩
    | succ s =>
      by_cases h : n%2=0
      · obtain ⟨i,hi,he⟩ := ih s (by omega) (T n)
        exact ⟨1+i,by omega,by simpa [traj_add,trajectory,iter,T,step,h] using he⟩
      · have h2 : (3*n+1)%2=0 := by omega
        cases s with
        | zero => exact ⟨1,by decide,by simp [iter,trajectory,T,normal,step,h,h2]⟩
        | succ j =>
          obtain ⟨i,hi,he⟩ := ih j (by omega) (T n)
          exact ⟨1+i,by omega,by simpa [traj_add,trajectory,iter,T,step,h,h2] using he⟩

/-- The same obstruction on the frozen Collatz clock, with the exact two
valuations independent of H and with any lower bound N on the seed. -/
theorem fixed_three_no_standard_horizon (H N : Nat) :
    ∃ n, N<n ∧ n%16=7 ∧ 27 ∣ n ∧ ¬81 ∣ n ∧
      ∀ m s t, s≤H → t≤H → iter s m=iter t n → n≤m := by
  obtain ⟨n,hN,h2,h3,h81,h⟩ := fixed_three_no_shortcut_horizon (H+1) N
  refine ⟨n,hN,h2,h3,h81,?_⟩
  intro m s t hs ht he
  obtain ⟨i,hi,hm⟩ := align_raw s m
  obtain ⟨j,hj,hn⟩ := align_raw t n
  exact h m i j (by omega) (by omega) (hm.trans ((congrArg normal he).trans hn.symm))

#print axioms fixed_three_no_shortcut_horizon
#print axioms fixed_three_no_standard_horizon

end Joining

namespace Cycles

open Collatz.Wave1.AdversarialBarriers

/-- The descending portion consists of odd-to-odd gaps of exactly three. -/
def gapThrees : Nat → List Bool
  | 0 => []
  | j+1 => true :: false :: false :: gapThrees j

private theorem ones_data (j : Nat) :
    ghostMul (List.replicate j true) = 3^j ∧
    ghostSum (List.replicate j true) + 2^j = 3^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    simp only [List.replicate_succ, ghostMul, ghostSum, ih.1, pow_succ]
    omega

private theorem threes_data (j : Nat) :
    (gapThrees j).length = 3*j ∧ ghostMul (gapThrees j) = 3^j ∧
    5*ghostSum (gapThrees j) + 3^j = 8^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    simp only [gapThrees, List.length_cons, ghostMul, ghostSum, ih.1, ih.2.1, pow_succ]
    omega

private theorem rise_growth (j : Nat) : (j+2)*2^j ≤ 2*3^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) j
    simp only [pow_succ]
    nlinarith

private theorem even_power_residues (M : Nat) :
    4^M*4 % 6 = 4 ∧ 9^M*9 % 6 = 3 := by
  induction M with
  | zero => decide
  | succ M ih =>
    constructor
    · rw [pow_succ, Nat.mul_mod (4^M*4) 4, ih.1]
    · rw [pow_succ, Nat.mul_mod (9^M*9) 9, ih.2]

set_option maxHeartbeats 800000 in
/-- At any bound on the tested moduli a nonintegral periodic rational has two
odd phases whose interval contains a representative of *every* residue of every
such modulus. The cyclic gap word uses only gaps one and three. -/
theorem bounded_crt_all_phases (M : Nat) :
    ∃ j p q y : Nat, 0 < j ∧ 0 < p ∧ p < q ∧ Nat.Coprime q 6 ∧
      ghostTrace q (List.replicate j true) p y ∧ ghostTrace q (gapThrees j) y p ∧
      ∀ m r : Nat, 0 < m → m ≤ M →
        ∃ z : Nat, p ≤ q*z ∧ q*z ≤ y ∧ z % m = r % m := by
  let j := 2*M+2
  let a := 2^j
  let b := 3^j
  let c := 8^j
  let q := 5*(a*c-b*b)
  let p := a*(c-b)+5*b*(b-a)
  let y := b*(c-b)+5*c*(b-a)
  have hab : a ≤ b := Nat.pow_le_pow_left (by decide) _
  have hbc : b < c := Nat.pow_lt_pow_left (by decide) (show j ≠ 0 by dsimp [j]; omega)
  have ha : 0 < a := Nat.pow_pos (by decide)
  have hbb : 3*(b*b) ≤ a*c := by
    change 3*(3^j*3^j) ≤ 2^j*8^j
    rw [← Nat.mul_pow, ← Nat.mul_pow]
    change 3*9^(2*M+2) ≤ 16^(2*M+2)
    rw [pow_add, pow_add]
    have := Nat.pow_le_pow_left (by decide : 9 ≤ 16) (2*M)
    norm_num
    omega
  have hq : q+5*(b*b) = 5*(a*c) := by
    have : a*c-b*b+b*b = a*c := Nat.sub_add_cancel (by omega)
    dsimp only [q]; omega
  have hp : p+6*(a*b) = a*c+5*(b*b) := by
    have := Nat.sub_add_cancel hab
    have := Nat.sub_add_cancel hbc.le
    dsimp only [p]; nlinarith
  have hy : y+b*b+5*(a*c) = 6*(b*c) := by
    have := Nat.sub_add_cancel hab
    have := Nat.sub_add_cancel hbc.le
    dsimp only [y]; nlinarith
  have hpos : 0 < p := Nat.add_pos_left (Nat.mul_pos ha (Nat.sub_pos_of_lt hbc)) _
  have hlt : p < q := by nlinarith
  have hres : q%6 = 5 := by
    have e : 2^j % 6 = 4 := by
      dsimp only [j]; rw [pow_add, pow_mul]; norm_num
      exact (even_power_residues M).1
    have f : 3^j % 6 = 3 := by
      dsimp only [j]; rw [pow_add, pow_mul]; norm_num
      exact (even_power_residues M).2
    have g : 8^j % 6 = 4 := by rwa [Nat.pow_mod 8, show 8%6=2 by decide]
    change a%6 = 4 at e
    change b%6 = 3 at f
    change c%6 = 4 at g
    have hm := congrArg (· % 6) hq
    rw [Nat.add_mod, Nat.mul_mod 5 (b*b), Nat.mul_mod b b, f,
      Nat.mul_mod 5 (a*c), Nat.mul_mod a c, e, g] at hm
    omega
  have hsix : Nat.Coprime q 6 := by
    change q.gcd 6 = 1
    rw [Nat.gcd_comm, Nat.gcd_rec, hres]
    decide
  have hodd : q%2 = 1 := by omega
  have hrise : a*(y+q) = b*(p+q) := by
    nlinarith [congrArg (a * ·) hy, congrArg (b * ·) hp,
      congrArg (a * ·) hq, congrArg (b * ·) hq]
  have hg := rise_growth j
  change (j+2)*a ≤ 2*b at hg
  have hheight : M*q ≤ y := by
    have hn : j = 2*M+2 := rfl
    by_contra! h
    have hh := Nat.mul_lt_mul_of_pos_left h ha
    nlinarith [Nat.mul_le_mul_right q hg]
  refine ⟨j,p,q,y, by dsimp [j]; omega, hpos, hlt, hsix, ?_, ?_, ?_⟩
  · apply ghostTrace_of_equation _ _ _ _ hodd
    rw [List.length_replicate, (ones_data j).1]
    have hs := (ones_data j).2
    change ghostSum (List.replicate j true) + a = b at hs
    change a*y = b*p+ghostSum (List.replicate j true)*q
    nlinarith only [hrise, congrArg (· * q) hs]
  · apply ghostTrace_of_equation _ _ _ _ hodd
    rw [(threes_data j).1, pow_mul, (threes_data j).2.1]
    have hs := (threes_data j).2.2
    change 5*ghostSum (gapThrees j) + b = c at hs
    change c*p = b*y + ghostSum (gapThrees j)*q
    nlinarith only [congrArg (· * q) hs, congrArg (c * ·) hp,
      congrArg (b * ·) hy, congrArg (c * ·) hq, congrArg (b * ·) hq]
  · intro m r hm hM
    by_cases hz : r%m = 0
    · exact ⟨m, by nlinarith, by nlinarith [Nat.mul_le_mul_right q hM], by simp [hz]⟩
    · have hr := Nat.mod_lt r hm
      exact ⟨r%m, hlt.le.trans (Nat.le_mul_of_pos_right q (by omega)), by nlinarith [Nat.mul_le_mul_right q (show r%m ≤ M by omega)],
        Nat.mod_mod _ _⟩

#print axioms bounded_crt_all_phases

/-- Interpret a fixed-length mask in chronological order, low bit first. -/
def maskWord (bits mask : Nat) := (List.range bits).map (Nat.testBit mask)

set_option maxRecDepth 4000 in
/-- Two explicit unrestricted-gap cycles attaining denominator 29. -/
theorem denominator_twenty_nine :
    let w := maskWord 65 0x4a0fac39efeef2ff
    let v := maskWord 65 0x95a7cc86feb2ff7b
    w.length = 65 ∧ v.length = 65 ∧ w.count true = 41 ∧ v.count true = 41 ∧
    Nat.Coprime 3811 29 ∧ Nat.Coprime 7055 29 ∧
    ghostTrace 29 w 3811 3811 ∧ ghostTrace 29 v 7055 7055 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  all_goals
    apply ghostTrace_of_equation _ _ _ _ (by decide)
    decide

#print axioms denominator_twenty_nine

end Cycles

namespace Rewriting

open Collatz.Wave2.Rewriting
open Collatz.Wave2.Rewriting.Digit

/-- A homogeneous natural matrix on a score and a one-hot state column.
The first row consists of `mult d` and the `cost q d`. The remaining
rows move every state to the single state `color d`. -/
structure Interpretation (n : Nat) where
  start : Fin n
  color : Digit → Fin n
  mult : Digit → Nat
  cost : Fin n → Digit → Nat
  positive : ∀ d, 0 < mult d

private def push (I : Interpretation n) (d : Digit) (s : Nat × Fin n) : Nat × Fin n :=
  (I.mult d * s.1 + I.cost s.2 d, I.color d)

def wordState (I : Interpretation n) (w : Word) : Nat × Fin n :=
  w.foldr (push I) (0, I.start)

/-- Linear score and state after a local word, as a function of the entering score. -/
private structure Form (n : Nat) where
  slope : Nat
  offset : Nat
  state : Fin n

private def Form.atScore (e : Form n) (x : Nat) : Nat × Fin n :=
  (e.slope * x + e.offset, e.state)

private def extendForm (I : Interpretation n) (d : Digit) (e : Form n) : Form n :=
  ⟨I.mult d * e.slope, I.mult d * e.offset + I.cost e.state d, I.color d⟩

private theorem eval_extend (I : Interpretation n) (d : Digit) (e : Form n) (x : Nat) :
    (extendForm I d e).atScore x = push I d (e.atScore x) := by
  simp [extendForm, Form.atScore, push, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

private def readForm (I : Interpretation n) (w : Word) (e : Form n) :=
  w.foldr (extendForm I) e

private theorem eval_read (I : Interpretation n) (w : Word) (e : Form n) (x : Nat) :
    (readForm I w e).atScore x = w.foldr (push I) (e.atScore x) := by
  induction w with
  | nil => rfl
  | cons d w ih => exact (eval_extend I d _ x).trans (congrArg (push I d) ih)

private abbrev Beats (l r : Form n) := r.slope ≤ l.slope ∧ r.offset < l.offset
private abbrev LocalTest (I : Interpretation n) (l r : Form n) :=
  Beats l r ∧ (∀ i : Fin 2, Beats (extendForm I (bin i) l) (extendForm I (bin i) r)) ∧
               (∀ j : Fin 3, Beats (extendForm I (ter j) l) (extendForm I (ter j) r))

private abbrev Strong (I : Interpretation n) (a b : Nat × Fin n) :=
  b.1 < a.1 ∧ ∀ d, (push I d b).1 < (push I d a).1

private theorem beats_sound {l r : Form n} (h : Beats l r) (x : Nat) :
    (r.atScore x).1 < (l.atScore x).1 :=
  Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right x h.1) h.2

private theorem test_sound {I : Interpretation n} {l r : Form n} (h : LocalTest I l r)
    (x : Nat) : Strong I (l.atScore x) (r.atScore x) := by
  refine ⟨beats_sound h.1 x, fun d => ?_⟩
  cases d with
  | bin i => simpa only [← eval_extend] using beats_sound (h.2.1 i) x
  | ter j => simpa only [← eval_extend] using beats_sound (h.2.2 j) x

private theorem strong_push {I : Interpretation n} {a b} (h : Strong I a b) (d : Digit) :
    Strong I (push I d a) (push I d b) := by
  refine ⟨h.2 d, fun e => ?_⟩
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (h.2 d) (I.positive e)) _

/-- Both arithmetic and all three leading rules are retained, with the indicated swaps. -/
inductive SelectedConvert (swapOn : Fin 2 → Fin 3 → Bool) : Word → Word → Prop where
  | swap (i j w) : swapOn i j = true → SelectedConvert swapOn (ter j :: bin i :: w)
      (bin (lowBit i j) :: ter (carry i j) :: w)
  | leading (j) : SelectedConvert swapOn [ter j] (lead j)
  | outer (d) {u v} : SelectedConvert swapOn u v → SelectedConvert swapOn (d :: u) (d :: v)

inductive SelectedRewrite (swapOn : Fin 2 → Fin 3 → Bool) : Word → Word → Prop where
  | convert {u v} : SelectedConvert swapOn u v → SelectedRewrite swapOn u v
  | even (w) : SelectedRewrite swapOn (bin 0 :: w) w
  | odd (w) : SelectedRewrite swapOn (bin 1 :: w) (ter 2 :: w)

theorem selected_subsystem {on : Fin 2 → Fin 3 → Bool} {u v}
    (h : SelectedRewrite on u v) : Rewrite u v := by
  cases h with
  | even => exact .even _
  | odd => exact .odd _
  | convert c =>
    apply Rewrite.convert
    induction c with
    | swap i j w _ => exact .swap i j w
    | leading j => exact .leading j
    | outer d _ ih => exact .outer d ih

private structure Checked (I : Interpretation n) (on : Fin 2 → Fin 3 → Bool) : Prop where
  swaps : ∀ i j, on i j = true → ∀ q : Fin n,
    LocalTest I (readForm I [ter j, bin i] ⟨1,0,q⟩)
                (readForm I [bin (lowBit i j), ter (carry i j)] ⟨1,0,q⟩)
  leads : ∀ j, LocalTest I (readForm I [ter j] ⟨0,0,I.start⟩)
                            (readForm I (lead j) ⟨0,0,I.start⟩)
  even : ∀ q : Fin n, Beats (extendForm I (bin 0) ⟨1,0,q⟩) ⟨1,0,q⟩
  odd : ∀ q : Fin n, Beats (extendForm I (bin 1) ⟨1,0,q⟩) (extendForm I (ter 2) ⟨1,0,q⟩)

private theorem checked_strict {I : Interpretation n} {on} (ck : Checked I on)
    {u v : Word} (h : SelectedRewrite on u v) : (wordState I v).1 < (wordState I u).1 := by
  cases h with
  | even =>
    have t := beats_sound (ck.even (wordState I v).2) (wordState I v).1
    simp only [eval_extend] at t
    simpa [Form.atScore, wordState] using t
  | odd w =>
    have t := beats_sound (ck.odd (wordState I w).2) (wordState I w).1
    simp only [eval_extend] at t
    simpa [Form.atScore, wordState] using t
  | convert c =>
    suffices aux : Strong I (wordState I u) (wordState I v) from aux.1
    induction c with
    | swap i j w hon =>
      have t := test_sound (ck.swaps i j hon (wordState I w).2) (wordState I w).1
      simp only [eval_read] at t
      simpa [Form.atScore, wordState] using t
    | leading j =>
      have t := test_sound (ck.leads j) 0
      simp only [eval_read] at t
      simpa [Form.atScore, wordState] using t
    | outer d _ ih => exact strong_push ih d

private def table {α : Type} (f t zero one two : α) : Digit → α
  | bin i => if i = 0 then f else t
  | ter j => if j = 0 then zero else if j = 1 then one else two

/-- Keep every swap except f2 → 1f. -/
def tenSwaps (i : Fin 2) (j : Fin 3) := !(i == 0 && j == 2)

/-- With columns (score, internal flag, initial flag) these are 3 by 3 matrices. -/
def tenMatrix : Interpretation 2 where
  start := 1
  color := fun _ => 0
  mult := table 2 2 4 4 2
  cost := fun q => if q = 0 then table 7 1 18 10 0 else table 7 17 18 22 16
  positive := by
    rintro (i|j)
    · exact (by decide : ∀ i : Fin 2, 0 < table 2 2 4 4 2 (bin i)) i
    · exact (by decide : ∀ j : Fin 3, 0 < table 2 2 4 4 2 (ter j)) j

private theorem ten_checked : Checked tenMatrix tenSwaps := by constructor <;> decide

theorem ten_strict {u v} (h : SelectedRewrite tenSwaps u v) :
    (wordState tenMatrix v).1 < (wordState tenMatrix u).1 := checked_strict ten_checked h

theorem ten_terminates : WellFounded (fun v u => SelectedRewrite tenSwaps u v) :=
  Subrelation.wf (fun h => ten_strict h) (measure (fun w => (wordState tenMatrix w).1)).wf

/-- Both Wave 2 swaps consuming ternary 1, and the missing swap f2 → 1f. -/
def eightSwaps (i : Fin 2) (j : Fin 3) := j == 1 || (i == 0 && j == 2)

/-- Columns consist of the score and four one-hot states, with state 3 initial. -/
def eightMatrix : Interpretation 4 where
  start := 3
  color := table 0 1 1 2 0
  mult := fun _ => 1
  cost := fun q => match q.val with
    | 0 => table 8 19 23 24 18
    | 1 => table 1 1 8 15 0
    | 2 => table 1 12 16 17 11
    | _ => table 1 22 23 17 21
  positive := by intro; decide

private theorem eight_checked : Checked eightMatrix eightSwaps := by constructor <;> decide

theorem eight_strict {u v} (h : SelectedRewrite eightSwaps u v) :
    (wordState eightMatrix v).1 < (wordState eightMatrix u).1 := checked_strict eight_checked h

theorem eight_terminates : WellFounded (fun v u => SelectedRewrite eightSwaps u v) :=
  Subrelation.wf (fun h => eight_strict h) (measure (fun w => (wordState eightMatrix w).1)).wf

/-- The sole rule absent from the ten-rule interpretation, in all digit contexts. -/
inductive F2Step : Word → Word → Prop where
  | swap (w) : F2Step (ter 2 :: bin 0 :: w) (bin 0 :: ter 1 :: w)
  | outer (d) {u v} : F2Step u v → F2Step (d :: u) (d :: v)

theorem full_step_split {u v} (h : Rewrite u v) :
    SelectedRewrite tenSwaps u v ∨ F2Step u v := by
  cases h with
  | even => exact .inl (.even _)
  | odd => exact .inl (.odd _)
  | convert h =>
    suffices hc : SelectedConvert tenSwaps u v ∨ F2Step u v from hc.imp (.convert ·) id
    induction h with
    | swap i j w =>
      by_cases active : tenSwaps i j = true
      · exact .inl (.swap i j w active)
      · have ij : i = 0 ∧ j = 2 := (by decide :
          ∀ i j, tenSwaps i j ≠ true → i = 0 ∧ j = 2) i j active
        obtain ⟨rfl,rfl⟩ := ij
        exact .inr (.swap _)
    | leading j => exact .inl (.leading j)
    | outer d _ ih => exact ih.imp (.outer d ·) (.outer d ·)

private theorem state_cons (I : Interpretation n) (d : Digit) (w : Word) :
    wordState I (d::w) = push I d (wordState I w) := rfl

theorem f2_inflation {u v} (h : F2Step u v) :
    (wordState tenMatrix v).1 ≤ 4 * (wordState tenMatrix u).1 := by
  suffices aux : (wordState tenMatrix v).1 ≤ 4 * (wordState tenMatrix u).1 ∧
      (wordState tenMatrix v).2 = (wordState tenMatrix u).2 from aux.1
  induction h with
  | swap w =>
    have hc := (by decide : ∀ c : Fin 2, c = 0 ∨ c = 1) (wordState tenMatrix w).2
    rcases hc with q | q <;>
      simp only [state_cons, push] <;> rw [q] <;> norm_num [tenMatrix, table] <;> omega
  | @outer d u v _ ih =>
    simp only [state_cons, push, ih.2, and_true]
    nlinarith [Nat.mul_le_mul_left (tenMatrix.mult d) ih.1]

/-- The first count records ordinary steps, the second the exceptional swaps. -/
inductive CountedTrace : Nat → Nat → Word → Word → Prop where
  | nil (u) : CountedTrace 0 0 u u
  | ordinary {r e u v w} : SelectedRewrite tenSwaps u v → CountedTrace r e v w →
      CountedTrace (r+1) e u w
  | exceptional {r e u v w} : F2Step u v → CountedTrace r e v w → CountedTrace r (e+1) u w

theorem full_trace_counted (path : Nat → Word) (N : Nat)
    (h : ∀ i < N, Rewrite (path i) (path (i+1))) :
    ∃ r e, r+e = N ∧ CountedTrace r e (path 0) (path N) := by
  induction N generalizing path with
  | zero => exact ⟨0,0,rfl,.nil _⟩
  | succ N ih =>
    obtain ⟨r,e,hn,ht⟩ := ih (fun i => path (i+1)) (fun i hi => h (i+1) (by omega))
    rcases full_step_split (h 0 (by omega)) with a | a
    · exact ⟨r+1,e,by omega,.ordinary a ht⟩
    · exact ⟨r,e+1,by omega,.exceptional a ht⟩

/-- A full trace of length N with e exceptional swaps has at most 4^e W₀
ordinary steps. The final score is also charged to the same budget. -/
theorem counted_trace_budget {r e u v} (h : CountedTrace r e u v) :
    r + (wordState tenMatrix v).1 ≤ 4^e * (wordState tenMatrix u).1 := by
  induction h with
  | nil => simp
  | @ordinary r e u v w h _ ih =>
    have hdrop := Nat.mul_lt_mul_of_pos_left (ten_strict h) (by positivity : 0 < 4^e)
    omega
  | @exceptional r e u v w h _ ih =>
    rw [pow_succ, Nat.mul_assoc]
    exact ih.trans (Nat.mul_le_mul_left _ (f2_inflation h))

private def reserve (s : Nat × Fin 4) : Nat × Fin 4 := (s.1 + 19, s.2)

private theorem push_reserve (d) (s) :
    push eightMatrix d (reserve s) = reserve (push eightMatrix d s) := by
  simp [push, reserve, eightMatrix, Nat.add_right_comm]

private theorem read_reserve (w : Word) (s) :
    w.foldr (push eightMatrix) (reserve s) = reserve (w.foldr (push eightMatrix) s) := by
  induction w with
  | nil => rfl
  | cons d w ih => exact (congrArg (push eightMatrix d) ih).trans (push_reserve d _)

private theorem input_reserve (s : Nat × Fin 4) :
    (⟨1,19,s.2⟩ : Form 4).atScore s.1 = reserve s := by simp [Form.atScore, reserve]

/-- Any omitted swap increases this additive matrix score by at most eighteen. -/
theorem eight_full_cost {u v} (h : Rewrite u v) :
    (wordState eightMatrix v).1 ≤ (wordState eightMatrix u).1 + 18 := by
  cases h with
  | even => have ht := eight_strict (SelectedRewrite.even (swapOn := eightSwaps) v); omega
  | odd w => have ht := eight_strict (SelectedRewrite.odd (swapOn := eightSwaps) w); omega
  | convert h =>
    suffices hb : Strong eightMatrix (reserve (wordState eightMatrix u)) (wordState eightMatrix v) by
      have ht := hb.1
      simp only [reserve] at ht
      omega
    induction h with
    | swap i j w =>
      have cert : ∀ i j (q : Fin 4),
          LocalTest eightMatrix (readForm eightMatrix [ter j, bin i] ⟨1,19,q⟩)
            (readForm eightMatrix [bin (lowBit i j), ter (carry i j)] ⟨1,0,q⟩) := by decide
      have ht := test_sound (cert i j (wordState eightMatrix w).2) (wordState eightMatrix w).1
      simp only [eval_read, input_reserve, read_reserve] at ht
      simpa [wordState, Form.atScore] using ht
    | leading j =>
      have cert : ∀ j, LocalTest eightMatrix (readForm eightMatrix [ter j] ⟨0,19,eightMatrix.start⟩)
                 (readForm eightMatrix (lead j) ⟨0,0,eightMatrix.start⟩) := by decide
      have ht := test_sound (cert j) 0
      simp only [eval_read] at ht
      have hs : (⟨0,19,eightMatrix.start⟩ : Form 4).atScore 0 = reserve (0,eightMatrix.start) := rfl
      rw [hs,read_reserve] at ht
      simpa [wordState, Form.atScore] using ht
    | outer d _ ih =>
      rw [state_cons, state_cons, ← push_reserve]
      exact strong_push ih d

/-- Count marked transitions among the first N steps of a path. -/
def markedSteps (flag : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => markedSteps flag n + (if flag n then 1 else 0)

/-- Mark the three swaps omitted from the eight-rule system. Every full
trace pays a unit per step using its initial score and at most 19 per mark. -/
theorem eight_trace_frequency (path : Nat → Word) (flag : Nat → Bool) (N : Nat)
    (full : ∀ i < N, Rewrite (path i) (path (i+1)))
    (unmarked : ∀ i < N, flag i = false → SelectedRewrite eightSwaps (path i) (path (i+1))) :
    N + (wordState eightMatrix (path N)).1 ≤
      (wordState eightMatrix (path 0)).1 + 19 * markedSteps flag N := by
  induction N with
  | zero => simp [markedSteps]
  | succ n ih =>
    have prev := ih (fun i hi => full i (by omega)) (fun i hi => unmarked i (by omega))
    cases q : flag n with
    | false =>
      have ht := eight_strict (unmarked n (by omega) q)
      simp only [markedSteps,q,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
      omega
    | true =>
      have ht := eight_full_cost (full n (by omega))
      simp only [markedSteps,q,↓reduceIte,Nat.mul_add,Nat.mul_one]
      omega

#print axioms selected_subsystem
#print axioms ten_strict
#print axioms ten_terminates
#print axioms eight_strict
#print axioms eight_terminates
#print axioms full_step_split
#print axioms f2_inflation
#print axioms full_trace_counted
#print axioms counted_trace_budget
#print axioms eight_full_cost
#print axioms eight_trace_frequency

end Rewriting

end Collatz.Wave3.RedTeam
