import Collatz.Wave6.Wave6RedTeam
import Collatz.Wave6.StatefulRewritingAndTiles
import Collatz.Theory.KrasikovLagariasAndDensity

/-! # Wave 7D · Density separation, scalar envelopes, finite return ranks and exact flights -/

namespace Collatz.Wave7.RedTeam.Dynamics

open Filter Collatz.Theory Collatz.Wave3.RedTeam.Basins
open scoped Topology

def Toy (n : ℕ) : ℕ := (n + 7 * (n % 2)) / 2

def Tao13 (T : ℕ → ℕ) : Prop :=
  ∀ f : ℕ → ℝ, Tendsto f atTop atTop →
    HasLogDensity {n : ℕ | 0 < n ∧ ∃ k : ℕ, (T^[k] n : ℝ) ≤ f n} 1

def PositiveBasins (T : ℕ → ℕ) : Prop :=
  ∀ a : ℕ, 0 < a → ¬ 3 ∣ a → 0 < lowerNaturalDensity (basin T a)

def UniversalOne (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ k : ℕ, T^[k] n = 1

/-- The least significant bit describes the first step. -/
def word : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => n % 2 + 2 * word k (Toy n)

private theorem word_lt (k n : ℕ) : word k n < 2^k := by
  induction k generalizing n with
  | zero => simp [word]
  | succ k ih =>
    have := ih (Toy n)
    simp only [word, pow_succ]
    omega

private theorem affine (k n : ℕ) : 2^k * Toy^[k] n = n + 7 * word k n := by
  induction k generalizing n with
  | zero => simp [word]
  | succ k ih =>
    rw [pow_succ', Function.iterate_succ_apply, Nat.mul_assoc, ih, word]
    unfold Toy
    omega

private theorem positive (n : ℕ) (h : 0 < n) : 0 < Toy n := by
  unfold Toy
  omega

private theorem bounded_visit (n : ℕ) : ∃ k : ℕ, Toy^[k] n ≤ 7 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n ≤ 7
    · exact ⟨0,h⟩
    · have hd : Toy n < n := by unfold Toy; omega
      obtain ⟨k,hk⟩ := ih (Toy n) hd
      exact ⟨k+1, by simpa only [Function.iterate_succ_apply] using hk⟩

private theorem toy_tao : Tao13 Toy := by
  classical
  intro f hf
  let A : Set ℕ := {n | 0 < n ∧ ∃ k : ℕ, (Toy^[k] n : ℝ) ≤ f n}
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hf.eventually_ge_atTop 7)
  have hfinite : Aᶜ.Finite := (Set.finite_Iic (N+1)).subset (by
    intro n hn
    by_contra he
    have hge : N ≤ n := by change ¬ n ≤ N+1 at he; omega
    obtain ⟨k,hk⟩ := bounded_visit n
    exact hn ⟨by change ¬ n ≤ N+1 at he; omega, k,
      (show (Toy^[k] n : ℝ) ≤ 7 by exact_mod_cast hk).trans (hN n hge)⟩)
  have hzero : HasNaturalDensity Aᶜ 0 := by
    simpa using HasNaturalDensity.of_finset hfinite.toFinset
  simpa [A] using hzero.compl.hasLogDensity

/-- If two sums have the same dyadic endpoint, the parity word is uniquely determined. -/
private theorem word_of_endpoint {n a w k : ℕ} (hw : w < 2^k)
    (h : n+7*w=2^k*a) : Toy^[k] n = a := by
  have hzero : n + 7 * word k n ≡ n + 7*w [MOD 2^k] := by
    rw [← affine, h]
    simp [Nat.ModEq]
  have hword : word k n ≡ w [MOD 2^k] :=
    Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 2 7).pow_left k)
      (hzero.add_left_cancel' n)
  have he := hword.eq_of_lt_of_lt (word_lt k n) hw
  have ht := affine k n
  rw [he,h] at ht
  exact Nat.eq_of_mul_eq_mul_left (by positivity) ht

private theorem shrink_eight (a : ℕ) : Toy^[3] (8*a) = a := by
  apply word_of_endpoint (w := 0) (by decide)
  simp

/-- A full block of dyadic reverse words gives distinct positive visitors. -/
private theorem basin_block (k a : ℕ) (ha : 0 < a) :
    2^k ≤ countingFn (basin Toy a) (2^k*(8*a)) := by
  classical
  let d := 2^k
  let f : ℕ → ℕ := fun t => d*(8*a)-7*t
  have ha' : d*8 ≤ d*(8*a) := Nat.mul_le_mul_left d (by omega)
  have hf (t : ℕ) (ht : t < d) : 0 < f t ∧ f t+7*t=d*(8*a) := by
    dsimp [f]
    omega
  nth_rw 1 [show 2^k=(Finset.range d).card by simp [d]]
  unfold countingFn
  apply Finset.card_le_card_of_injOn f
  · intro t ht
    have ht' := Finset.mem_range.mp ht
    have ht'': t < d := ht'
    obtain ⟨hp,he⟩ := hf t ht''
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp, by change f t ≤ d*(8*a); omega⟩,
      hp,3+k,by rw [Function.iterate_add_apply, word_of_endpoint ht'' he, shrink_eight]⟩
  · intro t ht u hu h
    have ht' := (hf t (Finset.mem_range.mp ht)).2
    have hu' := (hf u (Finset.mem_range.mp hu)).2
    omega

/-- The lower density bound holds even at targets divisible by three. -/
theorem toy_basin_lower (a : ℕ) (ha : 0 < a) :
    1 / (16 * (a : ℝ)) ≤ lowerNaturalDensity (basin Toy a) := by
  classical
  apply le_liminf_of_le (isBoundedUnder_of_eventually_le
    (.of_forall (naturalDensityRatio_le_one (basin Toy a)))).isCoboundedUnder_ge
  filter_upwards [eventually_ge_atTop (8*a)] with X hX
  let b := 8*a
  let k := Nat.log 2 (X/b)
  have hb : 0 < b := by dsimp [b]; omega
  have hlo : 2^k*b ≤ X :=
    (Nat.le_div_iff_mul_le hb).mp (Nat.pow_log_le_self 2 (by
      have : 0 < X/b := Nat.div_pos (by exact hX) hb
      omega))
  have hhi : X < (2^k*2)*b := (Nat.div_lt_iff_lt_mul hb).mp (by
    simpa only [pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X/b))
  have hc : 2^k ≤ countingFn (basin Toy a) X := by
    apply (basin_block k a ha).trans
    unfold countingFn
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right hlo))
  have he : X ≤ countingFn (basin Toy a) X * (16*a) := by
    calc
      X ≤ (2^k*2)*b := hhi.le
      _ = 2^k*(16*a) := by dsimp [b]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ hc
  unfold naturalDensityRatio
  rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast (show 0 < X by omega))]
  simpa using (show (X : ℝ) ≤ (countingFn (basin Toy a) X : ℝ) * (16*(a : ℝ)) by exact_mod_cast he)

private theorem cycle_bad : ¬ UniversalOne Toy := by
  intro hall
  obtain ⟨k,hk⟩ := hall 3 (by decide)
  have hstep {x : ℕ} (hx : x = 3 ∨ x = 5 ∨ x = 6) :
      Toy x = 3 ∨ Toy x = 5 ∨ Toy x = 6 := by
    rcases hx with rfl | rfl | rfl <;> decide
  have h (t : ℕ) : Toy^[t] 3 = 3 ∨ Toy^[t] 3 = 5 ∨ Toy^[t] 3 = 6 := by
    induction t with
    | zero => exact Or.inl rfl
    | succ t ih => rw [Function.iterate_succ_apply']; exact hstep ih
  rcases h k with hh|hh|hh <;> omega

/-- On any single ternary residue, one complete dyadic block realizes every
length-k chronological parity vector exactly once. -/
def fiberWord (a b k : ℕ) (j : Fin (2^k)) : Fin (2^k) :=
  ⟨word k (a+3^b*j.val),word_lt _ _⟩

theorem parity_bijection (a b k : ℕ) : Function.Bijective (fiberWord a b k) := by
  apply Finite.injective_iff_bijective.mp
  intro i j he
  have hh : word k (a+3^b*i.val) = word k (a+3^b*j.val) := congrArg Fin.val he
  have hsum : a+3^b*i.val + 7*word k (a+3^b*i.val) ≡
      a+3^b*j.val + 7*word k (a+3^b*j.val) [MOD 2^k] := by
    rw [← affine, ← affine]
    simp [Nat.ModEq]
  rw [hh] at hsum
  have hc := (hsum.add_right_cancel' _).add_left_cancel' a
  apply Fin.ext
  exact (Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 2 3).pow_left k).pow_right b) hc).eq_of_lt_of_lt i.isLt j.isLt

private theorem offset_perm (a b : ℕ) :
    Function.Surjective (fun r : Fin (3^b) =>
      (⟨(a+7*r.val)%(3^b), Nat.mod_lt _ (by positivity)⟩ : Fin (3^b))) := by
  apply Finite.surjective_of_injective
  intro i j he
  have hc : a+7*i.val ≡ a+7*j.val [MOD 3^b] := congrArg Fin.val he
  apply Fin.ext
  exact (Nat.ModEq.cancel_left_of_coprime
    ((by decide : Nat.Coprime 3 7).pow_left b) (hc.add_left_cancel' a)).eq_of_lt_of_lt i.isLt j.isLt

/-- Exact ternary transition histogram on actual starts a+3^b*j, 0 ≤ j < 2^k.
Each endpoint occurs floor(2^k/3^b) or ceil(2^k/3^b) times. -/
theorem ternary_histogram (a b k y : ℕ) :
    ∃ r < 3^b, a+7*r ≡ 2^k*y [MOD 3^b] ∧
      (2^k).count (fun j => Toy^[k] (a+3^b*j) ≡ y [MOD 3^b]) =
      2^k / 3^b + if r < 2^k % 3^b then 1 else 0 := by
  classical
  obtain ⟨r,hr⟩ := offset_perm a b
    (⟨(2^k*y)%(3^b), Nat.mod_lt _ (by positivity)⟩ : Fin (3^b))
  have hr' : a + 7*r.val ≡ 2^k*y [MOD 3^b] := congrArg Fin.val hr
  have cond (j : ℕ) : Toy^[k] (a+3^b*j) ≡ y [MOD 3^b] ↔
      word k (a+3^b*j) ≡ r.val [MOD 3^b] := by
    have hbase : a+3^b*j ≡ a [MOD 3^b] := by simp [Nat.ModEq]
    have hlin : 2^k * Toy^[k] (a+3^b*j) ≡ a+7*word k (a+3^b*j) [MOD 3^b] := by
      rw [affine]; exact hbase.add_right _
    constructor
    · intro h
      have hw := (hlin.symm.trans (h.mul_left (2^k))).trans hr'.symm
      exact Nat.ModEq.cancel_left_of_coprime
        ((by decide : Nat.Coprime 3 7).pow_left b) (hw.add_left_cancel' a)
    · intro h
      have hh := hlin.trans (((h.mul_left 7).add_left a).trans hr')
      exact Nat.ModEq.cancel_left_of_coprime
        (((by decide : Nat.Coprime 3 2).pow_left b).pow_right k) hh
  refine ⟨r.val,r.isLt,hr',?_⟩
  have cardEq : (2^k).count (fun j => Toy^[k] (a+3^b*j) ≡ y [MOD 3^b]) =
      (2^k).count (fun w => w ≡ r.val [MOD 3^b]) := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    apply Finset.card_bij (fun j _ => word k (a+3^b*j))
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (word_lt _ _),
        (cond j).mp (Finset.mem_filter.mp hj).2⟩
    · intro i hi j hj he
      let i' : Fin (2^k) := ⟨i,Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩
      let j' : Fin (2^k) := ⟨j,Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩
      exact congrArg Fin.val ((parity_bijection a b k).1 (show fiberWord a b k i' =
        fiberWord a b k j' from Fin.ext he))
    · intro w hw
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hw).1
      obtain ⟨j,hj⟩ := (parity_bijection a b k).2 ⟨w,hlt⟩
      have hv : word k (a+3^b*j.val) = w := congrArg Fin.val hj
      refine ⟨j.val,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt,(cond j.val).mpr ?_⟩,hv⟩
      rw [hv]
      exact (Finset.mem_filter.mp hw).2
  rw [cardEq,Nat.count_modEq_card _ (by positivity),Nat.mod_eq_of_lt r.isLt]

/-- Every starting ternary class mixes to uniform at each fixed conductor,
with at most one sample of discrepancy per atom at every finite time. -/
theorem ternary_mixing (a b y : ℕ) :
    Tendsto (fun k : ℕ =>
      (((2^k).count (fun j => Toy^[k] (a+3^b*j) ≡ y [MOD 3^b]) : ℕ) : ℝ) / 2^k)
      atTop (𝓝 (1 / (3:ℝ)^b)) := by
  let Q := 3^b
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hb : 0 < (Q : ℝ) := by exact_mod_cast hQ
  let H (k : ℕ) := (2^k).count (fun j => Toy^[k] (a+3^b*j) ≡ y [MOD 3^b])
  have bound (k : ℕ) : 1/(Q:ℝ) - 1/(2:ℝ)^k ≤ (H k:ℝ)/2^k ∧
      (H k:ℝ)/2^k ≤ 1/(Q:ℝ) + 1/(2:ℝ)^k := by
    let D := 2^k
    have hd : 0 < (D : ℝ) := by dsimp [D]; positivity
    obtain ⟨r,_,_,hr⟩ := ternary_histogram a b k y
    change H k = D / Q + (if r < D%Q then 1 else 0) at hr
    have hdiv := Nat.div_add_mod D Q
    have hm := Nat.mod_lt D hQ
    have hn : D ≤ Q*(H k)+Q ∧ Q*(H k) ≤ D+Q := by
      rw [hr, Nat.mul_add]
      split_ifs <;> simp only [mul_one,mul_zero,add_zero] <;> omega
    have castD : (D:ℝ) = (2:ℝ)^k := by simp [D]
    rw [← castD]
    have hlo : (D : ℝ) ≤ Q*(H k:ℝ)+Q := by exact_mod_cast hn.1
    have hhi : (Q : ℝ)*(H k:ℝ) ≤ D+Q := by exact_mod_cast hn.2
    constructor <;> field_simp <;> linarith
  have zero : Tendsto (fun k : ℕ => 1/(2:ℝ)^k) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  have const : Tendsto (fun _ : ℕ => 1/(Q:ℝ)) atTop (𝓝 (1/(Q:ℝ))) := tendsto_const_nhds
  have hh := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using const.sub zero) (by simpa using const.add zero)
    (fun k => (bound k).1) (fun k => (bound k).2)
  simpa [Q,H] using hh

/-- The positive toy system simultaneously has all three controls and a genuine
3-cycle disjoint from the marked point. -/
theorem toy_separation : (∀ n, 0 < n → 0 < Toy n) ∧ Tao13 Toy ∧ PositiveBasins Toy ∧
    (∀ a b k, Function.Bijective (fiberWord a b k)) ∧
    (∀ a b k y : ℕ, ∃ r < 3^b, a+7*r ≡ 2^k*y [MOD 3^b] ∧
      (2^k).count (fun j => Toy^[k] (a+3^b*j) ≡ y [MOD 3^b]) =
        2^k / 3^b + if r < 2^k % 3^b then 1 else 0) ∧
    (Toy 3 = 5 ∧ Toy 5 = 6 ∧ Toy 6 = 3) ∧ ¬ UniversalOne Toy := by
  exact ⟨positive,toy_tao, fun a ha _ => (by positivity : (0 : ℝ) < 1/(16*(a : ℝ))).trans_le
    (toy_basin_lower a ha), parity_bijection, ternary_histogram, by decide, cycle_bad⟩

/-- The ordinary instance is exactly the frozen target; a map-uniform
implication from the two density conditions has a positive countermodel. -/
theorem no_uniform_density_transfer :
    (UniversalOne Collatz.step ↔ Collatz.Conjecture) ∧
    ¬ (∀ T : ℕ → ℕ, (∀ n, 0 < n → 0 < T n) → Tao13 T → PositiveBasins T → UniversalOne T) := by
  refine ⟨Collatz.Wave5.RedTeam.plus_member_iff_conjecture, fun h => cycle_bad ?_⟩
  exact h Toy positive toy_tao toy_separation.2.2.1

/-- The ordinary minus control, conditional exactly on its external minima and
predecessor estimates. Its failure to hit 1 is proved by the signed cycle. -/
theorem minus_conditional
    (hGGM : Tao13 Collatz.Wave1.AdversarialBarriers.minusControl)
    (hCount : Collatz.Wave5.RedTeam.predecessorCountInput
      Collatz.Wave1.AdversarialBarriers.minusControl) :
    let T := Collatz.Wave1.AdversarialBarriers.minusControl
    Tao13 T ∧ PositiveBasins T ∧ ¬ UniversalOne T := by
  refine ⟨hGGM, fun a ha h3 => ?_, Collatz.Wave5.RedTeam.signed_norm_counterexample.2⟩
  have h := Collatz.Wave5.RedTeam.positive_basin_of_count hCount ha h3
  unfold Collatz.Wave3.DensityAmplification.lowerNaturalDensity at h
  rwa [Collatz.Wave4.densityAt_eq_naturalDensityRatio] at h

/-- The ordinary maps used by the signed backward-bank census. -/
abbrev bankRaw (minus : Bool) : ℕ → ℕ :=
  if minus then Wave1.AdversarialBarriers.minusControl else
    Wave1.AdversarialBarriers.plusControl 3 991

/-- Count odd *sources* on the first L raw steps of an actual orbit. -/
def rawOdds (T : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L+1, n => n % 2 + rawOdds T L (T n)

private theorem raw_one_step (s : Bool) (n : ℕ) (hn : n ≠ 1) :
    n*5^(n%2) ≤ 2*bankRaw s n := by
  by_cases h : n%2 = 0
  · cases s <;> simp [bankRaw, Wave1.AdversarialBarriers.minusControl,
      Wave1.AdversarialBarriers.plusControl, h] <;> omega
  · have ho : n%2 = 1 := by omega
    cases s <;> simp [bankRaw, Wave1.AdversarialBarriers.minusControl,
      Wave1.AdversarialBarriers.plusControl, ho] <;> omega

private theorem raw_path_cost (s : Bool) (L n : ℕ)
    (prior : ∀ i < L, (bankRaw s)^[i] n ≠ 1) :
    n*5^(rawOdds (bankRaw s) L n) ≤ 2^L*(bankRaw s)^[L] n := by
  induction L generalizing n with
  | zero => simp [rawOdds]
  | succ L ih =>
    have head := raw_one_step s n (prior 0 (by omega))
    have tail := ih (bankRaw s n) (fun i hi => by
      rw [← Function.iterate_succ_apply]
      exact prior (i+1) (by omega))
    rw [rawOdds, pow_add, Function.iterate_succ_apply, pow_succ']
    calc
      _ ≤ (2*bankRaw s n)*5^(rawOdds (bankRaw s) L (bankRaw s n)) := by
        simpa only [mul_assoc] using Nat.mul_le_mul_right (5^(rawOdds (bankRaw s) L (bankRaw s n))) head
      _ ≤ _ := by simpa only [mul_assoc] using Nat.mul_le_mul_left 2 tail

/-- Any first-hit path actually represented in a height-capped bank has this
cost, even if its height cap is discarded. -/
theorem signed_bank_first_hit_cost (s : Bool) (L n : ℕ)
    (prior : ∀ i < L, (bankRaw s)^[i] n ≠ 1) (hit : (bankRaw s)^[L] n = 1) :
    n*5^(rawOdds (bankRaw s) L n) ≤ 2^L := by
  simpa only [hit,mul_one] using raw_path_cost s L n prior

/-- The raw even-step count is at least log₂ of the starting height. -/
theorem signed_bank_halving_budget (s : Bool) (L n : ℕ)
    (prior : ∀ i < L, (bankRaw s)^[i] n ≠ 1) (hit : (bankRaw s)^[L] n = 1) :
    n ≤ 2^(L-rawOdds (bankRaw s) L n) := by
  have bits (j x : ℕ) : rawOdds (bankRaw s) j x ≤ j := by
    induction j generalizing x with
    | zero => simp [rawOdds]
    | succ j ih => rw [rawOdds]; have := ih (bankRaw s x); omega
  let o := rawOdds (bankRaw s) L n
  apply Nat.le_of_mul_le_mul_right (c := 2^o) _ (by positivity)
  calc
    n*2^o ≤ n*5^o := Nat.mul_le_mul_left n (Nat.pow_le_pow_left (by decide) _)
    _ ≤ 2^L := signed_bank_first_hit_cost s L n prior hit
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel (bits L n)]

/-- Finite binomial lower-tail estimate at the rational tilt 11/14. -/
theorem word_weight_tail (k t : ℕ) (ht : t ≤ k) :
    (11^t*14^(k-t))*(∑ i ∈ Finset.range (t+1), k.choose i) ≤ 25^k := by
  rw [Finset.mul_sum, show 25 = 11+14 by decide, add_pow]
  calc
    _ ≤ ∑ i ∈ Finset.range (t+1), 11^i*14^(k-i)*k.choose i := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ t := by simpa using Finset.mem_range.mp hi
      apply Nat.mul_le_mul_right
      calc
        _ = 11^i * (11^(t-i)*14^(k-t)) := by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hi']
        _ ≤ 11^i * (14^(t-i)*14^(k-t)) := by gcongr; decide
        _ = _ := by rw [← pow_add,show t-i+(k-t) = k-i by omega]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (by intros; omega)

private theorem bank_cut_constant : (25^25 : ℕ)^99 ≤ 2^2450 * (11^11 * 14^14)^99 := by
  decide +kernel

private theorem weighted_power_transfer {A W B V n d : ℕ} (hw : 0 < W)
    (h : W^d*A ≤ B^d) (hc : B^n ≤ V*W^n) : A^n ≤ V^d := by
  apply Nat.le_of_mul_le_mul_left (c := (W^n)^d) _ (by positivity)
  calc
    _ = (W^d * A)^n := by rw [mul_pow (W^d) A, pow_right_comm W n d]
    _ ≤ (B^d)^n := Nat.pow_le_pow_left h _
    _ = (B^n)^d := pow_right_comm _ _ _
    _ ≤ (V * W^n)^d := Nat.pow_le_pow_left hc _
    _ = _ := by rw [mul_pow,mul_comm]

/-- On blocks of length 25d, ≤11d odd bits cost at least a 1/99 loss in
the base-two exponent, certified entirely by an integer comparison. -/
theorem bank_binomial_exponent (d : ℕ) :
    (∑ i ∈ Finset.range (11*d+1), (25*d).choose i)^99 ≤ 2^(2450*d) := by
  rw [pow_mul 2 2450 d]
  apply weighted_power_transfer (W := 11^11 * 14^14) (B := 25^25) (by positivity) _ bank_cut_constant
  have h := word_weight_tail (25*d) (11*d) (by omega)
  rwa [show 25*d-11*d=14*d by omega, pow_mul 11 11 d, pow_mul 14 14 d,
    ← mul_pow, pow_mul 25 25 d] at h

end Collatz.Wave7.RedTeam.Dynamics

namespace Collatz.Wave7.RedTeam

open Filter
open scoped Topology

/-- A sublinear cardinality *upper bound* gives geometric loss per ternary digit. -/
theorem bank_coverage_bound {y b k : ℕ} {A α : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ α)
    (h : y < 3^k) (size : (b : ℝ) ≤ A * (y : ℝ)^α) :
    (b : ℝ) / (3:ℝ)^k ≤ A * ((3:ℝ)^k)^(α-1) := by
  have hy : (y : ℝ) ≤ (3:ℝ)^k := by exact_mod_cast h.le
  have hp : 0 < (3:ℝ)^k := by positivity
  rw [Real.rpow_sub hp, Real.rpow_one, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (size.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hy ha) hA)) hp.le

theorem bank_coverage_tends_zero {y b : ℕ → ℕ} {A α : ℝ} (hA : 0 ≤ A)
    (hα : 0 ≤ α) (hs : α < 1) (hm : ∀ᶠ k in atTop, y k < 3^k)
    (hb : ∀ᶠ k in atTop, (b k : ℝ) ≤ A * (y k : ℝ)^α) :
    Tendsto (fun k => (b k : ℝ) / (3:ℝ)^k) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity)
    (hm.and hb |>.mono fun _ h => bank_coverage_bound hA hα h.1 h.2)
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 3))
  simpa [Function.comp_def, neg_sub] using ht.const_mul A

/-- Keeping a bank below the modulus alone permits constant coverage,
even for banks of distinct positive odd integers. -/
theorem height_only_odd_bank (k : ℕ) :
    let B := (Finset.range (3^k)).image (fun i : ℕ => 2*i+1)
    (∀ x ∈ B, 0 < x ∧ Odd x ∧ x < 3^(k+1)) ∧
      (B.card : ℝ) / (3:ℝ)^(k+1) = 1/3 := by
  intro B
  constructor
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp hi
    refine ⟨by omega,⟨i,rfl⟩,?_⟩
    rw [pow_succ]; omega
  · have hcard : B.card = 3^k := by
      dsimp [B]
      rw [Finset.card_image_of_injective _ (by
        intro i j he
        change 2*i+1 = 2*j+1 at he
        omega), Finset.card_range]
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    field_simp

/-- Even the actual signed log gap fits the scalar tests eventually.
The choice S is one above the ceiling of K log₂3, leaving room on both sides.
The floor and constants are fixed before the eventual circuit count. -/
theorem scalar_envelope_obstruction (F : ℕ) (β C D μ : ℝ)
    (hβ : 1 < β) (_hC : 0 < C) (hD : 0 < D) (hμ : 0 < μ) :
    ∀ᶠ m : ℕ in atTop, ∃ N K S : ℕ, F < N ∧ m ≤ K ∧ K+m ≤ S ∧
      C * (K:ℝ)^(-μ) ≤ (S:ℝ)*Real.log 2 - (K:ℝ)*Real.log 3 ∧
      (S:ℝ)*Real.log 2 - (K:ℝ)*Real.log 3 < (m:ℝ)/N ∧
      (K:ℝ) ≤ D * m * (Real.log ((N:ℝ)+1) / Real.log 2) * β^m := by
  let N := F+1
  let H := Real.log ((N:ℝ)+1) / Real.log 2
  have ln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN : 0 < (N:ℝ) := by dsimp [N]; positivity
  have hH : 0 < H := div_pos (Real.log_pos (by linarith)) ln2
  have hK : Tendsto (fun m : ℕ => (4:ℝ)*m) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hd := ((tendsto_rpow_neg_atTop hμ).comp hK).const_mul C
  have hlow : ∀ᶠ m : ℕ in atTop, C*((4:ℝ)*m)^(-μ) < Real.log 2 :=
    (tendsto_order.mp (by simpa [Function.comp_def] using hd :
      Tendsto (fun m : ℕ => C*((4:ℝ)*m)^(-μ)) atTop (𝓝 0))).2 _ ln2
  have hhigh : ∀ᶠ m : ℕ in atTop, 2 * Real.log 2 * N < (m:ℝ) :=
    tendsto_atTop.mp tendsto_natCast_atTop_atTop _ |>.mono
      (fun _ (h : 2 * Real.log 2 * N + 1 ≤ _) => by linarith)
  have hbudget := tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hβ) (4/(D*H))
  filter_upwards [hlow, hhigh, hbudget] with m hlo hhi hbud
  let K := 4*m
  let x := (K:ℝ) * Real.log 3 / Real.log 2
  let S := ⌈x⌉₊ + 1
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hs₁ := Nat.le_ceil x
  have hs₂ := Nat.ceil_lt_add_one hx
  have hxid : x * Real.log 2 = (K:ℝ)*Real.log 3 := div_mul_cancel₀ _ ln2.ne'
  have hsval : (S:ℝ) = (⌈x⌉₊:ℝ)+1 := by simp [S]
  have klo : Real.log 2 ≤ (S:ℝ)*Real.log 2 - (K:ℝ)*Real.log 3 := by
    rw [hsval, ← hxid]; nlinarith [mul_le_mul_of_nonneg_right hs₁ ln2.le]
  have khi : (S:ℝ)*Real.log 2 - (K:ℝ)*Real.log 3 < 2*Real.log 2 := by
    rw [hsval, ← hxid]; nlinarith [mul_lt_mul_of_pos_right hs₂ ln2]
  have hk : (K:ℝ) = 4*m := by simp [K]
  rw [hk] at klo
  have slope : 5 * Real.log 2 ≤ 4 * Real.log 3 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<2^5) (by norm_num : (2:ℝ)^5 ≤ 3^4)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  refine ⟨N,K,S,by simp [N],by dsimp [K]; omega,?_,?_,khi.trans ((lt_div_iff₀ hN).mpr hhi),?_⟩
  · have h := mul_le_mul_of_nonneg_left slope (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    have hs : (K:ℝ)+m ≤ (S:ℝ) := (le_of_mul_le_mul_right (a := Real.log 2)
      (by rw [add_mul, hk]; nlinarith) ln2)
    exact_mod_cast hs
  · rw [hk]; exact hlo.le.trans klo
  · rw [hk]
    have hb := (div_le_iff₀ (mul_pos hD hH)).mp hbud
    calc 4*(m:ℝ) ≤ (β^m*(D*H))*m := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = _ := by dsimp [H]; ring

/-- An explicit sufficient onset for the two reduced inequalities. The integer
digit is strictly larger than the positive real root, including at exact powers. -/
theorem reduced_scalar_onset (F m : ℕ) (C D β μ : ℝ) (H : ℕ → ℝ)
    (hm : 0 < m) (hC : 0 ≤ C) (hμ : 0 < μ) :
    let N := F + 1
    let q := ⌊(C * (N : ℝ)) ^ μ⁻¹⌋₊ + 1
    let K := m * q
    let S := 2 * K
    (q : ℝ) ≤ D * H N * β^m → F < N ∧ m ≤ K ∧ K + m ≤ S ∧
      C * (K : ℝ)^(-μ) < (m : ℝ)/N ∧
      (K : ℝ) ≤ D * m * H N * β^m := by
  intro N q K S hcap
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hq : 0 < q := Nat.zero_lt_succ _
  have hmK : m ≤ K := Nat.le_mul_of_pos_right _ hq
  have hqK : q ≤ K := Nat.le_mul_of_pos_left _ hm
  have kpos : 0 < (K : ℝ) := by exact_mod_cast hm.trans_le hmK
  have base : 0 ≤ C * (N : ℝ) := mul_nonneg hC hN.le
  have root_lt : (C * (N : ℝ)) ^ μ⁻¹ < (q : ℝ) := by
    simpa [q] using Nat.lt_floor_add_one ((C * (N : ℝ)) ^ μ⁻¹)
  have power_lt := Real.rpow_lt_rpow (Real.rpow_nonneg base _) root_lt hμ
  rw [Real.rpow_inv_rpow base hμ.ne'] at power_lt
  have power_le := Real.rpow_le_rpow (Nat.cast_nonneg q) (show (q : ℝ) ≤ K by
    exact_mod_cast hqK) hμ.le
  refine ⟨Nat.lt_succ_self F, hmK, by dsimp [S]; omega, ?_, ?_⟩
  · rw [Real.rpow_neg kpos.le, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.rpow_pos_of_pos kpos _) hN]
    have mone : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact power_lt.trans_le (power_le.trans
      (le_mul_of_one_le_left (Real.rpow_nonneg kpos.le _) mone))
  · calc
      (K : ℝ) = (m : ℝ) * q := Nat.cast_mul _ _
      _ ≤ (m : ℝ) * (D * H N * β^m) := mul_le_mul_of_nonneg_left hcap (by positivity)
      _ = _ := by ring

/-- Eliminating K gives a necessary condition for any reduced scalar witness. -/
theorem reduced_scalar_necessary {N K m : ℕ} {C D β μ : ℝ} {H : ℕ → ℝ}
    (hN : 0 < N) (hK : 0 < K) (hμ : 0 ≤ μ)
    (hlo : C * (K : ℝ)^(-μ) < (m : ℝ)/N)
    (hhi : (K : ℝ) ≤ D * m * H N * β^m) :
    C * N < (m : ℝ) * (D * m * H N * β^m)^μ := by
  have kp : 0 < (K : ℝ) := by exact_mod_cast hK
  rw [Real.rpow_neg kp.le, ← div_eq_mul_inv, div_lt_div_iff₀
    (Real.rpow_pos_of_pos kp _) (by exact_mod_cast hN)] at hlo
  exact hlo.trans_le (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow kp.le hhi hμ) (by positivity))

open Collatz.Wave1.AdelicSpectral (T)
open Collatz.Wave6.Stateful (clock returnRank)
open Collatz.Wave2.Rewriting Collatz.Wave2.Rewriting.Digit
open Collatz.Wave4.RewritingAndTiles.Matrices
open Collatz.Wave6.ConeGuard Collatz.Wave6.PrefixGuard

private theorem clock_large (k x : ℕ) (big : 2^k ≤ x) : clock k x = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have hp : 0 < (2:ℕ)^k := by positivity
    rw [pow_succ] at big
    have dec : x ≤ 2*T x := by unfold T; split <;> omega
    simp [clock, show x ≠ 1 by omega, ih _ (by omega : 2^k ≤ T x)]

private theorem clock_run (s t d : ℕ) (big : 2 < 2^s*d) (tail : 2^t ≤ 3^s*d-1) :
    clock (s+t) (2^s*d-1) = s+t := by
  induction s generalizing d with
  | zero => simpa using clock_large t (d-1) (by simpa using tail)
  | succ s ih =>
    have hp : 0 < 2^s*d := by rw [pow_succ] at big; nlinarith
    have step : T (2^(s+1)*d-1) = 2^s*(3*d)-1 := by
      rw [pow_succ, show 2^s*2*d = 2*(2^s*d) by ring,
        show 2^s*(3*d) = 3*(2^s*d) by ring]
      unfold T
      split <;> omega
    have hbig : 2 < 2^s*(3*d) := by nlinarith
    have ht : 2^t ≤ 3^s*(3*d)-1 := by simpa [pow_succ, Nat.mul_assoc] using tail
    rw [Nat.succ_add, clock, ite_eq_right (by omega), step, ih _ hbig ht]

private theorem full_clock_iff (h n : ℕ) :
    clock h n = h ↔ ∀ k < h, T^[k] n ≠ 1 := by
  induction h generalizing n with
  | zero => simp [clock]
  | succ h ih =>
    by_cases one : n = 1
    · subst n
      constructor
      · simp [clock]
      · intro bad
        exact (bad 0 (by omega) rfl).elim
    · rw [clock, ite_eq_right one, Nat.add_left_inj, ih]
      constructor
      · intro hall k hk
        cases k with
        | zero => exact one
        | succ k => exact hall k (by omega)
      · intro hall k hk
        exact hall (k+1) (by omega)

/-- Reversing the order of core selection and *all* horizons would give an
ordinary nonhitting start. -/
theorem permanent_clock_iff (n : ℕ) :
    (∀ h, clock h n = h) ↔ ¬ ∃ k, Collatz.iter k n = 1 := by
  have he (k : ℕ) : T^[k] n = Collatz.Wave1.AdelicSpectral.trajectory k n := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
  rw [← Collatz.Wave1.AdelicSpectral.reaches_one_iff]
  constructor
  · rintro hall ⟨k,hk⟩
    exact (full_clock_iff _ _ |>.mp (hall (k+1))) k (by omega) ((he k).trans hk)
  · intro bad h
    exact (full_clock_iff _ _).mpr fun k _ hit => bad ⟨k,(he k).symm.trans hit⟩

private theorem clock_shorten (j k x : ℕ) (le : j ≤ k) (full : clock k x = k) :
    clock j x = j := by
  induction j generalizing k x with
  | zero => rfl
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      by_cases he : x = 1
      · simp [clock, he] at full
      · simp only [clock, ite_eq_right he, Nat.add_left_inj] at full ⊢
        exact ih _ _ (by omega) full

private theorem clock_pad (a k x : ℕ) (pos : 0 < x) :
    clock (a+k) (2^a*x) = a+clock k x := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hp : 0 < 2^a*x := by positivity
    rw [pow_succ, show 2^a*2*x = 2*(2^a*x) by ring, Nat.succ_add]
    simp [clock, show 2*(2^a*x) ≠ 1 by omega, T, ih, Nat.succ_add]

private def spelling (a s : ℕ) (d : Digit) : Word :=
  List.replicate a (bin 0) ++ (List.replicate s (bin 1) ++ [bin 1, d])

private theorem spell_val (a s : ℕ) (d : Digit) (hd : value [d] = 3) :
    value (spelling a s d) = 2^a*(2^(s+3)-1) := by
  have tail (k : ℕ) : value (List.replicate k (bin 1) ++ [bin 1,d])+1 = 2^(k+3) := by
    induction k with
    | zero => change 2*value [d]+1+1 = 8; omega
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append]
      change 2*value (List.replicate k (bin 1) ++ [bin 1,d])+1+1 = 2^((k+3)+1)
      rw [pow_succ]; omega
  induction a with
  | zero => simpa [spelling] using (show value (List.replicate s (bin 1) ++ [bin 1,d]) =
      2^(s+3)-1 by have := tail s; omega)
  | succ a ih =>
    simpa [spelling,List.replicate_succ,value,pow_succ,Nat.mul_assoc,Nat.mul_comm,
      Nat.mul_left_comm] using ih

private theorem spell_edge (a s : ℕ) :
    TaggedStep 8 (spelling a s (ter 0)) (spelling a s (bin 1)) := by
  have lift (p : Word) : TaggedConvert 8 (p++[ter 0]) (p++[bin 1]) := by
    induction p with
    | nil => exact .leading 0
    | cons d p ih => exact .outer d ih
  apply TaggedStep.convert
  simpa [spelling,List.append_assoc] using
    lift (List.replicate a (bin 0) ++ List.replicate s (bin 1) ++ [bin 1])

private theorem leading_tag {k u v} (e : TaggedConvert k u v) :
    u ≠ [] ∧ v ≠ [] ∧ (u.getLast? = some (ter 0) → v.getLast? = some (bin 1) → k = 8) := by
  induction e with
  | swap i j w =>
    refine ⟨List.cons_ne_nil _ _,List.cons_ne_nil _ _,?_⟩
    cases w <;> simp_all
  | leading j => fin_cases j <;> decide
  | outer d _ ih =>
    exact ⟨List.cons_ne_nil _ _,List.cons_ne_nil _ _,by
      simpa only [List.getLast?_cons_of_ne_nil ih.1,List.getLast?_cons_of_ne_nil ih.2.1]
        using ih.2.2⟩

private theorem last_tag {k u v} (e : TaggedStep k u v) (hu : u.getLast? = some (ter 0))
    (hv : v.getLast? = some (bin 1)) : k = 8 := by
  cases e with
  | even => cases v <;> simp_all
  | odd w => cases w <;> simp_all
  | convert c => exact (leading_tag c).2.2 hu hv

private theorem spell_not_combined {a s : ℕ} (u v : Word)
    (hu : u = spelling a s (ter 0)) (hv : v = spelling a s (bin 1))
    (unit : value u % 3 ≠ 0) (cone : ¬InCone (value u)) (pre : ¬MarkedPrefix u v) :
    ¬Combined u v := by
  have h1 : u.getLast? = some (ter 0) := by simp [hu,spelling]
  have h2 : v.getLast? = some (bin 1) := by simp [hv,spelling]
  rintro ((⟨k,st,hk|hd⟩ | ⟨_,hc⟩) | hp)
  · exact hk (last_tag st h1 h2)
  · exact unit hd
  · exact cone hc
  · exact pre hp

private theorem pow4_mod3 (s : ℕ) : 4^s % 3 = 1 := by
  induction s with
  | zero => decide
  | succ s ih => rw [pow_succ,Nat.mul_mod]; omega

/-- For each finite list of permitted cores and each fixed allowance, one new
odd core defeats the entire dyadic ray, even with log₂(value) extra shortcuts. -/
theorem uncovered_rank_ray (A : Finset ℕ) (allow : ℕ) :
    ∃ c : ℕ, 1 < c ∧ c % 4 = 3 ∧ ¬ 3 ∣ c ∧ ∀ a : ℕ,
      (∀ b ∈ A, ∀ j : ℕ, 2^a*c ≠ 2^j*b) ∧
      ∃ u v : Word, TaggedStep 8 u v ∧ value u = 2^a*c ∧ value v = 2^a*c ∧
        ¬ Combined u v ∧
        (∀ h ≤ allow + (value u).log2, clock h (value u) = h ∧
          ∀ W, returnRank h W u = returnRank h W v) := by
  let t := allow + A.sup id + 1
  let s := 2*t + 3
  let c := 2^s - 1
  have hp : 0 < (4:ℕ)^t := by positivity
  have form : 2^s = 4^t*8 := by
    dsimp [s]; rw [pow_add,pow_mul]; norm_num
  have hc : 1 < c := by dsimp [c]; omega
  have h4 : c%4 = 3 := by dsimp [c]; omega
  have h3 : ¬3 ∣ c := by
    have hm := pow4_mod3 t
    dsimp [c]; omega
  have hcodd : Odd c := Nat.odd_iff.mpr (by omega)
  have sc : s < 2^s := Nat.lt_two_pow_self
  have outside : ∀ b ∈ A, b < c := by
    intro b hb
    have bound : b ≤ A.sup id := Finset.le_sup (f := id) hb
    dsimp [s,t,c] at *; omega
  have htail : 2^allow ≤ 3^s-1 := by
    have h1 : allow+1 ≤ s := by dsimp [s,t]; omega
    have h2 := Nat.pow_le_pow_right (by decide : 0<2) h1
    have h3s := Nat.pow_le_pow_left (by decide : 2≤3) s
    have hp2 : 0 < (2:ℕ)^allow := by positivity
    rw [pow_succ] at h2; omega
  have base : clock (s+allow) c = s+allow := by
    simpa [c] using clock_run s allow 1 (by simp; omega) (by simpa using htail)
  refine ⟨c,hc,h4,h3,fun a => ⟨?_,?_⟩⟩
  · intro b hb j heq
    have hd : c ∣ 2^j*b := heq ▸ dvd_mul_left c (2^a)
    have db := (hcodd.coprime_two_right.pow_right j).dvd_of_dvd_mul_left hd
    have hbpos : 0 < b := by
      by_contra! hn; have : b = 0 := by omega
      rw [this,mul_zero] at heq
      exact (Nat.ne_of_gt (Nat.mul_pos (by positivity) (by omega))) heq
    exact (outside b hb).not_ge (Nat.le_of_dvd hbpos db)
  · let u := spelling a (2*t) (ter 0)
    let v := spelling a (2*t) (bin 1)
    have hu : value u = 2^a*c := spell_val _ _ _ (by decide)
    have hv : value v = 2^a*c := spell_val _ _ _ (by decide)
    refine ⟨u,v,spell_edge _ _,hu,hv,?_,?_⟩
    · apply spell_not_combined u v rfl rfl
      · rw [hu]
        intro he
        exact (Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero he)).elim (fun hp => by
          have := Nat.prime_three.dvd_of_dvd_pow hp; omega) h3
      · rw [hu]
        rintro ⟨b,j,z,he,hz,eqn⟩
        have same : c = z := by
          have dc : c ∣ 2^b*z := he ▸ dvd_mul_left c (2^a)
          have dz : z ∣ 2^a*c := he.symm ▸ dvd_mul_left z (2^b)
          exact Nat.dvd_antisymm
            ((hcodd.coprime_two_right.pow_right b).dvd_of_dvd_mul_left dc)
            (((Nat.odd_iff.mpr hz).coprime_two_right.pow_right a).dvd_of_dvd_mul_left dz)
        subst z
        cases j with
        | zero => simp at eqn
        | succ j => rw [pow_succ] at eqn; omega
      · rintro ⟨p,he,_⟩
        have hh := congrArg List.reverse he
        simp [u,spelling,List.reverse_append] at hh
    · intro h hh
      have hcpos : 0 < 2^a*c := by positivity
      have lh : (2^a*c).log2 < a+s := (Nat.log2_lt hcpos.ne').mpr (by
        rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left (by dsimp [c]; omega) (by positivity))
      have full := clock_pad a (s+allow) c (by omega)
      rw [base] at full
      rw [hu] at hh ⊢
      have he := clock_shorten h _ _ (by omega : h ≤ a+(s+allow)) full
      exact ⟨he, fun W => by simp [returnRank,hu,hv,he]⟩

/-- One core suffices for *all fixed clocks* if the dyadic exponent can be
chosen after the clock. Every exponent at least the clock works. -/
theorem fixed_core_for_fixed_clocks (A : Finset ℕ) :
    ∃ c : ℕ, 1 < c ∧ ¬3 ∣ c ∧ ∀ h a : ℕ, h ≤ a →
      (∀ b ∈ A, ∀ j : ℕ, 2^a*c ≠ 2^j*b) ∧
      ∃ u v : Word, TaggedStep 8 u v ∧ value u = 2^a*c ∧ ¬Combined u v ∧
        ∀ W, returnRank h W u = returnRank h W v := by
  obtain ⟨c,hc,_,unit,ray⟩ := uncovered_rank_ray A 0
  refine ⟨c,hc,unit,fun h a hav => ?_⟩
  obtain ⟨out,u,v,edge,hu,_,miss,sat⟩ := ray a
  have hp : 0 < 2^a*c := by positivity
  have height : a ≤ (2^a*c).log2 := (Nat.le_log2 hp.ne').mpr
    (Nat.le_mul_of_pos_right _ (by omega))
  exact ⟨out,u,v,edge,hu,miss,(sat h (by rw [hu]; omega)).2⟩

/-- At a fixed conversion edge, equality at every clock and every clipping
width is exactly failure to reach one in the ordinary map. -/
theorem permanent_rank_tie_iff {u v : Word} (edge : Convert u v) :
    (∀ h W, returnRank h W u = returnRank h W v) ↔ ¬∃ k, Collatz.iter k (value u) = 1 := by
  rw [← permanent_clock_iff]
  constructor
  · intro ties h
    have bounded (k x : ℕ) : clock k x ≤ k := by
      induction k generalizing x with
      | zero => rfl
      | succ k ih => simp only [clock]; split <;> first | omega | exact Nat.succ_le_succ (ih _)
    by_contra ne
    have strict := Collatz.Wave6.Stateful.captured_strict (h := h) (Rewrite.convert edge)
      (lt_of_le_of_ne (bounded h _) ne)
    exact strict.ne (ties h _).symm
  · intro full h W
    simp [returnRank, (conversion_sound edge).1, full]

end Collatz.Wave7.RedTeam

namespace Collatz.Wave7.RedTeam.Flight

/-- Sorted join result 14, using the least nonnegative dyadic lift. -/
def champion : ℕ := 8280361215792189357267563282656499147345339776817794317524949245072965226403953921853327851828859945366324648254766801019444124001527609217564188983856611708861408960559886978900155436908508893942662710993768082110010021211246164792208871037440715750181682098863997059502204609440863787803751560045608555333051100267305049310305225034577703591578908256937135569225355633758468284977882398479689468231567955558529279077939854164450444357632336997440985716542765121806005602374632299151442385954000564994783804937677131620258140541594793821410344762600980151525620188108362427458134042341219955770148513697415672369016

private def aboveTo (floor target : ℕ) : ℕ → ℕ → Bool
  | 0, n => n == target
  | k+1, n => decide (floor ≤ n) && aboveTo floor target k (Collatz.step n)

private theorem aboveTo_sound {floor target k n : ℕ} (h : aboveTo floor target k n = true) :
    Collatz.iter k n = target ∧ ∀ j < k, floor ≤ Collatz.iter j n := by
  induction k generalizing n with
  | zero => simpa [aboveTo, Collatz.iter] using h
  | succ k ih =>
    obtain ⟨hn,ht⟩ : floor ≤ n ∧ aboveTo floor target k (Collatz.step n) = true := by
      simpa [aboveTo] using h
    obtain ⟨hit,early⟩ := ih ht
    refine ⟨hit, ?_⟩
    intro j hj
    cases j with
    | zero => exact hn
    | succ j => exact early j (by omega)

private theorem iter_join (a b n : ℕ) : Collatz.iter (a+b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => simpa [Nat.succ_add, Collatz.iter] using ih (Collatz.step n)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 8000000 in
theorem first_floor : Collatz.iter 20189 champion = 1893115126138408107445 ∧
    1893115126138408107445 < 2^71 ∧ ∀ j < 20189, 2^71 ≤ Collatz.iter j champion := by
  have h := aboveTo_sound (by decide +kernel :
    aboveTo (2^71) 1893115126138408107445 20189 champion = true)
  exact ⟨h.1, by decide, h.2⟩

set_option maxRecDepth 10000 in
theorem first_one : Collatz.iter 20601 champion = 1 ∧ ∀ j < 20601, Collatz.iter j champion ≠ 1 := by
  have h := aboveTo_sound (by decide +kernel : aboveTo 2 1 412 1893115126138408107445 = true)
  have hj (j : ℕ) : Collatz.iter (20189+j) champion = Collatz.iter j 1893115126138408107445 :=
    by rw [iter_join, first_floor.1]
  refine ⟨(hj 412).trans h.1,?_⟩
  intro j hj'
  by_cases lt : j < 20189
  · have := first_floor.2.2 j lt; omega
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt lt)
    rw [hj]
    have := h.2 i (by omega)
    omega

open Collatz.Wave1.AdelicSpectral
open Collatz.Wave5.TileHeight
open Collatz.Wave4.RewritingAndTiles.Tiles (rate window_geometry prefix_window_iff)

private abbrev TileRow (n : ℕ) : Prop :=
  alphabetWord (sourceWord n) = true ∧
    base * trajectory 27 n = gain * n + offset 27 n ∧
    4147566280 ≤ offset 27 n ∧ offset 27 n ≤ 14836183480

/-- Carry the center forward once per row. At the end also test the failed next tile. -/
private def flightRows : ℕ → ℕ → Bool
  | 0, n => !alphabetWord (sourceWord n)
  | k+1, n => decide (TileRow n) && flightRows k (trajectory 27 n)

private theorem traj_sum (a b n : ℕ) : trajectory (a+b) n = trajectory b (trajectory a n) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg T ih

private theorem shift_tile (n j : ℕ) : tileSource n (j+1) = tileSource (trajectory 27 n) j := by
  simp only [tileSource, Nat.mul_succ, Nat.add_comm (27*j) 27, traj_sum]

private theorem rows_sound {n k : ℕ} (h : flightRows k n = true) :
    (∀ i < k, TileRow (tileSource n i)) ∧ alphabetWord (sourceWord (tileSource n k)) = false := by
  induction k generalizing n with
  | zero => simpa [flightRows, tileSource, trajectory] using h
  | succ k ih =>
    obtain ⟨first, rest⟩ : TileRow n ∧ flightRows k (trajectory 27 n) = true := by
      simpa [flightRows] using h
    obtain ⟨rows, rejected⟩ := ih rest
    refine ⟨?_, by rw [shift_tile n k]; exact rejected⟩
    intro i hi
    cases i with
    | zero => exact first
    | succ i => rw [shift_tile]; exact rows i (by omega)

private theorem rows_survive {n k : ℕ} (rows : ∀ i < k, TileRow (tileSource n i)) : Survives n k := by
  let x := tileSource n
  let c := fun i => offset 27 (x i)
  have eqn (i : ℕ) (hi : i < k) : base*x (i+1) = gain*x i+c i := by
    simpa only [x, c, tileSource, Nat.mul_succ, traj_sum] using (rows i hi).2.1
  refine ⟨fun i hi => (rows i hi).1, fun i hi => ⟨_, (eqn i hi).symm⟩, ?_, ?_⟩
  · intro i hi
    change Nat.ModEq 243 (base*x (i+1)) (c i)
    rw [eqn i hi]
    have hz : Nat.ModEq 243 (gain*x i) 0 :=
      (dvd_mul_of_dvd_left (by decide : 243 ∣ gain) _).modEq_zero_nat
    simpa using hz.add (Nat.ModEq.refl (c i))
  · have lo (i : ℕ) (hi : i < k) : 253202761*sharpLo ≤ c i := by
      rw [show 253202761*sharpLo = 4147566280 by norm_num [sharpLo]]
      exact_mod_cast (rows i hi).2.2.1
    have hi (i : ℕ) (hj : i < k) : (c i : ℝ) ≤ 253202761*sharpHi := by
      rw [show 253202761*sharpHi = 14836183480 by norm_num [sharpHi]]
      exact_mod_cast (rows i hj).2.2.2
    refine ⟨((x k : ℝ)+sharpLo)/rate^k, (prefix_window_iff x c k eqn lo hi).mpr ?_⟩
    rw [(window_geometry sharpLo sharpHi k (x k)).1]
    exact ⟨le_rfl, div_le_div_of_nonneg_right (add_le_add_right (by norm_num [sharpLo,sharpHi]) _)
      (by positivity [show 0 < rate by norm_num [rate]])⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 2100 in
theorem champion_tiles : 2^2046 ≤ champion ∧ champion < 2^2047 ∧
    Survives champion 79 ∧ ¬ Survives champion 80 := by
  have cert := rows_sound (by decide +kernel : flightRows 79 champion = true)
  refine ⟨by decide, by decide, rows_survive cert.1, ?_⟩
  intro next
  have bad := next.1 79 (by decide)
  simp [cert.2] at bad

end Collatz.Wave7.RedTeam.Flight

-- EOF DEPENDENCY AUDIT
#print axioms Collatz.Wave7.RedTeam.Dynamics.toy_basin_lower
#print axioms Collatz.Wave7.RedTeam.Dynamics.parity_bijection
#print axioms Collatz.Wave7.RedTeam.Dynamics.ternary_histogram
#print axioms Collatz.Wave7.RedTeam.Dynamics.ternary_mixing
#print axioms Collatz.Wave7.RedTeam.Dynamics.toy_separation
#print axioms Collatz.Wave7.RedTeam.Dynamics.no_uniform_density_transfer
#print axioms Collatz.Wave7.RedTeam.Dynamics.minus_conditional
#print axioms Collatz.Wave7.RedTeam.Dynamics.signed_bank_first_hit_cost
#print axioms Collatz.Wave7.RedTeam.Dynamics.signed_bank_halving_budget
#print axioms Collatz.Wave7.RedTeam.Dynamics.word_weight_tail
#print axioms Collatz.Wave7.RedTeam.Dynamics.bank_binomial_exponent
#print axioms Collatz.Wave7.RedTeam.bank_coverage_bound
#print axioms Collatz.Wave7.RedTeam.bank_coverage_tends_zero
#print axioms Collatz.Wave7.RedTeam.height_only_odd_bank
#print axioms Collatz.Wave7.RedTeam.scalar_envelope_obstruction
#print axioms Collatz.Wave7.RedTeam.reduced_scalar_onset
#print axioms Collatz.Wave7.RedTeam.reduced_scalar_necessary
#print axioms Collatz.Wave7.RedTeam.permanent_clock_iff
#print axioms Collatz.Wave7.RedTeam.uncovered_rank_ray
#print axioms Collatz.Wave7.RedTeam.fixed_core_for_fixed_clocks
#print axioms Collatz.Wave7.RedTeam.permanent_rank_tie_iff
#print axioms Collatz.Wave7.RedTeam.Flight.first_floor
#print axioms Collatz.Wave7.RedTeam.Flight.first_one
#print axioms Collatz.Wave7.RedTeam.Flight.champion_tiles
