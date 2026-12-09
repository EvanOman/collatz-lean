import Collatz.Wave2.CycleRigidity
import Collatz.Wave1.ReverseTree
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Collatz.Theory.SyracuseAndCircuits
import Collatz.Theory.ValuationsAndOrders
import Mathlib.Data.Nat.ModEq
import Mathlib.Basic.Real.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Ring

/-!
# Fixed-target density for the standard Collatz map

The analytic predecessor theorem and the numerical bounds are explicit hypotheses.
All counting densities below sample positive integers. Syracuse words use the odd clock.
-/

namespace Collatz.Wave3.DensityAmplification

open Filter
open Classical
noncomputable section

/-- Positive predecessors for the frozen, uncompressed map. -/
def Basin (a : ℕ) : Set ℕ := {n | 0 < n ∧ ∃ j, iter j n = a}

/-- Count in the first N positive integers. At N = 0 the ratio is zero. -/
def densityAt (s : Set ℕ) (N : ℕ) : ℝ :=
  ((Finset.range N).filter (fun i => i + 1 ∈ s)).card / (N : ℝ)

def lowerNaturalDensity (s : Set ℕ) : ℝ := liminf (densityAt s) atTop
def upperNaturalDensity (s : Set ℕ) : ℝ := limsup (densityAt s) atTop

/-- The analytic input from Mazur, stated with the local raw map. -/
def HasPositiveLowerDensityPredecessors : Prop :=
  ∀ a, 0 < a → ¬3 ∣ a → 0 < lowerNaturalDensity (Basin a)

/-- On positive starts the fixed-target basin is exactly Wave 1C's inductive reverse tree. -/
theorem basin_one_iff_reverseTree_reachable {n : ℕ} (hn : 0 < n) :
    n ∈ Basin 1 ↔ Collatz.Wave1.ReverseTree.Reachable n := by
  rw [Collatz.Wave1.ReverseTree.reachable_iff_hits_one]
  exact ⟨And.right, fun h => ⟨hn, h⟩⟩

private theorem raw_add (i j n : ℕ) : iter (i+j) n = iter j (iter i n) := by
  induction i generalizing n with
  | zero => simp [iter]
  | succ i ih => simpa [Nat.succ_add, iter] using ih (step n)

private theorem raw_pos {n : ℕ} (hn : 0 < n) (i : ℕ) : 0 < iter i n := by
  induction i generalizing n with
  | zero => exact hn
  | succ i ih =>
    apply ih
    simp only [step]
    split <;> omega

private theorem step_hits_iff (n : ℕ) :
    (∃ k, iter k (step n) = 1) ↔ (∃ k, iter k n = 1) := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k+1, hk⟩
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      change n = 1 at hk
      subst n
      exact ⟨2, rfl⟩
    | succ k => exact ⟨k, hk⟩

private theorem hits_iff_along (n k : ℕ) :
    (∃ j, iter j (iter k n) = 1) ↔ (∃ j, iter j n = 1) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => exact (ih (step n)).trans (step_hits_iff n)

private theorem basin_disjoint_of_bad {a : ℕ} (ha : 0 < a) (bad : a ∉ Basin 1) :
    Disjoint (Basin a) (Basin 1) := by
  apply Set.disjoint_left.mpr
  rintro n ⟨_, k, hk⟩ good
  apply bad
  exact ⟨ha, hk ▸ (hits_iff_along n k).mpr good.2⟩

/-- Keep a unit target. For a positive multiple of three, halve to an odd input,
then take its odd step and one halving. Zero is outside all basin statements. -/
def nextCoprimeThree (n : ℕ) : ℕ :=
  if ¬3 ∣ n then n
  else if h : 0 < n ∧ n % 2 = 0 then nextCoprimeThree (n/2)
  else (3*n+1)/2
termination_by n
decreasing_by exact Nat.div_lt_self h.1 (by decide)

private theorem next_spec (n : ℕ) (hn : 0 < n) :
    0 < nextCoprimeThree n ∧ ¬3 ∣ nextCoprimeThree n ∧ n ∈ Basin (nextCoprimeThree n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [nextCoprimeThree]
    split
    · rename_i h
      exact ⟨hn, h, hn, 0, rfl⟩
    · split
      · rename_i he
        obtain ⟨hp, h3, _, k, hk⟩ :=
          ih (n / 2) (Nat.div_lt_self hn (by decide)) (by omega)
        exact ⟨hp, h3, hn, k+1, by simpa [iter, step, he.2] using hk⟩
      · rename_i he
        have ho : n % 2 = 1 := by omega
        have hev : (3*n+1)%2 = 0 := by omega
        exact ⟨by omega, by omega, hn, 2, by simp [iter, step, ho, hev]⟩

theorem bad_orbit_hits_coprime_three {n : ℕ} (hn : 0 < n) (bad : n ∉ Basin 1) :
    ∃ a, 0 < a ∧ ¬3 ∣ a ∧ n ∈ Basin a ∧ Disjoint (Basin a) (Basin 1) := by
  obtain ⟨ha, hu, path⟩ := next_spec n hn
  obtain ⟨k, hk⟩ := path.2
  refine ⟨_, ha, hu, path, basin_disjoint_of_bad ha ?_⟩
  intro good
  exact bad ⟨hn, (hits_iff_along n k).mp (hk ▸ good.2)⟩

private theorem density_nonneg (s : Set ℕ) (N : ℕ) : 0 ≤ densityAt s N := by
  unfold densityAt
  positivity

private theorem density_le_one (s : Set ℕ) (N : ℕ) : densityAt s N ≤ 1 := by
  cases N with
  | zero => simp [densityAt]
  | succ n =>
    unfold densityAt
    apply (div_le_one (by positivity)).2
    exact_mod_cast (Finset.card_filter_le ..).trans_eq (Finset.card_range _)

private theorem density_below (s : Set ℕ) :
    atTop.IsBoundedUnder (· ≥ ·) (densityAt s) :=
  isBoundedUnder_of_eventually_ge (.of_forall (density_nonneg s))

private theorem density_above (s : Set ℕ) :
    atTop.IsBoundedUnder (· ≤ ·) (densityAt s) :=
  isBoundedUnder_of_eventually_le (.of_forall (density_le_one s))

private theorem density_mono {s t : Set ℕ} (h : s ⊆ t) (N : ℕ) :
    densityAt s N ≤ densityAt t N := by
  unfold densityAt
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ (fun _ _ hi => h hi))

private theorem density_disjoint {s t : Set ℕ} (h : Disjoint s t) (N : ℕ) :
    densityAt s N + densityAt t N ≤ 1 := by
  cases N with
  | zero => simp [densityAt]
  | succ n =>
    let r := Finset.range (n+1)
    let p := r.filter (fun i => i+1 ∈ s)
    let q := r.filter (fun i => i+1 ∈ t)
    have hd : Disjoint p q := by
      apply Finset.disjoint_left.mpr
      intro i hp hq
      exact Set.disjoint_left.mp h (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
    have hsub : p ∪ q ⊆ r := Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)
    have hc : p.card + q.card ≤ n+1 := by
      rw [← Finset.card_union_of_disjoint hd]
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
    unfold densityAt
    rw [← add_div]
    apply (div_le_one (by positivity)).2
    exact_mod_cast hc

/-- Positive lower density on one side leaves a strict gap at the other side's limsup. -/
theorem disjoint_upper_add_lower_le_one {s t : Set ℕ} (h : Disjoint s t) :
    upperNaturalDensity s + lowerNaturalDensity t ≤ 1 := by
  by_contra! H
  let c := (lowerNaturalDensity t + (1 - upperNaturalDensity s)) / 2
  have hc : c < lowerNaturalDensity t := by dsimp [c]; linarith
  have ev := eventually_lt_of_lt_liminf hc (density_below t)
  have bound : upperNaturalDensity s ≤ 1 - c := by
    apply limsup_le_of_le (density_below s).isCoboundedUnder_le
    filter_upwards [ev] with N hN
    have hsum := density_disjoint h N
    linarith
  dsimp [c] at bound
  linarith

private theorem upper_one_of_all_pos {s : Set ℕ} (hs : ∀ n, 0 < n → n ∈ s) :
    upperNaturalDensity s = 1 := by
  unfold upperNaturalDensity
  rw [← limsup_const (f := (atTop : Filter ℕ)) (1 : ℝ)]
  apply limsup_congr
  filter_upwards [eventually_ge_atTop 1] with N hn
  simp [densityAt, hs, Nat.ne_of_gt (show 0 < N by omega)]

theorem mazur_reduction_conjecture_iff_upperDensity_one
    (hM : HasPositiveLowerDensityPredecessors) :
    Conjecture ↔ upperNaturalDensity (Basin 1) = 1 := by
  constructor
  · intro h
    exact upper_one_of_all_pos fun n hn => ⟨hn, h n hn⟩
  · intro full n hn
    by_contra h
    obtain ⟨a, ha, h3, _, disj⟩ :=
      bad_orbit_hits_coprime_three hn (fun h' => h h'.2)
    have hgap := disjoint_upper_add_lower_le_one disj.symm
    have hpos := hM a ha h3
    linarith

/-- The minimum ranges over the entire orbit and includes time zero. -/
def orbitMin (n : ℕ) : ℕ :=
  Nat.find (show ∃ m, ∃ k, iter k n = m from ⟨n, 0, rfl⟩)

private theorem orbitMin_attained (n : ℕ) : ∃ k, iter k n = orbitMin n := by
  unfold orbitMin
  exact Nat.find_spec (p := fun m => ∃ k, iter k n = m) _

private theorem orbitMin_le (n k : ℕ) : orbitMin n ≤ iter k n :=
  Nat.find_min' _ ⟨k, rfl⟩

def VerifiedFloor (B : ℕ) : Prop := ∀ n, 0 < n → n ≤ B → n ∈ Basin 1

/-- A verified, nonempty floor and the single target have exactly the same positive starts. -/
theorem floor_iff_basin {B n : ℕ} (hB : 1 ≤ B) (hf : VerifiedFloor B) (hn : 0 < n) :
    orbitMin n ≤ B ↔ n ∈ Basin 1 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := orbitMin_attained n
    have hit := hf _ (hk ▸ raw_pos hn k) h
    exact ⟨hn, (hits_iff_along n k).mp (hk ▸ hit.2)⟩
  · rintro ⟨_, k, hk⟩
    exact (orbitMin_le n k).trans (hk ▸ hB)

theorem conjecture_iff_verified_floor (hM : HasPositiveLowerDensityPredecessors)
    {B : ℕ} (hB : 1 ≤ B) (hf : VerifiedFloor B) :
    Conjecture ↔ upperNaturalDensity {n | orbitMin n ≤ B} = 1 := by
  rw [mazur_reduction_conjecture_iff_upperDensity_one hM]
  have eq : densityAt (Basin 1) = densityAt {n | orbitMin n ≤ B} := by
    funext N
    simp only [densityAt, Set.mem_ofPred_eq]
    congr 2
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro i _
    exact (floor_iff_basin hB hf (Nat.succ_pos i)).symm
  simp only [upperNaturalDensity, eq]

/-- Wave 2A's interval proof is private in the frozen module. Resolve its original
kernel constant by module and source name, keeping the checked certificate as a dependency. -/
theorem verified_floor_32767 : VerifiedFloor 32767 := by
  intro n hn hN
  refine ⟨hn, ?_⟩
  have bound : n < 32768 := by omega
  run_tac
    let decl := Lean.mkPrivateNameCore `Collatz.Wave2.CycleRigidity
      `Collatz.Wave2.CycleRigidity.belowBaseHits
    let gs ← (← Lean.Elab.Tactic.getMainGoal).applyConst decl
    Lean.Elab.Tactic.replaceMainGoal gs
  all_goals assumption

theorem conjecture_iff_floor_32767 (hM : HasPositiveLowerDensityPredecessors) :
    Conjecture ↔ upperNaturalDensity {n | orbitMin n ≤ 32767} = 1 :=
  conjecture_iff_verified_floor hM (by decide) verified_floor_32767

private theorem exists_bad (hc : ¬ Conjecture) : ∃ n, 0 < n ∧ n ∉ Basin 1 := by
  by_contra! h
  exact hc fun n hn => (h n hn).2

def leastBad (hc : ¬ Conjecture) : ℕ := Nat.find (exists_bad hc)

private theorem least_spec (hc : ¬ Conjecture) :
    0 < leastBad hc ∧ leastBad hc ∉ Basin 1 := Nat.find_spec (exists_bad hc)

private theorem least_le (hc : ¬ Conjecture) {n : ℕ} (hn : 0 < n) (h : n ∉ Basin 1) :
    leastBad hc ≤ n := Nat.find_min' (exists_bad hc) ⟨hn, h⟩

theorem leastBad_odd (hc : ¬ Conjecture) : leastBad hc % 2 = 1 := by
  let m := leastBad hc
  obtain ⟨hp, hb⟩ := least_spec hc
  by_contra! h
  have he : m % 2 = 0 := by dsimp [m]; omega
  have hs : step m = m/2 := by simp [step, he]
  have hlt : m/2 < m := Nat.div_lt_self hp (by decide)
  have hpos : 0 < m/2 := by change 0 < m at hp; omega
  have hbad : m/2 ∉ Basin 1 := by
    intro good
    exact hb ⟨hp, (step_hits_iff m).mp (hs ▸ good.2)⟩
  exact (Nat.not_le_of_lt hlt) (least_le hc hpos hbad)

/-- The fallback target is exactly the first shortcut successor at a least bad multiple of three. -/
theorem leastBad_next_target (hc : ¬ Conjecture) :
    nextCoprimeThree (leastBad hc) =
      if 3 ∣ leastBad hc then (3 * leastBad hc + 1) / 2 else leastBad hc := by
  rw [nextCoprimeThree]
  have ho := leastBad_odd hc
  by_cases hd : 3 ∣ leastBad hc <;> simp [hd, ho]

/-- Every point in this basin and every one of its iterates is bad. -/
theorem leastBad_basin_min (hc : ¬ Conjecture) :
    Basin (nextCoprimeThree (leastBad hc)) ⊆ {n | leastBad hc ≤ orbitMin n} := by
  let m := leastBad hc
  obtain ⟨hp, hb⟩ := least_spec hc
  obtain ⟨ha, _, _, t, ht⟩ := next_spec m hp
  have ba : nextCoprimeThree m ∉ Basin 1 := by
    intro good
    exact hb ⟨hp, (hits_iff_along m t).mp (ht ▸ good.2)⟩
  rintro n ⟨hn, k, hk⟩
  obtain ⟨j, hj⟩ := orbitMin_attained n
  apply least_le hc (hj ▸ raw_pos hn j)
  intro good
  apply ba
  exact ⟨ha, hk ▸ (hits_iff_along n k).mpr ((hits_iff_along n j).mp (hj ▸ good.2))⟩

theorem min_bad_component_density_race (hc : ¬ Conjecture) :
    lowerNaturalDensity (Basin (nextCoprimeThree (leastBad hc))) ≤
      upperNaturalDensity {n | leastBad hc ≤ orbitMin n} :=
  liminf_le_limsup_of_frequently_le
    (Eventually.frequently (.of_forall (density_mono (leastBad_basin_min hc))))
    (density_below _) (density_above _)

theorem uniform_comparison_implies_conjecture {B : ℕ} (hf : VerifiedFloor B)
    (barrierTail basinLowerBound : ℕ → ℝ)
    (upper : ∀ b, upperNaturalDensity {n | b < orbitMin n} ≤ barrierTail b)
    (lower : ∀ a, 0 < a → ¬3 ∣ a → basinLowerBound a ≤ lowerNaturalDensity (Basin a))
    (race : ∀ m, B < m → barrierTail (m-1) < basinLowerBound (nextCoprimeThree m)) :
    Conjecture := by
  by_contra hc
  let m := leastBad hc
  obtain ⟨hp, hb⟩ := least_spec hc
  have hm : B < m := by
    by_contra! h
    exact hb (hf m hp h)
  obtain ⟨ha, hu, _⟩ := next_spec m hp
  have sets : {n | m-1 < orbitMin n} = {n | m ≤ orbitMin n} := by
    ext n
    change (m-1 < orbitMin n) ↔ m ≤ orbitMin n
    change 0 < m at hp
    omega
  have up := upper (m-1)
  rw [sets] at up
  exact (not_lt_of_ge ((lower _ ha hu).trans ((min_bad_component_density_race hc).trans up)))
    (race m hm)

/-- Transport a conventional positive counting bound on [1,X) to the local liminf.
Using X=N+1 accounts for both cutoff conventions. -/
theorem positive_liminf_of_predecessor_counts {s : Set ℕ} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ X : ℕ in atTop,
      c * X ≤ (((Finset.Ico 1 X).filter (fun n => n ∈ s)).card : ℝ)) :
    0 < lowerNaturalDensity s := by
  apply hc.trans_le
  apply le_liminf_of_le (density_above s).isCoboundedUnder_ge
  obtain ⟨X, hX⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (max 1 X)] with N hN
  have hcN := hX (N+1) (by omega)
  have e : ((Finset.range N).filter (fun i => i+1 ∈ s)).card =
      ((Finset.Ico 1 (N+1)).filter (fun n => n ∈ s)).card := by
    refine Finset.card_bij' (fun i _ => i+1) (fun n _ => n-1) ?_ ?_ ?_ ?_
    · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      rintro i ⟨hi, hs⟩
      exact ⟨⟨by omega, by omega⟩, hs⟩
    · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      rintro n ⟨⟨hn, he⟩, hs⟩
      exact ⟨by omega, by simpa [Nat.sub_add_cancel hn] using hs⟩
    · simp
    · intro n hn
      exact Nat.sub_add_cancel (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
  unfold densityAt
  rw [e, le_div_iff₀ (by exact_mod_cast (show 0 < N by omega))]
  push_cast at hcN
  linarith

/-- The finite-count version of the race admits a diagonal shortcut at the least bad start.
A strict bound below one on this diagonal plus the verified floor suffices. -/
theorem diagonal_count_implies_conjecture {B : ℕ} (hf : VerifiedFloor B)
    (g : ℕ → ℝ)
    (upper : ∀ m, B < m →
      (((Finset.range m).filter (fun i => m-1 < orbitMin (i+1))).card : ℝ) ≤ m * g (m-1))
    (small : ∀ m, B < m → (m : ℝ) * g (m-1) < 1) : Conjecture := by
  by_contra hc
  let m := leastBad hc
  obtain ⟨hp, hb⟩ := least_spec hc
  have hm : B < m := by
    by_contra! h
    exact hb (hf m hp h)
  have hmmin := leastBad_basin_min hc (next_spec m hp).2.2
  change m ≤ orbitMin m at hmmin
  have pos : 0 < m := hp
  have nz : 0 < ((Finset.range m).filter (fun i => m-1 < orbitMin (i+1))).card := by
    apply Finset.card_pos.mpr
    refine ⟨m-1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    omega
  have one : (1 : ℝ) ≤ ((Finset.range m).filter (fun i => m-1 < orbitMin (i+1))).card :=
    by exact_mod_cast nz
  exact (not_lt_of_ge (one.trans (upper m hm))) (small m hm)

/-- The two forward trajectories may meet at different times. -/
def Coalesce (x y : ℕ) : Prop := ∃ i j, iter i x = iter j y

/-- Probability that two independent uniform starts in [1,N] never meet. -/
def pairMissFraction (N : ℕ) : ℝ :=
  (((Finset.range N).product (Finset.range N)).filter
    (fun z => ¬Coalesce (z.1+1) (z.2+1))).card / ((N : ℝ) * N)

private theorem mixed_pair_bound {a : ℕ} (h : Disjoint (Basin a) (Basin 1)) (N : ℕ) :
    densityAt (Basin 1) N * densityAt (Basin a) N ≤ pairMissFraction N := by
  let r := Finset.range N
  let good := r.filter (fun i => i+1 ∈ Basin 1)
  let other := r.filter (fun i => i+1 ∈ Basin a)
  let miss := (r.product r).filter (fun z => ¬Coalesce (z.1+1) (z.2+1))
  have hs : good.product other ⊆ miss := by
    rintro ⟨x,y⟩ hz
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hz
    obtain ⟨hxN,hxgood⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyN,hyother⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨Finset.mk_mem_product hxN hyN, ?_⟩
    rintro ⟨i,j,eq⟩
    have hit := (hits_iff_along (x+1) i).mpr hxgood.2
    exact Set.disjoint_left.mp h hyother ⟨Nat.succ_pos _, (hits_iff_along (y+1) j).mp (eq ▸ hit)⟩
  change (_ / (N:ℝ)) * (_ / (N:ℝ)) ≤ _ / _
  rw [div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Finset.card_product good other ▸ Finset.card_le_card hs :
    good.card * other.card ≤ miss.card)

/-- Independent macroscopic coalescence along arbitrarily large cutoffs is an exact
amplification criterion. Mazur's hypothesis supplies positive mass to both labels. -/
theorem conjecture_iff_independent_pair_coalescence (hM : HasPositiveLowerDensityPredecessors) :
    Conjecture ↔ ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop, pairMissFraction N < ε := by
  constructor
  · intro hc ε he
    apply Eventually.frequently
    apply Eventually.of_forall
    intro N
    have meet (x y : ℕ) : Coalesce (x+1) (y+1) := by
      obtain ⟨i, hi⟩ := hc (x+1) (Nat.succ_pos _)
      obtain ⟨j, hj⟩ := hc (y+1) (Nat.succ_pos _)
      exact ⟨i, j, hi.trans hj.symm⟩
    simpa [pairMissFraction, meet] using he
  · intro pairs
    by_contra hc
    obtain ⟨n, hn, bad⟩ := exists_bad hc
    obtain ⟨a, ha, h3, _, dis⟩ := bad_orbit_hits_coprime_three hn bad
    let p := lowerNaturalDensity (Basin 1) / 2
    let q := lowerNaturalDensity (Basin a) / 2
    have hp := hM 1 (by decide) (by decide)
    have hq := hM a ha h3
    have hp' : 0 < p := half_pos hp
    have hq' : 0 < q := half_pos hq
    have ev₁ := eventually_lt_of_lt_liminf (half_lt_self hp) (density_below (Basin 1))
    have ev₂ := eventually_lt_of_lt_liminf (half_lt_self hq) (density_below (Basin a))
    obtain ⟨N, hN, H₁, H₂⟩ := ((pairs (p*q) (mul_pos hp' hq')).and_eventually (ev₁.and ev₂)).exists
    exact (not_lt_of_ge ((mul_le_mul H₁.le H₂.le hq'.le (density_nonneg _ _)).trans
      (mixed_pair_bound dis N))) hN

private theorem oddPrefix_endpoint (k b : Nat) (hb : 0 < b) :
    Collatz.Wave1.ReverseTree.shortIter k (2^k*b-1) = 3^k*b-1 := by
  induction k generalizing b with
  | zero => simp [Collatz.Wave1.ReverseTree.shortIter]
  | succ k ih =>
    have hpos : 0 < 2^k*b := Nat.mul_pos (Nat.pow_pos (by decide)) hb
    have h : Collatz.Wave1.ReverseTree.short (2^(k+1)*b-1) = 2^k*(3*b)-1 := by
      rw [show 2^(k+1)*b=2*(2^k*b) by rw [pow_succ]; ac_rfl,
        show 2^k*(3*b)=3*(2^k*b) by ac_rfl]
      unfold Collatz.Wave1.ReverseTree.short
      split <;> omega
    rw [Collatz.Wave1.ReverseTree.shortIter, h, ih (3*b) (by omega), pow_succ]
    rw [Nat.mul_assoc]

/-- Every raw trajectory through 2^k-1 visits 3^k-1. -/
theorem mersenne_basin_subset (k : Nat) : Basin (2^k-1) ⊆ Basin (3^k-1) := by
  have he : Collatz.Wave1.ReverseTree.shortIter k (2^k-1) = 3^k-1 := by
    simpa using oddPrefix_endpoint k 1 (by decide)
  obtain ⟨j, _, hj⟩ := Collatz.Wave1.ReverseTree.shortIter_standard k (2^k-1)
  intro n hn
  obtain ⟨hn, i, hi⟩ := hn
  exact ⟨hn, i+j, by rw [raw_add, hi, ← hj, he]⟩

/-- A uniform reciprocal lower bound excludes any matching uniform upper bound:
one odd-prefix family passes its basin mass to much larger targets. -/
theorem reciprocal_floor_unbounded {c : ℝ} (hc : 0 < c)
    (floor : ∀ s : ℕ, 0 < s → ¬3 ∣ s → c ≤ s * lowerNaturalDensity (Basin s))
    (M : ℝ) : ∃ a : ℕ, 0 < a ∧ ¬3 ∣ a ∧ M < a * lowerNaturalDensity (Basin a) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (M/c)
  let s := 2^(2*k+1)-1
  let a := 3^(2*k+1)-1
  have p2 : 1 < 2^(2*k+1) := Nat.one_lt_pow (by omega) (by decide)
  have p3 : 1 < 3^(2*k+1) := Nat.one_lt_pow (by omega) (by decide)
  have hs : 0 < s := by dsimp [s]; omega
  have ha : 0 < a := by dsimp [a]; omega
  have hfour : 4^k ≡ 1 [MOD 3] := by
    simpa using (Nat.ModEq.pow k (show 4 ≡ 1 [MOD 3] by decide))
  have hsres : 2^(2*k+1) ≡ 2 [MOD 3] := by
    rw [pow_succ, pow_mul]
    exact hfour.mul_right 2
  change (2^(2*k+1)) % 3 = 2 at hsres
  have hsunit : ¬3 ∣ s := by dsimp [s]; omega
  have hau : ¬3 ∣ a := by
    dsimp [a]; rw [pow_succ] at *; omega
  have hsub : lowerNaturalDensity (Basin s) ≤ lowerNaturalDensity (Basin a) :=
    liminf_le_liminf (.of_forall (density_mono (mersenne_basin_subset (2*k+1))))
      (density_below _) (density_above _).isCoboundedUnder_ge
  have hD := floor s hs hsunit
  have hpos : 0 ≤ lowerNaturalDensity (Basin s) := by
    apply le_liminf_of_le (density_above _).isCoboundedUnder_ge
    exact .of_forall (density_nonneg _)
  have scale : k*s ≤ a := by
    have low : k ≤ 2^k := (show k < 2^k from Nat.lt_two_pow_self).le
    have high : 2^k * 2^(2*k+1) ≤ 3^(2*k+1) := by
      calc
        2^k * 2^(2*k+1) = 8^k * 2 := by
          rw [← pow_add, show k+(2*k+1)=3*k+1 by omega, pow_succ, pow_mul, show (2:Nat)^3 = 8 by decide]
        _ ≤ 9^k*2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
        _ ≤ 9^k*3 := Nat.mul_le_mul_left _ (by decide)
        _ = 3^(2*k+1) := by rw [pow_succ, pow_mul, show (3:Nat)^2 = 9 by decide]
    have hlt : k*s < 3^(2*k+1) := by
      calc k*s ≤ 2^k*s := Nat.mul_le_mul_right _ low
           _ < 2^k * 2^(2*k+1) := Nat.mul_lt_mul_of_pos_left (by dsimp [s]; omega)
             (Nat.pow_pos (by decide))
           _ ≤ _ := high
    dsimp [a]; omega
  refine ⟨a, ha, hau, ?_⟩
  calc M < k*c := (div_lt_iff₀ hc).mp hk
       _ ≤ k*(s*lowerNaturalDensity (Basin s)) := mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)
       _ = ((k*s : Nat) : ℝ) * lowerNaturalDensity (Basin s) := by rw [Nat.cast_mul,mul_assoc]
       _ ≤ a * lowerNaturalDensity (Basin s) := mul_le_mul_of_nonneg_right (by exact_mod_cast scale) hpos
       _ ≤ a * lowerNaturalDensity (Basin a) := mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)

end
end Collatz.Wave3.DensityAmplification

namespace Collatz.Wave3.DensityAmplification

open Collatz.Theory

/-- The first positive power of two giving a numerator congruent to one modulo three. -/
def inverseExponent (a : Nat) : Nat := if a % 3 = 1 then 2 else 1

/-- The raw predecessor ladder for a target coprime to three, including even targets. -/
def inverseSeed (a k : Nat) : Nat := (2 ^ (inverseExponent a + 2 * k) * a - 1) / 3

private theorem seed_power_add (a k h : Nat) :
    2 ^ (inverseExponent a + 2 * (k + h)) * a =
      (2 ^ (inverseExponent a + 2 * k) * a) * 4 ^ h := by
  rw [show inverseExponent a + 2 * (k+h) = (inverseExponent a + 2*k) + 2*h by omega,
    pow_add, pow_mul]
  ring

/-- The precise affine identity before division by three. -/
theorem inverseSeed_factor {a : Nat} (ha : ¬ 3 ∣ a) (k : Nat) :
    3 * inverseSeed a k + 1 = 2 ^ (inverseExponent a + 2 * k) * a := by
  have base : (2 ^ inverseExponent a * a) % 3 = 1 := by
    by_cases h : a % 3 = 1 <;> simp [inverseExponent, h] <;> omega
  have mod4 : 4 ^ k ≡ 1 [MOD 3] := by
    simpa using (Nat.ModEq.pow k (show 4 ≡ 1 [MOD 3] by decide))
  have modN : 2 ^ (inverseExponent a + 2 * k) * a ≡ 1 [MOD 3] := by
    have eq := seed_power_add a 0 k
    simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero] at eq
    rw [eq]
    simpa using (show 2 ^ inverseExponent a * a ≡ 1 [MOD 3] from base).mul mod4
  change (2 ^ (inverseExponent a + 2 * k) * a) % 3 = 1 at modN
  unfold inverseSeed
  omega

private theorem inverseSeed_strictMono {a : Nat} (ha : ¬ 3 ∣ a) : StrictMono (inverseSeed a) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have eq := inverseSeed_factor ha (k+1)
  rw [seed_power_add, ← inverseSeed_factor ha, pow_one] at eq
  omega

/-- The ladder is a 3-adic isometry on index differences (the finite valuation at zero is zero). -/
theorem inverseSeed_valuation {a : Nat} (ha : ¬ 3 ∣ a) (k h : Nat) :
    padicVal 3 (inverseSeed a (k+h) - inverseSeed a k) = padicVal 3 h := by
  rcases h with _ | h
  · simp
  let t := h + 1
  have ht : 0 < t := by omega
  have hdiff : 0 < inverseSeed a (k+t) - inverseSeed a k :=
    Nat.sub_pos_of_lt (inverseSeed_strictMono ha (by omega))
  have hfour : 1 < 4 ^ t := Nat.one_lt_pow (by omega) (by decide)
  have eq := inverseSeed_factor ha (k+t)
  rw [seed_power_add, ← inverseSeed_factor ha] at eq
  have deq : 3 * (inverseSeed a (k+t) - inverseSeed a k) =
      (3 * inverseSeed a k + 1) * (4^t-1) := by
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, ← eq]
    omega
  have hu : padicVal 3 (3 * inverseSeed a k + 1) = 0 := by
    apply (padicVal_eq_iff (by decide) (by omega)).2
    simp only [pow_zero, one_dvd, true_and]
    omega
  have hlte := lte_odd_prime_sub (a := 4) (b := 1) isPrime_three (by decide)
    (by decide) ht (by decide) (by decide)
  have h3 : padicVal 3 3 = 1 := padicVal_self (by decide)
  simp only [one_pow, show 4-1 = 3 by decide, h3] at hlte
  have hh := congrArg (padicVal 3) deq
  rw [padicVal_mul isPrime_three (by decide) hdiff,
    padicVal_mul isPrime_three (by omega) (by omega), h3, hu, hlte] at hh
  change padicVal 3 (inverseSeed a (k+t) - inverseSeed a k) = padicVal 3 t
  omega

private theorem seed_modEq_ordered {a i j q : Nat} (ha : ¬ 3 ∣ a) (hij : i < j) :
    inverseSeed a i ≡ inverseSeed a j [MOD 3^q] ↔ i ≡ j [MOD 3^q] := by
  have lt := inverseSeed_strictMono ha hij
  have hv := inverseSeed_valuation ha i (j-i)
  rw [Nat.add_sub_of_le hij.le] at hv
  rw [Nat.modEq_iff_dvd' lt.le, Nat.modEq_iff_dvd' hij.le,
    padicVal_dvd_iff (by decide) (Nat.sub_pos_of_lt lt),
    padicVal_dvd_iff (by decide) (Nat.sub_pos_of_lt hij), hv]

/-- Every block of indices of length three to the q contains all residues, exactly once. -/
theorem inverseSeed_residue_permutation {a : Nat} (ha : ¬ 3 ∣ a) (q K : Nat) :
    Function.Bijective (fun i : Fin (3^q) =>
      (⟨inverseSeed a (K+i) % 3^q, Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3))⟩ : Fin (3^q))) := by
  apply (Finite.injective_iff_bijective).mp
  intro i j heq
  have hm : inverseSeed a (K+i) ≡ inverseSeed a (K+j) [MOD 3^q] := congrArg Fin.val heq
  rcases lt_trichotomy i.val j.val with h | h | h
  · have hc := (seed_modEq_ordered ha (q := q) (show K+i.val < K+j.val by omega)).mp hm
    have h' : i.val ≡ j.val [MOD 3^q] := Nat.ModEq.add_left_cancel' K hc
    exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using h')
  · exact Fin.ext h
  · have hc := (seed_modEq_ordered ha (q := q) (show K+j.val < K+i.val by omega)).mp hm.symm
    have h' : j.val ≡ i.val [MOD 3^q] := Nat.ModEq.add_left_cancel' K hc
    exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using h'.symm)

private theorem ladder_halves (j a : Nat) : iter j (2^j * a) = a := by
  induction j with
  | zero => simp [iter]
  | succ j ih =>
    rw [pow_succ, Nat.mul_right_comm, iter]
    simpa [step] using ih

/-- Every seed is odd and reaches its target on the standard clock. -/
theorem inverseSeed_reaches {a : Nat} (ha : ¬ 3 ∣ a) (k : Nat) :
    inverseSeed a k % 2 = 1 ∧ iter (inverseExponent a + 2*k + 1) (inverseSeed a k) = a := by
  have hf := inverseSeed_factor ha k
  have he : inverseExponent a + 2*k ≠ 0 := by unfold inverseExponent; split <;> omega
  have h2 : 2 ∣ 2^(inverseExponent a + 2*k)*a :=
    dvd_mul_of_dvd_left (dvd_pow_self _ he) _
  have hodd : inverseSeed a k % 2 = 1 := by omega
  refine ⟨hodd, ?_⟩
  rw [iter, step, ite_eq_right (by omega), hf, ladder_halves]

private theorem common_successor {a : Nat} (ha : ¬ 3 ∣ a) :
    ∃ u, ∀ k, syrStep (inverseSeed a k) = u := by
  have hpos : 0 < a := by omega
  obtain ⟨u, hfac, hodd⟩ := padicVal_factor (p := 2) (by decide) hpos
  refine ⟨u, fun k => ?_⟩
  let s := inverseSeed a k
  let d := inverseExponent a + 2*k + padicVal 2 a
  have h : 3*s+1 = 2^d*u := by
    calc 3*s+1 = 2^(inverseExponent a + 2*k)*a := inverseSeed_factor ha k
         _ = 2^(inverseExponent a + 2*k)*(2^(padicVal 2 a)*u) := congrArg (_ * ·) hfac
         _ = 2^d*u := by simp only [d, pow_add, mul_assoc]
  have hval := padicVal_eq_of_factor (p := 2) (by decide) (by omega) h hodd
  have hcanon := (padicVal_eq_iff (p := 2) (by decide) (by omega)).2 (syrExp_exact s)
  have he : syrExp s = d := hcanon.symm.trans hval
  have eq := (syrStep_factor s).trans h
  rw [he] at eq
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) eq

private theorem syr_iterate (d x : Nat) : syrIter d x = syrStep^[d] x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => simpa only [syrIter, Function.iterate_succ_apply] using ih (syrStep x)

/-- No positive Syracuse return to this seed, even if it eventually enters a cycle. -/
def NoSeedReturn (r : Nat) : Prop := ∀ t, 0 < t → syrIter t r ≠ r

private theorem noReturn_iff (r : Nat) :
    NoSeedReturn r ↔ r ∉ Function.periodicPts syrStep := by
  simp only [NoSeedReturn, Function.mem_periodicPts, not_exists, not_and, syr_iterate,
    Function.IsPeriodicPt, Function.IsFixedPt]

/-- In any two consecutive complete ternary blocks we can take a seed of the prescribed residue
with no positive return. At most one seed with their common successor can lie on a cycle. -/
theorem inverseSeed_nonperiodic_in_two_blocks {a : Nat} (ha : ¬ 3 ∣ a) (q K : Nat)
    (y : Fin (3^q)) : ∃ k, K ≤ k ∧ k < K + 2*3^q ∧ K ≤ inverseSeed a k ∧
      inverseSeed a k % 3^q = y.val ∧ NoSeedReturn (inverseSeed a k) := by
  obtain ⟨i, hi⟩ := (inverseSeed_residue_permutation ha q K).2 y
  obtain ⟨j, hj⟩ := (inverseSeed_residue_permutation ha q (K+3^q)).2 y
  let k₁ := K+i.val
  let k₂ := K+3^q+j.val
  have h₁ : inverseSeed a k₁ % 3^q = y.val := congrArg Fin.val hi
  have h₂ : inverseSeed a k₂ % 3^q = y.val := congrArg Fin.val hj
  have hlt : k₁ < k₂ := by dsimp [k₁,k₂]; omega
  have hk₁ : K ≤ k₁ := by dsimp [k₁]; omega
  have hk₂ : k₂ < K+2*3^q := by dsimp [k₂]; omega
  have mono := inverseSeed_strictMono ha
  by_cases hn : NoSeedReturn (inverseSeed a k₁)
  · exact ⟨k₁, hk₁, by omega, hk₁.trans (mono.id_le k₁), h₁, hn⟩
  · refine ⟨k₂, by omega, hk₂, (show K ≤ k₂ by omega).trans (mono.id_le k₂), h₂, ?_⟩
    obtain ⟨u, hu⟩ := common_successor ha
    rw [noReturn_iff, not_not] at hn
    rw [noReturn_iff]
    intro hp
    exact (mono hlt).ne ((Function.bijOn_periodicPts syrStep).injOn hn hp
      ((hu k₁).trans (hu k₂).symm))

/-- With the residue precision and minimum height fixed, one may select a nonreturning odd
predecessor with a height bound linear in the target, independently of any cycle maximum. -/
theorem inverseSeed_linear_height {a : Nat} (ha : ¬ 3 ∣ a) (q L : Nat) (y : Fin (3^q)) :
    ∃ k, L < inverseSeed a k ∧ inverseSeed a k ≤ 2^(2 + 2*(L+1+2*3^q)) * a ∧
      inverseSeed a k % 3^q = y.val ∧ inverseSeed a k % 2 = 1 ∧
      iter (inverseExponent a + 2*k + 1) (inverseSeed a k) = a ∧
      NoSeedReturn (inverseSeed a k) := by
  obtain ⟨k, _, hk, hL, hy, hn⟩ := inverseSeed_nonperiodic_in_two_blocks ha q (L+1) y
  obtain ⟨ho, hr⟩ := inverseSeed_reaches ha k
  refine ⟨k, hL, ?_, hy, ho, hr, hn⟩
  have he : inverseExponent a ≤ 2 := by unfold inverseExponent; split <;> decide
  calc inverseSeed a k ≤ 3 * inverseSeed a k + 1 := by omega
       _ = 2 ^ (inverseExponent a + 2*k) * a := inverseSeed_factor ha k
       _ ≤ _ := Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide) (by omega))

/-- Exact words are recorded in forward order. A witness must realize all exponents from an odd
source and actually hit the specified endpoint. -/
def ExactSeedWord (r : Nat) := {w : List Nat // ∃ x, x % 2 = 1 ∧
    syrPath w.length x = w ∧ syrIter w.length x = r}

noncomputable def seedWordSource {r : Nat} (w : ExactSeedWord r) : Nat :=
  Classical.choose w.property

private theorem seedWord_spec {r : Nat} (w : ExactSeedWord r) :
    seedWordSource w % 2 = 1 ∧ syrPath w.val.length (seedWordSource w) = w.val ∧
    syrIter w.val.length (seedWordSource w) = r := Classical.choose_spec w.property

/-- The affine identity makes the source of an exact word unique, even for periodic endpoints. -/
theorem seedWord_source_unique {r x : Nat} (w : ExactSeedWord r)
    (hp : syrPath w.val.length x = w.val) (hr : syrIter w.val.length x = r) :
    x = seedWordSource w := by
  have h := syrAffine w.val.length x
  have h' := syrAffine w.val.length (seedWordSource w)
  obtain ⟨_, hp', hr'⟩ := seedWord_spec w
  rw [hp, hr] at h
  rw [hp', hr'] at h'
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3)) (Nat.add_right_cancel (h.symm.trans h'))

private theorem seed_hit_time_le {r x i j : Nat} (nr : NoSeedReturn r)
    (hi : syrIter i x = r) (hj : syrIter j x = r) : i ≤ j := by
  by_contra! h
  have ht := nr (i-j) (by omega)
  rw [syr_iterate] at ht hi hj
  apply ht
  rw [← hj, ← Function.iterate_add_apply, Nat.sub_add_cancel h.le, hi, hj]

/-- Distinct exact valuation words ending at a nonreturning seed have distinct starting integers,
including pairs with different lengths. -/
theorem inverse_seed_injective {r : Nat} (nr : NoSeedReturn r) :
    Function.Injective (seedWordSource (r := r)) := by
  intro u v h
  obtain ⟨_, pu, eu⟩ := seedWord_spec u
  obtain ⟨_, pv, ev⟩ := seedWord_spec v
  rw [h] at pu eu
  have hl := le_antisymm (seed_hit_time_le nr eu ev) (seed_hit_time_le nr ev eu)
  exact Subtype.ext (pu.symm.trans (hl ▸ pv))

/-- The exact affine multiplier gives the reciprocal source-size bound, including the empty word. -/
theorem inverse_seed_affine_weight {r : Nat} (w : ExactSeedWord r) :
    (seedWordSource w : ℝ) * (3 ^ w.val.length / 2 ^ w.val.sum) ≤ r := by
  obtain ⟨_, hp, hr⟩ := seedWord_spec w
  have h := syrAffine w.val.length (seedWordSource w)
  rw [hp, hr] at h
  have hle : seedWordSource w * 3^w.val.length ≤ r * 2^w.val.sum := by
    rw [Nat.mul_comm (seedWordSource w), Nat.mul_comm r]; omega
  rw [← mul_div_assoc, div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) w.val.sum)]
  exact_mod_cast hle

/-- A finite cycle containing the seed's successor supplies the no-return hypothesis
for every seed strictly above the cycle. Forward closure alone suffices. -/
theorem inverse_seed_injective_above_cycle {r : ℕ} (cycle : Finset ℕ)
    (successor : syrStep r ∈ cycle)
    (closed : ∀ x ∈ cycle, syrStep x ∈ cycle)
    (above : ∀ x ∈ cycle, x < r) :
    Function.Injective (seedWordSource (r := r)) := by
  apply inverse_seed_injective
  have stays (j x : ℕ) (hx : x ∈ cycle) : syrIter j x ∈ cycle := by
    induction j generalizing x with
    | zero => exact hx
    | succ j ih => exact ih _ (closed x hx)
  rintro (_ | j) hj ret
  · omega
  · exact (above _ (stays j (syrStep r) successor)).ne ret

open Filter

/-- Starts whose first visit to the positive interval [1,B] occurs at y. -/
def FirstFloorAt (B y : ℕ) : Set ℕ :=
  {n | 0 < n ∧ 0 < y ∧ y ≤ B ∧ ∃ t, iter t n = y ∧ ∀ j < t, B < iter j n}

private theorem bounded_after_hit_one {i n : ℕ} (h : iter i n = 1) :
    ∃ U, ∀ j, iter j n ≤ U := by
  induction i generalizing n with
  | zero =>
    have stay (j x : ℕ) (hx : x = 1 ∨ x = 2 ∨ x = 4) : iter j x ≤ 4 := by
      induction j generalizing x with
      | zero => change x ≤ 4; omega
      | succ j ih =>
        apply ih (step x)
        rcases hx with rfl | rfl | rfl <;> decide
    exact ⟨4, fun j => stay j n (Or.inl h)⟩
  | succ i ih =>
    obtain ⟨U, hU⟩ := ih (n := step n) h
    refine ⟨max n U, fun j => ?_⟩
    cases j with
    | zero => exact le_max_left _ _
    | succ j => exact (hU j).trans (le_max_right _ _)

private theorem verified_forward_bound {B : ℕ} (hf : VerifiedFloor B) :
    ∃ U, ∀ x, 0 < x → x ≤ B → ∀ j, iter j x ≤ U := by
  induction B with
  | zero => exact ⟨0, fun _ hx hl => False.elim (by omega)⟩
  | succ B ih =>
    obtain ⟨U, hU⟩ := ih (fun x hx h => hf x hx (by omega))
    obtain ⟨i, hi⟩ := (hf (B+1) (by omega) (by omega)).2
    obtain ⟨V, hV⟩ := bounded_after_hit_one hi
    refine ⟨max U V, fun x hx hl j => ?_⟩
    by_cases he : x = B+1
    · exact he ▸ (hV j).trans (le_max_right _ _)
    · exact (hU x hx (by omega) j).trans (le_max_left _ _)

/-- The basin of one dyadic lift is contained in the first-entry cell. -/
theorem dyadic_basin_first_entry {B y : ℕ} (hf : VerifiedFloor B)
    (hy : y ≤ B) (htop : B < 2*y) : ∃ t, Basin (2^t*y) ⊆ FirstFloorAt B y := by
  obtain ⟨U, bound⟩ := verified_forward_bound hf
  have ypos : 0 < y := by omega
  have high : U < 2^U*y :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_right _ ypos)
  refine ⟨U, fun n hn => ?_⟩
  obtain ⟨hn, i, hi⟩ := hn
  refine ⟨hn, ypos, hy, i+U, by rw [raw_add, hi, ladder_halves], ?_⟩
  intro j hj
  by_cases hji : j < i
  · by_contra! low
    have cap := bound (iter j n) (raw_pos hn j) low (i-j)
    rw [← raw_add, Nat.add_sub_of_le hji.le, hi] at cap
    omega
  · let d := j-i
    have hd : d < U := by dsimp [d]; omega
    have hj' : j = i+d := by dsimp [d]; omega
    have hf' : 2^U*y = 2^d*(2^(U-d)*y) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hd.le]
    rw [hj', raw_add, hi, hf', ladder_halves]
    apply htop.trans_le
    exact Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ U-d by omega))

/-- Every eligible y in the upper half of a verified floor carries positive first-entry mass. -/
theorem fixed_floor_first_entry_positive (hM : HasPositiveLowerDensityPredecessors)
    {B y : ℕ} (hf : VerifiedFloor B) (hy : y ≤ B) (htop : B < 2*y) (h3 : ¬3 ∣ y) :
    0 < lowerNaturalDensity (FirstFloorAt B y) := by
  obtain ⟨t, hs⟩ := dyadic_basin_first_entry hf hy htop
  have unit : ¬3 ∣ 2^t*y := fun h => (Nat.prime_three.dvd_mul.mp h).elim
    (fun hp => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hp)) h3
  apply (hM _ (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)) unit).trans_le
  exact liminf_le_liminf (.of_forall (density_mono hs))
    (density_below _) (density_above _).isCoboundedUnder_ge

#print axioms basin_one_iff_reverseTree_reachable
#print axioms bad_orbit_hits_coprime_three
#print axioms disjoint_upper_add_lower_le_one
#print axioms mazur_reduction_conjecture_iff_upperDensity_one
#print axioms floor_iff_basin
#print axioms conjecture_iff_verified_floor
#print axioms verified_floor_32767
#print axioms conjecture_iff_floor_32767
#print axioms leastBad_odd
#print axioms leastBad_next_target
#print axioms leastBad_basin_min
#print axioms min_bad_component_density_race
#print axioms uniform_comparison_implies_conjecture
#print axioms positive_liminf_of_predecessor_counts
#print axioms diagonal_count_implies_conjecture
#print axioms conjecture_iff_independent_pair_coalescence
#print axioms mersenne_basin_subset
#print axioms reciprocal_floor_unbounded
#print axioms inverseSeed_factor
#print axioms inverseSeed_valuation
#print axioms inverseSeed_residue_permutation
#print axioms inverseSeed_reaches
#print axioms inverseSeed_nonperiodic_in_two_blocks
#print axioms inverseSeed_linear_height
#print axioms seedWord_source_unique
#print axioms inverse_seed_injective
#print axioms inverse_seed_affine_weight
#print axioms inverse_seed_injective_above_cycle
#print axioms dyadic_basin_first_entry
#print axioms fixed_floor_first_entry_positive

end Collatz.Wave3.DensityAmplification
