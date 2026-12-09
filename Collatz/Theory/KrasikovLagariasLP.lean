import Collatz.Theory.KrasikovLagariasAndDensity
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Retarded difference inequalities and ordinary Collatz predecessors

A finite row lists branches by edge, so several distinct branches may have the
same destination state. A comparison function propagates along any strictly
decreasing natural rank. For affine cutoffs, a common shift absorbs the loss
from both the additive offsets and the natural-number floor.

For an acyclic Collatz root and a fixed absolute cutoff, a child's subtree has
strictly smaller cardinality. This rank lets the residue certificate retain
the full contribution from a divided child even when that child is smaller
than its parent.
-/

namespace Collatz.Theory

open Finset

/-- A finite row of affine cutoffs at each state. Only active edges must have
scale in the open unit interval. Offsets can have either sign. -/
structure RetardedSystem (ι ε : Type*) where
  edges : ι → Finset ε
  child : ι → ε → ι
  scale : ι → ε → ℝ
  offset : ι → ε → ℝ
  scale_pos : ∀ i e, e ∈ edges i → 0 < scale i e
  scale_lt_one : ∀ i e, e ∈ edges i → scale i e < 1

namespace RetardedSystem

/-- Comparison on a finitely branching transition system with a decreasing rank.
The two row hypotheses separate the numerical certificate from the counting
inequality. The valid states may form an infinite set. -/
theorem induction {σ ε : Type*} (edges : σ → Finset ε) (dst : σ → ε → σ)
    (rank : σ → ℕ) (valid terminal : σ → Prop) (value test : σ → ℝ)
    (base : ∀ s, valid s → terminal s → test s ≤ value s)
    (ret : ∀ s, valid s → ¬terminal s → ∀ e ∈ edges s,
      valid (dst s e) ∧ rank (dst s e) < rank s)
    (cert : ∀ s, valid s → ¬terminal s → test s ≤ ∑ e ∈ edges s, test (dst s e))
    (rec : ∀ s, valid s → ¬terminal s → ∑ e ∈ edges s, value (dst s e) ≤ value s) :
    ∀ s, valid s → test s ≤ value s := by
  intro s
  induction hn : rank s using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    intro hs
    by_cases h : terminal s
    · exact base s hs h
    · refine (cert s hs h).trans ((sum_le_sum fun e he => ?_).trans (rec s hs h))
      obtain ⟨hd, hr⟩ := ret s hs h e he
      exact ih _ (hr.trans_eq hn) _ rfl hd

/-- Lower endpoints for all discounted coefficients can be verified by powers
and a row sum entirely in the rational numbers. -/
theorem rational_row_certificate {ε : Type*} (E : Finset ε) (a t u : ε → ℚ)
    (w : ℚ) (p q : ℕ) (hq : q ≠ 0)
    (ha : ∀ e ∈ E, 0 ≤ a e) (ht : ∀ e ∈ E, 0 ≤ t e) (hu : ∀ e ∈ E, 0 ≤ u e)
    (hpowers : ∀ e ∈ E, t e ^ q ≤ a e ^ p) (hrow : w ≤ ∑ e ∈ E, u e * t e) :
    (w : ℝ) ≤ ∑ e ∈ E, (u e : ℝ) * (a e : ℝ) ^ ((p : ℝ) / q) := by
  have row : (w : ℝ) ≤ ∑ e ∈ E, (u e : ℝ) * (t e : ℝ) := by exact_mod_cast hrow
  refine row.trans (sum_le_sum fun e he => mul_le_mul_of_nonneg_left ?_ (by exact_mod_cast hu e he))
  have ha' : 0 ≤ (a e : ℝ) := by exact_mod_cast ha e he
  have ht' : 0 ≤ (t e : ℝ) := by exact_mod_cast ht e he
  have hq' : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq
  rw [div_eq_mul_inv, Real.rpow_natCast_mul ha']
  apply (Real.le_rpow_inv_iff_of_pos ht' (pow_nonneg ha' _) hq').2
  rw [Real.rpow_natCast]
  exact_mod_cast hpowers e he

private theorem uniform_positive {σ : Type*} [Finite σ] (v : σ → ℝ)
    (hv : ∀ s, 0 < v s) : ∃ c : ℝ, 0 < c ∧ ∀ s, c ≤ v s := by
  cases isEmpty_or_nonempty σ with
  | inl h => exact ⟨1, zero_lt_one, fun s => isEmptyElim s⟩
  | inr h =>
    obtain ⟨s, hs⟩ := Finite.exists_min v
    exact ⟨v s, hv s, hs⟩

/-- The actual integer argument of a row at cutoff `n`. -/
noncomputable def cutoff {ι ε : Type*} (S : RetardedSystem ι ε) (i : ι) (e : ε)
    (n : ℕ) : ℕ := ⌊S.scale i e * n - S.offset i e⌋₊

/-- Power growth from a positive finite seed interval. The two entry inequalities
are checked once at the first recursive cutoff. They keep every child above
the seed threshold and strictly below its parent thereafter. -/
theorem affine_floor_power {ι ε : Type*} [Fintype ι] (S : RetardedSystem ι ε)
    (f : ι → ℕ → ℝ) (w : ι → ℝ) (γ : ℝ) (L D : ℕ) (hγ : 0 < γ)
    (hw : ∀ i, 0 < w i)
    (hentry : ∀ i e, e ∈ S.edges i →
      (L : ℝ) ≤ S.scale i e * ((D : ℝ) + 1) - S.offset i e ∧
      S.scale i e * ((D : ℝ) + 1) - S.offset i e < (D : ℝ) + 1)
    (hseed : ∀ i n, L ≤ n → n ≤ D → 0 < f i n)
    (hcert : ∀ i, w i ≤ ∑ e ∈ S.edges i, w (S.child i e) * S.scale i e ^ γ)
    (hrec : ∀ i n, D < n → ∑ e ∈ S.edges i, f (S.child i e) (S.cutoff i e n) ≤ f i n) :
    ∃ c : ℝ, 0 < c ∧ ∀ i n, L ≤ n → c * w i * (n : ℝ) ^ γ ≤ f i n := by
  classical
  let E := (i : ι) × {e // e ∈ S.edges i}
  let loss (z : E) := (S.offset z.1 z.2 + 1) / (1 - S.scale z.1 z.2)
  obtain ⟨B, hB⟩ := Finite.bddAbove_range loss
  let K := max 1 B
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left ..)
  have shift (i e) (he : e ∈ S.edges i) (n : ℕ) :
      S.scale i e * ((n : ℝ) + K) ≤ (S.cutoff i e n : ℝ) + K := by
    have h := (hB (Set.mem_range_self (⟨i, ⟨e, he⟩⟩ : E))).trans (le_max_right 1 B)
    change (S.offset i e + 1) / (1 - S.scale i e) ≤ K at h
    have hd := (div_le_iff₀ (sub_pos.mpr (S.scale_lt_one i e he))).mp h
    have hf := Nat.lt_floor_add_one (S.scale i e * n - S.offset i e)
    unfold cutoff
    linarith only [hd, hf]
  let v (i : ι) (n : ℕ) := w i * ((n : ℝ) + K) ^ γ
  have hv (i : ι) (n : ℕ) : 0 < v i n :=
    mul_pos (hw i) (Real.rpow_pos_of_pos (by positivity) _)
  let I := ι × {n // n ∈ Icc L D}
  let ratio (s : I) := f s.1 s.2 / v s.1 s.2
  obtain ⟨c, hc, hsmall⟩ := uniform_positive ratio fun s =>
    div_pos (hseed s.1 s.2 (mem_Icc.mp s.2.property).1 (mem_Icc.mp s.2.property).2) (hv _ _)
  let next (s : ι × ℕ) (e : ε) := (S.child s.1 e, S.cutoff s.1 e s.2)
  have bound := RetardedSystem.induction (fun s : ι × ℕ => S.edges s.1) next Prod.snd
    (fun s => L ≤ s.2) (fun s => s.2 ≤ D) (fun s => f s.1 s.2) (fun s => c * v s.1 s.2)
    (by
      rintro ⟨i, n⟩ hn hn'
      exact (le_div_iff₀ (hv i n)).mp (hsmall ⟨i, ⟨n, mem_Icc.mpr ⟨hn, hn'⟩⟩⟩))
    (by
      rintro ⟨i, n⟩ _ hn e he
      change ¬n ≤ D at hn
      change L ≤ S.cutoff i e n ∧ S.cutoff i e n < n
      have hn' : (D : ℝ) + 1 ≤ n := by exact_mod_cast (show D + 1 ≤ n by omega)
      obtain ⟨hlo, hhi⟩ := hentry i e he
      have pos := S.scale_pos i e he
      have lower : (L : ℝ) ≤ S.scale i e * n - S.offset i e := by
        linarith [mul_le_mul_of_nonneg_left hn' pos.le]
      have upper : S.scale i e * n - S.offset i e < (n : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left hn' (sub_nonneg.mpr (S.scale_lt_one i e he).le)]
      exact ⟨(Nat.le_floor_iff ((Nat.cast_nonneg L).trans lower)).2 lower,
        (Nat.floor_lt ((Nat.cast_nonneg L).trans lower)).2 upper⟩)
    (by
      rintro ⟨i, n⟩ _ _
      change c * v i n ≤ ∑ e ∈ S.edges i, c * v (S.child i e) (S.cutoff i e n)
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ hc.le
      calc
        v i n ≤ (∑ e ∈ S.edges i, w (S.child i e) * S.scale i e ^ γ) * ((n : ℝ) + K) ^ γ :=
          mul_le_mul_of_nonneg_right (hcert _) (Real.rpow_nonneg (by positivity) _)
        _ = ∑ e ∈ S.edges i, w (S.child i e) * (S.scale i e * ((n : ℝ) + K)) ^ γ := by
          rw [sum_mul]
          refine sum_congr rfl fun e he => ?_
          rw [Real.mul_rpow (S.scale_pos _ _ he).le (by positivity), mul_assoc]
        _ ≤ _ := sum_le_sum fun e he => mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (mul_nonneg (S.scale_pos _ _ he).le (by positivity))
            (shift _ _ he _) hγ.le) (hw _).le)
    (fun s _ hn => hrec s.1 s.2 (by simpa using hn))
  refine ⟨c, hc, fun i n hn => ?_⟩
  calc
    c * w i * (n : ℝ) ^ γ ≤ c * w i * ((n : ℝ) + K) ^ γ := by
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (le_add_of_nonneg_right hK.le) hγ.le)
        (mul_pos hc (hw i)).le
    _ = c * v i n := mul_assoc ..
    _ ≤ f i n := bound (i, n) hn

/-- Eventual affine recurrences need no supplied induction threshold. Finite
rows and strict contraction give a common threshold; positivity from `L`
supplies the finite initial interval. -/
theorem eventual_affine_floor_power {ι ε : Type*} [Fintype ι] (S : RetardedSystem ι ε)
    (f : ι → ℕ → ℝ) (w : ι → ℝ) (γ : ℝ) (L R : ℕ) (hγ : 0 < γ)
    (hw : ∀ i, 0 < w i) (hpos : ∀ i n, L ≤ n → 0 < f i n)
    (hcert : ∀ i, w i ≤ ∑ e ∈ S.edges i, w (S.child i e) * S.scale i e ^ γ)
    (hrec : ∀ i n, R ≤ n → ∑ e ∈ S.edges i, f (S.child i e) (S.cutoff i e n) ≤ f i n) :
    ∃ c : ℝ, 0 < c ∧ ∀ i n, L ≤ n → c * w i * (n : ℝ) ^ γ ≤ f i n := by
  classical
  let E := (i : ι) × {e // e ∈ S.edges i}
  let threshold (z : E) := max (((L : ℝ) + S.offset z.1 z.2) / S.scale z.1 z.2)
    (-S.offset z.1 z.2 / (1 - S.scale z.1 z.2))
  obtain ⟨B, hB⟩ := Finite.bddAbove_range threshold
  obtain ⟨d, hd⟩ := exists_nat_gt B
  let D := max R d
  have hD : B < (D : ℝ) + 1 := by
    have : (d : ℝ) ≤ D := by exact_mod_cast le_max_right R d
    linarith
  apply S.affine_floor_power f w γ L D hγ hw _ (fun i n hn _ => hpos i n hn) hcert
    (fun i n hn => hrec i n ((le_max_left R d).trans hn.le))
  intro i e he
  have h := (hB (Set.mem_range_self (⟨i, ⟨e, he⟩⟩ : E))).trans_lt hD
  change max (((L : ℝ) + S.offset i e) / S.scale i e)
    (-S.offset i e / (1 - S.scale i e)) < (D : ℝ) + 1 at h
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp h
  have h₃ := (div_lt_iff₀ (S.scale_pos i e he)).mp h₁
  have h₄ := (div_lt_iff₀ (sub_pos.mpr (S.scale_lt_one i e he))).mp h₂
  constructor <;> linarith

end RetardedSystem

/-! ## Comparison on the grouped inverse tree -/

/-- The second inverse branch on residues two and eight modulo nine. -/
def klDividedChild (a : ℕ) : ℕ :=
  if a % 9 = 2 then 2 * ((2 * a - 1) / 3) else (2 * a - 1) / 3

theorem klDividedChild_spec {a : ℕ} (ha : a % 3 = 2) (h : a % 9 ≠ 5) :
    klDividedChild a % 3 = 2 ∧ klParent (klDividedChild a) = a ∧ 4*a ≠ klDividedChild a := by
  unfold klDividedChild klParent
  split <;> split_ifs <;> omega

/-- A feasible positive, bounded weight for the homogeneous inverse-tree rows.
Weights may be pulled back from any finite ternary residue level. -/
structure KLRowCertificate (γ : ℝ) where
  weight : ℕ → ℝ
  cap : ℝ
  pos : ∀ a, a % 3 = 2 → 0 < weight a
  bounded : ∀ a, a % 3 = 2 → weight a ≤ cap
  row : ∀ a, a % 3 = 2 → weight a ≤ (1/4 : ℝ)^γ * weight (4*a) +
    (if a%9 = 5 then 0 else (if a%9 = 2 then (3/4 : ℝ) else 3/2)^γ * weight (klDividedChild a))

private def lpChildren (a : ℕ) : Finset ℕ :=
  if a % 9 = 5 then {4*a} else {4*a, klDividedChild a}

private theorem lpMainParent (a : ℕ) : klParent (4*a) = a := by simp [klParent]

/-- An acyclic vertex is lost when one restricts its tree to a single child. -/
theorem klTree_card_lt_parent {a b : ℕ} {X : ℝ} (ha : 0 < a) (hX : (a : ℝ) ≤ X)
    (hf : klAcyclic a) (hb : klParent b = a) :
    (klTree b X).card < (klTree a X).card := by
  classical
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨klTree_mono_child hb le_rfl, ?_⟩
  intro he
  have hm := klTree_self ha hX
  rw [← he] at hm
  obtain ⟨_, j, hj⟩ := Finset.mem_filter.mp hm
  exact hf j (by rw [Function.iterate_succ_apply', hj, hb])

private theorem lpChildFacts {a b : ℕ} (ha : a % 3 = 2) (hb : b ∈ lpChildren a) :
    b % 3 = 2 ∧ klParent b = a ∧ b ≤ 4*a := by
  have main : (4*a) % 3 = 2 ∧ klParent (4*a) = a ∧ 4*a ≤ 4*a :=
    ⟨by omega, lpMainParent _, le_rfl⟩
  by_cases h : a % 9 = 5
  · simp [lpChildren, h] at hb
    exact hb ▸ main
  · simp [lpChildren, h] at hb
    rcases hb with rfl | rfl
    · exact main
    · obtain ⟨hm, hp, _⟩ := klDividedChild_spec ha h
      exact ⟨hm, hp, by unfold klDividedChild; split <;> omega⟩

private theorem lpChildren_card {a : ℕ} (ha : a % 3 = 2) (hf : klAcyclic a) (X : ℝ) :
    ∑ b ∈ lpChildren a, ((klTree b X).card : ℝ) ≤ (klTree a X).card := by
  have hm := klTree_mono_child (lpMainParent a) (le_refl X)
  by_cases h : a % 9 = 5
  · simp only [lpChildren, h, ite_true, sum_singleton]
    exact_mod_cast Finset.card_le_card hm
  · obtain ⟨_, hp, hne⟩ := klDividedChild_spec ha h
    have hs := klTree_mono_child hp (le_refl X)
    have hu := Finset.card_le_card (Finset.union_subset hm hs)
    rw [Finset.card_union_of_disjoint (klTree_disjoint hf (lpMainParent _) hp hne)] at hu
    simp [lpChildren, h, hne]
    exact_mod_cast hu

private theorem lpTransfer {γ X a b d w : ℝ} (hg : 0 ≤ γ) (hX : 0 ≤ X)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d) (hw : 0 ≤ w) (hab : d*b ≤ a) :
    (d^γ*w)*(X/a)^γ ≤ w*(X/b)^γ := by
  rw [show (d^γ*w)*(X/a)^γ = w*(d*(X/a))^γ by
    rw [Real.mul_rpow hd (div_nonneg hX ha.le)]; ring]
  apply mul_le_mul_of_nonneg_left _ hw
  apply Real.rpow_le_rpow (mul_nonneg hd (div_nonneg hX ha.le)) _ hg
  rw [le_div_iff₀ hb]
  calc
    d*(X/a)*b = X*(d*b)/a := by ring
    _ ≤ X*a/a := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab hX) ha.le
    _ = X := by field_simp

private theorem lpTestRow {γ : ℝ} (C : KLRowCertificate γ) (hg : 0 ≤ γ)
    {a : ℕ} (ha : a % 3 = 2) (X : ℕ) :
    C.weight a * ((X : ℝ)/a)^γ ≤ ∑ b ∈ lpChildren a, C.weight b * ((X : ℝ)/b)^γ := by
  have a0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have main := lpTransfer (γ := γ) (X := (X : ℝ)) (a := (a : ℝ)) (b := ((4*a : ℕ) : ℝ))
    (d := 1/4) hg (by positivity) a0 (by push_cast; positivity) (by norm_num)
    (C.pos (4*a) (by omega)).le (by push_cast; linarith)
  have hr := mul_le_mul_of_nonneg_right (C.row a ha) (Real.rpow_nonneg
    (div_nonneg (Nat.cast_nonneg X) a0.le) γ)
  by_cases h : a % 9 = 5
  · simp only [h, ite_true, add_zero] at hr
    simpa only [lpChildren, h, ite_true, sum_singleton] using hr.trans main
  · obtain ⟨hm, _, hne⟩ := klDividedChild_spec ha h
    let d : ℝ := if a%9 = 2 then 3/4 else 3/2
    have scale : d*(klDividedChild a : ℝ) ≤ a := by
      by_cases hs : a%9 = 2
      · have hn : 3*klDividedChild a ≤ 4*a := by simp only [klDividedChild, hs, ite_true]; omega
        have hc : (3:ℝ)*(klDividedChild a : ℝ) ≤ 4*a := by exact_mod_cast hn
        simp only [d, hs, ite_true]; linarith
      · have hn : 3*klDividedChild a ≤ 2*a := by simp only [klDividedChild, hs, ite_false]; omega
        have hc : (3:ℝ)*(klDividedChild a : ℝ) ≤ 2*a := by exact_mod_cast hn
        simp only [d, hs, ite_false]; linarith
    have side := lpTransfer hg (Nat.cast_nonneg X) a0
      (show (0 : ℝ) < klDividedChild a by exact_mod_cast (show 0 < klDividedChild a by omega))
      (show 0 ≤ d by dsimp [d]; split <;> norm_num) (C.pos _ hm).le scale
    simp only [h, ite_false, add_mul] at hr
    simpa [lpChildren, h, hne] using hr.trans (add_le_add main side)

/-- A feasible residue row gives a uniform power bound at every acyclic vertex.
The scale is relative to the vertex. At the boundary `X < 4*a`, the vertex itself
supplies the initial count. -/
theorem KLRowCertificate.tree_lower_bound {γ : ℝ} (C : KLRowCertificate γ) (hg : 0 ≤ γ)
    {a X : ℕ} (ha : a % 3 = 2) (hf : klAcyclic a) (haX : a ≤ X) :
    C.weight a * ((X : ℝ)/a)^γ ≤ (C.cap * (4 : ℝ)^γ) * (klTree a X).card := by
  let valid (b : ℕ) := b % 3 = 2 ∧ klAcyclic b ∧ b ≤ X
  let scale := C.cap * (4 : ℝ)^γ
  have hc : 0 ≤ C.cap := ((C.pos 2 (by decide)).le.trans (C.bounded 2 (by decide)))
  have hscale : 0 ≤ scale := mul_nonneg hc (by positivity)
  apply RetardedSystem.induction lpChildren (fun _ b => b) (fun b => (klTree b X).card)
    valid (fun b => X < 4*b) (fun b => scale * (klTree b X).card)
    (fun b => C.weight b * ((X : ℝ)/b)^γ) _ _ _ _ a ⟨ha,hf,haX⟩
  · rintro b ⟨hm, _, hbX⟩ h
    have hb : 0 < b := by omega
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have h₄ : (X : ℝ)/b ≤ 4 := (div_le_iff₀ hb').2 (by exact_mod_cast h.le)
    have hone : (1 : ℝ) ≤ (klTree b (X : ℝ)).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨b, klTree_self hb (by exact_mod_cast hbX)⟩
    exact (mul_le_mul (C.bounded b hm)
      (Real.rpow_le_rpow (by positivity) h₄ hg) (by positivity) hc).trans
      (le_mul_of_one_le_right hscale hone)
  · rintro b ⟨hm, hf, hbX⟩ h e he
    obtain ⟨hem, hep, heb⟩ := lpChildFacts hm he
    exact ⟨⟨hem, klAcyclic_child hf hep, heb.trans (Nat.le_of_not_gt h)⟩,
      klTree_card_lt_parent (by omega) (by exact_mod_cast hbX) hf hep⟩
  · exact fun b hb _ => lpTestRow C hg hb.1 X
  · intro b hb _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (lpChildren_card hb.1 hb.2.1 X) hscale

/-! ## From the grouped inverse tree to an arbitrary ordinary target -/

private theorem ordinary_iter_add (i j n : ℕ) :
    Collatz.iter (i + j) n = Collatz.iter i (Collatz.iter j n) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => exact ih (Collatz.step n)

private theorem kl_parent_hit (n : ℕ) : ∃ k, Collatz.iter k n = klParent n := by
  by_cases h₄ : n % 4 = 0
  · refine ⟨2, ?_⟩
    have h₂ : n % 2 = 0 := by omega
    have hh : n / 2 % 2 = 0 := by omega
    simp [Collatz.iter, Collatz.step, klParent, h₄, h₂, hh, Nat.div_div_eq_div_mul]
  · by_cases h₂ : n % 2 = 0
    · refine ⟨3, ?_⟩
      have hh : n / 2 % 2 ≠ 0 := by omega
      have h₃ : (3 * (n / 2) + 1) % 2 = 0 := by omega
      simp [Collatz.iter, Collatz.step, klParent, h₄, h₂, hh, h₃]
    · refine ⟨2, ?_⟩
      have h₃ : (3 * n + 1) % 2 = 0 := by omega
      simp [Collatz.iter, Collatz.step, klParent, h₄, h₂, h₃]

private theorem hit_trans {a b c : ℕ} (h : ∃ k, Collatz.iter k a = b)
    (h' : ∃ k, Collatz.iter k b = c) : ∃ k, Collatz.iter k a = c := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := h'
  exact ⟨j + i, by rw [ordinary_iter_add, hi, hj]⟩

private theorem kl_iter_hit (k n : ℕ) : ∃ j, Collatz.iter j n = (klParent^[k]) n := by
  induction k generalizing n with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact hit_trans (kl_parent_hit n) (ih (klParent n))

/-- Every member of a grouped inverse tree visits every ordinary target visited by its root. -/
theorem klTree_le_predecessorCount {r a X : ℕ} {H : ℝ} (hH : H ≤ (X : ℝ))
    (hr : ∃ k, Collatz.iter k r = a) : (klTree r H).card ≤ predecessorCount a X := by
  classical
  unfold predecessorCount countingFn
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hbound, k, hk⟩ := Finset.mem_filter.mp hn
  obtain ⟨hn, hnH⟩ := Finset.mem_Ioc.mp hbound
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_Ioc.mpr ⟨hn, hnH.trans (Nat.floor_le_of_le hH)⟩,
    hit_trans (hk ▸ kl_iter_hit k n) hr⟩

private theorem acyclic_siblings {m b c : ℕ} (hb : klParent b = m)
    (hc : klParent c = m) (hne : b ≠ c) : klAcyclic b ∨ klAcyclic c := by
  by_contra! h
  obtain ⟨hb', hc'⟩ := h
  unfold klAcyclic at hb' hc'
  push Not at hb' hc'
  obtain ⟨i, hi⟩ := hb'
  obtain ⟨j, hj⟩ := hc'
  exact hne (Function.IsPeriodicPt.eq_of_apply_eq
    (show Function.IsPeriodicPt klParent (i + 1) b from hi)
    (show Function.IsPeriodicPt klParent (j + 1) c from hj)
    (by omega) (by omega) (hb.trans hc.symm))

/-- Even a periodic target prime to three has an off-cycle inverse-tree root of size at most
`32*a`. At a genuine split at most one sibling can lie on a cycle of the grouped map. -/
theorem exists_acyclic_kl_anchor {a : ℕ} (ha : a % 3 ≠ 0) :
    ∃ r ≤ 32 * a, r % 3 = 2 ∧ klAcyclic r ∧ ∃ k, Collatz.iter k r = a := by
  obtain ⟨b, hb, hbsize, hba⟩ : ∃ b, b % 3 = 2 ∧ b ≤ 2 * a ∧ ∃ k, Collatz.iter k b = a := by
    by_cases h : a % 3 = 2
    · exact ⟨a, h, by omega, 0, rfl⟩
    · exact ⟨2 * a, by omega, le_rfl, 1, by simp [Collatz.iter, Collatz.step]⟩
  obtain ⟨m, hm, hm₅, hmsize, hma⟩ :
      ∃ m, m % 3 = 2 ∧ m % 9 ≠ 5 ∧ m ≤ 4 * b ∧ ∃ k, Collatz.iter k m = a := by
    by_cases h : b % 9 = 5
    · have hp : klParent (4 * b) = b := by simp [klParent]
      exact ⟨4*b, by omega, by omega, le_rfl,
        hit_trans (by simpa only [hp] using kl_parent_hit (4*b)) hba⟩
    · exact ⟨b, hb, h, by omega, hba⟩
  have hs := klDividedChild_spec hm hm₅
  have hsmall : klDividedChild m ≤ 4*m := by unfold klDividedChild; split <;> omega
  have hp : klParent (4 * m) = m := by simp [klParent]
  rcases acyclic_siblings hp hs.2.1 hs.2.2 with h | h
  · exact ⟨4*m, by omega, by omega, h,
      hit_trans (by simpa only [hp] using kl_parent_hit (4*m)) hma⟩
  · exact ⟨klDividedChild m, by omega, hs.1, h,
      hit_trans (by simpa only [hs.2.1] using kl_parent_hit (klDividedChild m)) hma⟩

open scoped Classical in
/-- The theory's counting convention agrees with filtering the closed positive interval. -/
theorem predecessorCount_eq_card_Icc (a X : ℕ) :
    predecessorCount a X = ((Icc 1 X).filter (fun n => ∃ k, Collatz.iter k n = a)).card := by
  unfold predecessorCount countingFn
  congr 2

/-- Transfer any feasible nonnegative-exponent certificate to the frozen ordinary
iteration. The constant may depend on the target; the estimate begins at the target itself. -/
theorem KLRowCertificate.predecessor_lower_bound {γ : ℝ} (C : KLRowCertificate γ)
    (hg : 0 ≤ γ) {a : ℕ} (ha : a % 3 ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, a ≤ X → c * (X : ℝ)^γ ≤ predecessorCount a X := by
  classical
  obtain ⟨r, _, hm, hf, hit⟩ := exists_acyclic_kl_anchor ha
  have hr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  let K := C.cap * (4 : ℝ)^γ
  have hK : 0 < K := mul_pos ((C.pos r hm).trans_le (C.bounded r hm)) (by positivity)
  have hpow := Real.rpow_pos_of_pos hr γ
  refine ⟨min (1 / (r : ℝ)^γ) (C.weight r / ((r : ℝ)^γ * K)),
    lt_min (by positivity) (div_pos (C.pos r hm) (mul_pos hpow hK)), ?_⟩
  intro X haX
  have hX := Real.rpow_nonneg (Nat.cast_nonneg X) γ
  by_cases h : r ≤ X
  · have hl := C.tree_lower_bound hg hm hf h
    rw [Real.div_rpow (Nat.cast_nonneg X) hr.le] at hl
    have ht : ((klTree r (X : ℝ)).card : ℝ) ≤ predecessorCount a X := by
      exact_mod_cast klTree_le_predecessorCount (le_refl (X : ℝ)) hit
    calc
      _ ≤ (C.weight r / ((r : ℝ)^γ * K)) * (X : ℝ)^γ :=
        mul_le_mul_of_nonneg_right (min_le_right ..) hX
      _ = (C.weight r * ((X : ℝ)^γ / (r : ℝ)^γ)) / K := by ring
      _ ≤ (klTree r (X : ℝ)).card := (div_le_iff₀ hK).2 (by rw [mul_comm _ K]; exact hl)
      _ ≤ _ := ht
  · have hself : 1 ≤ predecessorCount a X := by
      unfold predecessorCount countingFn
      apply Finset.card_pos.mpr
      exact ⟨a, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, haX⟩, 0, rfl⟩⟩
    calc
      _ ≤ (1/(r : ℝ)^γ) * (X : ℝ)^γ := mul_le_mul_of_nonneg_right (min_le_left ..) hX
      _ ≤ (1/(r : ℝ)^γ) * (r : ℝ)^γ :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg X) (by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge h))) hg)
          (by positivity)
      _ = 1 := by field_simp
      _ ≤ _ := by exact_mod_cast hself

/-! ## Construction of the level-eleven weight vector -/

/-- Simultaneous integer updates produce a candidate weight vector. The
finite row checker below verifies the decoded numbers independently. -/
private def candidatePages : List ℕ := Id.run do
  let q := 19683
  let n := 3*q
  let mut v : Array ℕ := Array.replicate n 65535
  for _ in [:86] do
    let mut avg := Array.emptyWithCapacity n
    let mut peak := 0
    for i in [:n] do
      let r := i%3
      let t := (if r = 0 then 4*i/3 else (2*i-1)/3) % q
      let side := if r = 1 then 0 else
        (if r = 0 then 7853 else 14057) * min v[t]! (min v[t+q]! v[t+2*q]!)
      let x := v[i]! + (3120*v[(4*i+2)%n]! + side)/10000
      avg := avg.push x
      peak := max peak x
    v := avg.map (fun x => 65535*x/peak)
  return (List.range 81).map fun pageIndex => Id.run do
    let mut packed : ℕ := 0
    for j in [:729] do
      let i := 729*pageIndex + (728-j)
      packed := (packed <<< 16) + (v[i]!-1)
    return packed

-- The elaborator contributes only a list of natural-number literals.
local elab "klWeightPages%" : term => return Lean.toExpr candidatePages

/-! ## Rational certificate at level eleven

Each of the 81 pages holds 729 base-65536 digits, encoding the positive weights
less one. A batch checks 27 consecutive indices of each of the three residue
types. The longest stride is 12, and a 325-digit window covers every lookup. -/

/-- The power supported by the certified ternary rows. -/
noncomputable def klHighExponent : ℝ := 21 / 25

theorem klHighExponent_pos : 0 < klHighExponent := by norm_num [klHighExponent]

private abbrev base : ℕ := 65536
private abbrev period : ℕ := 59049
private def pageWords : List ℕ := klWeightPages%
private def page (q : ℕ) : ℕ := pageWords[q%81]?.getD 0

private theorem page_lt (q : ℕ) : page q < base^729 := by
  have checkedPages : ∀ q : Fin 81, (pageWords[q.val]?).getD 0 < base^729 := by decide +kernel
  exact checkedPages ⟨q%81, Nat.mod_lt _ (by decide)⟩

private def getDigit (v j : ℕ) : ℕ := v / base^j % base
private def weightAt (t : ℕ) : ℕ := getDigit (page ((t%period)/729)) ((t%period)%729)
private def rowWeight (a : ℕ) : ℕ := weightAt (a / 3) + 1
private def stream (t : ℕ) : ℕ :=
  let q := (t%period)/729
  let r := (t%period)%729
  ((page q + (page ((q+1)%81) <<< (16*729))) >>> (16*r)) % base^325

set_option exponentiation.threshold 729 in
private theorem stream_arith (t : ℕ) :
    stream t = ((page ((t%period)/729) + page (((t%period)/729+1)%81)*base^729) /
      base^((t%period)%729)) % base^325 := by
  simp only [stream, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, pow_mul]
  rfl

private theorem digit_trunc (v s T : ℕ) (hs : s < T) :
    getDigit (v % base^T) s = getDigit v s := by
  have hp : base^T = base^s * base^(T-s) := by rw [← pow_add, show s+(T-s) = T by omega]
  simp only [getDigit, hp, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self base (by omega : T-s ≠ 0))

private theorem digit_shift (v j s : ℕ) : getDigit (v / base^j) s = getDigit v (j+s) := by
  simp only [getDigit, Nat.div_div_eq_div_mul, pow_add]

private theorem stream_digit (t s : ℕ) (hs : s < 325) :
    getDigit (stream t) s = weightAt (t+s) := by
  rw [stream_arith]
  simp only [weightAt, show period = 729 * 81 by decide,
    Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
  let q := t / 729
  let r := t % 729
  let lo := page (q%81)
  let hi := page ((q%81+1)%81)
  let d := lo + hi*base^729
  change getDigit ((d / base^r) % base^325) s =
    getDigit (page (((t+s)/729)%81)) ((t+s)%729)
  rw [digit_trunc _ _ _ hs, digit_shift]
  have hsplit : t = 729*q+r := (Nat.div_add_mod t 729).symm
  have hr : r < 729 := Nat.mod_lt _ (by decide)
  have hlo : lo < base^729 := page_lt _
  by_cases h : r+s < 729
  · have hq : (t+s)/729 = q := by omega
    have hm : (t+s)%729 = r+s := by omega
    rw [hq, hm, ← digit_trunc d (r+s) 729 h]
    simp only [d, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]
    rfl
  · let j := r+s-729
    have he : r+s = 729+j := by dsimp only [j]; omega
    have hj : j < 729 := by dsimp only [j]; omega
    have hq : (t+s)/729 = q+1 := by omega
    have hm : (t+s)%729 = j := by omega
    rw [hq, hm, ← Nat.mod_add_mod q 81 1, he, ← digit_shift]
    have hd : d / base^729 = hi := by
      dsimp only [d]
      rw [Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < base) _),
        Nat.div_eq_of_lt hlo, Nat.zero_add]
    rw [hd]

private def quickDigit (u j : ℕ) : ℕ := (u >>> (16*j)) % base

private theorem quickDigit_eq (u j : ℕ) : quickDigit u j = getDigit u j := by
  simp only [quickDigit, getDigit, Nat.shiftRight_eq_div_pow, pow_mul]
  rfl

private def scan (c stride : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | n+1, u, v, x, y, z =>
    Nat.ble (10000*(quickDigit u (3*n)+1)) (3120*(quickDigit v (12*n)+1) +
      c*(min (quickDigit x (stride*n)) (min (quickDigit y (stride*n)) (quickDigit z (stride*n)))+1)) &&
      scan c stride n u v x y z

private theorem scan_spec (c d n s u v x y z : ℕ)
    (h : scan c d n u v x y z = true) (hs : s<n) :
    10000*(getDigit u (3*s)+1) ≤ 3120*(getDigit v (12*s)+1) +
      c*(min (getDigit x (d*s)) (min (getDigit y (d*s)) (getDigit z (d*s)))+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [scan, Bool.and_eq_true, Nat.ble_eq, quickDigit_eq] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hs) with hl | rfl
    · exact ih h.2 hl
    · exact h.1

private def forceWindow (n : ℕ) (k : ℕ → Bool) : Bool :=
  match n with
  | 0 => k 0
  | m+1 => k (m+1)

private theorem forceWindow_eq (n : ℕ) (k : ℕ → Bool) : forceWindow n k = k n := by
  cases n <;> rfl

/-- Evaluate the five short digit windows once before checking their rows. -/
private def runScan (c d n u v x y z : ℕ) : Bool :=
  forceWindow u fun U => forceWindow v fun V => forceWindow x fun X =>
    forceWindow y fun Y => forceWindow z fun Z => scan c d n U V X Y Z

private def batch (t : ℕ) : Bool :=
  let j := 27*t
  runScan 7853 4 27 (stream (3*j)) (stream (12*j+2))
    (stream (4*j)) (stream (4*j+19683)) (stream (4*j+39366)) &&
  runScan 0 0 27 (stream (3*j+1)) (stream (12*j+6)) 0 0 0 &&
  runScan 14057 2 27 (stream (3*j+2)) (stream (12*j+10))
    (stream (2*j+1)) (stream (2*j+1+19683)) (stream (2*j+1+39366))

/-- Ternary subdivision keeps the kernel's evaluation stack logarithmic in the row count. -/
private def allRows (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, i => p i
  | k+1, i => allRows p k (3*i) && allRows p k (3*i+1) && allRows p k (3*i+2)

private theorem allRows_spec (p : ℕ → Bool) (k i : ℕ)
    (h : allRows p k (i / 3^k) = true) : p i = true := by
  induction k with
  | zero => simpa [allRows] using h
  | succ k ih =>
    apply ih
    let t := i / 3^k
    have hq : i / 3^(k+1) = t / 3 := by simp [t, Nat.div_div_eq_div_mul, pow_succ]
    rw [hq] at h
    simp only [allRows, Bool.and_eq_true] at h
    change allRows p k t = true
    rcases (show t = 3*(t/3) ∨ t = 3*(t/3)+1 ∨ t = 3*(t/3)+2 by omega) with e | e | e
    · rw [e]; exact h.1.1
    · rw [e]; exact h.1.2
    · rw [e]; exact h.2

-- Separate block proofs let Lean check the numerical certificate in parallel.
private theorem block0 : allRows batch 3 0 = true := by decide +kernel
private theorem block1 : allRows batch 3 1 = true := by decide +kernel
private theorem block2 : allRows batch 3 2 = true := by decide +kernel
private theorem block3 : allRows batch 3 3 = true := by decide +kernel
private theorem block4 : allRows batch 3 4 = true := by decide +kernel
private theorem block5 : allRows batch 3 5 = true := by decide +kernel
private theorem block6 : allRows batch 3 6 = true := by decide +kernel
private theorem block7 : allRows batch 3 7 = true := by decide +kernel
private theorem block8 : allRows batch 3 8 = true := by decide +kernel
private theorem block9 : allRows batch 3 9 = true := by decide +kernel
private theorem block10 : allRows batch 3 10 = true := by decide +kernel
private theorem block11 : allRows batch 3 11 = true := by decide +kernel
private theorem block12 : allRows batch 3 12 = true := by decide +kernel
private theorem block13 : allRows batch 3 13 = true := by decide +kernel
private theorem block14 : allRows batch 3 14 = true := by decide +kernel
private theorem block15 : allRows batch 3 15 = true := by decide +kernel
private theorem block16 : allRows batch 3 16 = true := by decide +kernel
private theorem block17 : allRows batch 3 17 = true := by decide +kernel
private theorem block18 : allRows batch 3 18 = true := by decide +kernel
private theorem block19 : allRows batch 3 19 = true := by decide +kernel
private theorem block20 : allRows batch 3 20 = true := by decide +kernel
private theorem block21 : allRows batch 3 21 = true := by decide +kernel
private theorem block22 : allRows batch 3 22 = true := by decide +kernel
private theorem block23 : allRows batch 3 23 = true := by decide +kernel
private theorem block24 : allRows batch 3 24 = true := by decide +kernel
private theorem block25 : allRows batch 3 25 = true := by decide +kernel
private theorem block26 : allRows batch 3 26 = true := by decide +kernel

private theorem joinBlocks (k i : ℕ)
    (h₀ : allRows batch k (3*i) = true)
    (h₁ : allRows batch k (3*i+1) = true)
    (h₂ : allRows batch k (3*i+2) = true) : allRows batch (k+1) i = true := by
  simpa only [allRows, Bool.and_eq_true] using And.intro (And.intro h₀ h₁) h₂

private theorem checked : allRows batch 6 0 = true :=
  joinBlocks 5 0
    (joinBlocks 4 0 (joinBlocks 3 0 block0 block1 block2) (joinBlocks 3 1 block3 block4 block5)
      (joinBlocks 3 2 block6 block7 block8))
    (joinBlocks 4 1 (joinBlocks 3 3 block9 block10 block11) (joinBlocks 3 4 block12 block13 block14)
      (joinBlocks 3 5 block15 block16 block17))
    (joinBlocks 4 2 (joinBlocks 3 6 block18 block19 block20) (joinBlocks 3 7 block21 block22 block23)
      (joinBlocks 3 8 block24 block25 block26))

private theorem weight_congr {u v : ℕ} (he : u % period = v % period) :
    weightAt u = weightAt v := by simp only [weightAt, he]

private theorem lift_bound (b x : ℕ) (hx : x%19683 = b%19683) :
    min (weightAt b) (min (weightAt (b+19683)) (weightAt (b+39366))) ≤ weightAt x := by
  rcases (show x%59049 = b%59049 ∨ x%59049 = (b+19683)%59049 ∨
      x%59049 = (b+39366)%59049 by omega) with h | h | h
  · rw [weight_congr h]; exact min_le_left ..
  · rw [weight_congr h]; exact (min_le_right ..).trans (min_le_left ..)
  · rw [weight_congr h]; exact (min_le_right ..).trans (min_le_right ..)

private theorem liftedRow (a : ℕ) (ha : a%3 = 2) :
    10000 * rowWeight a ≤ 3120 * rowWeight (4*a) +
      (if a%9 = 5 then 0 else (if a%9 = 2 then 7853 else 14057) * rowWeight (klDividedChild a)) := by
  have hdiv : a/9/27 = a/243 := by rw [Nat.div_div_eq_div_mul]
  let t := a/243 % 729
  let s := a/9 % 27
  have hs : s < 27 := Nat.mod_lt _ (by decide)
  have hz : t / 3^6 = 0 := by dsimp [t]; omega
  have ht := allRows_spec batch 6 t (hz ▸ checked)
  simp only [batch, runScan, forceWindow_eq, Bool.and_eq_true] at ht
  have h3 : 3*s < 325 := by omega
  have h12 : 12*s < 325 := by omega
  have h2 : 2*s < 325 := by omega
  have h4 : 4*s < 325 := by omega
  unfold rowWeight
  by_cases h₅ : a%9 = 5
  · have h := scan_spec _ _ _ s _ _ _ _ _ ht.1.2 hs
    simp only [stream_digit _ _ h3, stream_digit _ _ h12, zero_mul, add_zero] at h
    simp only [h₅, ite_true, add_zero]
    rw [weight_congr (u:=a/3) (v:=3*(27*t)+1+3*s) (by dsimp [t,s,period]; omega),
      weight_congr (u:=4*a/3) (v:=12*(27*t)+6+12*s) (by dsimp [t,s,period]; omega)]
    exact h
  · simp only [h₅, ite_false]
    by_cases h₂ : a%9 = 2
    · have h := scan_spec _ _ _ s _ _ _ _ _ ht.1.1 hs
      simp only [stream_digit _ _ h3, stream_digit _ _ h12, stream_digit _ _ h4] at h
      simp only [h₂, ite_true]
      rw [weight_congr (u:=a/3) (v:=3*(27*t)+3*s) (by dsimp [t,s,period]; omega),
        weight_congr (u:=4*a/3) (v:=12*(27*t)+2+12*s) (by dsimp [t,s,period]; omega)]
      apply h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ ?_)) _)
      have hmin := lift_bound (4*(27*t)+4*s) (klDividedChild a / 3)
        (by simp only [klDividedChild, h₂, ite_true]; dsimp only [s,t]; omega)
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hmin
    · have h := scan_spec _ _ _ s _ _ _ _ _ ht.2 hs
      simp only [stream_digit _ _ h3, stream_digit _ _ h12, stream_digit _ _ h2] at h
      simp only [h₂, ite_false]
      rw [weight_congr (u:=a/3) (v:=3*(27*t)+2+3*s) (by dsimp [t,s,period]; omega),
        weight_congr (u:=4*a/3) (v:=12*(27*t)+10+12*s) (by dsimp [t,s,period]; omega)]
      apply h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ ?_)) _)
      have hmin := lift_bound (2*(27*t)+1+2*s) (klDividedChild a / 3)
        (by simp only [klDividedChild, h₂, ite_false]; dsimp only [s,t]; omega)
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hmin

private theorem coefficient_bounds :
    (3120/10000 : ℝ) ≤ (1/4 : ℝ)^klHighExponent ∧
    (7853/10000 : ℝ) ≤ (3/4 : ℝ)^klHighExponent ∧
    (14057/10000 : ℝ) ≤ (3/2 : ℝ)^klHighExponent := by
  refine ⟨?_, ?_, ?_⟩ <;>
    apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0:ℝ) < 25)).1 <;>
    rw [← Real.rpow_mul (by norm_num)] <;> norm_num [klHighExponent]

/-- The exact integer witness for the lifted difference inequalities. -/
noncomputable def klHighCertificate : KLRowCertificate klHighExponent where
  weight a := rowWeight a
  cap := 65536
  pos a _ := by exact_mod_cast (show 0 < rowWeight a from (Nat.succ_pos _))
  bounded a _ := by exact_mod_cast (show rowWeight a ≤ 65536 from (Nat.succ_le_of_lt (Nat.mod_lt _ (by decide))))
  row a ha := by
    have ht := liftedRow a ha
    have hm := mul_le_mul_of_nonneg_right coefficient_bounds.1
      (show 0 ≤ (rowWeight (4*a) : ℝ) by positivity)
    by_cases h₅ : a%9 = 5
    · simp only [h₅, ite_true, add_zero] at ht ⊢
      have hh : (10000 : ℝ) * rowWeight a ≤ 3120 * rowWeight (4*a) := by exact_mod_cast ht
      linarith
    · simp only [h₅, ite_false] at ht ⊢
      by_cases h₂ : a%9 = 2
      · simp only [h₂, ite_true] at ht ⊢
        have hh : (10000 : ℝ) * rowWeight a ≤
            3120 * rowWeight (4*a) + 7853 * rowWeight (klDividedChild a) := by exact_mod_cast ht
        have hs := mul_le_mul_of_nonneg_right coefficient_bounds.2.1
          (show 0 ≤ (rowWeight (klDividedChild a) : ℝ) by positivity)
        linarith
      · simp only [h₂, ite_false] at ht ⊢
        have hh : (10000 : ℝ) * rowWeight a ≤
            3120 * rowWeight (4*a) + 14057 * rowWeight (klDividedChild a) := by exact_mod_cast ht
        have hs := mul_le_mul_of_nonneg_right coefficient_bounds.2.2
          (show 0 ≤ (rowWeight (klDividedChild a) : ℝ) by positivity)
        linarith

/-! ## Bounds for ordinary Collatz iteration -/

/-- A numerical prefactor for the root basin, obtained from the acyclic anchor five. -/
theorem krasikov_lagarias_root_explicit (X : ℕ) (hX : 1 ≤ X) :
    (1 / 1000 : ℝ) * (X : ℝ)^klHighExponent ≤ predecessorCount 1 X := by
  have hg : klHighExponent ≤ 1 := by norm_num [klHighExponent]
  have hcap : klHighCertificate.cap ≤ 50 * klHighCertificate.weight 5 := by
    change (65536 : ℝ) ≤ 50 * (rowWeight 5 : ℝ)
    exact_mod_cast (show 65536 ≤ 50 * rowWeight 5 by decide +kernel)
  have hw := klHighCertificate.pos 5 (by decide)
  by_cases h : 5 ≤ X
  · have htree := klHighCertificate.tree_lower_bound klHighExponent_pos.le (by decide : 5%3 = 2)
      klAcyclic_five h
    have hcount : ((klTree 5 (X : ℝ)).card : ℝ) ≤ predecessorCount 1 X := by
      exact_mod_cast klTree_five_le_predecessorCount (le_refl (X : ℝ))
    have hfour : (4 : ℝ)^klHighExponent ≤ 4 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hg
    have hfive : (5 : ℝ)^klHighExponent ≤ 5 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5) hg
    have hcoef := mul_le_mul hcap hfour (by positivity) (by positivity : 0 ≤ 50 * klHighCertificate.weight 5)
    have hden := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) klHighExponent
    rw [Nat.cast_ofNat, Real.div_rpow (Nat.cast_nonneg X) (by norm_num)] at htree
    rw [← mul_div_assoc] at htree
    have hpop := mul_le_mul hcoef hcount (by positivity)
      (by positivity : 0 ≤ 50 * klHighCertificate.weight 5 * 4)
    have htotal := (div_le_iff₀ hden).mp (htree.trans hpop)
    have hfinal := htotal.trans (mul_le_mul_of_nonneg_left hfive
      (by positivity : 0 ≤ 50 * klHighCertificate.weight 5 * 4 * (predecessorCount 1 X : ℝ)))
    apply (mul_le_mul_iff_right₀ hw).mp
    linarith only [hfinal]
  · have hx : (X : ℝ)^klHighExponent ≤ X := by
      simpa using Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ X by exact_mod_cast hX) hg
    have hone : 1 ≤ predecessorCount 1 X := by
      classical
      unfold predecessorCount countingFn
      exact Finset.card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by decide, hX⟩, 0, rfl⟩⟩
    have hx' : (X : ℝ) < 5 := by exact_mod_cast Nat.lt_of_not_ge h
    linarith [show (1 : ℝ) ≤ predecessorCount 1 X by exact_mod_cast hone]

open scoped Classical in
/-- Every positive target prime to three has the certified growth exponent at
every cutoff at least as large as the target. -/
theorem krasikov_lagarias_any_target (a : ℕ) (ha : a % 3 ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, a ≤ X →
      c * (X : ℝ)^klHighExponent ≤
        (((Icc 1 X).filter (fun n => ∃ k, Collatz.iter k n = a)).card : ℝ) := by
  simpa only [← predecessorCount_eq_card_Icc] using
    klHighCertificate.predecessor_lower_bound klHighExponent_pos.le ha

open scoped Classical in
/-- Unconditional backward growth for the ordinary orbit of one, at every positive cutoff. -/
theorem krasikov_lagarias_high_exponent :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X →
      c * (X : ℝ)^klHighExponent ≤
        (((Icc 1 X).filter (fun n => ∃ k, Collatz.iter k n = 1)).card : ℝ) :=
  ⟨1/1000, by norm_num, fun X hX => by
    simpa only [← predecessorCount_eq_card_Icc] using krasikov_lagarias_root_explicit X hX⟩

end Collatz.Theory

-- Dependency audit
#print axioms Collatz.Theory.RetardedSystem.induction
#print axioms Collatz.Theory.RetardedSystem.rational_row_certificate
#print axioms Collatz.Theory.RetardedSystem.affine_floor_power
#print axioms Collatz.Theory.RetardedSystem.eventual_affine_floor_power
#print axioms Collatz.Theory.klDividedChild_spec
#print axioms Collatz.Theory.klTree_card_lt_parent
#print axioms Collatz.Theory.KLRowCertificate.tree_lower_bound
#print axioms Collatz.Theory.klTree_le_predecessorCount
#print axioms Collatz.Theory.exists_acyclic_kl_anchor
#print axioms Collatz.Theory.predecessorCount_eq_card_Icc
#print axioms Collatz.Theory.KLRowCertificate.predecessor_lower_bound
#print axioms Collatz.Theory.klHighExponent_pos
#print axioms Collatz.Theory.klHighCertificate
#print axioms Collatz.Theory.krasikov_lagarias_root_explicit
#print axioms Collatz.Theory.krasikov_lagarias_any_target
#print axioms Collatz.Theory.krasikov_lagarias_high_exponent
