import Collatz.Wave6.StatefulRewritingAndTiles
import Mathlib.FieldTheory.Finite.Basic

/-! # Return ranks, block congruences and linked tile certificates -/

namespace Collatz.Wave7.Adaptive

open Collatz.Wave1.AdelicSpectral (T)
open Collatz.Wave2.Rewriting Collatz.Wave2.Rewriting.Digit
open Collatz.Wave4.RewritingAndTiles.Matrices Collatz.Wave4.RewritingAndTiles.Control
open Collatz.Wave5.RedTeam.Rewriting
open Collatz.Wave6.ConeGuard Collatz.Wave6.PrefixGuard

/-- The first visit strictly before the supplied fuel, if observed. -/
def first? : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | k+1, n => if n = 1 then some 0 else (first? k (T n)).map Nat.succ

/-- Grant one extra shortcut for each binary place above the units place. -/
def timed (h n : ℕ) := first? (h+n.log2) n

private theorem persist {k l n t : ℕ} (le : k ≤ l) (hit : first? k n = some t) :
    first? l n = some t := by
  induction k generalizing l n t with
  | zero => simp [first?] at hit
  | succ k ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
    by_cases hn : n = 1
    · simpa only [first?, ite_eq_left hn] using hit
    · simp only [first?, ite_eq_right hn] at hit ⊢
      cases ht : first? k (T n) with
      | none => simp [ht] at hit
      | some s => rwa [ih (by omega : k ≤ j) ht, ← ht]

private theorem timed_next {h n t : ℕ} (hn : 1 < n) (hit : timed h n = some t) :
    ∃ s, timed h (T n) = some s ∧ t = s+1 := by
  have bound : n ≤ 2*T n := by unfold T; split <;> omega
  have hp : T n ≠ 0 := by omega
  have hl : n.log2 ≤ (2*T n).log2 :=
    (Nat.le_log2 (Nat.mul_ne_zero (by decide) hp)).mpr ((Nat.log2_self_le (by omega)).trans bound)
  rw [Nat.log2_two_mul hp] at hl
  unfold timed at hit ⊢
  cases he : h+n.log2 with
  | zero => simp [he, first?] at hit
  | succ k =>
    rw [he, first?, ite_eq_right (by omega)] at hit
    cases ht : first? k (T n) with
    | none => simp [ht] at hit
    | some s =>
      exact ⟨s, persist (by omega) ht, by simpa [ht, eq_comm] using hit⟩

/-- In lexicographic order exact remaining time dominates the unbounded conversion weight. -/
def rank (h : ℕ) (w : Word) : WithTop (ℕ ×ₗ ℕ) :=
  match timed h (value w) with
  | none => ⊤
  | some t => ↑(toLex (t, conversionWeight w))

theorem strict_at_hit {h t : ℕ} {u v : Word} (hit : timed h (value u) = some t)
    (edge : Rewrite u v) : rank h v < rank h u := by
  rcases rewrite_sound edge with ⟨he, hw⟩ | ⟨hn, he⟩
  · simp only [rank, he, hit, WithTop.coe_lt_coe, Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨trivial, hw⟩
  · obtain ⟨s,hs,rfl⟩ := timed_next hn hit
    simp only [rank, he, hs, hit, WithTop.coe_lt_coe, Prod.Lex.toLex_lt_toLex]
    exact Or.inl (Nat.lt_succ_self s)

theorem rank_weak (h : ℕ) {u v : Word} (edge : Rewrite u v) : rank h v ≤ rank h u := by
  cases ht : timed h (value u) with
  | none => simp [rank, ht]
  | some t => exact (strict_at_hit ht edge).le

theorem return_drop {h t : ℕ} {u w v : Word} (hit : timed h (value u) = some t)
    (mark : TaggedStep 8 u w) (path : Relation.ReflTransGen Rewrite w v) :
    rank h v < rank h u := by
  induction path with
  | refl => exact strict_at_hit hit (rewrite_iff_tagged.mpr ⟨8, mark⟩)
  | tail _ e ih => exact lt_of_le_of_lt (rank_weak h e) ih

/-- Extending in the even direction preserves capture status and adds its exact cost. -/
theorem timed_dyadic (h a n : ℕ) (hn : 0 < n) :
    timed h (2^a*n) = (timed h n).map (· + a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hp : 0 < 2^a*n := by positivity
    rw [pow_succ, show 2^a*2*n = 2*(2^a*n) by ring]
    have double (m : ℕ) (hm : 0 < m) : timed h (2*m) = (timed h m).map Nat.succ := by
      simp [timed, Nat.log2_two_mul hm.ne', ← Nat.add_assoc, first?, show 2*m ≠ 1 by omega, T]
    rw [double _ hp, ih]
    cases timed h n <;> rfl

/-- All old permissions together with L0 at every captured arithmetic source. -/
def Extended (h : ℕ) (u v : Word) : Prop :=
  Combined u v ∨ (TaggedStep 8 u v ∧ (timed h (value u)).isSome)

private theorem combined_rewrite {u v : Word} (e : Combined u v) : Rewrite u v := by
  rcases e with (⟨j,hs,_⟩ | ⟨hs,_⟩) | hp
  · exact rewrite_iff_tagged.mpr ⟨_,hs⟩
  · exact rewrite_iff_tagged.mpr ⟨_,hs⟩
  · exact rewrite_iff_tagged.mpr ⟨_,marked_prefix_tag hp⟩

theorem extended_terminates (h : ℕ) : WellFounded (fun v u => Extended h u v) := by
  suffices go : ∀ r : WithTop (ℕ ×ₗ ℕ), ∀ u, rank h u = r →
      Acc (fun v u => Extended h u v) u from ⟨fun u => go _ u rfl⟩
  intro r
  have wf : WellFounded ((· < ·) : WithTop (ℕ ×ₗ ℕ) → _ → Prop) := wellFounded_lt
  induction r using wf.induction with
  | h r lower =>
    intro u
    induction u using combined_terminates.induction with
    | h u old =>
      intro hr
      constructor
      rintro v (e | ⟨mark,hit⟩)
      · rcases (rank_weak h (combined_rewrite e)).lt_or_eq with lt | eqn
        · exact lower _ (lt.trans_eq hr) v rfl
        · exact old v e (eqn.trans hr)
      · obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp hit
        exact lower _ ((strict_at_hit ht (rewrite_iff_tagged.mpr ⟨_, mark⟩)).trans_eq hr) v rfl

theorem seven_firing {a : ℕ} {u v : Word} (hu : value u = 2^a*7) (mark : TaggedStep 8 u v) :
    timed 80 (value u) = some (11+a) ∧ Extended 80 u v ∧ rank 80 v < rank 80 u := by
  have hit : timed 80 (value u) = some (11+a) := by
    rw [hu, timed_dyadic 80 a 7 (by decide), show timed 80 7 = some 11 by decide]
    rfl
  exact ⟨hit, Or.inr ⟨mark, by simp [hit]⟩,
    strict_at_hit hit (rewrite_iff_tagged.mpr ⟨_, mark⟩)⟩

private def b107 : Word := [bin 1,bin 1,bin 0,bin 1,bin 0,bin 1]
private def lowThree (k : ℕ) : Word := bin 1 :: bin 1 :: List.replicate k (bin 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem rank_controls :
    value b107 = 107 ∧ value (lowThree 7) = 515 ∧ value (lowThree 9) = 2051 ∧
    rank 80 word890 < rank 80 word27 ∧ rank 80 b107 < rank 80 word27 ∧
    rank 80 (lowThree 9) < rank 80 (lowThree 7) ∧
    ((loop17.filter (fun c => ruleIndex c == 1)).map
      (fun c => decide (rank 80 (source c) < rank 80 (target 1 c)))) =
        [true,false,true,false,false,true,false] := by decide +kernel

private theorem leading_change {k u v} (c : TaggedConvert k u v) :
    u ≠ [] ∧ v ≠ [] ∧ (u.getLast? = some (ter 0) → v.getLast? = some (bin 1) → k = 8) := by
  induction c with
  | swap i j w =>
    refine ⟨List.cons_ne_nil _ _,List.cons_ne_nil _ _,?_⟩
    cases w <;> simp_all
  | leading j => fin_cases j <;> decide
  | outer d _ ih =>
    exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _,
      by simpa only [List.getLast?_cons_of_ne_nil ih.1, List.getLast?_cons_of_ne_nil ih.2.1]
        using ih.2.2⟩

private theorem only_eight {k u v} (s : TaggedStep k u v)
    (hu : u.getLast? = some (ter 0)) (hv : v.getLast? = some (bin 1)) : k = 8 := by
  cases s with
  | even => cases v <;> simp_all
  | odd w => cases w <;> simp_all
  | convert c => exact (leading_change c).2.2 hu hv

private theorem outside_cone (m a : ℕ) (hm : m%4 = 3) : ¬InCone (2^a*m) := by
  induction a with
  | zero =>
    rintro ⟨b,j,z,he,_,hc⟩
    simp only [pow_zero, one_mul] at he
    cases b with
    | zero =>
      simp only [pow_zero, one_mul] at he
      subst z
      cases j with
      | zero => simp at hc
      | succ j => rw [pow_succ] at hc; omega
    | succ b => rw [pow_succ, show 2^b*2*z = 2*(2^b*z) by ring] at he; omega
  | succ a ih =>
    rintro ⟨b,j,z,he,hz,hc⟩
    rw [pow_succ, show 2^a*2*m = 2*(2^a*m) by ring] at he
    cases b with
    | zero => simp only [pow_zero,one_mul] at he; omega
    | succ b =>
      rw [pow_succ, show 2^b*2*z = 2*(2^b*z) by ring] at he
      exact ih ⟨b,j,z,by omega,hz,hc⟩

/-- Low-order zero bits follow the printed leading pair `0t` and a fixed mixed suffix. -/
private def ray (a : ℕ) (s : Word) (leadDigit : Digit) : Word :=
  List.replicate a (bin 0) ++ (s ++ [bin 1,leadDigit])

private theorem ray_value (a : ℕ) (s : Word) (d : Digit) :
    value (ray a s d) = 2^a*value (s ++ [bin 1,d]) := by
  induction a with
  | zero => simp [ray]
  | succ a ih =>
    simpa [ray, List.replicate_succ, value, pow_succ, Nat.mul_left_comm, Nat.mul_assoc,
      Nat.mul_comm] using ih

private theorem ray_tag (a : ℕ) (s : Word) : TaggedStep 8 (ray a s (ter 0)) (ray a s (bin 1)) := by
  have tag (p : Word) : TaggedConvert 8 (p++[ter 0]) (p++[bin 1]) := by
    induction p with
    | nil => exact .leading 0
    | cons d p ih => exact .outer d ih
  exact .convert (by simpa [ray,List.append_assoc] using tag (List.replicate a (bin 0)++s++[bin 1]))

private theorem ray_outside (a : ℕ) (s : Word) (hm : value (s++[bin 1,ter 0])%4 = 3)
    (h3 : value (s++[bin 1,ter 0])%3 ≠ 0) : ¬Combined (ray a s (ter 0)) (ray a s (bin 1)) := by
  have unit (k : ℕ) : (2^k*value (s++[bin 1,ter 0]))%3 ≠ 0 := by
    induction k with
    | zero => simpa using h3
    | succ k ih =>
      rw [pow_succ, show 2^k*2*value (s++[bin 1,ter 0]) = 2*(2^k*value (s++[bin 1,ter 0])) by ring]
      omega
  rintro ((⟨k,st,hk|hd⟩ | ⟨_,hc⟩) | ⟨p,he,_⟩)
  · exact hk (only_eight st (by simp [ray]) (by simp [ray]))
  · rw [ray_value] at hd; exact unit a hd
  · rw [ray_value] at hc; exact outside_cone _ a hm hc
  · have := congrArg List.reverse he
    simp [ray,List.reverse_append] at this

/-- Every dyadic multiple of seven has an actual firing newly enabled by the guard. -/
theorem strict_extension (a : ℕ) : (∀ u v, Combined u v → Extended 80 u v) ∧
    ∃ u v, value u = 2^a*7 ∧ TaggedStep 8 u v ∧ Extended 80 u v ∧ ¬Combined u v := by
  let u := ray a [] (ter 0)
  let v := ray a [] (bin 1)
  have hu : value u = 2^a*7 := ray_value a [] _
  exact ⟨fun _ _ e => Or.inl e, u,v,hu,ray_tag a [],(seven_firing hu (ray_tag a [])).2.1,
    ray_outside a [] (by decide) (by decide)⟩

/-- Printed `0t f^a → tt f^a` drops precisely two units of conversion weight. -/
theorem seven_spelling_ranks (a : ℕ) :
    let u := List.replicate a (bin 0) ++ [bin 1,ter 0]
    let v := List.replicate a (bin 0) ++ [bin 1,bin 1]
    rank 80 u = ↑(toLex (11+a,4+a)) ∧ rank 80 v = ↑(toLex (11+a,2+a)) := by
  have weight (w : Word) (k : ℕ) :
      conversionWeight (List.replicate k (bin 0) ++ w) = conversionWeight w + k := by
    induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ,conversionWeight,ih,Nat.add_assoc]
  have hit := (seven_firing (ray_value a [] (ter 0)) (ray_tag a [])).1
  have ev : value (ray a [] (bin 1)) = value (ray a [] (ter 0)) := by rw [ray_value,ray_value]; rfl
  change rank 80 (ray a [] (ter 0)) = _ ∧ rank 80 (ray a [] (bin 1)) = _
  simp only [rank,ev,hit]
  simp [ray,weight,conversionWeight]

set_option maxRecDepth 4096 in
/-- This vertical family still ties at allowance 80 and lies outside every permission. -/
theorem residual_487 (a : ℕ) : ∃ u v, value u = 2^a*487 ∧ TaggedStep 8 u v ∧
    ¬Extended 80 u v ∧ rank 80 u = ⊤ ∧ rank 80 v = ⊤ ∧ timed 83 (value u) = some (90+a) := by
  let s : Word := [bin 1,bin 1,bin 1,bin 0,bin 0,bin 1]
  let u := ray a s (ter 0)
  let v := ray a s (bin 1)
  have hu : value u = 2^a*487 := ray_value a s _
  have hv : value v = 2^a*487 := ray_value a s _
  have miss : timed 80 (2^a*487) = none := by
    rw [timed_dyadic 80 a 487 (by decide), show timed 80 487 = none by decide]
    rfl
  refine ⟨u,v,hu,ray_tag a s,?_,by simp [rank,hu,miss],by simp [rank,hv,miss],?_⟩
  · rintro (old | ⟨_,hit⟩)
    · exact ray_outside a s (by decide) (by decide) old
    · simp [hu,miss] at hit
  · rw [hu,timed_dyadic 83 a 487 (by decide),show timed 83 487 = some 90 by decide]
    rfl

end Collatz.Wave7.Adaptive

/-! ## One-sided block congruences and periodic realizations -/

namespace Collatz.Wave7.BlockSpread

open Collatz.Wave5.TileHeight
open Collatz.Wave6.TileSpacing

/-- Among the first `t+1` keys, a one-sided congruence spending at most
`D` additive units and using a positive denominator at most `Q`. -/
def EarlyCertificate (K : ℕ → ℕ) (t P Q D : ℕ) : Prop :=
  ∃ a b q d : ℕ, a < b ∧ b ≤ t ∧ 0 < q ∧ q ≤ Q ∧ d ≤ D ∧
    Nat.ModEq P (q*K b+d) (q*K a)

private theorem necessary_budget {K : ℕ → ℕ} {t P Q D : ℕ}
    (inc : ∀ a b, a < b → b ≤ t → K a < K b) :
    EarlyCertificate K t P Q D → P ≤ Q*(K t-K 0)+D := by
    rintro ⟨a,b,q,d,ab,bt,hq,qq,dd,near⟩
    have strict := inc a b ab bt
    have lo : K 0 ≤ K a := by
      by_cases h : a = 0
      · simp [h]
      · exact (inc 0 a (by omega) (by omega)).le
    have hi : K b ≤ K t := by
      rcases lt_or_eq_of_le bt with h|rfl
      · exact (inc b t h le_rfl).le
      · rfl
    have sub : K b-K a ≤ K t-K 0 := by omega
    have e : q*K b = q*K a + q*(K b-K a) := by
      rw [← Nat.mul_add]; congr 1; omega
    have dv := near.symm.dvd'
    rw [show q*K b+d-q*K a = q*(K b-K a)+d by omega] at dv
    have lower := Nat.le_of_dvd (Nat.add_pos_left
      (Nat.mul_pos hq (Nat.sub_pos_of_lt strict)) d) dv
    have larger := Nat.mul_le_mul qq sub
    omega

/-- For arbitrary error budgets, until the first multiple wraps, the extremal
pair is the two endpoints and the optimal denominator is the entire budget. -/
theorem first_period_iff {K : ℕ → ℕ} {t P Q D : ℕ} (ht : 0 < t) (hq : 0 < Q)
    (inc : ∀ a b, a < b → b ≤ t → K a < K b) (room : Q*(K t-K 0) ≤ P) :
    EarlyCertificate K t P Q D ↔ P ≤ Q*(K t-K 0)+D := by
  refine ⟨necessary_budget inc,fun h => ?_⟩
  let δ := K t-K 0
  let d := P-Q*δ
  have hsum : Q*δ+d = P := by dsimp [δ,d] at *; omega
  have dd : d ≤ D := by dsimp [d,δ]; omega
  have up := inc 0 t ht le_rfl
  have he : K t = K 0+δ := by dsimp [δ]; omega
  refine ⟨0,t,Q,d,ht,le_rfl,hq,le_rfl,dd,?_⟩
  rw [he,Nat.mul_add,Nat.add_assoc,hsum]
  simp [Nat.ModEq]

/-- Exact one-sided half-period threshold on an increasing list. The endpoint
pair attains the least denominator, even when intermediate pairs are available. -/
theorem half_period_iff {K : ℕ → ℕ} {t H Q : ℕ} (ht : 0 < t)
    (inc : ∀ a b, a < b → b ≤ t → K a < K b) (cap : K t < 2*H) :
    EarlyCertificate K t (2*H) Q H ↔ H ≤ Q*(K t-K 0) := by
  let Δ := K t-K 0
  have up := inc 0 t ht le_rfl
  have pos : 0 < Δ := Nat.sub_pos_of_lt up
  have narrow : Δ < 2*H := (Nat.sub_le _ _).trans_lt cap
  change _ ↔ H ≤ Q*Δ
  constructor
  · intro cert
    have h : 2*H ≤ Q*Δ+H := necessary_budget inc cert
    omega
  · intro threshold
    have hp : 0 < H := by omega
    let m := (H-1)/Δ
    have rem := Nat.mod_add_div (H-1) Δ
    have small := Nat.mod_lt (H-1) pos
    change _ + Δ*m = _ at rem
    have prev : m*Δ < H := by rw [Nat.mul_comm]; omega
    have enough : H ≤ (m+1)*Δ := by rw [Nat.add_mul, one_mul, Nat.mul_comm m]; omega
    have within : m+1 ≤ Q := by
      by_contra! h
      have := Nat.mul_le_mul_right Δ (show Q ≤ m by omega)
      omega
    have size : (m+1)*Δ ≤ 2*H := by
      by_cases h : m = 0
      · simpa [h] using narrow.le
      · have le : Δ ≤ m*Δ := by
          simpa using Nat.mul_le_mul_right Δ (Nat.pos_of_ne_zero h)
        rw [Nat.add_mul, one_mul]
        omega
    let d := 2*H-(m+1)*Δ
    have sum : (m+1)*Δ+d = 2*H := by dsimp [d]; omega
    refine ⟨0,t,m+1,d,ht,le_rfl,Nat.succ_pos _,within,by omega,?_⟩
    have key : K t = K 0+Δ := by dsimp [Δ]; omega
    rw [key, Nat.mul_add, Nat.add_assoc, sum]
    simp [Nat.ModEq]

/-- On every increasing prefix of actual block keys the spread criterion is
equivalent to an early certificate, and its attainment gives an integer floor. -/
theorem increasing_prefix_bound {x c : ℕ → ℕ} {J t k H Q : ℕ} (s : Segment x c J)
    (ht : 0 < t) (stop : t+k ≤ J) (period : base^k = 2*H)
    (inc : ∀ a b, a < b → b ≤ t →
      blockKey k (blockOffset c a k) < blockKey k (blockOffset c b k))
    (spread : H ≤ Q*(blockKey k (blockOffset c t k)-blockKey k (blockOffset c 0 k))) :
    ∃ a b q d : ℕ, a < b ∧ b ≤ t ∧ 0 < q ∧ q ≤ Q ∧ d ≤ H ∧
      Nat.ModEq (base^k) (q*blockKey k (blockOffset c b k)+d)
        (q*blockKey k (blockOffset c a k)) ∧
      base^k*base^b ≤ q*gain^b*(x 0+59)+d*base^b := by
  have cap : blockKey k (blockOffset c t k) < 2*H := by
    rw [block_key_at s t k stop, ← period]
    exact Nat.mod_lt _ (by positivity)
  obtain ⟨a,b,q,d,ab,bt,hq,qq,dd,near⟩ := (half_period_iff ht inc cap).mpr spread
  rw [← period] at near
  exact ⟨a,b,q,d,ab,bt,hq,qq,dd,near,
    (inhomogeneous_block_height s ab (by omega) hq near).2.2⟩

/-- The worst-case deadline from strict order alone. The sequence `K i = i`
attains the exact threshold `H ≤ Q*t` while its keys fit in the period. -/
theorem order_only_deadline {K : ℕ → ℕ} {t H Q : ℕ} (ht : 0 < t)
    (inc : ∀ a b, a < b → b ≤ t → K a < K b) (cap : K t < 2*H) :
    (H ≤ Q*t → EarlyCertificate K t (2*H) Q H) ∧
    (EarlyCertificate id t (2*H) Q H ↔ H ≤ Q*t) := by
  have span (b : ℕ) (hb : b ≤ t) : K 0+b ≤ K b := by
    induction b with
    | zero => simp
    | succ b ih =>
      have prev := ih (by omega)
      have next := inc b (b+1) (by omega) hb
      omega
  have last := span t le_rfl
  refine ⟨fun budget => (half_period_iff ht inc cap).mpr
    (budget.trans (Nat.mul_le_mul_left Q (by omega))), ?_⟩
  simpa using half_period_iff (K := id) (Q := Q) ht (fun _ _ ab _ => ab)
    (show id t < 2*H by change t < 2*H; omega)

private theorem equal_parity_offsets {u v k : ℕ}
    (same : ∀ i < k, Collatz.Wave1.AdelicSpectral.bit i u = Collatz.Wave1.AdelicSpectral.bit i v) :
    Collatz.Wave1.AdelicSpectral.offset k u = Collatz.Wave1.AdelicSpectral.offset k v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have head := same k (by omega)
    simp only [Collatz.Wave1.AdelicSpectral.bit,decide_eq_decide] at head
    simp only [Collatz.Wave1.AdelicSpectral.offset,ih (fun i hi => same i (by omega))]
    split <;> split <;> first | rfl | omega

/-- Pigeonhole for the actual unrestricted grammar: by position
`tileAlphabet.card^k` there is a zero-error denominator-one certificate.
This rules out an increasing prefix that long and gives its exact height cost. -/
theorem alphabet_deadline {n J k : ℕ} (hn : 0 < n) (h : Survives n J)
    (room : tileAlphabet.card^k + k ≤ J) :
    ∃ a b : ℕ, a < b ∧ b ≤ tileAlphabet.card^k ∧
      Collatz.Wave6.Eight.sourceKey n a k = Collatz.Wave6.Eight.sourceKey n b k ∧
      base^b*base^k < gain^b*(n+59) := by
  classical
  let p := tileAlphabet.card^k
  let word (i : ℕ) (j : Fin 27) := Collatz.Wave1.AdelicSpectral.bit j.val (tileSource n i)
  have spell (i : ℕ) : List.ofFn (word i) = sourceWord (tileSource n i) := by
    apply List.ext_getElem (by simp [sourceWord])
    intro j h₁ h₂
    simp only [List.getElem_ofFn,word,sourceWord,List.getElem_map,List.getElem_range]
  let f (a : Fin (p+1)) (i : Fin k) : ↥tileAlphabet :=
    ⟨word (a.val+i.val),Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [spell]
      apply h.1
      have bound : p+k ≤ J := room
      have := a.isLt
      have := i.isLt
      omega⟩⟩
  obtain ⟨a,b,ne,eqn⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [p])
  have run (s t : Fin (p+1)) (st : s.val < t.val) (eqn : f s = f t) :
      Collatz.Wave6.Eight.sourceKey n s.val k = Collatz.Wave6.Eight.sourceKey n t.val k ∧
      base^t.val*base^k < gain^t.val*(n+59) := by
    let seg := survivor_segment hn h
    have bt : t.val+k ≤ J := by have := t.isLt; change p+k ≤ J at room; omega
    have same (i : ℕ) (hi : i < k) :
        Collatz.Wave1.AdelicSpectral.offset 27 (tileSource n (s.val+i)) =
        Collatz.Wave1.AdelicSpectral.offset 27 (tileSource n (t.val+i)) := by
      apply equal_parity_offsets
      intro j hj
      exact congrFun (congrArg Subtype.val (congrFun eqn ⟨i,hi⟩)) ⟨j,hj⟩
    refine ⟨?_,repeated_block_height seg st bt same⟩
    unfold Collatz.Wave6.Eight.sourceKey
    rw [block_key_at seg _ _ (by omega),block_key_at seg _ _ bt]
    exact equal_block_modulus seg (by omega) bt same
  rcases lt_or_gt_of_ne (show a.val ≠ b.val from fun eq => ne (Fin.ext eq)) with lt|gt
  · exact ⟨a,b,lt,Nat.le_of_lt_succ b.isLt,run a b lt eqn⟩
  · exact ⟨b,a,gt,Nat.le_of_lt_succ a.isLt,run b a gt eqn.symm⟩

set_option maxRecDepth 12000 in
/-- The verified minimum eight-tile witness has only two complete seven-block
keys. Even a half-period allowance needs a 59-bit denominator for these keys. -/
theorem eight_seven_block_threshold (Q : ℕ) :
    EarlyCertificate (fun i => Collatz.Wave6.Eight.sourceKey Collatz.Wave6.Eight.seed i 7)
      1 (base^7) Q (2^188) ↔ 427921445957404409 ≤ Q := by
  let n := Collatz.Wave6.Eight.seed
  let K := fun i => Collatz.Wave6.Eight.sourceKey n i 7
  have seg := survivor_segment (by decide : 0 < n) Collatz.Wave6.Eight.eight_tile_witness.2.2.1
  have k0 : K 0 = 485977965229965824089369059987345297272 := by
    change blockKey _ _ = _
    rw [block_key_at seg 0 7 (by decide)]
    decide
  have k1 : K 1 = 1402779079471665300592715598059949643064 := by
    change blockKey _ _ = _
    rw [block_key_at seg 1 7 (by decide)]
    decide
  have mono : ∀ a b, a < b → b ≤ 1 → K a < K b := by
    intro a b ab bt
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 1 := by omega
    rw [k0,k1]; decide
  change EarlyCertificate K 1 (base^7) Q (2^188) ↔ _
  rw [show base^7 = 2*2^188 by decide, half_period_iff (by decide : 0 < 1)
    mono (by rw [k1]; decide),k0,k1]
  omega

private theorem survives_prefix {n a b : ℕ} (ab : a ≤ b) (h : Survives n b) :
    Survives n a := by
  obtain ⟨g,d,m,α,w⟩ := h
  exact ⟨fun i hi => g i (hi.trans_le ab), fun i hi => d i (hi.trans_le ab),
    fun i hi => m i (hi.trans_le ab), α, fun i hi => w i (hi.trans ab)⟩

private theorem floor_exists (J : ℕ) : ∃ n : ℕ, n = J ∨ (0 < n ∧ Survives n J) :=
  ⟨J,Or.inl rfl⟩

/-- The least positive survivor, capped at the depth to cover empty populations. -/
noncomputable def heightFloor (J : ℕ) : ℕ := by
  classical
  exact Nat.find (floor_exists J)

theorem survivor_height_floor {n J : ℕ} (hn : 0 < n) (h : Survives n J) :
    heightFloor J ≤ n := by
  classical
  exact Nat.find_min' (floor_exists J) (Or.inr ⟨hn,h⟩)

theorem height_floor_mono : Monotone heightFloor := by
  classical
  intro a b ab
  rcases Nat.find_spec (floor_exists b) with eqn|⟨hp,hs⟩
  · change heightFloor a ≤ Nat.find (floor_exists b)
    rw [eqn]
    exact (Nat.find_min' (floor_exists a) (Or.inl rfl)).trans ab
  · exact survivor_height_floor hp (survives_prefix ab hs)

/-- Even qualitative divergence of a uniform height floor is equivalent to
eventual failure for *every* fixed positive seed of the original predicate. -/
theorem growing_floor_iff_exit :
    (∀ H : ℕ, ∃ j : ℕ, ∀ J ≥ j, H < heightFloor J) ↔
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, ¬ Survives n j := by
  classical
  constructor
  · intro grow n hn
    obtain ⟨j,hj⟩ := grow n
    exact ⟨j,fun h => (hj j le_rfl).not_ge (survivor_height_floor hn h)⟩
  · intro exits H
    have bounded (L : ℕ) : ∃ j, ∀ n ≤ L, 0 < n → ¬ Survives n j := by
      induction L with
      | zero => exact ⟨0,fun n hn hp => by omega⟩
      | succ L ih =>
        obtain ⟨a,ha⟩ := ih
        obtain ⟨b,hb⟩ := exits (L+1) (Nat.succ_pos _)
        refine ⟨max a b,fun n hn hp hs => ?_⟩
        rcases Nat.le_or_eq_of_le_succ hn with le|rfl
        · exact ha n le hp (survives_prefix (le_max_left ..) hs)
        · exact hb (survives_prefix (le_max_right ..) hs)
    obtain ⟨j,hj⟩ := bounded H
    refine ⟨max j (H+1),fun J hJ => ?_⟩
    have sj : j ≤ J := (le_max_left ..).trans hJ
    have hjH : H+1 ≤ J := (le_max_right ..).trans hJ
    rcases Nat.find_spec (floor_exists J) with eqn|⟨hp,hs⟩
    · change H < Nat.find (floor_exists J)
      omega
    · exact lt_of_not_ge fun le => hj _ le hp (survives_prefix sj hs)

/-- Integer centers for a relaxation that retains the affine and sharp-window
data but lets a source choose its offset anywhere between the sharp extrema. -/
def relaxedCenter : ℕ → ℕ
  | 0 => 40
  | i+1 => 64*(gain*relaxedCenter i / (64*base))+104

def relaxedOffset (i : ℕ) : ℕ := 104*base - (gain*relaxedCenter i)%(64*base)

private theorem relaxed_data (i : ℕ) :
    base*relaxedCenter (i+1) = gain*relaxedCenter i+relaxedOffset i ∧
    4147566280 ≤ relaxedOffset i ∧ relaxedOffset i ≤ 14836183480 := by
  have eu := Nat.mod_add_div (gain*relaxedCenter i) (64*base)
  have er := Nat.mod_lt (gain*relaxedCenter i) (by decide : 0 < 64*base)
  simp only [relaxedCenter,relaxedOffset,base,gain] at eu er ⊢
  omega

private theorem relaxed_segment (J : ℕ) : Segment relaxedCenter relaxedOffset J := by
  have env (i : ℕ) : base^i*(relaxedCenter i+59) ≤ gain^i*(relaxedCenter 0+59) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have he := (relaxed_data i).1
      have hi := (relaxed_data i).2.2
      have step : base*(relaxedCenter (i+1)+59) ≤ gain*(relaxedCenter i+59) := by
        change 134217728*relaxedCenter (i+1) = 387420489*relaxedCenter i+_ at he
        change 134217728*(_+59) ≤ 387420489*(_+59)
        omega
      calc
        base^(i+1)*(relaxedCenter (i+1)+59) = base^i*(base*(relaxedCenter (i+1)+59)) := by ring
        _ ≤ base^i*(gain*(relaxedCenter i+59)) := Nat.mul_le_mul_left _ step
        _ = gain*(base^i*(relaxedCenter i+59)) := by ring
        _ ≤ gain*(gain^i*(relaxedCenter 0+59)) := Nat.mul_le_mul_left _ ih
        _ = gain^(i+1)*(relaxedCenter 0+59) := by ring
  exact ⟨fun i _ => (relaxed_data i).1,fun i _ =>
    (Nat.mul_le_mul_left (base^i) (Nat.le_add_right (relaxedCenter i) 59)).trans (env i),by decide⟩

open Collatz.Wave4.RewritingAndTiles.Tiles (window rate prefix_window_iff window_geometry)

/-- Concrete countermodel to growth from the numerical relaxation alone.
Every finite prefix passes the offset, affine, five-trit and common sharp-window
tests. The starting center already fails the actual parity grammar. -/
theorem relaxed_windows (J : ℕ) :
    relaxedCenter 0 = 40 ∧ alphabetWord (sourceWord (relaxedCenter 0)) = false ∧
    Segment relaxedCenter relaxedOffset J ∧
    (∀ i, relaxedCenter i % 64 = 40 ∧ 4147566280 ≤ relaxedOffset i ∧
      relaxedOffset i ≤ 14836183480 ∧ Nat.ModEq 243 (base*relaxedCenter (i+1)) (relaxedOffset i)) ∧
    ∃ α, ∀ i ≤ J, α ∈ window sharpLo sharpHi i (relaxedCenter i) := by
  refine ⟨rfl,by decide,relaxed_segment J,fun i => ?_,?_⟩
  · refine ⟨?_,(relaxed_data i).2.1,(relaxed_data i).2.2,?_⟩
    · cases i with
      | zero => decide
      | succ i => rw [relaxedCenter]; omega
    · rw [(relaxed_data i).1]
      have hz : Nat.ModEq 243 (gain*relaxedCenter i) 0 :=
        (dvd_mul_of_dvd_left (by decide : 243 ∣ gain) _).modEq_zero_nat
      simpa using hz.add_right (relaxedOffset i)
  · have lo (i : ℕ) : 253202761*sharpLo ≤ relaxedOffset i := by
      rw [show 253202761*sharpLo = 4147566280 by norm_num [sharpLo]]
      exact_mod_cast (relaxed_data i).2.1
    have hi (i : ℕ) : (relaxedOffset i : ℝ) ≤ 253202761*sharpHi := by
      rw [show 253202761*sharpHi = 14836183480 by norm_num [sharpHi]]
      exact_mod_cast (relaxed_data i).2.2
    refine ⟨((relaxedCenter J : ℝ)+sharpLo)/rate^J,
      (prefix_window_iff _ relaxedOffset J (fun i _ => (relaxed_data i).1)
        (fun i _ => lo i) (fun i _ => hi i)).mpr ?_⟩
    rw [(window_geometry sharpLo sharpHi J _).1]
    exact ⟨le_rfl,div_le_div_of_nonneg_right (add_le_add_right (by norm_num [sharpLo,sharpHi]) _)
      (by positivity [show 0 < rate by norm_num [rate]])⟩

/-- At depth `2t+1` the relaxed orbit from 40 has increasing keys at *all*
positions of its length-`t+1` block window. -/
theorem relaxed_increasing_keys (t : ℕ) :
    ∀ a b, a < b → b ≤ t → blockKey (t+1) (blockOffset relaxedOffset a (t+1)) <
      blockKey (t+1) (blockOffset relaxedOffset b (t+1)) := by
  have strong (i : ℕ) : 40 ≤ relaxedCenter i := by cases i <;> simp [relaxedCenter]
  have growth (i : ℕ) : relaxedCenter i < relaxedCenter (i+1) ∧
      relaxedCenter (i+1) ≤ base*relaxedCenter i := by
    have he := (relaxed_data i).1
    have hu := (relaxed_data i).2.2
    have lb := strong i
    change 134217728*relaxedCenter (i+1) = 387420489*relaxedCenter i+_ at he
    change _ ∧ _ ≤ 134217728*_
    omega
  have mono : StrictMono relaxedCenter := strictMono_nat_of_lt_succ (fun i => (growth i).1)
  have size (i : ℕ) : relaxedCenter i < base^(i+1) := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [pow_succ base (i+1),Nat.mul_comm]
      exact (growth i).2.trans_lt (Nat.mul_lt_mul_of_pos_left ih (by decide))
  have key (i : ℕ) (hi : i ≤ t) : blockKey (t+1) (blockOffset relaxedOffset i (t+1)) =
      relaxedCenter i := by
    rw [block_key_at (relaxed_segment (2*t+1)) i (t+1) (by omega),Nat.mod_eq_of_lt]
    exact (size i).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  intro a b ab bt
  rw [key a (by omega),key b bt]
  exact mono ab

open Collatz.Wave1.AdelicSpectral (trajectory T bit Q ParityBijection oddCount offset affine_numerator)

private theorem equal_parity_counts {u v k : ℕ} (same : ∀ i < k, bit i u = bit i v) :
    oddCount k u = oddCount k v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have head := same k (by omega)
    simp only [bit,decide_eq_decide] at head
    simp only [oddCount,ih (fun i hi => same i (by omega))]
    split <;> split <;> first | rfl | omega

/-- The parity bijection realizes every prescribed tuple of locally certified
tiles below one period with all the sharp windows and both congruence tests. -/
theorem prescribed_tiles_realized {J : ℕ} (depth : 0 < J) (tiles : Fin J → ℕ)
    (checks : ∀ i, alphabetWord (sourceWord (tiles i)) = true ∧ oddCount 27 (tiles i) = 18 ∧
      4147566280 ≤ offset 27 (tiles i) ∧ offset 27 (tiles i) ≤ 14836183480) :
    ∃ n, 0 < n ∧ n < 2^(J*27) ∧ Survives n J ∧
      ∀ i : Fin J, sourceWord (tileSource n i.val) = sourceWord (tiles i) := by
  let bits (j : Fin (J*27)) :=
    let iq : Fin J × Fin 27 := finProdFinEquiv.symm j
    bit iq.2.val (tiles iq.1)
  obtain ⟨r,hr⟩ := (ParityBijection (J*27)).2 bits
  let x := tileSource r.val
  let c := fun j => offset 27 (x j)
  have comp (a b n : ℕ) : trajectory (a+b) n = trajectory b (trajectory a n) := by
    induction b with
    | zero => rfl
    | succ b ih => exact congrArg T ih
  have agree (i : Fin J) (j : ℕ) (hj : j < 27) : bit j (x i.val) = bit j (tiles i) := by
    let q : Fin 27 := ⟨j,hj⟩
    have e := congrFun hr (finProdFinEquiv (i,q))
    simp only [bits,Equiv.symm_apply_apply] at e
    change bit (j+27*i.val) r.val = bit j (tiles i) at e
    change bit j (trajectory (27*i.val) r.val) = bit j (tiles i)
    simpa only [bit,Nat.add_comm j (27*i.val),comp] using e
  have words (i : Fin J) : sourceWord (x i.val) = sourceWord (tiles i) := by
    apply List.ext_getElem (by simp [sourceWord])
    intro j h₁ h₂
    simp only [sourceWord,List.getElem_map,List.getElem_range]
    exact agree i j (by simpa [sourceWord] using h₁)
  have legal (i : ℕ) (hi : i < J) : alphabetWord (sourceWord (x i)) = true := by
    rw [words ⟨i,hi⟩]; exact (checks _).1
  have rpos : 0 < r.val := by
    by_contra! h
    have bad := legal 0 depth
    change alphabetWord (sourceWord r.val) = true at bad
    rw [show r.val = 0 by omega] at bad
    exact (by decide : alphabetWord (sourceWord 0) ≠ true) bad
  have ofs (i : Fin J) : c i.val = offset 27 (tiles i) := equal_parity_offsets (agree i)
  have eqn (i : ℕ) (hi : i < J) : base*x (i+1) = gain*x i+c i := by
    have cnt : oddCount 27 (x i) = 18 :=
      (equal_parity_counts (agree ⟨i,hi⟩)).trans (checks ⟨i,hi⟩).2.1
    have next : x (i+1) = trajectory 27 (x i) := by
      change trajectory (27*(i+1)) r.val = trajectory 27 (trajectory (27*i) r.val)
      rw [Nat.mul_succ,comp]
    rw [next]
    change 2^27*trajectory 27 (x i) = 3^18*x i+offset 27 (x i)
    rw [← cnt]
    exact affine_numerator 27 (x i)
  refine ⟨r.val,rpos,r.isLt,⟨legal,fun i hi => ⟨_,(eqn i hi).symm⟩,?_,?_⟩,words⟩
  · intro i hi
    change Nat.ModEq 243 (base*x (i+1)) (c i)
    rw [eqn i hi]
    have hz : Nat.ModEq 243 (gain*x i) 0 :=
      (dvd_mul_of_dvd_left (by decide : 243 ∣ gain) _).modEq_zero_nat
    simpa using hz.add_right (c i)
  · have lo (i : ℕ) (hi : i < J) : 253202761*sharpLo ≤ c i := by
      rw [show 253202761*sharpLo = 4147566280 by norm_num [sharpLo],ofs ⟨i,hi⟩]
      exact_mod_cast (checks ⟨i,hi⟩).2.2.1
    have upper (i : ℕ) (hi : i < J) : (c i : ℝ) ≤ 253202761*sharpHi := by
      rw [show 253202761*sharpHi = 14836183480 by norm_num [sharpHi],ofs ⟨i,hi⟩]
      exact_mod_cast (checks ⟨i,hi⟩).2.2.2
    refine ⟨((x J : ℝ)+sharpLo)/rate^J,(prefix_window_iff x c J eqn lo upper).mpr ?_⟩
    rw [(window_geometry sharpLo sharpHi J _).1]
    exact ⟨le_rfl,div_le_div_of_nonneg_right (add_le_add_right (by norm_num [sharpLo,sharpHi]) _)
      (by positivity [show 0 < rate by norm_num [rate]])⟩

/-- Repetition of the certified residue 4,902,776 at each positive depth
bounds the unrestricted minimum strictly below one dyadic period. -/
theorem representative_below_period {J : ℕ} (depth : 0 < J) :
    ∃ n, 0 < n ∧ n < 2^(27*J) ∧ Survives n J := by
  obtain ⟨n,hn,lt,ok,_⟩ := prescribed_tiles_realized depth (fun _ => 4902776) (by intro i; decide)
  exact ⟨n,hn,Nat.mul_comm J 27 ▸ lt,ok⟩

/-- Any proposed exponent greater than 27 fails at arbitrarily large actual
depths, for every fixed positive multiplicative constant. -/
theorem superperiod_exponent_fails {γ c : ℝ} (hg : 27 < γ) (hc : 0 < c) (L : ℕ) :
    ∃ J ≥ L, ∃ n : ℕ, 0 < n ∧ Survives n J ∧ (n : ℝ) < c*2^(γ*J) := by
  let R := (2 : ℝ)^γ
  let ratio := (2 : ℝ)^(27 : ℕ)/R
  have hR : 0 < R := by dsimp [R]; positivity
  have hratio : ratio < 1 := by
    apply (div_lt_one hR).mpr
    calc
      (2:ℝ)^(27:ℕ) = (2:ℝ)^(27:ℝ) := by norm_num
      _ < R := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hg
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hc hratio
  let J := max k (L+1)
  have Jpos : 0 < J := (Nat.succ_pos L).trans_le (le_max_right ..)
  have hp : ratio^J < c :=
    (pow_le_pow_of_le_one (by dsimp [ratio]; positivity) hratio.le (le_max_left ..)).trans_lt hk
  change ((2 : ℝ)^(27 : ℕ)/R)^J < c at hp
  rw [div_pow,div_lt_iff₀ (pow_pos hR _)] at hp
  obtain ⟨n,hn,low,surv⟩ := representative_below_period Jpos
  have rn : (n : ℝ) < ((2:ℝ)^(27:ℕ))^J := by rw [← pow_mul]; exact_mod_cast low
  refine ⟨J,(Nat.le_succ L).trans (le_max_right ..),n,hn,surv,?_⟩
  rw [Real.rpow_mul_natCast (by norm_num)]
  exact rn.trans hp

private theorem copy_offset {c d : ℕ → ℕ} {a k : ℕ} (same : ∀ i < k, c (a+i) = d i) :
    blockOffset c a k = blockOffset d 0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [blockOffset,Nat.zero_add,ih (fun i hi => same i (by omega)),same k (by omega)]

private theorem offset_of_spelling {u v : ℕ} (h : sourceWord u = sourceWord v) :
    offset 27 u = offset 27 v := by
  unfold sourceWord at h
  exact equal_parity_offsets (fun j hj => List.map_inj_left.mp h j (List.mem_range.mpr hj))

/-- Close a word whose affine fixed shift lies just above 30. At arbitrarily
large multiples of its length the canonical positive residue occupies at most
the fractional excess of the full dyadic period. -/
theorem periodic_small_lift {k C e : ℕ} (hk : 0 < k) (tiles : ℕ → ℕ)
    (checks : ∀ i < k, alphabetWord (sourceWord (tiles i)) = true ∧ oddCount 27 (tiles i) = 18 ∧
      4147566280 ≤ offset 27 (tiles i) ∧ offset 27 (tiles i) ≤ 14836183480)
    (hc : C = blockOffset (fun i => offset 27 (tiles i)) 0 k)
    (he : C = 30*(gain^k-base^k)+e) (ep : 0 < e) (L : ℕ) :
    ∃ J ≥ L, ∃ n : ℕ, 0 < n ∧ Survives n J ∧
      (n : ℝ)/(base : ℝ)^J ≤ (e : ℝ)/((gain^k-base^k : ℕ) : ℝ) := by
  let b := base^k
  let g := gain^k
  let D := g-b
  have bg : b < g := Nat.pow_lt_pow_left (by decide : base < gain) (by omega)
  have hp : 0 < D := Nat.sub_pos_of_lt bg
  have hb : b.Coprime g := ((by decide : Nat.Coprime base gain).pow_left k).pow_right k
  have cop : b.Coprime D := (Nat.coprime_sub_self_right bg.le).mpr hb
  let N := L+C+1
  let m := D.totient*N
  let J := m*k
  have nm : N ≤ m := by
    simpa [m] using Nat.mul_le_mul_right N (Nat.totient_pos.mpr hp)
  have mj : m ≤ J := by simpa [J] using Nat.mul_le_mul_left m hk
  have nj : L+C+1 ≤ J := nm.trans mj
  have Jpos : 0 < J := by omega
  have power : base^J = b^m := by dsimp [J,b]; rw [Nat.mul_comm m k,pow_mul]
  have Csmall : C < b^m := by
    rw [← power]
    exact (show C ≤ J by omega).trans_lt (J.lt_pow_self (by decide : 1 < base))
  have unit : Nat.ModEq D (b^m) 1 := by
    simpa only [m,pow_mul,one_pow] using (Nat.ModEq.pow_totient cop).pow N
  let letter (i : Fin J) := tiles (i.val%k)
  obtain ⟨n,hn,lt,surv,words⟩ := prescribed_tiles_realized Jpos letter
    (fun i => checks _ (Nat.mod_lt i.val hk))
  have inside : n < b^m := by
    rw [← power]
    simpa only [base,← pow_mul,Nat.mul_comm J 27] using lt
  let x := tileSource n
  let c := fun i => offset 27 (x i)
  let y := fun j => x (j*k)
  have step (j : ℕ) (hj : j < m) : b*y (j+1) = g*y j+C := by
    have stop : j*k+k ≤ J := by
      simpa only [J,Nat.succ_mul] using Nat.mul_le_mul_right k (Nat.succ_le_of_lt hj)
    have eqn := block_identity (survivor_segment hn surv) (j*k) k stop
    have same (i : ℕ) (hi : i < k) : c (j*k+i) = offset 27 (tiles i) := by
      have ij : j*k+i < J := by omega
      have rule := offset_of_spelling (words ⟨j*k+i,ij⟩)
      simpa only [c,x,letter,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hi] using rule
    change b*x ((j+1)*k) = g*x (j*k)+C
    rw [Nat.succ_mul,hc,← copy_offset same]
    exact eqn
  have transfer (j : ℕ) (hj : j < m) : b*(D*y (j+1)+C) = g*(D*y j+C) := by
    have add : D+b = g := Nat.sub_add_cancel bg.le
    nlinarith only [congrArg (D*·) (step j hj),congrArg (·*C) add]
  have iterated (j : ℕ) (hj : j ≤ m) : b^j*(D*y j+C) = g^j*(D*y 0+C) := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        b^(j+1)*(D*y (j+1)+C) = b^j*(b*(D*y (j+1)+C)) := by ring
        _ = b^j*(g*(D*y j+C)) := by rw [transfer j (by omega)]
        _ = g*(b^j*(D*y j+C)) := by ring
        _ = g*(g^j*(D*y 0+C)) := by rw [ih (by omega)]
        _ = g^(j+1)*(D*y 0+C) := by ring
  have eqn : b^m*(D*y m+C) = g^m*(D*n+C) := by
    simpa only [y,x,Nat.zero_mul,tileSource,Nat.mul_zero,trajectory] using iterated m le_rfl
  have dvd : b^m ∣ g^m*(D*n+C) := ⟨D*y m+C,eqn.symm⟩
  obtain ⟨q,hq⟩ := ((hb.pow_left m).pow_right m).dvd_of_dvd_mul_left dvd
  have qcap : q ≤ D := by
    by_contra! h
    have top := Nat.mul_le_mul_right (b^m) (show D+1 ≤ q from h)
    rw [Nat.add_mul,one_mul,Nat.mul_comm q] at top
    have small := Nat.mul_lt_mul_of_pos_left inside hp
    omega
  have res : Nat.ModEq D e q := by
    have ch : Nat.ModEq D C e := by
      change C = 30*D+e at he
      rw [he,Nat.mul_comm 30]
      exact Nat.ModEq.modulus_mul_add
    calc
      e ≡ C [MOD D] := ch.symm
      _ ≡ D*n+C [MOD D] := Nat.ModEq.modulus_mul_add.symm
      _ = b^m*q := hq
      _ ≡ q [MOD D] := by simpa using unit.mul_right q
  have smallq : q ≤ e := by
    by_contra! eq
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt eq) res.dvd'
    omega
  have small : n*D ≤ e*base^J := by
    rw [power,Nat.mul_comm n,Nat.mul_comm e]
    calc
      D*n ≤ D*n+C := Nat.le_add_right _ C
      _ = b^m*q := hq
      _ ≤ b^m*e := Nat.mul_le_mul_left _ smallq
  refine ⟨J,by omega,n,hn,surv,?_⟩
  apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast hp)).mpr
  exact_mod_cast small

end Collatz.Wave7.BlockSpread


/-! ## Small representatives on a subsequence of depths -/

namespace Collatz.Wave7.PeriodicApproximation

open Collatz.Wave1.AdelicSpectral (offset oddCount)
open Collatz.Wave5.TileHeight

private abbrev LocalTile (s : ℕ) :=
  alphabetWord (sourceWord s) = true ∧ oddCount 27 s = 18 ∧
    4147566280 ≤ offset 27 s ∧ offset 27 s ≤ 14836183480

/-- Four inverse affine branches cover the integer-scaled interval [24,45]. -/
private theorem cover {a y : ℕ} (lo : 24*a ≤ y) (hi : y ≤ 45*a) :
    ∃ s : ℕ, LocalTile s ∧ (offset 27 s + 24*base)*a ≤ gain*y ∧
      gain*y ≤ (offset 27 s + 45*base)*a := by
  by_cases h₀ : gain*y ≤ (4557985480 + 45*base)*a
  · refine ⟨108074872,by decide,?_,?_⟩ <;>
      rw [show offset 27 108074872 = 4557985480 by decide] <;>
      norm_num [base,gain] at * <;> omega
  by_cases h₁ : gain*y ≤ (6836456296 + 45*base)*a
  · refine ⟨80046040,by decide,?_,?_⟩ <;>
      rw [show offset 27 80046040 = 6836456296 by decide] <;>
      norm_num [base,gain] at * <;> omega
  by_cases h₂ : gain*y ≤ (9112367080 + 45*base)*a
  · refine ⟨14575448,by decide,?_,?_⟩ <;>
      rw [show offset 27 14575448 = 9112367080 by decide] <;>
      norm_num [base,gain] at * <;> omega
  refine ⟨80521672,by decide,?_,?_⟩ <;>
    rw [show offset 27 80521672 = 11484089848 by decide] <;>
    norm_num [base,gain] at * <;> omega

private abbrev C (s : ℕ → ℕ) (k : ℕ) := blockOffset (fun i => offset 27 (s i)) 0 k
private def appendTile (s : ℕ → ℕ) (k t i : ℕ) := if i < k then s i else t

private theorem agree {c d : ℕ → ℕ} {k : ℕ} (eqn : ∀ i < k, c i = d i) :
    blockOffset c 0 k = blockOffset d 0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [blockOffset,Nat.zero_add,ih (fun i hi => eqn i (by omega)),eqn k (by omega)]

private theorem append_C (s : ℕ → ℕ) (k t : ℕ) :
    C (appendTile s k t) (k+1) = gain*C s k+base^k*offset 27 t := by
  have same : C (appendTile s k t) k = C s k := by
    apply agree
    intro i hi
    simp only [appendTile,ite_eq_left hi]
  change gain*C (appendTile s k t) k+base^k*offset 27 (appendTile s k t (0+k)) = _
  simp [same,appendTile]

private theorem append_legal {s : ℕ → ℕ} {k t : ℕ}
    (hs : ∀ i < k, LocalTile (s i)) (ht : LocalTile t) :
    ∀ i < k+1, LocalTile (appendTile s k t i) := by
  intro i hi
  by_cases old : i < k
  · simpa [appendTile,old] using hs i old
  · simpa [appendTile,old] using ht

private theorem distribute_weight (a b c d : ℕ) : (a+b*c)*d = a*d+b*(d*c) := by ring

private theorem code_integer (k : ℕ) : ∃ (s : ℕ → ℕ) (y : ℕ),
    (∀ i < k, LocalTile (s i)) ∧ C s k+y = 30*gain^k ∧ 24*base^k ≤ y ∧ y ≤ 45*base^k := by
  induction k with
  | zero => exact ⟨fun _ => 0,30,fun i hi => (Nat.not_lt_zero i hi).elim,by decide,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨s,y,hs,eqn,lo,hi⟩ := ih
    obtain ⟨t,ht,l,u⟩ := cover lo hi
    have bounds : offset 27 t*base^k + 24*base^(k+1) ≤ gain*y ∧
        gain*y ≤ offset 27 t*base^k + 45*base^(k+1) := by
      simpa only [pow_succ,distribute_weight] using And.intro l u
    refine ⟨appendTile s k t,gain*y-offset 27 t*base^k,append_legal hs ht,?_,by omega,by omega⟩
    rw [append_C,mul_comm (base^k) (offset 27 t)]
    calc
      _ = gain*C s k+gain*y := by omega
      _ = gain*(C s k+y) := (Nat.mul_add ..).symm
      _ = _ := by rw [eqn,pow_succ]; ring

/-- The positive shifts of periodic legal words approach the integer 30 strictly from above.
The numerator of their excess grows at most as a constant times B^k. -/
private theorem upper_approximants (k : ℕ) : ∃ (s : ℕ → ℕ) (e : ℕ),
    (∀ i < k+1, LocalTile (s i)) ∧ C s (k+1) = 30*(gain^(k+1)-base^(k+1))+e ∧
    0 < e ∧ e ≤ 20000000000*base^k := by
  obtain ⟨s,y,hs,eqn,lo,hi⟩ := code_integer k
  let t := 89072648
  have ht : LocalTile t := by decide
  have ot : offset 27 t = 14836183480 := by decide
  let e := (14836183480+30*base)*base^k-gain*y
  refine ⟨appendTile s k t,e,append_legal hs ht,?_,?_,?_⟩
  · rw [append_C,ot]
    have ab := Nat.pow_le_pow_left (by decide : base ≤ gain) (k+1)
    rw [pow_succ,pow_succ] at ab ⊢
    dsimp only [e]
    change _ + _ = _ at eqn
    have scaled := congrArg (gain*·) eqn
    simp only [Nat.mul_add] at scaled
    norm_num [base,gain] at *
    omega
  · dsimp only [e]
    norm_num [base,gain] at hi ⊢
    have nonzero : 1 ≤ (134217728:ℕ)^k := Nat.one_le_pow k 134217728 (by decide)
    omega
  · dsimp only [e]; norm_num [base,gain] at lo ⊢; omega

/-- At arbitrarily large depths a genuine survivor occupies an arbitrarily
small positive fraction of one period. This excludes the endpoint exponent 27. -/
theorem arbitrarily_small_period_fraction (ε : ℝ) (hε : 0 < ε) (L : ℕ) :
    ∃ J ≥ L, ∃ n : ℕ, 0 < n ∧ Survives n J ∧ (n : ℝ) < ε*(base:ℝ)^J := by
  have small : (base:ℝ)/(gain:ℝ) < 1 := by norm_num [base,gain]
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε/20000000000 by positivity) small
  obtain ⟨s,e,tiles,he,ep,cap⟩ := upper_approximants k
  obtain ⟨J,hJ,n,hn,path,ratio⟩ := BlockSpread.periodic_small_lift (Nat.succ_pos k)
    s tiles (show C s (k+1) = blockOffset (fun i => offset 27 (s i)) 0 (k+1) from rfl) he ep L
  have powLe := Nat.pow_le_pow_left (by decide : base ≤ gain) k
  have d : gain^k ≤ gain^(k+1)-base^(k+1) := by
    rw [pow_succ,pow_succ]
    norm_num [base,gain] at powLe ⊢
    omega
  have pos : 0 < gain^k := by positivity
  have denom : (0:ℝ) < (↑(gain^(k+1)-base^(k+1)):ℝ) := by exact_mod_cast pos.trans_le d
  have scaled : (20000000000:ℝ)*(base:ℝ)^k < ε*(gain:ℝ)^k := by
    rw [div_pow,div_lt_iff₀ (by positivity),div_mul_eq_mul_div,lt_div_iff₀ (by norm_num)] at hk
    simpa only [mul_comm (20000000000:ℝ)] using hk
  have cap' : (e : ℝ) ≤ 20000000000*(base:ℝ)^k := by exact_mod_cast cap
  have d' : (gain:ℝ)^k ≤ (↑(gain^(k+1)-base^(k+1)):ℝ) := by exact_mod_cast d
  have bound := (div_lt_iff₀ denom).mpr
    ((cap'.trans_lt scaled).trans_le (mul_le_mul_of_nonneg_left d' hε.le))
  exact ⟨J,hJ,n,hn,path,(div_lt_iff₀ (by positivity)).mp (ratio.trans_lt bound)⟩

end Collatz.Wave7.PeriodicApproximation

namespace Collatz.Wave7.TileCertificates

open Collatz.Wave1.AdelicSpectral
open Collatz.Wave4.RewritingAndTiles.Tiles (rate window_geometry prefix_window_iff)
open Collatz.Wave5.TileHeight
open Collatz.Wave6.Eight (firstAt)

/-- Each finite row asks for the original grammar, its two offset bounds and its affine step. -/
private abbrev Checks (n J : ℕ) := ∀ i : Fin J,
  let x := tileSource n i
  alphabetWord (sourceWord x) = true ∧
    base * tileSource n (i.val+1) = gain*x + offset 27 x ∧
    4147566280 ≤ offset 27 x ∧ offset 27 x ≤ 14836183480

private theorem survives_of_checks {n J : ℕ} (h : Checks n J) : Survives n J := by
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

private theorem first_of_check {k n : ℕ} (h : firstAt k n = true) :
    Collatz.iter k n = 1 ∧ ∀ j < k, Collatz.iter j n ≠ 1 := by
  induction k generalizing n with
  | zero => simpa [firstAt, Collatz.iter] using h
  | succ k ih =>
    obtain ⟨ne,tail⟩ : n ≠ 1 ∧ firstAt k (Collatz.step n) = true := by simpa [firstAt] using h
    obtain ⟨hit,early⟩ := ih tail
    refine ⟨hit, ?_⟩
    intro j hj
    cases j with
    | zero => exact ne
    | succ j => exact early j (by omega)

/-- Ordered pairs of initial value and first ordinary hitting time. -/
def eightRows : List (ℕ × ℕ) := [
  (485977965229965824089369059987345297272, 1310),
  (774092398989525979739001005920714168184, 1427),
  (1117233603060579088543463798960274506824, 1637),
  (1182685131064831709857149203599494831416, 1376),
  (2221589265629212352790529910578919724856, 1302),
  (2422901691947674265033404187664997147960, 1558),
  (3078663186156957152407370845223754499928, 1411),
  (3099845225437384303447595165792814594776, 1747),
  (3171199900961595368302806514564633175864, 1455),
  (3462374656515185610077430213863509751000, 1499),
  (3625418794536629099534539909454714430776, 1442),
  (3839258289596670170411525724056327853896, 1370),
  (4061172263164086971224862325965747658568, 1489),
  (4696188771490220857178116521155631072568, 1471),
  (4889991989675666301529791653134445249240, 1665),
  (5092753338739253654587452794050954411320, 1497)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- The finite census certifies sixteen distinct rows with exact depths and ordinary times.
Exhaustiveness over the entire 132-bit interval is a separate search statement. -/
theorem eight_row_census :
    (eightRows.map Prod.fst).toFinset.card = 16 ∧
    ∀ p ∈ eightRows, 0 < p.1 ∧ p.1 < 2^132 ∧ Survives p.1 8 ∧ ¬ Survives p.1 9 ∧
      Collatz.iter p.2 p.1 = 1 ∧ ∀ j < p.2, Collatz.iter j p.1 ≠ 1 := by
  have check : ∀ p ∈ eightRows, 0 < p.1 ∧ p.1 < 2^132 ∧ Checks p.1 8 ∧
      alphabetWord (sourceWord (tileSource p.1 8)) ≠ true ∧ firstAt p.2 p.1 = true := by
    decide +kernel
  refine ⟨by decide, ?_⟩
  intro p hp
  obtain ⟨pos,bound,tiles,last,hit⟩ := check p hp
  exact ⟨pos,bound,survives_of_checks tiles,fun h => last (h.1 8 (by decide)),first_of_check hit⟩

private theorem marker {x : ℕ} (h : alphabetWord (sourceWord x) = true) : x%8 = 0 := by
  simp only [alphabetWord,Bool.and_eq_true,beq_iff_eq] at h
  have pre := h.1.1.1.1.2
  change [decide (x%2 = 1),decide (T x%2 = 1),decide (T (T x)%2 = 1)] =
    [false,false,false] at pre
  simp only [List.cons.injEq, and_true, decide_eq_false_iff_not] at pre
  obtain ⟨u,v,w⟩ := pre
  have first : T x = x/2 := by simp [T,show x%2 = 0 by omega]
  rw [first] at v w
  have second : T (x/2) = x/2/2 := by simp [T,show x/2%2 = 0 by omega]
  rw [second] at w
  omega

private theorem traj_add (a b n : ℕ) : trajectory (a+b) n = trajectory b (trajectory a n) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg T ih

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
/-- Within these sixteen low-bit classes every possible 132-bit lift is tested. -/
theorem eight_census_on_classes {n : ℕ} (small : n < 2^132)
    (cls : ∃ p ∈ eightRows, n % 2^124 = p.1 % 2^124) :
    Survives n 8 ↔ n ∈ eightRows.map Prod.fst := by
  constructor
  · obtain ⟨p,hp,low⟩ := cls
    let q : Fin 256 := ⟨n / 2^124, by omega⟩
    have num : p.1 % 2^124 + 2^124 * q.val = n := by
      change p.1 % 2^124 + 2^124*(n / 2^124) = n
      rw [← low]
      exact Nat.mod_add_div n _
    have exhaustive : ∀ row ∈ eightRows,
        let r := row.1 % 2^124
        let baseCenter := trajectory 124 r
        let stride := 3^oddCount 124 r
        ∀ j : Fin 256, let y := trajectory 11 (baseCenter+stride*j.val)
        let z := trajectory 27 y
        r + 2^124*j.val = row.1 ∨ y%8 ≠ 0 ∨ z%8 ≠ 0 ∨
          alphabetWord (sourceWord (trajectory 27 z)) ≠ true := by decide +kernel
    intro h
    have alternatives := exhaustive p hp q
    dsimp only at alternatives
    rw [← modular_periodicity 124 (p.1%2^124) q.val, num, ← traj_add 124 11,
      ← traj_add (124+11) 27, ← traj_add (124+11+27) 27] at alternatives
    rcases alternatives with eqn|h₅|h₆|h₇
    · exact eqn ▸ List.mem_map.mpr ⟨p,hp,rfl⟩
    · exact (h₅ (marker (h.1 5 (by decide)))).elim
    · exact (h₆ (marker (h.1 6 (by decide)))).elim
    · exact (h₇ (h.1 7 (by decide))).elim
  · intro h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact (eight_row_census.2 p hp).2.2.1

/-- Encode a chronological shortcut word with its earliest decision in bit zero. -/
def parityMask : List Bool → ℕ
  | [] => 0
  | b::bs => b.toNat + 2*parityMask bs

def nineSeed : ℕ := 3112461555069875607170242380886278503616468184

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- All 243 shortcut decisions, nine sharp tiles, the endpoint and the failed tenth tile. -/
theorem nine_tile_witness :
    2^151 ≤ nineSeed ∧ nineSeed < 2^152 ∧ Survives nineSeed 9 ∧
    (List.range 9).map (fun i => parityMask (sourceWord (tileSource nineSeed i))) =
      [0x5edbbd8,0x6ddbde8,0x6deef68,0x6f75bb8,0x75eeee8,0x7bbadd8,0x76bdd78,0x57bd7b8,0x6bb7778] ∧
    tileSource nineSeed 9 = 43297050682249115945320304746923968163126611771345 ∧
    ¬ Survives nineSeed 10 := by
  refine ⟨by decide,by decide,survives_of_checks (by decide),by decide,by decide,?_⟩
  exact fun h => (by decide : alphabetWord (sourceWord (tileSource nineSeed 9)) ≠ true)
    (h.1 9 (by decide))

set_option maxRecDepth 20000 in
theorem nine_first_raw_hit :
    Collatz.iter 1568 nineSeed = 1 ∧ ∀ j < 1568, Collatz.iter j nineSeed ≠ 1 :=
  first_of_check (by decide +kernel)

def nearSmall : ℕ := 122387416304408561016079870997849678733174072
def nearLarge : ℕ := 178664574236373362359414574646457102393622344

/-- The original sharp-window predicate, every parity, and the first failed tile. -/
def NineCertificate (n bits endpoint : ℕ) (masks : List ℕ) : Prop :=
  2^(bits-1) ≤ n ∧ n < 2^bits ∧ Survives n 9 ∧
    (List.range 9).map (fun i => parityMask (sourceWord (tileSource n i))) = masks ∧
    tileSource n 9 = endpoint ∧ ¬ Survives n 10

private theorem stops_before_ten {n : ℕ}
    (reject : alphabetWord (sourceWord (tileSource n 9)) ≠ true) : ¬ Survives n 10 :=
  fun h => reject (h.1 9 (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem near_nine_witnesses :
    NineCertificate nearSmall 147 1702515540463449983448622895614077018699666015302
      [0x7abddb8,0x775dd78,0x5bbdee8,0x7bb76e8,0x577bd78,0x5ddedd8,0x75d7778,0x7abb778,0x6dbd778] ∧
    NineCertificate nearLarge 148 2485379815610621956290159089540826153023680952546
      [0x7b75de8,0x77b5bd8,0x6f6eeb8,0x76af7b8,0x76bb7b8,0x776eb78,0x775db78,0x7babd78,0x7b6ed78] := by
  constructor <;> exact ⟨by decide,by decide,survives_of_checks (by decide),by decide,by decide,
    stops_before_ten (by decide)⟩

set_option maxRecDepth 20000 in
theorem near_nine_first_hits :
    (Collatz.iter 1783 nearSmall = 1 ∧ ∀ j < 1783, Collatz.iter j nearSmall ≠ 1) ∧
    (Collatz.iter 1463 nearLarge = 1 ∧ ∀ j < 1463, Collatz.iter j nearLarge ≠ 1) :=
  ⟨first_of_check (by decide +kernel), first_of_check (by decide +kernel)⟩

open Collatz.Wave6.TileSpacing

/-- Retain the initial center when applying the period crossing to the first tile. -/
theorem adjacent_gap_height {x c : ℕ → ℕ} {J k q d : ℕ} (s : Segment x c J)
    (room : 1+k ≤ J) (hq : 0 < q)
    (near : Nat.ModEq (base^k) (q*blockKey k (blockOffset c 1 k)+d)
      (q*blockKey k (blockOffset c 0 k))) :
    base*base^k + q*base*x 0 ≤ q*gain*(x 0+59)+d*base := by
  have gap := (inhomogeneous_block_height s (by decide : 0 < 1) room hq near).2.1
  have grow : x 0 ≤ x 1 := by
    have step := s.step 0 (by omega)
    norm_num [base,gain] at step
    omega
  have add := Nat.sub_add_cancel grow
  have env : base*x 1 ≤ gain*(x 0+59) := by simpa only [pow_one] using s.envelope 1 (by omega)
  calc
    _ = base*(base^k+q*x 0) := by ring
    _ ≤ base*((q*(x 1-x 0)+d)+q*x 0) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right gap _)
    _ = q*(base*((x 1-x 0)+x 0))+d*base := by ring
    _ ≤ _ := by rw [add,mul_assoc q gain]; exact Nat.add_le_add_right (Nat.mul_le_mul_left q env) _

def gapDenominator : ℕ := 995
def gapError : ℕ := 3682650398755625454539014851577986797760327344

private theorem orbit_key {n J : ℕ} (pos : 0 < n) (h : Survives n J) (i k : ℕ) (room : i+k ≤ J) :
    Collatz.Wave6.Eight.sourceKey n i k = tileSource n i % base^k :=
  block_key_at (survivor_segment pos h) i k room

set_option maxRecDepth 15000 in
/-- The nine-tile path realizes the specified adjacent six-block congruence. -/
theorem nine_gap_certificate : Nat.ModEq (base^6)
    (gapDenominator*Collatz.Wave6.Eight.sourceKey nineSeed 1 6+gapError)
    (gapDenominator*Collatz.Wave6.Eight.sourceKey nineSeed 0 6) := by
  have s := nine_tile_witness.2.2.1
  rw [orbit_key (by decide) s 1 6 (by decide),orbit_key (by decide) s 0 6 (by decide)]
  decide

/-- Uniform across all segments sharing the congruence, including distinct tile words. -/
theorem nine_gap_forces_height {x c : ℕ → ℕ} {J : ℕ} (s : Segment x c J) (room : 7 ≤ J)
    (near : Nat.ModEq (base^6) (gapDenominator*blockKey 6 (blockOffset c 1 6)+gapError)
      (gapDenominator*blockKey 6 (blockOffset c 0 6))) : nineSeed-67 ≤ x 0 := by
  have bound := adjacent_gap_height s room (by decide : 0 < gapDenominator) near
  norm_num [base,gain,gapDenominator,gapError] at bound
  unfold nineSeed
  omega

set_option maxRecDepth 15000 in
/-- The congruence class of *paths*, specified solely by a difference of block
keys, attains its exact minimum on the nine-tile witness. -/
theorem nine_gap_attained_minimum {n J : ℕ} (pos : 0 < n) (h : Survives n J) (room : 7 ≤ J)
    (near : Nat.ModEq (base^6)
      (gapDenominator*Collatz.Wave6.Eight.sourceKey n 1 6+gapError)
      (gapDenominator*Collatz.Wave6.Eight.sourceKey n 0 6)) : nineSeed ≤ n := by
  have bound : nineSeed-67 ≤ n := nine_gap_forces_height (survivor_segment pos h) room near
  by_contra! small
  let i : Fin 67 := ⟨nineSeed-n-1,by omega⟩
  have eqn : nineSeed-(i.val+1) = n := by dsimp only [i]; omega
  have excluded : ∀ j : Fin 67, alphabetWord (sourceWord (nineSeed-(j.val+1))) ≠ true := by decide
  rw [← eqn] at h
  exact excluded i (h.1 0 (by omega))

end Collatz.Wave7.TileCertificates

namespace Collatz.Wave7.AlphabetCount

open Collatz.Wave5.TileHeight Collatz.Wave6.TileSpacing

private def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, i => (i%4+1) :: unpack k (i/4)

private def pack : List ℕ → ℕ
  | [] => 0
  | r::rs => r-1+4*pack rs

private def spell (rs : List ℕ) : List Bool :=
  [false,false,false] ++ [false].intercalate (rs.map (fun r => List.replicate r true))

private def lengths (w : List Bool) := ((w.drop 3).splitOn false).map List.length

private theorem packed (rs : List ℕ) (h : ∀ r ∈ rs, 1 ≤ r ∧ r ≤ 4) :
    unpack rs.length (pack rs) = rs ∧ pack rs < 4^rs.length := by
  induction rs with
  | nil => decide
  | cons r rs ih =>
    obtain ⟨tail,bound⟩ := ih (fun s hs => h s (by simp [hs]))
    obtain ⟨lo,hi⟩ := h r (by simp)
    simp only [List.length_cons,pack,unpack,pow_succ]
    rw [show (r-1+4*pack rs)%4+1 = r by omega, show (r-1+4*pack rs)/4 = pack rs by omega, tail]
    exact ⟨rfl,by omega⟩

private theorem unpacked (k i : ℕ) (hi : i < 4^k) : pack (unpack k i) = i := by
  induction k generalizing i with
  | zero => simp [unpack,pack] at *; omega
  | succ k ih =>
    rw [pow_succ] at hi
    simp [unpack,pack,ih (i/4) (by omega),Nat.mod_add_div]

private theorem true_runs (w : List Bool) : ∀ l ∈ w.splitOn false, false ∉ l := by
  induction w with
  | nil => simp
  | cons d w ih =>
    rw [List.splitOn_cons_eq_ite_modifyHead]
    cases d with
    | false => simpa using ih
    | true =>
      generalize w.splitOn false = ls at ih ⊢
      cases ls <;> simp_all

private theorem decode_legal {w : List Bool} (ok : alphabetWord w = true) :
    spell (lengths w) = w ∧ (lengths w).length = 7 ∧
      ∀ r ∈ lengths w, 1 ≤ r ∧ r ≤ 4 := by
  simp only [alphabetWord,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨_,pre⟩,_⟩,nr⟩,bounds⟩,_⟩ := ok
  let ls := (w.drop 3).splitOn false
  have back : (ls.map List.length).map (fun r => List.replicate r true) = ls := by
    rw [List.map_map]
    have same (l : List Bool) (hl : l ∈ ls) : List.replicate l.length true = l := by
      apply Eq.symm
      apply List.eq_replicate_of_mem
      intro b hb
      have := true_runs (w.drop 3) l hl
      cases b <;> simp_all
    simpa [Function.comp_def] using List.map_congr_left (g := fun l : List Bool => l) same
  refine ⟨?_,by simpa [lengths] using nr,?_⟩
  · change [false,false,false] ++ [false].intercalate ((ls.map List.length).map _) = w
    rw [back,show [false].intercalate ls = w.drop 3 from List.intercalate_splitOn false,← pre]
    exact List.take_append_drop 3 w
  · intro r hr
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hr
    exact bounds l hl

private theorem lengths_spell (rs : List ℕ) (hne : rs ≠ []) : lengths (spell rs) = rs := by
  have ne : rs.map (fun r => List.replicate r true) ≠ [] := by simpa using hne
  have clean : ∀ l ∈ rs.map (fun r => List.replicate r true), false ∉ l := by
    intro l hl
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hl
    simp
  simp [lengths,spell,List.splitOn_intercalate false clean ne,List.map_map,Function.comp_def]

private def codesUpTo (limit : ℕ) : Finset ℕ :=
  (Finset.range limit).filter (fun i => alphabetWord (spell (unpack 7 i)) = true)

private theorem card_codes : tileAlphabet.card = (codesUpTo (4^7)).card := by
  classical
  let index (w : Fin 27 → Bool) := pack (lengths (List.ofFn w))
  have info (w : Fin 27 → Bool) (hw : w ∈ tileAlphabet) :
      index w < 4^7 ∧ spell (unpack 7 (index w)) = List.ofFn w := by
    obtain ⟨eqn,len,bounds⟩ := decode_legal (Finset.mem_filter.mp hw).2
    obtain ⟨back,small⟩ := packed (lengths (List.ofFn w)) bounds
    rw [len] at back small
    exact ⟨small,(congrArg spell back).trans eqn⟩
  apply Finset.card_bij (fun w _ => index w)
  · intro w hw
    obtain ⟨small,eqn⟩ := info w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr small,eqn ▸ (Finset.mem_filter.mp hw).2⟩
  · intro u hu v hv eqn
    exact List.ofFn_injective ((info u hu).2.symm.trans ((congrArg (fun j => spell (unpack 7 j)) eqn).trans
      (info v hv).2))
  · intro i hi
    let w := spell (unpack 7 i)
    obtain ⟨range,hw⟩ := Finset.mem_filter.mp hi
    have ok : alphabetWord w = true := hw
    have len : w.length = 27 := by
      simp only [alphabetWord,Bool.and_eq_true,beq_iff_eq] at hw
      exact hw.1.1.1.1.1
    let f (j : Fin 27) : Bool := w[j.val]'(by rw [len]; exact j.isLt)
    have tab : List.ofFn f = w := by
      apply List.ext_getElem (by simp [len])
      intro j h₁ h₂
      simp only [List.getElem_ofFn,f]
    refine ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,tab ▸ ok⟩,?_⟩
    change pack (lengths (List.ofFn f)) = i
    rw [tab,show lengths w = unpack 7 i from lengths_spell _ (by simp [unpack]),unpacked]
    exact Finset.mem_range.mp range

private def affinePair (w : List Bool) : ℕ × ℕ :=
  w.foldl (fun pc b => (pc.1*2,if b then 3*pc.2+pc.1 else pc.2)) (1,0)

open Collatz.Wave1.AdelicSpectral (bit offset trajectory)

private theorem source_pair (k n : ℕ) :
    affinePair ((List.range k).map (bit · n)) = (2^k,offset k n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,affinePair,
      List.foldl_append,List.foldl_cons,List.foldl_nil] at ih ⊢
    rw [ih,pow_succ]
    by_cases ev : trajectory k n % 2 = 0
    · simp [bit,offset,ev]
    · have odd : trajectory k n % 2 = 1 := by omega
      simp [bit,offset,odd]

private def enough (i : ℕ) : Bool :=
  let w := spell (unpack 7 i)
  w.length != 27 || decide (17208 ≤ (31051527*(affinePair w).2)%base)

private def accepts (i : ℕ) := decide (alphabetWord (spell (unpack 7 i)) = true)

/-- Both statistics are checked over each disjoint interval before they are combined. -/
private def summary (start size : ℕ) : ℕ × Bool :=
  let indices := List.range' start size
  (indices.countP accepts,indices.all enough)

private theorem join {a m n p q : ℕ} (left : summary a m = (p,true))
    (right : summary (a+m) n = (q,true)) : summary a (m+n) = (p+q,true) := by
  dsimp only [summary] at left right ⊢
  have l := Prod.mk.inj left
  have r := Prod.mk.inj right
  rw [← List.range'_append_1, List.countP_append, List.all_append, l.1,l.2,r.1,r.2]
  rfl

private theorem decoded_floor (i : ℕ) (w : List Bool) (word : spell (unpack 7 i) = w)
    (length : w.length = 27) (yes : enough i = true) :
    17208 ≤ (31051527*(affinePair w).2)%base := by
  dsimp only [enough] at yes
  rw [word,length] at yes
  simpa using yes

private theorem legal_floor (good : ∀ i < 4^7, enough i = true)
    (w : List Bool) (legal : alphabetWord w = true) :
    17208 ≤ (31051527*(affinePair w).2)%base := by
  obtain ⟨sp,len,bounds⟩ := decode_legal legal
  obtain ⟨back,small⟩ := packed (lengths w) bounds
  rw [len] at back small
  have l : w.length = 27 := by
    simp only [alphabetWord,Bool.and_eq_true,beq_iff_eq] at legal
    exact legal.1.1.1.1.1
  exact decoded_floor (pack (lengths w)) w ((congrArg spell back).trans sp) l (good _ small)

private theorem residue_floor (n C : ℕ) (dvd : base ∣ gain*n+C)
    (lower : 17208 ≤ 31051527*C%base) : 17208 ≤ n%base := by
  have left := dvd.modEq_zero_nat.mul_left 31051527
  simp only [Nat.mul_add,← Nat.mul_assoc,Nat.mul_zero] at left
  have right := (by decide : Nat.ModEq base (31051527*gain+1) 0).mul_right n
  simp only [Nat.add_mul,Nat.one_mul,Nat.zero_mul] at right
  calc
    17208 ≤ 31051527*C%base := lower
    _ = n%base := Nat.ModEq.add_left_cancel' (31051527*gain*n) (left.trans right.symm)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem attained_floor : Survives 17208 1 :=
  @TileCertificates.survives_of_checks 17208 1 (by decide +kernel)

private theorem source_snd (k n : ℕ) :
    (affinePair ((List.range k).map (bit · n))).2 = offset k n :=
  congrArg Prod.snd (source_pair k n)

private theorem combine_floor (good : ∀ i < 4^7, enough i = true)
    (n C : ℕ) (w : List Bool) (legal : alphabetWord w = true)
    (dvd : base ∣ gain*n+C) (form : (affinePair w).2 = C) : 17208 ≤ n%base := by
  have lower := legal_floor good w legal
  rw [form] at lower
  exact residue_floor n C dvd lower

private theorem floor_of_certificate (good : ∀ i < 4^7, enough i = true)
    {n J : ℕ} (depth : 0 < J) (hs : Survives n J) :
    17208 ≤ n%base ∧ Survives 17208 1 :=
  ⟨combine_floor good (tileSource n 0) (offset 27 (tileSource n 0))
      (sourceWord (tileSource n 0)) (hs.1 0 depth) (hs.2.1 0 depth)
      (source_snd 27 (tileSource n 0)), attained_floor⟩

/-- Extract the cardinality and pointwise floor without reducing a concrete range. -/
private theorem results (size count : ℕ) (h : summary 0 size = (count,true)) :
    (codesUpTo size).card = count ∧ ∀ i < size, enough i = true := by
  change ((List.range' 0 size).countP accepts,(List.range' 0 size).all enough) = (count,true) at h
  obtain ⟨hc,ha⟩ := Prod.mk.inj h
  constructor
  · rw [codesUpTo,← List.toFinset_range,List.Nodup.card_eq_countP List.nodup_range,List.range_eq_range']
    exact hc
  · rw [← List.range_eq_range'] at ha
    exact fun i hi => List.all_eq_true.mp ha i (List.mem_range.mpr hi)

private theorem conclusions (h : summary 0 (4^7) = (2089,true)) :
    tileAlphabet.card = 2089 ∧ ∀ n J, 0 < J → Survives n J →
      17208 ≤ n%base ∧ Survives 17208 1 := by
  obtain ⟨card,good⟩ := results (4^7) 2089 h
  exact ⟨card_codes.trans card,fun _ _ => floor_of_certificate good⟩

section
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 12000000

private theorem page00 : summary 0 256 = (4,true) := by decide +kernel
private theorem page01 : summary 256 256 = (10,true) := by decide +kernel
private theorem page02 : summary 512 256 = (19,true) := by decide +kernel
private theorem page03 : summary 768 256 = (30,true) := by decide +kernel
private theorem page04 : summary 1024 256 = (10,true) := by decide +kernel
private theorem page05 : summary 1280 256 = (20,true) := by decide +kernel
private theorem page06 : summary 1536 256 = (30,true) := by decide +kernel
private theorem page07 : summary 1792 256 = (40,true) := by decide +kernel
private theorem page08 : summary 2048 256 = (20,true) := by decide +kernel
private theorem page09 : summary 2304 256 = (31,true) := by decide +kernel
private theorem page10 : summary 2560 256 = (37,true) := by decide +kernel
private theorem page11 : summary 2816 256 = (44,true) := by decide +kernel
private theorem page12 : summary 3072 256 = (31,true) := by decide +kernel
private theorem page13 : summary 3328 256 = (40,true) := by decide +kernel
private theorem page14 : summary 3584 256 = (43,true) := by decide +kernel
private theorem page15 : summary 3840 256 = (40,true) := by decide +kernel
private theorem page16 : summary 4096 256 = (10,true) := by decide +kernel
private theorem page17 : summary 4352 256 = (20,true) := by decide +kernel
private theorem page18 : summary 4608 256 = (30,true) := by decide +kernel
private theorem page19 : summary 4864 256 = (40,true) := by decide +kernel
private theorem page20 : summary 5120 256 = (20,true) := by decide +kernel
private theorem page21 : summary 5376 256 = (25,true) := by decide +kernel
private theorem page22 : summary 5632 256 = (39,true) := by decide +kernel
private theorem page23 : summary 5888 256 = (44,true) := by decide +kernel
private theorem page24 : summary 6144 256 = (31,true) := by decide +kernel
private theorem page25 : summary 6400 256 = (40,true) := by decide +kernel
private theorem page26 : summary 6656 256 = (41,true) := by decide +kernel
private theorem page27 : summary 6912 256 = (40,true) := by decide +kernel
private theorem page28 : summary 7168 256 = (40,true) := by decide +kernel
private theorem page29 : summary 7424 256 = (43,true) := by decide +kernel
private theorem page30 : summary 7680 256 = (40,true) := by decide +kernel
private theorem page31 : summary 7936 256 = (30,true) := by decide +kernel
private theorem page32 : summary 8192 256 = (20,true) := by decide +kernel
private theorem page33 : summary 8448 256 = (31,true) := by decide +kernel
private theorem page34 : summary 8704 256 = (39,true) := by decide +kernel
private theorem page35 : summary 8960 256 = (44,true) := by decide +kernel
private theorem page36 : summary 9216 256 = (31,true) := by decide +kernel
private theorem page37 : summary 9472 256 = (38,true) := by decide +kernel
private theorem page38 : summary 9728 256 = (43,true) := by decide +kernel
private theorem page39 : summary 9984 256 = (40,true) := by decide +kernel
private theorem page40 : summary 10240 256 = (40,true) := by decide +kernel
private theorem page41 : summary 10496 256 = (43,true) := by decide +kernel
private theorem page42 : summary 10752 256 = (37,true) := by decide +kernel
private theorem page43 : summary 11008 256 = (30,true) := by decide +kernel
private theorem page44 : summary 11264 256 = (44,true) := by decide +kernel
private theorem page45 : summary 11520 256 = (39,true) := by decide +kernel
private theorem page46 : summary 11776 256 = (30,true) := by decide +kernel
private theorem page47 : summary 12032 256 = (20,true) := by decide +kernel
private theorem page48 : summary 12288 256 = (31,true) := by decide +kernel
private theorem page49 : summary 12544 256 = (40,true) := by decide +kernel
private theorem page50 : summary 12800 256 = (44,true) := by decide +kernel
private theorem page51 : summary 13056 256 = (40,true) := by decide +kernel
private theorem page52 : summary 13312 256 = (40,true) := by decide +kernel
private theorem page53 : summary 13568 256 = (41,true) := by decide +kernel
private theorem page54 : summary 13824 256 = (40,true) := by decide +kernel
private theorem page55 : summary 14080 256 = (30,true) := by decide +kernel
private theorem page56 : summary 14336 256 = (44,true) := by decide +kernel
private theorem page57 : summary 14592 256 = (39,true) := by decide +kernel
private theorem page58 : summary 14848 256 = (29,true) := by decide +kernel
private theorem page59 : summary 15104 256 = (20,true) := by decide +kernel
private theorem page60 : summary 15360 256 = (40,true) := by decide +kernel
private theorem page61 : summary 15616 256 = (30,true) := by decide +kernel
private theorem page62 : summary 15872 256 = (20,true) := by decide +kernel
private theorem page63 : summary 16128 256 = (10,true) := by decide +kernel
end

attribute [local irreducible] summary in
set_option maxRecDepth 12000 in
private theorem census : summary 0 (4^7) = (2089,true) :=
  @join 0 8192 8192 982 1107
    (@join 0 4096 4096 449 533
      (@join 0 2048 2048 163 286
        (@join 0 1024 1024 63 100
          (@join 0 512 512 14 49
            (@join 0 256 256 4 10 page00 page01)
            (@join 512 256 256 19 30 page02 page03))
          (@join 1024 512 512 30 70
            (@join 1024 256 256 10 20 page04 page05)
            (@join 1536 256 256 30 40 page06 page07)))
        (@join 2048 1024 1024 132 154
          (@join 2048 512 512 51 81
            (@join 2048 256 256 20 31 page08 page09)
            (@join 2560 256 256 37 44 page10 page11))
          (@join 3072 512 512 71 83
            (@join 3072 256 256 31 40 page12 page13)
            (@join 3584 256 256 43 40 page14 page15))))
      (@join 4096 2048 2048 228 305
        (@join 4096 1024 1024 100 128
          (@join 4096 512 512 30 70
            (@join 4096 256 256 10 20 page16 page17)
            (@join 4608 256 256 30 40 page18 page19))
          (@join 5120 512 512 45 83
            (@join 5120 256 256 20 25 page20 page21)
            (@join 5632 256 256 39 44 page22 page23)))
        (@join 6144 1024 1024 152 153
          (@join 6144 512 512 71 81
            (@join 6144 256 256 31 40 page24 page25)
            (@join 6656 256 256 41 40 page26 page27))
          (@join 7168 512 512 83 70
            (@join 7168 256 256 40 43 page28 page29)
            (@join 7680 256 256 40 30 page30 page31)))))
    (@join 8192 4096 4096 569 538
      (@join 8192 2048 2048 286 283
        (@join 8192 1024 1024 134 152
          (@join 8192 512 512 51 83
            (@join 8192 256 256 20 31 page32 page33)
            (@join 8704 256 256 39 44 page34 page35))
          (@join 9216 512 512 69 83
            (@join 9216 256 256 31 38 page36 page37)
            (@join 9728 256 256 43 40 page38 page39)))
        (@join 10240 1024 1024 150 133
          (@join 10240 512 512 83 67
            (@join 10240 256 256 40 43 page40 page41)
            (@join 10752 256 256 37 30 page42 page43))
          (@join 11264 512 512 83 50
            (@join 11264 256 256 44 39 page44 page45)
            (@join 11776 256 256 30 20 page46 page47))))
      (@join 12288 2048 2048 306 232
        (@join 12288 1024 1024 155 151
          (@join 12288 512 512 71 84
            (@join 12288 256 256 31 40 page48 page49)
            (@join 12800 256 256 44 40 page50 page51))
          (@join 13312 512 512 81 70
            (@join 13312 256 256 40 41 page52 page53)
            (@join 13824 256 256 40 30 page54 page55)))
        (@join 14336 1024 1024 132 100
          (@join 14336 512 512 83 49
            (@join 14336 256 256 44 39 page56 page57)
            (@join 14848 256 256 29 20 page58 page59))
          (@join 15360 512 512 70 30
            (@join 15360 256 256 40 30 page60 page61)
            (@join 15872 256 256 20 10 page62 page63)))))

/-- Exact kernel census of the original 27-parity grammar by seven base-four run digits. -/
theorem alphabet_card : tileAlphabet.card = 2089 := (conclusions census).1

theorem numerical_deadline {n J k : ℕ} (hn : 0 < n) (h : Survives n J)
    (room : 2089^k+k ≤ J) :
    ∃ a b : ℕ, a < b ∧ b ≤ 2089^k ∧
      Collatz.Wave6.Eight.sourceKey n a k = Collatz.Wave6.Eight.sourceKey n b k ∧
      base^b*base^k < gain^b*(n+59) := by
  simpa only [alphabet_card] using
    BlockSpread.alphabet_deadline hn h (by simpa only [alphabet_card] using room)

/-- Every first center lies at least 17,208 above the start of its dyadic period.
The endpoint itself satisfies the full one-tile predicate. -/
theorem one_tile_floor {n J : ℕ} (depth : 0 < J) (hs : Survives n J) :
    17208 ≤ n%base ∧ Survives 17208 1 := (conclusions census).2 n J depth hs

end Collatz.Wave7.AlphabetCount

/-! ## Kernel dependencies of the public theorems -/
#print axioms Collatz.Wave7.Adaptive.strict_at_hit
#print axioms Collatz.Wave7.Adaptive.rank_weak
#print axioms Collatz.Wave7.Adaptive.return_drop
#print axioms Collatz.Wave7.Adaptive.timed_dyadic
#print axioms Collatz.Wave7.Adaptive.extended_terminates
#print axioms Collatz.Wave7.Adaptive.seven_firing
#print axioms Collatz.Wave7.Adaptive.rank_controls
#print axioms Collatz.Wave7.Adaptive.strict_extension
#print axioms Collatz.Wave7.Adaptive.seven_spelling_ranks
#print axioms Collatz.Wave7.Adaptive.residual_487
#print axioms Collatz.Wave7.AlphabetCount.alphabet_card
#print axioms Collatz.Wave7.AlphabetCount.numerical_deadline
#print axioms Collatz.Wave7.AlphabetCount.one_tile_floor

#print axioms Collatz.Wave7.BlockSpread.first_period_iff
#print axioms Collatz.Wave7.BlockSpread.half_period_iff
#print axioms Collatz.Wave7.BlockSpread.increasing_prefix_bound
#print axioms Collatz.Wave7.BlockSpread.order_only_deadline
#print axioms Collatz.Wave7.BlockSpread.alphabet_deadline
#print axioms Collatz.Wave7.BlockSpread.eight_seven_block_threshold
#print axioms Collatz.Wave7.BlockSpread.survivor_height_floor
#print axioms Collatz.Wave7.BlockSpread.height_floor_mono
#print axioms Collatz.Wave7.BlockSpread.growing_floor_iff_exit
#print axioms Collatz.Wave7.BlockSpread.relaxed_windows
#print axioms Collatz.Wave7.BlockSpread.relaxed_increasing_keys
#print axioms Collatz.Wave7.BlockSpread.prescribed_tiles_realized
#print axioms Collatz.Wave7.BlockSpread.representative_below_period
#print axioms Collatz.Wave7.BlockSpread.superperiod_exponent_fails
#print axioms Collatz.Wave7.BlockSpread.periodic_small_lift


#print axioms Collatz.Wave7.PeriodicApproximation.arbitrarily_small_period_fraction

#print axioms Collatz.Wave7.TileCertificates.eight_row_census
#print axioms Collatz.Wave7.TileCertificates.eight_census_on_classes
#print axioms Collatz.Wave7.TileCertificates.nine_tile_witness
#print axioms Collatz.Wave7.TileCertificates.nine_first_raw_hit
#print axioms Collatz.Wave7.TileCertificates.adjacent_gap_height
#print axioms Collatz.Wave7.TileCertificates.nine_gap_certificate
#print axioms Collatz.Wave7.TileCertificates.nine_gap_forces_height
#print axioms Collatz.Wave7.TileCertificates.nine_gap_attained_minimum
#print axioms Collatz.Wave7.TileCertificates.near_nine_witnesses
#print axioms Collatz.Wave7.TileCertificates.near_nine_first_hits
