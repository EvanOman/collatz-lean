import Collatz.Wave8.InfiniteCoreRewritingAndTiles
import Collatz.Wave8.Wave8RedTeam

/-! # Bounded odd-core excursions, overlapping keys, and depth-nine replay -/

namespace Collatz.Wave9.TileAlphabet

open Collatz.Wave5.TileHeight

/- The sorted 2,089-entry alphabet and its completeness proof are private in the
pinned Wave 8C module. Resolve their elaborated names once at this boundary. -/
open Lean in
local macro "grammar8" id:ident : term =>
  pure <| mkIdent <| (((Name.mkNum `_private.Collatz.Wave8.InfiniteCoreRewritingAndTiles 0) ++
    `Collatz.Wave8.Grammar) ++ id.getId)

def residues : List ℕ := grammar8 residues

theorem legal_residue {n : ℕ} (h : alphabetWord (sourceWord n) = true) :
    n%base ∈ residues := (grammar8 in_residues) h

theorem legal_of_mem {r : ℕ} (mem : r ∈ residues) : alphabetWord (sourceWord r) = true :=
  (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (grammar8 all_valid) r mem)).2

theorem word_mod (n : ℕ) : sourceWord (n%base) = sourceWord n := (grammar8 spell_mod) n

end Collatz.Wave9.TileAlphabet

namespace Collatz.Wave9.NineReplay

open Collatz.Wave1.AdelicSpectral
open Collatz.Wave5.TileHeight
open Collatz.Wave7.TileCertificates
open Collatz.Wave8

/-- Raw first passage below a strict threshold, including the landing value. -/
def Passage (n floor time landing : ℕ) : Prop :=
  Collatz.iter time n = landing ∧ landing < floor ∧ ∀ i < time, floor ≤ Collatz.iter i n

private def passageCheck (floor landing : ℕ) : ℕ → ℕ → Bool
  | 0, x => x == landing && decide (x < floor)
  | t+1, x => decide (floor ≤ x) && passageCheck floor landing t (Collatz.step x)

private theorem passage_sound {floor landing t n : ℕ}
    (h : passageCheck floor landing t n = true) : Passage n floor t landing := by
  induction t generalizing n with
  | zero =>
    obtain ⟨rfl, lt⟩ : n = landing ∧ n < floor := by simpa [passageCheck] using h
    exact ⟨rfl, lt, by simp⟩
  | succ t ih =>
    obtain ⟨ge,tail⟩ : floor ≤ n ∧ passageCheck floor landing t (Collatz.step n) = true := by
      simpa [passageCheck] using h
    obtain ⟨hit,lt,prev⟩ := ih tail
    refine ⟨hit, lt, ?_⟩
    rintro (_|i) hi
    · exact ge
    · exact prev i (by omega)

/-- The page partition used by the six-term scanner. -/
def pageOf (n : ℕ) : ℤ :=
  PageJoin.projectedPage (PageJoin.signedRight (PageJoin.term (134217728^8) n))

set_option maxRecDepth 24000 in
/-- Nine chronological parity masks, endpoint, failed tenth tile, and both ordinary first passages. -/
theorem page223_flight :
    NineCertificate nearSmall 147 1702515540463449983448622895614077018699666015302
      [0x7abddb8,0x775dd78,0x5bbdee8,0x7bb76e8,0x577bd78,0x5ddedd8,0x75d7778,0x7abb778,0x6dbd778] ∧
    pageOf nearSmall = 223 ∧ Passage nearSmall (2^71) 1009 1824200330684953708558 ∧
    (Collatz.iter 1783 nearSmall = 1 ∧ ∀ j < 1783, Collatz.iter j nearSmall ≠ 1) :=
  ⟨near_nine_witnesses.1, by decide +kernel, passage_sound (by decide +kernel), near_nine_first_hits.1⟩

set_option maxRecDepth 24000 in
/-- The second hit in the historical 148-bit control lies above this census. -/
theorem page211_control :
    NineCertificate nearLarge 148 2485379815610621956290159089540826153023680952546
      [0x7b75de8,0x77b5bd8,0x6f6eeb8,0x76af7b8,0x76bb7b8,0x776eb78,0x775db78,0x7babd78,0x7b6ed78] ∧
    pageOf nearLarge = 211 ∧ Passage nearLarge (2^71) 981 1970381570017183508993 ∧
    (Collatz.iter 1463 nearLarge = 1 ∧ ∀ j < 1463, Collatz.iter j nearLarge ≠ 1) :=
  ⟨near_nine_witnesses.2, by decide +kernel, passage_sound (by decide +kernel), near_nine_first_hits.2⟩

private def prefixDigit (shift residue : ℕ) : ℕ := (89232217*residue+shift) % base

private theorem prefix_digit_lift (basePoint shift q : ℕ) (zero : Nat.ModEq base (89232217*basePoint+shift) 0) :
    prefixDigit shift ((basePoint + 3^90*q)%base) = q%base := by
  let x := basePoint+3^90*q
  have lift := ((Nat.mod_modEq x base).mul_left 89232217).add_right shift
  have rearrange : 89232217*x+shift = (89232217*basePoint+shift)+(89232217*3^90)*q := by dsimp [x]; ring
  rw [rearrange] at lift
  have inv : Nat.ModEq base (89232217*3^90) 1 := by decide
  change Nat.ModEq base (89232217*(x%base)+shift) q
  simpa only [zero_add,one_mul] using lift.trans (zero.add (inv.mul_right q))

/-- All starts below the height bound in a five-tile cylinder have the form
`r+2^135*q` with `q<4096`. A finite, 2,089-entry test can isolate a sixth tile. -/
private theorem cylinder_six {n r basePoint shift digit : ℕ} (small : n < 2^147) (low : n%2^135 = r)
    (legal : alphabetWord (sourceWord (tileSource n 5)) = true)
    (center : trajectory 135 r = basePoint) (odds : oddCount 135 r = 90)
    (zero : Nat.ModEq base (89232217*basePoint+shift) 0)
    (check : TileAlphabet.residues.all (fun z => decide (4096 ≤ prefixDigit shift z ∨ prefixDigit shift z = digit))
      = true) : n = r + 2^135*digit := by
  let q := n/2^135
  have num : r + 2^135*q = n := by rw [← low]; exact Nat.mod_add_div n _
  have lift : tileSource n 5 = basePoint + 3^90*q := by
    change trajectory 135 n = _
    rw [← num, modular_periodicity,center,odds]
  rw [lift] at legal
  have options := of_decide_eq_true (List.all_eq_true.mp check _ (TileAlphabet.legal_residue legal))
  rw [prefix_digit_lift basePoint shift q zero] at options
  have short : q < 4096 := by dsimp [q]; omega
  have result : q = digit := by simp only [base] at options; omega
  exact num.symm.trans (by rw [result])

set_option maxRecDepth 10000 in
/-- Among all 4,096 lifts of this five-tile prefix, the sixth tile already
forces the page-223 witness. -/
theorem page223_cylinder {n : ℕ} (small : n < 2^147) (low : n%2^135 = 38210713251294600896604146542554767746360) :
    Survives n 9 ↔ n = nearSmall := by
  constructor
  · intro h
    exact cylinder_six (basePoint := 7656823824579590172728455249895285534241335) (shift := 25556449)
      (digit := 2809) small low (h.1 5 (by decide)) (by decide) (by decide) (by decide) (by decide +kernel)
  · rintro rfl
    exact near_nine_witnesses.1.2.2.1

end Collatz.Wave9.NineReplay

namespace Collatz.Wave9.SymbolicReturns

open Collatz.Wave1.AdelicSpectral (T trajectory)
open Collatz.Wave2.Rewriting Collatz.Wave2.Rewriting.Digit
open Collatz.Wave4.RewritingAndTiles.Matrices
open Collatz.Wave6.PrefixGuard Collatz.Wave6.ConeGuard
open Collatz.Wave7.Adaptive Collatz.Wave8.Guards
open Collatz.Wave8.RedTeam.Reentry (ClassStep)

/-- Look at the next D cores and return the first one below the entry core. -/
def firstDrop : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | D+1, entry, z =>
    let d := nextCore z
    if d < entry then some d else firstDrop D entry d

private def anchor (c : ℕ) := decide (c = 1 ∨ c = 487 ∨ c = 731)

private def descend (D : ℕ) : ℕ → ℕ → Bool
  | 0, c => anchor c
  | fuel+1, c => anchor c || (firstDrop D c c).any (descend D fuel)

/-- A recursive call uses a strictly smaller core, hence c levels suffice. -/
def accepts (D c : ℕ) := descend D c c

def permission (D n : ℕ) := accepts D (n.divMaxPow 2)

def Bounded (D h : ℕ) (u v : Word) : Prop :=
  Guarded h u v ∨ (TaggedStep 8 u v ∧ permission D (value u) = true)

private theorem odd_core_eq {c : ℕ} (odd : c % 2 = 1) : c.divMaxPow 2 = c := by
  have eqn := Nat.divMaxPow_mul_pow_padicValNat 2 c
  cases he : padicValNat 2 c with
  | zero => simpa [he] using eqn
  | succ k => rw [he,pow_succ,← Nat.mul_assoc] at eqn; omega

theorem permission_on_ray (D a c : ℕ) (odd : c%2=1) :
    permission D (2^a*c) = accepts D c := by simp [permission,odd_core_eq odd]

private theorem from_next (k n : ℕ) : trajectory (k+1) n = trajectory k (T n) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg T ih

private theorem pass_twos (a k c : ℕ) : trajectory (a+k) (2^a*c) = trajectory k c := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add,from_next,pow_succ,show 2^a*2*c = 2*(2^a*c) by ring]
    simpa [T] using ih

private abbrev Hits (n : ℕ) := ∃ k, trajectory k n = 1

private theorem lift_core {n : ℕ} (h : Hits (n.divMaxPow 2)) : Hits n := by
  obtain ⟨k,hk⟩ := h
  let a := padicValNat 2 n
  have he : 2^a*n.divMaxPow 2 = n := by
    rw [Nat.mul_comm]; exact Nat.divMaxPow_mul_pow_padicValNat 2 n
  exact ⟨a+k,he ▸ (pass_twos a k (n.divMaxPow 2)).trans hk⟩

private theorem lift_next {n : ℕ} (h : Hits (nextCore n)) : Hits n := by
  obtain ⟨k,hk⟩ := lift_core (n := T n) h
  exact ⟨k+1,(from_next k n).trans hk⟩

private theorem drop_sound {D c z d : ℕ} (hd : firstDrop D c z = some d) :
    d < c ∧ (Hits d → Hits z) := by
  induction D generalizing z with
  | zero => simp [firstDrop] at hd
  | succ D ih =>
    simp only [firstDrop] at hd
    split at hd
    · cases hd
      exact ⟨by assumption,lift_next⟩
    · obtain ⟨lt,lift⟩ := ih hd
      exact ⟨lt,fun h => lift_next (lift h)⟩

private theorem anchor_hits {c : ℕ} (ok : anchor c = true) : Hits c := by
  simp only [anchor,decide_eq_true_eq] at ok
  rcases ok with rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨90,by decide +kernel⟩
  · exact ⟨89,by decide +kernel⟩

private theorem descend_hits {D f c : ℕ} (yes : descend D f c = true) : Hits c := by
  induction f generalizing c with
  | zero => exact anchor_hits yes
  | succ f ih =>
    simp only [descend,Bool.or_eq_true] at yes
    rcases yes with ha | next
    · exact anchor_hits ha
    · cases eqn : firstDrop D c c with
      | none => simp [eqn] at next
      | some d => exact (drop_sound eqn).2 (ih (by simpa [eqn] using next))

/-- The binary test covers every Wave 8C arithmetic acceptance as soon as
one odd step is available. Its recursive rank is the entry core. -/
theorem includes_tree (D c : ℕ) (yes : tree c = true) : accepts (D+1) c = true := by
  suffices go : ∀ f z, z ≤ f → tree z = true → descend (D+1) f z = true from go c c le_rfl yes
  intro f
  induction f with
  | zero =>
    intro z hz ok
    have eqn : z = 0 := by omega
    subst z
    rw [tree] at ok
    simp [nextCore,T] at ok
  | succ f ih =>
    intro z hz ok
    by_cases atA : z = 487 ∨ z = 731
    · have ha : anchor z = true := decide_eq_true (Or.inr atA)
      simp [descend,ha]
    · rw [tree,ite_eq_right atA] at ok
      split at ok
      · rename_i lt
        have smaller := ih _ (by omega : nextCore z ≤ f) ok
        simp [descend,firstDrop,lt,smaller]
      · contradiction

private theorem bounded_sub {D h u v} (edge : Bounded D h u v) : Rewrite u v := by
  apply rewrite_iff_tagged.mpr
  rcases edge with ((((⟨j,st,_⟩ | ⟨st,_⟩) | hp) | ⟨st,_⟩) | ⟨st,_⟩) | ⟨st,_⟩
  · exact ⟨j,st⟩
  · exact ⟨_,st⟩
  · exact ⟨_,marked_prefix_tag hp⟩
  · exact ⟨_,st⟩
  · exact ⟨_,st⟩
  · exact ⟨_,st⟩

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

theorem bounded_terminates (D h : ℕ) : WellFounded (fun v u => Bounded D h u v) := by
  constructor
  intro w
  induction w using (guarded_terminates h).induction with
  | h u ih =>
    by_cases ok : permission D (value u) = true
    · obtain ⟨k,hk⟩ := lift_core (n := value u) (descend_hits ok)
      exact Subrelation.accessible (fun {_ _} e => bounded_sub e) (full_accessible k u hk)
    · constructor
      rintro v (old | ⟨_,yes⟩)
      · exact ih v old
      · contradiction

theorem new_491_ray (a : ℕ) :
    (∀ u v, Guarded 80 u v → Bounded 34 80 u v) ∧
    (∀ u v, value u = 2^a*491 → TaggedStep 8 u v → Bounded 34 80 u v) ∧
    ∃ u v, value u = 2^a*491 ∧ TaggedStep 8 u v ∧ Bounded 34 80 u v ∧ ¬Guarded 80 u v := by
  have enable (u v : Word) (e : value u = 2^a*491) (tag : TaggedStep 8 u v) :
      Bounded 34 80 u v :=
    Or.inr ⟨tag,by rw [e,permission_on_ray _ _ _ (by decide)]; decide +kernel⟩
  obtain ⟨u,v,hu,tag,miss⟩ := residual_491 a
  exact ⟨fun _ _ => Or.inl,enable,u,v,hu,tag,enable u v hu tag,miss⟩

private theorem except_bounded {D h u v} (e : Except 8 u v) : Bounded D h u v := by
  obtain ⟨j,hj,st⟩ := e
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨j,st,Or.inl hj⟩))))

/-- If the value test accepts, every full rule is available at this source.
Conversions can be exhausted to obtain one actual shortcut on a legal word path. -/
private theorem shortcut_path (D h : ℕ) (w : Word) (gt : 1 < value w)
    (yes : permission D (value w) = true) :
    ∃ v, Relation.ReflTransGen (Bounded D h) w v ∧ value v = T (value w) := by
  induction w using (measure conversionWeight).wf.induction with
  | h u ih =>
    obtain root | ⟨v,step⟩ := rewrite_progress u
    · omega
    obtain ⟨k,tag⟩ := rewrite_iff_tagged.mp step
    have allowed : Bounded D h u v := by
      by_cases e : k = 8
      · subst k; exact Or.inr ⟨tag,yes⟩
      · exact except_bounded ⟨k,e,tag⟩
    rcases rewrite_sound step with ⟨same,drop⟩ | ⟨_,next⟩
    · obtain ⟨y,path,hy⟩ := ih v drop (same.symm ▸ gt) (same.symm ▸ yes)
      exact ⟨y,path.head allowed,by rwa [same] at hy⟩
    · exact ⟨v,.single allowed,next⟩

private theorem tagged_conversion {k x y} (cv : TaggedConvert k x y) : Convert x y := by
  induction cv with
  | swap i j w => exact .swap i j w
  | leading j => exact .leading j
  | outer d _ ih => exact .outer d ih

private theorem tag8_value {x y : Word} (tag : TaggedStep 8 x y) : value y = value x := by
  cases tag with
  | convert cv => exact (conversion_sound (tagged_conversion cv)).1

/-- For positive delay the old tree condition is redundant in the complete
blocked-firing test. The other spelling-dependent permissions are retained. -/
theorem blocked_iff (D a c : ℕ) (odd : c%2=1) :
    (∃ u v, value u = 2^a*c ∧ TaggedStep 8 u v ∧ ¬Bounded (D+1) 80 u v) ↔
    c%3 ≠ 0 ∧ ¬InCone c ∧ timed 80 c = none ∧ accepts (D+1) c = false := by
  have ray := permission_on_ray (D+1) a c odd
  constructor
  · rintro ⟨u,v,hu,tag,miss⟩
    obtain ⟨mod3,cone,time,_⟩ := (blocked_firing_80_iff a c odd).mp
      ⟨u,v,hu,tag,fun st => miss (Or.inl st)⟩
    refine ⟨mod3,cone,time,?_⟩
    cases ha : accepts (D+1) c with
    | false => rfl
    | true => exact (miss (Or.inr ⟨tag,hu.symm ▸ ray.trans ha⟩)).elim
  · rintro ⟨mod3,cone,time,reject⟩
    have noTree : tree c = false := by
      cases ht : tree c with
      | false => rfl
      | true => rw [includes_tree D c ht] at reject; contradiction
    obtain ⟨u,v,hu,tag,miss⟩ := (blocked_firing_80_iff a c odd).mpr ⟨mod3,cone,time,noTree⟩
    refine ⟨u,v,hu,tag,?_⟩
    rintro (old | ⟨_,yes⟩)
    · exact miss old
    · rw [hu,ray,reject] at yes; contradiction

private theorem no_cone_three {c : ℕ} (three : c%4 = 3) : ¬InCone c := by
  rintro ⟨b,k,z,he,hz,cert⟩
  have same := congrArg (fun n : ℕ => n.divMaxPow 2) he
  simp only [Nat.divMaxPow_base_pow_mul (by decide : 2≠0),odd_core_eq hz,
    odd_core_eq (by omega : c%2=1)] at same
  subst z
  cases k with
  | zero => norm_num at cert
  | succ k => rw [pow_succ] at cert; omega

private theorem no_smaller_residual (c : ℕ) (lo : 491<c) (hi : c<703) (odd : c%2=1)
    (nz : c%3 ≠ 0) (miss : timed 80 c = none) : accepts 34 c = true := by
  have census : ∀ i : Fin 211,
      (492+i.val)%2=1 → (492+i.val)%3 ≠ 0 → timed 80 (492+i.val) = none →
        accepts 34 (492+i.val) = true := by decide +kernel
  let i : Fin 211 := ⟨c-492,by omega⟩
  have eqn : 492+i.val = c := by dsimp [i]; omega
  have control := census i
  rw [eqn] at control
  exact control odd nz miss

/-- The first residual odd core strictly beyond 491 is 703. This quantifies
over every dyadic exponent and distinguishes blocked firings from terminal words. -/
theorem next_residual (a : ℕ) :
    (∃ u v, value u = 2^a*703 ∧ TaggedStep 8 u v ∧ ¬Bounded 34 80 u v) ∧
    (∀ c, 491 < c → c < 703 → c%2=1 → ∀ u v,
      value u = 2^a*c → TaggedStep 8 u v → Bounded 34 80 u v) := by
  constructor
  · exact (blocked_iff 33 a 703 (by decide)).mpr
      ⟨by decide,no_cone_three (by decide),by decide +kernel,by decide +kernel⟩
  · intro c lo hi odd u v hu tag
    by_contra blocked
    obtain ⟨nz,_,miss,reject⟩ := (blocked_iff 33 a c odd).mp ⟨u,v,hu,tag,blocked⟩
    rw [no_smaller_residual c lo hi odd nz miss] at reject
    contradiction


/-- An all-ternary word with most significant digit zero. Digits in Words
are stored least significant first. -/
def wall : List (Fin 3) → Word
  | [] => [ter 0]
  | d :: ds => ter d :: wall ds

private theorem wall_tag (ds : List (Fin 3)) :
    ∃ v, TaggedConvert 8 (wall ds) v := by
  induction ds with
  | nil => exact ⟨_,.leading 0⟩
  | cons d ds ih =>
    obtain ⟨v,cv⟩ := ih
    exact ⟨_,.outer _ cv⟩

private theorem wall_only {ds k v} (st : TaggedStep k (wall ds) v) : k=8 := by
  have cv (xs : List (Fin 3)) {j y} (e : TaggedConvert j (wall xs) y) : j=8 := by
    induction xs generalizing y with
    | nil =>
      change TaggedConvert j [ter 0] y at e
      cases e with
      | leading _ => rfl
      | outer _ z => cases z
    | cons d ds ih =>
      cases ds with
      | nil =>
        change TaggedConvert j [ter d,ter 0] y at e
        cases e with
        | outer _ z => exact ih z
      | cons f fs =>
        change TaggedConvert j (ter d :: ter f :: wall fs) y at e
        cases e with
        | outer _ z => exact ih z
  cases ds with
  | nil =>
    change TaggedStep k [ter 0] v at st
    cases st with
    | convert z => exact cv [] z
  | cons d ds =>
    change TaggedStep k (ter d :: wall ds) v at st
    cases st with
    | convert z => exact cv (d::ds) z

private theorem binary_absent (ds : List (Fin 3)) : bin 0 ∉ wall ds := by
  induction ds with
  | nil => simp [wall]
  | cons d ds ih => simp [wall,ih]

private theorem pure_or_conversion (d : Fin 3) (w : Word) :
    (∃ ds, ter d :: w = wall ds) ∨
    ∃ k v, k ≠ 8 ∧ TaggedConvert k (ter d :: w) v := by
  induction w generalizing d with
  | nil =>
    by_cases h : d = 0
    · subst d; exact Or.inl ⟨[],rfl⟩
    · exact Or.inr ⟨_,_,by have hn : d.val ≠ 0 := fun e => h (Fin.ext e); omega,.leading d⟩
  | cons x w ih =>
    cases x with
    | bin b => exact Or.inr ⟨_,_,by have := b.isLt; have := d.isLt; omega,.swap b d w⟩
    | ter f =>
      rcases ih f with ⟨ds,eqn⟩ | ⟨k,v,nz,cv⟩
      · exact Or.inl ⟨d::ds,congrArg (ter d :: ·) eqn⟩
      · exact Or.inr ⟨_,_,nz,.outer _ cv⟩

/-- Numeric permissions whose simultaneous failure is needed on an all-ternary wall. -/
def rejected (D h n : ℕ) : Prop :=
  n%3 ≠ 0 ∧ ¬InCone n ∧ timed h n = none ∧ permission D n = false

private theorem wall_terminal_iff (D h : ℕ) (ds : List (Fin 3)) :
    (∀ v, ¬Bounded (D+1) h (wall ds) v) ↔ rejected (D+1) h (value (wall ds)) := by
  obtain ⟨v,cv⟩ := wall_tag ds
  have tag : TaggedStep 8 (wall ds) v := .convert cv
  constructor
  · intro stop
    refine ⟨fun m => stop v (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨8,tag,Or.inr m⟩))))),
      fun c => stop v (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨tag,c⟩))))),?_,?_⟩
    · cases e : timed h (value (wall ds)) with
      | none => rfl
      | some t => exact (stop v (Or.inl (Or.inl (Or.inr ⟨tag,by simp [e]⟩)))).elim
    · cases e : permission (D+1) (value (wall ds)) with
      | false => rfl
      | true => exact (stop v (Or.inr ⟨tag,e⟩)).elim
  · rintro ⟨nz,cone,noTime,noGuard⟩ y
    rintro (((((⟨j,st,other|div3⟩ | ⟨_,ic⟩) | ⟨p,he,_⟩) | ⟨_,ht⟩) | ⟨_,old⟩) | ⟨_,fresh⟩)
    · exact other (wall_only st)
    · exact nz div3
    · exact cone ic
    · have mem : bin 0 ∈ wall ds := by rw [he]; simp
      exact binary_absent ds mem
    · simp [noTime] at ht
    · exact Bool.noConfusion ((includes_tree D _ old).symm.trans noGuard)
    · exact Bool.noConfusion (fresh.symm.trans noGuard)

/-- Exact spelling classification. Every nonempty terminal word has only ternary digits,
its leading digit is zero, and its value fails all four arithmetic permissions. -/
theorem terminal_iff (D h : ℕ) (w : Word) :
    (∀ v, ¬Bounded (D+1) h w v) ↔
      w = [] ∨ (∃ ds, w = wall ds ∧ rejected (D+1) h (value w)) := by
  constructor
  · intro stop
    cases w with
    | nil => exact Or.inl rfl
    | cons d w =>
      cases d with
      | bin b =>
        fin_cases b
        · exact (stop _ (except_bounded ⟨0,by decide,.even w⟩)).elim
        · exact (stop _ (except_bounded ⟨1,by decide,.odd w⟩)).elim
      | ter f =>
        rcases pure_or_conversion f w with ⟨ds,eqn⟩ | ⟨k,v,nz,cv⟩
        · rw [eqn] at stop ⊢
          exact Or.inr ⟨ds,rfl,(wall_terminal_iff D h ds).mp stop⟩
        · exact (stop v (except_bounded ⟨k,nz,.convert cv⟩)).elim
  · rintro (rfl | ⟨ds,rfl,miss⟩)
    · intro v edge
      have st := bounded_sub edge
      cases st with
      | convert hc => cases hc
    · exact (wall_terminal_iff D h ds).mpr miss

/-- These are exactly the integer intervals representable by terminal-shaped words. -/
theorem wall_values (k n : ℕ) :
    (∃ ds, ds.length = k ∧ value (wall ds) = n) ↔ 3*3^k ≤ n ∧ n < 4*3^k := by
  induction k generalizing n with
  | zero =>
    constructor
    · rintro ⟨ds,h,e⟩
      have hz : ds = [] := List.length_eq_zero_iff.mp h
      subst ds
      change 3 = n at e
      omega
    · intro h
      have e : 3 = n := by norm_num at h; omega
      exact ⟨[],rfl,e⟩
  | succ k ih =>
    simp only [pow_succ]
    constructor
    · rintro ⟨ds,h,e⟩
      cases ds with
      | nil => simp at h
      | cons d ds =>
        have bs := (ih (value (wall ds))).mp ⟨ds,by simpa using h,rfl⟩
        change 3*value (wall ds)+d.val = n at e
        have := d.isLt
        omega
    · intro h
      have bs : 3*3^k ≤ n/3 ∧ n/3 < 4*3^k := by omega
      obtain ⟨ds,hk,eqn⟩ := (ih (n/3)).mpr bs
      let d : Fin 3 := ⟨n%3,by omega⟩
      refine ⟨d::ds,by simp [hk],?_⟩
      change 3*value (wall ds) + n%3 = n
      rw [eqn]
      omega

/-- Unconditional termination leaves precisely this capture obligation on an explicit
union of base-three intervals, for every positive excursion bound and every allowance. -/
theorem terminal_capture_iff (D h : ℕ) :
    Conjecture ↔ ∀ k n, 3*3^k ≤ n → n < 4*3^k → rejected (D+1) h n →
      ∃ j, iter j n = 1 := by
  have eqn := Wave8.RedTeam.Reentry.conjecture_iff_termination_and_terminal_capture
    (Bounded (D+1) h) (fun e => bounded_sub e)
  constructor
  · intro hc k n lo _ _
    exact hc n ((by positivity : 0 < 3 * (3:ℕ)^k).trans_le lo)
  · intro cert
    apply eqn.mpr
    refine ⟨bounded_terminates _ _,?_⟩
    intro w stop
    rcases (terminal_iff D h w).mp stop with rfl | ⟨ds,rfl,reject⟩
    · exact ⟨0,rfl⟩
    · obtain ⟨lo,hi⟩ := (wall_values ds.length (value (wall ds))).mp ⟨ds,rfl,rfl⟩
      exact cert _ _ lo hi reject

/-- At delay 34 every spelling of the Wave 8D wall has a successor. At delay 63
the actual 174761 firing and its unmarked continuation are available together. -/
theorem wall_reopened :
    firstDrop 3 57395627 57395627 = some 48427561 ∧
    permission 14 57395627 = false ∧ permission 15 57395627 = true ∧
    permission 34 174761 = false ∧
    (∀ w : Word, value w = 57395627 → ∃ v, Bounded 34 80 w v) ∧
    ∃ u s w v : Word, value u = 174761 ∧ TaggedStep 8 u s ∧ Bounded 63 80 u s ∧
      Relation.ReflTransGen (Bounded 63 80) s w ∧ value w = 57395627 ∧
      (∀ y, ¬ClassStep 80 w y) ∧ Bounded 63 80 w v := by
  have unblocked (D : ℕ) (ok : permission (D+1) 57395627 = true)
      (w : Word) (he : value w = 57395627) : ∃ v, Bounded (D+1) 80 w v := by
    by_contra! stop
    rcases (terminal_iff D 80 w).mp stop with rfl | ⟨_,_,_,_,_,fail⟩
    · contradiction
    · rw [he,ok] at fail; contradiction
  obtain ⟨u,s,w,hu,_,tag,_,path,hw,stop,_⟩ :=
    Wave8.RedTeam.Reentry.marked_start_reaches_blocked_word
  obtain ⟨v,edge⟩ := unblocked 62 (by decide +kernel) w hw
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    unblocked 33 (by decide +kernel),u,s,w,v,hu,tag,Or.inr ⟨tag,?_⟩,
    Relation.ReflTransGen.mono (fun _ _ e => except_bounded e) _ _ path,hw,stop,edge⟩
  rw [hu]
  decide +kernel


private theorem drop_persists {a b c z d : ℕ} (le : a ≤ b) (h : firstDrop a c z = some d) :
    firstDrop b c z = some d := by
  induction a generalizing b z with
  | zero => simp [firstDrop] at h
  | succ a ih =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
    simp only [firstDrop] at h ⊢
    split at h
    · rename_i hc
      rw [ite_eq_left hc]
      exact h
    · rename_i hc
      rw [ite_eq_right hc]
      exact ih (by omega) h

private theorem accepts_mono {a b c : ℕ} (le : a ≤ b) :
    accepts a c = true → accepts b c = true := by
  suffices ∀ f z, descend a f z = true → descend b f z = true from this c c
  intro f
  induction f with
  | zero => exact fun _ h => h
  | succ f ih =>
    intro z
    simp only [descend,Bool.or_eq_true]
    rintro (hit | h)
    · exact Or.inl hit
    · right
      cases e : firstDrop a z z with
      | none => simp [e] at h
      | some d =>
        simpa [drop_persists le e] using ih d (by simpa [e] using h)

private theorem threshold {r c : ℕ} (no : accepts r c = false) (yes : accepts (r+1) c = true)
    (D : ℕ) : accepts D c = true ↔ r+1 ≤ D := by
  constructor
  · intro h
    by_contra! small
    have := accepts_mono (show D ≤ r by omega) h
    rw [no] at this
    contradiction
  · exact fun le => accepts_mono le yes

/-- Exact minimum lookahead for both marked sources, the new ray, the old terminal
word, and the source of the path leading to it. -/
theorem sharp_delays (D : ℕ) :
    (accepts D 25 = true ↔ 3 ≤ D) ∧ (accepts D 29 = true ↔ 3 ≤ D) ∧
    (accepts D 491 = true ↔ 34 ≤ D) ∧ (accepts D 57395627 = true ↔ 15 ≤ D) ∧
    (accepts D 174761 = true ↔ 63 ≤ D) := by
  exact ⟨threshold (r := 2) (by decide +kernel) (by decide +kernel) D,
    threshold (r := 2) (by decide +kernel) (by decide +kernel) D,
    threshold (r := 33) (by decide +kernel) (by decide +kernel) D,
    threshold (r := 14) (by decide +kernel) (by decide +kernel) D,
    threshold (r := 62) (by decide +kernel) (by decide +kernel) D⟩

/-- At every delay of at least three, the genuine marked return admits both firings
and continues to a word of value 11. -/
theorem marked_25_to_29 (h D : ℕ) (delay : 3 ≤ D) :
    firstDrop 2 19 19 = some 11 ∧ nextCore 25 = 19 ∧ nextCore 19 = 29 ∧ nextCore 29 = 11 ∧
    ∃ u v x y, value u = 25 ∧ value x = 29 ∧ TaggedStep 8 u v ∧ Bounded D h u v ∧
      Relation.ReflTransGen (Bounded D h) v x ∧ TaggedStep 8 x y ∧ Bounded D h x y ∧
      ∃ z, Relation.ReflTransGen (Bounded D h) y z ∧ value z = 11 := by
  have allow (z : ℕ) (hz : permission 3 z = true) : permission D z = true := accepts_mono delay hz
  obtain ⟨u,v,x,y,t₁,path,t₂,hu,hx,_⟩ := increasing_marked_return
  have hy := (tag8_value t₂).trans hx
  obtain ⟨u₁,p₁,e₁⟩ := shortcut_path D h y (by omega) (by rw [hy]; apply allow; decide +kernel)
  rw [hy] at e₁
  change value u₁ = 44 at e₁
  obtain ⟨u₂,p₂,e₂⟩ := shortcut_path D h u₁ (by omega) (by rw [e₁]; apply allow; decide +kernel)
  rw [e₁] at e₂
  change value u₂ = 22 at e₂
  obtain ⟨z,p₃,e₃⟩ := shortcut_path D h u₂ (by omega) (by rw [e₂]; apply allow; decide +kernel)
  rw [e₂] at e₃
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,u,v,x,y,hu,hx,t₁,
    Or.inr ⟨t₁,hu.symm ▸ (allow 25 (by decide +kernel))⟩,
    Relation.ReflTransGen.mono (fun _ _ e => except_bounded e) _ _ path,t₂,
    Or.inr ⟨t₂,hx.symm ▸ (allow 29 (by decide +kernel))⟩,z,p₁.trans (p₂.trans p₃),e₃⟩

end Collatz.Wave9.SymbolicReturns

namespace Collatz.Wave9.SymbolicReturns

open Collatz.Wave2.Rewriting Collatz.Wave4.RewritingAndTiles.Matrices
open Collatz.Wave6.PrefixGuard Collatz.Wave6.ConeGuard Collatz.Wave7.Adaptive

/-- Five doublings suffice to reach the range of a most-significant ternary zero,
starting from any positive value. -/
theorem wall_interval_in_five {n : ℕ} (pos : 0 < n) :
    ∃ j k : ℕ, 1 ≤ j ∧ j ≤ 5 ∧ 3*3^k ≤ 2^j*n ∧ 2^j*n < 4*3^k := by
  let k := Nat.log 3 n
  have lo : 3^k ≤ n := Nat.pow_log_le_self 3 (by omega)
  have hi : n < 3^k*3 := by simpa [k,pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 3) n
  by_cases h₁ : 8*n < 9*3^k
  · exact ⟨5,k+2,by decide,by decide,by simp only [pow_succ]; omega,by simp only [pow_succ]; omega⟩
  by_cases h₂ : 2*n < 3*3^k
  · exact ⟨3,k+1,by decide,by decide,by simp only [pow_succ]; omega,by simp only [pow_succ]; omega⟩
  by_cases h₃ : n < 2*3^k
  · exact ⟨1,k,by decide,by decide,by omega,by omega⟩
  by_cases h₄ : 4*n < 9*3^k
  · exact ⟨4,k+2,by decide,by decide,by simp only [pow_succ]; omega,by simp only [pow_succ]; omega⟩
  exact ⟨2,k+1,by decide,by decide,by simp only [pow_succ]; omega,by simp only [pow_succ]; omega⟩

private theorem rejected_of_blocked {D h u v} (t : TaggedStep 8 u v)
    (no : ¬Bounded D h u v) : rejected D h (value u) := by
  refine ⟨fun mod3 => no (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨8,t,Or.inr mod3⟩))))),
    fun cone => no (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨t,cone⟩))))),?_,?_⟩
  · cases e : timed h (value u) with
    | none => rfl
    | some k => exact (no (Or.inl (Or.inl (Or.inr ⟨t,by simp [e]⟩)))).elim
  · cases e : permission D (value u) with
    | false => rfl
    | true => exact (no (Or.inr ⟨t,e⟩)).elim

/-- Every residual odd ray at allowance 80 has actual terminal spellings within
the next five exponents of every starting exponent. -/
theorem terminal_in_next_five (D a c : ℕ) (odd : c%2=1)
    (blocked : ∃ u v, value u = c ∧ TaggedStep 8 u v ∧ ¬Bounded (D+1) 80 u v) :
    ∃ j, 1 ≤ j ∧ j ≤ 5 ∧ ∃ w : Word,
      value w = 2^(a+j)*c ∧ ∀ v, ¬Bounded (D+1) 80 w v := by
  have ray := (blocked_iff D 0 c odd).mp (by simpa using blocked)
  have pos : 0 < c := by omega
  obtain ⟨j,k,jlo,jhi,hlo,hhi⟩ := wall_interval_in_five (n := 2^a*c) (by positivity)
  have eqn : 2^j*(2^a*c) = 2^(a+j)*c := by rw [pow_add]; ring
  rw [eqn] at hlo hhi
  obtain ⟨ds,_,hn⟩ := (wall_values k _).mpr ⟨hlo,hhi⟩
  obtain ⟨u,v,hu,tag,miss⟩ := (blocked_iff D (a+j) c odd).mpr ray
  refine ⟨j,jlo,jhi,wall ds,hn,(terminal_iff D _ _).mpr (Or.inr ⟨ds,rfl,?_⟩)⟩
  rw [hn,← hu]
  exact rejected_of_blocked tag miss

end Collatz.Wave9.SymbolicReturns

namespace Collatz.Wave9.SymbolicReturns

open Collatz.Wave2.Rewriting Collatz.Wave4.RewritingAndTiles.Matrices
open Collatz.Wave6.ConeGuard Collatz.Wave7.Adaptive

private theorem reject937 : rejected 34 80 937 := by
  refine ⟨by decide,?_,by decide +kernel,by decide +kernel⟩
  rintro ⟨b,k,z,e,odd,hz⟩
  have same := congrArg (fun n : ℕ => n.divMaxPow 2) e
  simp only [Nat.divMaxPow_base_pow_mul (by decide : 2 ≠ 0),odd_core_eq odd] at same
  have ez : z = 937 := same.symm.trans (odd_core_eq (by decide : 937%2=1))
  subst z
  by_cases small : k ≤ 10
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) small
    omega
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 11 ≤ k by omega)
    omega

set_option maxRecDepth 16000 in
/-- The least value of any nonempty terminal at delay 34 and allowance 80.
It gives a smaller terminal-capture test than the earlier 57,395,627 wall. -/
theorem least_terminal_937 :
    (∃ w : Word, value w = 937 ∧ ∀ v, ¬Bounded 34 80 w v) ∧
    (∀ w : Word, w ≠ [] → (∀ v, ¬Bounded 34 80 w v) → 937 ≤ value w) ∧
    Collatz.iter 173 937 = 1 := by
  let eligible := fun n : ℕ => n = 3 ∨ (9 ≤ n ∧ n < 12) ∨ (27 ≤ n ∧ n < 36) ∨
    (81 ≤ n ∧ n < 108) ∨ (243 ≤ n ∧ n < 324) ∨ 729 ≤ n
  have small : ∀ i : Fin 937, eligible i.val →
      i.val%3=0 ∨ (timed 80 i.val).isSome = true ∨ permission 34 i.val = true := by
    dsimp only [eligible]
    decide +kernel
  obtain ⟨ds,_,he⟩ := (wall_values 5 937).mpr (by decide)
  refine ⟨⟨wall ds,he,(terminal_iff 33 80 _).mpr (Or.inr ⟨ds,rfl,by rw [he]; exact reject937⟩)⟩,?_,?_⟩
  · intro w ne stop
    obtain h | ⟨s,rfl,reject⟩ := (terminal_iff 33 80 _).mp stop
    · contradiction
    obtain ⟨lo,hi⟩ := (wall_values s.length (value (wall s))).mp ⟨s,rfl,rfl⟩
    by_contra! lt
    have len : s.length < 6 := by
      by_contra! big
      have := Nat.pow_le_pow_right (by decide : 0 < 3) big
      omega
    have el : eligible (value (wall s)) := by
      dsimp only [eligible]
      generalize hs : s.length = k at lo hi len
      interval_cases k <;> norm_num1 at lo hi <;> omega
    obtain h|h|h := small ⟨_,lt⟩ el
    · exact reject.1 h
    · rw [reject.2.2.1] at h; contradiction
    · rw [reject.2.2.2] at h; contradiction
  · decide +kernel

/-- The smallest terminal and the next blocked ray share the same obstruction.
The very first odd update from 937 reaches 703. -/
theorem threshold_937_703 (D : ℕ) :
    Collatz.Wave8.Guards.nextCore 937 = 703 ∧ firstDrop 51 703 703 = some 157 ∧
    (accepts D 937 = true ↔ 51 ≤ D) ∧ (accepts D 703 = true ↔ 51 ≤ D) :=
  ⟨by decide +kernel,by decide +kernel,
    threshold (r := 50) (by decide +kernel) (by decide +kernel) D,
    threshold (r := 50) (by decide +kernel) (by decide +kernel) D⟩

end Collatz.Wave9.SymbolicReturns

namespace Collatz.Wave9.Overlap

open Collatz.Wave1.AdelicSpectral (offset)
open Collatz.Wave5.TileHeight
open Collatz.Wave6.TileSpacing
open Collatz.Wave6.Eight (sourceKey)
open Collatz.Wave8.Grammar (TileChecks survives_of_tile_checks)

/-- Chronological, consecutive complete blocks, with the last key at position `t`.
The list records their canonical representatives in the dyadic period. -/
def runKeys (n start k t : ℕ) : List ℕ :=
  (List.range (t+1)).map fun j => tileSource n (start+j) % base^k

theorem runKeys_eq {n J start k t : ℕ} (hp : 0 < n) (hs : Survives n J)
    (room : start+t+k ≤ J) :
    runKeys n start k t = (List.range (t+1)).map fun j => sourceKey n (start+j) k := by
  apply List.map_congr_left
  intro j hj
  have := List.mem_range.mp hj
  exact (block_key_at (survivor_segment hp hs) (start+j) k (by omega)).symm

/-- A block has an executable affine key. The multiplier `w` is the additive
negative of the inverse of the powered gain, modulo its period. -/
theorem key_from_offset {n J a k w : ℕ} (hp : 0 < n) (hs : Survives n J)
    (room : a+k ≤ J) (inv : Nat.ModEq (base^k) (w*gain^k+1) 0) :
    sourceKey n a k =
      w * blockOffset (fun j => offset 27 (tileSource n j)) a k % (base^k) := by
  let x := tileSource n a
  let C := blockOffset (fun j => offset 27 (tileSource n j)) a k
  have seg := survivor_segment hp hs
  have cancel : Nat.ModEq (base^k) (gain^k*x+C) 0 := by
    change Nat.ModEq (base^k) (gain^k*tileSource n a+blockOffset _ a k) 0
    rw [← block_identity seg a k room]
    exact (dvd_mul_right _ _).modEq_zero_nat
  have l := (cancel.mul_left w).add_right x
  have r := (inv.mul_right x).add_right (w*C)
  have equal : w*(gain^k*x+C)+x = (w*gain^k+1)*x+w*C := by ring
  rw [equal] at l
  simp only [Nat.mul_zero,Nat.zero_mul,Nat.zero_add] at l r
  exact (block_key_at seg a k room).trans (l.symm.trans r)

/-- Necessary height cost of a span at a specified position on a genuine path. -/
theorem height_of_span {n J a k t s : ℕ} (hp : 0 < n) (hs : Survives n J)
    (room : a+t+k ≤ J) (gap : sourceKey n a k+s ≤ sourceKey n (a+t) k) :
    base^(a+t)*(sourceKey n a k+s) ≤ gain^(a+t)*(n+59) := by
  have seg := survivor_segment hp hs
  have e : sourceKey n (a+t) k = tileSource n (a+t) % base^k := block_key_at seg _ _ room
  have small := gap.trans (e.le.trans (Nat.mod_le ..))
  exact (Nat.mul_le_mul_left _ small).trans (seg.envelope (a+t) (by omega))

set_option maxRecDepth 12000 in
/-- Actual parity, affine, trit and common-window checks for each attaining path.
The four lists give all overlapping keys in chronological order. -/
theorem overlap_witnesses :
    (Survives 220921936492389418242819463068376 4 ∧
      runKeys 220921936492389418242819463068376 0 2 2 =
      [5790201681558232, 5790202510982456, 5790204770904024]) ∧
    (Survives 13350287025512824429180710492508300289848 5 ∧
      runKeys 13350287025512824429180710492508300289848 0 2 3 =
      [14099279215896376, 14099281531435736, 14099293718184504, 14099324868795336]) ∧
    (Survives 41429874423938790236714187472170364262360 5 ∧
      runKeys 41429874423938790236714187472170364262360 0 3 2 =
      [1307368864572315090638808, 1307368873187503471072472, 1307368916069708528246328]) ∧
    (Survives 2772683122371021821866378011280993390383134511832 6 ∧
      runKeys 2772683122371021821866378011280993390383134511832 0 3 3 =
      [1549763780510026230502104, 1549764251680904360208184,
       1549764440783311589664056, 1549764500240083356229448]) := by
  exact ⟨⟨survives_of_tile_checks (by decide +kernel), by decide +kernel⟩,
    ⟨survives_of_tile_checks (by decide +kernel), by decide +kernel⟩,
    ⟨survives_of_tile_checks (by decide +kernel), by decide +kernel⟩,
    ⟨survives_of_tile_checks (by decide +kernel), by decide +kernel⟩⟩

/-- List all strictly increasing runs with their starting index and their total span. -/
def increasingSpans (n J k t : ℕ) : List (ℕ × ℕ) :=
  ((List.range (J+1-(t+k))).filter fun i => (List.range t).all fun j =>
    decide (tileSource n (i+j) % base^k < tileSource n (i+j+1) % base^k)).map fun i =>
      (i, tileSource n (i+t) % base^k - tileSource n i % base^k)

private def benchmark (n J : ℕ) := [(2,2), (2,3), (3,2), (3,3)].map
  fun p : ℕ × ℕ => increasingSpans n J p.1 p.2

set_option maxRecDepth 18000 in
/-- Complete increasing-run census on the three previously published seeds;
an empty list means that no run has the required length. -/
theorem benchmark_spans :
    benchmark Collatz.Wave5.TileHeight.sevenSeed 7 =
      [[(3,7848250209621376)],[],[(1,1748539969378299435785248)],[]] ∧
    benchmark Collatz.Wave6.Eight.seed 8 = [[],[],[],[]] ∧
    benchmark Collatz.Wave7.TileCertificates.nearSmall 9 =
      [[(1,7697957566466768),(4,13639033669262848)],[],[(3,685621762198331014362768)],[]] := by
  decide +kernel

end Collatz.Wave9.Overlap

namespace Collatz.Wave9.Overlap

open Collatz.Wave1.AdelicSpectral (offset cylinder_lift affine_numerator trajectory oddCount bit)
open Collatz.Wave5.TileHeight

private def cost (r : ℕ) : ℕ := base*trajectory 27 r - gain*r

private theorem count18 {n : ℕ} (h : alphabetWord (sourceWord n)=true) : oddCount 27 n=18 := by
  simp only [alphabetWord,Bool.and_eq_true,beq_iff_eq] at h
  have counts (m : ℕ) : ((List.range m).map (fun i => bit i n)).count true = oddCount m n := by
    induction m with
    | zero => rfl
    | succ i ih =>
      rw [List.range_succ,List.map_append,List.count_append,ih]
      by_cases ev : trajectory i n%2=0
      · simp [oddCount,bit,ev]
      · have od : trajectory i n%2=1 := by omega
        simp [oddCount,bit,od]
  rw [← counts]
  exact h.1.1.1.2

private theorem cost_eq {n : ℕ} (h : alphabetWord (sourceWord n)=true) : cost n=offset 27 n := by
  have idn:=affine_numerator 27 n
  rw [count18 h] at idn
  change base*trajectory 27 n = gain*n+offset 27 n at idn
  simp [cost,idn]

/-- Full legal alphabet in the order of the 2,089 Wave 8C source residues. -/
def alphabetOffsets := TileAlphabet.residues.map cost

private theorem offset_lift (k r q : ℕ) :
    offset k (r+2^k*q) = offset k r := by
  have ⟨co,tr⟩ := cylinder_lift k r q
  have h := affine_numerator k (r+2^k*q)
  rw [co,tr] at h
  nlinarith only [h,affine_numerator k r]

/-- Completeness transfers from the source residues because their affine
offset depends only on the 27-bit parity cylinder. -/
theorem offsets_complete {n : ℕ} (hn : alphabetWord (sourceWord n) = true) :
    offset 27 n ∈ alphabetOffsets := by
  refine List.mem_map.mpr ⟨n%base,TileAlphabet.legal_residue hn,?_⟩
  have hw : alphabetWord (sourceWord (n%base))=true := by rwa [TileAlphabet.word_mod n]
  rw [cost_eq hw]
  have h := offset_lift 27 (n%base) (n/base)
  change offset 27 (n%base+base*(n/base)) = _ at h
  rw [Nat.mod_add_div] at h
  exact h.symm

end Collatz.Wave9.Overlap

namespace Collatz.Wave9.Overlap

open Collatz.Wave1.AdelicSpectral (offset)
open Collatz.Wave5.TileHeight
open Collatz.Wave6.Eight (sourceKey)

/-- Canonical three-tile key as an integer expression in three consecutive offsets. -/
def key3 (a b c : ℕ) : ℕ :=
  31470431377182666710615 * (gain*(gain*a+base*b)+base^2*c) % base^3

private theorem key3_at {n J p : ℕ} (hp : 0 < n) (hs : Survives n J) (room : p+3 ≤ J) :
    let c := fun i => offset 27 (tileSource n i)
    sourceKey n p 3 = key3 (c p) (c (p+1)) (c (p+2)) := by
  dsimp only
  rw [key_from_offset hp hs room (w := 31470431377182666710615) (by decide)]
  simp [key3,blockOffset]

/-- A finite alphabet checker. `four` selects four consecutive keys instead of three.
The two early exits exclude prefixes which have already spent the full span. -/
def check3 (A : List ℕ) (four : Bool) (D : ℕ) : Bool :=
  A.all fun a => A.all fun b => A.all fun c => A.all fun d =>
    let x := key3 a b c
    let y := key3 b c d
    decide (y ≤ x ∨ x+D ≤ y) || A.all fun e =>
      let z := key3 c d e
      decide (z ≤ y ∨ x+D ≤ z) ||
        (four && A.all fun f => decide (key3 d e f ≤ z ∨ x+D ≤ key3 d e f))

private theorem read3 {A : List ℕ} {four : Bool} {D a b c d : ℕ}
    (h : check3 A four D = true) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) :
    (key3 b c d ≤ key3 a b c ∨ key3 a b c+D ≤ key3 b c d) ∨
      ∀ e ∈ A, (key3 c d e ≤ key3 b c d ∨ key3 a b c+D ≤ key3 c d e) ∨
        (four = true ∧ ∀ f ∈ A, key3 d e f ≤ key3 c d e ∨ key3 a b c+D ≤ key3 d e f) := by
  simp only [check3,List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h a ha b hb c hc d hd

/-- A successful finite check bounds every corresponding run on every positive survivor,
at any path position. The alphabet may be enlarged without changing the statement. -/
theorem check3_sound {A : List ℕ} {D n J p : ℕ} (hp : 0 < n) (hs : Survives n J) :
    (check3 A false D = true → p+5 ≤ J →
      (∀ j < 5, offset 27 (tileSource n (p+j)) ∈ A) →
      sourceKey n p 3 < sourceKey n (p+1) 3 →
      sourceKey n (p+1) 3 < sourceKey n (p+2) 3 →
      sourceKey n p 3+D ≤ sourceKey n (p+2) 3) ∧
    (check3 A true D = true → p+6 ≤ J →
      (∀ j < 6, offset 27 (tileSource n (p+j)) ∈ A) →
      sourceKey n p 3 < sourceKey n (p+1) 3 →
      sourceKey n (p+1) 3 < sourceKey n (p+2) 3 →
      sourceKey n (p+2) 3 < sourceKey n (p+3) 3 →
      sourceKey n p 3+D ≤ sourceKey n (p+3) 3) := by
  let c := fun j => offset 27 (tileSource n (p+j))
  let K := fun i => key3 (c i) (c (i+1)) (c (i+2))
  have keys (j : ℕ) (room : p+j+3 ≤ J) : sourceKey n (p+j) 3 = K j := by
    simpa only [K,c,Nat.add_assoc] using @key3_at n J (p+j) hp hs room
  constructor
  · intro ok room mem xy yz
    change sourceKey n (p+0) 3 < _ at xy
    change sourceKey n (p+0) 3+D ≤ _
    rw [keys 0 (by omega),keys 1 (by omega)] at xy
    rw [keys 1 (by omega),keys 2 (by omega)] at yz
    rw [keys 0 (by omega),keys 2 (by omega)]
    have h := read3 ok (mem 0 (by decide)) (mem 1 (by decide)) (mem 2 (by decide)) (mem 3 (by decide))
    change (K 1 ≤ K 0 ∨ K 0+D ≤ K 1) ∨ _ at h
    rcases h with h|h
    · omega
    · have v := h (c 4) (mem 4 (by decide))
      change (K 2 ≤ K 1 ∨ K 0+D ≤ K 2) ∨ (false = true ∧ _) at v
      simp only [Bool.false_eq_true,false_and,or_false] at v
      omega
  · intro ok room mem xy yz zq
    change sourceKey n (p+0) 3 < _ at xy
    change sourceKey n (p+0) 3+D ≤ _
    rw [keys 0 (by omega),keys 1 (by omega)] at xy
    rw [keys 1 (by omega),keys 2 (by omega)] at yz
    rw [keys 2 (by omega),keys 3 (by omega)] at zq
    rw [keys 0 (by omega),keys 3 (by omega)]
    have h := read3 ok (mem 0 (by decide)) (mem 1 (by decide)) (mem 2 (by decide)) (mem 3 (by decide))
    change (K 1 ≤ K 0 ∨ K 0+D ≤ K 1) ∨ _ at h
    rcases h with h|h
    · omega
    · have v := h (c 4) (mem 4 (by decide))
      change (K 2 ≤ K 1 ∨ K 0+D ≤ K 2) ∨ _ at v
      rcases v with v|v
      · omega
      · have z := v.2 (c 5) (mem 5 (by decide))
        change K 3 ≤ K 2 ∨ K 0+D ≤ K 3 at z
        omega

/-- The offsets in the union of the two minimizing three-block examples. -/
def witnessOffsets : List ℕ :=
  [6934797160,5499762280,7994173960,5323664584,5972208328,
   6385092712,5973121288,5550762760,6727355512,7373594728,4781243656]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem witness_alphabet_checked :
    check3 witnessOffsets false 51497393437607520 = true ∧
    check3 witnessOffsets true 719730057125727344 = true := by decide +kernel

end Collatz.Wave9.Overlap

namespace Collatz.Wave9.NineReplay

open Collatz.Wave5.TileHeight
open Collatz.Wave7.TileCertificates
open Collatz.Wave8.Grammar

/-- The common online check directly replays the grammar, affine equality, offset
bounds, parity masks and rejected tenth source. -/
private theorem trace_of_checks {n bits endValue : ℕ} {masks : List ℕ}
    (lo : 2^(bits-1) ≤ n) (hi : n < 2^bits) (h : TileChecks n 9)
    (word : (List.range 9).map (fun i => parityMask (sourceWord (tileSource n i))) = masks)
    (he : tileSource n 9 = endValue)
    (reject : alphabetWord (sourceWord (tileSource n 9)) ≠ true) :
    NineCertificate n bits endValue masks :=
  ⟨lo,hi,survives_of_tile_checks h,word,he,fun bad => reject (bad.1 9 (by decide))⟩

set_option maxRecDepth 24000 in
/-- The page-1683 start and both first passages on the ordinary clock. -/
theorem flight_1683_15352 :
    let n := 9784510233627311926778239705155371738715352
    NineCertificate n 143 136111058077578734907050713231207503568632659477
      [0x577bbd8,0x7bb7b58,0x56ef7b8,0x7b75db8,0x6deedb8,0x7b5ded8,0x76ddee8,0x5eded78,0x7baef68] ∧
    pageOf n = 1683 ∧ Passage n (2^71) 902 1770249074661699620774 ∧ Passage n 2 1314 1 := by
  dsimp only
  refine ⟨trace_of_checks (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel),by decide +kernel,
    passage_sound (by decide +kernel),passage_sound (by decide +kernel)⟩

set_option maxRecDepth 24000 in
/-- The page-412 start and both first passages on the ordinary clock. -/
theorem flight_412_10552 :
    let n := 10326950721108402675051021140270985215410552
    NineCertificate n 143 143656877636479418098349281683278842403717100998
      [0x6eded78,0x6f5ed78,0x76dbde8,0x76d7778,0x7bbbd58,0x5ef7ad8,0x7aed7b8,0x5bdddd8,0x5ef75b8] ∧
    pageOf n = 412 ∧ Passage n (2^71) 959 1706416903278514264624 ∧ Passage n 2 1402 1 := by
  dsimp only
  refine ⟨trace_of_checks (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel),by decide +kernel,
    passage_sound (by decide +kernel),passage_sound (by decide +kernel)⟩

set_option maxRecDepth 24000 in
/-- The page-2985 start and both first passages on the ordinary clock. -/
theorem flight_2985_75128 :
    let n := 11915745638250524825959017766071198696675128
    NineCertificate n 144 165758398517645094158127984787894428445488477842
      [0x6dbbbb8,0x5dedbd8,0x7b5d7b8,0x7bb5d78,0x756f778,0x6f577b8,0x75eedb8,0x57bb778,0x76eddd8] ∧
    pageOf n = 2985 ∧ Passage n (2^71) 990 1995810957785661035191 ∧ Passage n 2 1353 1 := by
  dsimp only
  refine ⟨trace_of_checks (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel),by decide +kernel,
    passage_sound (by decide +kernel),passage_sound (by decide +kernel)⟩

set_option maxRecDepth 24000 in
/-- The page-3779 start and both first passages on the ordinary clock. -/
theorem flight_3779_33592 :
    let n := 24990008298117284582743555063449026380133592
    NineCertificate n 145 347632777687150900049220083155412381519201047262
      [0x77adbd8,0x5eeebd8,0x76ddd78,0x6d6ef78,0x5ededd8,0x76dede8,0x7bb57b8,0x5debdb8,0x6f7bba8] ∧
    pageOf n = 3779 ∧ Passage n (2^71) 1056 1612746562762037019929 ∧ Passage n 2 1654 1 := by
  dsimp only
  refine ⟨trace_of_checks (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel),by decide +kernel,
    passage_sound (by decide +kernel),passage_sound (by decide +kernel)⟩

set_option maxRecDepth 24000 in
/-- The page-3279 start and both first passages on the ordinary clock. -/
theorem flight_3279_27576 :
    let n := 41038033318193218727874019215667644985327576
    NineCertificate n 145 570874780953800224676604858751583644793985664976
      [0x76ef6d8,0x76eef58,0x7b77ab8,0x5eeaf78,0x7af5de8,0x75bdb78,0x6f5ef58,0x6ebaf78,0x6bdebd8] ∧
    pageOf n = 3279 ∧ Passage n (2^71) 940 2116700898324307766920 ∧ Passage n 2 1236 1 := by
  dsimp only
  refine ⟨trace_of_checks (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel),by decide +kernel,
    passage_sound (by decide +kernel),passage_sound (by decide +kernel)⟩

set_option maxRecDepth 24000 in
/-- The page-3128 start and both first passages on the ordinary clock. -/
theorem flight_3128_73416 :
    let n := 45820489473843263925827366326665345529273416
    NineCertificate n 146 637402910825645526942145142384934241616692844888
      [0x76f76e8,0x7bd7b58,0x7af7578,0x76ef5d8,0x76d6f78,0x55ef7b8,0x7b6deb8,0x7b5bbb8,0x7bbaf68] ∧
    pageOf n = 3128 ∧ Passage n (2^71) 1003 1214151724261619937115 ∧ Passage n 2 1598 1 := by
  dsimp only
  refine ⟨trace_of_checks (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel),by decide +kernel,
    passage_sound (by decide +kernel),passage_sound (by decide +kernel)⟩

set_option maxRecDepth 24000 in
/-- The page-809 start and both first passages on the ordinary clock. -/
theorem flight_809_00952 :
    let n := 57260444844544825234397523549940788067800952
    NineCertificate n 146 796542652385220706049504746130487840322732835279
      [0x55def78,0x6f6dbb8,0x6bdbdb8,0x5ddedd8,0x76f5dd8,0x6f7b578,0x77b76e8,0x5aeef78,0x6edebb8] ∧
    pageOf n = 809 ∧ Passage n (2^71) 998 1348700231191041602513 ∧ Passage n 2 1451 1 := by
  dsimp only
  refine ⟨trace_of_checks (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel),by decide +kernel,
    passage_sound (by decide +kernel),passage_sound (by decide +kernel)⟩

set_option maxRecDepth 24000 in
/-- The page-2624 start and both first passages on the ordinary clock. -/
theorem flight_2624_81112 :
    let n := 69071299952064653308017995129404166780981112
    NineCertificate n 146 960841932277693567716225895466884694606956632509
      [0x76af778,0x76f76d8,0x7bdadd8,0x7aedeb8,0x6ef75b8,0x5b7b778,0x6bdd7b8,0x7adeee8,0x77aeed8] ∧
    pageOf n = 2624 ∧ Passage n (2^71) 1127 1932197084793362250982 ∧ Passage n 2 1503 1 := by
  dsimp only
  refine ⟨trace_of_checks (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel),by decide +kernel,
    passage_sound (by decide +kernel),passage_sound (by decide +kernel)⟩

set_option maxRecDepth 24000 in
/-- The page-4044 start and both first passages on the ordinary clock. -/
theorem flight_4044_42600 :
    let n := 73752536952797828906147504249688191188342600
    NineCertificate n 146 1025962015559112232646035502349263376883838555336
      [0x6ef75e8,0x5b6ef78,0x776dde8,0x5eeeed8,0x5ebbb78,0x55def78,0x76f6bd8,0x7b5eb78,0x5eeeed8] ∧
    pageOf n = 4044 ∧ Passage n (2^71) 1440 1771917144585340018079 ∧ Passage n 2 1888 1 := by
  dsimp only
  refine ⟨trace_of_checks (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel),by decide +kernel,
    passage_sound (by decide +kernel),passage_sound (by decide +kernel)⟩

set_option maxRecDepth 24000 in
/-- The page-3298 start and both first passages on the ordinary clock. -/
theorem flight_3298_43064 :
    let n := 96528029974161418868705694051819289723443064
    NineCertificate n 147 1342788957261546185091482772132026079198851418152
      [0x5aeef78,0x5ef75b8,0x5dd7bb8,0x6bb7bd8,0x576f778,0x775b778,0x75ebd78,0x57b6f78,0x6ebb778] ∧
    pageOf n = 3298 ∧ Passage n (2^71) 854 1344508373331095731396 ∧ Passage n 2 1382 1 := by
  dsimp only
  refine ⟨trace_of_checks (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel),by decide +kernel,
    passage_sound (by decide +kernel),passage_sound (by decide +kernel)⟩

set_option maxRecDepth 24000 in
/-- The page-450 start and both first passages on the ordinary clock. -/
theorem flight_450_53640 :
    let n := 104333103901476142568675468560342935615053640
    NineCertificate n 147 1451364332549052338496858517349737277128533498560
      [0x6ddbde8,0x75eddd8,0x7af6f58,0x75d7bd8,0x75bb7b8,0x5bdedd8,0x777bb68,0x6f7bd68,0x5ebdeb8] ∧
    pageOf n = 450 ∧ Passage n (2^71) 1045 1773354465225480541001 ∧ Passage n 2 1356 1 := by
  dsimp only
  refine ⟨trace_of_checks (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel),by decide +kernel,
    passage_sound (by decide +kernel),passage_sound (by decide +kernel)⟩

set_option maxRecDepth 24000 in
/-- The page-1747 start and both first passages on the ordinary clock. -/
theorem flight_1747_54856 :
    let n := 143901758921216009320558559851839178192854856
    NineCertificate n 147 2001798781780231986839553567527184013054629342941
      [0x75bbde8,0x7aef5e8,0x776f5e8,0x775eee8,0x76eaf78,0x75b7b78,0x5bdedd8,0x5ef77a8,0x5db7b78] ∧
    pageOf n = 1747 ∧ Passage n (2^71) 996 2259620767911090890867 ∧ Passage n 2 1566 1 := by
  dsimp only
  refine ⟨trace_of_checks (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel),by decide +kernel,
    passage_sound (by decide +kernel),passage_sound (by decide +kernel)⟩

set_option maxRecDepth 24000 in
/-- The page-3987 start and both first passages on the ordinary clock. -/
theorem flight_3987_62616 :
    let n := 161718808047941098382992947217089674844362616
    NineCertificate n 147 2249649450904599634445916347772895357227569645141
      [0x5edaf78,0x7aebb78,0x5deebd8,0x6f6f7a8,0x75bbbb8,0x5bdb778,0x6f6eb78,0x76f7ba8,0x7af5de8] ∧
    pageOf n = 3987 ∧ Passage n (2^71) 1103 1255225393748664057988 ∧ Passage n 2 1636 1 := by
  dsimp only
  refine ⟨trace_of_checks (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel),by decide +kernel,
    passage_sound (by decide +kernel),passage_sound (by decide +kernel)⟩

end Collatz.Wave9.NineReplay

namespace Collatz.Wave9.FactorJoin

open Collatz.Wave1.AdelicSpectral (trajectory oddCount modular_periodicity T)
open Collatz.Wave5.TileHeight

/-- Sorted representatives of the two 64-element tables, in units of 16 and 4096. -/
def prefixes : Array ℕ := #[2885700, 4706364, 5074588, 5101107, 5640563, 6179261, 11729143, 12268599,
    12489079, 14539315, 16121315, 17614669, 17798781, 17962436, 19619445, 19987669,
    21167351, 22503868, 27556723, 27740835, 32875517, 34184759, 34546164, 35759940,
    36455475, 37416949, 42817571, 43083511, 49459245, 50488909, 50673021, 50936183,
    56462324, 59401299, 60430963, 60615075, 62400887, 66029335, 67058999, 70566221,
    71375405, 71539060, 71839095, 80508275, 81317459, 86452141, 87136311, 87945495,
    89336564, 89407027, 92343728, 92896064, 96035063, 96394195, 103022231, 104249645,
    112227836, 114191699, 119039984, 119408208, 120819735, 125483908, 127140917, 129916237]
def suffixes : Array ℕ := #[4608, 12416, 31216, 39208, 53498, 65372, 65728, 72128,
    75680, 81404, 99824, 122106, 141440, 141820, 149736, 151744,
    155296, 161696, 183040, 183159, 201152, 210032, 210352, 210428,
    212160, 218344, 222848, 229032, 241312, 269056, 278960, 280768,
    282560, 289648, 290720, 296048, 301728, 308864, 315048, 320956,
    322202, 360736, 368576, 370336, 372128, 375464, 375664, 380672,
    389564, 418440, 420480, 421152, 425072, 434472, 436080, 444072,
    450688, 458144, 480192, 489760, 494888, 495088, 504688, 510400]

def cylinder (p s : Fin 64) := 8 + 16*prefixes[p.val]! + 4096*suffixes[s.val]!

private def index64 (v : ℕ) : Fin 64 := ⟨v%64,Nat.mod_lt _ (by decide)⟩

/-- Each 12-bit digit supplies two table indices. Every digit is checked
against the corresponding audited 27-bit residue and the next tile's marker. -/
private def checkCodes : List ℕ → ℕ → Bool
  | [], v => v == 0
  | r :: rs, v =>
    let e := cylinder (index64 v) (index64 (v/64))
    e%base == r && trajectory 27 e % 16 == 8 && checkCodes rs (v/4096)

private theorem read_codes {R : List ℕ} {v r : ℕ} (ok : checkCodes R v = true) (mem : r ∈ R) :
    ∃ p s, cylinder p s % base = r ∧ trajectory 27 (cylinder p s) % 16 = 8 := by
  induction R generalizing v with
  | nil => simp at mem
  | cons a as ih =>
    simp only [checkCodes,Bool.and_eq_true,beq_iff_eq] at ok
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_,_,ok.1⟩
    · exact ih ok.2 later

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem table_cover : checkCodes TileAlphabet.residues 0x9e2e804a76106f23b77afd45c63aec88c09e9b8c1aba9211d1dd91896d6096aa3e166304cdbfe7b90043edeb699faad14866e65aa6285c1204a8984dd847e7581f65df7aa03707393d806b787e6627585b45e3c0331fc6cccac4a0dc6279956a4aeba83bc4cf88b10e09dcd654165366db398184f8231800b687c6d26faa294423eddfee608f8163f72be9384c2fbc7a998af123062f980db08567eebb5dfc17db2b8d498e45d8a1d6cccbbbfaf09fec965e9b759506fd652baf3b85a98950a625967685a42206a59029cb6faacd519093797b7ee6e9284b92012d3d3569607a1a9cd1c9ce10c55503421e08dcdf8813fa9c1e46672a5a8cd50e0b87657c7ef90b99303634239fd8993db98619adb2afc0696b595682a52fa14a7bc3d2398948855af97d813632b380624ca197f5f589e7c02776cac4d5b5fa8d706d438e812c1d22ba335bfab18e5c5ba5cc9f5af05019c92c575992aeb9dadd857fc32dc09b61ec56fcdefb5bb7c4cd14dce89d9110ec663fbf34194771027c627b77faffd32fec265d96a158790432aa6585e599b100d1e5c9971a53933ad7d341b974c5a1c422a72869f606547e16daa509d79094cdd559c4b520d81771d1c0482cd66213bbbc24f93107f8a6aeab28964f87278f9962efd2b7c40c798dd385dded930416780a8336939267a7d2708e6578e73f3b65f709c72fc3d5b7ce60f0aabb08c55b3fd25edcf49047a329a3b2f310f60f0540b967577dd2b78da99dee21f20866df621039752cd902da45cfb7074707e1f7195fc4fb9460a513a24e5bc939421618793d4167e3757ad743b076009a2064ee5b19da8dd74159dd96e73457caaa504c5eae8c0ab981c30f9b8076b46592b3089bab34fbc64d5cfb5833fb8ef6cb402f35f865bdb5208792b4e53123ff2c3a3dbf7b622fdaf737a3df51067ac8e9b26d13eaff9e6c5d359d69aeff1164cb37613f4441e289307c72de32a0046727797e8c10d3a2e9620792aa90b939bed87bad219b27d9989c8c9d6865a73c3db06e8e0276598b531ea334ac7b6dc6658064bad95ce3ba612b3c81bf7085458e41d234aa8de298d377558324a0ae8b5409fd3ccf30a1472e99bd75af4b923d6003cdc54ef982575034fef80bb680cb2e8a5b52d6fdfaa49816f8e2aca60b761897a365523711aa881a098c52bdb7ea185cabf2f2426aaf14591037c3cbe95af7291c7d3278ecc9c5ed5936c53be5ad0e91d0ce580b227f79b576e0d5927b28499a8d17a25539289ca56df39e4930698bae723ce60fdb3e1dbc38d34f865a872637181e8f93dfe700fad8c41333783d539bd090e8afc5927db82165e32e7baca5d205f6a6c52ab185b6b007481ac815fcc22e90869cab42b093f552fd6dcd92fc4aa5138c5767cc995bdfaeec541ff262ddb0f5f92aa47d6d770892fd1ef5d78f0b630a06ecfb659765da440efec9184151ee0fcbe6c27a39adccf6a5576d16a5672713907f4138b919ba27cb449a7134ed2c460e511b1f011c74f3b13b62510d7caa77742b9a7049f666fe10d95fb934dda21899ebbad1178dd98e44200d80dcbfd5e1c7647e171279bb7a2ca5e3ad88f9528d8e0aca86ac02d45a3170395d047d5b1213227eeec1e4e716f0d78f69563937aae09141c78c36d99df50796e70f29ed146cfa3508717dd553f5e224de25c050840f75a27679b252f67dd30a79927b17ec4f6879a451213d93b7edad18356278b5faf2893c42561b39e2aa5ba376746ad39a6179281444a6bfa2b8d889d58ef11abd408a00b06f950757ab9bf75142b4d1c60fc8ea76ed4e4f260cf7fef08c192e2127a1b5be79a98f35d92616f6f471ddefbaa8013d357723db625a39d795534ad2f2fb8ccc964ad39470ce0b96654b23b4c024e6b5fe3b25240f82a960b9bda6a849217f47c11d97ddd8601aa290a05f59b9a722d538ac0b9c89d6dad7b8b3a6f195cd8e937bb5a58db22df2ef9b4b8d014162159ba932a889110a36379e91890011454d5276c1e9c6154fd4791d8cecde655bba1e6a1c0884d52956eeb8e8f8d0d858c0c0d76b95006c30f9b5962b5506f7798ad2a223cd1689da32bf994b55d0186ca92a5036279d46b54c9c5f372af8b11903bd556ae33dc52e5da8f5ea525ecc459af8c169851d578ff8b0f9658b81c37a8ef6e9a680aa9131a855a081222da2844f7c4cadfdcf1eea54b2871d37a6961299c45f9aae2f3ce50c840d325d0edcf03e5f8bc395a1c60d2971bb5edba46a6e895fa488c7056a7fd108d9188595825c021bf912a6f272b1b38a561cb1e681af870394e091d217570cd635558b951837eb9dfa15007160d2f38d280a96f5266b0c0f69d1b5df95090b162b7dca6ef684409fdca47dd4917e48420ed08ab34da59e7f187b72e6fcf97dc70bc6cd352c5d625de8f70a859e0610d7d3f6b1ba6450a74b0bd2f159ee8f581b4f40c51b6687905f55e6d9cebd7ac01d8d2bcf18f4efe5f0051321b7211a49f0d9be470b527df9ee59f0e5ddc830bf7e571559da02adbb218fc0afa778aaec8d07316923eff42cd1935a794b1520ceef5f2d8ce74cab55d216d96e04512acc4481770e341147fa67f9dad6c7046f1a7b7d6f7c29ceaf535e6d7e087f6d5a6099d9ae31922404a7cf1320b79ce77683ec7f2dd8b9f9ed924a71e18656686aacb0e2841d4d6459c2d376ab17c321431b1e447a6ecaafa6890459d5bef4660f52a01e671ae6fc298221280f76da143031ff12e8928eea02157a5e7ca9bf36b94d9571dae1474c79d4c5fd8d80b7b4ac358c014fb54ad5cd0b1dd3cef71788cef5761ca8c105e6e35e6f8869a96f176aa3c9d5a850477e033e0ce8a29888b9c8bfd4bee772666c8098af9c10bcc90a588202930fea402ad439198e2b985b2621e180efcc19d9eeac868a8b35d4676516259a091b5caade8d3cc88edcff5940cd47c1db42bcef372ba56d8f63887d5514eeee6c08990db2922c2c4187590caa1554f236ce21d2b6e58d9d87f9164c5e403ec690a3586fa951cc9e936646e95cf94c88add8b48d21d6cbf0ccd18e2a82cd00c378f6a5359ccc7670cd9193f62eb1d0efc92979ac90bfe0f2238555c2263c442ada68477c91cb16dcf40da3a0859d5e8b7f7a7e0098c69f9c8d79919650806d30cbae66edc87a52f3aed808ec3c1925a5ec06889213f1dc5e536bf2c137d9f58a791575fde01e1831565458cf7d13440c68d2dd5de101d5176bf105c8bc51b6d2fa52a3a570d5c0fca46f6fecd72c38877e52ce79b03ac687410e837ecc758e350c71c0938aef3e0ad157d12516cfc9d92e9c6fd36ed3d66b1c6d7391eab2a2065f4d34a6b491efc4428789decf5be57ca74b1f0d7a0e0887c453e3f7c4cee6a43c3f1b8e250b1020de2ba725d17dd1a63ff10b6ed2803f4cc86c5917b3eb408b25c0e9b9d94f5691d7f143f8fabc3f0c64142f9f724516382b521452cae3b0eaa898d7d2f5e07880097a0f6e30ddbeb515f5a6a7a6201f31ca38ed7f4b609e63f1a7ac21c6200f2d9cf0be34926407df0419686162cd8d23adc9fcb89457c77cc0791ba0b453ea4c2c2d4831016e2e246690e6f61b606ae32528d43482a17a784e62858fc38404ab29b225d4a6fada58930a384ed54f15e909cf7c3d228cd981feb9f8ae5c7cee3668a0e8dbc3662c28c251437e277ebdf92967b0ea8d3a129463cd39495c5bac8920a28cc0fd6753d08d6589e06b6cc1742717e29a5a0ee2f5ec7866fb9160481085328b6fe86da5ba9cf1e0bae885499a943c19bebfe2eb51560fea3e88daa2d462eafcd2b8414df898978cb2709ce631fa07ea8286cd381a4c18cf5d2a1a5642e7b96db852196659135c3b9a8f1d8763c8aa50ca3ffe5be878e1c580d4cd73efc23bb0a36c40d0d5acdc10498086ccf3283f8d52cfa4bc4ed1bb7082fbc818b9b52f85d191c56ce4cf66eb45919ede56fd015a9af9448a33a97091dc279f26fac720d0c08d6da3c7ea4c225515847d0677d16a61b096cb24209bb2029e1a1807418fe8f91a55971400603edb544e4b195de9925c3a3f4ce33a87aabb97e8c53d1a9f68a2c6d8de99948808cf847811e5d0b62b5f0834b7909645b3e45b0ecca3bea767cbf48632ce29dfc86d5345ed6fffe61824f3d3b5de8fef57072c9d77c809ae55ce244cbe47ffc523af8ddd21456e867effb0044c76b2c309a5ed15711413ecb241c3e862df53e72099b7678eaed897a92a6b11da0fc762a071704790def15e82751c5f944b4b49430a1c57ae02ed5b97c76de39987ac0d9fbbe73c6b048e6baaf54a5dee15c2b814a4f0aff4412a3a96b731579e5ef147a8ed58069e3b413ee9bc7f4461bc610ffe4b31fb973015dd1edd926913835182e5254556586dd89b2f66407e4b30f5cbee7b5172a6641764edac7bfe5de98 = true := by decide +kernel

/-- Equal low tile words and equal next markers fix the entire 31-bit cylinder. -/
private theorem marker_lift {x e : ℕ} (lo : x%base = e%base)
    (mark : trajectory 27 x % 16 = trajectory 27 e % 16) :
    Nat.ModEq (base*16) x e := by
  let r := x%base
  have left : trajectory 27 x = trajectory 27 r + 3^oddCount 27 r * (x/base) := by
    have h := modular_periodicity 27 r (x/base)
    change trajectory 27 (x%base+base*(x/base)) = _ at h
    rwa [Nat.mod_add_div] at h
  have right : trajectory 27 e = trajectory 27 r + 3^oddCount 27 r * (e/base) := by
    have h := modular_periodicity 27 r (e/base)
    change trajectory 27 (x%base+base*(e/base)) = _ at h
    rwa [lo,Nat.mod_add_div] at h
  change Nat.ModEq 16 (trajectory 27 x) (trajectory 27 e) at mark
  rw [left,right] at mark
  have cop : Nat.Coprime 16 (3^oddCount 27 r) := (by decide : Nat.Coprime 16 3).pow_right _
  have h := (Nat.ModEq.cancel_left_of_coprime cop (mark.add_left_cancel' _)).mul_left' base
  have h' := h.add_left (x%base)
  rw [Nat.mod_add_div,lo,Nat.mod_add_div] at h'
  exact h'

/-- Every legal tile followed by the required four-bit marker is in the exact
64 by 64 cover used by the compiled search. -/
theorem factor_cover {x : ℕ} (legal : alphabetWord (sourceWord x) = true)
    (mark : trajectory 27 x % 16 = 8) :
    ∃ p s, Nat.ModEq (2^31) x (cylinder p s) := by
  obtain ⟨p,s,lo,he⟩ := read_codes table_cover (TileAlphabet.legal_residue legal)
  exact ⟨p,s,marker_lift lo.symm (mark.trans he.symm)⟩

/-- The low-bucket addition and the high equality in the factor join,
including the carry at a low-part wrap. -/
theorem factor_buckets {u v p s : ℤ} (matchSum : u-v ≡ 8+16*p+4096*s [ZMOD 2^31]) :
    u/16 ≡ (v+8)/16 + p [ZMOD 256] ∧
    (u/16-p)/256 ≡ (v+8)/4096 + s [ZMOD 2^19] := by
  obtain ⟨q,hq⟩ := Int.modEq_iff_add_fac.mp matchSum
  constructor <;> change _ % _ = _ % _ <;> omega

end Collatz.Wave9.FactorJoin

namespace Collatz.Wave9.FactorJoin

open Collatz.Wave1.AdelicSpectral (offset)
open Collatz.Wave5.TileHeight
open Collatz.Wave8.PageJoin

private abbrev B : ℤ := 134217728
private abbrev M : ℤ := 387420489

-- Reuse the pinned Wave 8C arithmetic at its original, depth-parametric telescope.
open Lean in
local macro "w8Join" id:ident : term =>
  pure <| mkIdent <| (((Name.mkNum `_private.Collatz.Wave8.InfiniteCoreRewritingAndTiles 0) ++
    `Collatz.Wave8.PageJoin) ++ id.getId)

attribute [local irreducible] tileSource offset

private theorem origin_at_six {n J : ℕ} (hn : 0 < n) (hs : Survives n J) (room : 6 ≤ J)
    (bound : (n : ℤ) < 2^148) :
    let a := term (B^8) n
    let q := slice a 0 6 / B^6
    slice a 0 6 = n + B^6*q ∧ (tileSource n 6 : ℤ) ≡ -M^6*q [ZMOD B^2] := by
  dsimp only
  have tel := (w8Join telescope) hn hs (P := B^8) (by decide) 6 room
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

/-- The six-term page, comparison window and two endpoint congruences
already hold before the ninth tile, covering every eight-tile count. -/
theorem projected_before_ninth {n J : ℕ} (hn : 0 < n) (hs : Survives n J) (room : 8 ≤ J)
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
  obtain ⟨origin,endpoint⟩ := origin_at_six hn hs (by omega) (by norm_num1 at cutoff height ⊢; omega)
  change slice a 0 6 = n+B^6*q at origin
  change (tileSource n 6 : ℤ) ≡ -M^6*q [ZMOD B^2] at endpoint
  have mark : (tileSource n 6 : ℤ)%16 = 8 := by
    exact (w8Join cast_marker) _ (@Collatz.Wave8.Grammar.legal_mod_sixteen (tileSource n 6) (hs.1 6 (by omega)))
  have markQ : q%16=8 := (w8Join quotient_marker) mark endpoint
  have sh := (w8Join shifted_sum) a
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
  have st := (survivor_segment hn hs).step 6 (by omega)
  change 134217728 * tileSource n 7 = 387420489 * tileSource n 6 + _ at st
  have e : B*(tileSource n 7 : ℤ) = M*(tileSource n 6 : ℤ) + (offset 27 (tileSource n 6) : ℤ) := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → ℤ) st
  exact (w8Join endpoint_step) endCorrect e

end Collatz.Wave9.FactorJoin

namespace Collatz.Wave9.FactorJoin

open Collatz.Wave1.AdelicSpectral (trajectory T)
open Collatz.Wave5.TileHeight
open Collatz.Wave8.PageJoin

/-- At the actual right page and rounded projections of every positive survivor,
at least one pair of table indices passes both the low- and high-bucket joins. -/
theorem survivor_factor_lookup {n J : ℕ} (pos : 0 < n) (hs : Survives n J) (room : 8 ≤ J) (cut : n < 2^147) :
    let a := term (134217728^8) n
    let pg := projectedPage (signedRight a)
    let u := -(387420489:ℤ)^6*(roundedTop (signedLeft a) pg+8)
    let v := -(387420489:ℤ)^6*roundedTop (signedRight a) pg
    ∃ i j : Fin 64, let p : ℤ := (prefixes[i.val]! : ℕ)
                     let s : ℤ := (suffixes[j.val]! : ℕ)
                     u/16 ≡ (v+8)/16+p [ZMOD 256] ∧
                       (u/16-p)/256 ≡ (v+8)/4096+s [ZMOD 2^19] := by
  dsimp only
  have compose (a b x : ℕ) : trajectory (a+b) x = trajectory b (trajectory a x) := by
    induction b with
    | zero => rfl
    | succ b ih => exact congrArg T ih
  have next : trajectory 27 (tileSource n 6) = tileSource n 7 := (compose (27*6) 27 n).symm
  have mark := Collatz.Wave8.Grammar.legal_mod_sixteen (hs.1 7 (by omega))
  obtain ⟨i,j,hij⟩ := factor_cover (hs.1 6 (by omega)) (by rw [next]; exact mark)
  have lift : Int.ModEq (2^31) (tileSource n 6 : ℤ) (cylinder i j : ℤ) :=
    (Int.natCast_modEq_iff.mpr hij)
  obtain ⟨_,_,_,eqn,_⟩ := projected_before_ninth pos hs room (H := 2^37)
    (by exact_mod_cast (show n < 2^110*2^37 from cut)) (by decide)
  have small := eqn.of_dvd (by decide : (2:ℤ)^31 ∣ 134217728^2)
  refine ⟨i,j,factor_buckets ?_⟩
  simpa only [cylinder,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using small.trans lift

end Collatz.Wave9.FactorJoin

namespace Collatz.Wave9.NineReplay

open Collatz.Wave1.AdelicSpectral (offset trajectory affine_numerator)
open Collatz.Wave5.TileHeight
open Collatz.Wave8.PageJoin
open Collatz.Wave9.Overlap

/-- Upper page bits of the three separately truncated, negated right terms. -/
private def rightLimb (j c : ℕ) : ℤ :=
  ( -((- (c : ℤ)*134217728^j*gainInv^(j+1)) % (134217728^8)) % (134217728^8)) / 2^110

private def pageRight (a b c : ℕ) : ℤ :=
  ((rightLimb 3 a + rightLimb 4 b + rightLimb 5 c) % 2^56) / 2^44

attribute [local irreducible] offset tileSource

private theorem right_formula (n : ℕ) : pageOf n = pageRight
    (offset 27 (tileSource n 3)) (offset 27 (tileSource n 4)) (offset 27 (tileSource n 5)) := by
  simp only [pageOf,projectedPage,triple,slice,signedRight,term,pageRight,rightLimb,
    Finset.sum_range_succ,Finset.sum_range_zero,zero_add]

/-- A set of page indices for the two fixed right tiles in the page-223 tuple. -/
def pageMask : ℕ := 0x29800291eac929239922a9e029aab34b03053ad3b0914a9c7f350601e0171c181c84221a1329cddf48c30ceb72a4304ba339a1d52010a11848527a89ccacc86d03198a844de7a5a1029d9c758b90948b53300058225a82214e1aeb02c46e3200a0c28c2ba1472901439cda184dc0dd52424d73e963901d2201a58a5d552745f8d3699b21502521910fac2d19d5188a69523261e2029bd91399050337455c196e980469025da2594c38d602262e0c5388472fb13185dac828698c4a620a1072db98e19469b48f0dd44c611aa149021b45428151ad046639e4064aa2923174b50e17801bac2d19d42e0b3d5e224e482908e282cd6cb6f16da03c608d4d93752121089308003c262a0231ec5952a3000bc4878b016800ca2e35ca055e7b88e1c108623b0a01544251b235353b8d1953c33d2038c23333504320ee810f02b3cef6e1c18c9524182708cf259128987bea1940a48462152fc8821211008029af9d6877c20f6c828001729a82d98562880b2b8854e1d20c382589171486cdb4c9dd01531069a504e30b004b425435810819eb382a648232e5aa04138a1b1d8140238c0f15c250a556012583fd598cca0b4ea848a11a5e3f0e1982a35201081ce1be8a58765b3241102215ecd583083b3889342b322d02d430a5404019e33d4e26c3034f76221488ea9fa8b840a840150944f607e60412a83d99b89954e9f5b031691ba5

private theorem page_fast (c : ℕ) : pageRight 8902240120 5019708616 c =
    ((3071325063977731 + (c:ℤ)*61464912471261184) % 2^56)/2^44 := by
  unfold pageRight
  rw [show rightLimb 3 8902240120 + rightLimb 4 5019708616 = 52633761131518583415174996007683 by decide +kernel]
  unfold rightLimb
  unfold gainInv
  norm_num1
  omega

private def pageOK (c : ℕ) : Bool :=
  let p := ((3071325063977731 + (c:ℤ)*61464912471261184) % 2^56)/2^44
  pageMask.testBit p.toNat && decide (p ≠ 223 ∨ c = 6441715816)

set_option maxRecDepth 9000 in
private theorem audited_subpage : alphabetOffsets.all pageOK = true := by decide +kernel

set_option maxRecDepth 9000 in
/-- For fixed tile offsets at positions three and four this excludes 2,429 entire
right-side buckets. Page 223 forces a unique sixth tile, for arbitrary left tiles. -/
theorem audited_right_buckets {n : ℕ} (h : Survives n 9)
    (a : offset 27 (tileSource n 3) = 8902240120) (b : offset 27 (tileSource n 4) = 5019708616) :
    (List.range 4096).countP (fun i => !(pageMask.testBit i)) = 2429 ∧
    pageMask.testBit (pageOf n).toNat = true ∧
    (pageOf n = 223 → offset 27 (tileSource n 5) = 6441715816) := by
  have ok := List.all_eq_true.mp audited_subpage _ (offsets_complete (h.1 5 (by decide)))
  have eqn := right_formula n
  rw [a,b,page_fast] at eqn
  simp only [pageOK, ← eqn, Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨by decide +kernel,ok.1,fun eqn => ok.2.resolve_left (not_not_intro eqn)⟩

end Collatz.Wave9.NineReplay

namespace Collatz.Wave9.NineReplay

open Collatz.Wave5.TileHeight

/-- The finite list emitted by the complete page census, in numeric order. -/
def censusStarts : List ℕ :=
  [9784510233627311926778239705155371738715352,
   10326950721108402675051021140270985215410552,
   11915745638250524825959017766071198696675128,
   24990008298117284582743555063449026380133592,
   41038033318193218727874019215667644985327576,
   45820489473843263925827366326665345529273416,
   57260444844544825234397523549940788067800952,
   69071299952064653308017995129404166780981112,
   73752536952797828906147504249688191188342600,
   96528029974161418868705694051819289723443064,
   104333103901476142568675468560342935615053640,
   122387416304408561016079870997849678733174072,
   143901758921216009320558559851839178192854856,
   161718808047941098382992947217089674844362616]

set_option maxRecDepth 12000 in
/-- The least entry of the computed list, and a kernel-checked exhaustive cylinder
of 4,096 starts containing it. The global list completeness is computational. -/
theorem least_list_and_cylinder :
    IsLeast ({z : ℕ | z ∈ censusStarts}) 9784510233627311926778239705155371738715352 ∧
    ∀ z < 2^147, z % 2^135 = 27934209270164302356362960871713579848920 →
      (Survives z 9 ↔ z = 9784510233627311926778239705155371738715352) := by
  constructor
  · exact ⟨by decide,fun z hz => of_decide_eq_true (List.all_eq_true.mp
        (show censusStarts.all (fun x => decide (9784510233627311926778239705155371738715352 ≤ x)) = true by decide) z hz)⟩
  · intro z small low
    constructor
    · intro h
      exact cylinder_six (basePoint := 5597574629239339067261319157536373849136120) (shift := 38788808) (digit := 224)
        small low (h.1 5 (by decide)) (by decide) (by decide) (by decide) (by decide +kernel)
    · rintro rfl
      exact flight_1683_15352.1.2.2.1

/-- The global census minimum has no increasing triple in either block length. -/
theorem least_run_spans :
    Overlap.increasingSpans 9784510233627311926778239705155371738715352 9 2 2 = [] ∧
    Overlap.increasingSpans 9784510233627311926778239705155371738715352 9 3 2 = [] := by decide +kernel

end Collatz.Wave9.NineReplay

namespace Collatz.Wave9.Overlap

open Collatz.Wave1.AdelicSpectral (offset)
open Collatz.Wave5.TileHeight
open Collatz.Wave6.TileSpacing (block_key_at)
open Collatz.Wave6.Eight (sourceKey)

private theorem differences {B M P x y z a b : ℕ} (xy : x≤y) (yz : y≤z)
    (s0 : B*y ≡ M*x+a [MOD P]) (s1 : B*z ≡ M*y+b [MOD P]) :
    B*(z-y)+a ≡ M*(y-x)+b [MOD P] := by
  have ax : M*x+M*(y-x)=M*y := by rw [← Nat.mul_add,Nat.add_sub_of_le xy]
  have bz : B*y+B*(z-y)=B*z := by rw [← Nat.mul_add,Nat.add_sub_of_le yz]
  apply Nat.ModEq.add_right_cancel' (B*y+M*x)
  calc
    B*(z-y)+a+(B*y+M*x) = (B*y+B*(z-y))+(M*x+a) := by ac_rfl
    _ = B*z+(M*x+a) := by rw [bz]
    _ ≡ M*y+b+B*y [MOD P] := s1.add s0.symm
    _ = M*(y-x)+b+(B*y+M*x) := by rw [←ax]; ac_rfl

attribute [local irreducible] tileSource offset

/-- Two consecutive differences of overlapping keys retain an affine relation
modulo the entire block period. Both differences here are ordinary unsigned distances. -/
theorem gap_recurrence {n J i k : ℕ} (hn : 0<n) (hs : Survives n J) (hk : 0<k)
    (room : i+2+k≤J) (xy : sourceKey n i k < sourceKey n (i+1) k)
    (yz : sourceKey n (i+1) k < sourceKey n (i+2) k) :
    base*(sourceKey n (i+2) k-sourceKey n (i+1) k)+offset 27 (tileSource n i) ≡
      gain*(sourceKey n (i+1) k-sourceKey n i k)+offset 27 (tileSource n (i+1)) [MOD base^k] := by
  let c := fun j => offset 27 (tileSource n j)
  have seg := survivor_segment hn hs
  have step (j : ℕ) (h : j+1+k≤J) :
      base*sourceKey n (j+1) k ≡ gain*sourceKey n j k+c j [MOD base^k] := by
    have kv (a : ℕ) (b : a+k≤J) : sourceKey n a k = tileSource n a % base^k :=
      block_key_at seg a k b
    rw [kv _ h,kv _ (by omega)]
    have a := (Nat.mod_modEq (tileSource n (j+1)) (base^k)).mul_left base
    have b := ((Nat.mod_modEq (tileSource n j) (base^k)).mul_left gain).add_right (c j)
    have e : base*tileSource n (j+1)=gain*tileSource n j+c j := seg.step _ (by omega)
    rw [←e] at b
    exact a.trans b.symm
  exact differences xy.le yz.le (step i (by omega)) (step (i+1) room)

private theorem offset_upper (j n : ℕ) : offset j n < 6^j := by
  induction j with
  | zero => simp [offset]
  | succ j ih =>
    have h : 2^j ≤ (6:ℕ)^j := Nat.pow_le_pow_left (by decide) _
    simp only [offset,pow_succ]
    split <;> omega

/-- On spans at most two quadrillion, in blocks at least three tiles long,
the congruence becomes a literal equality over the integers. -/
theorem short_gap_equality {n J i k : ℕ} (hn : 0<n) (hs : Survives n J) (hk : 3≤k)
    (room : i+2+k≤J) (xy : sourceKey n i k < sourceKey n (i+1) k)
    (yz : sourceKey n (i+1) k < sourceKey n (i+2) k)
    (near : sourceKey n (i+2) k ≤ sourceKey n i k+2000000000000000) :
    base*(sourceKey n (i+2) k-sourceKey n (i+1) k)+offset 27 (tileSource n i) =
      gain*(sourceKey n (i+1) k-sourceKey n i k)+offset 27 (tileSource n (i+1)) := by
  have h := gap_recurrence hn hs (by omega) room xy yz
  have cap : base^3 ≤ base^k := Nat.pow_le_pow_right (by decide : 0<base) hk
  have d : sourceKey n (i+1) k-sourceKey n i k ≤ 2000000000000000 := by omega
  have e : sourceKey n (i+2) k-sourceKey n (i+1) k ≤ 2000000000000000 := by omega
  have la := (Nat.add_le_add (Nat.mul_le_mul_left base e) (offset_upper 27 (tileSource n i)).le).trans_lt
    ((show base*2000000000000000+6^27 < base^3 by decide).trans_le cap)
  have lb := (Nat.add_le_add (Nat.mul_le_mul_left gain d) (offset_upper 27 (tileSource n (i+1))).le).trans_lt
    ((show gain*2000000000000000+6^27 < base^3 by decide).trans_le cap)
  exact (Nat.mod_eq_of_lt la).symm.trans ((show _%_=_%_ from h).trans (Nat.mod_eq_of_lt lb))

end Collatz.Wave9.Overlap

section
set_option maxRecDepth 6000
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace Collatz.Wave9.Overlap.K2

private abbrev B : Nat := 134217728
private abbrev N : Nat := 262144
private abbrev P : Nat := 18014398509481984
private abbrev T3 : Nat := 3089345792
private abbrev T4 : Nat := 45652898960
private def A (a : Nat) := 8636014790299399*a % P
private def p (a : Nat) := A a/B
private def q (a : Nat) := 11906511*a%B
private def K (a b : Nat) := (A a + B*q b) % P

/- A leaf stores every source with one occupied 512-wide high-digit bucket.
Empty buckets may route to a neighboring leaf, so `around` over-approximates the
possible offsets. Membership for each actual offset is checked independently. -/
private inductive Tree
| leaf : List Nat → Tree
| node : Nat → Tree → Tree → Tree

private def pick (f : Nat → Bool) : Tree → Nat → Bool
| .leaf xs,_ => xs.all f
| .node t l r,i => if i<t then pick f l i else pick f r (i-t)

private def contains (a : Nat) : Tree → Nat → Bool
| .leaf xs,_ => xs.contains a
| .node t l r,i => if i<t then contains a l i else contains a r (i-t)

private def around (t : Tree) (z : Nat) (f : Nat → Bool) : Bool :=
  let i := (z % B)/512
  pick f t ((i+N-1)%N) && pick f t i && pick f t ((i+1)%N)

/- Decode gap-coded bit positions into a natural literal. All uses of these
untrusted data tables are checked against the candidate's own bit in the kernel. -/
open Lean Elab Term in
local elab "k2bitmap% " lo:num bits:str : term => do
  let mut acc := 0
  let mut place := 0
  let mut gap := 0
  for b in bits.getString.toUTF8 do
    let code := b.toNat
    let z := if code ≥ 97 then code-61 else if code ≥ 65 then code-55
      else if code ≥ 48 then code-48 else if code = 43 then 62 else 63
    gap := gap + ((z%32) <<< place)
    if z < 32 then
      acc := (acc <<< gap) ||| 1
      place := 0
      gap := 0
    else
      place := place + 5
  return mkNatLit (acc <<< lo.getNat)
/- Generated balanced search trees for the high digits p and q. -/
private def predLeaf0 : Tree := (.node 1199 (.node 678 (.node 320 (.node 292 (.leaf [6142541320]) (.leaf [5053720840])) (.node 257 (.leaf [5742508744]) (.leaf [5993388136]))) (.node 240 (.node 29 (.leaf [5948320456]) (.leaf [9391393288])) (.node 5 (.leaf [9875209912]) (.leaf [6435424360])))) (.node 911 (.node 419 (.node 227 (.leaf [4729181896]) (.leaf [9995110264])) (.node 173 (.leaf [6356175112]) (.leaf [6067485448]))) (.node 92 (.node 30 (.leaf [5413899016]) (.leaf [5239909576])) (.node 3 (.leaf [5506840168]) (.leaf [6853184632])))))
private def predLeaf1 : Tree := (.node 1137 (.node 726 (.node 447 (.node 231 (.leaf [4879236808]) (.leaf [5173927624])) (.node 122 (.leaf [5156186824]) (.leaf [8235093880]))) (.node 71 (.node 17 (.leaf [5696850184]) (.leaf [8185276936])) (.node 170 (.leaf [6928586344]) (.leaf [5191843528])))) (.node 323 (.node 136 (.node 64 (.leaf [6393328840]) (.leaf [8888855416])) (.node 179 (.leaf [6301276264]) (.leaf [6872190472]))) (.node 43 (.node 2 (.leaf [6714707464]) (.leaf [8788993912])) (.node 95 (.leaf [8344488952]) (.leaf [6982710472])))))
private def predLeaf2 : Tree := (.node 657 (.node 239 (.node 124 (.node 67 (.leaf [5068782856]) (.leaf [10642030264])) (.node 83 (.leaf [8031164392]) (.leaf [5037070024]))) (.node 228 (.node 49 (.leaf [7005949048]) (.leaf [6064544008])) (.node 113 (.leaf [8757688168]) (.leaf [7101582184])))) (.node 459 (.node 92 (.node 39 (.leaf [7426090504]) (.leaf [9134613496])) (.node 225 (.leaf [6653925640]) (.leaf [7023864952]))) (.node 109 (.node 61 (.leaf [8129668984]) (.leaf [7444601704])) (.node 245 (.leaf [5499762280]) (.leaf [6462282952])))))
private def predLeaf3 : Tree := (.node 1091 (.node 363 (.node 207 (.node 193 (.leaf [7686919288]) (.leaf [4915418824])) (.node 102 (.leaf [6636955240]) (.leaf [7373594728]))) (.node 426 (.node 214 (.leaf [6116904136]) (.leaf [7998501736])) (.node 7 (.leaf [5885835976]) (.leaf [5728352968])))) (.node 444 (.node 285 (.node 108 (.leaf [9655675768]) (.leaf [5614335592])) (.node 27 (.leaf [7573716088]) (.leaf [6597380968]))) (.node 99 (.node 36 (.leaf [4256093896]) (.leaf [7149665800])) (.node 147 (.leaf [5228113096]) (.node 200 (.leaf [6154631272]) (.leaf [5670149320]))))))
private def predLeaf4 : Tree := (.node 1128 (.node 558 (.node 247 (.node 52 (.leaf [10001295352]) (.leaf [7144570744])) (.node 70 (.leaf [6210812680]) (.leaf [7442548840]))) (.node 294 (.node 102 (.leaf [5714709256]) (.leaf [6996511864])) (.node 55 (.leaf [5651261704]) (.leaf [5176278280])))) (.node 489 (.node 138 (.node 118 (.leaf [6866101864]) (.leaf [4741565128])) (.node 130 (.leaf [8220938104]) (.leaf [7014427768]))) (.node 345 (.node 39 (.leaf [8584232824]) (.leaf [5335170760])) (.node 113 (.leaf [6444603496]) (.leaf [6163311304])))))
private def predLeaf5 : Tree := (.node 1576 (.node 453 (.node 302 (.node 18 (.leaf [5607257704]) (.leaf [6858034696])) (.node 117 (.leaf [8340536440]) (.leaf [5536001224]))) (.node 113 (.node 7 (.leaf [5180397256]) (.leaf [5022914248])) (.node 654 (.leaf [6462519400]) (.leaf [7167192184])))) (.node 778 (.node 650 (.node 484 (.leaf [8847197704]) (.leaf [4734487240])) (.node 114 (.leaf [5911841032]) (.leaf [11084189176]))) (.node 282 (.node 181 (.leaf [5705272072]) (.leaf [5871680200])) (.node 133 (.leaf [6608319688]) (.leaf [6849862504])))))
private def predLeaf6 : Tree := (.node 906 (.node 575 (.node 214 (.node 181 (.leaf [7087181320]) (.leaf [5758757128])) (.node 309 (.leaf [10785882808]) (.leaf [6279534856]))) (.node 147 (.node 57 (.leaf [4849060552]) (.leaf [7740942856])) (.node 171 (.leaf [5775578728]) (.leaf [7641081352])))) (.node 452 (.node 251 (.node 136 (.leaf [11669955256]) (.leaf [4903758088])) (.node 194 (.leaf [5389356232]) (.leaf [8344659832]))) (.node 348 (.node 54 (.leaf [5858036488]) (.leaf [7659592552])) (.node 1 (.leaf [6677273800]) (.leaf [5319605512])))))
private def predLeaf7 : Tree := (.node 499 (.node 389 (.node 130 (.node 10 (.leaf [7581875320]) (.leaf [10026696376])) (.node 157 (.leaf [6851946088]) (.leaf [5875952392]))) (.node 66 (.node 40 (.leaf [7157755000]) (.leaf [6981756424])) (.node 25 (.leaf [4475133640]) (.leaf [7215240808])))) (.node 485 (.node 212 (.node 137 (.leaf [8213492584]) (.leaf [5337521416])) (.node 95 (.leaf [6100826824]) (.leaf [6539006728]))) (.node 561 (.node 490 (.leaf [6716738680]) (.leaf [9626904568])) (.node 41 (.leaf [5679328456]) (.node 106 (.leaf [5166241480]) (.leaf [6605846632]))))))
private def predLeaf8 : Tree := (.node 1156 (.node 467 (.node 124 (.node 8 (.leaf [4841982664]) (.leaf [8557580152])) (.node 58 (.leaf [9044342632]) (.leaf [8507763208]))) (.node 434 (.node 99 (.leaf [6425803528]) (.leaf [5697244360])) (.node 200 (.leaf [9111480184]) (.leaf [5315062024])))) (.node 608 (.node 438 (.node 206 (.leaf [5996658184]) (.leaf [8867718136])) (.node 88 (.leaf [9080174440]) (.leaf [4546797256]))) (.node 113 (.node 59 (.leaf [5848599304]) (.leaf [9457099768])) (.node 2 (.leaf [5550161608]) (.leaf [5469091432])))))
private def predLeaf9 : Tree := (.node 1411 (.node 540 (.node 398 (.node 206 (.leaf [4851236104]) (.leaf [6993189736])) (.node 129 (.leaf [7073025544]) (.leaf [5866515208]))) (.node 208 (.node 31 (.leaf [5887473256]) (.leaf [5902084360])) (.node 558 (.leaf [7436320264]) (.leaf [5920000264])))) (.node 188 (.node 98 (.node 96 (.leaf [8936672248]) (.leaf [7729203304])) (.node 56 (.leaf [7801278328]) (.leaf [7192623880]))) (.node 597 (.node 101 (.leaf [7382183032]) (.leaf [5010303688])) (.node 154 (.leaf [7725202552]) (.leaf [4486321864])))))
private def predLeaf10 : Tree := (.node 782 (.node 458 (.node 349 (.node 269 (.leaf [6019279624]) (.leaf [7597348840])) (.node 83 (.leaf [5480848648]) (.leaf [6086671048]))) (.node 75 (.node 37 (.leaf [4922899720]) (.leaf [7765035112])) (.node 73 (.leaf [9065559016]) (.leaf [8279102584])))) (.node 524 (.node 149 (.node 123 (.leaf [6449965768]) (.leaf [5199849736])) (.node 126 (.leaf [8144538616]) (.leaf [5422557448]))) (.node 332 (.node 126 (.leaf [7188588136]) (.leaf [6877981816])) (.node 198 (.leaf [4654292680]) (.leaf [5576586856])))))
private def predLeaf11 : Tree := (.node 1090 (.node 539 (.node 178 (.node 143 (.leaf [5840571592]) (.leaf [8306372584])) (.node 299 (.leaf [4218345160]) (.leaf [5994968680]))) (.node 170 (.node 133 (.leaf [10508687848]) (.leaf [10241687224])) (.node 107 (.leaf [7106822008]) (.leaf [4557985480])))) (.node 455 (.node 253 (.node 18 (.leaf [7196747272]) (.leaf [4847607496])) (.node 21 (.leaf [7525203832]) (.leaf [11125759672]))) (.node 358 (.node 116 (.leaf [6433962760]) (.leaf [5936765032])) (.node 31 (.leaf [4703816392]) (.node 208 (.leaf [6009842440]) (.leaf [4213626568]))))))
private def predLeaf12 : Tree := (.node 674 (.node 423 (.node 325 (.node 149 (.leaf [7587911656]) (.leaf [6820837480])) (.node 8 (.leaf [5568826120]) (.leaf [5122198216]))) (.node 157 (.node 34 (.leaf [6249371752]) (.leaf [6658329448])) (.node 3 (.leaf [4474525384]) (.leaf [6432286312])))) (.node 447 (.node 311 (.node 39 (.leaf [5030395144]) (.leaf [7944605560])) (.node 79 (.leaf [9255332728]) (.leaf [7409667592]))) (.node 178 (.node 157 (.leaf [5307345160]) (.leaf [11108369080])) (.node 236 (.leaf [6963928264]) (.leaf [9082708984])))))
private def predLeaf13 : Tree := (.node 1068 (.node 551 (.node 279 (.node 222 (.leaf [10139405176]) (.leaf [8500147048])) (.node 1 (.leaf [7740676072]) (.leaf [7963567624]))) (.node 249 (.node 175 (.leaf [9051403240]) (.leaf [5929687144])) (.node 111 (.leaf [7982078824]) (.leaf [8496146296])))) (.node 87 (.node 25 (.node 11 (.leaf [7130463352]) (.leaf [9575284408])) (.node 32 (.leaf [6999760072]) (.leaf [5012159752]))) (.node 485 (.node 193 (.leaf [4838170312]) (.leaf [4665480904])) (.node 163 (.leaf [4955102920]) (.node 76 (.leaf [5583800584]) (.leaf [9151663096]))))))
private def predLeaf14 : Tree := (.node 1047 (.node 531 (.node 250 (.node 53 (.leaf [6423313096]) (.leaf [7083106408])) (.node 197 (.leaf [8292216808]) (.leaf [5443139176]))) (.node 229 (.node 146 (.leaf [4811311816]) (.leaf [5737829992])) (.node 197 (.leaf [7940193400]) (.leaf [6653365768])))) (.node 434 (.node 118 (.node 81 (.leaf [6234270472]) (.leaf [9366828904])) (.node 146 (.leaf [5229693640]) (.leaf [6156211816]))) (.node 163 (.node 150 (.leaf [5845719304]) (.leaf [5911788808])) (.node 9 (.leaf [6577289992]) (.leaf [8494093432])))))
private def predLeaf15 : Tree := (.node 738 (.node 423 (.node 192 (.node 46 (.leaf [7731238888]) (.leaf [5171489992])) (.node 42 (.leaf [6098008168]) (.leaf [7131190024]))) (.node 145 (.node 33 (.leaf [6392698984]) (.leaf [6801656680])) (.node 15 (.leaf [4854077128]) (.leaf [6575613544])))) (.node 420 (.node 322 (.node 274 (.leaf [6055562440]) (.leaf [5484096712])) (.node 60 (.leaf [5730069256]) (.leaf [5450672392]))) (.node 29 (.node 14 (.leaf [6410614888]) (.leaf [5667011272])) (.node 144 (.leaf [11567918584]) (.node 30 (.leaf [5119655176]) (.leaf [4945665736]))))))
private def predLeaf16 : Tree := (.node 1336 (.node 642 (.node 447 (.node 269 (.leaf [5191638280]) (.leaf [7073669224])) (.node 21 (.leaf [5468588296]) (.leaf [4432666312]))) (.node 279 (.node 130 (.leaf [4653684424]) (.leaf [8051689576])) (.node 226 (.leaf [5958909448]) (.leaf [5550634600])))) (.node 361 (.node 247 (.node 219 (.leaf [7273790584]) (.leaf [6377291272])) (.node 64 (.leaf [5164412104]) (.leaf [6777687160]))) (.node 346 (.node 211 (.leaf [5836282120]) (.leaf [5098430152])) (.node 203 (.leaf [6278318344]) (.leaf [8159596408])))))
private def predLeaf17 : Tree := (.node 925 (.node 457 (.node 329 (.node 8 (.leaf [9388045288]) (.leaf [14836183480])) (.node 32 (.leaf [5743949416]) (.leaf [5116346056]))) (.node 75 (.node 71 (.leaf [6439106152]) (.leaf [10795342312])) (.node 315 (.leaf [6317831368]) (.leaf [6796693000])))) (.node 281 (.node 203 (.node 194 (.leaf [4677864136]) (.leaf [8107420168])) (.node 28 (.leaf [4504329928]) (.leaf [4972554952]))) (.node 117 (.node 84 (.leaf [7955666920]) (.leaf [4961572552])) (.node 48 (.leaf [7969341304]) (.leaf [5989046536])))))
private def predLeaf18 : Tree := (.node 1245 (.node 497 (.node 177 (.node 156 (.leaf [6793239400]) (.leaf [5390936776])) (.node 27 (.leaf [8991492616]) (.leaf [8711137144]))) (.node 400 (.node 125 (.leaf [10564173496]) (.leaf [6073031944])) (.node 191 (.leaf [9595209592]) (.leaf [7348233736])))) (.node 326 (.node 95 (.node 5 (.leaf [5982550792]) (.leaf [7298097256])) (.node 107 (.leaf [5332733128]) (.leaf [8507207656]))) (.node 146 (.node 19 (.leaf [5627423944]) (.leaf [9563903848])) (.node 13 (.leaf [6553942120]) (.leaf [5810338504])))))
private def predLeaf19 : Tree := (.node 1236 (.node 846 (.node 527 (.node 141 (.leaf [4630060744]) (.leaf [5088992968])) (.node 109 (.leaf [5645339848]) (.leaf [5611915528]))) (.node 200 (.node 30 (.leaf [5280898312]) (.leaf [5106908872])) (.node 16 (.leaf [6308394184]) (.leaf [6792280840])))) (.node 649 (.node 314 (.node 92 (.leaf [9577819000]) (.leaf [5851444840])) (.node 286 (.leaf [7286414536]) (.leaf [6921014392]))) (.node 70 (.node 40 (.leaf [5979609352]) (.leaf [4785359560])) (.node 239 (.leaf [7346180872]) (.node 110 (.leaf [7381679992]) (.leaf [6790604392]))))))
private def predLeaf20 : Tree := (.node 1181 (.node 496 (.node 325 (.node 235 (.leaf [9438317560]) (.leaf [6938930296])) (.node 52 (.leaf [4175877832]) (.leaf [8044734328]))) (.node 556 (.node 110 (.leaf [5259673288]) (.leaf [4701724360])) (.node 56 (.leaf [4978674376]) (.leaf [7749373816])))) (.node 381 (.node 243 (.node 147 (.leaf [5673831112]) (.leaf [6600349288])) (.node 47 (.leaf [5104899784]) (.leaf [9474149368]))) (.node 249 (.node 116 (.leaf [4794613000]) (.leaf [8780747896])) (.node 347 (.leaf [11877119992]) (.leaf [6512446312])))))
private def predLeaf21 : Tree := (.node 2037 (.node 1069 (.node 758 (.node 613 (.leaf [8262679672]) (.leaf [10992417256])) (.node 135 (.leaf [6125878024]) (.leaf [8816579704]))) (.node 599 (.node 283 (.leaf [5629774600]) (.leaf [6532822216])) (.node 151 (.leaf [7011683848]) (.leaf [5788667080])))) (.node 154 (.node 122 (.node 107 (.leaf [11006332408]) (.leaf [8184332152])) (.node 9 (.leaf [5405390440]) (.leaf [5250236104]))) (.node 61 (.node 57 (.leaf [6204037384]) (.leaf [4866276616])) (.node 171 (.leaf [4787535112]) (.leaf [8843849704])))))
private def predLeaf22 : Tree := (.node 922 (.node 457 (.node 143 (.node 74 (.leaf [5994772072]) (.leaf [5143226632])) (.node 264 (.leaf [4809219784]) (.leaf [6821428744]))) (.node 278 (.node 132 (.leaf [6288022792]) (.leaf [5086169800])) (.node 131 (.leaf [6012687976]) (.leaf [7525007224])))) (.node 580 (.node 321 (.node 244 (.leaf [7563224584]) (.leaf [7114311784])) (.node 219 (.leaf [7082257528]) (.leaf [7188028264]))) (.node 63 (.node 50 (.leaf [5400671848]) (.leaf [6768932968])) (.node 50 (.leaf [6025329352]) (.leaf [8447297032])))))
private def predLeaf23 : Tree := (.node 1913 (.node 757 (.node 508 (.node 165 (.leaf [7393839976]) (.leaf [6380381800])) (.node 246 (.leaf [9551407096]) (.leaf [4859198728]))) (.node 450 (.node 347 (.leaf [8482082680]) (.leaf [5835074248])) (.node 642 (.leaf [9019708264]) (.leaf [5239564552])))) (.node 218 (.node 198 (.node 90 (.leaf [8429906440]) (.leaf [6601706344])) (.node 15 (.leaf [8792220664]) (.leaf [4417902280]))) (.node 382 (.node 90 (.leaf [5512885864]) (.leaf [4973772040])) (.node 33 (.leaf [5773101832]) (.node 80 (.leaf [9850558312]) (.leaf [5474664136]))))))
private def predLeaf24 : Tree := (.node 1317 (.node 758 (.node 239 (.node 35 (.leaf [9033623416]) (.leaf [5250722056])) (.node 378 (.leaf [6233767432]) (.leaf [5791017736]))) (.node 240 (.node 67 (.leaf [6896821768]) (.leaf [6815340136])) (.node 316 (.leaf [6526650472]) (.leaf [6631804024])))) (.node 704 (.node 242 (.node 172 (.leaf [5873064040]) (.leaf [6601461256])) (.node 101 (.leaf [4640115400]) (.leaf [7073840248]))) (.node 146 (.node 38 (.leaf [5229497032]) (.leaf [7632835336])) (.node 17 (.leaf [6156015208]) (.leaf [8644441960])))))
private def predLeaf25 : Tree := (.node 591 (.node 327 (.node 130 (.node 126 (.leaf [4970462920]) (.leaf [4489565896])) (.node 94 (.leaf [4410824392]) (.leaf [4966694152]))) (.node 143 (.node 119 (.leaf [7114767112]) (.leaf [5247412936])) (.node 114 (.leaf [4147566280]) (.leaf [7331355496])))) (.node 501 (.node 244 (.node 205 (.leaf [7173872488]) (.leaf [8990061544])) (.node 42 (.leaf [5230127368]) (.leaf [6349036744]))) (.node 15 (.node 4 (.leaf [4802172616]) (.leaf [8782783480])) (.node 106 (.leaf [6523709032]) (.leaf [4635396808])))))
private def predLeaf26 : Tree := (.node 1251 (.node 349 (.node 100 (.node 42 (.leaf [7668667144]) (.leaf [6003657928])) (.node 156 (.leaf [5347059976]) (.leaf [7885255528]))) (.node 127 (.node 31 (.leaf [7113090664]) (.leaf [9760803832])) (.node 703 (.leaf [5615106760]) (.leaf [8230875112])))) (.node 759 (.node 527 (.node 458 (.leaf [7036419592]) (.leaf [7739998072])) (.node 74 (.leaf [11279071720]) (.leaf [4482488008]))) (.node 311 (.node 48 (.leaf [7329302632]) (.leaf [9103234168])) (.node 121 (.leaf [7513197688]) (.leaf [4747610824])))))
private def predLeaf27 : Tree := (.node 774 (.node 414 (.node 118 (.node 48 (.leaf [5538015496]) (.leaf [6377094664])) (.node 15 (.leaf [7608830824]) (.leaf [5135015176]))) (.node 165 (.node 11 (.leaf [8107691896]) (.leaf [5934344968])) (.node 116 (.leaf [5411965192]) (.leaf [7512414184])))) (.node 524 (.node 344 (.node 33 (.leaf [4597061320]) (.leaf [6669977704])) (.node 105 (.leaf [6173874280]) (.leaf [6050065096]))) (.node 115 (.node 98 (.leaf [6744788488]) (.leaf [5761375432])) (.node 70 (.leaf [6110426728]) (.node 214 (.leaf [5337622792]) (.leaf [6574677256]))))))
private def predLeaf28 : Tree := (.node 850 (.node 143 (.node 44 (.node 25 (.leaf [5107789000]) (.leaf [4909668040])) (.node 21 (.leaf [7334170120]) (.leaf [6721064056]))) (.node 371 (.node 12 (.leaf [6793047160]) (.leaf [4756864264])) (.node 274 (.leaf [9007211512]) (.leaf [5175246088])))) (.node 1155 (.node 962 (.node 145 (.leaf [5390740168]) (.leaf [7317199720])) (.node 107 (.leaf [4762672840]) (.leaf [7885710856]))) (.node 454 (.node 95 (.leaf [4589983432]) (.leaf [5758433992])) (.node 94 (.leaf [5508303112]) (.leaf [9306362728])))))
private def predLeaf29 : Tree := (.node 1169 (.node 642 (.node 169 (.node 137 (.leaf [6347815624]) (.leaf [5645510920])) (.node 367 (.leaf [10672636600]) (.leaf [4828527880]))) (.node 128 (.node 30 (.leaf [6371006056]) (.leaf [5483891464])) (.node 248 (.leaf [6164437096]) (.leaf [5925927688])))) (.node 493 (.node 380 (.node 199 (.leaf [5246909704]) (.leaf [7546346344])) (.node 67 (.leaf [6217922152]) (.leaf [5523859720]))) (.node 110 (.node 100 (.leaf [6564027592]) (.leaf [7468629112])) (.node 120 (.leaf [9913450168]) (.node 108 (.leaf [6738699880]) (.leaf [8200107880]))))))
private def predLeaf30 : Tree := (.node 1063 (.node 290 (.node 141 (.node 49 (.leaf [7674440824]) (.leaf [12115765432])) (.node 41 (.leaf [8100246376]) (.leaf [7655741416]))) (.node 316 (.node 5 (.leaf [5362923112]) (.leaf [7748157304])) (.node 278 (.leaf [6317201512]) (.leaf [5904702664])))) (.node 278 (.node 144 (.node 132 (.leaf [8445865960]) (.leaf [5408599240])) (.node 21 (.leaf [9300309112]) (.leaf [5052995272]))) (.node 148 (.node 142 (.leaf [6335117416]) (.leaf [7440921448])) (.node 55 (.leaf [5345151688]) (.leaf [4870168264])))))
private def predLeaf31 : Tree := (.node 1530 (.node 1120 (.node 297 (.node 154 (.leaf [5498865928]) (.leaf [6998171752])) (.node 474 (.leaf [6882307192]) (.leaf [6592085512]))) (.node 125 (.node 2 (.leaf [7955321608]) (.leaf [4936023304])) (.node 139 (.leaf [8966928232]) (.leaf [6365285128])))) (.node 634 (.node 226 (.node 52 (.leaf [6884968552]) (.leaf [5760784648])) (.node 265 (.leaf [5354405128]) (.leaf [6959779336]))) (.node 31 (.node 3 (.leaf [5774227048]) (.leaf [9312547816])) (.node 8 (.leaf [5788838152]) (.node 16 (.leaf [5631355144]) (.leaf [6455823208]))))))
private def predLeaf32 : Tree := (.node 1230 (.node 1054 (.node 695 (.node 592 (.leaf [10658480824]) (.leaf [6307764328])) (.node 104 (.leaf [5806754056]) (.leaf [8823426040]))) (.node 127 (.node 98 (.leaf [5605731016]) (.leaf [5573151496])) (.node 18 (.leaf [5399162056]) (.leaf [7532190568])))) (.node 362 (.node 319 (.node 142 (.leaf [5645134600]) (.leaf [6361249384])) (.node 35 (.leaf [7895485288]) (.leaf [7611956344]))) (.node 369 (.node 11 (.leaf [7454473336]) (.leaf [9899294392])) (.node 147 (.leaf [5452647112]) (.leaf [6379165288])))))
private def predLeaf33 : Tree := (.node 1248 (.node 239 (.node 96 (.node 65 (.leaf [7891484536]) (.leaf [5973424840])) (.node 32 (.leaf [4730912008]) (.leaf [7651788904]))) (.node 660 (.node 345 (.leaf [8165856376]) (.leaf [4597648072])) (.node 147 (.leaf [5551926472]) (.leaf [6478444648])))) (.node 856 (.node 703 (.node 387 (.leaf [5013495496]) (.leaf [5569842376])) (.node 33 (.leaf [5659014760]) (.leaf [5031411400]))) (.node 62 (.node 50 (.leaf [5881722472]) (.leaf [6232896712])) (.node 480 (.leaf [10395441640]) (.leaf [7889431672])))))
private def predLeaf34 : Tree := (.node 768 (.node 327 (.node 148 (.node 124 (.leaf [8235764728]) (.leaf [7411957624])) (.node 45 (.leaf [5904111880]) (.leaf [4802575624]))) (.node 358 (.node 97 (.leaf [6320716552]) (.leaf [5097266440])) (.leaf [6526528264,6119693512]))) (.node 550 (.node 289 (.node 212 (.leaf [5774682376]) (.leaf [6600244744])) (.node 228 (.leaf [5515648264]) (.leaf [7655912296]))) (.node 186 (.node 178 (.leaf [5008952008]) (.leaf [5950081288])) (.node 203 (.leaf [5792598280]) (.leaf [7673876344])))))
private def predLeaf35 : Tree := (.node 949 (.node 390 (.node 232 (.node 153 (.leaf [6893127784]) (.leaf [8152396552])) (.node 11 (.leaf [9142086520]) (.leaf [5542489288]))) (.node 135 (.node 61 (.leaf [6469007464]) (.leaf [4545126088])) (.node 129 (.leaf [10995122872]) (.leaf [7597800568])))) (.node 104 (.node 35 (.node 30 (.leaf [5734394632]) (.leaf [5560405192])) (.node 39 (.leaf [6027991144]) (.leaf [5595974344]))) (.node 593 (.node 422 (.leaf [12402419896]) (.leaf [8938157032])) (.node 78 (.leaf [6575180920]) (.node 34 (.leaf [7868832616]) (.leaf [5613890248]))))))
private def predLeaf36 : Tree := (.node 1155 (.node 865 (.node 237 (.node 54 (.leaf [5766510184]) (.leaf [8382900088])) (.node 195 (.leaf [6886513864]) (.leaf [9586963576]))) (.node 158 (.node 127 (.leaf [7296745336]) (.leaf [4354201288])) (.node 64 (.leaf [9038416888]) (.leaf [4910071048])))) (.node 604 (.node 349 (.node 142 (.leaf [5713169608]) (.leaf [8178970600])) (.node 109 (.leaf [5174738632]) (.leaf [4616789704]))) (.node 67 (.node 49 (.leaf [8768352232]) (.leaf [7826947192])) (.node 234 (.leaf [10114285240]) (.leaf [4893739720])))))
private def predLeaf37 : Tree := (.node 584 (.node 346 (.node 244 (.node 97 (.leaf [7664439160]) (.leaf [5116447432])) (.node 6 (.leaf [6042965608]) (.leaf [8379091960]))) (.node 218 (.node 89 (.leaf [8106475384]) (.leaf [5103385864])) (.node 13 (.leaf [5798542600]) (.leaf [6464043784])))) (.node 646 (.node 113 (.node 2 (.leaf [6306560776]) (.leaf [8380847224])) (.node 507 (.leaf [6568103032]) (.leaf [8247924712]))) (.node 163 (.node 73 (.leaf [6743571976]) (.leaf [7112530792])) (.node 76 (.leaf [6693435496]) (.leaf [7017943816])))))
private def predLeaf38 : Tree := (.node 1129 (.node 236 (.node 73 (.node 66 (.leaf [5935925512]) (.leaf [4425864904])) (.node 102 (.leaf [6304884328]) (.leaf [7721522296]))) (.node 539 (.node 239 (.leaf [7036455016]) (.leaf [9127930744])) (.node 50 (.leaf [5166426376]) (.leaf [6127852744])))) (.node 827 (.node 325 (.node 85 (.leaf [7590355048]) (.leaf [5703732424])) (.node 355 (.leaf [7455791080]) (.leaf [5262716104]))) (.node 122 (.node 60 (.leaf [6189234280]) (.leaf [5909837416])) (.node 45 (.leaf [8368744312]) (.leaf [6741519112])))))
private def predLeaf39 : Tree := (.node 1067 (.node 593 (.node 446 (.node 288 (.leaf [4724285128]) (.leaf [6264045064])) (.node 13 (.leaf [5001235144]) (.leaf [6736424056]))) (.node 183 (.node 130 (.leaf [5927753320]) (.leaf [7440072568])) (.node 161 (.leaf [6165072136]) (.leaf [5210881288])))) (.node 776 (.node 607 (.node 270 (.leaf [6418074472]) (.leaf [12599494840])) (.node 27 (.leaf [7812791416]) (.leaf [6836456296]))) (.node 130 (.node 28 (.leaf [6295447144]) (.leaf [6525963784])) (.node 51 (.leaf [7807766392]) (.node 104 (.leaf [8176086136]) (.leaf [4706049736]))))))
private def predLeaf40 : Tree := (.node 1137 (.node 670 (.node 186 (.node 54 (.leaf [7994173960]) (.leaf [6737483368])) (.node 236 (.leaf [4533360328]) (.leaf [6449888008]))) (.node 225 (.node 49 (.leaf [5277690568]) (.leaf [8597890936])) (.node 117 (.leaf [5273921800]) (.leaf [10450927288])))) (.node 277 (.node 145 (.node 3 (.leaf [5959785736]) (.leaf [7255858024])) (.node 130 (.leaf [4693163272]) (.leaf [8566585192]))) (.node 235 (.node 189 (.leaf [5427268360]) (.leaf [7234987528])) (.node 4 (.leaf [4726675144]) (.leaf [8707286008])))))
private def predLeaf41 : Tree := (.node 752 (.node 441 (.node 298 (.node 155 (.leaf [6448211560]) (.leaf [5928160456])) (.node 18 (.leaf [8393961448]) (.leaf [8439051016]))) (.node 298 (.node 148 (.leaf [9450657640]) (.leaf [5539609288])) (.node 11 (.leaf [5605678792]) (.leaf [6148832776])))) (.node 830 (.node 613 (.node 599 (.leaf [6271179976]) (.leaf [7807398760])) (.node 144 (.leaf [8594082808]) (.leaf [6441715816]))) (.node 110 (.node 63 (.leaf [4688444680]) (.leaf [6825080008])) (.node 173 (.leaf [6679034632]) (.leaf [9464572792])))))
private def predLeaf42 : Tree := (.node 659 (.node 485 (.node 346 (.node 320 (.leaf [6516526600]) (.leaf [8462915560])) (.node 126 (.leaf [6958562824]) (.leaf [5423959240]))) (.node 76 (.node 47 (.leaf [6496295176]) (.leaf [5144562376])) (.node 25 (.leaf [4764826888]) (.leaf [7232934664])))) (.node 162 (.node 38 (.node 20 (.leaf [5462518024]) (.leaf [6071080552])) (.node 46 (.leaf [5420190472]) (.leaf [4813545160]))) (.node 201 (.node 49 (.leaf [4885528264]) (.leaf [6150916360])) (.node 22 (.leaf [5354208520]) (.leaf [7936513144])))))
private def predLeaf43 : Tree := (.node 1069 (.node 841 (.node 195 (.node 33 (.leaf [8032194424]) (.leaf [7251445864])) (.node 490 (.leaf [5162478280]) (.leaf [5372124424]))) (.node 15 (.node 14 (.leaf [4717237960]) (.leaf [6573609736])) (.node 69 (.leaf [6438774376]) (.leaf [7805345896])))) (.node 346 (.node 257 (.node 86 (.leaf [5262125320]) (.leaf [7980018184])) (.node 38 (.leaf [4834170568]) (.leaf [9360903160]))) (.node 37 (.node 30 (.leaf [5704161544]) (.leaf [5530172104])) (.node 339 (.leaf [4760108296]) (.node 84 (.leaf [5972208328]) (.leaf [8583735160]))))))
private def predLeaf44 : Tree := (.node 1412 (.node 893 (.node 609 (.node 531 (.leaf [8149433464]) (.leaf [6537432184])) (.node 5 (.leaf [7220831752]) (.leaf [10879171048]))) (.node 272 (.node 255 (.leaf [8703333496]) (.leaf [5588511496])) (.node 87 (.leaf [6955814008]) (.leaf [5682936520])))) (.node 626 (.node 438 (.node 340 (.leaf [6292160008]) (.leaf [4872322312])) (.node 32 (.leaf [5570013448]) (.leaf [10597139128]))) (.node 133 (.node 99 (.leaf [10893086200]) (.leaf [5766921928])) (.node 192 (.leaf [6585043048]) (.leaf [6664878856])))))
private def predLeaf45 : Tree := (.node 1002 (.node 594 (.node 230 (.node 179 (.leaf [6088939624]) (.leaf [6659853832])) (.node 47 (.leaf [7028173576]) (.leaf [5676440776]))) (.node 28 (.node 4 (.leaf [6174776584]) (.leaf [7470848872])) (.node 370 (.leaf [4824733384]) (.leaf [7393131640])))) (.node 186 (.node 119 (.node 58 (.leaf [9837952696]) (.leaf [7449978376])) (.node 17 (.leaf [6663202408]) (.leaf [4311733960]))) (.node 414 (.node 258 (.leaf [8602242040]) (.leaf [5305805512])) (.node 22 (.leaf [12886149304]) (.node 33 (.leaf [5602391656]) (.leaf [4974788296]))))))
private def predLeaf46 : Tree := (.node 1292 (.node 705 (.node 84 (.node 63 (.leaf [6486170824]) (.leaf [5515451656])) (.node 516 (.leaf [7280593768]) (.leaf [8022389608]))) (.node 188 (.node 118 (.leaf [4977497800]) (.leaf [5673499336])) (.node 290 (.leaf [7040070856]) (.leaf [5423368456])))) (.node 1424 (.node 705 (.node 440 (.leaf [8906462056]) (.leaf [6711286024])) (.node 210 (.leaf [8316660232]) (.leaf [4383397576]))) (.node 120 (.node 78 (.leaf [8920377208]) (.leaf [6698675320])) (.node 339 (.leaf [4488502984]) (.leaf [6788600584])))))
private def predLeaf47 : Tree := (.node 1084 (.node 224 (.node 173 (.node 143 (.leaf [6884281864]) (.leaf [5698729576])) (.node 33 (.leaf [5713340680]) (.leaf [8889071464]))) (.node 685 (.node 582 (.leaf [7117057144]) (.leaf [6232266856])) (.node 51 (.leaf [5731256584]) (.leaf [5709887080])))) (.node 222 (.node 201 (.node 80 (.leaf [5819768008]) (.leaf [6692932456])) (.node 3 (.leaf [10058655736]) (.leaf [4509128392]))) (.node 122 (.node 89 (.leaf [8749570024]) (.leaf [5323664584])) (.node 255 (.leaf [4968060616]) (.node 115 (.leaf [7355986792]) (.leaf [7536458872]))))))
private def predLeaf48 : Tree := (.node 752 (.node 354 (.node 169 (.node 49 (.leaf [7240122232]) (.leaf [7435822600])) (.node 154 (.leaf [8745569272]) (.leaf [7001520904]))) (.node 337 (.node 234 (.leaf [5469863176]) (.leaf [7060626280])) (.node 57 (.leaf [5897927368]) (.leaf [4560166600])))) (.node 406 (.node 199 (.node 102 (.leaf [4481425096]) (.leaf [5389519624])) (.node 111 (.leaf [8785401832]) (.leaf [9299469304]))) (.node 58 (.node 36 (.leaf [8092000360]) (.leaf [4837116616])) (.node 75 (.leaf [7555420936]) (.leaf [11188372456])))))
private def predLeaf49 : Tree := (.node 1198 (.node 458 (.node 248 (.node 89 (.leaf [5807901448]) (.leaf [5981912776])) (.node 111 (.leaf [7573932136]) (.leaf [8087999608]))) (.node 457 (.node 298 (.leaf [6511479928]) (.leaf [5689292392])) (.node 226 (.leaf [4580792008]) (.leaf [8127832168])))) (.node 909 (.node 238 (.node 43 (.leaf [4650695944]) (.leaf [5806225000])) (.node 614 (.leaf [10052943544]) (.leaf [7399951480]))) (.node 179 (.node 98 (.leaf [7336460152]) (.leaf [4553088712])) (.node 24 (.leaf [10317584872]) (.leaf [6245219080])))))
private def predLeaf50 : Tree := (.node 1583 (.node 1108 (.node 908 (.node 21 (.leaf [5730442504]) (.leaf [7495584616])) (.node 22 (.leaf [5577358600]) (.leaf [4933454536]))) (.node 207 (.node 193 (.leaf [5874583816]) (.leaf [4667662024])) (.node 48 (.leaf [5997180520]) (.leaf [6836259688])))) (.node 185 (.node 157 (.node 11 (.leaf [9066589048]) (.leaf [5466991816])) (.node 8 (.leaf [6393509992]) (.leaf [4944612040]))) (.node 126 (.node 108 (.leaf [4722359560]) (.leaf [10919625400])) (.node 435 (.leaf [5871130216]) (.leaf [5484907720])))))
private def predLeaf51 : Tree := (.node 1131 (.node 551 (.node 392 (.node 207 (.leaf [5061999880]) (.leaf [7203953512])) (.node 27 (.leaf [5796787816]) (.leaf [8862659560]))) (.node 176 (.node 117 (.leaf [4688287432]) (.leaf [7793335144])) (.node 52 (.leaf [4438546120]) (.leaf [8307402616])))) (.node 235 (.node 77 (.node 3 (.leaf [7772464648]) (.leaf [8150830072])) (.node 50 (.leaf [5550762760]) (.leaf [7327022968]))) (.node 475 (.node 191 (.leaf [7326725320]) (.leaf [6812290168])) (.node 1 (.leaf [4660584136]) (.node 102 (.leaf [5969144584]) (.leaf [6808657096]))))))
private def predLeaf52 : Tree := (.node 915 (.node 511 (.node 400 (.node 183 (.leaf [8103473128]) (.leaf [6997940488])) (.node 30 (.leaf [5098006792]) (.leaf [4924017352]))) (.node 304 (.node 196 (.leaf [7751449720]) (.leaf [8960560120])) (.node 3 (.leaf [7362557128]) (.leaf [7588941688])))) (.node 451 (.node 146 (.node 5 (.leaf [5040949960]) (.leaf [5133663496])) (.node 239 (.leaf [5967468136]) (.leaf [6104675944]))) (.node 56 (.node 28 (.leaf [5410613512]) (.leaf [6388546312])) (.node 178 (.leaf [6092209672]) (.leaf [9514460152])))))
private def predLeaf53 : Tree := (.node 1125 (.node 512 (.node 216 (.node 181 (.leaf [7033772296]) (.leaf [5943056488])) (.node 49 (.leaf [7561194616]) (.leaf [12002519224]))) (.node 197 (.node 15 (.leaf [7634911096]) (.leaf [6385092712])) (.node 23 (.leaf [5720685832]) (.leaf [8302990456])))) (.node 490 (.node 299 (.node 161 (.leaf [5983024744]) (.leaf [10345310200])) (.node 21 (.leaf [9187062904]) (.leaf [5738601736]))) (.node 91 (.node 77 (.leaf [6940087048]) (.leaf [5090928904])) (.node 8 (.leaf [5231905480]) (.leaf [5363567368])))))
private def predLeaf54 : Tree := (.node 1496 (.node 917 (.node 435 (.node 292 (.leaf [4828905160]) (.leaf [5628234952])) (.node 11 (.leaf [8094035944]) (.leaf [5105855176]))) (.node 433 (.node 21 (.leaf [10381142008]) (.leaf [9072056296])) (.node 117 (.leaf [5031512776]) (.leaf [6252038920])))) (.node 191 (.node 28 (.node 6 (.leaf [5958030952]) (.leaf [8294157304])) (.node 40 (.leaf [6188547592]) (.leaf [6268567240]))) (.node 153 (.node 50 (.leaf [5018451208]) (.leaf [4450754248])) (.node 86 (.leaf [5241158920]) (.leaf [6955617400])))))
private def predLeaf55 : Tree := (.node 868 (.node 358 (.node 274 (.node 256 (.leaf [6089574664]) (.leaf [7051250536])) (.node 33 (.leaf [5518108936]) (.leaf [10545234616]))) (.node 291 (.node 246 (.leaf [4869136072]) (.leaf [8414486632])) (.node 28 (.leaf [6973533304]) (.leaf [4622384392])))) (.node 491 (.node 300 (.node 199 (.leaf [6824450152]) (.leaf [6219949672])) (.node 29 (.leaf [7636587640]) (.leaf [7732268920]))) (.node 320 (.node 146 (.leaf [7918676488]) (.leaf [7418944360])) (.node 8 (.leaf [6248003176]) (.node 212 (.leaf [6090520168]) (.leaf [7341227128]))))))
private def predLeaf56 : Tree := (.node 643 (.node 359 (.node 169 (.node 120 (.leaf [9786048184]) (.leaf [5202193096])) (.node 176 (.leaf [8522393464]) (.leaf [5198424328]))) (.node 146 (.node 103 (.leaf [5339400904]) (.leaf [10375429816])) (.node 131 (.leaf [6265919080]) (.leaf [7778238328])))) (.node 397 (.node 251 (.node 115 (.leaf [7620755320]) (.leaf [4522417864])) (.node 68 (.leaf [5177781448]) (.leaf [6032316520]))) (.node 200 (.node 12 (.leaf [6104299624]) (.leaf [7159490056])) (.node 151 (.leaf [5619817672]) (.leaf [4940799688])))))
private def predLeaf57 : Tree := (.node 1567 (.node 426 (.node 157 (.node 119 (.leaf [8318463976]) (.leaf [6179110408])) (.node 261 (.leaf [5881928968]) (.leaf [5664377608]))) (.node 341 (.node 118 (.leaf [5217749704]) (.leaf [6473731192])) (.node 627 (.leaf [5125946632]) (.leaf [6603537160])))) (.node 1069 (.node 303 (.node 134 (.leaf [9389075320]) (.leaf [6441029128])) (.node 736 (.leaf [7776185464]) (.leaf [5366745352]))) (.node 201 (.node 117 (.leaf [5192755912]) (.leaf [6413282056])) (.node 212 (.leaf [5661436168]) (.leaf [6486998536])))))
private def predLeaf58 : Tree := (.node 682 (.node 489 (.node 143 (.node 86 (.leaf [5402402056]) (.leaf [7116860536])) (.node 303 (.leaf [7155077896]) (.leaf [5679352072]))) (.node 141 (.node 14 (.leaf [4641740488]) (.leaf [6363276904])) (.node 2 (.leaf [7649211592]) (.leaf [4629913288])))) (.node 410 (.node 211 (.node 153 (.leaf [6779881576]) (.leaf [8039150344])) (.node 147 (.leaf [6059175112]) (.leaf [6985693288]))) (.node 174 (.node 31 (.leaf [5454674632]) (.leaf [6233847400])) (.node 69 (.leaf [5048295112]) (.leaf [7059409768])))))
private def predLeaf59 : Tree := (.node 653 (.node 376 (.node 133 (.node 80 (.leaf [7484554360]) (.leaf [9801114616])) (.node 236 (.leaf [7320426760]) (.leaf [5482728136]))) (.node 139 (.node 85 (.leaf [5325245128]) (.leaf [8073935992])) (.node 8 (.leaf [6409246312]) (.leaf [6251763304])))) (.node 898 (.node 258 (.node 5 (.leaf [7764082552]) (.leaf [9283046392])) (.node 193 (.leaf [8611561576]) (.leaf [5500644040]))) (.node 88 (.node 10 (.leaf [9836946424]) (.leaf [5267041480])) (.node 68 (.leaf [5339024584]) (.node 133 (.leaf [6193559656]) (.leaf [5807704840]))))))
private def predLeaf60 : Tree := (.node 905 (.node 554 (.node 310 (.node 147 (.leaf [5269273864]) (.leaf [8625476728])) (.node 76 (.leaf [10817588728]) (.leaf [5825620744]))) (.node 181 (.node 147 (.leaf [4424801992]) (.leaf [10667796472])) (.node 28 (.leaf [5287189768]) (.leaf [10001039032])))) (.node 493 (.node 335 (.node 29 (.leaf [6488675080]) (.leaf [6584356360])) (.node 136 (.leaf [13823934904]) (.leaf [4749235912]))) (.node 417 (.node 238 (.leaf [7993229176]) (.leaf [6193314568])) (.node 440 (.leaf [7374480904]) (.leaf [8134678504])))))
private def predLeaf61 : Tree := (.node 1214 (.node 759 (.node 49 (.node 7 (.leaf [6630325768]) (.leaf [6472842760])) (.node 474 (.leaf [6096919816]) (.leaf [5822679304]))) (.node 239 (.node 8 (.leaf [6923208808]) (.leaf [6765725800])) (.node 171 (.leaf [9014684536]) (.leaf [5598001864])))) (.node 230 (.node 134 (.node 106 (.leaf [4496465608]) (.leaf [5325818632])) (.node 64 (.leaf [6014606536]) (.leaf [7202737000]))) (.node 262 (.node 208 (.leaf [4791156424]) (.leaf [7477108840])) (.node 83 (.leaf [6220418248]) (.node 147 (.leaf [5468572360]) (.leaf [6395090536]))))))
private def predLeaf62 : Tree := (.node 1026 (.node 568 (.node 447 (.node 265 (.leaf [5209538248]) (.leaf [8241162760])) (.node 76 (.leaf [5486488264]) (.leaf [8255498104]))) (.node 267 (.node 64 (.leaf [6628272904]) (.leaf [5625591400])) (.node 149 (.leaf [7846286536]) (.leaf [8844879736])))) (.node 914 (.node 884 (.node 605 (.leaf [7331851384]) (.leaf [5428284616])) (.node 24 (.leaf [5968947976]) (.leaf [7178767480]))) (.node 239 (.node 40 (.leaf [12486248632]) (.leaf [7200684136])) (.node 80 (.leaf [7547017192]) (.leaf [5430517000])))))
private def predLeaf63 : Tree := (.node 1273 (.node 565 (.node 268 (.node 27 (.leaf [7699545208]) (.leaf [6723210088])) (.node 248 (.leaf [8324452216]) (.leaf [6624237160]))) (.node 89 (.node 59 (.leaf [8094206968]) (.leaf [4892563144])) (.node 230 (.leaf [7979073400]) (.leaf [6336641800])))) (.node 601 (.node 264 (.node 72 (.leaf [4603961032]) (.leaf [6926023432])) (.node 73 (.leaf [6616169992]) (.leaf [6985128808]))) (.node 397 (.node 281 (.leaf [8453338984]) (.leaf [10864871416])) (.node 25 (.leaf [7532318584]) (.node 440 (.leaf [6909053032]) (.leaf [4797275848]))))))
private def predLeaf64 : Tree := (.node 1085 (.node 451 (.node 108 (.node 96 (.leaf [5733086824]) (.leaf [5492432584])) (.node 8 (.leaf [6157933768]) (.leaf [6000450760]))) (.node 257 (.node 68 (.leaf [7477564168]) (.leaf [5886433384])) (.node 293 (.leaf [7694152552]) (.leaf [6711833800])))) (.node 591 (.node 434 (.node 200 (.leaf [8898216040]) (.leaf [5629815496])) (.node 123 (.leaf [6607997800]) (.leaf [4424193736]))) (.node 48 (.node 26 (.leaf [8349669352]) (.leaf [6845316616])) (.node 116 (.leaf [10123600888]) (.leaf [6383048968])))))
private def predLeaf65 : Tree := (.node 1223 (.node 739 (.node 196 (.node 30 (.leaf [5034305800]) (.leaf [4860316360])) (.node 235 (.leaf [6037670152]) (.leaf [7138199656]))) (.node 249 (.node 4 (.leaf [6975691624]) (.leaf [7322094712])) (.node 97 (.leaf [7690344424]) (.leaf [7417727848])))) (.node 212 (.node 155 (.node 101 (.leaf [6955460200]) (.leaf [7692099688])) (.node 19 (.leaf [6435409096]) (.leaf [5921683048]))) (.node 119 (.node 43 (.leaf [5879355496]) (.leaf [7340010616])) (.node 18 (.leaf [7866771976]) (.leaf [14110589368])))))
private def predLeaf66 : Tree := (.node 1272 (.node 741 (.node 581 (.node 227 (.leaf [6610081384]) (.leaf [4961828104])) (.node 84 (.leaf [5858962120]) (.leaf [8470488952]))) (.node 205 (.node 139 (.leaf [4904771272]) (.leaf [4986502408])) (.node 112 (.leaf [4495857352]) (.leaf [7032774760])))) (.node 346 (.node 277 (.node 87 (.leaf [5721290344]) (.leaf [8439183208])) (.node 58 (.leaf [7107585544]) (.leaf [4363048648]))) (.node 435 (.node 392 (.leaf [6163326568]) (.leaf [7696967176])) (.node 51 (.leaf [6183938824]) (.leaf [6842567800])))))
private def predLeaf67 : Tree := (.node 940 (.node 668 (.node 349 (.node 225 (.leaf [7251525496]) (.leaf [6143777992])) (.node 201 (.leaf [5795387656]) (.leaf [8539443064]))) (.node 155 (.node 30 (.leaf [5141801224]) (.leaf [4967811784])) (.node 1 (.leaf [6030854920]) (.leaf [7679996776])))) (.node 277 (.node 225 (.node 145 (.leaf [5653675720]) (.leaf [4387053256])) (.node 18 (.leaf [6551632648]) (.leaf [12795450040]))) (.node 216 (.node 146 (.leaf [5121158344]) (.leaf [6047676520])) (.node 194 (.leaf [7176539656]) (.node 58 (.leaf [6751325032]) (.leaf [5058166024]))))))
private def predLeaf68 : Tree := (.node 1094 (.node 691 (.node 282 (.node 36 (.leaf [8132941000]) (.leaf [6831160840])) (.node 66 (.leaf [6029178472]) (.leaf [5335116040]))) (.node 104 (.node 28 (.leaf [8488995832]) (.leaf [5069323528])) (.node 93 (.leaf [7124043880]) (.leaf [4977065224])))) (.node 282 (.node 54 (.node 51 (.leaf [7119018856]) (.leaf [7487338600])) (.node 118 (.leaf [7559413624]) (.leaf [4382334664]))) (.node 277 (.node 63 (.leaf [6372924616]) (.leaf [4603352776])) (.node 181 (.leaf [6384406024]) (.leaf [7483337848])))))
private def predLeaf69 : Tree := (.node 670 (.node 386 (.node 284 (.node 92 (.leaf [11924662456]) (.leaf [7909143400])) (.node 89 (.leaf [6190185160]) (.leaf [10320675832]))) (.node 111 (.node 73 (.leaf [6926824648]) (.leaf [5156408008])) (.node 64 (.leaf [5114080456]) (.leaf [6727355512])))) (.node 888 (.node 356 (.node 152 (.leaf [5844806344]) (.leaf [5048098504])) (.node 199 (.leaf [8018538472]) (.leaf [6598039816]))) (.node 154 (.node 126 (.leaf [5066014408]) (.leaf [4585117384])) (.node 16 (.leaf [11151525880]) (.leaf [6267499720])))))
private def predLeaf70 : Tree := (.node 626 (.node 383 (.node 147 (.node 5 (.leaf [4956015304]) (.leaf [5048728840])) (.node 200 (.leaf [5882533480]) (.leaf [5398051528]))) (.node 79 (.node 69 (.leaf [4453998280]) (.leaf [5325678856])) (.node 29 (.leaf [7905335272]) (.leaf [5165661448])))) (.node 343 (.node 311 (.node 70 (.leaf [5938714888]) (.leaf [7170451048])) (.node 24 (.leaf [5442611464]) (.leaf [8775825256]))) (.node 131 (.node 10 (.leaf [10469737144]) (.leaf [7003810936])) (.node 735 (.leaf [6174182152]) (.leaf [6192098056])))))
private def predLeaf71 : Tree := (.node 589 (.node 188 (.node 112 (.node 99 (.leaf [9945409528]) (.leaf [7247765608])) (.node 15 (.leaf [5484746440]) (.leaf [7343446888]))) (.node 333 (.node 113 (.leaf [5282401480]) (.leaf [6172505704])) (.node 10 (.leaf [7265729656]) (.leaf [9710550712])))) (.node 301 (.node 128 (.node 121 (.leaf [7322576392]) (.leaf [8632323064])) (.node 74 (.leaf [8474840056]) (.leaf [4566212296]))) (.node 146 (.node 5 (.leaf [5263903432]) (.leaf [5356616968])) (.node 130 (.leaf [6190421608]) (.node 237 (.leaf [7702740856]) (.leaf [6358768840]))))))
private def predLeaf72 : Tree := (.node 643 (.node 528 (.node 128 (.node 17 (.leaf [5230566664]) (.leaf [8672155624])) (.node 151 (.leaf [9186223096]) (.leaf [6722063560]))) (.node 60 (.node 26 (.leaf [7894987624]) (.leaf [5694655240])) (.node 53 (.leaf [6103612936]) (.leaf [4692612808])))) (.node 346 (.node 260 (.node 160 (.leaf [5868666568]) (.leaf [7460685928])) (.node 11 (.leaf [5156224264]) (.leaf [7974753400]))) (.node 344 (.node 148 (.leaf [6870682744]) (.leaf [7391530504])) (.node 17 (.leaf [5848684648]) (.leaf [5433174280])))))
private def predLeaf73 : Tree := (.node 1611 (.node 1279 (.node 290 (.node 272 (.leaf [8014585960]) (.leaf [6267066472])) (.node 855 (.leaf [5209341640]) (.leaf [10204338664]))) (.node 131 (.node 11 (.leaf [7256292472]) (.leaf [9701113528])) (.node 90 (.leaf [5117258440]) (.leaf [8826097528])))) (.node 348 (.node 212 (.node 15 (.leaf [5585938696]) (.leaf [7698328696])) (.node 77 (.leaf [6411501064]) (.leaf [5326904584]))) (.node 387 (.node 179 (.leaf [6405176008]) (.leaf [5464112392])) (.node 163 (.leaf [5603854600]) (.leaf [6335425288])))))
private def predLeaf74 : Tree := (.node 850 (.node 538 (.node 389 (.node 196 (.leaf [6704384104]) (.leaf [7913494504])) (.node 142 (.leaf [8861929336]) (.leaf [4991838472]))) (.node 192 (.node 115 (.leaf [5579442952]) (.leaf [7409056888])) (.node 90 (.leaf [11264899960]) (.leaf [6482490568])))) (.node 809 (.node 185 (.node 172 (.leaf [8618167288]) (.leaf [5407230664])) (.node 134 (.leaf [5342461192]) (.leaf [6333748840]))) (.node 749 (.node 99 (.leaf [6153705736]) (.leaf [5425146568])) (.node 120 (.leaf [10607330296]) (.leaf [7960597624])))))
private def predLeaf75 : Tree := (.node 779 (.node 349 (.node 102 (.node 60 (.leaf [5855898376]) (.leaf [5576501512])) (.node 31 (.leaf [6695410888]) (.leaf [5163753160]))) (.node 284 (.node 86 (.leaf [5317467400]) (.leaf [7031925880])) (.node 77 (.leaf [5083409608]) (.leaf [9925541560])))) (.node 487 (.node 109 (.node 17 (.leaf [6009927784]) (.leaf [5594417416])) (.node 107 (.leaf [8847313912]) (.leaf [7249310920]))) (.node 147 (.node 79 (.leaf [5501791432]) (.leaf [7917731704])) (.node 107 (.leaf [6428309608]) (.node 63 (.leaf [9501075448]) (.leaf [6117817096]))))))
private def predLeaf76 : Tree := (.node 859 (.node 308 (.node 96 (.node 91 (.leaf [7399619704]) (.leaf [7457105512])) (.node 53 (.leaf [9401213944]) (.leaf [6920526088]))) (.node 472 (.node 235 (.leaf [5557171816]) (.leaf [6554828296])) (.node 9 (.leaf [4344585928]) (.leaf [9369908200])))) (.node 318 (.node 22 (.node 8 (.leaf [5607439624]) (.leaf [5449956616])) (.node 186 (.leaf [8189744248]) (.leaf [5747181832]))) (.node 125 (.node 98 (.leaf [5189232904]) (.leaf [5869778536])) (.node 28 (.leaf [6847711336]) (.leaf [6551374696])))))
private def predLeaf77 : Tree := (.node 402 (.node 105 (.node 61 (.node 15 (.leaf [8741889016]) (.leaf [4367570632])) (.node 43 (.leaf [8056821736]) (.leaf [8939187064]))) (.node 52 (.node 19 (.leaf [12693413368]) (.leaf [7492937320])) (.node 170 (.leaf [5625355528]) (.leaf [6826840840])))) (.node 1021 (.node 113 (.node 51 (.leaf [5722770184]) (.leaf [5939109064])) (.node 439 (.leaf [5424332488]) (.leaf [8610721768]))) (.node 284 (.node 45 (.leaf [5271248584]) (.leaf [10267895800])) (.node 32 (.leaf [8180000632]) (.node 77 (.leaf [7399252072]) (.leaf [5550093928]))))))
private def predLeaf78 : Tree := (.node 1329 (.node 896 (.node 550 (.node 445 (.leaf [5822732392]) (.leaf [4416249544])) (.node 220 (.leaf [6108379912]) (.leaf [7678184968]))) (.node 223 (.node 187 (.leaf [6550416136]) (.leaf [4755889864])) (.node 4 (.leaf [4439234248]) (.leaf [4360492744])))) (.node 320 (.node 263 (.node 116 (.leaf [6161864968]) (.leaf [5664667240])) (.node 30 (.leaf [6711203944]) (.leaf [7624047736]))) (.node 131 (.node 70 (.leaf [6647712616]) (.leaf [5737744648])) (.node 39 (.leaf [4306425544]) (.leaf [8833158136])))))
private def predLeaf79 : Tree := (.node 788 (.node 176 (.node 154 (.node 104 (.leaf [6548739688]) (.leaf [7714016776])) (.node 20 (.leaf [5244652744]) (.leaf [7194902392]))) (.node 193 (.node 98 (.leaf [5296728328]) (.leaf [5977273960])) (.node 76 (.leaf [6261144328]) (.leaf [10116987400])))) (.node 571 (.node 363 (.node 352 (.leaf [5663034568]) (.leaf [7507509112])) (.node 187 (.leaf [6691830472]) (.leaf [5593283848]))) (.node 9 (.node 1 (.leaf [8377841512]) (.leaf [8175588472])) (.node 291 (.leaf [4791896776]) (.node 229 (.leaf [8170563448]) (.leaf [4827553480]))))))
private def predLeaf80 : Tree := (.node 693 (.node 315 (.node 145 (.node 137 (.leaf [4432156360]) (.leaf [5768682760])) (.node 90 (.leaf [5611199752]) (.leaf [9148583800]))) (.node 91 (.node 11 (.leaf [6812685064]) (.leaf [5657589352])) (.node 28 (.leaf [5104503496]) (.leaf [6082436296])))) (.node 710 (.node 425 (.node 340 (.leaf [6727662280]) (.leaf [7618655080])) (.node 270 (.leaf [5884013320]) (.leaf [7462082536]))) (.node 109 (.node 64 (.leaf [5414575816]) (.leaf [4546729672])) (.node 299 (.leaf [6638275432]) (.leaf [6123542632])))))
private def predLeaf81 : Tree := (.node 759 (.node 358 (.node 281 (.node 111 (.leaf [6769819144]) (.leaf [5432491720])) (.node 59 (.leaf [6633977032]) (.leaf [6251707144]))) (.node 87 (.node 22 (.leaf [4784818888]) (.leaf [5057457352])) (.node 78 (.leaf [6670732408]) (.leaf [5962172680])))) (.node 361 (.node 197 (.node 136 (.leaf [7062702184]) (.leaf [8956879864])) (.node 110 (.leaf [8271812584]) (.leaf [6900194152]))) (.node 705 (.node 101 (.leaf [6305192200]) (.leaf [7041831688])) (.node 9 (.leaf [4899392200]) (.leaf [4913364232])))))
private def predLeaf82 : Tree := (.node 536 (.node 270 (.node 122 (.node 33 (.leaf [8825712616]) (.leaf [7791274504])) (.node 1 (.leaf [5825910376]) (.leaf [5945928904]))) (.node 83 (.node 73 (.leaf [6872447080]) (.leaf [4712341192])) (.node 143 (.leaf [6120601192]) (.leaf [4935048904])))) (.node 249 (.node 132 (.node 29 (.leaf [4539651784]) (.leaf [6946163560])) (.node 84 (.leaf [5783464648]) (.leaf [8394991480]))) (.node 205 (.node 157 (.leaf [7614242920]) (.leaf [5211998920])) (.node 99 (.leaf [5457971464]) (.leaf [6138517096])))))
private def predLeaf83 : Tree := (.node 933 (.node 258 (.node 120 (.node 5 (.leaf [7650836344]) (.leaf [9169800184])) (.node 6 (.leaf [9656562664]) (.leaf [4316274376]))) (.node 634 (.node 159 (.leaf [8498315368]) (.leaf [7032088072])) (.node 5 (.leaf [7779591784]) (.leaf [9723700216])))) (.node 770 (.node 658 (.node 39 (.leaf [5754526984]) (.leaf [6767070328])) (.node 92 (.leaf [9692394472]) (.leaf [8512230520]))) (.node 467 (.node 5 (.leaf [4892314312]) (.leaf [4985027848])) (.node 5 (.leaf [6476135176]) (.node 424 (.leaf [7605409768]) (.leaf [6266869864]))))))
private def predLeaf84 : Tree := (.node 1050 (.node 559 (.node 151 (.node 84 (.leaf [13710688696]) (.leaf [6046989832])) (.node 262 (.leaf [5575818952]) (.leaf [5358267592]))) (.node 203 (.node 145 (.leaf [6284785768]) (.leaf [8413498360])) (.node 138 (.leaf [4819836616]) (.leaf [4901567752])))) (.node 171 (.node 42 (.node 29 (.leaf [6359596552]) (.leaf [6947840104])) (.node 15 (.leaf [5983673608]) (.leaf [7043521384]))) (.node 168 (.node 49 (.leaf [6831975544]) (.leaf [7027675912])) (.node 180 (.leaf [6297427144]) (.leaf [7022650888])))))
private def predLeaf85 : Tree := (.node 777 (.node 316 (.node 179 (.node 143 (.leaf [6652479592]) (.leaf [4329821896])) (.node 85 (.leaf [7833645928]) (.leaf [8000671240]))) (.node 338 (.node 330 (.leaf [6757633144]) (.leaf [7089490792])) (.node 44 (.leaf [6932007784]) (.leaf [5710453000])))) (.node 392 (.node 162 (.node 15 (.leaf [4748203720]) (.leaf [5060635336])) (.node 84 (.leaf [6107172040]) (.leaf [5355326152]))) (.node 286 (.node 143 (.leaf [6281844328]) (.leaf [5096292040])) (.node 81 (.leaf [6848967880]) (.leaf [5092523272])))))
private def predLeaf86 : Tree := (.node 1249 (.node 722 (.node 389 (.node 208 (.leaf [5373242056]) (.leaf [5784983656])) (.node 147 (.leaf [7733040328]) (.leaf [6520183048]))) (.node 301 (.node 22 (.leaf [5250181384]) (.leaf [5522819848])) (.node 208 (.leaf [7014316744]) (.leaf [8700327784])))) (.node 712 (.node 239 (.node 78 (.leaf [6928313464]) (.leaf [4401485512])) (.node 46 (.leaf [7065521272]) (.leaf [7087437928]))) (.node 522 (.node 137 (.leaf [4819867336]) (.leaf [8211206008])) (.node 247 (.leaf [7865827192]) (.leaf [5501594824])))))
private def predLeaf87 : Tree := (.node 589 (.node 329 (.node 144 (.node 24 (.leaf [6428113000]) (.leaf [7247078920])) (.node 59 (.leaf [8556825592]) (.leaf [4963163848]))) (.node 162 (.node 87 (.leaf [5281119496]) (.leaf [9867552760])) (.node 49 (.leaf [6502923784]) (.leaf [5969517832])))) (.node 520 (.node 487 (.node 349 (.leaf [5519510728]) (.leaf [4981079752])) (.node 32 (.leaf [4263958216]) (.leaf [6182565064]))) (.node 221 (.node 141 (.leaf [10751625208]) (.leaf [6795806824])) (.node 133 (.leaf [9112367080]) (.node 248 (.leaf [5619157768]) (.leaf [7385188456]))))))
private def predLeaf88 : Tree := (.node 446 (.node 96 (.node 27 (.node 10 (.leaf [5080726792]) (.leaf [7899255928])) (.node 64 (.leaf [5887204552]) (.leaf [7075335016]))) (.node 111 (.node 39 (.leaf [8594298856]) (.leaf [5853780232])) (.node 155 (.leaf [9108366328]) (.leaf [7364317960])))) (.node 606 (.node 276 (.node 43 (.leaf [5357676808]) (.leaf [6918876280])) (.node 267 (.leaf [5790809800]) (.leaf [9148198888]))) (.node 634 (.node 144 (.leaf [4508980936]) (.leaf [5516569288])) (.node 8 (.leaf [4927362760]) (.leaf [7623544696])))))
private def predLeaf89 : Tree := (.node 917 (.node 308 (.node 219 (.node 163 (.leaf [7936729192]) (.leaf [10128841192])) (.node 78 (.leaf [5019708616]) (.leaf [7180795000]))) (.node 593 (.node 246 (.leaf [9625616056]) (.leaf [9979048936])) (.node 8 (.leaf [5684062984]) (.leaf [7208848504])))) (.node 628 (.node 334 (.node 239 (.leaf [7051365496]) (.leaf [5388614920])) (.node 138 (.leaf [7304481640]) (.leaf [6842213992]))) (.node 100 (.node 34 (.leaf [6322162888]) (.leaf [5493470824])) (.node 130 (.leaf [7226764408]) (.leaf [6496835176])))))
private def predLeaf90 : Tree := (.node 2751 (.node 1431 (.node 1082 (.node 919 (.leaf [5609720584]) (.leaf [4303869640])) (.node 246 (.leaf [5662837960]) (.leaf [8325937000]))) (.node 1226 (.node 901 (.leaf [5124406984]) (.leaf [6030531784])) (.node 34 (.leaf [8426196856]) (.leaf [5780400904])))) (.node 289 (.node 179 (.node 42 (.leaf [5501004040]) (.leaf [6619913416])) (.node 1 (.leaf [5917608712]) (.leaf [7566750568]))) (.node 447 (.node 395 (.leaf [5241969928]) (.leaf [6643103848])) (.node 53 (.leaf [5518919944]) (.leaf [7063293448])))))
private def predLeaf91 : Tree := (.node 1106 (.node 608 (.node 289 (.node 282 (.leaf [8771816440]) (.leaf [4375533256])) (.node 57 (.leaf [6254552680]) (.leaf [6717914632]))) (.node 189 (.node 155 (.leaf [5600966248]) (.leaf [6490019944])) (.node 292 (.leaf [7324122232]) (.leaf [7171454152])))) (.node 564 (.node 311 (.node 268 (.leaf [7010797672]) (.leaf [7635704680])) (.node 239 (.leaf [7194692728]) (.leaf [5531942152]))) (.node 89 (.node 8 (.leaf [7405459432]) (.leaf [8114246776])) (.node 116 (.leaf [7290325864]) (.node 53 (.leaf [9323357176]) (.leaf [6842669320]))))))
private def predLeaf92 : Tree := (.node 597 (.node 320 (.node 82 (.node 74 (.leaf [5794281064]) (.leaf [7370091640])) (.node 41 (.leaf [7212608632]) (.leaf [11811416248]))) (.node 170 (.node 87 (.leaf [5549858056]) (.leaf [6076938952])) (.node 6 (.leaf [6751343368]) (.leaf [10207429624])))) (.node 709 (.node 372 (.node 196 (.leaf [4728195784]) (.leaf [5731560136])) (.node 220 (.leaf [5770963720]) (.leaf [10176123880]))) (.node 1125 (.node 868 (.leaf [6843571048]) (.leaf [6475632136])) (.node 120 (.leaf [4655718088]) (.leaf [6032882440])))))
private def predLeaf93 : Tree := (.node 1216 (.node 550 (.node 146 (.node 10 (.leaf [10190039032]) (.leaf [4483028680])) (.node 325 (.leaf [7057204840]) (.leaf [4680392392]))) (.node 363 (.node 7 (.leaf [6060935944]) (.leaf [5903452936])) (.node 193 (.leaf [9434853352]) (.leaf [5662247176])))) (.node 261 (.node 98 (.node 69 (.leaf [5104298248]) (.leaf [6078851848])) (.node 159 (.leaf [5784843880]) (.leaf [4676343496]))) (.node 125 (.node 11 (.leaf [8656954360]) (.leaf [6397879912])) (.node 41 (.leaf [5371500232]) (.node 156 (.leaf [5877828808]) (.leaf [5901776488]))))))
private def predLeaf94 : Tree := (.node 1222 (.node 589 (.node 246 (.node 115 (.leaf [6633347176]) (.leaf [5489277640])) (.node 188 (.leaf [8361593848]) (.leaf [4835691208]))) (.node 147 (.node 114 (.leaf [5724744904]) (.leaf [7432011640])) (.node 195 (.leaf [6651263080]) (.leaf [6245522632])))) (.node 406 (.node 229 (.node 167 (.leaf [8095065976]) (.leaf [7355935864])) (.node 80 (.leaf [4752056008]) (.leaf [7781741416]))) (.node 512 (.node 269 (.leaf [5693185288]) (.leaf [5029006024])) (.node 128 (.leaf [7278284296]) (.leaf [4763213512])))))
private def predLeaf95 : Tree := (.node 1314 (.node 616 (.node 83 (.node 54 (.leaf [10976985784]) (.leaf [4844944648])) (.node 162 (.leaf [4670955208]) (.leaf [7981862776]))) (.node 513 (.node 34 (.leaf [6153820264]) (.leaf [6562777960])) (.node 70 (.leaf [6618959368]) (.leaf [7850695528])))) (.node 289 (.node 192 (.node 98 (.leaf [5211793672]) (.leaf [5892339304])) (.node 65 (.leaf [6176209672]) (.leaf [4783838920]))) (.node 367 (.node 57 (.leaf [10217799352]) (.leaf [5653829896])) (.node 156 (.leaf [7585082488]) (.node 152 (.leaf [6046780168]) (.leaf [7422574456]))))))
private def predLeaf96 : Tree := (.node 1012 (.node 692 (.node 550 (.node 83 (.leaf [6291929800]) (.leaf [6966334216])) (.node 8 (.leaf [6222179080]) (.leaf [6064696072]))) (.node 29 (.node 3 (.leaf [4916608264]) (.leaf [4837866760])) (.node 98 (.leaf [4742618824]) (.leaf [7800248296])))) (.node 194 (.node 126 (.node 52 (.leaf [8748683128]) (.leaf [6045103720])) (.node 30 (.leaf [5193558280]) (.leaf [5019568840]))) (.node 136 (.node 70 (.leaf [4859551432]) (.leaf [6870666088])) (.node 131 (.leaf [5632604872]) (.leaf [8504921080])))))
private def predLeaf97 : Tree := (.node 309 (.node 163 (.node 94 (.node 5 (.leaf [5136501448]) (.leaf [5229214984])) (.node 52 (.leaf [4266120904]) (.leaf [6063019624]))) (.node 114 (.node 104 (.leaf [5868072136]) (.leaf [6693932152])) (.node 4 (.leaf [7575338872]) (.leaf [9094302712])))) (.node 611 (.node 589 (.node 422 (.leaf [6794590312]) (.leaf [9631928296])) (.node 15 (.leaf [5885988040]) (.leaf [5451003496]))) (.node 975 (.node 578 (.leaf [6038607976]) (.leaf [7847351416])) (.node 64 (.leaf [6093187336]) (.leaf [8436733048])))))
private def predLeaf98 : Tree := (.node 1148 (.node 87 (.node 58 (.node 14 (.leaf [4909530376]) (.leaf [5050506952])) (.node 16 (.leaf [6612870760]) (.leaf [4261402312]))) (.node 506 (.node 85 (.leaf [10462778344]) (.leaf [9645843448])) (.node 459 (.leaf [4924456648]) (.leaf [4337784520])))) (.node 349 (.node 207 (.node 147 (.leaf [5388545224]) (.leaf [6315063400])) (.node 112 (.leaf [6035666536]) (.leaf [5024103688]))) (.node 38 (.node 17 (.leaf [4850114248]) (.leaf [4927166152])) (.node 296 (.leaf [7916305528]) (.leaf [7990022008])))))
private def predLeaf99 : Tree := (.node 442 (.node 176 (.node 30 (.node 7 (.leaf [5301053704]) (.leaf [7570926712])) (.node 48 (.leaf [5127064264]) (.leaf [5373036808]))) (.node 70 (.node 28 (.leaf [6053582440]) (.leaf [6284099080])) (.node 60 (.leaf [5908176136]) (.leaf [7565901688])))) (.node 660 (.node 448 (.node 281 (.leaf [9256661992]) (.leaf [6947153416])) (.node 73 (.leaf [6208023304]) (.leaf [6576982120]))) (.node 58 (.node 50 (.leaf [4333065928]) (.leaf [7943575528])) (.node 54 (.leaf [7786092520]) (.node 64 (.leaf [7379691112]) (.leaf [6682135672]))))))
private def predLeaf100 : Tree := (.node 890 (.node 490 (.node 377 (.node 16 (.leaf [7013993320]) (.leaf [7124171896])) (.node 59 (.leaf [5279828680]) (.leaf [8497475560]))) (.node 143 (.node 33 (.leaf [6833950216]) (.leaf [6206346856])) (.node 33 (.leaf [5648397928]) (.leaf [5020794568])))) (.node 331 (.node 75 (.node 14 (.leaf [5017025800]) (.leaf [5158002376])) (.node 147 (.leaf [10432790200]) (.leaf [5297744584]))) (.node 75 (.node 54 (.leaf [7286005864]) (.leaf [6029315272])) (.node 583 (.leaf [6181935208]) (.leaf [4685728456])))))
private def predLeaf101 : Tree := (.node 1122 (.node 498 (.node 330 (.node 57 (.leaf [5273332936]) (.leaf [4445279944])) (.node 89 (.leaf [6437169928]) (.leaf [11263640248]))) (.node 217 (.node 140 (.leaf [5036351176]) (.leaf [6274661896])) (.node 49 (.leaf [6990023800]) (.leaf [6048618760])))) (.node 475 (.node 131 (.leaf [6254430472,5847595720]) (.node 144 (.leaf [8719911928]) (.leaf [6567544936]))) (.node 79 (.node 21 (.leaf [9446435704]) (.leaf [8137349992])) (.node 34 (.leaf [7600770568]) (.leaf [7790329720])))))
private def predLeaf102 : Tree := (.node 936 (.node 676 (.node 564 (.node 433 (.leaf [7009581160]) (.leaf [6621029992])) (.node 52 (.leaf [8133349240]) (.leaf [5549788360]))) (.node 165 (.node 147 (.leaf [5270391496]) (.leaf [6196909672])) (.node 10 (.leaf [5546019592]) (.leaf [6427426312])))) (.node 409 (.node 230 (.node 29 (.leaf [5185346824]) (.leaf [5011357384])) (.node 22 (.leaf [5480037640]) (.leaf [8062342264]))) (.node 67 (.node 37 (.leaf [8173181800]) (.leaf [5462296840])) (.node 5 (.leaf [5288307400]) (.leaf [5755893352])))))
private def predLeaf103 : Tree := (.node 994 (.node 446 (.node 230 (.node 154 (.leaf [8687249272]) (.leaf [6720309352])) (.node 120 (.leaf [10576152424]) (.leaf [7929419752]))) (.node 297 (.node 170 (.leaf [5497953544]) (.leaf [6699438856])) (.node 84 (.leaf [5811707080]) (.leaf [7286128504])))) (.node 718 (.node 211 (.node 83 (.leaf [6614416072]) (.leaf [7288820488])) (.node 499 (.leaf [6843378808]) (.leaf [5301329608]))) (.node 196 (.node 42 (.leaf [5143846600]) (.leaf [8131296376])) (.node 4 (.leaf [9918582760]) (.node 109 (.leaf [5441071816]) (.leaf [4883122888]))))))
private def predLeaf104 : Tree := (.node 1256 (.node 657 (.node 582 (.node 411 (.leaf [7271850088]) (.leaf [5319245512])) (.node 27 (.leaf [6520730824]) (.leaf [6768392968]))) (.node 248 (.node 147 (.leaf [5416660168]) (.leaf [6343178344])) (.node 90 (.leaf [6842109448]) (.leaf [6423014152])))) (.node 165 (.node 115 (.node 38 (.leaf [8158566376]) (.leaf [6417989128])) (.node 22 (.leaf [7133351032]) (.leaf [5434576072]))) (.node 292 (.node 7 (.leaf [6191945992]) (.leaf [6034462984])) (.node 176 (.leaf [7228984168]) (.leaf [8812327912])))))
private def predLeaf105 : Tree := (.node 780 (.node 214 (.node 96 (.node 54 (.leaf [6710872168]) (.leaf [7151266936])) (.node 88 (.leaf [8712466408]) (.leaf [6421337704]))) (.node 375 (.node 346 (.leaf [5534223112]) (.leaf [5976259336])) (.node 176 (.leaf [5802269896]) (.leaf [5042820808])))) (.node 658 (.node 156 (.node 101 (.leaf [6764357224]) (.leaf [7500996712])) (.node 433 (.leaf [6244306120]) (.leaf [5855754952]))) (.node 105 (.node 104 (.leaf [8053141480]) (.leaf [8250439528])) (.node 215 (.leaf [12004665832]) (.leaf [5431634632])))))
private def predLeaf106 : Tree := (.node 1259 (.node 662 (.node 418 (.node 410 (.leaf [5047675144]) (.leaf [5641280776])) (.node 97 (.leaf [7538610040]) (.leaf [4990618312]))) (.node 167 (.node 45 (.leaf [5917136488]) (.leaf [5955034312])) (.node 239 (.leaf [6469421320]) (.leaf [9579148264])))) (.node 470 (.node 48 (.node 47 (.leaf [4223653576]) (.leaf [5842111240])) (.node 370 (.leaf [7491253096]) (.leaf [5287173832]))) (.node 459 (.node 285 (.leaf [10719444664]) (.leaf [8348340088])) (.node 113 (.leaf [8298523144]) (.leaf [6642417160])))))
private def predLeaf107 : Tree := (.node 853 (.node 503 (.node 178 (.node 8 (.leaf [5462572744]) (.leaf [5305089736])) (.node 316 (.leaf [6506575048]) (.leaf [6985436680]))) (.node 153 (.node 39 (.leaf [8902240120]) (.leaf [5040597256])) (.node 140 (.leaf [6935300200]) (.leaf [10755276472])))) (.node 266 (.node 128 (.node 83 (.leaf [8144410600]) (.leaf [5150316232])) (.node 36 (.leaf [5577903304]) (.leaf [6177790216]))) (.node 268 (.node 226 (.leaf [6914429704]) (.leaf [6506154856])) (.node 308 (.leaf [7539336712]) (.node 49 (.leaf [7294594168]) (.leaf [11735918776]))))))
private def predLeaf108 : Tree := (.node 734 (.node 434 (.node 338 (.node 45 (.leaf [4295317192]) (.leaf [9733090168])) (.node 78 (.leaf [11586126520]) (.leaf [6138215944]))) (.node 183 (.node 80 (.leaf [5945597128]) (.leaf [6818761576])) (.node 21 (.leaf [5656062664]) (.leaf [4634957512])))) (.node 581 (.node 299 (.node 60 (.leaf [7486840936]) (.leaf [5695466248])) (.node 181 (.leaf [7481815912]) (.leaf [5999082184]))) (.node 222 (.node 201 (.leaf [6735721672]) (.leaf [9768921976])) (.node 361 (.leaf [8459836264]) (.leaf [4781243656])))))
private def predLeaf109 : Tree := (.node 1639 (.node 1005 (.node 173 (.node 43 (.leaf [4607254216]) (.leaf [6169618024])) (.node 53 (.leaf [7681937272]) (.leaf [6406936840]))) (.node 225 (.node 55 (.leaf [5151861448]) (.leaf [5985438472])) (.node 243 (.leaf [5148092680]) (.leaf [8417950840])))) (.node 208 (.node 157 (.node 12 (.leaf [6979348072]) (.leaf [4706621128])) (.node 29 (.leaf [6003354376]) (.leaf [5709346408]))) (.node 450 (.node 320 (.leaf [5981984872]) (.leaf [5448416968])) (.node 422 (.leaf [8268132328]) (.node 193 (.leaf [8286096376]) (.leaf [4852907272]))))))
private def predLeaf110 : Tree := (.node 1529 (.node 166 (.node 42 (.node 3 (.leaf [4678917832]) (.leaf [8453782648])) (.node 112 (.leaf [9754306552]) (.leaf [5293643464]))) (.node 891 (.node 297 (.leaf [5856271624]) (.leaf [6170025160])) (.node 5 (.leaf [6390697480]) (.leaf [7706243944])))) (.node 439 (.node 116 (.node 5 (.leaf [6962088808]) (.leaf [8481052648])) (.node 317 (.leaf [8995120120]) (.leaf [5316413704]))) (.node 192 (.node 73 (.leaf [4595457736]) (.leaf [11197435384])) (.node 178 (.leaf [5677563592]) (.leaf [6721565896])))))
private def predLeaf111 : Tree := (.node 785 (.node 559 (.node 226 (.node 74 (.leaf [9034952680]) (.leaf [6078322792])) (.node 318 (.leaf [7200427528]) (.leaf [4591408840]))) (.node 177 (.node 137 (.leaf [6312945256]) (.leaf [4814116552])) (.node 14 (.leaf [6625512568]) (.leaf [6392781064])))) (.node 347 (.node 315 (.node 85 (.leaf [7823482984]) (.leaf [5816841832])) (.node 19 (.leaf [6756075784]) (.leaf [7754327560]))) (.node 147 (.node 15 (.leaf [11783201464]) (.leaf [5404342984])) (.node 149 (.leaf [8276659192]) (.node 117 (.leaf [7509585016]) (.leaf [4195342024]))))))
private def predLeaf112 : Tree := (.node 1228 (.node 610 (.node 254 (.node 33 (.leaf [6938119288]) (.leaf [7347076984])) (.node 30 (.leaf [4960402696]) (.leaf [4786413256]))) (.node 269 (.node 146 (.leaf [6146681608]) (.leaf [8585177608])) (.node 162 (.leaf [7724750824]) (.leaf [6214073032])))) (.node 305 (.node 168 (.node 22 (.leaf [4944071368]) (.leaf [5216709832])) (.node 80 (.leaf [6143228008]) (.leaf [9188894584]))) (.node 236 (.node 185 (.leaf [8429423608]) (.leaf [5153717512])) (.node 36 (.leaf [11041930936]) (.leaf [9740150776])))))
private def predLeaf113 : Tree := (.node 1231 (.node 532 (.node 247 (.node 74 (.leaf [6618434680]) (.leaf [8670826360])) (.node 73 (.leaf [8621009416]) (.leaf [6068885608]))) (.node 434 (.node 300 (.leaf [5009926408]) (.leaf [6534024712])) (.node 200 (.leaf [9224726392]) (.leaf [5428308232])))) (.node 711 (.node 196 (.node 44 (.leaf [7771853944]) (.leaf [4698904264])) (.node 304 (.leaf [8980964344]) (.leaf [4975009480]))) (.node 364 (.node 191 (.leaf [5663407816]) (.leaf [7270038280])) (.node 559 (.leaf [10055576440]) (.leaf [5313047752])))))
private def predLeaf114 : Tree := (.node 649 (.node 338 (.node 203 (.node 60 (.leaf [6239565928]) (.leaf [5960169064])) (.node 36 (.leaf [4774616776]) (.leaf [6376773736]))) (.node 227 (.node 131 (.leaf [5547670216]) (.leaf [8419986424])) (.node 27 (.leaf [7058207944]) (.leaf [7305870088])))) (.node 200 (.node 13 (.node 5 (.leaf [5051566792]) (.leaf [5144280328])) (.node 134 (.leaf [6786755704]) (.leaf [5978084968]))) (.node 77 (.node 44 (.leaf [7522458472]) (.leaf [7081446520])) (.node 213 (.leaf [7490404216]) (.leaf [5261212936])))))
private def predLeaf115 : Tree := (.node 1501 (.node 809 (.node 393 (.node 169 (.leaf [7177079656]) (.leaf [6729423112])) (.node 144 (.leaf [7099362424]) (.leaf [7868078056]))) (.node 524 (.node 103 (.leaf [9178805224]) (.leaf [7762416760])) (.node 83 (.leaf [5535803656]) (.leaf [8740437112])))) (.node 714 (.node 142 (.node 80 (.leaf [10062877672]) (.leaf [7301834344])) (.node 255 (.leaf [5377952968]) (.leaf [5082504904]))) (.node 302 (.node 196 (.leaf [7210508392]) (.leaf [8419618792])) (.node 30 (.leaf [5477600008]) (.node 146 (.leaf [5303610568]) (.leaf [6230128744]))))))
private def predLeaf116 : Tree := (.node 920 (.node 571 (.node 297 (.node 13 (.leaf [4842231496]) (.leaf [10076792824])) (.node 245 (.leaf [6361672456]) (.leaf [11484089848]))) (.node 150 (.node 33 (.leaf [5790206728]) (.leaf [6199164424])) (.node 10 (.leaf [11239005880]) (.leaf [5973121288])))) (.node 517 (.node 300 (.node 66 (.leaf [5251775752]) (.leaf [6934797160])) (.node 143 (.leaf [8644414456]) (.leaf [6492047464]))) (.node 539 (.node 211 (.leaf [4738776328]) (.leaf [7481986936])) (.node 8 (.leaf [6520100968]) (.leaf [6362617960])))))
private def predLeaf117 : Tree := (.node 595 (.node 486 (.node 279 (.node 13 (.leaf [8040982024]) (.leaf [12069855928])) (.node 60 (.leaf [5474290888]) (.leaf [5194894024]))) (.node 32 (.node 18 (.leaf [6121412200]) (.leaf [5470522120])) (.node 60 (.leaf [5611498696]) (.leaf [7522913800])))) (.node 256 (.node 69 (.node 33 (.leaf [5563463272]) (.leaf [4935859912])) (.node 165 (.leaf [6538016872]) (.leaf [5404540168]))) (.node 224 (.node 197 (.leaf [7986844792]) (.leaf [9195955192])) (.node 116 (.leaf [5212809928]) (.node 127 (.leaf [10252651384]) (.leaf [7242689656]))))))
private def predLeaf118 : Tree := (.node 1353 (.node 812 (.node 265 (.node 95 (.leaf [8076813832]) (.leaf [5422456072])) (.node 393 (.leaf [6623941384]) (.leaf [4983974152]))) (.node 77 (.node 49 (.leaf [10863739576]) (.leaf [4810439944])) (.node 451 (.leaf [5278664968]) (.leaf [8907663880])))) (.node 706 (.node 272 (.node 170 (.leaf [5225832136]) (.leaf [5697046792])) (.node 386 (.leaf [6536559304]) (.leaf [7737449320]))) (.node 199 (.node 29 (.leaf [9511380856]) (.leaf [5243748040])) (.node 157 (.leaf [6445233352]) (.leaf [10104553144])))))
private def predLeaf119 : Tree := (.node 646 (.node 264 (.node 226 (.node 30 (.leaf [5638843144]) (.leaf [5464853704])) (.node 5 (.leaf [8083068904]) (.leaf [5933533960]))) (.node 175 (.node 126 (.leaf [6342491656]) (.leaf [6116448520])) (.node 141 (.leaf [4936170760]) (.leaf [5395102984])))) (.node 520 (.node 320 (.node 185 (.leaf [7078124392]) (.leaf [5670958696])) (.node 57 (.leaf [5951449864]) (.leaf [6635374696]))) (.node 149 (.node 11 (.leaf [4312717000]) (.leaf [6112994920])) (.node 170 (.leaf [5413018888]) (.node 127 (.leaf [6614504200]) (.leaf [5726772424]))))))
private def predLeaf120 : Tree := (.node 728 (.node 458 (.node 261 (.node 54 (.leaf [6505945192]) (.leaf [7201193848])) (.node 85 (.leaf [7425499240]) (.leaf [7592524552]))) (.node 131 (.node 123 (.leaf [8634609640]) (.leaf [5754825928])) (.node 132 (.leaf [5597342920]) (.leaf [5091469576])))) (.node 422 (.node 37 (.node 8 (.leaf [6681344104]) (.leaf [6523861096])) (.node 373 (.leaf [11681164792]) (.leaf [5356137160]))) (.node 166 (.node 98 (.leaf [9518682088]) (.leaf [4798188232])) (.node 1 (.leaf [5652723304]) (.leaf [5772741832])))))
private def predLeaf121 : Tree := (.node 2098 (.node 947 (.node 556 (.node 110 (.leaf [5565783304]) (.leaf [5007834376])) (.node 129 (.leaf [5284784392]) (.leaf [5979941128]))) (.node 915 (.node 693 (.leaf [9532597240]) (.leaf [9501291496])) (.node 132 (.leaf [6334074376]) (.leaf [5387075272])))) (.node 675 (.node 508 (.node 212 (.leaf [6552352360]) (.leaf [7803059320])) (.node 90 (.leaf [7876775800]) (.leaf [7457680504]))) (.node 220 (.node 190 (.leaf [4538834632]) (.leaf [8082587512])) (.node 119 (.leaf [11525660344]) (.leaf [6838932232])))))
private def predLeaf122 : Tree := (.node 1053 (.node 730 (.node 461 (.node 334 (.leaf [7968206824]) (.leaf [9104738824])) (.node 196 (.leaf [6094777096]) (.leaf [4534785736]))) (.node 185 (.node 80 (.leaf [7672846312]) (.leaf [5556346120])) (.node 68 (.leaf [4905683656]) (.leaf [5760218728])))) (.node 208 (.node 54 (.node 8 (.leaf [9708455800]) (.leaf [5832201832])) (.node 80 (.leaf [5870099656]) (.leaf [6743264104]))) (.node 144 (.node 49 (.leaf [5347719880]) (.leaf [4559460040])) (.node 301 (.leaf [5115329800]) (.leaf [7406318440])))))
private def predLeaf123 : Tree := (.node 728 (.node 157 (.node 124 (.node 122 (.leaf [5740670152]) (.leaf [7290453880])) (.node 22 (.leaf [5392279816]) (.leaf [6667188328]))) (.node 260 (.node 104 (.leaf [10419405496]) (.leaf [6660224200])) (.node 248 (.leaf [10319543992]) (.leaf [10539305848])))) (.node 217 (.node 141 (.node 7 (.leaf [5916069064]) (.leaf [5758586056])) (.node 4 (.leaf [4610498248]) (.leaf [4531756744]))) (.node 371 (.node 155 (.leaf [8363468296]) (.leaf [6331439368])) (.node 39 (.leaf [4887448264]) (.node 394 (.leaf [7293115240]) (.leaf [7215398008]))))))
private def predLeaf124 : Tree := (.node 1468 (.node 700 (.node 105 (.node 77 (.leaf [9660219064]) (.leaf [4923104968])) (.node 204 (.leaf [13611743416]) (.leaf [6561811576]))) (.node 475 (.node 66 (.leaf [6141184264]) (.leaf [4631123656])) (.node 147 (.leaf [9333189496]) (.leaf [6896334952])))) (.node 284 (.node 116 (.node 63 (.leaf [11186225848]) (.leaf [6053281288])) (.node 45 (.leaf [4642281160]) (.leaf [6733826920]))) (.node 133 (.node 3 (.leaf [4550022856]) (.leaf [6507783784])) (.node 8 (.leaf [8020103032]) (.leaf [7862620024])))))
private def predLeaf125 : Tree := (.node 1557 (.node 256 (.node 132 (.node 90 (.leaf [5787077320]) (.leaf [4603420360])) (.node 15 (.leaf [9678809080]) (.leaf [6713595496]))) (.node 556 (.node 445 (.leaf [5780774152]) (.leaf [8059935592])) (.node 350 (.leaf [8574003064]) (.leaf [7816173544])))) (.node 178 (.node 62 (.node 52 (.leaf [4717993672]) (.leaf [6005184616])) (.node 5 (.leaf [6886591336]) (.leaf [8405555176]))) (.node 269 (.node 86 (.leaf [8919622648]) (.leaf [4946225416])) (.node 78 (.leaf [4994943688]) (.node 68 (.leaf [5066926792]) (.leaf [5921461864]))))))
private def predLeaf126 : Tree := (.node 769 (.node 323 (.node 85 (.node 34 (.leaf [5602066120]) (.leaf [5535607048])) (.node 232 (.leaf [11967819256]) (.leaf [8018050168]))) (.node 268 (.node 156 (.leaf [5276572936]) (.leaf [4621686472])) (.node 54 (.leaf [7158603880]) (.leaf [5901913288])))) (.node 431 (.node 201 (.node 195 (.leaf [5553522952]) (.leaf [4738619080])) (.node 83 (.leaf [8297578360]) (.leaf [7747985512]))) (.node 296 (.node 49 (.leaf [6655146760]) (.leaf [8957095912])) (.node 40 (.leaf [6728863240]) (.leaf [4941506824])))))
private def predLeaf127 : Tree := (.node 1362 (.node 424 (.node 113 (.node 40 (.leaf [8201161720]) (.leaf [6309767944])) (.node 195 (.leaf [7358725240]) (.leaf [6934674952]))) (.node 284 (.node 49 (.leaf [6862621816]) (.leaf [5921216776])) (.node 359 (.leaf [4710915784]) (.leaf [7227557992])))) (.node 501 (.node 153 (.node 90 (.leaf [7301274472]) (.leaf [6882179176])) (.node 236 (.leaf [8560543240]) (.leaf [6877154152]))) (.node 23 (.node 15 (.leaf [4929574600]) (.leaf [6651111016])) (.node 130 (.leaf [6493628008]) (.node 17 (.leaf [8005947256]) (.leaf [6131059912]))))))
private def predT : Tree := (.node 131953 (.node 65750 (.node 31979 (.node 16033 (.node 7428 (.node 3922 (.node 2234 predLeaf0 predLeaf1) (.node 1493 predLeaf2 predLeaf3)) (.node 5084 (.node 2132 predLeaf4 predLeaf5) (.node 1806 predLeaf6 predLeaf7))) (.node 8653 (.node 4456 (.node 1973 predLeaf8 predLeaf9) (.node 1993 predLeaf10 predLeaf11)) (.node 3581 (.node 1677 predLeaf12 predLeaf13) (.node 2303 predLeaf14 predLeaf15)))) (.node 17359 (.node 8031 (.node 3916 (.node 2282 predLeaf16 predLeaf17) (.node 1779 predLeaf18 predLeaf19)) (.node 4876 (.node 2256 predLeaf20 predLeaf21) (.node 1820 predLeaf22 predLeaf23))) (.node 7790 (.node 3530 (.node 2310 predLeaf24 predLeaf25) (.node 2545 predLeaf26 predLeaf27)) (.node 4681 (.node 2561 predLeaf28 predLeaf29) (.node 1706 predLeaf30 predLeaf31))))) (.node 33034 (.node 16763 (.node 8602 (.node 5083 (.node 2238 predLeaf32 predLeaf33) (.node 1739 predLeaf34 predLeaf35)) (.node 3868 (.node 2115 predLeaf36 predLeaf37) (.node 2158 predLeaf38 predLeaf39))) (.node 6885 (.node 3663 (.node 1664 predLeaf40 predLeaf41) (.node 1073 predLeaf42 predLeaf43)) (.node 4356 (.node 2483 predLeaf44 predLeaf45) (.node 3204 predLeaf46 predLeaf47)))) (.node 15701 (.node 8287 (.node 3859 (.node 1488 predLeaf48 predLeaf49) (.node 2406 predLeaf50 predLeaf51)) (.node 3493 (.node 1654 predLeaf52 predLeaf53) (.node 2012 predLeaf54 predLeaf55))) (.node 8063 (.node 4538 (.node 1412 predLeaf56 predLeaf57) (.node 1336 predLeaf58 predLeaf59)) (.node 4360 (.node 2282 predLeaf60 predLeaf61) (.node 2276 predLeaf62 predLeaf63)))))) (.node 65684 (.node 31096 (.node 14897 (.node 7558 (.node 3638 (.node 2030 predLeaf64 predLeaf65) (.node 2137 predLeaf66 predLeaf67)) (.node 3824 (.node 1883 predLeaf68 predLeaf69) (.node 2041 predLeaf70 predLeaf71))) (.node 8858 (.node 4277 (.node 1695 predLeaf72 predLeaf73) (.node 2896 predLeaf74 predLeaf75)) (.node 3276 (.node 1438 predLeaf76 predLeaf77) (.node 2137 predLeaf78 predLeaf79)))) (.node 16126 (.node 7871 (.node 3877 (.node 2028 predLeaf80 predLeaf81) (.node 1219 predLeaf82 predLeaf83)) (.node 3567 (.node 1809 predLeaf84 predLeaf85) (.node 2876 predLeaf86 predLeaf87))) (.node 9229 (.node 3579 (.node 1774 predLeaf88 predLeaf89) (.node 3579 predLeaf90 predLeaf91)) (.node 4576 (.node 2614 predLeaf92 predLeaf93) (.node 2353 predLeaf94 predLeaf95))))) (.node 31362 (.node 14272 (.node 7160 (.node 3637 (.node 1653 predLeaf96 predLeaf97) (.node 1914 predLeaf98 predLeaf99)) (.node 3628 (.node 1885 predLeaf100 predLeaf101) (.node 1456 predLeaf102 predLeaf103))) (.node 8092 (.node 3891 (.node 2053 predLeaf104 predLeaf105) (.node 2404 predLeaf106 predLeaf107)) (.node 4869 (.node 1928 predLeaf108 predLeaf109) (.node 2427 predLeaf110 predLeaf111)))) (.node 17005 (.node 9138 (.node 4991 (.node 1980 predLeaf112 predLeaf113) (.node 1235 predLeaf114 predLeaf115)) (.node 3517 (.node 2047 predLeaf116 predLeaf117) (.node 2707 predLeaf118 predLeaf119))) (.node 8232 (.node 4746 (.node 1628 predLeaf120 predLeaf121) (.node 1727 predLeaf122 predLeaf123)) (.node 4215 (.node 1966 predLeaf124 predLeaf125) (.node 1546 predLeaf126 predLeaf127)))))))
private def succLeaf128 : Tree := (.node 1086 (.node 546 (.node 287 (.node 282 (.leaf [5780400904]) (.leaf [6037670152])) (.node 202 (.leaf [9255332728]) (.leaf [4360492744]))) (.node 227 (.node 212 (.leaf [9474149368]) (.leaf [10123600888])) (.node 240 (.leaf [6966334216]) (.leaf [5335170760])))) (.node 1087 (.node 75 (.node 12 (.leaf [7373594728]) (.leaf [9044342632])) (.node 608 (.leaf [4968060616]) (.leaf [5573151496]))) (.node 192 (.node 60 (.leaf [10204338664]) (.leaf [5695466248])) (.node 204 (.leaf [12795450040]) (.leaf [4783838920])))))
private def succLeaf129 : Tree := (.node 1073 (.node 518 (.node 230 (.node 203 (.leaf [5673831112]) (.leaf [5457971464])) (.node 144 (.leaf [5250236104]) (.leaf [4316274376]))) (.node 427 (.node 122 (.leaf [7106822008]) (.leaf [4967811784])) (.node 87 (.leaf [6836259688]) (.leaf [5758433992])))) (.node 565 (.node 325 (.node 3 (.leaf [5133663496]) (.leaf [5901776488])) (.node 187 (.leaf [4475133640]) (.leaf [4810439944]))) (.node 42 (.node 1 (.leaf [5066014408]) (.leaf [5811707080])) (.node 106 (.leaf [5783464648]) (.leaf [4698904264])))))
private def succLeaf130 : Tree := (.node 601 (.node 448 (.node 164 (.node 70 (.leaf [5250722056]) (.leaf [10062877672])) (.node 91 (.leaf [8083068904]) (.leaf [4738619080]))) (.node 72 (.node 16 (.leaf [6520730824]) (.leaf [5373036808])) (.node 44 (.leaf [7936513144]) (.leaf [5645339848])))) (.node 406 (.node 219 (.node 66 (.leaf [5400671848]) (.leaf [7364317960])) (.node 171 (.leaf [5282401480]) (.leaf [5363567368]))) (.node 199 (.node 150 (.leaf [6423014152]) (.leaf [5325245128])) (.node 7 (.leaf [6751325032]) (.leaf [10319543992])))))
private def succLeaf131 : Tree := (.node 625 (.node 297 (.node 44 (.node 41 (.leaf [5673499336]) (.leaf [5048728840])) (.node 230 (.leaf [5816841832]) (.leaf [5042820808]))) (.node 309 (.node 38 (.leaf [6728863240]) (.leaf [10320675832])) (.node 1 (.leaf [4981079752]) (.leaf [5726772424])))) (.node 248 (.node 223 (.node 169 (.leaf [6502923784]) (.leaf [7270038280])) (.node 14 (.leaf [10564173496]) (.leaf [5020794568]))) (.node 162 (.node 137 (.leaf [7101582184]) (.leaf [4653684424])) (.node 13 (.leaf [5929687144]) (.node 94 (.leaf [10139405176]) (.leaf [8159596408]))))))
private def succLeaf132 : Tree := (.node 782 (.node 632 (.node 229 (.node 140 (.leaf [8507763208]) (.leaf [5560405192])) (.node 19 (.leaf [5489277640]) (.leaf [6720309352]))) (.node 43 (.node 15 (.leaf [6779881576]) (.leaf [6146681608])) (.node 48 (.leaf [7993229176]) (.leaf [10545234616])))) (.node 446 (.node 302 (.node 178 (.leaf [6584356360]) (.leaf [6553942120])) (.node 137 (.leaf [6059175112]) (.leaf [6347815624]))) (.node 266 (.node 39 (.leaf [7611956344]) (.leaf [4813545160])) (.node 59 (.leaf [6417989128]) (.leaf [6233847400])))))
private def succLeaf133 : Tree := (.node 1171 (.node 546 (.node 385 (.node 171 (.leaf [4935859912]) (.leaf [5017025800])) (.node 88 (.leaf [6143777992]) (.leaf [8481052648]))) (.node 43 (.node 19 (.leaf [5404342984]) (.leaf [6635374696])) (.node 385 (.leaf [8936672248]) (.leaf [5607257704])))) (.node 195 (.node 106 (.node 104 (.leaf [6233767432]) (.leaf [5641280776])) (.node 64 (.leaf [6469007464]) (.leaf [8816579704]))) (.node 148 (.node 43 (.leaf [6397879912]) (.leaf [7178767480])) (.node 365 (.leaf [5277690568]) (.leaf [7998501736])))))
private def succLeaf134 : Tree := (.node 1189 (.node 655 (.node 390 (.node 341 (.leaf [5469091432]) (.leaf [7659592552])) (.node 170 (.leaf [4417902280]) (.leaf [6713595496]))) (.node 400 (.node 59 (.leaf [6284785768]) (.leaf [8557580152])) (.node 8 (.leaf [8719911928]) (.leaf [5979941128])))) (.node 173 (.node 104 (.node 62 (.leaf [6148832776]) (.leaf [7116860536])) (.node 53 (.leaf [5556346120]) (.leaf [4603961032]))) (.node 75 (.node 22 (.leaf [5663407816]) (.leaf [6312945256])) (.node 8 (.leaf [4622384392]) (.leaf [6188547592])))))
private def succLeaf135 : Tree := (.node 1039 (.node 563 (.node 171 (.node 42 (.leaf [5192755912]) (.leaf [5104899784])) (.node 330 (.leaf [5273921800]) (.leaf [7374480904]))) (.node 250 (.node 249 (.leaf [6064544008]) (.leaf [6663202408])) (.node 116 (.leaf [7781741416]) (.leaf [4781243656])))) (.node 172 (.node 130 (.node 16 (.leaf [5262716104]) (.leaf [6322162888])) (.node 1 (.leaf [5372124424]) (.leaf [6117817096]))) (.node 313 (.node 216 (.leaf [6089574664]) (.leaf [6239565928])) (.node 242 (.leaf [6496835176]) (.node 1 (.leaf [6826840840]) (.leaf [7031925880]))))))
private def succLeaf136 : Tree := (.node 739 (.node 143 (.node 70 (.node 10 (.leaf [4728195784]) (.leaf [5951449864])) (.node 19 (.leaf [5387075272]) (.leaf [6103612936]))) (.node 460 (.node 123 (.leaf [7425499240]) (.leaf [5588511496])) (.node 120 (.leaf [5631355144]) (.leaf [8268132328])))) (.node 476 (.node 116 (.node 69 (.leaf [5979609352]) (.leaf [6086671048])) (.node 284 (.leaf [7382183032]) (.leaf [6032316520]))) (.node 131 (.node 130 (.leaf [5177781448]) (.leaf [5287189768])) (.node 22 (.leaf [6032882440]) (.leaf [10026696376])))))
private def succLeaf137 : Tree := (.node 1497 (.node 635 (.node 180 (.node 178 (.leaf [5663034568]) (.leaf [5326904584])) (.node 408 (.leaf [6154631272]) (.leaf [6848967880]))) (.node 346 (.node 89 (.leaf [5866515208]) (.leaf [5795387656])) (.node 214 (.leaf [5917136488]) (.leaf [4486321864])))) (.node 219 (.node 74 (.node 63 (.leaf [5810338504]) (.leaf [6886513864])) (.node 8 (.leaf [8344659832]) (.leaf [6365285128]))) (.node 46 (.node 2 (.leaf [6653925640]) (.leaf [7772464648])) (.node 296 (.leaf [5119655176]) (.leaf [6831160840])))))
private def succLeaf138 : Tree := (.node 902 (.node 546 (.node 339 (.node 254 (.leaf [5241969928]) (.leaf [7943575528])) (.node 46 (.leaf [5709887080]) (.leaf [6449888008]))) (.node 44 (.node 2 (.leaf [5710453000]) (.leaf [9867552760])) (.node 213 (.leaf [5697244360]) (.leaf [5832201832])))) (.node 220 (.node 104 (.node 10 (.leaf [5619817672]) (.leaf [7678184968])) (.node 43 (.leaf [7823482984]) (.leaf [4909668040]))) (.node 208 (.node 183 (.leaf [8279102584]) (.leaf [4546729672])) (.node 16 (.leaf [5822732392]) (.leaf [6882179176])))))
private def succLeaf139 : Tree := (.node 1165 (.node 584 (.node 254 (.node 154 (.leaf [9656562664]) (.leaf [5583800584])) (.node 314 (.leaf [7940193400]) (.leaf [7188028264]))) (.node 312 (.node 154 (.leaf [6554828296]) (.leaf [9148198888])) (.node 170 (.leaf [6962088808]) (.leaf [7729203304])))) (.node 424 (.node 245 (.node 118 (.leaf [8020103032]) (.leaf [5664667240])) (.node 40 (.leaf [12115765432]) (.leaf [8966928232]))) (.node 256 (.node 148 (.leaf [5191843528]) (.leaf [4824733384])) (.node 16 (.leaf [4828905160]) (.leaf [4680392392,10597139128])))))
private def succLeaf140 : Tree := (.node 933 (.node 216 (.node 82 (.node 16 (.leaf [4910071048]) (.leaf [5969517832])) (.node 104 (.leaf [6605846632]) (.leaf [5498865928]))) (.node 39 (.node 26 (.leaf [7043521384]) (.leaf [8062342264])) (.node 673 (.leaf [9733090168]) (.leaf [6877154152])))) (.node 396 (.node 292 (.node 60 (.leaf [5050506952]) (.leaf [9224726392])) (.node 16 (.leaf [5568826120]) (.leaf [6628272904]))) (.node 292 (.node 204 (.leaf [10893086200]) (.leaf [13823934904])) (.node 37 (.leaf [5106908872]) (.leaf [7733040328])))))
private def succLeaf141 : Tree := (.node 973 (.node 235 (.node 164 (.node 57 (.leaf [4595457736]) (.leaf [6029315272])) (.node 1 (.leaf [4482488008]) (.leaf [5034305800]))) (.node 295 (.node 208 (.leaf [5693185288]) (.leaf [6692932456])) (.node 142 (.leaf [5615106760]) (.leaf [5605678792])))) (.node 615 (.node 376 (.node 67 (.leaf [6392781064]) (.leaf [7525007224])) (.node 31 (.leaf [6317831368]) (.leaf [5483891464]))) (.node 457 (.node 363 (.leaf [5969144584]) (.leaf [10751625208])) (.node 131 (.leaf [8771816440]) (.node 190 (.leaf [7155077896]) (.leaf [6439106152]))))))
private def succLeaf142 : Tree := (.node 623 (.node 283 (.node 27 (.leaf [10995122872]) (.node 87 (.leaf [6607997800,6525963784]) (.leaf [5530172104]))) (.node 259 (.node 182 (.leaf [6647712616]) (.leaf [6349036744])) (.node 79 (.leaf [5733086824]) (.leaf [6116448520])))) (.node 248 (.node 61 (.node 1 (.leaf [7234987528]) (.leaf [7440072568])) (.node 55 (.leaf [7192623880]) (.leaf [6359596552]))) (.node 63 (.node 62 (.leaf [7833645928]) (.leaf [6232896712])) (.node 15 (.leaf [6523709032]) (.leaf [13611743416])))))
private def succLeaf143 : Tree := (.node 1080 (.node 587 (.node 522 (.node 338 (.leaf [5996658184]) (.leaf [5950081288])) (.node 24 (.leaf [8298523144]) (.leaf [6576982120]))) (.node 163 (.node 2 (.leaf [6548739688]) (.leaf [7790329720])) (.node 195 (.leaf [6618434680]) (.leaf [6003354376])))) (.node 178 (.node 62 (.leaf [6441029128]) (.node 115 (.leaf [7409056888,7286005864]) (.leaf [5925927688]))) (.node 117 (.node 78 (.leaf [6410614888]) (.leaf [6562777960])) (.node 139 (.leaf [11041930936]) (.node 12 (.leaf [6047676520]) (.leaf [7468629112]))))))
private def succLeaf144 : Tree := (.node 622 (.node 423 (.node 62 (.node 59 (.leaf [6274661896]) (.leaf [6090520168])) (.node 133 (.leaf [7242689656]) (.leaf [6438774376]))) (.node 62 (.node 19 (.leaf [4978674376]) (.leaf [8610721768])) (.node 28 (.leaf [10879171048]) (.leaf [4445279944])))) (.node 180 (.node 47 (.node 41 (.leaf [6000450760]) (.leaf [5972208328])) (.node 16 (.leaf [4809219784]) (.leaf [5868666568]))) (.node 223 (.node 132 (.leaf [6492047464]) (.leaf [8271812584])) (.node 281 (.leaf [4927362760]) (.leaf [9169800184])))))
private def succLeaf145 : Tree := (.node 1076 (.node 386 (.node 130 (.node 16 (.leaf [5388545224]) (.leaf [7324122232])) (.node 91 (.leaf [5497953544]) (.leaf [6254552680]))) (.node 208 (.node 16 (.leaf [5135015176]) (.leaf [4986502408])) (.node 134 (.leaf [6858034696]) (.leaf [7157755000])))) (.node 259 (.node 137 (.node 13 (.leaf [6824450152]) (.leaf [4893739720])) (.node 118 (.leaf [7113090664]) (.leaf [8687249272]))) (.node 155 (.node 10 (.leaf [4724285128]) (.leaf [4933454536])) (.node 53 (.leaf [5356616968]) (.leaf [5209538248])))))
private def succLeaf146 : Tree := (.node 624 (.node 494 (.node 269 (.node 2 (.leaf [7290325864]) (.leaf [8393961448])) (.node 156 (.leaf [8348340088]) (.leaf [4585117384]))) (.node 88 (.node 60 (.leaf [5303610568]) (.leaf [6909053032])) (.node 17 (.leaf [6973533304]) (.leaf [6291929800])))) (.node 281 (.node 91 (.node 37 (.leaf [5413018888]) (.leaf [8039150344])) (.node 181 (.leaf [6169618024]) (.leaf [4901567752]))) (.node 175 (.node 48 (.leaf [4961572552]) (.leaf [6335425288])) (.node 346 (.leaf [8137349992]) (.leaf [5921216776])))))
private def succLeaf147 : Tree := (.node 1359 (.node 608 (.node 156 (.node 41 (.leaf [6536559304]) (.leaf [5911788808])) (.node 429 (.leaf [6042965608]) (.leaf [7013993320]))) (.node 138 (.node 110 (.leaf [11239005880]) (.leaf [6623941384])) (.node 532 (.leaf [8470488952]) (.leaf [5243748040])))) (.node 845 (.node 588 (.node 386 (.leaf [6928313464]) (.leaf [7036419592])) (.leaf [5836282120,8114246776])) (.node 323 (.node 94 (.leaf [5958030952]) (.leaf [6655146760])) (.node 47 (.leaf [8956879864]) (.node 164 (.leaf [4488502984]) (.leaf [4375533256]))))))
private def succLeaf148 : Tree := (.node 1348 (.node 640 (.node 477 (.node 177 (.leaf [6539006728]) (.leaf [6721064056])) (.node 16 (.leaf [6027991144]) (.leaf [7087437928]))) (.node 579 (.node 1 (.leaf [4416249544]) (.leaf [6843378808])) (.node 91 (.leaf [6377291272]) (.leaf [5493470824])))) (.node 357 (.node 301 (.node 14 (.leaf [5293643464]) (.leaf [5667011272])) (.node 41 (.leaf [6677273800]) (.leaf [5441071816]))) (.node 156 (.node 102 (.leaf [5754825928]) (.leaf [7563224584])) (.node 100 (.leaf [7326725320]) (.leaf [7740676072])))))
private def succLeaf149 : Tree := (.node 465 (.node 402 (.node 203 (.node 44 (.leaf [5500644040]) (.leaf [6851946088])) (.node 68 (.leaf [5284784392]) (.leaf [7800248296]))) (.node 47 (.node 41 (.leaf [6306560776]) (.leaf [6278318344])) (.node 2 (.leaf [5115329800]) (.leaf [5943056488])))) (.node 402 (.node 240 (.node 194 (.leaf [6174776584]) (.leaf [6428309608])) (.node 73 (.leaf [7600770568]) (.leaf [4218345160]))) (.node 286 (.node 205 (.leaf [8632323064]) (.leaf [4811311816])) (.node 9 (.leaf [9579148264]) (.leaf [5694655240])))))
private def succLeaf150 : Tree := (.node 787 (.node 490 (.node 387 (.node 73 (.leaf [5575818952]) (.leaf [7614242920])) (.node 58 (.leaf [6985128808]) (.leaf [8512230520]))) (.node 279 (.node 271 (.leaf [5356137160]) (.leaf [7655741416])) (.node 16 (.leaf [6511479928]) (.leaf [7570926712])))) (.node 258 (.node 195 (.node 12 (.leaf [6411501064]) (.leaf [10345310200])) (.node 1 (.leaf [6575613544]) (.leaf [7694152552]))) (.node 54 (.node 32 (.leaf [7651788904]) (.leaf [5199849736])) (.leaf [6818761576,6334074376]))))
private def succLeaf151 : Tree := (.node 542 (.node 208 (.node 32 (.node 10 (.leaf [5030395144]) (.leaf [5239564552])) (.node 13 (.leaf [6455823208]) (.leaf [7876775800]))) (.node 163 (.node 6 (.leaf [5515648264]) (.leaf [9836946424])) (.node 2 (.leaf [6409246312]) (.leaf [7650836344])))) (.node 385 (.node 171 (.node 12 (.leaf [8417950840]) (.leaf [8757688168])) (.node 105 (.leaf [5609720584]) (.leaf [6598039816]))) (.node 185 (.node 51 (.leaf [9655675768]) (.leaf [6462519400])) (.node 178 (.leaf [6900194152]) (.node 155 (.leaf [6385092712]) (.leaf [4847607496]))))))
private def succLeaf152 : Tree := (.node 1966 (.node 297 (.node 182 (.node 47 (.leaf [5999082184]) (.leaf [7294594168])) (.node 37 (.leaf [7732268920]) (.leaf [6842669320]))) (.node 1022 (.node 597 (.leaf [6733826920]) (.leaf [7565901688])) (.node 178 (.leaf [5885988040]) (.leaf [5549858056])))) (.node 707 (.node 336 (.node 307 (.leaf [4762672840]) (.leaf [7317199720])) (.node 79 (.leaf [7381679992]) (.leaf [8447297032]))) (.node 250 (.node 120 (.leaf [6743571976]) (.leaf [4794613000])) (.node 515 (.leaf [8445865960]) (.leaf [4387053256])))))
private def succLeaf153 : Tree := (.node 707 (.node 415 (.node 246 (.node 145 (.leaf [5104503496]) (.leaf [4722359560])) (.node 10 (.leaf [4935048904]) (.leaf [4741565128]))) (.node 55 (.leaf [8498315368]) (.node 15 (.leaf [10785882808,4869136072]) (.leaf [7032088072])))) (.node 473 (.node 163 (.node 160 (.leaf [6794590312]) (.leaf [5973121288])) (.node 256 (.leaf [7296745336]) (.leaf [7336460152]))) (.node 30 (.node 15 (.leaf [6380381800]) (.leaf [5747181832])) (.node 128 (.leaf [6060935944]) (.leaf [4261402312])))))
private def succLeaf154 : Tree := (.node 1017 (.node 682 (.node 348 (.node 213 (.leaf [7632835336]) (.leaf [5806754056])) (.node 285 (.leaf [8522393464]) (.leaf [7083106408]))) (.node 246 (.node 17 (.leaf [5019568840]) (.leaf [7063293448])) (.node 32 (.leaf [4850114248]) (.leaf [4553088712])))) (.node 642 (.node 370 (.node 150 (.leaf [7265729656]) (.leaf [6947153416])) (.node 226 (.leaf [5881928968]) (.leaf [7974753400]))) (.node 149 (.node 70 (.leaf [7495584616]) (.leaf [7099362424])) (.node 54 (.leaf [7251525496]) (.leaf [6295447144])))))
private def succLeaf155 : Tree := (.node 1188 (.node 712 (.node 336 (.node 108 (.leaf [5662247176]) (.leaf [6736424056])) (.node 288 (.leaf [7114311784]) (.leaf [6506575048]))) (.node 116 (.node 92 (.leaf [8843849704]) (.leaf [6998171752])) (.node 43 (.leaf [9299469304]) (.leaf [11567918584])))) (.node 673 (.node 196 (.node 132 (.leaf [7180795000]) (.leaf [8960560120])) (.node 382 (.leaf [11811416248]) (.leaf [6714707464]))) (.node 161 (.node 39 (.leaf [6449965768]) (.leaf [7014427768])) (.node 110 (.leaf [6836456296]) (.node 146 (.leaf [8749570024]) (.leaf [5153717512]))))))
private def succLeaf156 : Tree := (.node 964 (.node 721 (.node 484 (.node 250 (.leaf [6305192200]) (.leaf [8022389608])) (.node 139 (.leaf [7513197688]) (.leaf [8920377208]))) (.node 240 (.node 199 (.leaf [5743949416]) (.leaf [6765725800])) (.node 2 (.leaf [6737483368]) (.leaf [7979073400])))) (.node 552 (.node 355 (.node 258 (.leaf [9082708984]) (.leaf [8059935592])) (.node 48 (.leaf [6192098056]) (.leaf [4329821896]))) (.node 164 (.node 23 (.leaf [7597800568]) (.leaf [11669955256])) (.node 7 (.leaf [6153820264]) (.leaf [4580792008])))))
private def succLeaf157 : Tree := (.node 1335 (.node 803 (.node 229 (.node 77 (.leaf [5068782856]) (.leaf [8826097528])) (.node 283 (.leaf [5301329608]) (.leaf [6870666088]))) (.node 256 (.node 21 (.leaf [5659014760]) (.leaf [6793239400])) (.node 50 (.leaf [5698729576]) (.leaf [7702740856])))) (.node 427 (.node 179 (.node 137 (.leaf [7014316744]) (.leaf [4693163272])) (.node 246 (.leaf [5410613512]) (.leaf [5241158920]))) (.node 8 (.node 7 (.leaf [6068885608]) (.leaf [4495857352])) (.node 97 (.leaf [5047675144]) (.node 117 (.leaf [7057204840]) (.leaf [5175246088]))))))
private def succLeaf158 : Tree := (.node 1393 (.node 1123 (.node 512 (.node 380 (.leaf [4640115400]) (.leaf [7301834344])) (.node 278 (.leaf [5122198216]) (.leaf [4655718088]))) (.node 228 (.node 24 (.leaf [7994173960]) (.leaf [5325678856])) (.node 16 (.leaf [6716738680]) (.leaf [7776185464])))) (.node 522 (.node 206 (.node 32 (.leaf [5156224264]) (.leaf [4859198728])) (.node 27 (.leaf [5551926472]) (.leaf [5150316232]))) (.node 68 (.node 53 (.leaf [7249310920]) (.leaf [5297744584])) (.node 256 (.leaf [5611498696]) (.leaf [7597348840])))))
private def succLeaf159 : Tree := (.node 787 (.node 425 (.node 294 (.node 292 (.leaf [8906462056]) (.leaf [7202737000])) (.leaf [8429423608,8306372584])) (.node 253 (.node 128 (.leaf [6812685064]) (.leaf [4610498248])) (.node 62 (.leaf [8488995832]) (.leaf [7391530504])))) (.node 279 (.node 165 (.node 71 (.leaf [5156408008]) (.leaf [6631804024])) (.node 33 (.leaf [8040982024]) (.leaf [5432491720]))) (.node 122 (.node 40 (.leaf [7117057144]) (.leaf [5466991816])) (.node 287 (.leaf [9369908200]) (.node 85 (.leaf [5212809928]) (.leaf [10267895800]))))))
private def succLeaf160 : Tree := (.node 711 (.node 323 (.node 78 (.node 70 (.leaf [7491253096]) (.leaf [8302990456])) (.node 84 (.leaf [6756075784]) (.leaf [7512414184]))) (.node 62 (.node 60 (.leaf [5229497032]) (.leaf [6432286312])) (.node 285 (.leaf [7673876344]) (.leaf [7442548840])))) (.node 270 (.node 47 (.node 15 (.leaf [6206346856]) (.leaf [6520100968])) (.node 124 (.leaf [8344488952]) (.leaf [8092000360]))) (.node 114 (.node 61 (.leaf [8382900088]) (.leaf [8340536440])) (.node 2 (.leaf [6265919080]) (.leaf [7507509112])))))
private def succLeaf161 : Tree := (.node 1080 (.node 814 (.node 522 (.node 227 (.leaf [7144570744]) (.leaf [7522458472])) (.node 173 (.leaf [9446435704]) (.leaf [7406318440]))) (.node 131 (.node 84 (.leaf [5576586856]) (.leaf [5855754952])) (.node 73 (.leaf [7151266936]) (.leaf [5144562376])))) (.node 339 (.node 177 (.node 146 (.leaf [7588941688]) (.leaf [5629815496])) (.node 149 (.leaf [7073840248]) (.leaf [6121412200]))) (.node 373 (.node 78 (.leaf [5607439624]) (.leaf [7929419752])) (.node 178 (.leaf [7422574456]) (.leaf [9875209912])))))
private def succLeaf162 : Tree := (.node 1544 (.node 1024 (.node 301 (.node 184 (.leaf [14836183480]) (.leaf [10395441640])) (.node 646 (.leaf [7320426760]) (.leaf [7173872488]))) (.node 357 (.node 323 (.leaf [4678917832]) (.leaf [6600244744])) (.node 161 (.leaf [4946225416]) (.leaf [6764357224])))) (.node 649 (.node 450 (.node 349 (.leaf [8005947256]) (.leaf [5428308232])) (.node 177 (.leaf [4835691208]) (.leaf [4961828104]))) (.node 787 (.node 668 (.leaf [9134613496]) (.leaf [6651263080])) (.node 97 (.leaf [5858036488]) (.leaf [6711833800])))))
private def succLeaf163 : Tree := (.node 1310 (.node 199 (.node 163 (.node 131 (.leaf [9187062904]) (.leaf [7555420936])) (.node 21 (.leaf [5036351176]) (.leaf [5603854600]))) (.node 205 (.node 93 (.leaf [5917608712]) (.leaf [7483337848])) (.node 463 (.leaf [6372924616]) (.leaf [11263640248])))) (.node 432 (.node 274 (.node 234 (.leaf [4916608264]) (.leaf [5462518024])) (.node 21 (.leaf [7771853944]) (.leaf [10755276472]))) (.node 121 (.node 115 (.leaf [5738601736]) (.leaf [5869778536])) (.node 250 (.leaf [5773101832]) (.node 119 (.leaf [5506840168]) (.leaf [5518919944]))))))
private def succLeaf164 : Tree := (.node 1044 (.node 576 (.node 76 (.node 23 (.leaf [5428284616]) (.leaf [8184332152])) (.node 159 (.leaf [5535607048]) (.leaf [4706621128]))) (.node 171 (.node 4 (.leaf [7803059320]) (.leaf [8634609640])) (.node 205 (.leaf [4383397576]) (.leaf [9532597240])))) (.node 556 (.node 273 (.node 248 (.leaf [7686919288]) (.leaf [8453338984])) (.node 235 (.leaf [5784843880]) (.leaf [8672155624]))) (.node 404 (.node 22 (.leaf [5877828808]) (.leaf [7220831752])) (.node 120 (.leaf [6161864968]) (.leaf [5450672392])))))
private def succLeaf165 : Tree := (.node 1187 (.node 586 (.node 69 (.node 20 (.leaf [7525203832]) (.leaf [4621686472])) (.node 40 (.leaf [5935925512]) (.leaf [9438317560]))) (.node 271 (.node 2 (.leaf [5105855176]) (.leaf [8711137144])) (.node 16 (.leaf [7405459432]) (.leaf [7271850088])))) (.node 373 (.node 212 (.node 70 (.leaf [7850695528]) (.leaf [7454473336])) (.node 153 (.leaf [8500147048]) (.leaf [5098430152]))) (.node 457 (.node 376 (.leaf [8748683128]) (.leaf [5158002376])) (.node 74 (.leaf [6842567800]) (.leaf [4985027848])))))
private def succLeaf166 : Tree := (.node 2034 (.node 951 (.node 780 (.node 706 (.leaf [7215240808]) (.leaf [7559413624])) (.node 170 (.leaf [5060635336]) (.leaf [4589983432]))) (.node 539 (.node 67 (.leaf [5141801224]) (.leaf [7481986936])) (.node 465 (.leaf [5013495496]) (.leaf [6757633144])))) (.node 845 (.node 492 (.node 251 (.leaf [7017943816]) (.leaf [5342461192])) (.node 225 (.leaf [6679034632]) (.leaf [7791274504]))) (.node 629 (.node 125 (.leaf [9518682088]) (.leaf [5355326152])) (.node 43 (.leaf [10217799352]) (.leaf [12486248632])))))
private def succLeaf167 : Tree := (.node 1269 (.node 852 (.node 540 (.node 189 (.leaf [5408599240]) (.leaf [7779591784])) (.node 95 (.leaf [7040070856]) (.leaf [4195342024]))) (.node 382 (.node 247 (.leaf [8103473128]) (.leaf [5734394632])) (.node 2 (.leaf [7059409768]) (.leaf [8286096376])))) (.node 401 (.node 270 (.node 172 (.leaf [5405390440]) (.leaf [5270391496])) (.node 120 (.leaf [9595209592]) (.leaf [4354201288]))) (.node 161 (.node 111 (.leaf [7963567624]) (.leaf [5887473256])) (.node 1 (.leaf [7891484536]) (.node 216 (.leaf [8995120120]) (.leaf [5323664584]))))))
private def succLeaf168 : Tree := (.node 962 (.node 565 (.node 271 (.node 232 (.leaf [5835074248]) (.leaf [10001039032])) (.node 267 (.leaf [8134678504]) (.leaf [6183938824]))) (.node 142 (.node 123 (.leaf [10058655736]) (.leaf [5086169800])) (.node 32 (.leaf [6317201512]) (.leaf [8018538472])))) (.node 161 (.node 114 (.node 61 (.leaf [8180000632]) (.leaf [8014585960])) (.node 15 (.leaf [6063019624]) (.leaf [6376773736]))) (.node 564 (.node 508 (.leaf [8201161720]) (.leaf [8131296376])) (.node 100 (.leaf [7208848504]) (.leaf [5411965192])))))
private def succLeaf169 : Tree := (.node 1149 (.node 893 (.node 699 (.node 593 (.leaf [8780747896]) (.leaf [5921683048])) (.node 33 (.leaf [8211206008]) (.leaf [5740670152]))) (.node 19 (.node 17 (.leaf [5001235144]) (.leaf [5404540168])) (.node 189 (.leaf [6232266856]) (.leaf [5486488264])))) (.node 223 (.node 132 (.node 18 (.leaf [5040949960]) (.leaf [8095065976])) (.node 13 (.leaf [5978084968]) (.leaf [5464112392]))) (.node 411 (.node 341 (.leaf [7786092520]) (.leaf [5994772072])) (.node 101 (.leaf [4692612808]) (.leaf [5114080456])))))
private def succLeaf170 : Tree := (.node 1290 (.node 911 (.node 308 (.node 280 (.leaf [8618167288]) (.leaf [5366745352])) (.node 185 (.leaf [5904702664]) (.leaf [5345151688]))) (.node 79 (.node 24 (.leaf [11084189176]) (.leaf [4363048648])) (.node 239 (.leaf [5319605512]) (.leaf [4956015304])))) (.node 425 (.node 383 (.node 242 (.leaf [7679996776]) (.leaf [6220418248])) (.node 2 (.leaf [6621029992]) (.leaf [7862620024]))) (.node 286 (.node 78 (.leaf [4974788296]) (.leaf [5909837416])) (.node 355 (.leaf [6395090536]) (.leaf [5819768008])))))
private def succLeaf171 : Tree := (.node 1524 (.node 1084 (.node 811 (.node 607 (.leaf [5661436168]) (.leaf [5714709256])) (.node 1 (.leaf [5424332488]) (.leaf [6170025160]))) (.node 67 (.node 63 (.leaf [7340010616]) (.leaf [7346180872])) (.node 284 (.leaf [4483028680]) (.leaf [11186225848])))) (.node 965 (.node 534 (.node 524 (.leaf [6003657928]) (.leaf [5576501512])) (.node 3 (.leaf [7426090504]) (.leaf [5398051528]))) (.node 166 (.node 61 (.leaf [5600966248]) (.leaf [7087181320])) (.node 113 (.leaf [5629774600]) (.node 230 (.leaf [6141184264]) (.leaf [9065559016]))))))
private def succLeaf172 : Tree := (.node 1278 (.node 773 (.node 205 (.node 116 (.leaf [5392279816]) (.leaf [7477108840])) (.node 403 (.leaf [5847595720]) (.leaf [7138199656]))) (.node 59 (.node 47 (.leaf [5407230664]) (.leaf [5423959240])) (.node 268 (.leaf [8250439528]) (.leaf [9323357176])))) (.node 535 (.node 381 (.node 151 (.leaf [6142541320]) (.leaf [6163311304])) (.node 41 (.leaf [4531756744]) (.leaf [8462915560]))) (.node 99 (.node 74 (.leaf [9142086520]) (.leaf [6046780168])) (.node 136 (.leaf [9112367080]) (.leaf [5307345160])))))
private def succLeaf173 : Tree := (.node 1359 (.node 720 (.node 232 (.node 184 (.leaf [9360903160]) (.leaf [5792598280])) (.node 100 (.leaf [5347059976]) (.leaf [5216709832]))) (.node 86 (.node 76 (.leaf [6193559656]) (.leaf [5339024584])) (.node 161 (.leaf [6592085512]) (.leaf [5420190472])))) (.node 308 (.node 209 (.node 185 (.leaf [6210812680]) (.leaf [5651261704])) (.node 16 (.leaf [8094206968]) (.leaf [7960597624]))) (.node 232 (.node 34 (.leaf [4955102920]) (.leaf [10052943544])) (.node 212 (.leaf [8539443064]) (.node 169 (.leaf [9188894584]) (.leaf [5262125320]))))))
private def succLeaf174 : Tree := (.node 1249 (.node 640 (.node 316 (.node 263 (.leaf [6643103848]) (.leaf [6526528264])) (.node 130 (.leaf [5171489992]) (.leaf [5280898312]))) (.node 197 (.node 19 (.leaf [8241162760]) (.leaf [4453998280])) (.node 250 (.leaf [6727662280]) (.leaf [6125878024])))) (.node 982 (.node 797 (.node 146 (.leaf [5871130216]) (.leaf [4870168264])) (.node 1 (.leaf [5730442504]) (.leaf [6476135176]))) (.node 640 (.node 528 (.leaf [4559460040]) (.leaf [6309767944])) (.node 38 (.leaf [4256093896]) (.leaf [5211998920])))))
private def succLeaf175 : Tree := (.node 1731 (.node 388 (.node 154 (.node 131 (.leaf [4849060552]) (.leaf [5704161544])) (.node 61 (.leaf [4929574600]) (.leaf [10207429624]))) (.node 530 (.node 340 (.leaf [5825910376]) (.leaf [10450927288])) (.node 196 (.leaf [5287173832]) (.leaf [4474525384])))) (.node 339 (.node 61 (.node 55 (.leaf [6153705736]) (.leaf [5484746440])) (.node 7 (.leaf [5127064264]) (.leaf [8792220664]))) (.node 112 (.node 73 (.leaf [4660584136]) (.leaf [5945928904])) (.node 63 (.leaf [7748157304]) (.node 54 (.leaf [7754327560]) (.leaf [5713340680]))))))
private def succLeaf176 : Tree := (.node 1033 (.node 780 (.node 437 (.node 266 (.leaf [5730069256]) (.leaf [6120601192])) (.node 172 (.leaf [5239909576]) (.leaf [6469421320]))) (.node 59 (.node 49 (.leaf [4522417864]) (.leaf [6030531784])) (.node 34 (.leaf [4837866760]) (.leaf [6173874280])))) (.node 444 (.node 380 (.node 307 (.leaf [8823426040]) (.leaf [5766921928])) (.node 56 (.leaf [7805345896]) (.leaf [7005949048]))) (.node 107 (.node 24 (.leaf [6055562440]) (.leaf [8707286008])) (.node 198 (.leaf [5522819848]) (.leaf [4784818888])))))
private def succLeaf177 : Tree := (.node 1092 (.node 529 (.node 96 (.node 68 (.leaf [8703333496]) (.leaf [7065521272])) (.node 167 (.leaf [7980018184]) (.leaf [5645134600]))) (.node 427 (.node 9 (.leaf [6035666536]) (.leaf [7885255528])) (.node 74 (.leaf [5597342920]) (.leaf [7546346344])))) (.node 640 (.node 44 (.node 42 (.leaf [5945597128]) (.leaf [5261212936])) (.node 113 (.leaf [6088939624]) (.leaf [6600349288]))) (.node 205 (.node 76 (.leaf [6921014392]) (.leaf [8292216808])) (.node 114 (.leaf [5851444840]) (.leaf [5550161608])))))
private def succLeaf178 : Tree := (.node 1079 (.node 343 (.node 156 (.node 89 (.leaf [5477600008]) (.leaf [8474840056])) (.node 146 (.leaf [4424801992]) (.leaf [6190185160]))) (.node 178 (.node 54 (.leaf [4760108296]) (.leaf [5761375432])) (.node 279 (.leaf [7033772296]) (.leaf [4688287432])))) (.node 672 (.node 310 (.node 32 (.leaf [5176278280]) (.leaf [6601706344])) (.node 332 (.leaf [6619913416]) (.leaf [6505945192]))) (.node 225 (.node 131 (.leaf [6618959368]) (.leaf [5766510184])) (.node 114 (.leaf [8368744312]) (.leaf [6251763304])))))
private def succLeaf179 : Tree := (.node 735 (.node 562 (.node 307 (.leaf [5806225000]) (.node 148 (.leaf [5676440776]) (.leaf [5518108936]))) (.node 98 (.node 11 (.leaf [4970462920]) (.leaf [7051250536])) (.node 50 (.leaf [5973424840]) (.leaf [4603352776])))) (.node 540 (.node 102 (.leaf [5879355496,9391393288]) (.node 290 (.leaf [6934674952]) (.node 93 (.leaf [6669977704]) (.leaf [9913450168])))) (.node 81 (.node 37 (.leaf [5549788360]) (.leaf [6110426728])) (.node 273 (.leaf [4747610824]) (.node 32 (.leaf [5593283848]) (.leaf [6534024712]))))))
private def succLeaf180 : Tree := (.node 758 (.node 283 (.node 185 (.node 5 (.leaf [6735721672]) (.leaf [5229693640])) (.node 66 (.leaf [5721290344]) (.leaf [10976985784]))) (.node 357 (.node 205 (.leaf [4763213512]) (.leaf [6985693288])) (.node 107 (.leaf [5433174280]) (.leaf [4885528264])))) (.node 448 (.node 160 (.node 106 (.leaf [6884281864]) (.leaf [8700327784])) (.node 73 (.leaf [4966694152]) (.leaf [6252038920]))) (.node 254 (.node 106 (.leaf [8862659560]) (.leaf [6585043048])) (.node 10 (.leaf [5464853704]) (.leaf [6717914632])))))
private def succLeaf181 : Tree := (.node 1040 (.node 641 (.node 392 (.node 343 (.leaf [5546019592]) (.leaf [4828527880])) (.node 163 (.leaf [6336641800]) (.leaf [9754306552]))) (.node 262 (.node 69 (.leaf [6935300200]) (.leaf [4887448264])) (.node 53 (.leaf [6073031944]) (.leaf [4717993672])))) (.node 313 (.node 150 (.node 89 (.leaf [6361672456]) (.leaf [8165856376])) (.node 155 (.leaf [5263903432]) (.leaf [5090928904]))) (.node 268 (.node 183 (.leaf [6768932968]) (.leaf [4367570632])) (.node 225 (.leaf [7826947192]) (.leaf [8939187064])))))
private def succLeaf182 : Tree := (.node 887 (.node 550 (.node 414 (.node 215 (.leaf [6163326568]) (.leaf [9034952680])) (.node 64 (.leaf [5903452936]) (.leaf [4295317192]))) (.node 151 (.node 69 (.leaf [6251707144]) (.leaf [6358768840])) (.node 122 (.leaf [6138215944]) (.leaf [9151663096])))) (.node 830 (.node 622 (.node 148 (.leaf [12002519224]) (.leaf [9801114616])) (.node 91 (.leaf [5856271624]) (.leaf [6612870760]))) (.node 198 (.node 146 (.leaf [4730912008]) (.leaf [6496295176])) (.node 43 (.leaf [6882307192]) (.leaf [6067485448])))))
private def succLeaf183 : Tree := (.node 837 (.node 547 (.node 102 (.node 55 (.leaf [8213492584]) (.leaf [6172505704])) (.node 271 (.leaf [6189234280]) (.leaf [9111480184]))) (.node 89 (.node 71 (.leaf [4677864136]) (.leaf [6082436296])) (.node 75 (.leaf [6053281288]) (.leaf [6928586344])))) (.node 849 (.node 493 (.node 76 (.leaf [6926023432]) (.leaf [13710688696])) (.node 72 (.leaf [5916069064]) (.leaf [7331851384]))) (.node 237 (.node 207 (.leaf [5981984872]) (.leaf [5982550792])) (.node 22 (.leaf [5595974344]) (.node 37 (.leaf [5492432584]) (.leaf [8439183208]))))))
private def succLeaf184 : Tree := (.node 1306 (.node 623 (.node 98 (.node 2 (.leaf [5276572936]) (.leaf [6104299624])) (.node 339 (.leaf [6279534856]) (.leaf [4786413256]))) (.node 171 (.node 90 (.leaf [4972554952]) (.leaf [5855898376])) (.node 507 (.leaf [5053720840]) (.leaf [7041831688])))) (.node 536 (.node 278 (.node 171 (.leaf [5535803656]) (.leaf [5602066120])) (.node 9 (.leaf [5069323528]) (.leaf [4726675144]))) (.node 521 (.node 206 (.leaf [5936765032]) (.leaf [5191638280])) (.node 378 (.leaf [7492937320]) (.leaf [5143846600])))))
private def succLeaf185 : Tree := (.node 1361 (.node 880 (.node 345 (.node 14 (.leaf [5770963720]) (.leaf [10241687224])) (.node 486 (.leaf [8185276936]) (.leaf [7078124392]))) (.node 247 (.node 1 (.leaf [4641740488]) (.leaf [5193558280])) (.node 146 (.leaf [5024103688]) (.leaf [8429906440])))) (.node 592 (.node 313 (.node 205 (.leaf [5570013448]) (.leaf [6025329352])) (.node 256 (.leaf [5977273960]) (.leaf [5614335592]))) (.node 104 (.node 102 (.leaf [9850558312]) (.leaf [7393839976])) (.node 180 (.leaf [8497475560]) (.leaf [5887204552])))))
private def succLeaf186 : Tree := (.node 601 (.node 362 (.node 230 (.node 74 (.leaf [5858962120]) (.leaf [4266120904])) (.node 41 (.leaf [4630060744]) (.leaf [8158566376]))) (.node 224 (.node 40 (.leaf [4814116552]) (.leaf [6664878856])) (.node 13 (.leaf [4748203720]) (.leaf [6862621816])))) (.node 960 (.node 712 (.node 538 (.leaf [6993189736]) (.leaf [8494093432])) (.node 131 (.leaf [6744788488]) (.leaf [5892339304]))) (.node 400 (.node 234 (.leaf [7343446888]) (.leaf [6711203944])) (.node 46 (.leaf [6769819144]) (.leaf [5802269896])))))
private def succLeaf187 : Tree := (.node 464 (.node 360 (.node 223 (.node 212 (.leaf [8574003064]) (.leaf [5096292040])) (.node 5 (.leaf [7177079656]) (.leaf [4545126088]))) (.node 32 (.node 25 (.leaf [4729181896]) (.leaf [6005184616])) (.node 1 (.leaf [4432156360]) (.leaf [4983974152])))) (.node 712 (.node 133 (.node 28 (.leaf [6388546312]) (.leaf [8235093880])) (.node 180 (.leaf [6777687160]) (.leaf [6795806824]))) (.node 135 (.node 93 (.leaf [6222179080]) (.leaf [8980964344])) (.node 114 (.leaf [6659853832]) (.node 152 (.leaf [6820837480]) (.leaf [6267499720]))))))
private def succLeaf188 : Tree := (.node 946 (.node 530 (.node 39 (.node 20 (.leaf [5550093928]) (.leaf [6423313096])) (.node 22 (.leaf [5902084360]) (.leaf [5798542600]))) (.node 171 (.node 98 (.leaf [5011357384]) (.leaf [11125759672])) (.node 186 (.leaf [5092523272]) (.leaf [5278664968])))) (.node 299 (.node 43 (.node 13 (.leaf [7290453880]) (.leaf [6362617960])) (.node 106 (.leaf [6475632136]) (.leaf [6710872168]))) (.node 318 (.node 310 (.leaf [6597380968]) (.leaf [7194692728])) (.node 178 (.leaf [6244306120]) (.leaf [5908176136])))))
private def succLeaf189 : Tree := (.node 812 (.node 513 (.node 317 (.node 86 (.leaf [6182565064]) (.leaf [7334170120])) (.node 190 (.leaf [9710550712]) (.leaf [4546797256]))) (.node 95 (.node 21 (.leaf [6955460200]) (.leaf [9312547816])) (.node 43 (.leaf [6526650472]) (.leaf [7739998072])))) (.node 392 (.node 298 (.node 148 (.leaf [6568103032]) (.leaf [6532822216])) (.node 32 (.leaf [5449956616]) (.leaf [6390697480]))) (.node 396 (.node 194 (.leaf [7358725240]) (.leaf [6512446312])) (.node 510 (.leaf [7385188456]) (.node 129 (.leaf [6264045064]) (.leaf [5180397256]))))))
private def succLeaf190 : Tree := (.node 781 (.node 331 (.node 175 (.node 63 (.leaf [9625616056]) (.leaf [7674440824])) (.node 116 (.leaf [6564027592]) (.leaf [6441715816]))) (.node 109 (.node 2 (.leaf [6331439368]) (.leaf [7449978376])) (.node 204 (.leaf [9389075320]) (.leaf [6738699880])))) (.node 322 (.node 221 (.node 106 (.leaf [9551407096]) (.leaf [7273790584])) (.node 41 (.leaf [6193314568]) (.leaf [6165072136]))) (.node 170 (.node 156 (.leaf [6808657096]) (.leaf [6315063400])) (.node 67 (.leaf [4936170760]) (.leaf [5512885864])))))
private def succLeaf191 : Tree := (.node 1076 (.node 78 (.node 73 (.node 19 (.leaf [5462572744]) (.leaf [6179110408])) (.leaf [7624047736,7500996712])) (.node 550 (.node 364 (.leaf [5994968680]) (.leaf [4883122888])) (.node 157 (.leaf [4263958216]) (.leaf [7457680504])))) (.node 457 (.node 200 (.node 89 (.leaf [4534785736]) (.leaf [8825712616])) (.node 255 (.leaf [6108379912]) (.leaf [5402402056]))) (.node 14 (.node 4 (.leaf [6230128744]) (.leaf [9723700216])) (.node 330 (.leaf [4851236104]) (.node 537 (.leaf [8644441960]) (.leaf [5652723304]))))))
private def succLeaf192 : Tree := (.node 890 (.node 404 (.node 315 (.node 209 (.leaf [4798188232]) (.leaf [7073025544])) (.node 45 (.leaf [8889071464]) (.leaf [5885835976]))) (.node 175 (.node 2 (.leaf [6029178472]) (.leaf [6573609736])) (.node 78 (.leaf [6729423112]) (.leaf [9051403240])))) (.node 199 (.node 77 (.node 56 (.leaf [4489565896]) (.leaf [8902240120])) (.node 80 (.leaf [5939109064]) (.leaf [6877981816]))) (.node 590 (.node 206 (.leaf [5317467400]) (.leaf [5713169608])) (.node 44 (.leaf [5772741832]) (.leaf [7124043880])))))
private def succLeaf193 : Tree := (.node 839 (.node 509 (.node 199 (.node 150 (.leaf [6550416136]) (.leaf [5452647112])) (.node 133 (.leaf [6796693000]) (.leaf [6488675080]))) (.node 120 (.node 2 (.leaf [6670732408]) (.leaf [7203953512])) (.node 177 (.leaf [5083409608]) (.leaf [9127930744])))) (.node 382 (.node 134 (.node 72 (.leaf [4852907272]) (.leaf [6630325768])) (.node 186 (.leaf [6793047160]) (.leaf [7228984168]))) (.node 421 (.node 71 (.leaf [5628234952]) (.leaf [6838932232])) (.node 71 (.leaf [5443139176]) (.leaf [6847711336])))))
private def succLeaf194 : Tree := (.node 996 (.node 403 (.node 166 (.leaf [5390740168]) (.node 105 (.leaf [10672636600,4755889864]) (.leaf [7690344424]))) (.node 275 (.node 134 (.leaf [6681344104]) (.leaf [7119018856])) (.node 113 (.leaf [4432666312]) (.leaf [6625512568])))) (.node 848 (.node 563 (.node 397 (.leaf [6361249384]) (.leaf [10462778344])) (.node 219 (.leaf [6271179976]) (.leaf [7114767112]))) (.node 204 (.node 101 (.leaf [5737829992]) (.leaf [6934797160])) (.node 166 (.leaf [5305805512]) (.leaf [4670955208])))))
private def succLeaf195 : Tree := (.node 1244 (.node 572 (.node 130 (.node 59 (.leaf [7605409768]) (.leaf [4557985480])) (.node 87 (.leaf [5768682760]) (.leaf [10719444664]))) (.node 117 (.node 46 (.leaf [5189232904]) (.leaf [7793335144])) (.node 271 (.leaf [5656062664]) (.leaf [7955666920])))) (.node 232 (.node 203 (.node 101 (.leaf [6393328840]) (.leaf [10539305848])) (.node 1 (.leaf [8082587512]) (.leaf [9186223096]))) (.node 464 (.node 198 (.leaf [8907663880]) (.leaf [6849862504])) (.node 67 (.leaf [8847313912]) (.node 240 (.leaf [4797275848]) (.leaf [5790809800]))))))
private def succLeaf196 : Tree := (.node 960 (.node 371 (.node 115 (.node 92 (.leaf [7681937272]) (.leaf [4915418824])) (.node 234 (.leaf [6601461256]) (.leaf [5104298248]))) (.node 587 (.node 338 (.leaf [6723210088]) (.leaf [6191945992])) (.node 1 (.leaf [6790604392]) (.leaf [7909143400])))) (.node 669 (.node 233 (.node 61 (.leaf [8032194424]) (.leaf [6308394184])) (.node 123 (.leaf [7399951480]) (.leaf [6245219080]))) (.node 41 (.node 15 (.leaf [6652479592]) (.leaf [6019279624])) (.node 2 (.leaf [6624237160]) (.leaf [7865827192])))))
private def succLeaf197 : Tree := (.node 1042 (.node 379 (.node 244 (.node 49 (.leaf [4712341192]) (.leaf [6693932152])) (.node 12 (.leaf [6078851848]) (.leaf [4752056008]))) (.node 256 (.node 62 (.leaf [6516526600]) (.leaf [7484554360])) (.node 202 (.leaf [6638275432]) (.leaf [5758757128])))) (.node 851 (.node 274 (.node 47 (.leaf [6214073032]) (.leaf [7509585016])) (.node 321 (.leaf [5389519624]) (.leaf [6982710472]))) (.node 106 (.node 15 (.leaf [6567544936]) (.leaf [5934344968])) (.node 354 (.leaf [6981756424]) (.leaf [7051365496])))))
private def succLeaf198 : Tree := (.node 1197 (.node 420 (.node 220 (.node 151 (.leaf [7399619704]) (.leaf [7286128504])) (.node 166 (.leaf [5696850184]) (.leaf [5061999880]))) (.node 478 (.node 406 (.leaf [9104738824]) (.leaf [7532190568])) (.node 126 (.leaf [4738776328]) (.leaf [7032774760])))) (.node 137 (.node 83 (.node 29 (.leaf [7188588136]) (.leaf [6958562824])) (.node 49 (.leaf [6722063560]) (.leaf [5008952008]))) (.node 224 (.node 74 (.leaf [10001295352]) (.leaf [7215398008])) (.node 221 (.leaf [6896821768]) (.leaf [6577289992])))))
private def succLeaf199 : Tree := (.node 899 (.node 559 (.node 358 (.node 218 (.leaf [4685728456]) (.leaf [4977497800])) (.node 69 (.leaf [7201193848]) (.leaf [5611915528]))) (.node 43 (.node 34 (.leaf [8073935992]) (.leaf [4977065224])) (.node 75 (.leaf [5037070024]) (.leaf [7247078920])))) (.node 637 (.node 332 (.node 198 (.leaf [7009581160]) (.leaf [7255858024])) (.node 156 (.leaf [6947840104]) (.leaf [5962172680]))) (.node 273 (.node 79 (.leaf [4924017352]) (.leaf [7130463352])) (.node 133 (.leaf [7089490792]) (.node 176 (.leaf [6699438856]) (.leaf [5259673288]))))))
private def succLeaf200 : Tree := (.node 980 (.node 392 (.node 75 (.node 66 (.leaf [7298097256]) (.leaf [7278284296])) (.node 236 (.leaf [4892563144]) (.leaf [5319245512]))) (.node 122 (.leaf [7003810936]) (.node 240 (.leaf [5103385864,9256661992]) (.leaf [6096919816])))) (.node 245 (.node 68 (.node 14 (.leaf [8189744248]) (.leaf [7522913800])) (.node 39 (.leaf [7286414536]) (.leaf [10128841192]))) (.node 217 (.node 158 (.leaf [9899294392]) (.leaf [4629913288])) (.node 138 (.leaf [9501291496]) (.leaf [7329302632])))))
private def succLeaf201 : Tree := (.node 978 (.node 586 (.node 176 (.node 69 (.leaf [6614504200]) (.leaf [6721565896])) (.node 97 (.leaf [5174738632]) (.leaf [9514460152]))) (.node 123 (.node 55 (.leaf [4892314312]) (.leaf [6918876280])) (.node 54 (.leaf [7573932136]) (.leaf [5018451208])))) (.node 712 (.node 41 (.node 8 (.leaf [5682936520]) (.leaf [9333189496])) (.node 343 (.leaf [5058166024]) (.leaf [5742508744]))) (.node 132 (.node 115 (.leaf [5516569288]) (.leaf [6520183048])) (.node 92 (.leaf [5648397928]) (.leaf [9577819000])))))
private def succLeaf202 : Tree := (.node 1362 (.node 439 (.node 294 (.node 220 (.leaf [7816173544]) (.leaf [6445233352])) (.node 42 (.leaf [9740150776]) (.leaf [5569842376]))) (.node 626 (.node 325 (.leaf [7288820488]) (.leaf [9366828904])) (.node 295 (.leaf [5598001864]) (.leaf [7812791416])))) (.node 547 (.node 328 (.node 312 (.leaf [6653365768]) (.leaf [7060626280])) (.node 87 (.leaf [6427426312]) (.leaf [5431634632]))) (.node 165 (.node 139 (.leaf [5563463272]) (.leaf [7731238888])) (.node 195 (.leaf [6486998536]) (.leaf [6651111016])))))
private def succLeaf203 : Tree := (.node 748 (.node 492 (.node 236 (.node 187 (.leaf [5484907720]) (.leaf [7028173576])) (.node 196 (.leaf [5315062024]) (.leaf [5501594824]))) (.node 91 (.node 43 (.leaf [6704384104]) (.leaf [7917731704])) (.node 21 (.leaf [10469737144]) (.leaf [8132941000])))) (.node 340 (.node 72 (.node 53 (.leaf [4991838472]) (.leaf [5247412936])) (.node 252 (.leaf [6478444648]) (.leaf [7547017192]))) (.node 250 (.node 116 (.leaf [7536458872]) (.leaf [6538016872])) (.node 16 (.leaf [6975691624]) (.node 314 (.leaf [6342491656]) (.leaf [8379091960]))))))
private def succLeaf204 : Tree := (.node 689 (.node 264 (.node 129 (.node 126 (.leaf [4923104968]) (.leaf [6217922152])) (.node 127 (.leaf [7370091640]) (.leaf [4560166600]))) (.node 341 (.node 129 (.leaf [7807766392]) (.leaf [8405555176])) (.node 8 (.leaf [5848684648]) (.leaf [5230127368])))) (.node 489 (.node 328 (.node 120 (.leaf [6127852744]) (.leaf [5416660168])) (.node 102 (.leaf [5901913288]) (.leaf [11151525880]))) (.node 19 (.node 17 (.leaf [5162478280]) (.leaf [5565783304])) (.node 90 (.leaf [6393509992]) (.leaf [7440921448])))))
private def succLeaf205 : Tree := (.node 614 (.node 238 (.node 15 (.node 8 (.leaf [5202193096]) (.leaf [10642030264])) (.node 130 (.leaf [7462082536]) (.leaf [5625355528]))) (.node 371 (.node 326 (.leaf [7623544696]) (.leaf [6156015208])) (.node 2 (.leaf [6985436680]) (.leaf [8294157304])))) (.node 616 (.node 268 (.node 149 (.leaf [4838170312]) (.leaf [9563903848])) (.node 335 (.leaf [7592524552]) (.leaf [4936023304]))) (.node 341 (.node 339 (.leaf [8482082680]) (.leaf [7417727848])) (.node 13 (.leaf [8644414456]) (.node 118 (.leaf [4994943688]) (.leaf [7027675912]))))))
private def succLeaf206 : Tree := (.node 803 (.node 410 (.node 239 (.node 92 (.leaf [5480848648]) (.leaf [7355986792])) (.node 75 (.leaf [5117258440]) (.leaf [7036455016]))) (.node 356 (.node 67 (.leaf [5198424328]) (.leaf [7538610040])) (.node 36 (.leaf [5107789000]) (.leaf [5989046536])))) (.node 642 (.node 249 (.node 1 (.leaf [6071080552]) (.leaf [7107585544])) (.node 134 (.leaf [7706243944]) (.leaf [6048618760]))) (.node 216 (.node 69 (.leaf [7411957624]) (.leaf [5822679304])) (.node 102 (.leaf [11279071720]) (.leaf [6421337704])))))
private def succLeaf207 : Tree := (.node 991 (.node 457 (.node 172 (.node 144 (.leaf [6268567240]) (.leaf [6751343368])) (.node 88 (.leaf [8597890936]) (.leaf [5875952392]))) (.node 384 (.node 314 (.leaf [7158603880]) (.leaf [7737449320])) (.node 148 (.leaf [7341227128]) (.leaf [5904111880])))) (.node 763 (.node 708 (.node 641 (.leaf [7022650888]) (.leaf [7327022968])) (.node 2 (.leaf [7982078824]) (.leaf [5737744648]))) (.node 287 (.node 16 (.leaf [4785359560]) (.leaf [5844806344])) (.node 267 (.leaf [8144410600]) (.node 197 (.leaf [5791017736]) (.leaf [7073669224]))))))
private def succLeaf208 : Tree := (.node 1413 (.node 172 (.node 128 (.node 110 (.leaf [5807704840]) (.leaf [6691830472])) (.node 21 (.leaf [4410824392]) (.leaf [7256292472]))) (.node 479 (.node 197 (.leaf [8439051016]) (.leaf [5553522952])) (.node 588 (.leaf [7696967176]) (.leaf [5229214984])))) (.node 356 (.node 157 (.node 82 (.leaf [7868078056]) (.leaf [4866276616])) (.node 2 (.leaf [6979348072]) (.leaf [8220938104]))) (.node 279 (.node 159 (.leaf [7721522296]) (.leaf [6433962760])) (.node 117 (.leaf [5722770184]) (.leaf [7747985512])))))
private def succLeaf209 : Tree := (.node 879 (.node 444 (.node 209 (.node 48 (.leaf [4834170568]) (.leaf [6208023304])) (.node 45 (.leaf [5468588296]) (.leaf [10104553144]))) (.node 121 (.node 21 (.leaf [4940799688]) (.leaf [5508303112])) (.node 10 (.leaf [5377952968]) (.leaf [7436320264])))) (.node 398 (.node 200 (.node 18 (.leaf [7112530792]) (.leaf [6926824648])) (.node 128 (.leaf [5144280328]) (.leaf [6886591336]))) (.node 199 (.node 35 (.leaf [7698328696]) (.leaf [4333065928])) (.node 115 (.leaf [7944605560]) (.leaf [6946163560])))))
private def succLeaf210 : Tree := (.node 904 (.node 440 (.node 291 (.node 216 (.leaf [7636587640]) (.leaf [7171454152])) (.node 148 (.leaf [5116346056]) (.leaf [4749235912]))) (.node 89 (.node 40 (.leaf [5301053704]) (.leaf [7487338600])) (.node 50 (.leaf [5774227048]) (.leaf [7778238328])))) (.node 527 (.node 137 (.node 56 (.leaf [5423368456]) (.leaf [7986844792])) (.node 219 (.leaf [5451003496]) (.leaf [5332733128]))) (.node 215 (.node 43 (.leaf [5413899016]) (.leaf [9945409528])) (.node 5 (.leaf [6801656680]) (.leaf [4975009480])))))
private def succLeaf211 : Tree := (.node 724 (.node 493 (.node 355 (.node 292 (.leaf [10817588728]) (.leaf [5031411400])) (.node 124 (.leaf [10190039032]) (.leaf [6574677256]))) (.node 43 (.node 37 (.leaf [8018050168]) (.leaf [5689292392])) (.node 183 (.leaf [4175877832]) (.leaf [8000671240])))) (.node 697 (.node 370 (.node 356 (.leaf [5048098504]) (.leaf [5166241480])) (.node 73 (.leaf [5539609288]) (.leaf [9979048936]))) (.node 118 (.node 16 (.leaf [8262679672]) (.leaf [5627423944])) (.node 267 (.leaf [7435822600]) (.node 153 (.leaf [5373242056]) (.leaf [7444601704]))))))
private def succLeaf212 : Tree := (.node 918 (.node 171 (.node 15 (.leaf [5010303688]) (.node 155 (.leaf [7672846312]) (.leaf [4539651784]))) (.node 16 (.leaf [8051689576,5091469576]) (.node 424 (.leaf [6150916360]) (.node 99 (.leaf [8504921080]) (.leaf [4963163848]))))) (.node 186 (.node 73 (.node 48 (.leaf [5448416968]) (.leaf [10919625400])) (.node 89 (.leaf [7486840936]) (.leaf [5454674632]))) (.node 163 (.node 122 (.leaf [5231905480]) (.leaf [4401485512])) (.node 109 (.leaf [6997940488]) (.leaf [10055576440])))))
private def succLeaf213 : Tree := (.node 640 (.node 369 (.node 166 (.node 85 (.leaf [5542489288]) (.leaf [5657589352])) (.node 116 (.leaf [7159490056]) (.leaf [6284099080]))) (.node 109 (.node 108 (.leaf [5288307400]) (.leaf [6448211560])) (.node 70 (.leaf [7566750568]) (.leaf [7740942856])))) (.node 223 (.node 80 (.node 15 (.leaf [7587911656]) (.leaf [10317584872])) (.node 141 (.leaf [6107172040]) (.leaf [6507783784]))) (.node 326 (.node 13 (.leaf [7749373816]) (.leaf [5874583816])) (.node 47 (.leaf [6281844328]) (.leaf [8419986424])))))
private def succLeaf214 : Tree := (.node 1032 (.node 561 (.node 367 (.node 95 (.leaf [5787077320]) (.leaf [5358267592])) (.node 116 (.leaf [7210508392]) (.leaf [6335117416]))) (.node 386 (.node 190 (.leaf [4764826888]) (.leaf [7393131640])) (.node 70 (.leaf [8053141480]) (.leaf [6199164424])))) (.node 162 (.node 47 (.node 41 (.leaf [5871680200]) (.leaf [5246909704])) (.node 95 (.leaf [7167192184]) (.leaf [4654292680]))) (.node 19 (.node 18 (.leaf [5684062984]) (.leaf [6363276904])) (.node 118 (.leaf [7481815912]) (.leaf [8235764728])))))
private def succLeaf215 : Tree := (.node 772 (.node 291 (.node 135 (.node 63 (.leaf [7226764408]) (.leaf [7232934664])) (.node 23 (.leaf [7664439160]) (.leaf [8847197704]))) (.node 170 (.node 103 (.leaf [4303869640]) (.leaf [10176123880])) (.node 219 (.leaf [6196909672]) (.leaf [5273332936])))) (.node 187 (.node 116 (.node 88 (.leaf [6633977032]) (.leaf [9094302712])) (.node 48 (.leaf [5758586056]) (.leaf [5313047752]))) (.node 107 (.node 32 (.leaf [4344585928]) (.leaf [7477564168])) (.node 6 (.leaf [5422456072]) (.node 428 (.leaf [6537432184]) (.leaf [6266869864]))))))
private def succLeaf216 : Tree := (.node 503 (.node 223 (.node 132 (.node 5 (.leaf [7968206824]) (.leaf [10432790200])) (.node 8 (.leaf [7082257528]) (.leaf [8898216040]))) (.node 159 (.node 114 (.leaf [8129668984]) (.leaf [6012687976])) (.node 2 (.leaf [6842109448]) (.leaf [8150830072])))) (.node 630 (.node 391 (.node 207 (.leaf [5638843144]) (.leaf [6616169992])) (.node 66 (.leaf [5281119496]) (.leaf [8318463976]))) (.node 319 (.node 131 (.leaf [10252651384]) (.leaf [8621009416])) (.node 130 (.leaf [5228113096]) (.leaf [5337521416])))))
private def succLeaf217 : Tree := (.node 375 (.node 120 (.node 91 (.node 43 (.leaf [6893127784]) (.leaf [8106475384])) (.node 27 (.leaf [10658480824]) (.leaf [5354208520]))) (.node 237 (.node 208 (.leaf [6181935208]) (.leaf [6667188328])) (.node 16 (.leaf [4990618312]) (.leaf [6050065096])))) (.node 269 (.node 114 (.node 113 (.leaf [8044734328]) (.leaf [5845719304])) (.node 107 (.leaf [5927753320]) (.leaf [7725202552]))) (.node 187 (.node 101 (.leaf [8349669352]) (.leaf [5967468136])) (.node 23 (.leaf [5933533960]) (.leaf [7895485288])))))
private def succLeaf218 : Tree := (.node 1338 (.node 581 (.node 344 (.node 209 (.leaf [4642281160]) (.leaf [5679352072])) (.node 121 (.leaf [8394991480]) (.leaf [5316413704]))) (.node 539 (.node 371 (.leaf [8594298856]) (.leaf [11967819256])) (.node 55 (.leaf [4312717000]) (.leaf [5269273864])))) (.node 231 (.node 76 (.node 45 (.leaf [5760218728]) (.leaf [5754526984])) (.node 131 (.leaf [4905683656]) (.leaf [5760784648]))) (.node 53 (.node 40 (.leaf [5538015496]) (.leaf [7847351416])) (.node 180 (.leaf [5390936776]) (.leaf [5882533480])))))
private def succLeaf219 : Tree := (.node 964 (.node 369 (.node 13 (.node 12 (.leaf [5848599304]) (.leaf [4924456648])) (.node 23 (.leaf [5670149320]) (.leaf [8426196856]))) (.node 72 (.node 47 (.leaf [5594417416]) (.leaf [4597061320])) (.node 279 (.leaf [5873064040]) (.leaf [6413282056])))) (.node 444 (.node 341 (.node 330 (.leaf [8670826360]) (.leaf [6614416072])) (.node 8 (.leaf [8833158136]) (.leaf [6093187336]))) (.node 361 (.node 205 (.leaf [5664377608]) (.leaf [6119693512])) (.node 6 (.leaf [7762416760]) (.node 317 (.leaf [8459836264]) (.leaf [12069855928]))))))
private def succLeaf220 : Tree := (.node 656 (.node 306 (.node 164 (.node 135 (.leaf [5679328456]) (.leaf [4879236808])) (.node 56 (.leaf [6177790216]) (.leaf [10116987400]))) (.node 108 (.node 63 (.leaf [4960402696]) (.leaf [5425146568])) (.node 226 (.leaf [7894987624]) (.leaf [7724750824])))) (.node 580 (.node 453 (.node 25 (.leaf [6435409096]) (.leaf [5347719880])) (.node 16 (.leaf [5550634600]) (.leaf [6610081384]))) (.node 131 (.node 39 (.leaf [8556825592]) (.leaf [5579442952])) (.node 116 (.leaf [6940087048]) (.leaf [6064696072])))))
private def succLeaf221 : Tree := (.node 1377 (.node 828 (.node 457 (.node 23 (.leaf [5619157768]) (.leaf [4650695944])) (.node 217 (.leaf [8436733048]) (.leaf [7457105512]))) (.node 167 (.node 138 (.leaf [5173927624]) (.leaf [4597648072])) (.node 116 (.leaf [7618655080]) (.leaf [6743264104])))) (.node 331 (.node 319 (.node 3 (.leaf [8200107880]) (.leaf [7801278328])) (.node 10 (.leaf [5371500232]) (.leaf [6333748840]))) (.node 340 (.node 115 (.leaf [7575338872]) (.leaf [6092209672])) (.node 44 (.leaf [5534223112]) (.node 63 (.leaf [7634911096]) (.leaf [7641081352]))))))
private def succLeaf222 : Tree := (.node 933 (.node 661 (.node 385 (.node 132 (.leaf [4481425096]) (.leaf [4665480904])) (.node 260 (.leaf [8176086136]) (.leaf [5296728328]))) (.node 60 (.node 11 (.leaf [6356175112]) (.leaf [5088992968])) (.node 158 (.leaf [6999760072]) (.leaf [7885710856])))) (.node 532 (.node 200 (.node 22 (.leaf [7649211592]) (.leaf [6658329448])) (.node 259 (.leaf [6143228008]) (.leaf [5653675720]))) (.node 94 (.node 87 (.leaf [7692099688]) (.leaf [7490404216])) (.node 82 (.leaf [9306362728]) (.leaf [8056821736])))))
private def succLeaf223 : Tree := (.node 1126 (.node 513 (.node 157 (.node 10 (.leaf [6046989832]) (.leaf [7866771976])) (.node 313 (.leaf [4904771272]) (.leaf [7936729192]))) (.node 357 (.node 257 (.leaf [5022914248]) (.leaf [5211793672])) (.node 108 (.leaf [5484096712]) (.leaf [5697046792])))) (.node 266 (.node 130 (.node 70 (.leaf [5121158344]) (.leaf [10667796472])) (.node 1 (.leaf [5230566664]) (.leaf [5976259336]))) (.node 328 (.node 122 (.leaf [7301274472]) (.leaf [6098008168])) (.node 2 (.leaf [7075335016]) (.node 267 (.leaf [8178970600]) (.leaf [8133349240]))))))
private def succLeaf224 : Tree := (.node 432 (.node 168 (.node 109 (.node 99 (.leaf [8361593848]) (.leaf [4819836616])) (.node 47 (.leaf [5029006024]) (.leaf [8740437112]))) (.node 139 (.node 45 (.leaf [9080174440]) (.leaf [6076938952])) (.node 48 (.leaf [5305089736]) (.leaf [4859551432])))) (.node 544 (.node 380 (.node 319 (.leaf [6920526088]) (.leaf [6425803528])) (.node 123 (.leaf [5399162056]) (.leaf [4509128392]))) (.node 343 (.node 313 (.leaf [8175588472]) (.leaf [6304884328])) (.node 135 (.leaf [5985438472]) (.leaf [5185346824])))))
private def succLeaf225 : Tree := (.node 416 (.node 255 (.node 35 (.node 32 (.leaf [6392698984]) (.leaf [8094035944])) (.node 21 (.leaf [5163753160]) (.leaf [5731256584]))) (.node 113 (.node 88 (.leaf [8255498104]) (.leaf [6741519112])) (.node 1 (.leaf [5653829896]) (.leaf [6138517096])))) (.node 344 (.node 109 (.node 15 (.leaf [8276659192]) (.leaf [11006332408])) (.node 100 (.leaf [4944071368]) (.leaf [5775578728]))) (.node 483 (.node 11 (.leaf [7846286536]) (.leaf [4774616776])) (.node 11 (.leaf [10795342312]) (.leaf [6821428744])))))
private def succLeaf226 : Tree := (.node 697 (.node 354 (.node 174 (.node 105 (.leaf [4424193736]) (.leaf [7899255928])) (.node 47 (.leaf [5728352968]) (.leaf [7023864952]))) (.node 331 (.node 24 (.leaf [6219949672]) (.leaf [5997180520])) (.node 10 (.leaf [8741889016]) (.leaf [5480037640])))) (.node 369 (.node 237 (.node 136 (.leaf [6307764328]) (.leaf [4903758088])) (.node 18 (.leaf [5116447432]) (.leaf [8170563448]))) (.node 114 (.node 15 (.leaf [6053582440]) (.leaf [8768352232])) (.node 237 (.leaf [10863739576]) (.leaf [6872447080])))))
private def succLeaf227 : Tree := (.node 1093 (.node 510 (.node 415 (.node 158 (.leaf [10864871416]) (.leaf [11735918776])) (.node 61 (.leaf [6552352360]) (.leaf [4787535112]))) (.node 164 (.node 3 (.leaf [6123542632]) (.leaf [11108369080])) (.node 304 (.leaf [6938930296]) (.leaf [6462282952])))) (.node 55 (.node 43 (.node 13 (.leaf [4438546120]) (.leaf [6955617400])) (.node 2 (.leaf [7348233736]) (.leaf [8656954360]))) (.node 104 (.node 49 (.leaf [5395102984]) (.leaf [7305870088])) (.node 26 (.leaf [6472842760]) (.node 109 (.leaf [9586963576]) (.leaf [5031512776]))))))
private def succLeaf228 : Tree := (.node 900 (.node 348 (.node 38 (.node 10 (.leaf [7955321608]) (.leaf [4734487240])) (.node 55 (.leaf [6636955240]) (.leaf [10576152424]))) (.node 341 (.node 111 (.leaf [8844879736]) (.leaf [5959785736])) (.node 47 (.leaf [9007211512]) (.leaf [4538834632])))) (.node 457 (.node 249 (.node 247 (.leaf [4425864904]) (.leaf [5210881288])) (.node 92 (.leaf [6038607976]) (.leaf [7399252072]))) (.node 268 (.node 48 (.leaf [6523861096]) (.leaf [6078322792])) (.node 120 (.leaf [7581875320]) (.leaf [6870682744])))))
private def succLeaf229 : Tree := (.node 716 (.node 256 (.node 93 (.node 60 (.leaf [5790206728]) (.leaf [5225832136])) (.node 112 (.leaf [7355935864]) (.leaf [6245522632]))) (.node 260 (.node 153 (.leaf [5427268360]) (.leaf [9038416888])) (.node 104 (.leaf [10992417256]) (.leaf [8584232824])))) (.node 629 (.node 619 (.node 185 (.leaf [5981912776]) (.leaf [5019708616])) (.node 2 (.leaf [5125946632]) (.leaf [9283046392]))) (.node 68 (.node 22 (.leaf [5335116040]) (.leaf [6551374696])) (.node 36 (.leaf [5501791432]) (.leaf [6383048968])))))
private def succLeaf230 : Tree := (.node 1360 (.node 505 (.node 50 (.node 48 (.leaf [5611199752]) (.leaf [5165661448])) (.node 106 (.leaf [5993388136]) (.leaf [8100246376]))) (.node 346 (.node 101 (.leaf [5705272072]) (.leaf [9072056296])) (.node 16 (.leaf [5755893352]) (.leaf [6815340136])))) (.node 490 (.node 182 (.node 66 (.leaf [5469863176]) (.leaf [8507207656])) (.node 284 (.leaf [6561811576]) (.leaf [7918676488]))) (.node 173 (.node 22 (.leaf [5250181384]) (.leaf [6384406024])) (.node 56 (.leaf [6405176008]) (.leaf [5482728136])))))
private def succLeaf231 : Tree := (.node 880 (.node 601 (.node 43 (.node 11 (.leaf [8152396552]) (.leaf [5080726792])) (.node 10 (.leaf [6506154856]) (.leaf [8325937000]))) (.node 191 (.node 164 (.leaf [5536001224]) (.leaf [6034462984])) (.node 22 (.leaf [9148583800]) (.leaf [5670958696])))) (.node 573 (.node 421 (.node 142 (.leaf [4607254216]) (.leaf [6156211816])) (.node 86 (.leaf [6435424360]) (.leaf [6833950216]))) (.node 159 (.node 72 (.leaf [8230875112]) (.leaf [5422557448])) (.node 223 (.leaf [8583735160]) (.node 2 (.leaf [8812327912]) (.leaf [8413498360]))))))
private def succLeaf232 : Tree := (.node 1023 (.node 582 (.node 319 (.node 29 (.leaf [7379691112]) (.leaf [7149665800])) (.node 69 (.leaf [6884968552]) (.leaf [4837116616]))) (.node 305 (.node 52 (.leaf [6768392968]) (.leaf [4667662024])) (.node 104 (.leaf [6444603496]) (.leaf [5337622792])))) (.node 501 (.node 233 (.node 119 (.leaf [5040597256]) (.leaf [8307402616])) (.node 2 (.leaf [6190421608]) (.leaf [7432011640]))) (.node 44 (.node 19 (.leaf [8888855416]) (.leaf [7200684136])) (.node 71 (.leaf [6112994920]) (.leaf [9918582760])))))
private def succLeaf233 : Tree := (.node 1407 (.node 782 (.node 640 (.node 78 (.leaf [8316660232]) (.leaf [4844944648])) (.node 115 (.leaf [12886149304]) (.leaf [4945665736]))) (.node 302 (.node 239 (.leaf [7280593768]) (.leaf [4791896776])) (.node 178 (.leaf [5868072136]) (.leaf [5531942152])))) (.node 306 (.node 184 (.node 46 (.leaf [6551632648]) (.leaf [5613890248])) (.node 44 (.leaf [4634957512]) (.leaf [7347076984]))) (.node 99 (.node 11 (.leaf [5362923112]) (.leaf [7913494504])) (.node 106 (.leaf [6831975544]) (.leaf [6288022792])))))
private def succLeaf234 : Tree := (.node 674 (.node 226 (.node 171 (.leaf [5244652744]) (.node 41 (.leaf [4311733960,5325818632]) (.leaf [8380847224]))) (.node 162 (.node 81 (.leaf [7714016776]) (.leaf [9995110264])) (.node 50 (.leaf [8745569272]) (.leaf [8363468296])))) (.node 1004 (.node 466 (.node 9 (.leaf [9692394472]) (.leaf [5807901448])) (.node 19 (.leaf [8625476728]) (.leaf [4603420360]))) (.node 62 (.node 29 (.leaf [7807398760]) (.leaf [4550022856])) (.node 54 (.leaf [7765035112]) (.leaf [6932007784])))))
private def succLeaf235 : Tree := (.node 1547 (.node 440 (.node 232 (.node 111 (.leaf [8414486632]) (.leaf [7990022008])) (.node 207 (.leaf [6786755704]) (.leaf [7764082552]))) (.node 500 (.node 444 (.leaf [8867718136]) (.leaf [6711286024])) (.node 53 (.leaf [5788838152]) (.leaf [9768921976])))) (.node 320 (.node 279 (.node 205 (.leaf [5842111240]) (.leaf [6297427144])) (.node 34 (.leaf [4913364232]) (.leaf [6249371752]))) (.node 589 (.node 249 (.leaf [4676343496]) (.leaf [5886433384])) (.node 8 (.leaf [7081446520]) (.node 24 (.leaf [6131059912]) (.leaf [8782783480]))))))
private def succLeaf236 : Tree := (.node 1393 (.node 1139 (.node 540 (.node 436 (.leaf [4860316360]) (.leaf [5794281064])) (.node 390 (.leaf [6842213992]) (.leaf [11484089848]))) (.node 8 (.node 7 (.leaf [6164437096]) (.leaf [4591408840])) (.node 58 (.leaf [5143226632]) (.leaf [8560543240])))) (.node 645 (.node 342 (.node 9 (.leaf [4973772040]) (.leaf [4631123656])) (.node 130 (.leaf [6996511864]) (.leaf [11188372456]))) (.node 266 (.node 81 (.leaf [4566212296]) (.leaf [9457099768])) (.node 151 (.leaf [5217749704]) (.leaf [7561194616])))))
private def succLeaf237 : Tree := (.node 1025 (.node 260 (.node 46 (.node 25 (.leaf [8377841512]) (.leaf [5709346408])) (.node 45 (.leaf [6843571048]) (.leaf [5048295112]))) (.node 466 (.node 424 (.leaf [8611561576]) (.leaf [6812290168])) (.node 266 (.leaf [5251775752]) (.leaf [5098006792])))) (.node 474 (.node 30 (.node 11 (.leaf [6493628008]) (.leaf [6695410888])) (.node 369 (.leaf [6174182152]) (.leaf [5920000264]))) (.node 178 (.node 147 (.leaf [11586126520]) (.leaf [7293115240])) (.node 108 (.leaf [11264899960]) (.node 118 (.leaf [5881722472]) (.leaf [5550762760]))))))
private def succLeaf238 : Tree := (.node 1078 (.node 960 (.node 822 (.node 517 (.leaf [7176539656]) (.leaf [4706049736])) (.node 92 (.leaf [6727355512]) (.leaf [8087999608]))) (.node 37 (.node 2 (.leaf [7608830824]) (.leaf [8712466408])) (.node 33 (.leaf [5082504904]) (.leaf [7212608632])))) (.node 845 (.node 436 (.node 74 (.leaf [6767070328]) (.leaf [4909530376])) (.node 376 (.leaf [7227557992]) (.leaf [8957095912]))) (.node 126 (.node 32 (.leaf [5796787816]) (.leaf [5499762280])) (.node 447 (.leaf [11681164792]) (.leaf [6959779336])))))
private def succLeaf239 : Tree := (.node 1448 (.node 564 (.node 339 (.node 40 (.leaf [11924662456]) (.leaf [8775825256])) (.node 43 (.leaf [7240122232]) (.leaf [8938157032]))) (.node 556 (.node 107 (.leaf [6682135672]) (.leaf [8788993912])) (.node 15 (.leaf [9760803832]) (.leaf [6603537160])))) (.node 347 (.node 157 (.node 151 (.leaf [7010797672]) (.leaf [9033623416])) (.node 8 (.leaf [9660219064]) (.leaf [5279828680]))) (.node 145 (.node 52 (.leaf [4496465608]) (.leaf [6437169928])) (.node 57 (.leaf [9195955192]) (.node 122 (.leaf [5339400904]) (.leaf [4508980936]))))))
private def succLeaf240 : Tree := (.node 1027 (.node 371 (.node 54 (.node 8 (.leaf [5784983656]) (.leaf [5166426376])) (.node 50 (.leaf [8173181800]) (.leaf [6482490568]))) (.node 138 (.node 128 (.leaf [11783201464]) (.leaf [7194902392])) (.node 3 (.leaf [9014684536]) (.leaf [6267066472])))) (.node 848 (.node 490 (.node 482 (.leaf [5414575816]) (.leaf [9575284408])) (.node 239 (.leaf [5194894024]) (.leaf [7124171896]))) (.node 171 (.node 33 (.leaf [4791156424]) (.leaf [8919622648])) (.node 244 (.leaf [4872322312]) (.leaf [9501075448])))))
private def succLeaf241 : Tree := (.node 1191 (.node 409 (.node 246 (.node 157 (.leaf [5523859720]) (.leaf [9925541560])) (.node 107 (.leaf [5354405128]) (.leaf [7170451048]))) (.node 607 (.node 563 (.leaf [6248003176]) (.leaf [6157933768])) (.node 28 (.leaf [6301276264]) (.leaf [7573716088])))) (.node 1077 (.node 421 (.node 408 (.leaf [7001520904]) (.leaf [4213626568])) (.node 412 (.leaf [7133351032]) (.leaf [8107420168]))) (.node 314 (.node 96 (.leaf [7889431672]) (.leaf [10607330296])) (.node 234 (.leaf [5012159752]) (.leaf [7362557128])))))
private def succLeaf242 : Tree := (.node 1236 (.node 558 (.node 295 (.node 178 (.leaf [5724744904]) (.leaf [5388614920])) (.node 206 (.leaf [7969341304]) (.leaf [5602391656]))) (.node 537 (.node 294 (.leaf [9019708264]) (.leaf [8419618792])) (.node 116 (.leaf [5677563592]) (.leaf [4802172616])))) (.node 966 (.node 636 (.node 231 (.leaf [8602242040]) (.leaf [4439234248])) (.node 246 (.leaf [5662837960]) (.leaf [10381142008]))) (.node 666 (.node 603 (.leaf [5958909448]) (.leaf [5557171816])) (.node 255 (.leaf [6633347176]) (.leaf [8496146296])))))
private def succLeaf243 : Tree := (.node 538 (.node 172 (.node 55 (.node 53 (.leaf [8453782648]) (.leaf [6379165288])) (.node 20 (.leaf [7620755320]) (.leaf [4717237960]))) (.node 182 (.node 40 (.leaf [5585938696]) (.leaf [9103234168])) (.node 178 (.leaf [4802575624]) (.leaf [6009927784])))) (.node 269 (.node 198 (.node 18 (.leaf [7635704680]) (.leaf [5645510920])) (.node 25 (.leaf [5577903304]) (.leaf [6100826824]))) (.node 923 (.node 889 (.leaf [6788600584]) (.leaf [5928160456])) (.node 342 (.leaf [5720685832]) (.node 143 (.leaf [6938119288]) (.leaf [4382334664]))))))
private def succLeaf244 : Tree := (.node 950 (.node 499 (.node 358 (.node 108 (.leaf [5501004040]) (.leaf [6575180920])) (.node 50 (.leaf [5097266440]) (.leaf [8991492616]))) (.node 226 (.node 3 (.leaf [10508687848]) (.leaf [7011683848])) (.node 89 (.leaf [5156186824]) (.leaf [7418944360])))) (.node 950 (.node 264 (.node 46 (.leaf [8990061544]) (.leaf [7455791080])) (.node 553 (.leaf [6845316616]) (.leaf [6464043784]))) (.node 425 (.node 116 (.leaf [6853184632]) (.leaf [7062702184])) (.node 271 (.leaf [5605731016]) (.leaf [7905335272])))))
private def succLeaf245 : Tree := (.node 1053 (.node 641 (.node 407 (.node 102 (.leaf [11877119992]) (.leaf [6896334952])) (.node 188 (.leaf [5625591400]) (.leaf [9066589048]))) (.node 213 (.node 125 (.leaf [7532318584]) (.leaf [6825080008])) (.node 131 (.leaf [9300309112]) (.leaf [7668667144])))) (.node 1335 (.node 1095 (.node 205 (.leaf [6030854920]) (.leaf [6486170824])) (.node 93 (.leaf [5983673608]) (.leaf [7981862776]))) (.node 323 (.node 231 (.leaf [7409667592]) (.leaf [9786048184])) (.node 125 (.leaf [5983024744]) (.node 89 (.leaf [9388045288]) (.leaf [5968947976]))))))
private def succLeaf246 : Tree := (.node 901 (.node 464 (.node 261 (.node 164 (.leaf [4450754248]) (.leaf [4337784520])) (.node 59 (.leaf [6608319688]) (.leaf [4701724360]))) (.node 212 (.node 1 (.leaf [8297578360]) (.leaf [9401213944])) (.node 108 (.leaf [4819867336]) (.leaf [12004665832])))) (.node 832 (.node 492 (.node 116 (.leaf [7460685928]) (.leaf [7916305528])) (.node 273 (.leaf [9645843448]) (.leaf [9701113528]))) (.node 260 (.node 239 (.leaf [8566585192]) (.leaf [5884013320])) (.node 4 (.leaf [8785401832]) (.leaf [6406936840])))))
private def succLeaf247 : Tree := (.node 1386 (.node 771 (.node 262 (.node 99 (.leaf [9464572792]) (.leaf [9434853352])) (.node 79 (.leaf [4616789704]) (.leaf [9626904568]))) (.node 205 (.node 55 (.leaf [12402419896]) (.leaf [6234270472])) (.node 369 (.leaf [5136501448]) (.leaf [4688444680])))) (.node 717 (.node 574 (.node 21 (.leaf [4854077128]) (.leaf [7699545208])) (.node 115 (.leaf [10375429816]) (.leaf [5462296840]))) (.node 185 (.node 55 (.leaf [6473731192]) (.leaf [8861929336])) (.node 82 (.leaf [4635396808]) (.node 136 (.leaf [9511380856]) (.leaf [4927166152]))))))
private def succLeaf248 : Tree := (.node 1481 (.node 431 (.node 155 (.node 81 (.leaf [5271248584]) (.leaf [6955814008])) (.node 221 (.leaf [6418074472]) (.leaf [14110589368]))) (.node 710 (.node 59 (.leaf [7196747272]) (.leaf [5051566792])) (.node 169 (.leaf [5911841032]) (.leaf [6045103720])))) (.node 464 (.node 391 (.node 213 (.leaf [5164412104]) (.leaf [6104675944])) (.node 1 (.leaf [5209341640]) (.leaf [5955034312]))) (.node 263 (.node 75 (.leaf [7247765608]) (.leaf [4842231496])) (.node 49 (.leaf [7131190024]) (.leaf [6014606536])))))
private def succLeaf249 : Tree := (.node 1180 (.node 593 (.node 312 (.node 115 (.leaf [5788667080]) (.leaf [6792280840])) (.node 156 (.leaf [6990023800]) (.leaf [9631928296]))) (.node 433 (.node 180 (.leaf [5468572360]) (.leaf [5960169064])) (.node 114 (.leaf [6872190472]) (.leaf [12599494840])))) (.node 565 (.node 155 (.node 94 (.leaf [9450657640]) (.leaf [7470848872])) (.node 1 (.leaf [5124406984]) (.leaf [5870099656]))) (.node 241 (.node 113 (.leaf [4841982664]) (.leaf [4756864264])) (.node 62 (.leaf [7304481640]) (.leaf [5703732424])))))
private def succLeaf250 : Tree := (.node 682 (.node 176 (.node 18 (.node 13 (.leaf [6914429704]) (.leaf [8585177608])) (.node 41 (.leaf [5632604872]) (.leaf [5007834376]))) (.node 340 (.node 245 (.leaf [5474664136]) (.leaf [6923208808])) (.node 104 (.leaf [4533360328]) (.leaf [9708455800])))) (.node 655 (.node 231 (.node 69 (.leaf [4703816392]) (.leaf [8076813832])) (.node 329 (.leaf [9108366328]) (.leaf [5948320456]))) (.node 176 (.node 137 (.leaf [5519510728]) (.leaf [10114285240])) (.node 251 (.leaf [8247924712]) (.leaf [4223653576])))))
private def succLeaf251 : Tree := (.node 1319 (.node 625 (.node 199 (.node 41 (.leaf [5547670216]) (.leaf [4922899720])) (.node 68 (.leaf [8127832168]) (.leaf [6490019944]))) (.node 238 (.node 130 (.leaf [6377094664]) (.leaf [5442611464])) (.node 97 (.leaf [7322094712]) (.leaf [5897927368])))) (.node 353 (.node 256 (.node 201 (.leaf [5434576072]) (.leaf [9837952696])) (.node 26 (.leaf [5474290888]) (.leaf [7868832616]))) (.node 46 (.node 39 (.leaf [5731560136]) (.leaf [6698675320])) (.node 184 (.leaf [8324452216]) (.node 41 (.leaf [10419405496]) (.leaf [8031164392]))))))
private def succLeaf252 : Tree := (.node 1566 (.node 606 (.node 96 (.node 72 (.leaf [4941506824]) (.leaf [6428113000])) (.node 150 (.leaf [6660224200]) (.leaf [5577358600]))) (.node 486 (.node 130 (.leaf [6292160008]) (.leaf [5357676808])) (.node 464 (.leaf [5267041480]) (.leaf [5389356232])))) (.node 553 (.node 265 (.node 161 (.leaf [6642417160]) (.leaf [5470522120])) (.node 287 (.leaf [11197435384]) (.leaf [5515451656]))) (.node 26 (.node 1 (.leaf [6261144328]) (.leaf [6343178344])) (.node 2 (.leaf [6866101864]) (.leaf [8107691896])))))
private def succLeaf253 : Tree := (.node 1127 (.node 282 (.node 107 (.node 61 (.leaf [11525660344]) (.leaf [9678809080])) (.node 29 (.leaf [8144538616]) (.leaf [5151861448]))) (.node 577 (.node 328 (.leaf [6320716552]) (.leaf [6094777096])) (.node 147 (.leaf [6693435496]) (.leaf [4827553480])))) (.node 593 (.node 391 (.node 76 (.leaf [7751449720]) (.leaf [5774682376])) (.node 189 (.leaf [4504329928]) (.leaf [8594082808]))) (.node 225 (.node 119 (.leaf [4944612040]) (.leaf [7585082488])) (.node 1 (.leaf [5430517000]) (.node 162 (.leaf [6176209672]) (.leaf [5921461864]))))))
private def succLeaf254 : Tree := (.node 721 (.node 522 (.node 203 (.node 171 (.leaf [5066926792]) (.leaf [5148092680])) (.node 271 (.leaf [7058207944]) (.leaf [6009842440]))) (.node 21 (.node 5 (.leaf [4147566280]) (.leaf [5057457352])) (.node 20 (.leaf [6116904136]) (.leaf [5938714888])))) (.node 506 (.node 149 (.node 92 (.leaf [5780774152]) (.leaf [7655912296])) (.node 207 (.leaf [4742618824]) (.leaf [7539336712]))) (.node 319 (.node 297 (.leaf [5009926408]) (.leaf [6371006056])) (.node 23 (.leaf [4306425544]) (.leaf [7200427528])))))
private def succLeaf255 : Tree := (.node 1032 (.node 394 (.node 217 (.node 164 (.leaf [6963928264]) (.leaf [6254430472])) (.node 42 (.leaf [4899392200]) (.leaf [5825620744]))) (.node 574 (.node 372 (.leaf [9178805224]) (.leaf [10076792824])) (.node 20 (.leaf [7590355048]) (.leaf [5853780232])))) (.node 800 (.node 459 (.node 428 (.leaf [5840571592]) (.leaf [7251445864])) (.node 224 (.leaf [5052995272]) (.leaf [12693413368]))) (.node 118 (.node 116 (.leaf [8149433464]) (.leaf [6204037384])) (.node 337 (.leaf [7322576392]) (.node 83 (.leaf [4710915784]) (.leaf [7331355496]))))))
private def succT : Tree := (.node 131503 (.node 59340 (.node 28424 (.node 14255 (.node 7090 (.node 4618 (.node 2831 succLeaf128 succLeaf129) (.node 1293 succLeaf130 succLeaf131)) (.node 3761 (.node 1731 succLeaf132 succLeaf133) (.node 1532 succLeaf134 succLeaf135))) (.node 7025 (.node 3649 (.node 1423 succLeaf136 succLeaf137) (.node 1360 succLeaf138 succLeaf139)) (.node 4357 (.node 1893 succLeaf140 succLeaf141) (.node 995 succLeaf142 succLeaf143)))) (.node 13327 (.node 7229 (.node 2936 (.node 1382 succLeaf144 succLeaf145) (.node 1527 succLeaf146 succLeaf147)) (.node 3248 (.node 2074 succLeaf148 succLeaf149) (.node 1323 succLeaf150 succLeaf151))) (.node 9083 (.node 4846 (.node 3480 succLeaf152 succLeaf153) (.node 1877 succLeaf154 succLeaf155)) (.node 4381 (.node 1966 succLeaf156 succLeaf157) (.node 2541 succLeaf158 succLeaf159))))) (.node 39149 (.node 19475 (.node 9330 (.node 3577 (.node 1353 succLeaf160 succLeaf161) (.node 3165 succLeaf162 succLeaf163)) (.node 4373 (.node 2263 succLeaf164 succLeaf165) (.node 3611 succLeaf166 succLeaf167))) (.node 9771 (.node 3811 (.node 1843 succLeaf168 succLeaf169) (.node 2504 succLeaf170 succLeaf171)) (.node 4392 (.node 2072 succLeaf172 succLeaf173) (.node 3165 succLeaf174 succLeaf175)))) (.node 15671 (.node 7889 (.node 3888 (.node 1785 succLeaf176 succLeaf177) (.node 2138 succLeaf178 succLeaf179)) (.node 3521 (.node 1631 succLeaf180 succLeaf181) (.node 2113 succLeaf182 succLeaf183))) (.node 8819 (.node 5039 (.node 2761 succLeaf184 succLeaf185) (.node 2050 succLeaf186 succLeaf187)) (.node 4260 (.node 1895 succLeaf188 succLeaf189) (.node 1774 succLeaf190 succLeaf191)))))) (.node 61075 (.node 32698 (.node 17039 (.node 8734 (.node 4144 (.node 2122 succLeaf192 succLeaf193) (.node 2319 succLeaf194 succLeaf195)) (.node 4273 (.node 1784 succLeaf196 succLeaf197) (.node 1841 succLeaf198 succLeaf199))) (.node 7815 (.node 3760 (.node 1799 succLeaf200 succLeaf201) (.node 2384 succLeaf202 succLeaf203)) (.node 3243 (.node 1434 succLeaf204 succLeaf205) (.node 1861 succLeaf206 succLeaf207)))) (.node 13657 (.node 7926 (.node 3817 (.node 2208 succLeaf208 succLeaf209) (.node 2047 succLeaf210 succLeaf211)) (.node 2736 (.node 1423 succLeaf212 succLeaf213) (.node 1463 succLeaf214 succLeaf215))) (.node 6956 (.node 2887 (.node 1896 succLeaf216 succLeaf217) (.node 1888 succLeaf218 succLeaf219)) (.node 3735 (.node 1531 succLeaf220 succLeaf221) (.node 1923 succLeaf222 succLeaf223))))) (.node 31456 (.node 14057 (.node 5987 (.node 2983 (.node 1632 succLeaf224 succLeaf225) (.node 1595 succLeaf226 succLeaf227)) (.node 3403 (.node 1860 succLeaf228 succLeaf229) (.node 2085 succLeaf230 succLeaf231))) (.node 8324 (.node 3603 (.node 1671 succLeaf232 succLeaf233) (.node 1952 succLeaf234 succLeaf235)) (.node 4369 (.node 2459 succLeaf236 succLeaf237) (.node 2562 succLeaf238 succLeaf239)))) (.node 20867 (.node 10600 (.node 5196 (.node 2312 succLeaf240 succLeaf241) (.node 3184 succLeaf242 succLeaf243)) (.node 5627 (.node 2626 succLeaf244 succLeaf245) (.node 2106 succLeaf246 succLeaf247))) (.node 8837 (.node 4704 (.node 2585 succLeaf248 succLeaf249) (.node 2066 succLeaf250 succLeaf251)) (.node 4405 (.node 2221 succLeaf252 succLeaf253) (.node 1623 succLeaf254 succLeaf255)))))))

/- Once the middle offsets are fixed, verify the actual 54-bit keys and all
possible neighboring offsets inside the four-key bound. -/
private def fromBC (b c : Nat) : Bool :=
  let y := K b c
  around predT (y/B+B-q b) fun a =>
    let x := K a b
    if x < y ∧ y < x+T4 then
      around succT (y/B+B-p c) fun d =>
        let z := K c d
        if y < z ∧ z < x+T4 then
          decide (x+T3 ≤ z) && decide (B*(z-y)+a ≠ 387420489*(y-x)+b) && around succT (z/B+B-p d) (fun e =>
            let w := K d e
            decide (w ≤ z ∨ x+T4 ≤ w))
        else true
    else true

/- The sparse bit masks record occupied 64-wide buckets. mA and mD include
all eight carry possibilities and repeat across the cyclic boundary. -/
private abbrev N64 : Nat := 2097152
private def mHA : Nat := (k2bitmap% 1313 "0g4oW1-1s3zRZx1uFlMyf2rv2tw1hCYTtm1fIw9n2bAoz1fCya1rKm1sm1XVmDYSWd1o1yv1xCh8wOZHnJpj1sLuRc1k2-CvY3lt2uRhl3cRv3kAkMgI-1oW1OwUeBfDoFta1na1gc3kGyX3Wp1Y7ZJp2jY3y9-r1uc1zHVmX1-1oFW+1Zd1YQo2p5JkUc5ih2pNiCkIXKkBX2nHYHcQzJgIXn1vVnp2h1wTj7tl1eJmMyf2Yr1-PYX1jt1hj5hX2eW1pl3jRxj26YHkOW3iz2d7-1s1-W1-1yUWScLyp1hDv7sVng1oY1t2uZ1eEwX1gk1lGcZ1bCpVg8b1Zn1k7Zf2Zd1ng1g7XCmW3lPog1e3qm3+6hCjc1kY3ng1nNac1vVYTr6bn1o5df1X9d8i4WFn3m4qa1WFoY2g3uF-1Xo2uq1fIwZ1nw1mGhl1m2ZTg8i7az1zc2g3vs1qa1k7iQbn1cl2u-1kFYKeLwKYf3+PXa2xZ1bu1eg1wNgr1h8yAhDlX1z1e1dE-6wNvW1wOW9rZ1-Eqa1wh4fh1ol1vq1-h2cc1-AcGyn1pX1-g2Yr1bIjh1nIth1X9uCek1eExJqa1n5nk1re1qUsa1hn2k7ft1g8cd1gTib1vW1u3h3w4ov1cLu8m3z9jY1t3hl2Xc1rIdMmi1qTeIl1jl2tRd1rq3e1oq4eg2X3-Rr9Ok7dm1mf3nW1zl2o5e7Za1c3gf1yy1jg1uDvY6fDoW1wAk7dw2c5eo1hPZj1+x1zEaOY5uPXKm4lJef2hBbDdCdj2iAqu1hP-8fBwKdE+Y1oSu9h2yk2og1+1uPhSjh1ed2bDly29qBsl1tx1mUkBqa1dO-1nc3-J+r15-PfHii3nDgPt3-h1k7ns2l7yLqAgDdf1yh1bd2+1X7g5eJm9hX2mMhPqa1zB-6ng1uc3u1kRUlc1oA-1wy3wVxKtf1aLsVng1yNaUXJgc1u9k1k7a9ed1n5eo1k7eLk2m4qa1WFbDoW1ji3b8o8pEc5Xo1wZ1vW14lv2hCeJzY1uJbMga2bEq1qn4i5mDdRxa1aFm3bu1d8jRd8rDuEew2W4no2WGsD-1kCvY1bIwf1fc2zX1cFkA+6nOZCs5u1tKyf2k5a4l7cSWFqa1-Nso3hf3hLa3b4vAn3d6dGbZ3om4q1u3sf1nf3W7c1k2WQa4WDiMe1Wj1vW1lGhHs9k7nI-Cdm1kOl6VmX1-1rq3xKn6yb1+c1pj2dEW8eGoNmOsSqHtt3g8xy2je1k7gDgLbW1qy1eZ2iOWKgFwf1te2zm1c8kSvc1-k1vW1tSue1zc1gAnSr2Y1vd1e7eHkRem1-u2-1tJbn2-X1p2qF-TjW2Xv6ZTZt1Zi1xm1gPi1wKtLkn1eA-1hIxZ1gD+SdKW2o3sx1yAWZ2b4Wf2j8uc1lX2fEu1pc2u9gDWDqY3gR9bY1mAWFr8dn2dX7qPqz1pe1+b7l7lW1iGr8xc1nY1wNsx1-1Z2ts2rz1o2pJ+Due1ZKY2jw3Wa1uFtY2fw1qAcLrc1+Hw9c1ZGa4p2bPZ+1fX1WKgZ13X8nY1et2bCjCpIvLrVpEXUX6qa1oz1hW3fY1rg3pBce1lJm4Yq1vb2n5nk1sa1bj1Wq1lt1kKsZ1qZ1qa1zKva1v3xJWB-1mo2-CcL-8uZ1-x1aj1uTdClSw3g3a7kb1pY1pEXa1qa1iX2zGzKYi1yf3h1qp3e1-4WNsw4v9y8f1zs3qd1ZX1l1wSc1oW1nOZCgd1c8WLuPg7XArZ1m2iIqa16hMh8t3d2ys4hPjDrRfFyX1zw1rJcGo5i4xEog1sRcs1wg2dB+Fz3gZ2eLWr2wW2W7YKr2bKjM-1fY1YAbv1ve2Y28f5vk1q2Zu2ur2XJoNmOK-4jC-Psl2o9lFhHv6k7va1WTmp1W1Y9wk1hVct1YQel3n5eJb8px1jBbr3uj3iFwCyIng1c8w45tAkBx3-Qz6-6mOkRik1p3-1kHk2Yx1uw1vd1gDf1rMpPqFxQWHqJwZ2uQZNa4jHdJhn1mLbs1q7lAWFYy2aUlY5pOrw3kX1c3Xh1l7sMXJ-Sq1kZ1dm1cn1bIte1-p1wi1xEfJen1t3pRrM-Tp2mX1vr6q4xZ2ks2b4Xn1+a1yIq2aPxd1LfDh8o6h+1nb1uRl4uHYx1oW1iZ1e1nOmI-1YUnEp2Yt1aSdFz3d3uOhp1xt5aUm2W2a6ay1rHwX1e7k2ZHd9zn1iZ1e1jr1x3b7oVcp2pn1Yp1Yc1aRcGl9eIa3dMXm1aNcCbj1sr1sFpRmTLrCsp1cNyIa7rr2oGoz1X9lOgEnm1lHqa1k8l4aKea1yS9hVk7nTdo1XVau1g8zCoAZY3t2oEnl1tLkr1XSnGpY1XJWLsu2pu1X9l4-IxAl9t4nDgPnY1cOfz1Y1wi2zw1jf1k7ml1XTm5n6m8xUhw1ao1zKif2al1XHtp2+1d3xNj8wj3d6ZTec2YY2bI-l1cIcX3nv1j7wEgCwz1dy1v6h4zJtn1cAj1X6wb2Yt4oAfb1so1ZGgBXJij1dY2rZ1qa1yKmDvp1Z8ZGz6pQbBug1yv1-1zw1ls3kA-1n6ak3ti1mx1k5cY1ki2Z7qZ1+6o8ua1+f1YJue1va1ft2bX1YHoJl2sl3am1j-1c1nW1-1lDcL-1yw1gDXK3hHqZ1v7ZDqa1qEec1jCJrVs3oAzh2cEmLfJ-q1zKhTk7Yu5cg1nX1fh1ty4vt1pTy1iX2k9wTZ5yb1xk1Y3oJYHWY1nS-1oW1yAuPn3-h1bC-Tp2Yr1-1ih1ra1le1a7kPtn1tl1z6dBmz1zCa8r4x-1qLlLvPiCuUXAk5n1e7iTyc3c5xr3x2rZ1af2ZVX2n3dJog1e5oY1be1hY3n5qj1v3rz1dCy8gj1gDqi1y6W7oGrx1iZ1e1dOSvQbn1dKk7is1sj1oJlP5Yd2xl1-QjCqIOwt2WDuEfT-W1w6gk1sp1bJvi3r4wQb5x1qa1w2+s1zBl3lm1hi1q5sz6d5iF-5YKqOcEkv4vm1zAdEhu1wd1ng2uOuRxd1fMan1sIo5X9YOuRcOpPW1aEuPow1p7qc1YUdCy6tSv-1f8hMo4KdUXK-UwCsPqn4l4Z8t7rZ1a7zq2kAjJi-3jq1fY2Yk3fRje2mHrTdQwW4e5vFXs1d8s5vc1oW2nCb4hFnEp2my2z5Sfl2zBrCyi1-Twl1p8tO-c1b8nOwq2ce1uLZ4t-1+b2a1oJpa4sa2WLvq2u1l7qCp9pg1tLvZ1lH5n3Xd1mw3me1c8a7n5Yc1cCoJoBn4+4eIg6a7zBY3lVn6Wm2nX1fh1yBtFeIxZ1o3xr4Hr2nb1Xb1eVl4rZ1xc1q2Y1qBal1DqW1jZ1RdVfT-h1bCZ+1Xx1WX1mDr1bQrCpP-6mZ1v6bq2mZ2qW1Xe1gDoW1kX1c3nd1Ye2s8gBqFWFqa1vu2zx1iL+h2lC+g2xx1gFkPt1kGXd2cJmMbIn6u+3tRD+1d3eW1YMbOn1qa1dOzDhw1o4hCha1jRqp1rZ1-G-Fq7tVki3rm1rj1rDi5s8jJxg1jf3n7q9k1k7sf2gW1hIkFqa1x2rJdc1c8to1-1hi1l8wu1fJWr1uK4fX2cOmX1bBW6XVsn1Yu3W3qCzTd8Xl2qW3qo1qa1yk2bs2uRZ8r7iGnW1qa1qv2p2-1z8bi1oZ1w7g4k7nOp-1XQrPZq4-3b4-1w6UqZ1fY2jh1WDta1qY1rUJct2qs3pZ1pc1pe1pDp1kZ1hSb5a3xW1+i1lb2qj2d1WRhAZNdCxTbRzTo2YPlBoGhj1sn1yb1X+1mOl7nQox2a8bY1b2hNzv2uNlLtQdi6fa1iFna2yv2W3oJa5u4g6i4qr1nHd4oOrIdQvj2f8wJxSmc1u2ic2p3qHzBvPbUxX2XCnd1hIfHqo3XIrl5XOx7YNYd1jEsAr1mQr2X1wr1mAu9bp1-1gSX6xTqPpNVoVnVa4aRm9dw2bPpHzg1Syk2dh1vGjZ1i+2Xp1v8n1wJh8af2gMf1x3WRoMwFnW5tPws2Siz1sr2jf1ep1lCf3gCbArs1dJ-y1cEoW1qa1XX1jCbY2ZHnIfn1wg1W1aEx5g2t3oQrs1vb1yk2tc2ci1pX1ga1fv4lOvs2fX1+SxMoBbOqa1hIzDpl3jRuTWDkM-w1x7oRrx1n7-9gCod2it1cNfh1X4ng1l7sq1aRpW3cZ1bCf3vVx4yUwQiMe1jd1vl1qa2cVef2u6j5Wd1vX2yBj8vKpC+6f2lm1oJyk2UpHWOd8Xm2c2W9to1tX1wq1hCcGW7ps1cl1qu1db1qW1fh1j5oi1XZ2aCk7-Z1+3f3n9-EaCma2xc1s3yRh8gl1iAqa1nBhY5h2c3nb1lg1qa1b9bKlMen1uKqa1YLfn1bn1aDh6aJpe1Zf2bm1k7X8q3p2jd1uRmIth1sZ2BfEgt1tZ1vw1g5jd1YEvJXa2t9xMOwUh8pMz1-h1ib1iF-p1x7my1-Sdj1k5nw1n4oa2vQd9cX1qFpg2y8qZ1gd1ln1mp1qVa+1rVl6vUWi1ZIr9Y9s6tK+JhZ2aX1pc1zx3dPn8-DLXOXQth4bi1t7h3fW1xl1rp1fNKiDvEsKvLaw1lp1yDyn1xp2pOhd2pEwSa2v5jQdAtHnw3mi1vNuIcY1w4h6m6w9pPfd1yTp2yO5if2tDo1sm1qSWY1g3wg1iMeEzCjj2a8hj1xj1XX1hPij1k3nSjf1av3-u2kZ5iQ-1f8hTXd2l4cEdSni2+9dt1gW1Y5kTjt1pDYm1pPay1rHrm1+Cc8zn1qa1xFa9vW1v6ei1ZRrf2+1-q1lr1nDgPt3Zm1t5ez1aCfFkZ1au1hDt9dJgSwi1gC+7wKdErGkMwNhAC-1yi1+HYGng1ng1mDa4fd1nUzr1sv1l7OlFk7ul2dh1zl1+u1-a2d1rq1j7ePdW2z6aW1")
private def mC : Nat := (k2bitmap% 1485 "0sKjq2CXTcTWu1+7wg3XBb5go1az2rX1lAfD-e1rDp5s5Zg2qb1pp1gE-Mmd1-4W4e1XCtZ2X8tg1cJhe18nQsTe3el1vk2XJcU+a1Z+1Wo2la1e7mBhFpIGe638td2XQie1h2Wq3Xv2qW1yv2lb1c6xHZVdAZk1q1s9wHk6xDbo1uv2gO-QqW1nv2WHhd1dAmh2y+1t9bY1uNeo2re1ZHsFwP+NYz1fTdAj1a3tHoF-VdSec38gFmNXAoSf-1wi1iV+c1dn1tSWo2fC-k1+IwH8si1Yr1+g1Zg1tY5zEoDht1mIcKW7cY1gKsW1qD-6wSdg4c5fAdy2nb1wDjh3uJye1wOZRZ1b5vx1vGba2Y+2aTcTyQuq1EwZ1uEeOWf1XJhMgVzMwv1va1ZNl+6fp1WHvW1+LkVmBWl1ei2gPq7qZ2kj2ySdX1ig4ls1mB+X1cMzt1NvMiCn+1-Qd1wZ1lr2l8f+6lBe6Xj1n4q1hi1nZ1-9dOc5GaDiFu-1uFts4xKmz1eb3uv1e6WTyy1kf2iEmp1ZTli1WHnw1ls1YOZz1zc3c3Xc3va1a7wA+i4WEpQgMcd1l5Xz1lY1e8wTsx1Z2ju3+W4Om2zVrY2oClBb2Y6mUeEfN-Cmj1Z2p1ub1Zk2t3km3qQoj1wAqg2XAoGpl3sNW8c8Y+2hw2nIWCc8y8EmBWNci2jX4q1rTWRq7va1sIey2t4+2Z8mY2nAag3Yg1gBi5a6W1sb1ek1eKih1kW1cp2f2al1iE7+1Yq1sX3WQwi3ec2W6Y2ar2Y+1+1h8lIfp1rg4ZDWE-k3Eqp1iUuRid1qDY8g7sX4w4do3h2Xx1hCkKdKj3cA1tg1n3nQYMw2mJwAmY1nBea1li1uFwx1s6xSki4qJ-7wHe6u4mY2GmSpTW8bQY-1XDlm1kHle2f7Yw5Kwt1pLZInGnLub2gZ1sGm5p6-e1Yf4m2-7u2l1WEzb1i5a6zc2YTjGjx3W4cz1bPft2qQBWCmN-8oBl5-1Hli3ek1cO+PqQfc1tCYSc8XFvSWUat1WCWTWNBtz1Wf1uBnv1zRq-1yDw6n2l5gRp6qDeCl2Lj7c3uSYi2fe1Rh8jFbW2jd1si1bx1vOw3mSg4fPbY1Bl2+i2W6aX1sBgHcQjOt2yr3u2+X1wOmNu3+B3e6bMpn1d5SY8hi1uX1r7ak2cAuUfFul2dJWCmNgBW3sBm2uOkTsY2Eqp1iUtX18-EmHXb1-QXPdW2+AYk2za1m2lc2kKy1uLYI+W2ii1k5rDhd1eCv2W4XX2c-1WX1jCvFxAiu1vSGg2cl2KmY2WTc7mY1sc1as1li3u5WCWTWNt9+RW4wg3e6a4ku1cBvFqLyDd7uX1hMdl2m1+c1fp1uN-1u2so2xy1zb2Y6vBjp2o58X3rLwi1g3-9W6tW1v7jBpe1tDWg1yy2zSjUpX1dq1gY1t5rLcP+ByQ3jSAW4k7Wq1Bw6ZCuAhk2lW1bl1vW1ch1jGak1qp1tTLfBmSuKy1vVf1Y8yg3l1uI-7u5WCW7WMWN+s1sGqPjX1v5xHvF+W1oTCh4-4wNl1dAz3lH+m1ll1rJWTwZ2uNeJ+BZk2j3GYZ1iGu3XNjHCwQzLWTfKYL+BZRdAmUW6kMb6zBWq1uOXg3W452yc1q3wPcc1zY2hPY4o-1aIm3Wv2j1pj1s1a9l3-UuFWf2WZ3g1+g1vAtg1+s1aK-Djn2mCeCx97Wb1uIYs1m4ySwe1w8mH-Vlj1o4Zi2h2XPd5pl1cBee1-B+AZTWUvd1in1GpIpKjh1ap4ic2en1v5c5m4nRzw1Zn1xY2qZ2W4fDHyGdW5CXb1mHqk2Zn1bMx6-Z1sOkPra1jHpW2nX1Z+193-8ke2pGbOoIwa1-MuQlTe3Iyq2Z3up2vTcb1OLfBmn2ZNpW1t1z1wa1qMBd4uEmPWq1WUXJb2+q1gW1w1wVSgVOrk2z3qX1ySY4Y-1o4fD-Z1h5ZCuAwEXn1eCtk1+Stm1l6wY1wW1zLz3Zk2Dsf2gh2dn2tPmAmIat1wBWNZ4tSWo2vr2j8w1vr1rDyGsDek2eOuQfHzs1kY1qEpd1nY1q9rDj3lu1Wy13kUcKWx1j2nGYIXi1fX1mm1sJfb1bd1iX1qn1lt1pIf2n8-W1jHwY1ms1nFit1jb1kIe1eCrDf7eh1hVXIpb3i8mf1jHqb1WY1pu2qMz3w-1fm2vu1sBfp1no1mm1pFpUX3vm1cCcSGh6z3Zk2vU+g1kF4CZ+1nq2l5qw1p5cNw5Wy1uGoY2pn1x6EmPYPad2qZ2wHlBwu2sLtHyEaQmf1wPiPhGts1qf1gZ3ap1cSgZ1qX1+W1aQ3jf1kj2uHht2tHoFmk1pFyHj8Yi1oTGdi1iX1ZCnb1zZ3wAWW3np1nA+Jk5wDiw1jJeh1LwAgBpQZq1cJac4lo2l2c1Bu-1xRaMwe2cd1mk1cx2a14lDp4si3pGr3wc1XFeAvSkQkY1Wp1tQCbAwSYSvFjVjW1n-3io1mm1pFy7lb1Yb1ie1uAkIg5g1pl1wv1hLnc1li1Y2mj2qb1lQn7e3pEmk1gIjOfr3m5t4c5Yc1cc1lShAfNzZ3yi1iQx6uH7+1Y6WX1g1s2cr1oArBnf1iw1iTtW1jh1mc4Gc3Xk1-9yMaAWd1mIeAaj1EmPy5WW2wQfp1aMia1mz17gCpv3so2k3-4s+2pk2rp1Y+1f2tQvg1e1u+3eKlMmk1vq2bOBnf1c9m5n7zp1yc2+Hde3YJrVtIh4uHsh1uZ2uBqDtc1vA-Cma1jTpMls3Zb1zFrUhKfH-HXGxn1wr1WBau1cL+j1x1tc1gFdM-KfDdm1kHgLve1eCur2ie1h2cb1kQrr1eInDpQp2vQbc1Yp1Z8pGwi1e1ro1y7da2cBY9xDhNle2mP1Y6mCwLs2vQ-a1+i2WCmSmNtW1n7wo2ob2-7tb2vb2-UnDdAma1uGfM-CsScW1+Iyu3eSBlAoFkIoe3i2hY2yf1z6WHMnn1tKW6Y2aEYIui2ce1h8l2eCvg1-g1+g1hY2uBqDvFo9eIuZ2u1m1vDdw4Wn1pl1Zr2Yh1eFv5tW1WW2m9XS-Z4Xk18tY5sa1he1l+1mi1z4im1lW1fDzX2x9jg1Wr1jn1j8wK+3X6ek1WY3ie1h2cJwW3XPWC-j1X6ZY1b6rIcSaAmv1zb1hi1YZ2+2uBkf1oa3kMxSpo3jv1eSiQfFwg3Ti2-Y4hMzc2X1vF+Z28Xp1ut4-a1+u2Wq1gJcAGYZ1oy1cFvx1tDW6me3ek1X7-b2WLePsHcr2jJj3mSg4WCkl1Bd4ee1k8mQaq4-DXPWE++3c8u3eDeFst1Y8o4uUv6xY2t9zv1eSWs1EmCtRp2cUgOch1Y8ItX1xz1as1uN+t2Yl1ZFuAzz3iVXW1au1ey1u+1vJcq3cs3pG7mg1sImm5p4nIcKc+2w1gc1mZ1mHqk2+3gZ2Aet3XAdCc5pY1WUq-2h5aCww1a6W+1+Mep1yf1Ucr2vd1jDo5Xv2zTh+1r1pSgY1d5-9mw1wk3rp3YSdNu3d5X8vW1+LfOzTwc5n5di1fPjt2GZe1q8pm2gJlX5hTxj1q-1pi1sf2jJj3ab1s7sa1gFgIsBcLqTih1qf2yu1WW2GaDiFuOwUc8u3eAed2GwEie1zKX2mH+5eLyd2iKYAcKj8jNsHzBhFeVXW1tW14EWf2oh2y-1u3eDee2u6nh1W8n6W4-o1a6Zp2mb2cX1w+2vh3jTZO7+1Bmz1mAdY1su1mCqw1i5qe2sc2cc1ZJtb2+1bZ1t5cb1XCfOkW2EGeAun1mOqY1mw1l+1mKpa1kRmUs9zNk-2zFYX1cl2uAc6+MyLce2yu1-Qz3mDqJmHmBlu1at1jb1cEW8jv1Z4kCed2pX1er1-6XW1u3z3mDWW2Jbe1lt1p33xDod1m2fPda1mAyW4jW1aUWf2vJa7si2fr3li1kg3ar4lJj9qX1sBmK+c1ii1qX1uCZReQvd1W3ig1GYd1n1ze1a3l5m2Xu13i5b8iFCoj1b3DW4Y2qZ2gBmEqk2YIX3h2aKep1eMjInBhm1r3Bm1eAxW1zGzd1wAiSyOrDhPu3eAud2m3s9tMjm46+a1W4yg2di1-6Wf1uBfv1rNZW21po1jW3cKcb4x6oRt5ih3pSdAfPns2tV-Bf2jj1hDe9d6g4a7wEeHcd1sY2Es2fDda1m2c1mTwUk3ys2pX1yl1W4jf1pMnS+3WJec2yMYX1YTW4m1eAeRa7uAq4cv1aX1StEjY2a3rY1t9qJ3vS4lFqX1vm1ie1GeA-5yj1qq2kBx32oFZX1qDbF7CzJYJoj1cg1wL3s6pOhl1tW1mNvw2Wq1t7kj2pGdh2mZ1wL-p1mH7uQeEuw1e9-LXp1XMW4bw1wEg1ie5a3m6l7bQhGW4tc13z3WRWb1wY1XAxVmTuOig1od1nc1z3mk2-Opc1o3W4Y6wj1cI+AlNh2+OYr1mAHee1rBcLj-1ag1yf2aBCeY1b2o2uFmh2sr1ZW2eMtBcc3Bli1xDk58lW1cJyc2sBfHZ4zTeq2zUlDp4XFl2gQ7ry1eOxr1eA8lSW4nRXTCZ+1qFio2dW1mAzLy1jDg5W4fDnApFiV-1kr2uEuNgg1gCir2qb1cx2gQyAa6aGBaQfn1YW3c6o4iIyLnr1tg1si1tEpu1w9s1eY1cVli1sEZCx6z3WW3o4eMbZ1f9mNe3Y6gY1s2p3kDig1h48uZ2r9p5sv1JdAZKt1cCnb1W4tg1fc1rGY9YB-D-3em1yMmNjH7mQeA8fDtk1sm2JdAwLci2sUwZ1Wa1v6to1mX2Zp1+W1ZFza3-t4wFa3YIXy1t3Wr1eEso1Z1eO")
private def mA : Nat := (k2bitmap% 1313 "01111111Z41111111hW11111111u11111111l31111111sR1111111yw11111111nF1111111eM1111111rf21111111kv21111111mw11111111aC1111111xS1111111mm11111111YI1111111p91111111g21111111+91111111hz11111111YC1111111ra11111111kK1111111f11111111lm11111111wU1111111fD1111111xR1111111vc11111111h11111111rv11111111qC1111111a81111111pO1111111yG1111111gJ1111111ij11111111lL1111111nR1111111V1111111d21111111uC1111111oY31111111et21111111nR1111111al31111111-Q1111111o31111111dA1111111dM1111111ZI1111111u11111111hW11111111H1111111pU1111111XB1111111YD1111111hF1111111ma11111111ga11111111Zc31111111dG1111111rX31111111vo11111111x61111111yI1111111i21111111cY31111111r91111111ur11111111nc11111111sH1111111O1111111fX11111111u11111111hF1111111vz11111111yc11111111xP1111111h21111111i51111111C1111111dU1111111-41111111bh21111111iN1111111bC1111111dI1111111wJ1111111dB1111111w11111111gH1111111xG1111111-P1111111sJ1111111ZI1111111wm11111111oV1111111gp21111111a11111111pT1111111c71111111ml11111111XJ1111111fM1111111rf21111111xq11111111uP1111111xW11111111ct11111111aj51111111aX21111111XW11111111il31111111cR1111111qj21111111111111xG1111111dO1111111v21111111bz21111111W71111111u11111111l11111111uW11111111u11111111rU1111111vR1111111-K1111111rp11111111aD1111111o71111111lV1111111gg11111111hY11111111m21111111nZ11111111XE1111111pX11111111Zk11111111eG1111111-Y11111111+B1111111iV1111111Z81111111U1111111ym11111111d71111111ye21111111yc11111111gg11111111Z71111111wB1111111fW31111111eP1111111hg11111111X31111111jm31111111t61111111aC1111111cc11111111dY31111111gg11111111gN1111111zb11111111oV1111111xS1111111k61111111+m11111111h51111111Wf11111111w81111111W81111111b41111111vE1111111g31111111f41111111ja11111111vE1111111hY21111111Z31111111nF1111111u11111111wn21111111nq11111111YI1111111pZ11111111gw11111111fG1111111al11111111f21111111yS1111111Z81111111b71111111zy11111111sc21111111Z31111111os11111111ja11111111d71111111bQ1111111+m11111111-k21111111n-11111111dF1111111xJ1111111XL1111111pK1111111xe31111111tP1111111wZ21111111qZ11111111+t11111111Xg11111111pN1111111Zr11111111a81111111rA1111111aD1111111eX11111111s11111111X11111111WE1111111u61111111pN1111111oW11111111pO1111111v81111111kZ11111111uE1111111ja11111111ph41111111Yh11111111hl11111111oq11111111uh21111111-b11111111uA1111111-F1111111rn11111111iX11111111ug21111111xq11111111+H1111111ch11111111gI1111111mh11111111w81111111nC1111111Xk11111111XE1111111qJ1111111ja11111111g51111111gk11111111ke11111111jU1111111la11111111an21111111d71111111Yt11111111Z81111111-c11111111ZT1111111bb11111111oW11111111n31111111a31111111p41111111hv11111111-K1111111n81111111f31111111s91111111cY11111111m31111111al21111111wb11111111kI1111111WM1111111fi11111111jT1111111XI1111111e11111111cl21111111mR1111111W11111111kq31111111X11111111hq41111111Xg21111111w21111111uR1111111k91111111H1111111d71111111Wm11111111ff31111111gW11111111sl21111111h51111111X71111111yZ11111111-21111111Zf11111111ry11111111cg11111111nD1111111oY61111111YD1111111hW11111111pA1111111d71111111Ww21111111-41111111Xo11111111aP1111111yi11111111tx11111111sE1111111zN1111111x41111111nP1111111wJ1111111f41111111eJ1111111Xf21111111aB1111111+C1111111WC1111111Wj21111111bA1111111ju11111111aP1111111u81111111YB1111111pK1111111WE1111111tY11111111hS1111111n91111111a21111111rk21111111hg11111111t11111111nP1111111aS1111111ch11111111Xd21111111+C1111111ey2111111121111111jB1111111ll11111111mx11111111fU1111111dB1111111ja11111111WO1111111u11111111gc31111111uJ1111111tr1111111111111uP1111111YH1111111bi31111111gD1111111ZP1111111m31111111uh11111111d71111111gs21111111e71111111rL1111111jA1111111ZD1111111Wf11111111rh11111111+c21111111t11111111w61111111Z51111111XJ1111111f91111111aX21111111fM1111111aP1111111ja11111111sB1111111u61111111gg11111111nc31111111n11111111dR1111111N1111111ec11111111hA1111111u11111111py31111111pV1111111qK1111111mf11111111zK1111111lV1111111gg11111111rN1111111zT1111111wI1111111Zc11111111n91111111d11111111d71111111z81111111Xd11111111g51111111Xo11111111d71111111XL1111111d21111111f41111111ja11111111vE1111111+C1111111hW11111111ci31111111+71111111h81111111iE1111111-41111111wn11111111pZ11111111oW111111111111ev21111111aC1111111XJ1111111sY11111111nJ1111111+L1111111Za21111111+D1111111j11111111jn41111111b51111111fD1111111WR1111111qa11111111zE1111111f31111111+t11111111W81111111cR1111111W81111111kD1111111nE1111111Xw21111111v31111111go21111111vF1111111lD1111111u11111111dC1111111oY11111111+H1111111pf11111111Yc21111111sX11111111-E1111111dA1111111t61111111gO1111111yB1111111l51111111n11111111mK1111111rf21111111d51111111z31111111e71111111-R1111111vE1111111ja11111111uN1111111lo31111111af31111111aL1111111z21111111+31111111oA1111111g31111111W61111111WG1111111+Y31111111hm41111111j11111111n31111111lf11111111gf31111111v61111111V1111111d21111111vP1111111z31111111vC1111111bM1111111X11111111vi11111111oW11111111eG1111111aH1111111l91111111d71111111gI1111111uC1111111Wm11111111dO1111111e61111111O1111111fX11111111u11111111kq31111111qK1111111g61111111rb11111111tc11111111ij21111111WE1111111v71111111XG1111111hN1111111fO1111111lS1111111jH1111111mt31111111Z81111111qy21111111ce11111111d71111111ZD1111111ZL1111111+V1111111jy11111111XZ21111111bO1111111vJ1111111ZF1111111pf11111111me21111111sm11111111-71111111dS1111111oc11111111uk11111111oW11111111mS1111111ne11111111sc11111111ZA1111111gS1111111k21111111R1111111od11111111X71111111XH1111111dR1111111Xm11111111uu21111111u11111111mJ1111111+m21111111uX11111111i21111111jF1111111uT1111111cW21111111wu61111111yS1111111ys11111111yh11111111qm11111111ZP1111111b11111111pK1111111mL1111111dn11111111XA1111111u11111111aI1111111qZ11111111ZD1111111tS1111111WK1111111v11111111h31111111lx11111111rA1111111vY21111111+31111111ve21111111c81111111nc11111111eX21111111YE1111111n11111111ic21111111n91111111ZD1111111vC1111111jY31111111ZR111111121111111+X11111111fA1111111vE1111111k81111111Wn21111111WX71111111jP1111111jz11111111ie11111111tb71111111e71111111eW11111111bG1111111k81111111qc11111111gY11111111pN1111111lx11111111u11111111y11111111ms21111111kz11111111h21111111iJ1111111tD1111111ne11111111yJ1111111x11111111cw31111111vZ11111111nF1111111mY21111111Yw11111111jA1111111-K1111111kc11111111tH1111111p91111111V1111111yF1111111z31111111i21111111+O1111111yz11111111YX11111111vJ1111111ZZ11111111111w71111111gY11111111Xt21111111+B1111111cC1111111iI1111111oL1111111kV1111111iE1111111wT1111111w51111111ja11111111hz11111111aW31111111YY11111111kg31111111iB1111111-d11111111eJ1111111f41111111xp11111111ob21111111g51111111gk11111111la11111111+i11111111vp11111111et11111111dK1111111lZ11111111jZ11111111ja11111111sK1111111oa11111111o31111111qJ1111111vA1111111u11111111fo21111111uC1111111-K1111111u81111111nZ11111111ux11111111zi11111111nT1111111WC1111111eS1111111p31111111Z31111111z61111111db11111111iY11111111iE1111111wZ11111111ja11111111bX21111111sG1111111sK1111111xh11111111rf31111111a11111111jp31111111X11111111u41111111vM1111111lw41111111o91111111r81111111Y11111111ss31111111jd11111111yW11111111e11111111pS1111111V1111111hW11111111gO1111111yB1111111Zd11111111-71111111vK1111111nP1111111Z71111111w91111111kZ11111111f21111111bI1111111ja11111111111111aM1111111a81111111m31111111W21111111rs41111111aP1111111cD1111111kR1111111YF1111111rX11111111sw11111111kJ1111111-F1111111h51111111b41111111qE1111111hg11111111lR1111111-r11111111pg21111111WB1111111tF1111111s31111111ZZ21111111XL1111111vq21111111pW21111111v61111111xJ1111111k21111111+J1111111cM1111111u11111111YY11111111x91111111+u11111111oe21111111x1111111111111111Y51111111ok11111111j21111111yt21111111nr21111111wI1111111hN1111111fO1111111D1111111u41111111cC1111111uP1111111ll21111111h91111111eF1111111aH1111111o61111111d71111111oa11111111vS1111111fp11111111P1111111x81111111pk11111111aV1111111-s11111111xP1111111Xl31111111g51111111XJ1111111+71111111ix11111111cB1111111+q31111111nj31111111bF1111111pC1111111rI1111111gg11111111-71111111p4111111111111mA1111111dB1111111q31111111uQ1111111s61111111u61111111fO1111111dR1111111bk11111111i31111111u11111111dH1111111d21111111xw11111111nw11111111od11111111ZD1111111Y11111111kM1111111iP1111111jF1111111qQ1111111vG1111111jJ1111111pZ21111111nQ1111111yM1111111z31111111cH1111111WJ1111111an11111111fL1111111+r11111111j71111111eA1111111vE1111111xx21111111zT1111111eY51111111iO1111111kw31111111dX11111111-21111111wg11111111e71111111lM1111111wI1111111uS1111111j11111111dZ11111111Wm11111111-m11111111+H1111111me11111111up11111111pi11111111qE1111111YJ1111111Xn11111111m31111111iR1111111kM1111111uT1111111i21111111fX11111111or61111111j41111111qZ21111111ds21111111+31111111wm11111111ta11111111rI1111111j21111111zO1111111qd11111111E1111111YD1111111a81111111h61111111a+11111111gb11111111nR1111111e41111111nH1111111xw11111111hW11111111bZ11111111X11111111gO1111111fI1111111u11111111xT1111111gE1111111i21111111xs11111111zR1111111WF1111111s31111111W31111111nO1111111ap11111111qt51111111zT1111111f21111111v11111111z51111111zx11111111kH1111111pX11111111X71111111d21111111yG1111111W91111111sn11111111bZ11111111X11111111cr11111111q31111111+61111111hV1111111-o21111111in11111111xo11111111xb11111111zQ1111111-F1111111e91111111XI1111111z21111111WM1111111wl11111111zM1111111-B1111111+i11111111lr11111111lF1111111iR1111111fT1111111E1111111kC1111111lp11111111-M1111111rI1111111z61111111kr21111111hG1111111hz11111111w81111111eO1111111ZE1111111gm11111111eH1111111ja11111111d81111111e41111111zJ1111111Xa11111111rS111111121111111aV1111111d71111111gT1111111Wo11111111wU1111111zt11111111Z81111111sC1111111hA1111111yX31111111m21111111hE1111111gl11111111mL1111111dr11111111wR1111111gG1111111iY11111111wI1111111vK1111111lu21111111iu11111111w81111111e41111111uI1111111qA1111111e91111111m41111111gD1111111ZP1111111gY11111111-N1111111Yz11111111R1111111pi21111111sw11111111cf11111111d71111111fl11111111wS1111111f51111111g61111111f81111111qU1111111aw11111111zn11111111sK1111111bf21111111zk11111111wG1111111mp21111111t11111111W31111111qN1111111c81111111pj31111111W61111111yS1111111Xc21111111xX21111111+H1111111ul11111111-H1111111-W31111111gv11111111c71111111pE1111111ZC1111111pz11111111Wy11111111o61111111a41111111sJ1111111mn11111111-91111111c11111111w51111111pb21111111xs41111111hA1111111Yb11111111lo11111111yF1111111ZB1111111wI1111111bj11111111WY21111111kZ11111111ja11111111rK1111111fD1111111op11111111y71111111yF1111111s61111111iQ1111111+A1111111ng11111111rv11111111u11111111sw11111111es31111111dA1111111u11111111g61111111zj31111111mi11111111fx11111111d51111111-X11111111di21111111y61111111jZ11111111t61111111h81111111na11111111tf11111111xI1111111ne11111111oa11111111Yt21111111+W11111111xG1111111hJ1111111e21111111ll31111111zl11111111c-11111111V1111111gW11111111u11111111eD1111111-K1111111u11111111rw11111111ZD1111111wJ1111111111aH1111111jZ11111111o71111111yC1111111ja11111111jE1111111Xc11111111cC1111111C1111111kV1111111l31111111hA1111111sh21111111-D1111111fL1111111YJ1111111uq11111111sK1111111aT1111111d71111111xt51111111-f11111111gX11111111Yh11111111my41111111ot11111111iT1111111r11111111bX21111111d91111111pT1111111y41111111rb11111111qk11111111x21111111hJ1111111xG1111111vX11111111gS1111111u11111111hW11111111rA1111111nP1111111g31111111uh11111111+B1111111uT1111111i21111111xq11111111u11111111bh11111111ka11111111ee11111111z61111111dP1111111mn11111111ml11111111s61111111WB1111111fz11111111sC1111111z71111111k41111111q-11111111jL1111111eL1111111oP1111111bC1111111nU1111111w91111111d51111111g11111111X71111111bT1111111rc31111111-41111111qr31111111q21111111kZ11111111ze21111111yU1111111w11111111g31111111WJ1111111hg11111111X51111111hY11111111+d11111111aY31111111g51111111jj11111111o31111111kz11111111WC1111111r81111111Zj11111111ZD1111111ji11111111r61111111v61111111hG1111111kx11111111bZ11111111X11111111WO1111111L1111111oQ1111111+m11111111WK1111111d71111111bs11111111lj11111111hJ1111111eP111111111111xc21111111ql11111111uQ1111111cC1111111jI1111111H1111111pt21111111vC1111111nE1111111YT1111111uW11111111p61111111Zk11111111lp11111111+I1111111oi31111111k41111111pQ1111111+41111111q11111111ja11111111p21111111ts11111111sB1111111e31111111em11111111ai11111111j51111111lz61111111W51111111bF1111111u51111111xJ1111111jO1111111-D1111111dv41111111om11111111sA1111111WE1111111au11111111pd11111111gg21111111nO1111111nR1111111qd11111111YM1111111zm11111111lI1111111h51111111w81111111xN1111111nR1111111-N1111111iP1111111P1111111zD1111111nP1111111hw11111111i71111111jc11111111xT1111111WC1111111r61111111mS1111111o-11111111Y81111111aM1111111h41111111D1111111WU1111111wJ1111111uU1111111pC1111111lP1111111jn41111111e41111111y71111111m71111111kZ11111111z61111111sq21111111dA1111111cJ1111111b-31111111cq11111111YY21111111xj31111111YR1111111ce21111111fH1111111kT1111111WQ1111111pW41111111X51111111oF1111111wr11111111W81111111l51111111oc11111111hW21111111gC1111111+31111111aF1111111gE1111111i21111111fy21111111s51111111L1111111Yl21111111sB1111111kC1111111ri11111111uT1111111pl11111111i81111111mO1111111uc11111111+71111111gO1111111pq21111111-d11111111nL1111111y31111111m-11111111tb21111111T1111111hJ1111111ia41111111la21111111vK1111111oq21111111n11111111e71111111jC1111111i91111111ig11111111mL1111111oZ11111111eH111111111111g31111111wc11111111fw31111111fe11111111-71111111z61111111g51111111xb11111111-B1111111hJ1111111hB1111111g41111111t41111111XI1111111Z61111111z61111111sB1111111x21111111eV1111111g61111111vl21111111gX11111111Yh11111111rB1111111mF1111111XI1111111qZ11111111h31111111qr41111111A1111111k21111111gb11111111wa11111111XV1111111e41111111kZ11111111qc11111111j21111111R1111111jB1111111zk1111111161111111jW11111111cZ11111111K1111111WV1111111YT1111111uh11111111+B1111111yz11111111ww11111111vW11111111fD1111111k11111111+P1111111kC1111111iP1111111u61111111fZ11111111o61111111+p21111111fZ21111111jW11111111wd11111111ZD1111111hW11111111dX11111111-21111111gd11111111xd21111111l81111111ZB1111111jF1111111vE1111111ja11111111ou21111111sx11111111bL1111111th21111111eC1111111tg21111111qx11111111ZF1111111dP1111111m11111111dG1111111wc21111111-I1111111fM1111111+H1111111g61111111n+31111111mR111111161111111t11111111W31111111XW11111111xL1111111+N1111111g11111111ja11111111WO1111111sD1111111aw11111111h41111111aC1111111aa11111111cR1111111jp11111111kZ11111111uG1111111uF1111111j71111111mV1111111di31111111km11111111kj11111111kD1111111b51111111l81111111cJ1111111qg11111111cf31111111g71111111j91111111d11111111d71111111lf21111111ZW11111111aI1111111dF1111111ja11111111q21111111kJ1111111Wc11111111-71111111mo11111111u11111111ai11111111e81111111pu11111111YJ1111111vq11111111nK11111111111YX21111111-N1111111fX11111111+A1111111v51111111wU1111111ln11111111xt31111111v21111111jC1111111sT1111111W81111111wk21111111jW31111111jo11111111ja11111111rk21111111+r21111111nR1111111y71111111k71111111bG1111111gW11111111ja11111111jv21111111i21111111u11111111s81111111+h11111111hZ11111111p71111111Z41111111d71111111gO1111111i-11111111wP1111111kP1111111yp41111111u31111111+31111111u11111111p61111111N1111111jZ11111111YY21111111ch11111111vC1111111ma11111111jY11111111kU1111111C1111111-s21111111js31111111iZ11111111ic11111111ie11111111iD1111111i11111111dZ11111111aS1111111+41111111z21111111qW11111111ti11111111eb21111111jj21111111W11111111vQ1111111aA1111111yM1111111WC1111111qT1111111+Q1111111sT1111111h21111111xO1111111eB1111111hG1111111aj11111111ln11111111rb11111111wz11111111fO1111111e71111111gQ1111111hx21111111z71111111+X11111111+11111111aN1111111sv21111111nN1111111eL1111111mQ1111111Wi61111111Ya11111111bF1111111ga21111111rv21111111v21111111hJ1111111z41111111n41111111Z61111111b41111111jr11111111gH1111111W41111111hO1111111kI1111111WQ1111111oj21111111Y81111111pJ1111111qS1111111fc11111111n21111111bc21111111i31111111jH1111111sB1111111oP1111111+T1111111qX21111111wB1111111gd11111111aI1111111YH1111111jo31111111wH1111111kl51111111wN1111111q71111111xM1111111xc11111111cE1111111lA1111111k11111111fQ1111111k21111111Q1111111pr11111111fA1111111n91111111+o11111111u11111111ZS1111111w51111111qT1111111jP1111111iN1111111O1111111hV1111111gV1111111z31111111zQ1111111f91111111Ww21111111+O1111111iH1111111sg11111111L1111111rk21111111Wh11111111oG1111111cZ11111111b+21111111wo11111111o81111111g11111111pJ1111111a81111111ze21111111ZM1111111Y11111111q31111111vQ1111111hM1111111pF1111111gW51111111mP1111111ps21111111L1111111bz11111111lr21111111cf11111111Xp11111111eC1111111Y31111111ZC1111111+91111111ks11111111WJ1111111uy11111111-D1111111hW11111111ja11111111wW11111111cC1111111+X21111111yG1111111gI1111111Yn11111111pg11111111P1111111zD1111111q51111111Z21111111m31111111hQ1111111ks11111111ob11111111rk21111111mc21111111-h11111111iX11111111Za11111111Yv41111111eO1111111os21111111YX11111111tS1111111qM1111111hB1111111+N1111111ja11111111aI1111111sD1111111il31111111cR1111111nT1111111vC1111111dM1111111uw11111111q71111111hR1111111kx11111111g71111111u91111111ZC1111111hd21111111bt11111111-M1111111Yh11111111w31111111gg11111111e71111111lq11111111zQ1111111iW31111111-Y11111111+B1111111Y31111111oV1111111q41111111rU1111111pQ1111111bM1111111X11111111cd11111111ol11111111ja21111111-U1111111Xf21111111n61111111c51111111vc11111111oX21111111rB1111111c81111111oK1111111iC1111111t61111111Y21111111em11111111hJ1111111rk21111111N1111111iH1111111vN1111111W81111111wl21111111-11111111v81111111mo11111111mX11111111pq11111111aC1111111-F1111111v61111111is11111111-k11111111ju11111111Wb11111111jW11111111Yh11111111c51111111hi11111111wY21111111zB1111111d71111111uZ11111111t31111111Y31111111g91111111uE1111111zB1111111fa21111111qc11111111l31111111rR1111111a81111111Zl11111111bA1111111ja11111111gB1111111aY51111111a21111111-21111111gb11111111eg11111111ja11111111+81111111+J1111111eM1111111Xn11111111nK1111111ja11111111xK1111111Yn11111111+m11111111zC1111111a61111111zI1111111ie11111111ye21111111+l11111111d71111111w71111111j31111111i21111111cd11111111nR1111111fI1111111mh11111111lZ2111111141111111YE1111111Zt11111111mZ11111111ow11111111Z51111111cd11111111xD1111111oJ1111111wZ21111111m91111111qM1111111H1111111pU1111111a81111111iM1111111s11111111uh11111111bb11111111bF1111111up11111111q71111111fy11111111uS1111111Wj11111111d51111111gw11111111g41111111ha21111111oQ1111111W91111111-W11111111jF1111111ig21111111r81111111jZ11111111Zd11111111en11111111fp11111111jV1111111zz11111111kV1111111e61111111oU1111111vh11111111yH1111111k91111111x81111111l61111111mK1111111tJ1111111aZ21111111zW11111111ic11111111sx31111111WP1111111g81111111uD1111111E1111111wN1111111wP1111111mh41111111+h11111111m71111111a31111111YW11111111ql11111111kp11111111YN1111111D1111111bD1111111oE1111111lK1111111oL1111111zv11111111ep11111111rD1111111rn11111111qp21111111iO1111111ad21111111iE1111111pS1111111z11111111o51111111cQ1111111WA1111111mH1111111gw31111111fi11111111oN1111111nI1111111-X11111111p41111111a61111111f61111111p91111111iP1111111Yd11111111rT1111111i21111111rO111111111111bf21111111mD1111111h11111111lm11111111jS1111111vX11111111Z31111111pg11111111bM1111111XE1111111sC1111111cj21111111z71111111aj11111111qj11111111wW11111111aP1111111bj11111111d31111111gS1111111cf11111111zu31111111uu21111111dZ51111111bQ1111111u11111111Y81111111aT1111111wc21111111e41111111-D1111111WS1111111gi21111111t91111111Wt11111111ZW11111111x41111111dT1111111ct11111111iD1111111xl11111111iP1111111zx11111111kH1111111km11111111tC1111111-71111111sn11111111ja11111111qF1111111z81111111oW11111111o61111111Xi11111111yQ1111111kf21111111t11111111uq11111111er11111111gD1111111ZP1111111m31111111yl11111111m51111111Xz11111111zB1111111YF1111111dZ11111111zt11111111aD1111111m91111111WJ1111111ZS1111111pi11111111ZC1111111t71111111pK1111111WE1111111kG1111111dM1111111pN1111111aA111111151111111u11111111ri11111111tH1111111xF1111111gg11111111gg11111111fD1111111z31111111Yd11111111gU1111111sr11111111lv11111111e71111111H1111111eF1111111d71111111nl21111111Wh11111111sl11111111tu11111111ua21111111W11111111kq11111111c71111111XP1111111WW21111111s61111111zV1111111bb21111111Z41111111hW11111111u11111111l31111111sR1111111yw11111111nF1111111eM1111111rf21111111kv21111111mw11111111aC1111111xS1111111mm11111111YI1111111p91111111g21111111+91111111hz11111111YC1111111ra11111111kK1111111f11111111lm11111111wU1111111fD1111111xR1111111vc11111111h11111111rv11111111qC1111111a81111111pO1111111yG1111111gJ1111111ij11111111lL1111111nR1111111V1111111d21111111uC1111111oY31111111et21111111nR1111111al31111111-Q1111111o31111111dA1111111dM1111111ZI1111111u11111111hW11111111H1111111pU1111111XB1111111YD1111111hF1111111ma11111111ga11111111Zc31111111dG1111111rX31111111vo11111111x61111111yI1111111i21111111cY31111111r91111111ur11111111nc11111111sH1111111O1111111fX11111111u11111111hF1111111vz11111111yc11111111xP1111111h21111111i51111111C1111111dU1111111-41111111bh21111111iN1111111bC1111111dI1111111wJ1111111dB1111111w11111111gH1111111xG1111111-P1111111sJ1111111ZI1111111wm11111111oV1111111gp21111111a11111111pT1111111c71111111ml11111111XJ1111111fM1111111rf21111111xq11111111uP1111111xW11111111ct11111111aj51111111aX21111111XW11111111il31111111cR1111111qj21111111111111xG1111111dO1111111v21111111bz21111111W71111111u11111111l11111111uW11111111u11111111rU1111111vR1111111-K1111111rp11111111aD1111111o71111111lV1111111gg11111111hY11111111m21111111nZ11111111XE1111111pX11111111Zk11111111eG1111111-Y11111111+B1111111iV1111111Z81111111U1111111ym11111111d71111111ye21111111yc11111111gg11111111Z71111111wB1111111fW31111111eP1111111hg11111111X31111111jm31111111t61111111aC1111111cc11111111dY31111111gg11111111gN1111111zb11111111oV1111111xS1111111k61111111+m11111111h51111111Wf11111111w81111111W81111111b41111111vE1111111g31111111f41111111ja11111111vE1111111hY21111111Z31111111nF1111111u11111111wn21111111nq11111111YI1111111pZ11111111gw11111111fG1111111al11111111f21111111yS1111111Z81111111b71111111zy11111111sc21111111Z31111111os11111111ja11111111d71111111bQ1111111+m11111111-k21111111n-11111111dF1111111xJ1111111XL1111111pK1111111xe31111111tP1111111wZ21111111qZ11111111+t11111111Xg11111111pN1111111Zr11111111a81111111rA1111111aD1111111eX11111111s11111111X11111111WE1111111u61111111pN1111111oW11111111pO1111111v81111111kZ11111111uE1111111ja11111111ph41111111Yh11111111hl11111111oq11111111uh21111111-b11111111uA1111111-F1111111rn11111111iX11111111ug21111111xq11111111+H1111111ch11111111gI1111111mh11111111w81111111nC1111111Xk11111111XE1111111qJ1111111ja11111111g51111111gk11111111ke11111111jU1111111la11111111an21111111d71111111Yt11111111Z81111111-c11111111ZT1111111bb11111111oW11111111n31111111a31111111p41111111hv11111111-K1111111n81111111f31111111s91111111cY11111111m31111111al21111111wb11111111kI1111111WM1111111fi11111111jT1111111XI1111111e11111111cl21111111mR1111111W11111111kq31111111X11111111hq41111111Xg21111111w21111111uR1111111k91111111H1111111d71111111Wm11111111ff31111111gW11111111sl21111111h51111111X71111111yZ11111111-21111111Zf11111111ry11111111cg11111111nD1111111oY61111111YD1111111hW11111111pA1111111d71111111Ww21111111-41111111Xo11111111aP1111111yi11111111tx11111111sE1111111zN1111111x41111111nP1111111wJ1111111f41111111eJ1111111Xf21111111aB1111111+C1111111WC1111111Wj21111111bA1111111ju11111111aP1111111u81111111YB1111111pK1111111WE1111111tY11111111hS1111111n91111111a21111111rk21111111hg11111111t11111111nP1111111aS1111111ch11111111Xd21111111+C1111111ey2111111121111111jB1111111ll11111111mx11111111fU1111111dB1111111ja11111111WO1111111u11111111gc31111111uJ1111111tr1111111111111uP1111111YH1111111bi31111111gD1111111ZP1111111m31111111uh11111111d71111111gs21111111e71111111rL1111111jA1111111ZD1111111Wf11111111rh11111111+c21111111t11111111w61111111Z51111111XJ1111111f91111111aX21111111fM1111111aP1111111ja11111111sB1111111u61111111gg11111111nc31111111n11111111dR1111111N1111111ec11111111hA1111111u11111111py31111111pV1111111qK1111111mf11111111zK1111111lV1111111gg11111111rN1111111zT1111111wI1111111Zc11111111n91111111d11111111d71111111z81111111Xd11111111g51111111Xo11111111d71111111XL1111111d21111111f41111111ja11111111vE1111111+C1111111hW11111111ci31111111+71111111h81111111iE1111111-41111111wn11111111pZ11111111oW111111111111ev21111111aC1111111XJ1111111sY11111111nJ1111111+L1111111Za21111111+D1111111j11111111jn41111111b51111111fD1111111WR1111111qa11111111zE1111111f31111111+t11111111W81111111cR1111111W81111111kD1111111nE1111111Xw21111111v31111111go21111111vF1111111lD1111111u11111111dC1111111oY11111111+H1111111pf11111111Yc21111111sX11111111-E1111111dA1111111t61111111gO1111111yB1111111l51111111n11111111mK1111111rf21111111d51111111z31111111e71111111-R1111111vE1111111ja11111111uN1111111lo31111111af31111111aL1111111z21111111+31111111oA1111111g31111111W61111111WG1111111+Y31111111hm41111111j11111111n31111111lf11111111gf31111111v61111111V1111111d21111111vP1111111z31111111vC1111111bM1111111X11111111vi11111111oW11111111eG1111111aH1111111l91111111d71111111gI1111111uC1111111Wm11111111dO1111111e61111111O1111111fX11111111u11111111kq31111111qK1111111g61111111rb11111111tc11111111ij21111111WE1111111v71111111XG1111111hN1111111fO1111111lS1111111jH1111111mt31111111Z81111111qy21111111ce11111111d71111111ZD1111111ZL1111111+V1111111jy11111111XZ21111111bO1111111vJ1111111ZF1111111pf11111111me21111111sm11111111-71111111dS1111111oc11111111uk11111111oW11111111mS1111111ne11111111sc11111111ZA1111111gS1111111k21111111R1111111od11111111X71111111XH1111111dR1111111Xm11111111uu21111111u11111111mJ1111111+m21111111uX11111111i21111111jF1111111uT1111111cW21111111wu61111111yS1111111ys11111111yh11111111qm11111111ZP1111111b11111111pK1111111mL1111111dn11111111XA1111111u11111111aI1111111qZ11111111ZD1111111tS1111111WK1111111v11111111h31111111lx11111111rA1111111vY21111111+31111111ve21111111c81111111nc11111111eX21111111YE1111111n11111111ic21111111n91111111ZD1111111vC1111111jY31111111ZR111111121111111+X11111111fA1111111vE1111111k81111111Wn21111111WX71111111jP1111111jz11111111ie11111111tb71111111e71111111eW11111111bG1111111k81111111qc11111111gY11111111pN1111111lx11111111u11111111y11111111ms21111111kz11111111h21111111iJ1111111tD1111111ne11111111yJ1111111x11111111cw31111111vZ11111111nF1111111mY21111111Yw11111111jA1111111-K1111111kc11111111tH1111111p91111111V1111111yF1111111z31111111i21111111+O1111111yz11111111YX11111111vJ1111111ZZ11111111111w71111111gY11111111Xt21111111+B1111111cC1111111iI1111111oL1111111kV1111111iE1111111wT1111111w51111111ja11111111hz11111111aW31111111YY11111111kg31111111iB1111111-d11111111eJ1111111f41111111xp11111111ob21111111g51111111gk11111111la11111111+i11111111vp11111111et11111111dK1111111lZ11111111jZ11111111ja11111111sK1111111oa11111111o31111111qJ1111111vA1111111u11111111fo21111111uC1111111-K1111111u81111111nZ11111111ux11111111zi11111111nT1111111WC1111111eS1111111p31111111Z31111111z61111111db11111111iY11111111iE1111111wZ11111111ja11111111bX21111111sG1111111sK1111111xh11111111rf31111111a11111111jp31111111X11111111u41111111vM1111111lw41111111o91111111r81111111Y11111111ss31111111jd11111111yW11111111e11111111pS1111111V1111111hW11111111gO1111111yB1111111Zd11111111-71111111vK1111111nP1111111Z71111111w91111111kZ11111111f21111111bI1111111ja11111111111111aM1111111a81111111m31111111W21111111rs41111111aP1111111cD1111111kR1111111YF1111111rX11111111sw11111111kJ1111111-F1111111h51111111b41111111qE1111111hg11111111lR1111111-r11111111pg21111111WB1111111tF1111111s31111111ZZ21111111XL1111111vq21111111pW21111111v61111111xJ1111111k21111111+J1111111cM1111111u11111111YY11111111x91111111+u11111111oe21111111x1111111111111111Y51111111ok11111111j21111111yt21111111nr21111111wI1111111hN1111111fO1111111D1111111u41111111cC1111111uP1111111ll21111111h91111111eF1111111aH1111111o61111111d71111111oa11111111vS1111111fp11111111P1111111x81111111pk11111111aV1111111-s11111111xP1111111Xl31111111g51111111XJ1111111+71111111ix11111111cB1111111+q31111111nj31111111bF1111111pC1111111rI1111111gg11111111-71111111p4111111111111mA1111111dB1111111q31111111uQ1111111s61111111u61111111fO1111111dR1111111bk11111111i31111111u11111111dH1111111d21111111xw11111111nw11111111od11111111ZD1111111Y11111111kM1111111iP1111111jF1111111qQ1111111vG1111111jJ1111111pZ21111111nQ1111111yM1111111z31111111cH1111111WJ1111111an11111111fL1111111+r11111111j71111111eA1111111vE1111111xx21111111zT1111111eY51111111iO1111111kw31111111dX11111111-21111111wg11111111e71111111lM1111111wI1111111uS1111111j11111111dZ11111111Wm11111111-m11111111+H1111111me11111111up11111111pi11111111qE1111111YJ1111111Xn11111111m31111111iR1111111kM1111111uT1111111i21111111fX11111111or61111111j41111111qZ21111111ds21111111+31111111wm11111111ta11111111rI1111111j21111111zO1111111qd11111111E1111111YD1111111a81111111h61111111a+11111111gb11111111nR1111111e41111111nH1111111xw11111111hW11111111bZ11111111X11111111gO1111111fI1111111u11111111xT1111111gE1111111i21111111xs11111111zR1111111WF1111111s31111111W31111111nO1111111ap11111111qt51111111zT1111111f21111111v11111111z51111111zx11111111kH1111111pX11111111X71111111d21111111yG1111111W91111111sn11111111bZ11111111X11111111cr11111111q31111111+61111111hV1111111-o21111111in11111111xo11111111xb11111111zQ1111111-F1111111e91111111XI1111111z21111111WM1111111wl11111111zM1111111-B1111111+i11111111lr11111111lF1111111iR1111111fT1111111E1111111kC1111111lp11111111-M1111111rI1111111z61111111kr21111111hG1111111hz11111111w81111111eO1111111ZE1111111gm11111111eH1111111ja11111111d81111111e41111111zJ1111111Xa11111111rS111111121111111aV1111111d71111111gT1111111Wo11111111wU1111111zt11111111Z81111111sC1111111hA1111111yX31111111m21111111hE1111111gl11111111mL1111111dr11111111wR1111111gG1111111iY11111111wI1111111vK1111111lu21111111iu11111111w81111111e41111111uI1111111qA1111111e91111111m41111111gD1111111ZP1111111gY11111111-N1111111Yz11111111R1111111pi21111111sw11111111cf11111111d71111111fl11111111wS1111111f51111111g61111111f81111111qU1111111aw11111111zn11111111sK1111111bf21111111zk11111111wG1111111mp21111111t11111111W31111111qN1111111c81111111pj31111111W61111111yS1111111Xc21111111xX21111111+H1111111ul11111111-H1111111-W31111111gv11111111c71111111pE1111111ZC1111111pz11111111Wy11111111o61111111a41111111sJ1111111mn11111111-91111111c11111111w51111111pb21111111xs41111111hA1111111Yb11111111lo11111111yF1111111ZB1111111wI1111111bj11111111WY21111111kZ11111111ja11111111rK1111111fD1111111op11111111y71111111yF1111111s61111111iQ1111111+A1111111ng11111111rv11111111u11111111sw11111111es31111111dA1111111u11111111g61111111zj31111111mi11111111fx11111111d51111111-X11111111di21111111y61111111jZ11111111t61111111h81111111na11111111tf11111111xI1111111ne11111111oa11111111Yt21111111+W11111111xG1111111hJ1111111e21111111ll31111111zl11111111c-11111111V1111111gW11111111u11111111eD1111111-K1111111u11111111rw11111111ZD1111111wJ1111111111aH1111111jZ11111111o71111111yC1111111ja11111111jE1111111Xc11111111cC1111111C1111111kV1111111l31111111hA1111111sh21111111-D1111111fL1111111YJ1111111uq11111111sK1111111aT1111111d71111111xt51111111-f11111111gX11111111Yh11111111my41111111ot11111111iT1111111r11111111bX21111111d91111111pT1111111y41111111rb11111111qk11111111x21111111hJ1111111xG1111111vX11111111gS1111111u11111111hW11111111rA1111111nP1111111g31111111uh11111111+B1111111uT1111111i21111111xq11111111u11111111bh11111111ka11111111ee11111111z61111111dP1111111mn11111111ml11111111s61111111WB1111111fz11111111sC1111111z71111111k41111111q-11111111jL1111111eL1111111oP1111111bC1111111nU1111111w91111111d51111111g11111111X71111111bT1111111rc31111111-41111111qr31111111q21111111kZ11111111ze21111111yU1111111w11111111g31111111WJ1111111hg11111111X51111111hY11111111+d11111111aY31111111g51111111jj11111111o31111111kz11111111WC1111111r81111111Zj11111111ZD1111111ji11111111r61111111v61111111hG1111111kx11111111bZ11111111X11111111WO1111111L1111111oQ1111111+m11111111WK1111111d71111111bs11111111lj11111111hJ1111111eP111111111111xc21111111ql11111111uQ1111111cC1111111jI1111111H1111111pt21111111vC1111111nE1111111YT1111111uW11111111p61111111Zk11111111lp11111111+I1111111oi31111111k41111111pQ1111111+41111111q11111111ja11111111p21111111ts11111111sB1111111e31111111em11111111ai11111111j51111111lz61111111W51111111bF1111111u51111111xJ1111111jO1111111-D1111111dv41111111om11111111sA1111111WE1111111au11111111pd11111111gg21111111nO1111111nR1111111qd11111111YM1111111zm11111111lI1111111h51111111w81111111xN1111111nR1111111-N1111111iP1111111P1111111zD1111111nP1111111hw11111111i71111111jc11111111xT1111111WC1111111r61111111mS1111111o-11111111Y81111111aM1111111h41111111D1111111WU1111111wJ1111111uU1111111pC1111111lP1111111jn41111111e41111111y71111111m71111111kZ11111111z61111111sq21111111dA1111111cJ1111111b-31111111cq11111111YY21111111xj31111111YR1111111ce21111111fH1111111kT1111111WQ1111111pW41111111X51111111oF1111111wr11111111W81111111l51111111oc11111111hW21111111gC1111111+31111111aF1111111gE1111111i21111111fy21111111s51111111L1111111Yl21111111sB1111111kC1111111ri11111111uT1111111pl11111111i81111111mO1111111uc11111111+71111111gO1111111pq21111111-d11111111nL1111111y31111111m-11111111tb21111111T1111111hJ1111111ia41111111la21111111vK1111111oq21111111n11111111e71111111jC1111111i91111111ig11111111mL1111111oZ11111111eH111111111111g31111111wc11111111fw31111111fe11111111-71111111z61111111g51111111xb11111111-B1111111hJ1111111hB1111111g41111111t41111111XI1111111Z61111111z61111111sB1111111x21111111eV1111111g61111111vl21111111gX11111111Yh11111111rB1111111mF1111111XI1111111qZ11111111h31111111qr41111111A1111111k21111111gb11111111wa11111111XV1111111e41111111kZ11111111qc11111111j21111111R1111111jB1111111zk1111111161111111jW11111111cZ11111111K1111111WV1111111YT1111111uh11111111+B1111111yz11111111ww11111111vW11111111fD1111111k11111111+P1111111kC1111111iP1111111u61111111fZ11111111o61111111+p21111111fZ21111111jW11111111wd11111111ZD1111111hW11111111dX11111111-21111111gd11111111xd21111111l81111111ZB1111111jF1111111vE1111111ja11111111ou21111111sx11111111bL1111111th21111111eC1111111tg21111111qx11111111ZF1111111dP1111111m11111111dG1111111wc21111111-I1111111fM1111111+H1111111g61111111n+31111111mR111111161111111t11111111W31111111XW11111111xL1111111+N1111111g11111111ja11111111WO1111111sD1111111aw11111111h41111111aC1111111aa11111111cR1111111jp11111111kZ11111111uG1111111uF1111111j71111111mV1111111di31111111km11111111kj11111111kD1111111b51111111l81111111cJ1111111qg11111111cf31111111g71111111j91111111d11111111d71111111lf21111111ZW11111111aI1111111dF1111111ja11111111q21111111kJ1111111Wc11111111-71111111mo11111111u11111111ai11111111e81111111pu11111111YJ1111111vq11111111nK11111111111YX21111111-N1111111fX11111111+A1111111v51111111wU1111111ln11111111xt31111111v21111111jC1111111sT1111111W81111111wk21111111jW31111111jo11111111ja11111111rk21111111+r21111111nR1111111y71111111k71111111bG1111111gW11111111ja11111111jv21111111i21111111u11111111s81111111+h11111111hZ11111111p71111111Z41111111d71111111gO1111111i-11111111wP1111111kP1111111yp41111111u31111111+31111111u11111111p61111111N1111111jZ11111111YY21111111ch11111111vC1111111ma11111111jY11111111kU1111111C1111111-s21111111js31111111iZ11111111ic11111111ie11111111iD1111111i11111111dZ11111111aS1111111+41111111z21111111qW11111111ti11111111eb21111111jj21111111W11111111vQ1111111aA1111111yM1111111WC1111111qT1111111+Q1111111sT1111111h21111111xO1111111eB1111111hG1111111aj11111111ln11111111rb11111111wz11111111fO1111111e71111111gQ1111111hx21111111z71111111+X11111111+11111111aN1111111sv21111111nN1111111eL1111111mQ1111111Wi61111111Ya11111111bF1111111ga21111111rv21111111v21111111hJ1111111z41111111n41111111Z61111111b41111111jr11111111gH1111111W41111111hO1111111kI1111111WQ1111111oj21111111Y81111111pJ1111111qS1111111fc11111111n21111111bc21111111i31111111jH1111111sB1111111oP1111111+T1111111qX21111111wB1111111gd11111111aI1111111YH1111111jo31111111wH1111111kl51111111wN1111111q71111111xM1111111xc11111111cE1111111lA1111111k11111111fQ1111111k21111111Q1111111pr11111111fA1111111n91111111+o11111111u11111111ZS1111111w51111111qT1111111jP1111111iN1111111O1111111hV1111111gV1111111z31111111zQ1111111f91111111Ww21111111+O1111111iH1111111sg11111111L1111111rk21111111Wh11111111oG1111111cZ11111111b+21111111wo11111111o81111111g11111111pJ1111111a81111111ze21111111ZM1111111Y11111111q31111111vQ1111111hM1111111pF1111111gW51111111mP1111111ps21111111L1111111bz11111111lr21111111cf11111111Xp11111111eC1111111Y31111111ZC1111111+91111111ks11111111WJ1111111uy11111111-D1111111hW11111111ja11111111wW11111111cC1111111+X21111111yG1111111gI1111111Yn11111111pg11111111P1111111zD1111111q51111111Z21111111m31111111hQ1111111ks11111111ob11111111rk21111111mc21111111-h11111111iX11111111Za11111111Yv41111111eO1111111os21111111YX11111111tS1111111qM1111111hB1111111+N1111111ja11111111aI1111111sD1111111il31111111cR1111111nT1111111vC1111111dM1111111uw11111111q71111111hR1111111kx11111111g71111111u91111111ZC1111111hd21111111bt11111111-M1111111Yh11111111w31111111gg11111111e71111111lq11111111zQ1111111iW31111111-Y11111111+B1111111Y31111111oV1111111q41111111rU1111111pQ1111111bM1111111X11111111cd11111111ol11111111ja21111111-U1111111Xf21111111n61111111c51111111vc11111111oX21111111rB1111111c81111111oK1111111iC1111111t61111111Y21111111em11111111hJ1111111rk21111111N1111111iH1111111vN1111111W81111111wl21111111-11111111v81111111mo11111111mX11111111pq11111111aC1111111-F1111111v61111111is11111111-k11111111ju11111111Wb11111111jW11111111Yh11111111c51111111hi11111111wY21111111zB1111111d71111111uZ11111111t31111111Y31111111g91111111uE1111111zB1111111fa21111111qc11111111l31111111rR1111111a81111111Zl11111111bA1111111ja11111111gB1111111aY51111111a21111111-21111111gb11111111eg11111111ja11111111+81111111+J1111111eM1111111Xn11111111nK1111111ja11111111xK1111111Yn11111111+m11111111zC1111111a61111111zI1111111ie11111111ye21111111+l11111111d71111111w71111111j31111111i21111111cd11111111nR1111111fI1111111mh11111111lZ2111111141111111YE1111111Zt11111111mZ11111111ow11111111Z51111111cd11111111xD1111111oJ1111111wZ21111111m91111111qM1111111H1111111pU1111111a81111111iM1111111s11111111uh11111111bb11111111bF1111111up11111111q71111111fy11111111uS1111111Wj11111111d51111111gw11111111g41111111ha21111111oQ1111111W91111111-W11111111jF1111111ig21111111r81111111jZ11111111Zd11111111en11111111fp11111111jV1111111zz11111111kV1111111e61111111oU1111111vh11111111yH1111111k91111111x81111111l61111111mK1111111tJ1111111aZ21111111zW11111111ic11111111sx31111111WP1111111g81111111uD1111111E1111111wN1111111wP1111111mh41111111+h11111111m71111111a31111111YW11111111ql11111111kp11111111YN1111111D1111111bD1111111oE1111111lK1111111oL1111111zv11111111ep11111111rD1111111rn11111111qp21111111iO1111111ad21111111iE1111111pS1111111z11111111o51111111cQ1111111WA1111111mH1111111gw31111111fi11111111oN1111111nI1111111-X11111111p41111111a61111111f61111111p91111111iP1111111Yd11111111rT1111111i21111111rO111111111111bf21111111mD1111111h11111111lm11111111jS1111111vX11111111Z31111111pg11111111bM1111111XE1111111sC1111111cj21111111z71111111aj11111111qj11111111wW11111111aP1111111bj11111111d31111111gS1111111cf11111111zu31111111uu21111111dZ51111111bQ1111111u11111111Y81111111aT1111111wc21111111e41111111-D1111111WS1111111gi21111111t91111111Wt11111111ZW11111111x41111111dT1111111ct11111111iD1111111xl11111111iP1111111zx11111111kH1111111km11111111tC1111111-71111111sn11111111ja11111111qF1111111z81111111oW11111111o61111111Xi11111111yQ1111111kf21111111t11111111uq11111111er11111111gD1111111ZP1111111m31111111yl11111111m51111111Xz11111111zB1111111YF1111111dZ11111111zt11111111aD1111111m91111111WJ1111111ZS1111111pi11111111ZC1111111t71111111pK1111111WE1111111kG1111111dM1111111pN1111111aA111111151111111u11111111ri11111111tH1111111xF1111111gg11111111gg11111111fD1111111z31111111Yd11111111gU1111111sr11111111lv11111111e71111111H1111111eF1111111d71111111nl21111111Wh11111111sl11111111tu11111111ua21111111W11111111kq11111111c71111111XP1111111WW21111111s61111111zV1111111")
private def mD : Nat := (k2bitmap% 1478 "01111111lK1111111cq2111111151111111wS1111111-S1111111vt11111111t71111111pg31111111wA1111111+41111111Zo11111111zy21111111kX11111111eA1111111YD1111111ue11111111kD1111111i51111111l51111111yf21111111jb11111111ip11111111ZE1111111uM1111111fd11111111u41111111v31111111X11111111wB1111111mZ21111111w71111111mg11111111-I1111111ae1111111111111111gQ1111111lT1111111X31111111Xl11111111ok21111111wI1111111-T1111111ta11111111yz11111111vn21111111ea11111111X71111111fB1111111aF1111111iI111111191111111X6111111111111111111md21111111wP1111111be11111111a21111111vp31111111wu21111111jW11111111rv21111111eb11111111-51111111qH1111111yU1111111WA1111111yj11111111j11111111l91111111pH1111111d61111111qD1111111+n11111111nv21111111ZO1111111uQ1111111jW11111111gv21111111vG1111111ad11111111WA1111111fh21111111r+11111111m91111111+X11111111nN1111111Xo21111111ke11111111yG1111111lF1111111pP1111111tN1111111xy11111111YT1111111WA1111111c11111111z21111111mH1111111hF1111111uV1111111WS1111111Xc3111111111111111ZF1111111fN1111111w91111111hS1111111Y-11111111pi11111111bV1111111tc11111111Wn11111111mS1111111vn21111111YC1111111uk11111111tI1111111pH111111111111111li11111111xq11111111tg11111111yf11111111mY51111111sE1111111hD1111111at11111111fI1111111-J1111111v61111111-X11111111ZK1111111lW11111111jD1111111u61111111pS1111111Wg41111111-41111111YA1111111Wy21111111gb11111111pD1111111ch31111111nJ1111111re11111111pO1111111yQ1111111S1111111+41111111ox11111111oG1111111+Z21111111xz21111111zS1111111-S1111111rQ1111111nq1111111171111111pZ11111111nE1111111XO1111111ve11111111wI1111111aM1111111ZV1111111sM1111111pv11111111oa11111111yM1111111e+61111111Yp11111111vG1111111oW11111111tL1111111dV1111111fB1111111vk11111111Xi21111111ZP1111111j71111111jZ21111111dj21111111rS1111111WX11111111bg41111111es11111111fB1111111tX11111111-L1111111st11111111G1111111oM1111111bC1111111g+11111111uQ1111111W11111111pZ11111111er21111111e81111111Y+61111111eB1111111X61111111wi11111111g41111111j11111111ai11111111gZ11111111u91111111WO1111111-4111111191111111zC1111111bF1111111n-11111111nF1111111ms41111111qK1111111fz11111111Xb31111111nv11111111X61111111vS1111111ry11111111df21111111bE1111111fp11111111yS1111111ei11111111vG1111111gw11111111es11111111xN1111111yy11111111sc31111111-21111111wb31111111oa11111111z61111111pA1111111ti41111111vD1111111iQ1111111ZM1111111-c11111111e51111111wy11111111eY11111111X81111111pT1111111lx11111111y11111111cu31111111tW41111111H1111111f21111111sV1111111kY21111111hC1111111eB1111111+11111111x51111111fU1111111XE1111111YN1111111uC1111111fj11111111y11111111i11111111nb11111111yj21111111m31111111dm31111111jQ1111111hj11111111pA1111111jg21111111w91111111hG1111111il31111111lN1111111v71111111-71111111xz21111111aw21111111gI1111111vB1111111-71111111r8111111171111111fB1111111vM1111111-h21111111cX41111111j11111111kT1111111vQ1111111j71111111oa11111111lI1111111Xy21111111m41111111t21111111y71111111fY21111111gA1111111zf31111111xf11111111ZB1111111b51111111z51111111P1111111lb11111111Xk11111111XK1111111bh11111111dW11111111-o21111111Y21111111zk11111111bE11111111111111t11111111xp11111111lX31111111vP1111111pi31111111Xc21111111v51111111x11111111zq21111111xz11111111t11111111a81111111eI1111111Yp11111111kg41111111yC1111111vD1111111uk3111111171111111jp11111111bU1111111nR1111111bd11111111jD1111111x71111111Z71111111lX41111111p41111111Wo31111111a21111111ww11111111aC1111111dK1111111WK1111111c31111111-911111111mg11111111g31111111gQ1111111xL1111111p21111111fJ1111111pA1111111fY11111111gB1111111Xa11111111ei11111111nF1111111px11111111l61111111qS1111111di41111111jJ1111111u71111111pH1111111X61111111n41111111fY2111111191111111fS1111111iT1111111v71111111+P1111111x+11111111wC1111111em11111111dH1111111ee21111111Y71111111xv51111111D1111111pt11111111iL1111111yH1111111gG1111111gL1111111nb21111111ZZ11111111lG1111111f51111111i61111111ue11111111xe41111111f21111111u71111111n21111111e11111111vD1111111sb11111111b51111111z51111111sc21111111xS1111111cG1111111cx31111111v31111111-y11111111+O1111111Yt21111111jQ111111141111111vB1111111fN1111111u81111111hB1111111e51111111u11111111A1111111ei31111111Xk11111111-N1111111tP1111111jQ1111111Yc11111111mC1111111xR1111111-71111111wE1111111oS1111111vT1111111zs11111111vB1111111vS1111111vM111111141111111mz11111111ve11111111nB1111111gv11111111sR1111111j-11111111rD1111111p61111111g21111111e51111111ZR1111111i61111111jD1111111XC1111111e21111111E1111111c71111111-21111111nS1111111xh21111111Ye11111111K1111111a81111111cF1111111+-11111111cd11111111li11111111+w11111111oO1111111p31111111fS1111111Z41111111YP1111111+X1111111141111111e21111111ti21111111v51111111zW11111111lB1111111ZH1111111-P1111111cO1111111m21111111rr31111111n21111111tX11111111pO1111111fN1111111n31111111tB1111111111X61111111+L1111111in11111111W51111111L1111111x71111111ai11111111nX11111111k71111111zj21111111-91111111nU1111111YF1111111nl21111111WJ1111111vB1111111fN1111111ZB1111111v21111111lB1111111f21111111nO1111111dT1111111lY2111111171111111jp11111111bU1111111mX1111111111111111uE1111111fH1111111wa11111111uQ1111111wO1111111WW21111111tA1111111xj21111111sa11111111f21111111ec21111111dK1111111r11111111nL1111111xH1111111tW21111111bi11111111d51111111kD1111111ad11111111XC1111111o21111111v31111111wW21111111-+11111111vW11111111cC1111111oF1111111qA1111111bu11111111oS111111191111111Z21111111-k21111111D1111111fY21111111vS1111111-61111111fY11111111lc11111111zr11111111ei31111111n51111111vB1111111vS1111111vM1111111m91111111tR1111111v31111111pg31111111X61111111z31111111du11111111-A1111111oF1111111jL1111111rD1111111W71111111nX11111111aM1111111Wl21111111f11111111tc11111111Yp11111111nN1111111u11111111n21111111lo21111111qy11111111sb21111111x51111111oB1111111cp21111111h5111111111111111w21111111kL1111111pi11111111Z31111111u91111111v51111111mW11111111o71111111cB1111111ie11111111mD1111111vf11111111ry21111111sS1111111cU1111111iX11111111Wq11111111ZY11111111m51111111kL1111111-O1111111tB1111111rQ1111111111cS111111131111111v31111111d71111111vp1111111141111111p61111111yB1111111nA1111111ak21111111eW11111111+k11111111oW11111111-g11111111cG1111111zj11111111jp11111111mT1111111E1111111YB1111111fS1111111nK1111111r11111111oV1111111Y11111111x71111111rg31111111e11111111nI1111111u71111111n51111111vB1111111v61111111vL1111111vM1111111ts11111111lG1111111jP1111111cX11111111o51111111qH1111111oF1111111tW11111111hT111111151111111a41111111u41111111pN1111111e11111111WA1111111s31111111eH1111111tm11111111el11111111kJ1111111vS1111111pZ21111111nN1111111XJ1111111tB1111111yj21111111c3111111191111111xY11111111bG1111111n31111111wM1111111cH111111151111111pQ1111111sL1111111vS1111111YK1111111xK1111111tB1111111yQ1111111WA1111111fU1111111v51111111dM1111111+51111111sB1111111vp11111111nO1111111wf31111111v311111111111111rc11111111j31111111pP1111111-b11111111sY21111111aP1111111x31111111h-11111111zH1111111f31111111vu21111111c11111111ij11111111l11111111z81111111e31111111uU1111111nF1111111ve21111111vY31111111Z11111111tg11111111oA1111111mg11111111ts11111111zJ1111111uD1111111cn21111111fC1111111XC1111111q911111111111111va11111111nI1111111xr11111111f41111111rS1111111pe11111111p81111111fH1111111uV1111111ej11111111h41111111yh21111111a21111111wO1111111W51111111il11111111-A1111111Xe11111111uB1111111tA1111111yS1111111vT1111111od11111111bn1111111191111111iI1111111iK1111111ch11111111zo41111111bc21111111Xn11111111o51111111-41111111f41111111gR1111111sw11111111ym11111111qY21111111jZ21111111v31111111YD1111111A1111111rG1111111WW5111111151111111wa11111111fH1111111jk21111111ym11111111+L1111111q61111111uZ11111111lO1111111dP1111111ka11111111cH1111111iW21111111gX11111111yz1111111121111111111u81111111de21111111iG1111111+N1111111hI1111111pa11111111uM1111111nQ1111111eT1111111X31111111B1111111rq21111111y21111111np21111111oT1111111-a11111111H1111111E1111111YB1111111fn21111111yM1111111iW11111111m11111111s11111111pa11111111jM111111141111111W41111111nE1111111fP1111111vp11111111vT1111111wI1111111+11111111tq11111111ZW11111111p11111111pV1111111L1111111ZV1111111H1111111kk21111111s31111111jX11111111rS1111111x31111111x+11111111h41111111YD1111111uZ11111111a51111111yB1111111nA1111111pE1111111wm11111111XC1111111mk11111111tS1111111mm11111111e61111111pY11111111pW11111111sL1111111s31111111yj2111111161111111lf21111111Zh21111111Wn21111111mP1111111fA1111111fI1111111zs11111111pB1111111vM1111111y31111111mS1111111vn21111111or21111111c81111111p11111111or11111111kD1111111rG1111111lD1111111Xk21111111XO1111111nQ1111111YH1111111ss11111111dY11111111jE1111111id11111111gY11111111j91111111kD1111111c31111111eu11111111vx11111111111dU1111111-J1111111vw11111111c21111111gG1111111xH1111111wh11111111YX11111111fm11111111lJ1111111Yb11111111+c11111111bX11111111jn11111111et11111111iI1111111Y21111111g81111111uW11111111cH1111111pY11111111fs11111111gF1111111bt11111111cb11111111dI1111111X11111111XC1111111kD1111111Y71111111Xh11111111aV1111111wH1111111ib31111111b81111111ff11111111cH1111111jb11111111vX11111111iu21111111jM1111111s31111111p-11111111Ym21111111ou11111111lB1111111Yp11111111go11111111fm11111111iF1111111iU1111111w21111111om11111111-B1111111-R111111191111111a61111111s31111111yj21111111oU1111111tg11111111dF1111111111151111111yz11111111gq21111111e51111111jw11111111i51111111-M1111111p51111111vx11111111nG1111111hY21111111in11111111q6111111171111111fP1111111xO1111111zc21111111jZ21111111pH1111111eB1111111pu21111111lL1111111mH1111111rE1111111zP1111111ff11111111pP1111111bP1111111aG1111111ms11111111jf11111111ZZ31111111zo11111111-R1111111ZZ11111111jX11111111tW11111111zP1111111111cf11111111dj21111111nH1111111at21111111mH1111111hF1111111fk11111111iF1111111rH1111111c81111111xh11111111hT111111191111111Wi11111111bX11111111yB1111111gb11111111sZ31111111pA1111111v-21111111gp11111111gA1111111tJ1111111d51111111pD1111111bw11111111cJ1111111Xh11111111E1111111pA1111111ZB1111111iQ1111111yp11111111-I1111111zb41111111eo21111111e21111111V111111141111111n-11111111qR1111111zL1111111pe21111111-c11111111fk11111111-w21111111T11111111111eD1111111i41111111li31111111iG1111111k31111111pc11111111wE1111111XA1111111oS1111111dQ1111111dY11111111vo11111111mQ111111151111111+91111111pS1111111xR1111111oF1111111cV1111111cW11111111g-31111111bo11111111fm11111111iF1111111r71111111eb11111111xa11111111be11111111nA1111111dI1111111Z51111111Z11111111il11111111pv11111111aL1111111gc11111111ei11111111x11111111fj21111111jb11111111eQ1111111g71111111X31111111iE1111111fk11111111ZI1111111cO1111111Yr31111111f51111111m41111111-41111111xb11111111-b11111111eS1111111aA1111111YN1111111sZ31111111ri11111111bQ1111111q61111111nH11111111111111t11111111x51111111vW11111111Z11111111l21111111-q11111111hA1111111kB1111111gf11111111bw11111111bT1111111mW11111111ch11111111fc4111111191111111-21111111wj11111111u91111111rM1111111z91111111vc11111111fI1111111XA1111111zi1111111171111111fP1111111r51111111v-11111111pQ1111111Yp11111111zL1111111ba11111111fz111111111111111ZC1111111iv31111111lo21111111d31111111u41111111l+21111111ik21111111kp11111111xz11111111Y21111111mQ1111111og11111111X11111111n+31111111XK1111111eM1111111fk11111111oq21111111+N111111141111111gf11111111-81111111f51111111g71111111sp11111111rc21111111tH1111111We31111111xI1111111kV1111111mI1111111a41111111nH1111111lh11111111nZ21111111nB1111111jD1111111mc11111111oA1111111uC1111111fa11111111cT1111111iM1111111es31111111ya11111111sF1111111kU1111111aK1111111YH1111111uH1111111wF1111111qn11111111pr11111111vA1111111zt11111111-K1111111tj11111111q11111111mc11111111ZF1111111WM1111111uK1111111YD1111111Wm11111111dH1111111ZL1111111oe11111111XC1111111nr21111111be11111111a21111111-a11111111dQ1111111kr11111111XI1111111gD1111111iQ1111111i21111111oQ1111111+b11111111xo11111111y71111111iG1111111pi11111111X11111111ko11111111r71111111Wa21111111-A1111111x81111111qD1111111aN1111111ee21111111fP11111111x51111111fC1111111pL1111111l21111111oQ1111111ua11111111ti21111111vB1111111fS1111111fN1111111mW11111111g71111111po21111111hb21111111u71111111mb21111111ob21111111uU1111111gD1111111WA1111111fa11111111nG1111111YM1111111uC1111111lS1111111-V1111111tI1111111ru31111111XS111111141111111eA1111111hF1111111dI1111111he31111111b21111111aY21111111rf11111111s61111111vG1111111F1111111gn11111111mK1111111v51111111x11111111zD1111111xH1111111ni21111111-d11111111a81111111e21111111XC1111111og11111111ug11111111tg11111111aY21111111nB1111111jD1111111oF1111111h91111111XI1111111nZ21111111n11111111f11111111oD1111111Ww41111111vm11111111il11111111yq21111111xg11111111XF1111111o51111111mW11111111v-11111111f91111111wR1111111uZ41111111wj1111111111111111mY51111111la11111111ae11111111e+11111111fi11111111s41111111bm11111111eW11111111YD1111111sX21111111q91111111cg11111111vq11111111cn11111111c81111111pK1111111t31111111w51111111Xk11111111vX31111111be11111111a21111111-I1111111pW31111111wO1111111vB1111111uj11111111w51111111yX11111111+51111111kI1111111-R1111111z91111111fv11111111sb11111111ai11111111xY21111111t21111111nB1111111df11111111ha31111111dM1111111qS1111111io31111111cv11111111XS1111111bQ1111111YF1111111pg31111111M1111111b21111111uY41111111aM1111111sc21111111Q1111111oF1111111tZ2111111111111111wo11111111nt41111111ua11111111tu21111111vp11111111ZJ1111111-9111111191111111xY11111111hy11111111-E1111111ox11111111mD1111111v51111111fe31111111Xk11111111w61111111ub21111111vK1111111XP1111111lH1111111-q21111111cJ1111111c31111111fS1111111Z41111111vB1111111dl1111111141111111W41111111Xe11111111d81111111fQ1111111zp41111111uD1111111wO1111111vD1111111t+31111111-71111111n31111111XD1111111XF1111111lt11111111x71111111h41111111nU1111111o61111111qY21111111m91111111sv11111111XS1111111vr1111111171111111fC1111111mR1111111i21111111-T1111111ZO1111111-g11111111x71111111B1111111mX11111111qz11111111zr11111111nN1111111tt21111111xk11111111yE1111111nA1111111sz31111111bV1111111wV1111111zt11111111Xy11111111n+11111111oJ1111111-p31111111-r31111111iG11111111111111fg11111111lI1111111fm51111111i41111111gI1111111-J1111111-z21111111p11111111Zc11111111fZ11111111fH1111111jk21111111t31111111ZZ2111111131111111Xt31111111w91111111WC1111111-41111111iY11111111vT1111111j-21111111a51111111zB1111111pw11111111z51111111vz11111111tM1111111Xp11111111rf11111111N1111111-q21111111od11111111cD1111111h51111111wu21111111sT1111111a+11111111k11111111iS1111111ZY11111111W51111111u91111111fw11111111pk31111111kp31111111xR1111111WN1111111n31111111W51111111w71111111oW11111111tL1111111YO1111111sT1111111pc51111111g51111111Wi11111111YP1111111ct2111111191111111yd11111111j81111111im21111111ZJ1111111eX51111111aT1111111qj11111111j-11111111ii11111111lf21111111cJ1111111c31111111za11111111l71111111la11111111ZF1111111ZI1111111lB1111111-K1111111jT1111111bh11111111jf21111111ru11111111v-1111111191111111zC1111111bF1111111nO1111111pU1111111-71111111n31111111XA1111111Xd2111111191111111pE1111111be11111111sK1111111w11111111fH1111111t51111111XL1111111rd21111111bK1111111x91111111-J1111111c81111111cN1111111lH1111111sB1111111aF1111111XV1111111wV1111111mW11111111111171111111ve21111111hh21111111r-11111111n31111111XD1111111Xe21111111n61111111gh11111111v71111111g61111111v31111111uo11111111z51111111yo21111111fb21111111-W11111111p+21111111oh31111111cT1111111yN11111111111111t1111111141111111fz11111111fA1111111WY11111111lu11111111fC1111111jw11111111b51111111je21111111lc21111111-b11111111yI1111111mb21111111t11111111+Y11111111m51111111-a11111111wB1111111YO1111111dW211111117111111191111111XA1111111nn11111111fO1111111jY11111111fw11111111e+11111111fK1111111ia11111111dR1111111fU1111111l91111111sN1111111d-21111111sF1111111xW11111111-k21111111nA1111111-51111111tM1111111rL1111111-d21111111ru11111111uQ1111111s31111111fD1111111jJ1111111fH1111111fB1111111eu11111111zs11111111cb11111111-D1111111v71111111cv11111111y31111111dC1111111Xd21111111iX11111111Xr11111111u61111111wV1111111n31111111s31111111fD1111111v-11111111C1111111+d11111111et11111111i31111111111qD1111111hd11111111f21111111YP1111111Wa11111111fA1111111rW41111111cW11111111zT1111111ve21111111oJ1111111z61111111li21111111Yr31111111ei11111111dg31111111zq41111111eJ1111111c91111111jX11111111lB1111111fK1111111tc11111111bi11111111jX11111111nC1111111yQ1111111XQ1111111od11111111v21111111bg1111111191111111xc11111111g11111111se11111111z21111111e51111111f21111111wt11111111111b51111111+71111111bF111111151111111hj11111111+2111111161111111v31111111x11111111jZ21111111ZB1111111fE1111111jk21111111xH1111111w21111111a21111111zJ1111111Xp11111111XM1111111cI1111111gB1111111am11111111k3111111141111111f11111111XA1111111qW11111111sG1111111sd11111111pA1111111bS1111111rO1111111kD1111111aP1111111n31111111XA1111111nd21111111f31111111l91111111mM1111111cm41111111111111ta11111111v31111111rg21111111Wi11111111u61111111ve11111111nB1111111Yv11111111kN1111111y-111111111io11111111cW31111111-J1111111-a41111111q61111111hR1111111m51111111bh31111111iS1111111WA1111111YP1111111gs21111111mV1111111uB1111111Y21111111cj11111111aD1111111X91111111W61111111Z41111111z61111111pE1111111XH1111111-c11111111lY2111111171111111l21111111YD1111111Wa11111111f21111111V1111111fT1111111pU1111111d31111111rs21111111iX11111111rl11111111v31111111cf11111111iM1111111gS1111111t31111111vI1111111Xc21111111rM1111111xW11111111xS1111111v31111111f11111111XA1111111XR1111111z61111111nA1111111j41111111-u11111111zW11111111L1111111mE1111111cY21111111z21111111kY11111111m91111111jJ1111111111oS11111111111eF1111111jX11111111om11111111be1111111191111111XA1111111u51111111rj11111111jq21111111dB1111111q3111111111hF1111111yW11111111jD1111111+E1111111111111151111111sJ1111111xI1111111hj11111111-f11111111pL1111111111l61111111iO1111111al11111111mW11111111fN1111111ow21111111vp11111111m71111111dj21111111iG1111111Wh21111111fZ11111111pL1111111up11111111fH11111111111111nQ1111111XE1111111nw11111111X91111111uL1111111wo11111111wL1111111v31111111+v11111111pE1111111Z11111111be51111111z21111111f61111111e71111111+P1111111aG1111111v31111111mc11111111111s31111111vQ1111111va11111111pY11111111w91111111qV1111111fT1111111nO1111111bg11111111hd11111111gc11111111s31111111fk21111111uO1111111ic11111111h31111111v31111111x51111111pj11111111-H1111111tA1111111eN1111111a21111111tO1111111xq11111111fA1111111A1111111Xe11111111kB1111111-K1111111c-11111111zf11111111rf21111111zA111111151111111XY11111111+11111111h21111111nF1111111fh21111111lr11111111y-11111111XM1111111mB1111111-b3111111141111111ei11111111qD1111111d5111111111111111eW11111111-I1111111rc21111111lB1111111YH1111111y31111111sT1111111Xq21111111sU1111111eD1111111i41111111wE1111111e21111111ZQ11111111111111ky11111111XO1111111qr11111111XA111111111111111eS1111111v31111111gR1111111wS111111151111111yz11111111jF1111111bo21111111WW11111111fA1111111sL1111111r11111111cD1111111Z51111111v31111111YD1111111gA1111111iF1111111bV1111111u11111111dr21111111nE1111111nN1111111Zg11111111ZC1111111br21111111jb11111111-w21111111ZQ1111111rA1111111z51111111zF111111141111111zP1111111Yn11111111x-21111111-51111111h41111111bI1111111rL1111111gr11111111mg11111111li11111111mE1111111iu11111111p91111111l11111111XY11111111-U1111111ei11111111lE1111111yB1111111q61111111s31111111v-21111111h41111111XM1111111+Y11111111Y91111111fN1111111X31111111x51111111ZY11111111l21111111i31111111dD1111111bg11111111a4111111111111111nZ21111111k91111111i51111111lv11111111C1111111WA1111111yJ1111111m11111111-B1111111gb11111111v31111111mg11111111Yc11111111kG1111111x81111111xA1111111uD1111111u31111111Xm11111111rM1111111fN1111111cH11111111111111fQ1111111XA111111111111111YD1111111mk11111111lm21111111C1111111WA1111111pL1111111-h21111111lU1111111pZ11111111vZ11111111o61111111mo11111111fX21111111yo11111111tW11111111yE1111111sa31111111ut41111111pF1111111z21111111xH1111111wx11111111m31111111vq11111111XE1111111lo11111111S1111111XO1111111Ym11111111lK1111111cq2111111151111111wS1111111-S1111111vt11111111t71111111pg31111111wA1111111+41111111Zo11111111zy21111111kX11111111eA1111111YD1111111ue11111111kD1111111i51111111l51111111yf21111111jb11111111ip11111111ZE1111111uM1111111fd11111111u41111111v31111111X11111111wB1111111mZ21111111w71111111mg11111111-I1111111ae1111111111111111gQ1111111lT1111111X31111111Xl11111111ok21111111wI1111111-T1111111ta11111111yz11111111vn21111111ea11111111X71111111fB1111111aF1111111iI111111191111111X6111111111111111111md21111111wP1111111be11111111a21111111vp31111111wu21111111jW11111111rv21111111eb11111111-51111111qH1111111yU1111111WA1111111yj11111111j11111111l91111111pH1111111d61111111qD1111111+n11111111nv21111111ZO1111111uQ1111111jW11111111gv21111111vG1111111ad11111111WA1111111fh21111111r+11111111m91111111+X11111111nN1111111Xo21111111ke11111111yG1111111lF1111111pP1111111tN1111111xy11111111YT1111111WA1111111c11111111z21111111mH1111111hF1111111uV1111111WS1111111Xc3111111111111111ZF1111111fN1111111w91111111hS1111111Y-11111111pi11111111bV1111111tc11111111Wn11111111mS1111111vn21111111YC1111111uk11111111tI1111111pH111111111111111li11111111xq11111111tg11111111yf11111111mY51111111sE1111111hD1111111at11111111fI1111111-J1111111v61111111-X11111111ZK1111111lW11111111jD1111111u61111111pS1111111Wg41111111-41111111YA1111111Wy21111111gb11111111pD1111111ch31111111nJ1111111re11111111pO1111111yQ1111111S1111111+41111111ox11111111oG1111111+Z21111111xz21111111zS1111111-S1111111rQ1111111nq1111111171111111pZ11111111nE1111111XO1111111ve11111111wI1111111aM1111111ZV1111111sM1111111pv11111111oa11111111yM1111111e+61111111Yp11111111vG1111111oW11111111tL1111111dV1111111fB1111111vk11111111Xi21111111ZP1111111j71111111jZ21111111dj21111111rS1111111WX11111111bg41111111es11111111fB1111111tX11111111-L1111111st11111111G1111111oM1111111bC1111111g+11111111uQ1111111W11111111pZ11111111er21111111e81111111Y+61111111eB1111111X61111111wi11111111g41111111j11111111ai11111111gZ11111111u91111111WO1111111-4111111191111111zC1111111bF1111111n-11111111nF1111111ms41111111qK1111111fz11111111Xb31111111nv11111111X61111111vS1111111ry11111111df21111111bE1111111fp11111111yS1111111ei11111111vG1111111gw11111111es11111111xN1111111yy11111111sc31111111-21111111wb31111111oa11111111z61111111pA1111111ti41111111vD1111111iQ1111111ZM1111111-c11111111e51111111wy11111111eY11111111X81111111pT1111111lx11111111y11111111cu31111111tW41111111H1111111f21111111sV1111111kY21111111hC1111111eB1111111+11111111x51111111fU1111111XE1111111YN1111111uC1111111fj11111111y11111111i11111111nb11111111yj21111111m31111111dm31111111jQ1111111hj11111111pA1111111jg21111111w91111111hG1111111il31111111lN1111111v71111111-71111111xz21111111aw21111111gI1111111vB1111111-71111111r8111111171111111fB1111111vM1111111-h21111111cX41111111j11111111kT1111111vQ1111111j71111111oa11111111lI1111111Xy21111111m41111111t21111111y71111111fY21111111gA1111111zf31111111xf11111111ZB1111111b51111111z51111111P1111111lb11111111Xk11111111XK1111111bh11111111dW11111111-o21111111Y21111111zk11111111bE11111111111111t11111111xp11111111lX31111111vP1111111pi31111111Xc21111111v51111111x11111111zq21111111xz11111111t11111111a81111111eI1111111Yp11111111kg41111111yC1111111vD1111111uk3111111171111111jp11111111bU1111111nR1111111bd11111111jD1111111x71111111Z71111111lX41111111p41111111Wo31111111a21111111ww11111111aC1111111dK1111111WK1111111c31111111-911111111mg11111111g31111111gQ1111111xL1111111p21111111fJ1111111pA1111111fY11111111gB1111111Xa11111111ei11111111nF1111111px11111111l61111111qS1111111di41111111jJ1111111u71111111pH1111111X61111111n41111111fY2111111191111111fS1111111iT1111111v71111111+P1111111x+11111111wC1111111em11111111dH1111111ee21111111Y71111111xv51111111D1111111pt11111111iL1111111yH1111111gG1111111gL1111111nb21111111ZZ11111111lG1111111f51111111i61111111ue11111111xe41111111f21111111u71111111n21111111e11111111vD1111111sb11111111b51111111z51111111sc21111111xS1111111cG1111111cx31111111v31111111-y11111111+O1111111Yt21111111jQ111111141111111vB1111111fN1111111u81111111hB1111111e51111111u11111111A1111111ei31111111Xk11111111-N1111111tP1111111jQ1111111Yc11111111mC1111111xR1111111-71111111wE1111111oS1111111vT1111111zs11111111vB1111111vS1111111vM111111141111111mz11111111ve11111111nB1111111gv11111111sR1111111j-11111111rD1111111p61111111g21111111e51111111ZR1111111i61111111jD1111111XC1111111e21111111E1111111c71111111-21111111nS1111111xh21111111Ye11111111K1111111a81111111cF1111111+-11111111cd11111111li11111111+w11111111oO1111111p31111111fS1111111Z41111111YP1111111+X1111111141111111e21111111ti21111111v51111111zW11111111lB1111111ZH1111111-P1111111cO1111111m21111111rr31111111n21111111tX11111111pO1111111fN1111111n31111111tB1111111111X61111111+L1111111in11111111W51111111L1111111x71111111ai11111111nX11111111k71111111zj21111111-91111111nU1111111YF1111111nl21111111WJ1111111vB1111111fN1111111ZB1111111v21111111lB1111111f21111111nO1111111dT1111111lY2111111171111111jp11111111bU1111111mX1111111111111111uE1111111fH1111111wa11111111uQ1111111wO1111111WW21111111tA1111111xj21111111sa11111111f21111111ec21111111dK1111111r11111111nL1111111xH1111111tW21111111bi11111111d51111111kD1111111ad11111111XC1111111o21111111v31111111wW21111111-+11111111vW11111111cC1111111oF1111111qA1111111bu11111111oS111111191111111Z21111111-k21111111D1111111fY21111111vS1111111-61111111fY11111111lc11111111zr11111111ei31111111n51111111vB1111111vS1111111vM1111111m91111111tR1111111v31111111pg31111111X61111111z31111111du11111111-A1111111oF1111111jL1111111rD1111111W71111111nX11111111aM1111111Wl21111111f11111111tc11111111Yp11111111nN1111111u11111111n21111111lo21111111qy11111111sb21111111x51111111oB1111111cp21111111h5111111111111111w21111111kL1111111pi11111111Z31111111u91111111v51111111mW11111111o71111111cB1111111ie11111111mD1111111vf11111111ry21111111sS1111111cU1111111iX11111111Wq11111111ZY11111111m51111111kL1111111-O1111111tB1111111rQ1111111111cS111111131111111v31111111d71111111vp1111111141111111p61111111yB1111111nA1111111ak21111111eW11111111+k11111111oW11111111-g11111111cG1111111zj11111111jp11111111mT1111111E1111111YB1111111fS1111111nK1111111r11111111oV1111111Y11111111x71111111rg31111111e11111111nI1111111u71111111n51111111vB1111111v61111111vL1111111vM1111111ts11111111lG1111111jP1111111cX11111111o51111111qH1111111oF1111111tW11111111hT111111151111111a41111111u41111111pN1111111e11111111WA1111111s31111111eH1111111tm11111111el11111111kJ1111111vS1111111pZ21111111nN1111111XJ1111111tB1111111yj21111111c3111111191111111xY11111111bG1111111n31111111wM1111111cH111111151111111pQ1111111sL1111111vS1111111YK1111111xK1111111tB1111111yQ1111111WA1111111fU1111111v51111111dM1111111+51111111sB1111111vp11111111nO1111111wf31111111v311111111111111rc11111111j31111111pP1111111-b11111111sY21111111aP1111111x31111111h-11111111zH1111111f31111111vu21111111c11111111ij11111111l11111111z81111111e31111111uU1111111nF1111111ve21111111vY31111111Z11111111tg11111111oA1111111mg11111111ts11111111zJ1111111uD1111111cn21111111fC1111111XC1111111q911111111111111va11111111nI1111111xr11111111f41111111rS1111111pe11111111p81111111fH1111111uV1111111ej11111111h41111111yh21111111a21111111wO1111111W51111111il11111111-A1111111Xe11111111uB1111111tA1111111yS1111111vT1111111od11111111bn1111111191111111iI1111111iK1111111ch11111111zo41111111bc21111111Xn11111111o51111111-41111111f41111111gR1111111sw11111111ym11111111qY21111111jZ21111111v31111111YD1111111A1111111rG1111111WW5111111151111111wa11111111fH1111111jk21111111ym11111111+L1111111q61111111uZ11111111lO1111111dP1111111ka11111111cH1111111iW21111111gX11111111yz1111111121111111111u81111111de21111111iG1111111+N1111111hI1111111pa11111111uM1111111nQ1111111eT1111111X31111111B1111111rq21111111y21111111np21111111oT1111111-a11111111H1111111E1111111YB1111111fn21111111yM1111111iW11111111m11111111s11111111pa11111111jM111111141111111W41111111nE1111111fP1111111vp11111111vT1111111wI1111111+11111111tq11111111ZW11111111p11111111pV1111111L1111111ZV1111111H1111111kk21111111s31111111jX11111111rS1111111x31111111x+11111111h41111111YD1111111uZ11111111a51111111yB1111111nA1111111pE1111111wm11111111XC1111111mk11111111tS1111111mm11111111e61111111pY11111111pW11111111sL1111111s31111111yj2111111161111111lf21111111Zh21111111Wn21111111mP1111111fA1111111fI1111111zs11111111pB1111111vM1111111y31111111mS1111111vn21111111or21111111c81111111p11111111or11111111kD1111111rG1111111lD1111111Xk21111111XO1111111nQ1111111YH1111111ss11111111dY11111111jE1111111id11111111gY11111111j91111111kD1111111c31111111eu11111111vx11111111111dU1111111-J1111111vw11111111c21111111gG1111111xH1111111wh11111111YX11111111fm11111111lJ1111111Yb11111111+c11111111bX11111111jn11111111et11111111iI1111111Y21111111g81111111uW11111111cH1111111pY11111111fs11111111gF1111111bt11111111cb11111111dI1111111X11111111XC1111111kD1111111Y71111111Xh11111111aV1111111wH1111111ib31111111b81111111ff11111111cH1111111jb11111111vX11111111iu21111111jM1111111s31111111p-11111111Ym21111111ou11111111lB1111111Yp11111111go11111111fm11111111iF1111111iU1111111w21111111om11111111-B1111111-R111111191111111a61111111s31111111yj21111111oU1111111tg11111111dF1111111111151111111yz11111111gq21111111e51111111jw11111111i51111111-M1111111p51111111vx11111111nG1111111hY21111111in11111111q6111111171111111fP1111111xO1111111zc21111111jZ21111111pH1111111eB1111111pu21111111lL1111111mH1111111rE1111111zP1111111ff11111111pP1111111bP1111111aG1111111ms11111111jf11111111ZZ31111111zo11111111-R1111111ZZ11111111jX11111111tW11111111zP1111111111cf11111111dj21111111nH1111111at21111111mH1111111hF1111111fk11111111iF1111111rH1111111c81111111xh11111111hT111111191111111Wi11111111bX11111111yB1111111gb11111111sZ31111111pA1111111v-21111111gp11111111gA1111111tJ1111111d51111111pD1111111bw11111111cJ1111111Xh11111111E1111111pA1111111ZB1111111iQ1111111yp11111111-I1111111zb41111111eo21111111e21111111V111111141111111n-11111111qR1111111zL1111111pe21111111-c11111111fk11111111-w21111111T11111111111eD1111111i41111111li31111111iG1111111k31111111pc11111111wE1111111XA1111111oS1111111dQ1111111dY11111111vo11111111mQ111111151111111+91111111pS1111111xR1111111oF1111111cV1111111cW11111111g-31111111bo11111111fm11111111iF1111111r71111111eb11111111xa11111111be11111111nA1111111dI1111111Z51111111Z11111111il11111111pv11111111aL1111111gc11111111ei11111111x11111111fj21111111jb11111111eQ1111111g71111111X31111111iE1111111fk11111111ZI1111111cO1111111Yr31111111f51111111m41111111-41111111xb11111111-b11111111eS1111111aA1111111YN1111111sZ31111111ri11111111bQ1111111q61111111nH11111111111111t11111111x51111111vW11111111Z11111111l21111111-q11111111hA1111111kB1111111gf11111111bw11111111bT1111111mW11111111ch11111111fc4111111191111111-21111111wj11111111u91111111rM1111111z91111111vc11111111fI1111111XA1111111zi1111111171111111fP1111111r51111111v-11111111pQ1111111Yp11111111zL1111111ba11111111fz111111111111111ZC1111111iv31111111lo21111111d31111111u41111111l+21111111ik21111111kp11111111xz11111111Y21111111mQ1111111og11111111X11111111n+31111111XK1111111eM1111111fk11111111oq21111111+N111111141111111gf11111111-81111111f51111111g71111111sp11111111rc21111111tH1111111We31111111xI1111111kV1111111mI1111111a41111111nH1111111lh11111111nZ21111111nB1111111jD1111111mc11111111oA1111111uC1111111fa11111111cT1111111iM1111111es31111111ya11111111sF1111111kU1111111aK1111111YH1111111uH1111111wF1111111qn11111111pr11111111vA1111111zt11111111-K1111111tj11111111q11111111mc11111111ZF1111111WM1111111uK1111111YD1111111Wm11111111dH1111111ZL1111111oe11111111XC1111111nr21111111be11111111a21111111-a11111111dQ1111111kr11111111XI1111111gD1111111iQ1111111i21111111oQ1111111+b11111111xo11111111y71111111iG1111111pi11111111X11111111ko11111111r71111111Wa21111111-A1111111x81111111qD1111111aN1111111ee21111111fP11111111x51111111fC1111111pL1111111l21111111oQ1111111ua11111111ti21111111vB1111111fS1111111fN1111111mW11111111g71111111po21111111hb21111111u71111111mb21111111ob21111111uU1111111gD1111111WA1111111fa11111111nG1111111YM1111111uC1111111lS1111111-V1111111tI1111111ru31111111XS111111141111111eA1111111hF1111111dI1111111he31111111b21111111aY21111111rf11111111s61111111vG1111111F1111111gn11111111mK1111111v51111111x11111111zD1111111xH1111111ni21111111-d11111111a81111111e21111111XC1111111og11111111ug11111111tg11111111aY21111111nB1111111jD1111111oF1111111h91111111XI1111111nZ21111111n11111111f11111111oD1111111Ww41111111vm11111111il11111111yq21111111xg11111111XF1111111o51111111mW11111111v-11111111f91111111wR1111111uZ41111111wj1111111111111111mY51111111la11111111ae11111111e+11111111fi11111111s41111111bm11111111eW11111111YD1111111sX21111111q91111111cg11111111vq11111111cn11111111c81111111pK1111111t31111111w51111111Xk11111111vX31111111be11111111a21111111-I1111111pW31111111wO1111111vB1111111uj11111111w51111111yX11111111+51111111kI1111111-R1111111z91111111fv11111111sb11111111ai11111111xY21111111t21111111nB1111111df11111111ha31111111dM1111111qS1111111io31111111cv11111111XS1111111bQ1111111YF1111111pg31111111M1111111b21111111uY41111111aM1111111sc21111111Q1111111oF1111111tZ2111111111111111wo11111111nt41111111ua11111111tu21111111vp11111111ZJ1111111-9111111191111111xY11111111hy11111111-E1111111ox11111111mD1111111v51111111fe31111111Xk11111111w61111111ub21111111vK1111111XP1111111lH1111111-q21111111cJ1111111c31111111fS1111111Z41111111vB1111111dl1111111141111111W41111111Xe11111111d81111111fQ1111111zp41111111uD1111111wO1111111vD1111111t+31111111-71111111n31111111XD1111111XF1111111lt11111111x71111111h41111111nU1111111o61111111qY21111111m91111111sv11111111XS1111111vr1111111171111111fC1111111mR1111111i21111111-T1111111ZO1111111-g11111111x71111111B1111111mX11111111qz11111111zr11111111nN1111111tt21111111xk11111111yE1111111nA1111111sz31111111bV1111111wV1111111zt11111111Xy11111111n+11111111oJ1111111-p31111111-r31111111iG11111111111111fg11111111lI1111111fm51111111i41111111gI1111111-J1111111-z21111111p11111111Zc11111111fZ11111111fH1111111jk21111111t31111111ZZ2111111131111111Xt31111111w91111111WC1111111-41111111iY11111111vT1111111j-21111111a51111111zB1111111pw11111111z51111111vz11111111tM1111111Xp11111111rf11111111N1111111-q21111111od11111111cD1111111h51111111wu21111111sT1111111a+11111111k11111111iS1111111ZY11111111W51111111u91111111fw11111111pk31111111kp31111111xR1111111WN1111111n31111111W51111111w71111111oW11111111tL1111111YO1111111sT1111111pc51111111g51111111Wi11111111YP1111111ct2111111191111111yd11111111j81111111im21111111ZJ1111111eX51111111aT1111111qj11111111j-11111111ii11111111lf21111111cJ1111111c31111111za11111111l71111111la11111111ZF1111111ZI1111111lB1111111-K1111111jT1111111bh11111111jf21111111ru11111111v-1111111191111111zC1111111bF1111111nO1111111pU1111111-71111111n31111111XA1111111Xd2111111191111111pE1111111be11111111sK1111111w11111111fH1111111t51111111XL1111111rd21111111bK1111111x91111111-J1111111c81111111cN1111111lH1111111sB1111111aF1111111XV1111111wV1111111mW11111111111171111111ve21111111hh21111111r-11111111n31111111XD1111111Xe21111111n61111111gh11111111v71111111g61111111v31111111uo11111111z51111111yo21111111fb21111111-W11111111p+21111111oh31111111cT1111111yN11111111111111t1111111141111111fz11111111fA1111111WY11111111lu11111111fC1111111jw11111111b51111111je21111111lc21111111-b11111111yI1111111mb21111111t11111111+Y11111111m51111111-a11111111wB1111111YO1111111dW211111117111111191111111XA1111111nn11111111fO1111111jY11111111fw11111111e+11111111fK1111111ia11111111dR1111111fU1111111l91111111sN1111111d-21111111sF1111111xW11111111-k21111111nA1111111-51111111tM1111111rL1111111-d21111111ru11111111uQ1111111s31111111fD1111111jJ1111111fH1111111fB1111111eu11111111zs11111111cb11111111-D1111111v71111111cv11111111y31111111dC1111111Xd21111111iX11111111Xr11111111u61111111wV1111111n31111111s31111111fD1111111v-11111111C1111111+d11111111et11111111i31111111111qD1111111hd11111111f21111111YP1111111Wa11111111fA1111111rW41111111cW11111111zT1111111ve21111111oJ1111111z61111111li21111111Yr31111111ei11111111dg31111111zq41111111eJ1111111c91111111jX11111111lB1111111fK1111111tc11111111bi11111111jX11111111nC1111111yQ1111111XQ1111111od11111111v21111111bg1111111191111111xc11111111g11111111se11111111z21111111e51111111f21111111wt11111111111b51111111+71111111bF111111151111111hj11111111+2111111161111111v31111111x11111111jZ21111111ZB1111111fE1111111jk21111111xH1111111w21111111a21111111zJ1111111Xp11111111XM1111111cI1111111gB1111111am11111111k3111111141111111f11111111XA1111111qW11111111sG1111111sd11111111pA1111111bS1111111rO1111111kD1111111aP1111111n31111111XA1111111nd21111111f31111111l91111111mM1111111cm41111111111111ta11111111v31111111rg21111111Wi11111111u61111111ve11111111nB1111111Yv11111111kN1111111y-111111111io11111111cW31111111-J1111111-a41111111q61111111hR1111111m51111111bh31111111iS1111111WA1111111YP1111111gs21111111mV1111111uB1111111Y21111111cj11111111aD1111111X91111111W61111111Z41111111z61111111pE1111111XH1111111-c11111111lY2111111171111111l21111111YD1111111Wa11111111f21111111V1111111fT1111111pU1111111d31111111rs21111111iX11111111rl11111111v31111111cf11111111iM1111111gS1111111t31111111vI1111111Xc21111111rM1111111xW11111111xS1111111v31111111f11111111XA1111111XR1111111z61111111nA1111111j41111111-u11111111zW11111111L1111111mE1111111cY21111111z21111111kY11111111m91111111jJ1111111111oS11111111111eF1111111jX11111111om11111111be1111111191111111XA1111111u51111111rj11111111jq21111111dB1111111q3111111111hF1111111yW11111111jD1111111+E1111111111111151111111sJ1111111xI1111111hj11111111-f11111111pL1111111111l61111111iO1111111al11111111mW11111111fN1111111ow21111111vp11111111m71111111dj21111111iG1111111Wh21111111fZ11111111pL1111111up11111111fH11111111111111nQ1111111XE1111111nw11111111X91111111uL1111111wo11111111wL1111111v31111111+v11111111pE1111111Z11111111be51111111z21111111f61111111e71111111+P1111111aG1111111v31111111mc11111111111s31111111vQ1111111va11111111pY11111111w91111111qV1111111fT1111111nO1111111bg11111111hd11111111gc11111111s31111111fk21111111uO1111111ic11111111h31111111v31111111x51111111pj11111111-H1111111tA1111111eN1111111a21111111tO1111111xq11111111fA1111111A1111111Xe11111111kB1111111-K1111111c-11111111zf11111111rf21111111zA111111151111111XY11111111+11111111h21111111nF1111111fh21111111lr11111111y-11111111XM1111111mB1111111-b3111111141111111ei11111111qD1111111d5111111111111111eW11111111-I1111111rc21111111lB1111111YH1111111y31111111sT1111111Xq21111111sU1111111eD1111111i41111111wE1111111e21111111ZQ11111111111111ky11111111XO1111111qr11111111XA111111111111111eS1111111v31111111gR1111111wS111111151111111yz11111111jF1111111bo21111111WW11111111fA1111111sL1111111r11111111cD1111111Z51111111v31111111YD1111111gA1111111iF1111111bV1111111u11111111dr21111111nE1111111nN1111111Zg11111111ZC1111111br21111111jb11111111-w21111111ZQ1111111rA1111111z51111111zF111111141111111zP1111111Yn11111111x-21111111-51111111h41111111bI1111111rL1111111gr11111111mg11111111li11111111mE1111111iu11111111p91111111l11111111XY11111111-U1111111ei11111111lE1111111yB1111111q61111111s31111111v-21111111h41111111XM1111111+Y11111111Y91111111fN1111111X31111111x51111111ZY11111111l21111111i31111111dD1111111bg11111111a4111111111111111nZ21111111k91111111i51111111lv11111111C1111111WA1111111yJ1111111m11111111-B1111111gb11111111v31111111mg11111111Yc11111111kG1111111x81111111xA1111111uD1111111u31111111Xm11111111rM1111111fN1111111cH11111111111111fQ1111111XA111111111111111YD1111111mk11111111lm21111111C1111111WA1111111pL1111111-h21111111lU1111111pZ11111111vZ11111111o61111111mo11111111fX21111111yo11111111tW11111111yE1111111sa31111111ut41111111pF1111111z21111111xH1111111wx11111111m31111111vq11111111XE1111111lo11111111S1111111XO1111111")
private def letterBits : Nat := (k2bitmap% 3 "012413111121213561231113132111111211162611131112121312632131131212111213531212521162211612112113114351262121871313611113122121121211212611331231111311662142211211112215613422111621212612112112112113121212541132311211311111116112122222313166113111311124241116111321123111321111116211111111411111313125912211213211111161315111212314111612111111312132141116511412213212135312111125223111126124522111112213631123213122356251113123111121362321131211212131263211111141112111213637212111111125612214115312121261113112312132411152746111112211611113314111321111116623122411121362211342131122136241211222321213621111113261151254116211111141111116311142211122356322121122121112561113335113112111622161322235622162211212131254223322241111116223261122131361251117351261323521221411161112141111131111411162121323131112156311121651125632111211421235622342111113221362612111111211221361213311323315631212A111121361312123431212126121222332111111211163233521111256511211234111213612331416212126234113111223553231116241121116125411613561113312112222111112636311123212136424322422136164323115126141211111111411313521321144223111262124123322131254111151211411111126133132111111313126122211114123141115811111111224111111612412131131111661132311115712621531213111215631353511255215111121131121111111632214111121111256122311213211111121116131241221211512641212111341112136223422221122136321232112321213611322312121131212617111112331166161111331131312641121111111242213641111233222121355541122411111162132223111112131263111211111111212356214132121211116613211211135212125211261112542115311111211212121111221162214411113112563121112211121111256122374111411162241421513136112622121111111211161143121123111411161311123213314111632224112422136142212422315621124514113135322112212111122121116313241112123561211321131211312126111211111241221111112621132211131131312622271111421562111213211121221562111151123221312621252511121312612122133411141115361212141311112617112112231411161111121221113224111612421151123156422212221211121355411243221211162111221212114356222348131353221114221131111111611121221113424111631121312232221362132133221122136111122723211111261311312111211123136128323316622132121123135644132213212136231151111112111213615326121512621213314413136228131112215562212211232111111624312211121112561227322112156122821113512622213411121122136311222463562121121121222213126122121113111221411159232B126211512112121111661141132124241116312111212121322135611122221516543211221431121116321121222121112562131121121114215611112111121211212112126331111231112111213523A11231211111613211111321221411162113121114121512541112113112113111111162132212121211116611231121112424111611171241212121262424111112112213638411321213612715311512623112311232221361146121321411163112221311132213611112141112141112111541111113312113111126312414111211121361131221522211111263331212111111125633131111123111213621333213111215631222113511256142111122131111661911421112156221242224215612131B712642321311321213612212311321111112111615611223141116111322114112211111262111252231151262221171122131352321133213111221155321117226621112312112311313623523635621121213211311256611113122221213626227222136211433131112156258511256112311221312231363131111142123561112112332111111121116412171112212136311122114142156231211221111112131261212121113233156131111113431212126121131133211111121116121161455126113122132212265441121312131121116122351222315615122323115126113117212111411161135231111131212561161212211111126311131146356121211112112331312631221112111212355123351127121161512413111213126332512211112562421121211221313621122124221111213621121113221121512711112121211212212136211321471313641413221211121362131123211121512621232111211112215616216223156214122111114356253111111212356111521223131662211251111311256217711121312523122185221161122312212111111121116152214211123136223121113111221562314111813136121313153121212614111224223156135411111351261122123121142121261211121111312113121261111242412211111126211211311131131312611111334111321111116211111112211121221561214112411311662121312511121312541111211211111141111116381122132213633112214121112136142233111211313622111211221121213126122427351262213581313621241312121111653221111321223111126142411111111112213611111316232111112631111112141421562214112111113221362311112311122356421522132121362331111142213136123211141131212126111221131122221111126412111124121112135611122211232111111621311141211215126112111216141112111631131221122213136122243113111166112431115712621122221121211116632121111223111121365111723111213611211112411123166311312321223564173113212136211131312411512711111212211212212136344113411121363132241113221361511211112231411163131111211232121363131222212111256143131311111215611242212121131212614222331131312611422242221111126122116111112213126131141321221411155211231122411111164111221132111125621121111111412151265213212222121354112111122124112111614324151355211211211111254211621421113231131353212112113112131112631111312111211112562243121111112131262331311111211221363332411321213621211422411512671151111221213631111131311132213532261111123111111161124111522211111263142311242213628563562111217141131361411211211621212621413112141125613612213111166211112222111113131261212111A712612111423411141116132162123141116112121731111112111636141111111125585111322411161713121143553131142111211112211623131236356413121121222121363113111152213136111112311112321111112622111111421111213126124113111211123136121113214551261421216121512623211111112513135411111152111221211161221121321113512622112611121122136112325212111411163211111211221235651133212221213619113222221362224222111121312623232121122131362111162211215126233121122211125634113122132213521311121221214221161312322211311662741251313641122322121112136121321322221411161111111231211212112126213131432213126241121211112121312614511111111351262131111211111435534341121131111111611212311112424111611131132412121212625144142156113221212132141116231111211222112213614311142111231364111123412111213611111131111121411121116222111111131112215631121341112111213611112112111111151662122211212112151261322511111351264331423111213631342413221368511212212136114312213221111126141114311121131351322122322114211652221112411121362211211511221313523112111321311122115622243121111112617321123113136211211111313111215622413111114215623415511256132123212211116547112113411111154311121112211311112612111212132331561211121222112712641231131111111256331221141322136117432111111211162114113251356612113111122121362311311142213136121132131322111112614122132311512611141261411121116311414232221361211112311233131264131123242213636111531112136221221142311313643913212136311114321223561113261512121262111115124115126111112141242266232112111114112563353111111112561411513111112156115115131111112111632314321235631112225221313623331111121235651111221222212135331111312112111122116422183111213621311211323113135621112112213112111531811311213111262141113111131125622221212111111213126111418321111112621211321112112215611212113212111111121115131431147121153214311111231111111622112113132111121361321542231564412221222121362121162153561111121441221111112632131121221111256222111212211112131261513121112122156121143411311662113113511121312613911311231362511112125131362211111138131361493135125311251452121116111111171213211111162322131111212131264111411212221213641121331311112136113121125117125321112421223111126213442111121312613511111111111122136121114111231313125B523211111261114112321324111622611112513135521521123211111161211112142142121262111133231351262111161121211116622234222235613112221431212126231141122211125632712213221352311112211216221161311121222113116612121123222214111651151124111213622132211212121312611123212125111211162111112417212125352222124112111613A15135615212232314111632251413221363221214113212136413312121211121362111111412221111655662113111126242111131113221361231421111271261211131413221111126231211121212121312611214252221111126212111212121121512631112432211125613212412121151261141121141231662212313111311313632212513111121364112313242213612314422214111612813112123136212311111214112561321132213111166422215132121364212114231112136312122241322136121111397126141121211231122136111511531111112111613214113112213126113322213221111125611134312111111253121211221112111122116223113363562311211121113113136411111123131111213611631223111411161211211612113121259311123211111126211231313113131264141163111213621221211161151262112133251356111124152131121116115121145512625112211141125652121311112212135421111142232662221B221312612112121121311111121115341342111221211161415111721212611213242121114111542222131112312126322111742213624132521111213613111131131123156332211531112136222124111535613312213231411164311611111112561621222112151261121221114321111112622711111411256111113133331112111632423111111112552312211571111261139131111112111621114333112313618131721212637254221362611252213136212112311111435621241115413135322612112111122116263211112111256151111123231411161113111732111111262113212111211221561222411111122141116135242111231363151132121112561232823116621243113222213621111111111231351261111111411111151665211313222121361313111122122141116123112331421212631211121112212356131211131111135126263111214215621122144121512622412411111213125221211132221422116241132111121122136311121121215131354211331131121121263132314121112136132211231112113136214112162213126325141322213614135313512582512132111111534541322121116231112311112121312621512121211221562214131111121512611233251171261311222212211116611124151121211212542113111122113111126114412211271261112632132411164113321212111213622223114221313622158221312622423121212131262111131332111215611122914111211161212271321411161115113311221111125221121161111242116221352222356122111111122123166111142211121321111116211114112213135621121152221111661531212411512591121242266131115111112712613231213111112156314331112111256432311241112136211111221112112213126221121121121212131262233221113113136131241211122141116341313131111213623112112121421562121141323113135532311221311211153131211113112131112624111112211221313633812132213612122331241166251312611256212112121611512616113122211116552316211311112612112211112121111112111612222221111271262411111422235513121111111471211532111122111112311111116312153132221362133413211112136261332211125613121512121151262211121131113113136211231321535632111115131111213625121111214215611312318121212635121324221353212341131111221163221313222131361222224222141116123321311212313621321123111122156413111513212136312111146112561321213113112313612211114212111111211166224222212136222214311122156322224132221361552172121263411215422136333111121222121362212151111121512643213112311121361142121223111411162122162111121312623113111111535614212332314111611111411521311211162221131112513136111111111212112122661111222111211132111111611421521421212621156311231361352111721212622436222213711114113121221213631674221361111122232111131212622227111112131261413312212135623221252111121361241121131123156221215111535661122311122121361321111213231411161233111153512622231111222111255321142121521211162631121513136111111153331112111612123412311141116123213221131166121111622221411162115321121221562111124331123136111172125111211161233234131312623211111111112235621212211541313624212211112111256311211212212235534211326211111161221122111111221411162212112722131262222113211112215531223121411111221161131141412316612221113314212126316412321213611331115511121115C111112321111116321221132221313525111511162211621121241111211116631112212413221355311231224111111613113111131122131261128213221111126213311113131356212616221312631235111211125631122141121111255522111431211111126213141212112215613112132111221411161113221131113211111163223111122111125542211212113411111163311213121322135121124311414121162122141111121111662111125251356354212121112136211211221214113136232131121121213126514111223111213617233211121561211422241114111711112133121221213621121161131122136241212112142156111313331122111112521D111124211632151531112136121241122123166311213361125612122121261212125352132131111221161111221121112132111111611111111513113112111622212111111141125631121111121112235612132112212111111211161131121413111111211161613111211221312632118132221362211131211111215126911111111122121362231212121421562311773562251111151111213532122121211211112211552111112111232661211312312411662411121261125621175211121562113122161151261112113632111111262111313111211221565112434111213612111112111212111111211155321211211231212612221116231165641111511114111621211122113222213623141422235631122331322213625232735522111132222142211542214341311112621223231111221565222131112212136322221111121111256115121212121114111537113121131111111611221212224241116152211222311661331243135126411213111242213563241213211111162121311111211215126121411112252121261121345117126141232513131263121121112111211121361211343331411161224244111411161112112113213241116111113111112111321111116221332211112215613372231166431211132221213611332131611121116222212622221362213161111121312613441221213556111313431121116315123222131355213111511211212622111111322223561223211153512616131221313562431131112121312531192116221162421211215131354214312322121116121135123111411162112511113111215621333112121213126121112111121611121116226111111122356143121112311512612112225331661112412311132111111621211311111112111166142321222111165512117211311112612142121111271263314121111111125622113112313135614321232221312531211211214111112211612511312121151262132123111311313631111121622131363121261311112136112311111812121263123141232121353156113111122116122212113112123136561224111213621112151111211116622111114213112213611434132112155516312241111116311111222111223562421321121235621232111313135611131113511311211163113611121112562183111311256311111241121111256312223122123561122111112112111111121116124521112214111611314112231114111621111118111112156322111131213221354112221121311112211631131A1111213613331232231552221372312111116111111111252131121116441112341112136211121112121411313634113111232121364211232242213611112112123122111111252111122222143221161321121111721212621211111124111213126121112322411141115712111111224111111631211942213624211112735621123231242156224135211112136213512131112156312243511256122231113112315621511311153561311123132314111622115A13136321151111211112561211241261212125341123213111122116122131213211111121115314141215212111573123331112111615311112331166161112331123136113221413131661222121341313126221211131522213641222211231112136223257356211251541313613123111352121262314121111211125611131111152122662112325211121561221941114111612122211111112214111612513213314111611142131111111312126211131423311661213243142121271111261111122121363122141112123554211113341311112524113411162211651113131112212135342213121131111111611212122224241116212112111622131255231243221211163311121121132121363111113422111256116222161112111625332111322135421211112721111116112112314511121116134122513131261226132221411164211211413212136311211111121112111213533213411321121261122311113222111112612413323316622114121123135613311613111166221121222111122156148321112156343123121112561211223167126113121113161112111621141112122221312621111211411311221361112125311221111125531121343112111611324212424111521412151111242116121121312212316572113131131121116225111111231355311234211622116211142111131112156143111111211221312632221231112111213532121212311141111116221242121421562221112111511112136212512121211116614114111231151261112122231113211111155111222111232661181312411661182111113121212623113112611256114141121211111121115513131121123121261121111181131121116223141211212131255221121111341111116221133121112151262622313222135231111211521121211162131113213111215631151135112562114431111221562137213112213631421171111213622112322242156421112131132121361217113211111121116251112211122356212221112111435615114112231411162325211212356211112422311512611121651131121116213323111311256121142122521212611211412112111111121116141311112211123136244272221368242411121361111434311114111631111C111121361211111112333141116132121123223156421312341112136131631111351261126132212266327111232121362111131122331165A2112111321111116333223121112561314142231166211241241112131261132122311111312126221141622221356212111112241111116214111412112215631111111146356321121115121112136132111121221213561321111231111313126311411211121235613331235212125511231151121121261217115351262162A131363132311112111125641112231212111213541315123221211161313151331411161432111233116621223321112151263322111112422136113111241313166152116223156321121111112221313611255312121212622211311111122356116215331661311121111352121255111231522411161111312121121321111116111313213141112111621412711121312612156411141116123152133141116137232221312622111212121112151253112212214111112211623111211181313611213512132411161731341151263112115123212136171131111211116621151126115126131214223316551112113122411111162224211123135621171131313562331111322235621222422311313532121631111265513224322121116241711211112563215112113212136212311211222213126241213211132213621221113121211116621224121221122136252214142156112132111322211111255121422121211212612311123233166216112112313561623121411313641112112412111213632123113122356131A13111166123111111133313126121111141671261151111224111411163111322112221313621121312122221312612213212122112156211121213124215611131122223214111611311222124241116315111223111121361171112612121253311621311112211641214311321213614211111221211512692211212212136352231222121363122124111322136142311112231411162131122112111121312632111223111211121361135242221111126445322212136214241522213631431111222131352323222123121111162221143111112131262213247356223113225131352422121145221163321523111121361112112252122662222412242156411A21111256211432241151262512321513136121212311231114111611123141111111312126328312111256251256356112124213331561341112116212126125111212113116631114922213621216213111215631113111351125541213234131111261922111113131262151222242156121232113211111121116131352123141116212111211211143553315312113111111161713223115126111452242411161323251123156211123212111111221361513111116212126134211122111231354123212721111116131512513131262341272221362522112111211121361412131212314111613113231111351261122311322122662211132144131363211121113122356312123211121112562144112111215126311311713221361131111123111113121261122323161112111644232122212136131111123111221411163131211512111213631112212111212355512311343112111611314121132211111262221122221111213126323211212132213531112123211622116251141251313621111112111113111215621211213211121512621232143221312612421123212215614236223155413123121321121262111321451356112226312121212614212111111113512613231111123115126114114111113121212624154142156111222121314111211162131111711121312641113621111256223221122211221363433412111213632444311121362211211113322131262231111118131355113211133211111261521213411512622312221141125641611112311121361132141113111111211154132342321111116212221321311221362113414211121566711212212136126123113121212611221131411221111126225122112123553221131311211112211535113311114111111611113212511311211162121115223113136212212131113112561112223133211111126312331112221313611141321121111111211162116312121111663241132311112136222331111142156513151112212136111121111143111141116243191111213632312114132213613112122322315542111125111221211161221221411312121261211141313221111125822231221111112612214111333131264211121121111111256211121324111213126263211222131363112111423222136131112331111313125213322213121211111631222112231111213623332111142156221121114231131362131121A131361411113113135126411111331132121363321123122212136311244111322136141121111122314111613711233116621221112112111121312622121311211112215611313124222111112611221713131661122211111111211312126316222322213614311211162121262217225131352411122114522116123212113521212641483111213633121242123562111541111131312613511112123141116122131221331411163132121312235624111156356132131211621212642322212221213611211111112215512612313121211311661112221141113211111162212221221111213126216111221212131261531221111131312613112142123141116111122121111112111411162412112125131362252221121213125494322121116131231735125712153224111631321111211321213615122132211116621111121212111111221355211112132113111126231214211132213612212114111271262115111212211221361118113222111112612211313233166351252111125621311122112313562621311122356215111111111311313613111215131111662152233221312613A3121512621111111323135126413111112111111125631111371322136114211216712621111232122221312612131211212211215611251121132211111261112213121422661272143121212643111111341112136232222222112213633212211232121362121211143221312621111211145135563511224111111611111211111132131121115813111111212112125231212122123121111161411111111111113512632344212356121333121121131362322341421563172111211112561323112431212126321241413221363131221442213654111221321213622211311222112213633121341211121361211111114132211111262312111242111121363212543111213611311121111113214111622111431153553111611111711111162251121212121312634151124221362121315141131362221111221141125623134111142156113111131113111111211161A2231123136212512224215612211534111411165441121221213621121412111435633141221211125611121114133211111126141112421221411163131121223222136214313111221313622411112111311313634212313111121361316112211123136121111261211312126231111372221362112111131311313126221341111142156412111163111213612142231111112156122112115142121254125511122121116241222111411256124121311113512611212112322122661153221233156121111311213111111211152612113111213111261122123311111312126284232221363112415121112136212142113113131262143142311313613261131351253111211121312311111116112112111143211111126112131435111211162112214211121512616111317212125411261213211212634122542213611212111431212121254121331121131111111611315111242411161422112323141116111141313141112111652131221321213631311113212111256121211141212316632131141112111213616211123135126411222121111111256131131112212214111614141134115125411212121221124111641332212221213621114441215126221111312211112131261513222112213126213221122121213126232421111211221361421431212215632511221211125623212121251313533232311114111111621122113223113136472221211121362322131611256134152122141116142131322111165511421321131111261152331211111121116121334111271262123123131112156311226511256321411421235611122111511212112126311112211111121122136131534312121261213333211111121116213131111111311313573113123211111261212541131212126232212131112215621111113323115126221212822131261213131133313126222431212121312551222112123211111162411111211222131361211A13214111631115122311112136111211112121422661233121431212126211126222111166321333122212136125411111271262113231121111213126112113211111211312125B1113213112111622222221113113136331413131111213631122111111121235622111212225131352321511452211623221122112213136222214111131125613224112231166314131413221362214211422221354133211412111111263121111214422136113122221211111112111611444132211111262233124211112136214223115355221419121211111533614341111116151111242231561311232116212126241311112142156121213113121131212612212321211311661112131241221111112621211112111311313126153222311231363112214611256142113211111313126213222511121312612343212314111531121314124112126121324212111111211162214431112215643312221211121361111211812131562241481313632121241322213615113217212125612163224111615213121111112213633122154221362211161111121512611517121131212672412222121362111143131131312637163111213622421111115356141133323141116234321111112131261213121514212126232132111411256511232213212136231241311122156115211121311111121116113722551262113116311231362111114311121111661321214312151262429132213611211211123121114111611221112211322111112621212112112121111662121334131356411111131221111256111431143211111126322111222121112561121116351112111621131132112122156211232432213126132311321221411161532451355631111111112121121262116111412151262551111121122136311112212212235641123411321213622112111112221122136312111213111322136311513212111256221112272213126111122142211712631311134311121361211171212316611221411111321411161132315222111112612111223161212126151121123135125332314131111221161252112212214111622111232114112556212211111324111621111254121512611313115511121115813111112321111116316113222131361122132111311111121116144112213111166142212221122131262311222111121122136121F712641221111221322136222213117355314311311211112211623111231611256111122112133211111126131231121111211313624222363562123331112213136114114312111111211166313122221213622111111211111421563212211112211112561111651121211212621211511111211116623221221111112131253171237111111541122115111221211161133421233156221413121212131262411623222137111111431212212136121113613214111623311211214215634612211112562521212112213136311114361125613122121131351262111112422211116612122111221211111121116121111341112115126123213111112712613231813131264221132212111213631471322213611411111212121231364132111321111256215212111112151262213112211131131363222213131111213621721111143562311121221122131361313131122311661125111111611121116221123114222213531221131121121311127111111341111221213616314211123136226111311122155311211124116221153139112311111116141214111113512624213273562121512212121312611413121212111411161341123121221564112311221322136334214121112136412115111111112562211253111221561141211131112315614511222311661421122172121262121111111112112151261341111322111166322131542213544141321131111261211361112712545231431112111622221111111153561332133231411162121231111113113135621123123211111254411321121124111613522224131362111A3112313616223111211116621311341311221362133412112151261121211161411121115452111212321111116322231122123562114441313563131112322213136111211132411311211161111213112142266519231112136122211314312121263121223212235621121231241151262213131112211125621117211212215626416111121361171112161112111625421111212131264121121132111125571131132131121116115222112221411165621222212136221111111132311313621142111111121111662311412111111213126251312212235631111231442213695111122121363233121111111125622133242111121362211111112313135621413722131252211581212111116116113161212125331121141311112211625316221313611242155111211157111211111232111111614133333116633221212211112561421212231123136221251173564112114111111112561245452121266221111241112135631611122111112521141311121112421163115312212356421221121222121363121211152213135512251312111111261691111121561133115121131212612233211331411161615131131312631411111122111125622113142111121312541112121121311112211642231311111112561211245142121254162121341111116234111112513136113112122255125712324112112126112113116411663213121122123562311321121421562341112735642333242213611133223121114111651316132121362522361125551141233221211161121111322112131563631221322136121123122121111112111611133133511121115227341111311126132112222113116613132813131263343321235631221613222136122222111233166244121111212131262138123135711121131212122121362132111211111215125231422112141111111611222211111611121116211131522221312631111133212111256211113423311661152131212316621111135211221562131111121211215126122612212214111531111541162211616111341215126134132211221312651112142311121362222212111121122136321113241322136113221121212111411161161122132211111266111211124111213612124223121356222161611256141311122231166211241111211215126125312111121131362544221112561144221611121116113132133351261131211231211111121115612111222132111111612221313222141116111121171121211212641231141321213521112332151121111161121121212311712642112113111111125531311323711111162121121325135671111311112212136111131143132411162122112413112213621331524215611512513214111642121232422136311523222131361111311224113112111641121111531112136511181321213523343131111122116213412112223562231111111123135623421111141125635331111111125611751311111121116331243212356242131611112136311232522131361122111111112212265331331211211112211622214221122131362112211111111121111661272112231166111D321111112611232112211111312126214111111422221364311111212121112135311332112112131112632121212111111112562134123131356111428113112111551412111134111111631711122123553122215112311111116241211622131361311114224113136134433311661231311412115125331113141411111126312411711112136121821112123136214111331112215612312345212125511159211111161526313512624111131111212131263111313122123561512711111215612212122113314111611244133111411162131411611512535411213111122115422322112112411162111111111223311661432131112111166331112231211125562142411211212621312141211221562312211273562112111124131356132221235212125461123322121116122111411211231563512312121112136131135133141116217211122111256521411241112136211111212211212215563211213311121116222132112121213125323213151311112612211131112331661133212112221411162124512313561216111211312121253124261131111111621114122341313611112131211213211111162331111221223564214121212111213621111612221111662111117222213125612262113111126124132111127126311441231111213621511212111215126113441612121253222124131111221166132132221213631125322111256112117121324111622211213111311313632551311112136231414111112131264124132422135611311111123211111161241342221411164331513212136211311112611512613111522331655331F1262221122111231356311431215131362161211735623131113222355412121121531121116241224221112561134122161112111621213121122221312611153111131111411154524131211111126311421112211112561221111213222141116411121114132121362125111611512611114215213112111541211412134111111613131516212126143311172121261511111211111131312621232524215612624123141116324174221361413221221112156251225211112136223114111535613621323141116111141221211221111126111321112211213155213212131111124211614112111221211512612F131312621122133311231364273222121363125111122213136112114111122122662212531111121312632452311112136411121412132213622171224215615111115131125611221121221111131212611211511116111211162413321513136114252241166121131311231114111611133152122313611111111122411111112111611131191131121116152721122155511222111134111111632215312111256543132221213612343314212125262114116221162311224111112131263111112922213524511321111311126211511112322131255111134112211111126311411171111213611241221212111411163112212121513136E2222121362162162213126132111251123155281214141111111544239211111162111213111211215126221112212121122156143211111621212622123232211221365121411231112135523222213211111161113411231171261353121231411164131321212111213611113291316621522144131363133111312235615412233116611111233313241116311313211121112562132311211121512613113123221121562113314131122136212212412112215612422311122141116131311123521212611111231241131121116122131112212316632141121213221367531112212136131141111121213561112113211121321111116212213211222356331431212111213612123121143512612561331411162211512111421563211431112111256211121121112112213125253141123121111162314216111121361321131211122141116121231111211312121262321111212142156356121322136291261125621221112161151261111122112112132111111625122112322213635262111125612121111111212111111211163124112111111112563111251231111213624311422235621611133221312631314313222136111641213241116231212622131353111232611111221164121311112311121361321111233311661221231412115126292223212136211223142111215621115126115126121121311123111166124232233166121212122111212313622121112111231356111432347126124111231131212126112124141122111112673422221213612212224521212622421132223554411422241111116312111311122213136211422112222131262511412212356111321211113111141116511111311231112136141226111112156121241211331411163221111323111121365111115111221213611221111213311141116131117162121251C31542116242111112112121312615113111114113136611311223111213614225223116541211221211411111126141412111111313126521111113222121362311462222135541122411211212612323412314111622381111121312623152111142156642311122121354311122332212111612122112112112315613312112212115126311114112151313612141412311141116221114112111122155571213311121116414432221213612122111111233166313122223222136212111241231356141312111621212711112112111111122121362211123311111213126133221414356211111113234131362111212411111313126221133122421561331111112123141116532334111213623221321513136121111511231114111631221121312235612123212311123136223213211112215632111143121112561231111115312121262511192221361112121114111321111116211311411112111166211222111232213125413112211111141111115411221112141311112621511111313135613115511231562231122211212131263141511121112561311221735125325132211311111116415211124221362312214221112561113122113424111622111212322112213611143113111321111116121213113222141116334131213221363321214132121363332521111256244131112235624112211111121112136213211214413136111116111121212121262361121121213126212312112111215126125223221121562134233221312653211122311121364113111121111111256211B2421556115311411121116123113311122141116111112242B126133121212211121563151112121322136121322126121212611111512121122111112541111111321311112211551111421431121115212343111112421163111111231112121312642121111341112136311411121112235623121222221122136324221123212136114151212113121262111111213311313126216212111421552432411231211111561711224111111711111211111111112212136111413111221226643132112311121362321673552221121111211311122116321642123563131321112111125621212352111215613211111243121212611211142211111312126131312531151262411112112322213652114341112136113211132241165436111134111111633161124221362121111151411313641111121111231112136231111411114215672111224111213524111313211113111266111213111221213633111211111211112562111312142111215612144341114111611311112131331312612252311312121261121112214112211111261111212121113224111525111314141111111542322921111116412231112422136311161112221313631212212232221362119211311256142425131312631613231111213611313112131223136111311112321111111211164245111221213612321244111411161A61215126436224221361243312223155221323213522116224114111211221361141313161112111571123121221111112621137121122156211111111313111213126212111221131131312632111112351125")
/- Each pair contains a legal offset b and packed 12-bit indices of all
first-filter candidates c. The trailing sentinel is 1. `sweep` verifies even
the completeness of each external row by reducing its mask to zero. -/
private def labels000 : List (Nat × Nat) := [(5097266440,0x10ea5326ab1a32a667b4a60d508749c2582ef1b4651000060),(6163326568,0x14291803c37230af7722128126a15110233470bb31000107e3de2d95027027e54e817e4c0),(6439106152,0x142552a3510020e36cd4337c673a6cf23b0945748192285d1756),(6208023304,0x14035ff49568b70852005d2d034373e0031d15373b23a4),(8712466408,0x15405e958074830860733e14d75550277109f0047fc29328b770371),(7623544696,0x17f60ba4cb2ba06664f4f41026c61d48132cc0051cb30305c0b843f),(5667011272,0x16840e86770ce00f27810f00651129754724749c35d6267533ca),(11586126520,0x15d80e31ea3c50b54551a41c57f56e54ca71b3837fa81969c6ac0073e07b6782),(7017943816,0x118050a15448680e00823f3d00833410585c43044b766430f56a52355018950f),(4597648072,0x101b08e2476f31af3900094da5b54c13fb),(6444603496,0x111824900628027561764f0238286765c400a40d3fa7782022a0),(7073840248,0x124c00b1357791f931e20c6314782e74150fc1d602f),(4634957512,0x113359a6740121f50de63c2034e07a85f814c40613178814800c6453bd4b6552),(8184332152,0x11667262ea12a03528a7fe4bf37f2691bb00d6c17b83c47674264de15169c1fb51c7214c98252412fc),(7733040328,0x100e6c714f8123be78f3476b812e32d2067623df0c06c864260a1a23205de),(5106908872,0x100f7483f511318f69649a3102721295ba78e2673e12e70852856e1)]
private def labels001 : List (Nat × Nat) := [(6612870760,0x124d41159f3c839c18c4a40e70100673886650385a610a6e74192ac),(6174776584,0x17777dc0114ad5dc6f269e09d6387152d906d69a4b127b1a961c2c14fe3d3431),(5212809928,0x15f93d550a7c43520126024f745180739c17f31e5e70ab7473f23e0614052),(5303610568,0x18275496f80135ff5301f80590a039364c3705061ef4aa48948d0bd),(4741565128,0x103e5aa4091e70fa0141bb54b18f05739747b64d3ab71b5217636dd095),(9283046392,0x13d239d2e80114a12ae5fb18379b0ad0152eb5fc0634bc41926117b),(10864871416,0x15b827d10f01209d4f86353dc2475f064c5610730165d2),(8436733048,0x159f7360875995d0017571371),(8031164392,0x13235b83c04236ea0211856cb3307453703037241500cf3cc04c3ad1a0253018),(7119018856,0x16f146a1131ae30174f2ce4ca39601913727058f0cf20f5235374f5),(7779591784,0x142773982077d7f12d60b468759c57e48601a0814fc1c732d7675264d13110755676bf),(7265729656,0x135c4b936c3c17721ae01b72f80d5c917d15c0c06338013f61ab0633f955228b5226a2),(6336641800,0x15680e30270110ee2da2e52e280301c50331162c5da5d02282bf67a6b2),(4961828104,0x145073d3c30ed27e5f301d5ca2ec5700865c754844f53436b2d92f35e341846151e5002735a9),(4424193736,0x175f13306281260364315e5263db63101e0566b20a44fe757),(10992417256,0x11cf1333ce0640ff0b247b7753577990a54c828d01f5cc7af52838b473)]
private def labels002 : List (Nat × Nat) := [(4344585928,0x141100e26c1867755f81746090205df5d604c7db5e856c),(5629774600,0x14562b52904f143577217754b02180d4af5886fa15012c),(4827553480,0x14fa5e505406b1c26442561d445c7b15641074b34da4c42465240a40cd40a71f02243f),(6170025160,0x138e81f4117dd46616c0233e881525824a5a470a4b6614),(4933454536,0x10e87261fa02402865f48a6d87101c762710643420968c72704c21f),(9195955192,0x12375402e628a32b2d300864f75a6d55f158f73b6785d602578a),(7714016776,0x16f168112e4e77718012cd4aa20f02682550e7e8052),(4488502984,0x12827d80270db4dc4992f22070686b400a5603386714b053f),(5500644040,0x15190280467fe3f439f0996cb7d77da),(6872447080,0x17cb5681711bf0453136744754461e916375e63735d15f12b41376556a0294154fe07c814614),(8022389608,0x128415559760060c02a1980234fc0bb8285c40d17e75da2e912b4430a8770522),(6843571048,0x18202a774216a59902b7331d1),(6125878024,0x103b12800244c29e1da58e72f02c0f120319b2602b94d64712fb47c399),(5153717512,0x13802ed6b902d1462327846036215e01ff09051b5fc),(5034305800,0x11ee4c602e62b8072321a57205a70e26a67da09138a7116317fd31b14b5dd4c11b76a2),(11525660344,0x17d67e11b571a7ac29c63f5622a538a81955e5cc18902f)]
private def labels003 : List (Nat × Nat) := [(5553522952,0x14ef16203718f4ab58925013703014470a7e507c338),(4616789704,0x12b84294974881d969d1377052bf3e21381d026338b4470311bc0c1),(8107420168,0x164177737c67c26958d8174ac2ec58a68956d08a19f0a67b0032),(4261402312,0x11174d31490280330462b14e21c14a279a27a2ca3f35d2),(8792220664,0x12962ad39d60258664f4652d46660342a51e01687836b65a5253),(10893086200,0x138e68028471a03532802416542365f2c801b24065d68615150553a5d351e7cf616053340),(5917608712,0x15d80ba68f0b50330362456d71b03552cc6f344a2f606a6302f85df5d34726e1),(6432286312,0x168f4350370bb4ca0e00f10d238f61024f1745cb51a3095673356fd),(7618655080,0x16622955e962b08d78713d21d2ee73f0392705f03783ed0380164bc33505b),(4977497800,0x12bb1fa0df4953bf38d0d529728617a8130396900a566906a6554e1224782),(5598001864,0x172644c65e51f60203a38a6fa40275300c063025523098),(5250722056,0x103b39159f2d38285f668c11f7bf61f6dc3fa),(4680392392,0x103c49e1b263224822c31e25e23560b2c76883941586e10615b1),(5362923112,0x10241d71392d766054c4e455b0c50fe12c24603d5bc08822b),(12115765432,0x103e0ed5f70c61b265936019b5c07bb7740c948233612076a808743),(9111480184,0x16ae5ea0d76f610400103f7d370503a20e05555e6ee43859415b4d55935e86fd7593a4)]
private def labels004 : List (Nat × Nat) := [(9660219064,0x13f81494596ca33922d73e17a27c0193836f451307a5180403f94be4c0),(8462915560,0x15570c68231847ca33e0410eb7a60a66044137ba0c445d157),(7293115240,0x142d3b638264680e25718f1014ab3e456654576716e31123531a23812404238b3a97e5),(5116447432,0x116d7a56c764641c5110eb5a239a5c223a5966300436ad43a41568a),(6768392968,0x124c7772a600852b36079a5f81077242bf04427a524),(8498315368,0x17f67034c640e0454ee6f501a1b07d33b11b364c2e416464579866a467),(7099362424,0x12842e604665d16a2333a86f705e5d64193ad4e8522),(8826097528,0x16153ae04774f3ef79a44a4d624421c71918a26646c5236dc6fe41f1df757),(6174182152,0x102d7bc64418670d20e2352465d60484191a064a),(4781243656,0x11cf71204916d4862e21f132f7a03ec55e7694383094a0535),(4453998280,0x17d646b62f6f82a702700b7ea38d04a7312033ff7da6113b727b3900f65ab2fb76a44344e3fa),(5978084968,0x167329003e46f1bb57e3b868e04b01050743e43213058f02073b04356a6d03d3),(7001520904,0x15122427a86700a55da05c4065a604c5e85714e5),(6068885608,0x15ea4444ad04d36765d14a0d267e3395907f41e81ad5cc1fd81628b),(5506840168,0x14257d849e7c03c50fa4a128804e7063e17695fc10582515d6853ad539431),(8459836264,0x14582c02911aa2d70743e771317a2995bf04f43a6783205713ca)]
private def labels005 : List (Nat × Nat) := [(6003657928,0x16153801bd01b0504c749f34344a77612521a8217fc),(5492432584,0x13915806ab6ff7354e280341b0513dd22a09a7915de1f606f),(5442611464,0x13af25410330c2647754f07bf6161be571261052),(4909530376,0x16933f474452f29c3e476873a22a60a04476a05324e6be),(4927362760,0x108f5e511a05445730b4b56a45c74ae5d906d25e42e4b760978e7932675ad447),(4905683656,0x17f624c40362a2e61dd00b0e02035b607d1ef0554c9156),(7355935864,0x158102e36c5aa7c01d90ca57e72e6082186b76754d03a858f21c478056092),(8094206968,0x169853c1dd6326fb08b05734c1926275797d37ad7460a06091328221f25b95a5),(5885835976,0x14817c529155a3977200585cf6f31e00a50305f11686ad2c17b97fb052),(8165856376,0x17f97df5561464ab1f44a471e0592644082bc49c51331d0b70dc),(5593283848,0x146a1ea1d72c96071a11d246805a77640526a76153d00776405b553),(4703816392,0x108965b65464478464b79a3564136e73ad05b018),(9945409528,0x145864072640453c23f1013950f15455ee4532ef05c81915000957670218a2240000cc5d25a9756),(6935300200,0x16202801d77f102a11e57e3c23fc05d5270a771b2591322cd2e43260c434f2a0),(5125946632,0x14f15321a46964637c721c01605e18a3353050fb55f),(5698729576,0x173d63a17149e05f22130c7080230833872864d07f40e961846e7fa4ba75053137a28555c535)]
private def labels006 : List (Nat × Nat) := [(6914429704,0x15686d81c11d56f008e2f612b04f64e36928e0157b941846c0880603b0),(5938714888,0x11bf49e6ca0ca04a80612973f4c83215746265df50c3d1730285061),(9579148264,0x14142d201328f4590624a936127510c29218f5084941f17665d51407da77413123c47c0d8751052),(9457099768,0x129d79660d59f54b08c2790f811b61320f063),(6265919080,0x15687a58054925d406468171336e3322551c8),(6233767432,0x10657922e005454245174035306e21844f07e5267735d07544603e253f371),(8286096376,0x10c65e206664b09c62d1cc1fb28e7535382411c9),(5431634632,0x13af7ab2dd73606225a5a338d0d427c0672893690aa51e0c31d655024e),(7112530792,0x14351da1c216235e2321e534e3395123195050686fa69c6267cd),(5092523272,0x167375222f2171a42c40f50697672a42554d069a57409a41a2eb3404bd),(5684062984,0x15bd4c646b2746831491dc04645557a12d48623201070506a34b4387bd),(7326725320,0x11cf6e36b106b1dc80372e0ef5c40b66db5f58195bc3fb),(5198424328,0x14304c35975ea0bf25d14a1f92aa23d7c97452475f006c28c5c67cd6e63f91c98245a9),(7484554360,0x10021557dc67481b3952646d506d09109b1d81df),(5549788360,0x14506917a582003e4993c86a180e1a16860e006e08a3575a13c715238b37a076),(4450754248,0x151961e62b6ae39f0121464a45ef4792336a632c7053e947f3cc06f1bc)]
private def labels007 : List (Nat × Nat) := [(6777687160,0x11105ea01b19c4cc07070d14078e77e2f4354359),(5848599304,0x181e28a6605e239b14d2b06ba2273d875d20e0713f63cc4d8585338535),(6363276904,0x158b39f3752455fd75e07274747c7096c90e1782167),(6435409096,0x123711776c1aa6ca21353b19c80418580d2147b81fe58f0732cf7b43681526475e1),(6756075784,0x161248778774e0741d21ce2ef56926e482336340),(5881722472,0x17f86ef04d1f51fe5ee4f865c80f6485f526e3ec7af07540a06f6c9285582),(4223653576,0x14e36e34cb57a4e425c52b0eb2565c72032065c04534e74067fd3f6076),(6658329448,0x13913797007412b707d05546d1530773164896af0407645676be13a),(6161864968,0x15f261227815907833e5622f25da46d1cc6a8781472095),(5156186824,0x167742d4fd59f37f6b381a6f604a5473e63de79b2bc1af6115444d42cf2662d87970794e5778),(7348233736,0x118103332b13d30168b23f2065ae72425b04307a19a4735a5),(4706621128,0x10e67441c307b2f755b3d871544f21543220c6483037855f1),(8861929336,0x10e678c6722c90414ab1e458c5071374d76c462c2342ef34d6645b54a02a303207c),(5875952392,0x17d46601d520506927151750307d5a134480b1a2),(7273790584,0x161566f00625a00b69d4ab3aa1d407e0c56a514b1695384c1),(5339024584,0x177737c2da1c20d71f53c269607f32d5ee5bf7bb2f40ec571167)]
private def labels008 : List (Nat × Nat) := [(6768932968,0x182766223746211c1963b61030122211770806d74a65923215b4759),(7346180872,0x13ee00e2a762b51419700b04e3bf0812a57421063467c90d64707fa4f96ce52d2eb5e8),(9255332728,0x108218d38e7c53334a133e5c818363d05c6550753405244e5),(4367570632,0x16df36764f18501c0835c82183604a60fd4200c82b73d90711fb01e6c23fa0cc),(5573151496,0x13cf08448f40e54c0b401255b0bb2527295fd3d75f809a743614),(5670958696,0x11e118003c51503681a7ac37b5e46d71863391605e333d08577c1d032a),(7065521272,0x13cf7264a868f7e60f44f708645c22d29772b16a2bd75b40613b1d03cc),(8889071464,0x15aa6a930c4ee6a425608773f08a7714003c778663e0d90321ca),(5605731016,0x111766f7df10f39f1546964fc71e64b2155cb78e1ef78056a7fb44315208818e57b2c6),(4495857352,0x14ce16617c32b0891c53670f56e23f634b0c4273),(6651111016,0x14505838114641c126c7342ee16308a19f50647a62860a27a800),(9518682088,0x10ee81e4e43c808b27233220974580f23b3b70550f62fb797688229),(6618959368,0x13286ae5562a60367f050b08c7ed6a30304f017901e331),(4416249544,0x108d78c11500b8177f55644164f92462a302b1d03685b3018371),(6564027592,0x126b18d0653c34031185f77482b12403fc7ef5a714208e27c39358f07274c),(5469091432,0x108f0e370b64f10e47b7ed7ef6b703a0ad6696d06456b51df)]
private def labels009 : List (Nat × Nat) := [(12886149304,0x17fe0470892b17085b27476f74aa0907fb528808537),(6946163560,0x146a1436931d97313e50d64372590910947be01600a7ec3356fd61a5b1),(7916305528,0x158722203c5320ee6976a752b38f2014d13a84d4594092219671),(4559460040,0x15b87487f26ca2133ae0b41f009363876b4000f761f7b7),(5031411400,0x16775f256e4b936c0e327e28120a07f0344ca1e51020050947545b45d151e1567e5202),(7322094712,0x180c59f06b0463b53476661f168c28c38b5e84c1095371),(6664878856,0x10dd4035e53bf7134ab3aa0960b363604f2b250c5bc7b342c),(4560166600,0x10272494cd22169d02c79d7c94d109709a4c40310180a8),(8149433464,0x148f00e5ea3b84681f137e52606d31949363726a3cc108022098),(5428308232,0x149e58e30b0992e570014a8285c905974256643e4e03833b35c661639944741f5d2202),(6196909672,0x156e6b13086793182564f45ee09a51a),(5228113096,0x12dd58074a3c274024319545c5b247934578509b2cd1385bb0e1814),(9186223096,0x15196d36f938410e4af40826209c73a25e0e92595133fd2b23bd0a4),(5661436168,0x15f92b858b1ea33c61751015425709d7105c92772d071576d2553833bc5c66af1220792c6),(7202737000,0x146b7d83287dc10002d45509e0e071b2312fe4614f5),(4333065928,0x10ea59b50a0284243ae1276a108b58a79434e38f63d09f41238a30e3f27695cc6063e05b3204553)]
private def labels010 : List (Nat × Nat) := [(7955666920,0x16e42373664d37f243b69d12e53e6226ed0d23320a025e6cc6d281942f),(7043521384,0x10ba5400a15a31b009f28c2287c237a),(8092000360,0x15c57df0740a248637b34e0701cd3460303215dd4d476468a1675e1749),(5836282120,0x103e28f0a333f7875dc2f70104523e952d4fe2fc0b0),(7362557128,0x18267d61dc51f1a42c441c39e47e49b3fc18c3434795d51445e30771b82360d90a46b5749),(7022650888,0x14106157f912858b1ea53c22f47557e46539a7670a501752d7c22101ff1057982f50520b0),(7436320264,0x11803627df2d70ff74175a1142550a661b4823365b50850426857330002a0),(6315063400,0x17f656e4b936c74b0373fc2a221e1d40a74772bd63e49113123c24661f3a44c0),(6261144328,0x118b29f4837721dc1d902a6a17404ca0e732f21d07d0a50a8770),(5371500232,0x113346a28f4cf22f1847d95920d64f02280a93f07816fe),(7200684136,0x12b646b68316567b43b12d80472e33b3d02185ef2d921b1ef8191b80aa6e94b0),(6842109448,0x159c6745c079d3197765460ab0f75bb7b7022),(4752056008,0x108f2541185d46d805d0ef4ed4ea09c0ac1ef81907114816b60622b229624),(10642030264,0x129f45966074e6a12d460849405879b0970ad47c74c1c9),(5597342920,0x16f10bc6204cb0135ca14d47b0ae19b76d49317981978d4d507c),(8062342264,0x138e0af4e27406865997da3d958f3c712638834066a8084be816)]
private def labels011 : List (Nat × Nat) := [(5151861448,0x16ef4ad2d119b7325942d816934f3b26bf0b067d),(5921461864,0x10e875808f48f67c1da5563b57ed3e46ed7a60a681d5dd36533578a7e832a0dc0b12a0),(5450672392,0x117c0026b133f37372f0b239b3765c962181547603a6112316336371265ed),(5319245512,0x17124fa1846f68172ce49a65d08c4522620b32a136f1886a842216b0cd5356a0),(5175246088,0x167750a1102b41a40b46f650970d5341a67d716a5033a07d065364a0525b1),(7381679992,0x121600e33f0b522f36d3972fa279574199157),(4852907272,0x161961543c30b3014ff08b73e0b62d52073a27bb2382306b604842f467),(5425146568,0x14ce38082364f4a476647932e2b92313d91072a96315ed1a931d0b75a60cf1647b45934bc),(8504921080,0x16eb5d858739d7b26a92ba22333069a07d3ea0b85691b86af5e60bd),(6104299624,0x12f96d33eb2b36745d41f80b94a635006d10d48e11629872174c8246a2),(5372124424,0x164059b0ba7c01000ee13f2750c667f7845138193b907141a31b7220d85b9337535),(4849060552,0x14e938d0bb18c6e54ca4a43b12620970a67375a67654a341974c0d841f),(5568826120,0x15680af0bc6ca57a37f36769d3bf1f80010e734e37e1422a464c67073b2fb2c31c05b1),(7331355496,0x119c1760506763de6fc2bc7a86705f17fa26740110a0c35b33a40bd),(6831975544,0x12904f11c417763954b66680d0101b938a10b1a907345e1b80be5b3),(5575818952,0x163a4972e80bf7f232b4ee41b4d6633821)]
private def labels012 : List (Nat × Nat) := [(10817588728,0x16f94a936108b3c420367e6032971e80c07807c23cc6068086fd3a455d),(6371006056,0x16da1b214f38d5a23a264e6045bb79824122b0c1),(5069323528,0x11e159a77d6d15e464b0c228e4c96d95c1),(5842111240,0x103b6ec08f1bd6ff52b7296bb5b02015ae6331932a30c33cc1a0),(6996511864,0x126b63a4812844d33613ae54204709d3970f537664b57976681362109127b7fa76a0fc0c4),(7329302632,0x15d811e72f01a2575c963c1352e10c503a2b924f44928312500c2c36e9),(4935048904,0x14fa3661756ca0c616235b67939803f4f232e5645f53094bc2007822a0),(6093187336,0x141461e67c26967252c33b5c763c4007fa0c75210151f279724e78a),(8294157304,0x17a56d31960e374874b6f27150c83e937d7805fc3ad0c1),(6920526088,0x103b5be2120eb5c74340e579d56441677b4020c94780567916e96d656b5e1),(4329821896,0x148c62e6820ca26837f3a554532f14175d6510883a064a02f),(5040949960,0x129671c5cd79f34a5110cb49b72e63879e06c1485550dc54a),(7196747272,0x11dc63f3534c74260a04d17da6c440f79312630e3e17e004c3593850cc522),(8496146296,0x10352ed46f25d7a427781c7c938324708a2b73480cd),(6877154152,0x145038e59d4300ce2c84556391f05d976233006d0e909426e47a44b5521574f5),(7023864952,0x168037c2751c543b80a39b24532d49f54560323c6bd0cf64a6710d0)]
private def labels013 : List (Nat × Nat) := [(6094777096,0x18113eb7a94ad67f36738d6bc27234159e4f222a5762c70d0800),(6214073032,0x111735802d5eb0d127043a2ac3ac),(6926023432,0x130746a4dc54b4d258d73434c0d266c30e1381e6158539167098),(5993388136,0x147d18d2e85eb79923b3b73210d34d5152),(5261212936,0x13af3f53585565a20d441610b3e271f),(8494093432,0x168474b1390d577531963713211f3345b464a3f35e1),(6516526600,0x124d6f862e62b76f0620142e26565a20d65ac4121de5317811fd45a),(5141801224,0x12542170990d75fd2867463b33a84b74db46d5a67d5),(5928160456,0x12c02b36b92172682212927f53a70de2a27551b33175cf0d31521ac0d820b),(8363468296,0x112a5f454e60219768663c2aa1b41251ab0d96512f56e83ad759),(4724285128,0x10655a80da2810f074452f74158c6f00514261b96cc7fd72202660655d),(6721064056,0x16df7d60130db3ce5561f34ee18544f2d96216c854166b8087f3060),(8127832168,0x17d681867f1c239b4cc4324d16c43ea63731b7654fe0d85b91f60dc5a9),(8936672248,0x13270dd71c34a1e32565332184e04080396c01261685d76d675654a),(4522417864,0x16b006571a82079f1656977080de0864af7c92cb10d6692bf28e2631690e17c8),(5810338504,0x146b1330df6e37ea2561044ea2015057aa14c5d023838c4725b375941f)]
private def labels014 : List (Nat × Nat) := [(6601706344,0x161e52f1fc35e1d337b0ae0e06c63327380c75764c55df5214e153f),(5884013320,0x12371b51711aa55b20581c5f66a34175ae34d38c6470e17b6),(6362617960,0x132337921321704d6c30d20e20c50a66317885af0793a4108),(9169800184,0x182765a7284b959a0540e311335804d1ec5700015df1b877c4c9335624),(10751625208,0x12820e425d80a2321ce12f01c67e34308736b63516e10b4aa7196e66e8),(6838932232,0x140c0240b566002a39f57e3e76563aa2a27550e501970764c1302ab28c26a37d07a46142865868a57b331),(5917136488,0x16980e66e35596084a681c32e1a92a32d8025),(4295317192,0x13cf44157735e14d4ca0e70515c017d24f4d607702915b605),(5282401480,0x16df0e87c53eb7dd6921186006ff5652727797ad5ad3bd6be757),(7812791416,0x13801aa0111d73587402521c78023960e95137097e8624),(5250236104,0x10ea0132ba0992d304b33e55b69f4b17955b728c),(9112367080,0x17280eb1d563827220632f4324f955880b293749),(6190421608,0x17893f80e368f0114ad4903d75b72c21b83540ec),(10879171048,0x10ed4cf1461a12f70e714262c2a13db75461c51c7197ec5540e1),(5356137160,0x129675879644c4230ee2da0b551f16c33b72d06e49f0c24af3811747be3342c37971ca),(5614335592,0x16d31824ef54f06b18730c0ef7177a879712353f)]
private def labels015 : List (Nat × Nat) := [(10785882808,0x10140f070f10c80e7ca0cb55b17f18c68635306e5ef15111d7c65132387de45e0d34154197cc7f3060018),(7051250536,0x13077586d32e51464463f180d0f166c31e56443d27b6371ba6b62dc004),(4439234248,0x17581342d21f808608c10623e81347035d2106450f27a1),(5017025800,0x10f35877ab47e2577131fe19b6640445d2),(9082708984,0x171666216d0ce0f436701d68b39626220f82554a0bd),(6526528264,0x15c54c628104772c6bc0f57310017c64e70681ef15b24e372),(8170563448,0x11915e532317c5a80626171c54655080de4ae1095eb0b36fc5430c05960f616b5ab41510a),(8584232824,0x17c50f91035e204103f64331e5ac0fe27b7240f75ad3d45231a06a22a0),(8132941000,0x16ae6793101a55453550d60f849c69513b224),(7409056888,0x18272740f97364ad6597416962524771370c72655b532a),(7600770568,0x13c00fa27e6f501a0cb3c20343813b324f8223c9018),(5474290888,0x10f358e4956d12d447b1c73415453966280c96ee0f76fd0fb),(7990022008,0x170341462e40e5634a936126f1c40596111071eb78d2be7ec0fc),(7909143400,0x10821e16d300f1751e71b27401d542179e5900fd71b0303ed2ab26e15340a6be),(6574677256,0x105f0b401d4f702372e3767b85b270449806d0fe40509a6c82c15bb4451587901df),(5773101832,0x16735c51ee7c52880ff3f74337768225741312443f26945387f33ca)]
private def labels016 : List (Nat × Nat) := [(4811311816,0x118110025a2c801b30c5d412d1bb19d6724ec2ae36e1865fa2a17743f06d07cf552),(4974788296,0x168029562f50a2541188187f068e10118c01c56677a2aa8192440773160156c274c585652167),(5806225000,0x15e97df79c09952b19e1022f25016706690035432cd316061),(7994173960,0x17584921038101045045fb43416e6a632c6015ba0940b828c0c961f03205b),(5171489992,0x14291613b81041f97cd),(4631123656,0x12786396a746681a0b24fc2a17ba029105004749),(6267499720,0x14ce54977f65f6cd56f1061f971523379b4b33e216b3f90dc),(6979348072,0x10ea03b59d7dd79c6d45f374a3972e10a723e3cb2d564c20c1077fa7be48b6640c3),(6693435496,0x18267260df00259f6467ea55b57f18316e4200395cf5d0055369178365108),(12002519224,0x12bb0f378922601d20a3971094203b30a614e0940c42ac),(8152396552,0x168048f6f960c7130d237e37009f0c047810a5bb44e),(8349669352,0x17c56f820a57e39b2f216a59161111b7bb10b14852d2e45b50ec76a6e90047e33f3553),(6716738680,0x16777c54030e44886da10c6a734a32f54779b77b13123c063),(5696850184,0x114746a3f129c19560810d12b1b8),(5424332488,0x166212a01365910e3b123e40116821c60b23627a51d285),(6655146760,0x17f66ec48f4cb10f33c8051132b37356a772e6bc5c076756d3fe3194b70722655df1b76a2)]
private def labels017 : List (Nat × Nat) := [(4978674376,0x173d4541104881ae02a34a25c3f153e62234e37e50d6f33db09a73b72120f2fb2361055756b51a072a3a43f354a),(6990023800,0x149727d2e65980eb1ce5177733031a916b5bb46c524111261),(6060935944,0x14ce28441159f69344411230c74f0782e26387d37075912a9791331535),(6575613544,0x160d36c7b21136d868b3b50807c94de56a79103d6e869b),(6597380968,0x16171a431330c37611470d7173964dd5f17b47970cd17b371),(6870666088,0x14290f911533e32f1b455232a3716a0),(9514460152,0x138268e3e76662ae0d52af59e1165ae7b55552736fe02f),(8344659832,0x152a2821174116e300f39b8031e56cd10d8015d069531d3c9399),(6047676520,0x16eb2b611811044c53c2801546796c31f85b00e24d71e00977a023961c2986450cd121),(4814116552,0x16e479660d7365973080ca6871e34e26964c75ef1190965a707e66e23321b7b03bc2f54b05d2098),(7242689656,0x129f11a56370b3b508e2a13bb72a0dc614),(5246909704,0x16190846916730a10e44b90ed1c43844ee13530650277311b7c24aa7bd),(9148198888,0x10e81f711c6d431313d5860b354614c),(8073935992,0x17167a53084ad64609964f29c67e5ec59223e65c11d6cf3780ab1487694d81d1018),(6121412200,0x158081e28111e7601a67d75b67be73751666b1b7),(7664439160,0x14e97e64653182147794343ff08a6d211f55818e756)]
private def labels018 : List (Nat × Nat) := [(5480037640,0x126b11811a4233152880ca0a27ca8173e640821d2070736281205af4857db57b),(9511380856,0x14115803821bb3f10de53e62237e08750d0ad72142a60f12172a331),(5585938696,0x10f45154fb6bc7103957684de21531964811b3885dd0f61227e50a87707d5),(5920000264,0x16731001c46ca18464604a2f206969a5782c31235937cc385337480431),(5244652744,0x140c32306255609e3b824014d0d44210194dd57601f1244d52ca42c),(5760784648,0x119123717549e60e1033291f84ca08072b06d5741257e03090d96b578253f),(8898216040,0x14ce6f866f46f1925173cd5b660948b1266a856a7fb15266a3d3),(6947153416,0x171248881e12704d10c1fe16a6c011b00947a52d20b7f34b0),(6239565928,0x14811285b80f052f26c63c4260b302566b22b743),(4603352776,0x15d84e962a2ed42355912923d63d2a141268d43a0d313b51d821),(7031925880,0x16eb12a4b936c3eb22f08913d57e68181732d7175ee38f4326a30a500a2365b33ac),(8833158136,0x168335a27d54f21246471e79a3dd7072f34e74c82a912b6ad4d46b61a0),(4734487240,0x12e608d65e26831313d69d6ea2a271e42650326a80912c3f05ad),(5576586856,0x181212d49879d7075e009178e80b1d6480),(4970462920,0x17cb5e96c74592c87c309e1a70a272d12e74243465c6700c82c2385),(5761375432,0x142524947512f56f0097c27cd3486d95281bc)]
private def labels019 : List (Nat × Nat) := [(7986844792,0x147d0e46630a346f1003b53c43415485a01304f968d0cd782363),(5269273864,0x12b51ee08f2b481048a67642156f7ef33266976b6373db7b01317ae4823365dd0f651e5e1),(4401485512,0x175f00e11033f7f119d3b552c3433e61cd2086a632c13241d27a42a),(10026696376,0x15191333774bf0743670993d82603c76ac0535674c054a),(7659592552,0x165a44113462380542454234a80e1d21356bb59108a2e91b439078833451806f),(5936765032,0x158136c2562c51351cd71b7c63211d65a5),(5243748040,0x144142d1ea13678f49b4f31b36f32fe4c534215b1d65675857e57e328505b02f),(7032774760,0x148f36746505052b5b038f31c43309c2010d113704451b42a4b655c0fb),(8812327912,0x16120af1dd4554ee70d7d108a1cb44a20e1c67801380ec5b90b1),(6409246312,0x11554cb1bd13981259801210652781c56d4371741fd0f22fc),(6377094664,0x16200f070f2a65a371e05151707d0a97c27b75a513a1b7),(4667662024,0x10bf1137873135650f504a66606e7b85fa35631a5761b67c213b09253967d4c0),(5535803656,0x122203c7ee4fc3e713c15c45f47f05e2360d94484852e338528b2ac0951b7),(8429423608,0x13af13413d07f6e011932f66c23e0c546e6705766283547ec0b15c1),(6322162888,0x142713e6c728878b52025035038706d6f44496372a954434b1ba05e1ed60b00720455c331),(10345310200,0x12e813f2a60890d77ac10e6387f769f5765216943ad000273756)]
private def labels020 : List (Nat × Nat) := [(7255858024,0x17f979f7875156025a308152c05918359116e1405ba4c57cf04c5de0f20d87e857b),(6048618760,0x168444148c11013604770e6a47b815e1cd11d5f8141634169022),(7674440824,0x126d29e7f12688046548073765db1420a77687e72bc67045f0a506a1cc0a94c401e763),(7234987528,0x114362040468157d10e40821d32e79929b5af55d190),(9979048936,0x17f95cd6f86ef28f0810bb14463e26703856a0266b25b3),(5743949416,0x14271f77234038051450121e37ac18f0e001c38f31e4496687a047a757800),(8748683128,0x112a05427d4951031461f51ec1013473180575c95070ef75543714e10b5fc3650531580d88081df),(6423014152,0x11475f30eb2fa58a63c0707172a47454005a676153d4435756b572a),(4481425096,0x181116574b4753435b076b1483f9032),(5911788808,0x16b01171497a981a78f4ec35b55a4ac2433935960ab1205d344215b),(6921014392,0x112a7f85be3f87f128a70e74f15a1d214a0c27d278880b42a6e95283fa0dc749),(4859551432,0x12bb5f90af27d2da01480e2d166c4203b32476705da0c07ae41314b0f613a5b1),(7232934664,0x135c2780112d37ee16c3c420367e5ef1427c934511d7a85f814c30f4a05fc52e7643fa7f31b156b098),(9142086520,0x17583235f77c030114d4f410232425e0f82593897712947eb4bb02970a5de2ac372467),(6801656680,0x16c566f4df33f7088281cd3554264d114e6098226a8472),(6305192200,0x12372b55aa14f70b6445202cc1160a66338227277912c7)]
private def labels021 : List (Nat × Nat) := [(5594417416,0x144142d15936d6b800107e67527152609b1506aa3bc2ff0631223855a537a71f614),(6019279624,0x17264295f432972c2143307155ee79d1513031b923b21a7e0571),(8775825256,0x12b63d536681f7c510371e7660e520e1ef1793ba1ad6d615265372a782),(4960402696,0x13d243c3f50746ea27910633268c47015328e68a5a9),(6600244744,0x15364a840e0bf03315419434170422c0583ff43718856a7813384c0),(6441029128,0x140c15535e46310650973e42b5a11ad1ab37a824),(9300309112,0x161780a7846107da3b43f20c93d3156371),(9701113528,0x108471c4df28a01208b3b523f78452751741a28e521152472157),(6009927784,0x16eb10f3294c209d3e863f3862344b714c41a2445bb50e15215821f6bf4e80b0),(7803059320,0x158e05f7a24661595082553bc53a50c6941c81b1756),(7208848504,0x157361d6b94bf3b515a5621b006929b6452f00e1539614061211),(6551632648,0x14257f843c2b40fa11e55a4ae56f2af2627375c613815b55542a048),(5315062024,0x175808f25211415c5df5b56346af2360be624),(5499762280,0x11bb1770216cb5176cf1e23d954615d4be3990922c6),(6526650472,0x118077744d66f5ca6542ec2fa5c741b77915e7c92f379530f5e36e71d660f0cd0b0),(9094302712,0x158762f6f815557a1540210eb5a27ed7423b12710192606db20e17315f5968086c97e8)]
private def labels022 : List (Nat × Nat) := [(7089490792,0x129630d5f71f40e726418316007233d3f04427fb4723598166bf4f5),(5969144584,0x12741610e48070e728631e1833177053195ae5f15c37376132381ab7094a36552d84bc),(7249310920,0x14622b416207864420577a0160902d8157),(5174738632,0x142508f13378c76f3471e55fd1630724823367692eb4614e136544e5a54c1),(9918582760,0x165a48c62e0a165f32535b74167554668d6a816457b0bd),(7087437928,0x149758b3a149e1361650ee3f578751036e49f0514770b370547f3946bf671),(6728863240,0x11667f948c46b0028102407063a57100d41d44e07326cc6651b608522b55c),(6963928264,0x16801fa1616ae54c05f10c5590cb2065b056f7322bd478167),(5484096712,0x17284976ef25d14668e36e6ed5074ea5c616821c7915945417976dc3e06a2),(10381142008,0x14036461f329a6a46e57791fe3e663e2287c250c5311c83685281694f5),(5104298248,0x13ee4f76de17616c56516a2b71487e04d520b),(9007211512,0x13583e82056cb5d52581e840564e60a16b5d641f56c),(8095065976,0x126b42929f67c1366603292f716c4f37346d56692e902041318978a05b),(5979609352,0x116d08d12773502a0b454b44610103f3246bb7ce69f0b838a0730c43cc3e05e1),(5061999880,0x13791546c11f430616e5067be3db23c13b7515952c655d),(10508687848,0x172817543526f37301d4b507f43e79a70d0876c42bc26a16832016f1d83380d0371)]
private def labels023 : List (Nat × Nat) := [(4629913288,0x17233dd1704b380b5e842c5827a1),(5972208328,0x141450a27f35a1714df31518726f04b36e20649423e56d345393173628056138),(7833645928,0x15c53d508f17240e1a47873b64755650bb77a4905fd2591e830f5d167a44b3a0),(8053141480,0x10e87a502c0e06ed1861604d132117351a42a),(6985436680,0x130d6a901a1e471e3e46ed37e60117442b3420e10b1),(6274661896,0x11750ed6da81042b09a5f539036f6b27cc0e13b2480),(5740670152,0x15cd43574b4a95ff52f1761d23e872b6db3701745f166543a1383d4523),(9875209912,0x163a6734142e64591a71772501b335721b3b73f67092663682e31c971f800),(7918676488,0x14101d752f7067ac5771042ef5461786943bd7594675822a0),(5273332936,0x17c42ed3c103778f37b01c76d32e1b41790c712001618957b),(5462572744,0x154b01a3182a20593d817a0d168c65763711f2465cc77c24e55c),(4941506824,0x12d232860032572f1f33b33b472430f55e65136517b),(7525007224,0x146b57317c7872c90103117d268d645),(4851236104,0x135c0f94a853c63204d14217d20768c69f48b73830f14b4897cf67a7bd4a57b6),(5515451656,0x112a27e6793186bc75e3ea4c88012383da72245e1a80d32243e027311153917e),(5704161544,0x17f659b53676f57217f5c43065a138a07166d5ab4d5821287)]
private def labels024 : List (Nat × Nat) := [(5979941128,0x11800e34ef7a902d7ea1981f04686e23601700c87eb2cd0c90152f503234f0cc),(11041930936,0x168036a18105425d1592146352594b73ba0713f6334007550),(4546729672,0x14251824e90da4696394d26863026d741b6e03d85488132420054eb3c780b1640d90251be55f4c0),(4797275848,0x181f7923e52d518341269c7cd4d40fb),(8382900088,0x140e18408b6de3c250d3df4532b71323c6),(5239909576,0x16415f93d219d0500218032321852fa25245271b63d09711f51b),(4677864136,0x12b357718679b7b55745d14450535de0e17595d255d2a0),(7570926712,0x118716256567914a53e62272b1835e70972ef0733486940f22fc5d25b1),(5985438472,0x164140402a04d4757464ea2d92cb0e97740c91880cf1ff7613a9),(6100826824,0x113461d70112751f1f552c25672d45375e30372422404c189018),(8380847224,0x15c537958074147b2237945f877624461c72135418a6d9),(4360492744,0x118b6eb7e11285f40ed1bb6813024f662d7245784e5),(6153705736,0x122e4e36e360d18c06e7946671f97c903a26e0c704352e3b2),(10320675832,0x142544118d35153627e09e1fc6862147675342150672f351323466809a2f83344b637a57b3ac),(4688444680,0x111065444617369c1a92fe44058518e337363),(8014585960,0x14d36f917544c0db1d718f7316f43b47717951ef37d1a926602b6fe6bf539582)]
private def labels025 : List (Nat × Nat) := [(12693413368,0x15632b167e6e00e24e05fd4261a67d72a15f523c3003b23630c14c0190),(4738619080,0x11914623620ce0e32e62b329c2082e966853a7913387a1),(8439183208,0x156e4b905f04e70833e2ec0d45042031927d105806d32c5f009161f44e730),(7167192184,0x12820af3f87dc63230168106e78e1934f97bf4436d673c),(8823426040,0x16ec6c710e50826c19472954d5c414039340f7222ff7022eb1e651633813a),(7748157304,0x15c536a0bf4e61950b62ef5444600715585dd6165e845d7d5),(7729203304,0x12962ad1960335fe3f67de34b1697d0),(7588941688,0x14100650df1001974516de32d2864347072fd56921c46142f),(5404540168,0x145081176c66f28f1aa0113291bb1980410eb3975a03cd1c65d604c7e8095),(6999760072,0x16ef29e06401d07855a0de27232f3dd4de3937954f01992fb1c8781808571),(6249371752,0x149e3826f675a19e2527205bf7886bd20f19a6d97904f5),(6659853832,0x16f100f18151060245118f08351219b66c76d4aa),(5738601736,0x168436270138033c19c09d2204216895d549c0a57b02cd0f62e42eb5bb3267bd5160c1),(7320426760,0x170339d19d33b1e462920e3b715f5ed2df5181ed2be7b3),(4424801992,0x166230712a39d5d42ae19e5cf4d72b777b80107a63416420b55c539),(7547017192,0x14583227d970017649f54514219f30a7e033d55006043f)]
private def labels026 : List (Nat × Nat) := [(7699545208,0x114610424377962950203970575e74d7fa82201e6ad5ab44e1f61a0),(5086169800,0x18114e61a118f5335c70c256f0d61703a85f568d121372),(5728352968,0x156871a39114f55972c7414764dd1321792393da3004c538c1a26786be6530c1),(4553088712,0x173d1a33225ca64f56533e30234c4c84f012b50c605),(6737483368,0x17125c52827c50ed7481a465402c7342253dd70200c1ac524293),(6505945192,0x129f11c44d0356a94661f014a1a51f944f23d1b37370324a57f3363),(10672636600,0x12f97c50df7a32d22e649b6d710672b1a67d70d63702593fd4057540c72c23a322451666a3997e36bf),(7117057144,0x16df7963620066970338101a769d6c40c01446d27933b95b5342550189537),(6038607976,0x129530b7f77ff22a30e1a846c04c647241),(6413282056,0x15f411a44c40e3c51c53aa2a27792501064528130d603a62c2b75b71eb69c1a904f5cc10538b763782),(7563224584,0x10021db1aa1bb6de4e63604a64ed11625961c51a01515624109218e3b2285),(6384406024,0x146f08d42402141b23d16e80f2313ea3ed4bb6640c71ab09051b7cf34f),(5354405128,0x103b42753e62277a44f81c1e95e70550c71fb5b42361ac312),(6333748840,0x17d467f5594f71f50cb8170fd71b5f62cb2b944956955112b1ad18a778),(7876775800,0x12d21ae6de38d6ba5075d925043445362c7992353e91ab04844556027337a),(11151525880,0x10e84c61b226900812f76e1701af70c11b5f53d15282fc)]
private def labels027 : List (Nat × Nat) := [(6005184616,0x103c79f40934954b1b00702302df1d01c066a7b3),(4147566280,0x16b041e2a780a6c380f39053a18878d4420d93a91b1),(5973121288,0x154013382037c79f1b27a48072454ca6362f4567),(5443139176,0x181141e14328f3843534963241b34537d24ba2e43922ca),(7159490056,0x109e75a2202a55897ef2a11b4369120),(5192755912,0x17d61b500e61e0eb8063dd0b36f369f7934aa47c7cf7fc2a853727367d),(4903758088,0x11911472b67df6de19479e23d38920e3ba4781b632644508855d),(6866101864,0x162325428808356667e45c1060680c465845d4471b7),(6833950216,0x15685b853c3821f539b1a54cc5123864ea6f314120e7fa30f5a601f7911b84a348d0000882ac7b67e90a8770),(11279071720,0x14041db0bf4cf37f09957d6c117f5075f01b928335f4137e40a473c2530d0),(8133349240,0x135c43c0114dc69d4a71764961864af1fe7b180173b1ba6e706005b),(7422574456,0x126b6b044103c4fd4cb3c10061bb6de2507c64a36b23bd1c9757),(4841982664,0x124c4d36b15f73c502a72e0b97072b74bb0aa5281d138b4471bc54a),(8039150344,0x166238e4d33eb11a1bd42355651419d27234133038f53426231c5910fd09f2351501fb7b9443),(9066589048,0x128440943539e2437183f72b726a6261500044b65381be),(5413018888,0x116645459f1bf0f11e40b966707e1e92582b7388)]
private def labels028 : List (Nat × Nat) := [(4508980936,0x14034593f539f80d6cd32f73e2011992f41c0782),(8131296376,0x16b06917c52d22e61132b11c124811917d42e46069528d1cc6047b92d84724735a5060814),(4640115400,0x15f92b56126d37ab5971c243b5621195a717d3570c85ba7c74931931e670a5de1697e50cc),(5518919944,0x15875a811a2c41c318c22063c6f03cb50206c0ab3203fa),(5609720584,0x10ba7df26f1c41a33490784f72cc3700033c980b6348254be1b7),(5047675144,0x148129577d33f1c56fb5c72a58022fd27601e10568828b),(8000671240,0x10ce1550060ff33e1a54f61c61eb0c1),(8700327784,0x17267f862f27f35a59a54b3bf78b0571c703f2507627ad6290d63562f325880b2651787fb),(7765035112,0x14596da58d65649c77104f5211c8647782),(5519510728,0x17037017360626b96d84517ed5a76cf2c12366450407b31c9),(9401213944,0x14837d43583ae1f467e29776643450221b6cc6503e21ca),(7417727848,0x16406913ef1d459142e1cb30427b3d4652),(4650695944,0x10ce1bd33f51f65b19d60726c1d33aa5171cc6bd2bf791743),(9625616056,0x11661ee1cd43948b09a1785414e5),(5851444840,0x16eb48609d5086b81ce50514c49d25133476905e00728b),(5133663496,0x11cf1616f913f2802174870706a632c1c67ae19a2d8167)]
private def labels029 : List (Nat × Nat) := [(6493628008,0x10ea3c33f46721767602d02e10b66a632c1991d0167),(7133351032,0x10f336646b0a12494f73c22d53456cc26768d2cf1d1585),(7679996776,0x168479648c3081d275a71e2031866756894d73fe1e05ae26a6655d61e652472a6fe4b4),(6476135176,0x133f13f30b1777f51d32c52f32592316658092df1645bc45a),(9034952680,0x13734cd09e6ea5621d44334847cd032061),(5216709832,0x148c29e6ab6176d40eb1d50c2771244783),(4676343496,0x11174f14a12ba69e57201c4a21f12aa31e3f72ab1b41d63cc),(5239564552,0x113429f6f83a144c1d72134a146607874a5092a45f63b420f07525f),(12402419896,0x16411e10ba3236606742210ff4f768b19505a5b25fb7d76294d67861d8),(8749570024,0x16f15be5cd6a92121d973137e4123bc0177ae47451d472653),(4387053256,0x152a6f81da26866612e8015b5),(7013993320,0x16df6833c01db1ae4ff0931f432d0704524d009f7fa4a02d8790),(4794613000,0x16f10e85683282da1dc32b6f25a33e837b5e44a65eb6015055b66306a86b63d34a56524c0),(5806754056,0x15d84232751dd5151a11d20931d41925ae7767a73fd55137d33d365),(6633977032,0x12d20f939f2434963e571738f06d3ff1de40628d45e2fb123447614782),(4922899720,0x142518d61d4fd5f745774a29c67e36b43703049321c4fe2417e97e31df6a2211)]
private def labels030 : List (Nat × Nat) := [(6653365768,0x171a44d03500f6f960e01257e1f022707e7451e02f170c7473e134b51c2986343482c382566a553),(8719911928,0x14277583d21e137f18480474245c3431065905024d035f3c754652d75023665852338b156),(7807766392,0x171229e14f0ff58966c1145fb1e2822055),(5408599240,0x10651751b20ca5e21e312f32f07e3dc0c56c41af7a71521fd45a331),(9913450168,0x10e40f06d123f1e43d00833415c43dd54377478d2df6c9553),(7546346344,0x103b2bb22e44d1107522d637b1e54c771759164c3214d402b),(11681164792,0x136662e5a86630b456258c6ed4775da13027b2f81e61527f33b22a0),(5958030952,0x16f11bd1e77b252f3250990b26072d947705c7227c25d151640d),(5904111880,0x173d7f645b13430d0b513d58d39b2607b51e826e79856056c1b1),(5790809800,0x13072e06004ff3fc19e31c1e97453574d67b06aa7b43401222536bf),(4986502408,0x179f1ea7441f51f01044630597664de09c06c4d666847a6517bd37a),(4303869640,0x114327f35a0137df7ca4e66b821e53435557c5d52581eb1df),(5345151688,0x10ea0dd18062b1ec3e62a446e20e70c7fa10b3bb2e46b64a302f),(5422557448,0x171c11828f15a16a7763ea1ed0d9764),(5607257704,0x11ee7486971620815c74371706574d472a0d07a1),(6199164424,0x12db2905f46821ea6b970b0b26a18171a55202714f21ef4186e62d85e1)]
private def labels031 : List (Nat × Nat) := [(5904702664,0x15be6721f07f563f49620681c5997855064d94bc5543a0),(4432156360,0x13d50496f837915a35e4f363f4ae1f132f2af1377c60055da0b875b47818a2dc5713a4),(7561194616,0x14141c43732c46fb39501947607d63611f0b71f25b3),(8711137144,0x16808206f83621493521f31f412f3d069979e14243446c38b17e4f5),(4760108296,0x154055761e7dd69246f0081f47074705967697cd5d66586e812161a),(5405390440,0x16126833803151f50237f75e73cd38a0204023f21ba51c12c1f67b6),(7532318584,0x129d45448f11a3806c727e4b805d57f5014127eb51b03d52e6581ac5542e33851f661a),(5387075272,0x11f746a6ca22f7f16a41027625ed3f018e653331),(6309767944,0x130753c04d46504a1f814a72b20769a80112c57b),(5798542600,0x166279654048c54e0e46821873b81767311f41861f98157056d226725b1b8658790480371),(6284785768,0x16801fa6c71b20467fe0b250b3d866e0032eb32667a65840a75155c),(5211793672,0x159a5420124d240b37028d4ba1fb4c470a467),(7173872488,0x17f645b6ec1fc58d4ac02112f08c3872af4d05b4121),(4496465608,0x141054f4a13731152b120d34c1096d574573a8094281fd111),(8429906440,0x17f824d78767b7a21974c21e51fe4262623453da77e6bd5e60f2554816285539),(8307402616,0x174b2b35dc0a204a5b009c2350c06951ff04c3b0)]
private def labels032 : List (Nat × Nat) := [(5164412104,0x16194567d802d4ac19e5042d05cf32e7a75d000c2661e655060520005b),(6191945992,0x136613e81f1f727827f01312705f15a4466383f759e2015f674d6cc8197a04130164d4814824),(5009926408,0x101449204e09d6b83390d55c00871700f83db1685a45e828b202),(9151663096,0x15830df7d85f422270e01d78f3751c178420308743447a765),(7981862776,0x139d1334556ea5867003393ff1604c84bb7836d62041b1),(5981984872,0x168413468235a65b46650b0931a579420539a46e2341ab5cc77c1d62dc36505256c756),(6025329352,0x16125873234d33797ea5e42067153864dd5056d268d5d32464a0371),(6486998536,0x126b16628412827461e55670656f20850320775b68574c73c261614),(6308394184,0x13d22ea11a4ef2c81c56b36741d53a556218620816023910b47a0757db),(6722063560,0x11916f92e64a93611d73492032091cc3cc68855071f),(9187062904,0x113324d58b62f02420a0501d30de0d43d00d110778d2d81fd0d86b5372),(8785401832,0x124d3d66f93eb6630a376f5113756086b81b05fd4d062c6695ac3c66c920b5c1),(6127852744,0x17d879f17573608d2c81c21c30b27ee2d44ae2623ff20c40f0775d11f203217b),(6757633144,0x12ad7124294976e31bd35832932520d6fb6d14d61536341ed4e150e1fd5237cc),(5737744648,0x16e42804440f41c212d04e07b1a139b8030e041b2504f84322bd20e22a04061a),(9148583800,0x15801d96743bf14d4f31de4d95d320f)]
private def labels033 : List (Nat × Nat) := [(7399252072,0x17250117870b403604e4ac0eb35070d2476c069c37d4608092df2103543050c154a),(9178805224,0x158b2e825c02c7423dd7ad2e7418211),(5019568840,0x10ba1e742326f0b521223f1f01ec1d57046a373a15c00331a49130e80b7bf4d42a38254be7b6),(6743571976,0x13075877926b17362134ad5114b55c766c5fd27c094239088),(6173874280,0x136237918181a64f2145c98027324c82462dc),(6638275432,0x14290bc03543c51507b37559221558f28335f3e15cc52e500751),(6584356360,0x10822161f34e252b72e3a522557f7c97c140f022190),(7632835336,0x17e11b22175f309d35e49f34e21b3db6043e27bf00a47c5e8),(5855898376,0x12f91fa46259845758d57d49a41b2184520b346d6780750526a0),(4756864264,0x11720541c33bf7f04fc5017a803031a2512b2156219),(4904771272,0x156830708f4976985dc1c27ee08155b7311ce23e5f646e48b21a61f2f03a9),(4785359560,0x125c33b2723645274f638f1a67d728921b3a6056331522),(6741519112,0x159b77d28120a3c81ec66668613549032e29459636f21c800),(7624047736,0x111c6f959f06b5565202e121d2553dc67015056070a0cc0b1),(6110426728,0x11fa7f877f2a77484a93611c374121e0803df3744b30563bd4e86a0),(5462296840,0x16f859a7c353b07b2e23026761f91b314155e3c675318a50e21f743312)]
private def labels034 : List (Nat × Nat) := [(6669977704,0x15c55570894ac53e62222005d66c75c0193814d02310ab5d03bb00a6e77b41d882456b4b4),(10267895800,0x17f900f08d78c81e2214e23532a56bb4165132f60557ae61f7f3),(10597139128,0x122203c15511a2b33b572e0bb51730454634d6646951ad5a647475743f),(5645134600,0x14a860016239e6d122310234e1b35b72de5d075447c60564a),(6482490568,0x17031477a32783eb6ab53c3b63493bf50952761842b23b0fe1932307fb224157),(4266120904,0x12b86d346f48629a10103f6272257047d310d3fe06c5f509b56a5780883350cc671),(10395441640,0x145b4f12262ce2144395e03fd3e31a27bd6e14b4431),(5858962120,0x16da39c2274374f07a06953654d8),(7801278328,0x17d659f6490a27f052b6664682330ad5695e322852117851e00c),(6872190472,0x16eb7cb1e10bf4ad5594f71c178449f2861743e32de60a68a605229312),(5627423944,0x182759a2c920d70470d27c68959022a26347218978a229),(5911841032,0x16d32b378b3765705e406e05d58811f1313006ee2414bd22b),(5011357384,0x11b546267c5141972e50362f755a1045d922c62d15f12b6f73c91ed6af6dd78a1b1),(5802269896,0x14112744094dc7bc08139845c22d4372bd3da78082115d66a6dc4737e86bf),(5929687144,0x122e67c73658d24866c78e14c09b6304c421000c19a40a78a7b65354f5),(4722359560,0x159b2826ab22f3ae35206472f3c23e941a5d713b78a7511113b0)]
private def labels035 : List (Nat × Nat) := [(7649211592,0x174a5627ef36b3ff64c66823061b07c1c9),(5117258440,0x13234cf4870a25c979d62503a23109a76500a74c7d007c6fe),(4660584136,0x12e080623250762762166e4d72584700554026f73090267ec5e6800),(6790604392,0x173919632b09d33b3397ad2331705d65fc4455a4),(7073669224,0x16e426d7e10af26c4f308634e0b95ee5cf0c50f82344150076d91f6),(7487338600,0x162e4c33496394ec6e564c2351266b45e37692c251b44b7e52fc614),(7347076984,0x168321356272d8027fa2365ad44b473),(6417989128,0x121623751928250a32355945c3303876183ea7881a95bb76153d5d65160a8770),(6893127784,0x102e17c68e3975702af317163785238685372),(5337521416,0x127d0623b605f13d1c36ea22334e57c3ff7322582942394db07347a124042743022),(5416660168,0x130752a5be43c58e7e21460eb1f93df23a38a2394d40906bf55f),(4866276616,0x15194301dc6a72e51c30783752f74652860ac29911623b34d0710ec0041df),(5534223112,0x104d0f56c654876709a5fe23c1a216b2f42f56be653200),(7457680504,0x167759b56e77f4fd5e93584ae34123d25569568d7b973c5b94bd749),(4263958216,0x152a7484ff52c10637e3e623e5c47a675d40073703825b1b656a4d83ad751),(5486488264,0x11b57f82dd7c42b40624ff70023f6440f10591d44cc2064e07737322bd2a118e652)]
private def labels036 : List (Nat × Nat) := [(5784843880,0x160d0627c32400d401069973f2094370e931a20f2367091df),(7668667144,0x108275f4270f30dd16d58e2ba59880665d8283ff69a7ae64e47224155c),(9577819000,0x175f0e60af7925324cd4e20591b32421fd),(10207429624,0x17032a77df6de6542434af54801916076b37d3345d750e816),(5550634600,0x142562e7f28120e221d6102b93146fa2a92445d74d451e5782194b0),(6142541320,0x103c6f954f0fa1ae1a33252452033cb4de43917068c70c1324db05e61f3cc1f6800),(8325937000,0x156e11070e49a6c14b21b34201795fe28d5d15d3246),(5058166024,0x145440e56352f6722473040a50c73bc2e7309733122),(5903452936,0x16831c400d0503472485f08197475d65602870e143f),(4375533256,0x124c4ef2492d60f42b147574f08b50839c05116a06d3db46047f33d6161bc),(7634911096,0x10af4095ea7ea4e27080934ab4ed38923423b0b824a7ae4823366e736570a28b7c8),(6059175112,0x145824b13468313605f5a21e43e513c5127150977b54f905574766a6b53b2),(5457971464,0x124c0e85aa2da00b15a52b5c40fd6373216af7094e152e48d6a0),(6886513864,0x16190f306512854024d48858e5296f42346c038a25b2362666513f906f28b5c1),(8419618792,0x154960c8124ee78b56239a0d56d55f609746e0ab1ff74c24e),(5625355528,0x12e03c05dc0a235e56639a0f862c24f3d91263887504c97e337a4b0)]
private def labels037 : List (Nat × Nat) := [(10241687224,0x12ea2a76d447565b03604e80e3bf7422500d647052d7194c94e17431c9),(5731256584,0x10657e11a31fc06e6292a16644da25146c025312),(4747610824,0x117156311246408b0232526c61093e53d80a73cd24461c38c1882f4685),(7247765608,0x108f1753282c815480437552980312b5944281050531ca3350cc2530bd),(5615106760,0x124b25459a66141c52c10424363c81c6107ff8221de56133d2c26e90317590c1),(6624237160,0x14587ab5f771401a0e01f132f2555436097be0ab80928e5945ce),(6592085512,0x15bd37c1ea57a4ec16c2563aa6293164e5522),(7891484536,0x13076156d33ce2d70332572a20596e217d4ea50231a4db085825554473),(5107789000,0x16412823620f939f39b32f4536252580205587024611ff61a),(8644414456,0x14e368f10307419739c6cd25958f7fa6b41d155f),(7732268920,0x118b6e45731653153f525a1dd0a26c30933a83e334b45e26315613a),(6392698984,0x18111f77c54364fd1d72c83be7061d423d0e557c63e4db07168d25b6940aa4c966a),(8780747896,0x11910ba28837f7a225c35e47b1357ef7a615041518a2c36fd),(5881928968,0x16417f817225d74f69d3de71b04f68d6e952355d),(7003810936,0x140c6e30f928f53c36154211230c18f4464a26bb25e1633c71fb2365781ac),(9837952696,0x15bd4a125c14d2275fb0a025516e0716ce52d4823a35b32417b36fe25f)]
private def labels038 : List (Nat × Nat) := [(6567544936,0x13af6ec11c27d5dc0892f71956864a243e0872d52604f024a0cf12047460b6b64d53a95713f37a1),(7470848872,0x15490f420d50b2796e02a40e544960979349d3ec4c17b6261312),(7690344424,0x10656630a32b452f74f50426225e1b9636056753443061),(7889431672,0x103e40e06b0283f50de2520591196216fc0e969a3c77bb1481b802670a263),(7449978376,0x14ce24d0db22130146580671806e2642ef7937630c1),(5163753160,0x14df2322183dd31745f13026529843872a624),(8414486632,0x17cb5d87a54df33a7356322b150b49a8061ce2182a47da5887b53ba62612b76526664745d7f3312522),(5882533480,0x159d54e40e5631dd6f573130279e1cd3876fc5c27e70ad49c8223212677bf5ab6947ec79728b4b4),(5241158920,0x118278933a26800d78b39866668662143942041758f7d27887b7800),(5229497032,0x124b6121fa76c2e82693e777a19b08e4f23dc08a6aa60a0f65d371935474c18921f0fb2a0),(5871680200,0x118b4304fd17108b3e749a2721e47797157681af61126a1fb01f1245b902f),(4783838920,0x126b6413621f00574c76d74213504342992f619355866a),(5347059976,0x104722100b26c77916a1512bd8092cf1052d80cd),(5404342984,0x126d1b24cd4ff20d25781702c69047a263),(6181935208,0x175846b11e7ac4ab2d143241659626e4da3d435950045a),(8757688168,0x141176c5ea26f55666146541715c00340054311b8194db721392)]
private def labels039 : List (Nat × Nat) := [(6520183048,0x173d3c37c459a53280a1a11f43cb27028c7b013176174c),(6793047160,0x14273af71c79f62a32476638627129470c6b446c040539522),(6251763304,0x14971b51e726f7fe70b1e304b27281c27073766573b1ac2a8000261),(6234270472,0x13c312a54c76d1e962c5ae6fa4f92360076be273),(8020103032,0x16407582745803be60230b81b0810e73500e564c4b15c30557b96516c224e7e822b72a582),(5030395144,0x15e50352754cd16208b35e20577532e7b50ab77e43a82453f),(8094035944,0x12bb5f92f91f701b65b19c7a40d778b1022774af452247642276),(4828527880,0x11b512a01443b02325671812f2775791e269c16b1d048d44e),(6116448520,0x14102786593b84ec27906907e0e964c2b90b821a709253),(6138215944,0x15c54970af3153084cd4e24ca1c727943e5273b91a93bc18a77c1be),(7913494504,0x13086327bc15a66652558a0807043785f86d230e36f2bf6af27a4197e55ce64a53f),(8018050168,0x10ce52f55907f39c1044c71b02ee52627b07213172266a000),(5452647112,0x126b18d3c35f72402567ef27c3932444d574c6dc190),(6824450152,0x14ce13427d5f70282b40bf49539f3254758175706080192ee06d0674120296e941945d),(6411501064,0x112a3917f846f27e1f30ae5660b91cd05879316422b5b1),(6232896712,0x13a127f35a1db1390643bf04a58a7940704ea551)]
private def labels040 : List (Nat × Nat) := [(7651788904,0x127e1132804bf39f6ea2017a65e06374c544720b782),(7565901688,0x13cf3eb6ab60e2816496328101a546372b2896365a155804c2930cd3b0756),(5588511496,0x12827f813f55a18c4960f152007e11d61c52d2850dc),(4539651784,0x122e4814572ec7f72d579b3a24b12f609428335f3c74c44487b60d0),(5556346120,0x13277d62841ea6022f73d02276182447e43261e63ca5a9),(7304481640,0x15c57f970b04e5082a414077624419947843a7af2c364744e2853ca),(5512885864,0x17a56b11493b66466076d179432d01028622a04466a42f),(6682135672,0x126b40e4fb04a17f31058c16e7b55610b70c926628768a431),(5662247176,0x12bb5aa6a928128865b3b87ee1c15070b91352d576d6a305c1eb3b97695bb27a2a31051210b0800),(4838170312,0x16777e156e21774f71e34e0692893695d1800),(6380381800,0x12374361e728a09918f1044267075173836103dc38a7863db472),(4337784520,0x14277dc7446f21bb0d772c4e63fc19571531f7052bd7a830e2fe47f4735e828b),(7566750568,0x175812a66139e15a20750544a0fe28c4f04402c27915bb7330b0),(5873064040,0x11cf5a80ee70b70d57c14042b7b028d6e7095),(4944071368,0x17d441c57d1d549640b5486d24f928e1a233d2f56be6a2),(6536559304,0x148128267c29e40e28f1d769731825242131f0b369f26729b71978a)]
private def labels041 : List (Nat × Nat) := [(8816579704,0x171629005f4fb4ab2034902711eb7021a80427fc0793fa1c9),(6562777960,0x12f92911e71da45780439e1946a632c32e0c568c23a0ad2316c06e73d3),(5060635336,0x181162f6f868f33c14629220d5a271879d5d56cf4f04487811fd2f57e9),(5662837960,0x10ba49e0b51dc6a42145c731910764e2650852930cd3ad07920422b),(8439051016,0x17035f42912b33024c75d97456905ae2942dc3942a821f17e),(4603961032,0x173d7392955e918178706460265b6394e63ef6383507e745f2de5a15513c612216f1574b4),(5780400904,0x12963c34e92c87440ff7f07ea4983173785a67b90907fb68502f),(7290453880,0x14c61335a854f07448a4752d35291ec7182fa4ae2974085031b44da445158),(10576152424,0x13af0f07a211e25c5657087134e017478d7e429844e16f076),(7051365496,0x157a20d3302993a823b6cc7d21735bb123305202),(5994772072,0x168482648c0111870333b678b29a3f12ee7b023913169541d28e3161387b4645472253),(6636955240,0x10e67922911ea02851057e24305911923e3de6cc3e915f1316aa29b61f0320e1229),(5280898312,0x17dd6927b238237560780729c2146cd2017ff6424a061a202),(6520730824,0x129d5197c46d467f36770808634159276748e6db7b50302a909a3006ee4aa7b93d4),(6169618024,0x140429e0cb74017f4ab34e66744a7932654e141960606f121),(8268132328,0x129f1333770021bf6610ca6d809934a80705a5663d876723d5904e73ec1a91cc27613b7983207433383ac)]
private def labels042 : List (Nat × Nat) := [(7200427528,0x10e817129e1a45043505470b30f825913211f0712eb3a01a02fc5d22a0),(7355986792,0x16842b862f6f81875e247543b38d3973104e070d64c2a114163726a7bb6950f66ad3163f0053092253),(5477600008,0x10ea4fa6150bf64931320a2a22182601374d06487855764da4aa6b6),(6932007784,0x16c50490df4a13b675a4f419210637e2863867d72157993145434845c36a54612a34a5092),(6573609736,0x148f2803526d150b1095c02a45f67242306a851e757),(9801114616,0x17f88201820af4f110f2880640b22a57d33de1701507023fb),(11567918584,0x12a66a135e4ca7ce7a86c819919a5606be800),(5950081288,0x12a732814933f06637510135e2725b240f7be36f1d644806305365868a),(5677563592,0x171a00f4f106264966034904e54807e5996251e037000504f51c4b62a8),(7587911656,0x18203eb32555b1d537b03f66c6753142a923064e45e70a6b5757),(7739998072,0x10f365f0865897622aa3b42396f728e04c1d1031),(5231905480,0x15aa6973b674e2e56ba6862053ab3452ab2cd7c212460f7813cc74c),(9434853352,0x16402843794693824f71c112f60337430e36f3426552ac121),(5783464648,0x16c56eb0ea2ad66235c0db01118472f74f67e2582392e42dc4d8092),(5127064264,0x13cf5f95495f474b69e4e42ae36e6f027c2cb5997f466950637d5447802302e46e71d0),(6796693000,0x16847252372d72882680b43296ea05a03f7172af43373a28923b0681ef4012b2298)]
private def labels043 : List (Nat × Nat) := [(5730442504,0x124b6123a128f1c42ba0640782b027c2710ad44a2b25af7bd82121f7a1),(5551926472,0x14504e33c36f828f2ba2b13012d31854ab71e2af00960a75327a0923b0),(11108369080,0x15b817168f5631b27a267e5fa2446042b215d605),(5885988040,0x12965f22902914a810f2b36b954219e7204b21e975e14e3883e251d3a0),(5284784392,0x173d71663b62b2b40a200815e1a67d71e81fb3690042a837a624),(4935859912,0x12b517c1811651c51e349681c14e2ab3e14aa59452434f338),(5726772424,0x10ea2b67234e933a55629a32f2b931a4db0c901e4225ce),(8597890936,0x17f85f421352972e6bb3743452b714843a285),(7998501736,0x175f2b81b576c18143c1aa25527049c4422fb7b6778),(6217922152,0x14fd0f481272f01a2575c905d7046a303a2b928335f12512b6e9),(6998171752,0x14a810f0282ba45510c67b80a78b49b6767ce4324d13571cb5da0b87640c1),(5042820808,0x12bb76c67b57d63c2480e511f3b9521415246694075),(6342491656,0x101378c32930b11e81a6672bc4db7384b3085759),(7060626280,0x11472b626f2d679c4575083d00d54793192bd0677996d23e95dd0433e27d0),(8316660232,0x129d35c2d20f94a85f728163204d2e138717d4f820768c69f7ff63348b5f573830f14b4892be7cf67a4f5),(5305089736,0x165a63a51922268240414f4f715a14d5c87206e022c57f5cf60180f08a3ea5617742bf8160e17e3)]
private def labels044 : List (Nat × Nat) := [(7382183032,0x12c04833ce21243b00b1bb4d218f0503392f33ea4eb2351eb4ba0d0190),(5501791432,0x10e636a4b936c15429204b8037136380fd71b11d4dd1eb17946d2c10dc749),(9038416888,0x10f344608c7ed5473b13cb2bd6575135b738c4c40292c27af15268538554a),(5709346408,0x119729c34c43e4d614e1327024741f22c35676fe1df43f),(7301834344,0x15972c433e6383e440b23e4c84ba073769593),(5825910376,0x15bd59f65f01255a7132c56bb43363d4d00c51631cb73707316855e53127a2ca098),(6428113000,0x14252167366324862b063f5cb4b73e341214c7475ab2933d32c645a108),(5550762760,0x111a70b45157208703061c55e2c77812f5),(7317199720,0x16df3f82c84ec4a43dc29463330f7fd24431b0440fc42f3d318e2856a0),(8672155624,0x15be0627722123f42c96ea8036c12723414af5db48e6db7ff5d040257669459328b7e5363),(6014606536,0x16846834a15ca35e41b49454716a4d717062d27b60b4b62ca),(7286128504,0x129e7727f10646541761d52cc2cb08a5057765ac76b31a5185d37ec5752e3219535167),(6849862504,0x14417232e65ea1595e45ef36066c2cc6f42fe3f23f06af15b3fa5ce1bc),(5347719880,0x16496395081866cb16a7762cd55e0f75bc0a41b1),(8250439528,0x17f27f02ce7316bb2475134da3d1),(5040597256,0x14d36b16023603b76a565031d4022cf18a0407643991d87b35951c9)]
private def labels045 : List (Nat × Nat) := [(5276572936,0x14ce6e40dd73614674102c7102d03ab5f613773a6db3b400332127610a),(6067485448,0x15496d37f232b6f269e11e6a42d1547137416244769678567331),(7286005864,0x175830d2e02d20f980521767f06464457c64c40a261782),(7559413624,0x10652d352518530262723973b5840bd),(9065559016,0x16d34d32d42fa21e6e023d1503266e66c25a56a0),(6630325768,0x180c15557a6464f77a416c6a47132d54ea0394d17a71eb4011ba5242a866b39941f),(6736424056,0x17f959f6ae7b22d611e80a4e23a573401c35778609a81901744e),(5549858056,0x118b2d754c39f3b86540412721e45c70193dc7f42a14b32c266b3f35a9),(4566212296,0x18264546931e76ca7103106e53435277c90051ef2d83945a5480),(6271179976,0x108465a59f0276174a72ce73e3062d96db2384d94742a358440d45d),(9836946424,0x14094a833c2da13939f6f24571b03b139375d5f17245e36e700c20b200),(5560405192,0x12db16d2e004d14668125c74077949817a76d7454eb31a7de21f076),(4973772040,0x17ab76c1e74593ae63c6d72182d57d747948b3f660a44218a2dc7b35ce539061),(6628272904,0x17252dd00e17c4236d47877415a020959932e2bd4706092ab6301f222441918e6fe17b),(5539609288,0x13d60024f16c705f4e65a22f26b745f2de6341d03cc2ca052480),(5997180520,0x11822d378b60822372d0a73322ee2a12df4157537641221bc1c9)]
private def labels046 : List (Nat × Nat) := [(6548739688,0x12e05aa0662031862e164c5ba0153d116f6fd),(5892339304,0x14e902422106404e6f52e13df1e925e6cf1ab41570a44e4c16710c1),(6317201512,0x10a14b936c0134356ab54c32b6f52e280d3394eb5963c933d4b6),(4717237960,0x16841f755727f35a17501b60281a78f2926442145913935696b42e36fe45a),(9586963576,0x128075226f35514864e6a82e45af55507c5c1),(6651263080,0x15f93c033f6ca7a21972e56fb55a3304981515ba41a3884c415b537),(6928313464,0x10494367dc2e61da2a668e10253e62224820c3b77eb3ec0c726652821f2851df),(4787535112,0x11471721e347b77a7666571302670382e7422236),(6492047464,0x15f911741e2e84a13952181061831515e749312b0a95a652141f522),(5048098504,0x14254e962b5ea1c26873521c136443316e32e2e90c97b41d166b),(7374480904,0x124b2372ea11c53c6463016960a01cb0033da3bc7475938165950fb),(5165661448,0x18112da25d05f6f53391063d757f71d2945da4701b45962eb4481e61be),(4483028680,0x17283d52b85730a10ed5ea6da33e2ec6bc2084373700f805c6aa0636b23a00cc),(8348340088,0x11172ed7356662d06a62ef13030e5df17b17e),(6625512568,0x10824274362e854239f2925a74f82ee1935fe6bd5ad4be2fc5ce3f33ac782),(7721522296,0x171233c6323292d37ee1d25082147ed2d07d37732ef7ff22a63775b7d201e2c13f00851d60f2121759743)]
private def labels047 : List (Nat × Nat) := [(9501075448,0x15f47c319b3463cb8157b04da3544a32f01a04e8),(7982078824,0x141133a0c66597ea35b1ec7f50e56c46572f17fd60b2c33e071f108),(4887448264,0x14ce7126f13af16d2dd1431e76a964923f2f221808738125568d4193ca3fb),(9563903848,0x156816129159f01159c54b2924510a70a06572f35553a076356b),(6506154856,0x155759f7e65ea7f16d870e65952c1c72254982864396f45d52f128335f0a92f4108),(6267066472,0x118d18036663b59a7a979c4866f00d17da19f56a8255bc2f5263),(7944605560,0x11ee1f739d1651274a141c2277ad59e4762bc2f63ba7880757e3),(8018538472,0x10847e10496833620022c82f719833e8071ce5207797d15fa4393cd6db2345f16a55fe57660b7fb24e),(10667796472,0x16412f96ec69768752f0741f516c3a549057f6c45ac78828d2f848d),(6779881576,0x12f95326f238d17d45269c30e72226545e0cf64a0dc),(5945597128,0x12c018276c4cf6497445a32d339c2fa1b03861830b35cc3e0535),(6112994920,0x169160d58e4ad1977940b315f5bf2fb6af),(5271248584,0x17034257c548f22203c2dd08b1ec70872e7f75db3644dd23a0a90851566b52fc37a4e831256c),(5373242056,0x178c3b564f39b24526c60879a4522fd1793f90d8),(7894987624,0x142739d43531502a0b44ee1fe3458012fe66d30a28e7bf0f70d34155674fe1d8),(10795342312,0x17cb5326f28234e20236082482ee7734162ff3424be061)]
private def labels048 : List (Nat × Nat) := [(7490404216,0x15830e45ff5150371ec2f21fe0c85613002767cd50e0cc22b4e5),(7555420936,0x13d66f87e23014e443e7c92cc74d1076af7d5),(7980018184,0x124c24b2ea27f35a1815802b40626ea2923022034b254776d1633d90a60c0798),(7036455016,0x141144c67b0b24ca05a77a3030b84913ec50e0005ce28567d),(5480848648,0x12ad43606204e4864e604b8035252ae4a23e522d81363d23a30407d56a4d46d93d31f6),(9464572792,0x12e07e681019d80a6f546535356203f7ef5cb30521917e),(7228984168,0x172863a5a84dc65b80e81b4e21d563c5ee0b630645210d6683f07915245a5),(7270038280,0x13076234ad7407315ec1a67d77a83d94070443bd02556c),(4762672840,0x168436679671c46a27838044c65e4443086d850b39b1d26bc75a09306e5453f71e911679b5cb7a77be1936503ba12c6dc),(5790206728,0x111746a6ab2d31d250804a18521474256f1cd1511700c561125815336901e3092c1158652),(6304884328,0x12b844c68f77249532574f6fb19b79562830a202190),(5629815496,0x16c57235497c530b4e42ec0bb3dd8132cc7453a277c6dd),(7491253096,0x181113681030c0a25866540cb3fc7b862d26a62646028d3f26475c1),(6848967880,0x15bd3d530d58d33e10426223c1a87b953d1d81a032a25342c),(4879236808,0x11f766f6630a327555a34714d7847b80705a039369a0c073830e3f62b242a5b355c1c9167),(5670149320,0x122e11a4635a02313ea0032384db6b430f2ff6d66c26be)]
private def labels049 : List (Nat × Nat) := [(5945928904,0x139731043e6bb1403dc2b74706d27b06957fd6781ed),(5162478280,0x161579671c4cf1b232b3290ff4ca0ae39501c38f3960c531175b1737800732e73484a374c5b30e1),(6698675320,0x10ea61541424d1c565b0212fa76d51770575d0b82bf14b1a82f53cc3fa2533120d043f),(8306372584,0x118b16179f78980531313d5306396727be0732e47b9090000),(4936023304,0x16801aa06b02113c5a03142be2f04e5),(6278318344,0x118b29d7893151594f67d17460396cf2a14b73c73c95af5b542a4be7db),(4438546120,0x12b86740d78037183563895d030e31641903125364a55f56b),(7215398008,0x129663b3eb1db43549281067639617d3174f232c6fc3561411444404855b34bd),(6046780168,0x142754f26f5307d90b23185c06182f602036f7196e6730372),(6445233352,0x16eb4ce13432568e0214f30ae00181309c3ff3191cb2a93364a36450401ac5231ca111),(7778238328,0x142d63b6924dc51f6e508c34e5b244f49865c1e915125831a05c4917de338),(5579442952,0x172862311819459175d05c3ed31b7ba7d5),(5768682760,0x16124fd4cb7724a71d36434f831c73a5c32283bd28b0d0),(6119693512,0x14ce6773d60ce4041d94c218f0932af4173b36c430423b7a72a95f569c31d3bc55876966a122),(4883122888,0x10140125294f631e7936135af4a31580920a87704c0),(5652723304,0x151963b7dc13976e06915e4ed0a731f2625eb23461f368)]
private def labels050 : List (Nat × Nat) := [(10607330296,0x152a5493ee27466f0f901b6604f71161e275d2985ab79100c320552),(5874583816,0x13673474ca2640ac32103830977c5fc2dc550095),(7776185464,0x116d32211e14605031833b1e582810903a7e46dc7d025f),(5050506952,0x13cf32362a12748709e7bc1f358d80e0eb7293f77d74392996cf4dd5cb2de1930a90f60a4),(5602066120,0x18112491da1271a418c0103242272f33c779346d2f479850f53f),(7512414184,0x162e6b116578c3be3251c103f5898027712447655e673c1df),(4945665736,0x17352d61a158c01c2d520975d0fe5bb3260041d1),(5758433992,0x13270df5cd4df60e2123f46f60e05c72a55f61e86fa7aa55110b482122),(4445279944,0x126b2b532819739c7f708034138f4e75435f5120415694042575111),(5156408008,0x173d4df53c3297a464f64419213c2d913740f35d6b45234477c8),(5051566792,0x16eb29d7fe4ad3010ff2507c948e2702891075dd7027cd32a553),(6793239400,0x136270132b6595290e0272227125798241),(5103385864,0x13513c526f2e53011f005943432c20738931b55447328b),(5546019592,0x158b62f60e5291f86cd32d40b2e12153b419f3d91ad80933d2e34673ac5533715e1),(7286414536,0x16982827bc6812e264439513c74632e1e61c02931df),(4983974152,0x148c82854532f0703321415ae2ab4026063a06c9)]
private def labels051 : List (Nat × Nat) := [(6710872168,0x140c6ec36a1bd48776033016a3ff5c231a6331936316aa3c65e66061221a0782),(11197435384,0x10bc10e1a51024cc0c51af0a52344b34606453312a0),(8644441960,0x11cf4971963227402564683410b93323176696c02fd78609b6ee6e8),(8522393464,0x17235aa3334872401465860d432d79a7382cd57601f3d4025),(8741889016,0x165a63b5aa54f49957e4c20eb18579a5f63836283342b247c52e2f574c3050fb782),(6406936840,0x13231ec6566e57846030ad2b212c4281e604033557b480),(6138517096,0x171266212a80c25d6745d44e432d09c5cf6cf2b714c6688013361244d85523b2),(4927166152,0x15877234ef7523b847e6de34780724843e59e5ae1ef12b6aa30a7650856e76e8337),(5547670216,0x10f34c60ba50a81246579413c5ee0875034eb1de1fb7505243384b0),(4630060744,0x11172e80db5dc10351018633908a2a137d2655df2e775360f4d86065b33b2),(6985128808,0x102e33a74e3675114b54fc35e1941ce0517326e906f756),(8241162760,0x14e369839d7923737ca33b34e6675748014913442c14726c937252254a),(7800248296,0x148143642333c80557e5ca14a76e5c456d0fd71b62974514b6850a4756),(7305870088,0x12ed3c51d97146021e37132480d55061c675b79377e26533d18e0cc),(6395090536,0x12b111e0cb33e0f55e45895b21a67d768923c4451576a25c1),(7614242920,0x14fa7d81aa33f11e12f2ee6893453b33a83a24e75a13b945e0be7bd3d466a)]
private def labels052 : List (Nat × Nat) := [(5339400904,0x146a76c0ee0747a21f45e443956441678023c02977c825340204),(4730912008,0x11bf2492d73412af31911b7210d80e1),(6435424360,0x10e302d2c96c30de56f27c0675b677175b0f653143a34251e5a452334f6a26a0),(6711203944,0x14ff1e57943430050b82ab3bc5c664201f3d11c85781520b0),(5927753320,0x121648f3231186076e062564c2e93447fd5d71ed0aa21f),(6958562824,0x17f619176c64600880747b0c23553452f640534d46100c77c2c7),(5939109064,0x15d84c62542ba7d94b51957422502a43462603a82bc2cd5213c66551f26be7d0219018),(5392279816,0x13cf24c22f34780d6c673a3707993b94db34b0007e3061),(6034462984,0x143c4ef69e5a30d72c552512946357f70c5c33ec31b415348709053340),(4859198728,0x125a46434957e1c357218c50743210711f4786af1052ac),(7220831752,0x161981034a2924ca72d0f14e04392422ef4c80436d004c),(8056821736,0x11476e31c110176856d6db3ba34b6a86d00d94b60323352ca),(6190185160,0x14fd12752534c3e61b308a1cb5c368a),(7210508392,0x10ea2ed15963f4f88155b666934d1997511df3ac),(5595974344,0x156e2803521c724834e1f979a2af43326024240f2381a022b),(8990061544,0x15ea14f19767938750d2d916a45f09f34b7af34f37a1df)]
private def labels053 : List (Nat × Nat) := [(6423313096,0x16ef2682b172c2b001c35075c14873b4825d75161be3a4),(6554828296,0x13cf3514cb40939e81b04a1f450906c4066304616af092202),(5150316232,0x145471c24d62b1d91c53525b235014226243969c1cc34876153d7fb),(8703333496,0x156862f14535e5704ca3530ae0e034319b46e1af4061260aa05321f13a5d254a),(6884968552,0x118d56e50a62e7895f70060464f36cd0514de2993037fa4ba1ed3546942cf06f),(9127930744,0x145863a6801186611d93f45103bf09d58c49f2483557323b41745ba7767be1eb17962678851a14b1b66af7832240a43ad12137167d),(5648397928,0x159f6ae0ca32b65b04b3473a54945a735662d7c74843b941343a1ac4471d8),(5484907720,0x16196771a34993024685c87045cf3577801201ab),(8417950840,0x11470e64b935868e09d73425207e7753b330e24401e3f04f5),(6938119288,0x18262f949744d6593760011e92603785a65b43597e305b),(6523709032,0x114335a6da25a46432530b6081e44322427955ed7912ac43f),(5921683048,0x13af4c600f27507835b7f70705275fa74573a5c27b11077eb8012fe1ac60608856b),(5816841832,0x135c2bb2e627566107f2206e015c21b66431d2fb7fb3356e1363),(8235764728,0x17966f83c02e61c45ff1a351019d12e5922016484eb35d6ad1e60bd),(7087181320,0x145640c0df57e4ee35e3475330e00f166c4f61e93742b90971e83e31ad23c0444485d2),(8051689576,0x181f1137d460e26f28853469013035f3c72517023483686712c6)]
private def labels054 : List (Nat × Nat) := [(4641740488,0x106b75254257e68652071e40b3604a63a23db4892d81df4e84f5),(6818761576,0x139d7926b10113612814a170b2e26d14e749d6e65ce5b1),(5498865928,0x15f93626820ed14f48710306e0011d436b1445a112655568545d),(5148092680,0x10bc3c13c026f59c06e67e01930f60467a5236e8079363),(7194692728,0x16df52a3c325473606b4cf4bf7a43b521e3646350c569512b12105b4e555f),(6727355512,0x136c1d94b208e3de5e7388769365),(6312945256,0x13667c55b849559c4867313ab7ce7681416a563130e5b4178516111),(4946225416,0x16412f96ec40469733368752f36769d1f516c56649057f6c44f978828d2f848d770),(4706049736,0x136230180a25c2ec7794264de0d14767376a56282bf5df36870a6fd4670b1),(7075335016,0x164000e0116d13022977be7a03697b605201817b),(10995122872,0x175f48c0df36a44c0064b572934e11d19f69f3e159460f18e211),(5772741832,0x14fa82044d6204ef2801d71392a649a2432fa62736b70568c78557466823c56760545a5a9),(6607997800,0x141044d55736c1872804e64b531063f7753142f14bd4a57e5),(5105855176,0x11e103514336d6f519f49c0fe3c76682e77bf51b24e1695b35d2),(7885255528,0x108242719653208d78c3c51a33be3986ba36e4c708379a4f66d53df52600574d77b69561c66b808),(7885710856,0x10354b81c57347b84531074b105536f1387cf45a)]
private def labels055 : List (Nat × Nat) := [(7731238888,0x12825cd32326c1b037037d0731644c94a5),(5825620744,0x159a0283b60896964170a57ae2f840a3ca371),(6104675944,0x103b62b0f41c374a42164349865c10d0716ce3f67cf5b3372),(6714707464,0x13d660d0da37346910c6397e274a0340014a63df31727069a24a06f2732a0),(6693932152,0x171203b75802e6a952f7060d71ec2fa22d31e37461138a0d33f0448394595535),(5270391496,0x173d1755ff37534e1060b316b60f6e86c9624),(4929574600,0x170118129e7721bb81737622d4f61706fa10a4a076a02b16f335),(4824733384,0x108f3771db2c874f81b1c16c305806d25e42e06c0915f13db1ff266),(6704384104,0x168068202828051100868e2c532d5665ef3397d36356c43785ed2280f72fb6dc372),(6029315272,0x126b7ab3791436200f44ed42e40f4402467834bd5956bf13a50f),(5870099656,0x165a22e62e0932722526cd6252bd1306d20f70157bd37a),(5522819848,0x163a5f770647e20d49b37b56222576642e2343b97803f63c62eb2872535222a0),(5191843528,0x140337c75221768e38d6c302c7316e571820343d15f3ba29b5ab2c14a04d442a15d44b),(11967819256,0x141032828a5f307410e27962981564876b65037d52d34852e7643f93a92a0),(6955460200,0x14977a510016237e43903a2cf5671893b254a),(5297744584,0x175857a37f69d66c07e27c6f41e024f4db47a19a6dd3fb)]
private def labels056 : List (Nat × Nat) := [(5388545224,0x144163a6833804df1124dc11538d0bb4ae45251a4822e47cf6477e567d),(6361249384,0x16ec50a0af05071e5fb3811e6688),(4693163272,0x10e45ea3333826876037664521e91402380560cd749),(7188588136,0x14c662f0af1396da25a39c4ed16e3834dd0ad61114e1c64051486d9431),(8634609640,0x10dd7d81a73843c22091163a20a63fd5c600912c263),(7455791080,0x16b04297c02750c682335b3d016e48e1312510d91c03850bd),(7203953512,0x10db0bf3671016e238627116e7a76680735760cf3bd0880dc),(9389075320,0x12f94145e58180e37df1a364636d6de18f58a5203875e30166344450405000dc),(6940087048,0x17e130d3ee7991070913880ec5782533ca052),(4994943688,0x10211041c75b277338947f44001e1643686b5759),(5448416968,0x15680af77d78f68e01a77142b38a4bb2384787213d37e872a0d07d5),(8453782648,0x17121717a223f0960fd71b4176180a54123da20f1d138b),(4509128392,0x13cf6e35f461739e3950595ec21866c3ea4b346060a38c2100f75d32fb7b73d3),(5714709256,0x12bb32860c2c80b559838d3e528676a6d61be1bc7c8),(4981079752,0x138e2d24e24a65b22085eb2bc3160751564471b7),(6179110408,0x165a27f35a7f259c6a76a12a52272253ab38f7457321de0d368a)]
private def labels057 : List (Nat × Nat) := [(8106475384,0x145b2752da6ff0f43492ce07e3862fd39021c5fc7b3098),(5177781448,0x126b39162e61e6ff81e0b51622262ec3102fa5621fe5a700514e49128d30a70215d6584a56be061),(8230875112,0x175841168215578c7e667f37f3530806b77d31e04b128335f3f03921ed5163ac),(6096919816,0x12bb7010e47c40d772d3415fa4531515e73931536422655de0cd031653749),(6157933768,0x16151c218465b38d01c1b379d50214e58f6d25a63942a87b73ad7f313a),(8368744312,0x15bd6733511435976630a31aa3950102aa25e2594057800ec40a6dd),(9723700216,0x15b800665936d2d463c3e553439641715c1c63ed3db48b4f9824),(10052943544,0x156829517c4f768125c3971042205204210d26cb7174766906a8616538),(5651261704,0x126f61739858a2bc42250c3f371f55f),(7905335272,0x168044c2ba2261d55476a31411073ea0030a68221eb69c399),(6993189736,0x13c344c6968061e539a49022c1a67d73e356102b0fb),(4363048648,0x126d0495491b278b16c39b0511b95c37d21a8204),(6210812680,0x12b519739c7f708038738f4e75435f54bb120694042575111),(6086671048,0x12db39d2ed7d933b62707e45356d2555d530475d4d641d7e07af535),(9438317560,0x182765a81137939e1e32d157937e3066893fe0ad05538c6167e8743539338022),(7702740856,0x175f7255195f40355b839f31313d1fc6390086de71e35744911f55e5b500c1236c2211)]
private def labels058 : List (Nat × Nat) := [(4701724360,0x14fa7c44a81aa81e4f70d78067942d96891cb5ba4b70b83bc07a1223a07e8),(5693185288,0x16833a114365f6b93bf68e5627662af0d16a82f0),(6538016872,0x145457774a0ae72d5347d11403a277b5f17eb631009392),(9072056296,0x16125a86002a667b60264f09d0237621f137411d3195ae5b73ba5760f64d93a320f70a50f),(5703732424,0x142552a40e65b4e21c158a4907c95b70072a85853a4),(5871130216,0x14e433e3a518503f4945a77670f806c27b1ba616),(4975009480,0x140332b2e57ac2a231e4393a64841d63bd1ac),(4870168264,0x14584e33914a125718f50b72e3a75e42316304616e71d00cd),(5682936520,0x12a733a6601030124f747e4634cc2647d13a85a65ab7bd0cd157),(4802575624,0x12900ee69e7e24664ac65d5907f40973111e80445ad6886473a9743338671),(6035666536,0x17f97775e51393ae1593bf1041943aa58a7b81323361a25b325f),(8235093880,0x141033a1dc20d45152537b2053ab0a750d3904913441250484c1),(5470522120,0x12e846474e3553dc08a68c30f5d313b00c2247e83ac202),(7635704680,0x111a0bb5db15e3f767025848b0f734270a1fd6883ad372229052),(6794590312,0x16984fd3ae1a576e6754267fa63735d2392764d45e82ac7e8),(6635374696,0x138e3af6b31774e43a70585d56d20711a9)]
private def labels059 : List (Nat × Nat) := [(7868832616,0x147d42971a03514504d0d76960bb2143241fe22c5476a33a223106c2b723570c7930097696780407e83b052243f),(6331439368,0x14581344df76f6ff1763b10b65016db3704b75f53f247c2c76585754a5778),(9450657640,0x13cf1aa0f070f19817f2054d63ed28c69c7693373b2652),(6614504200,0x142d79c1151f06c139837b21e6c60692d51603b33a65c62e751c4e17e3),(7028173576,0x129608f1171ec3e73182205d91143b42a155e3c65d61e64d866b18e2537700220c1),(6063019624,0x137c7d461770e5863b525c65d5db20c6900a658f6a54bb59400c2366b2480),(6153820264,0x137703c29e33a22f3ae3b62f72f203f6676fa10b550076),(6433962760,0x11cf0dd7f94301554cb22f30c43b0b27086e56cb34344f3dd7c14f23b71266647653d1),(5428284616,0x10df75211557e3b80215c87d33b149838f5e036980b66b09220b),(10658480824,0x15f20e348301111537f6f510e64d1cd20800532135d3b93bb6ee5b54d468568a467),(4990618312,0x11828050ca6f52e205064b5890c23df0d132e0974e766956928c1de3ba66421a6046e71be3125e1),(5760218728,0x16df6734364cd5d441c6796c12a21291a64764dd3bb7277b944b241),(7724750824,0x103e66f72c7411865663435a76353574b735d3bc3340aa1527b7385),(9033623416,0x126b44142d5196f91fc6de3243f71702b71937a07e06d06b23bd5e81a03ac757),(5325678856,0x14c68113be13d2a53e509c5914c407a1ac3fa337190),(5158002376,0x108f4ad3bf6962b05045db0d67a62f442c)]
private def labels060 : List (Nat × Nat) := [(6973533304,0x13d662b3c08123820996c147b08c6cf1b980b25112c29804874c472535),(4585117384,0x17233c11650ee2753986ed3a227b3903c94070d0),(7862620024,0x12b80620f070f1c53133c20f12f20b973a17414e0725a630a5dd0435184485520bd),(7781741416,0x16911343c37c56d32754920643ef4f308608c4497e05182be0483d41d140a7d017b),(5263903432,0x13cf7c52dd4c37c44097b27527a25d45a24c73c43b738a4da3d100a0d9560156095),(5943056488,0x16eb61213e3233c53f430c7a219c2c94e21986a40eb6f058917d4de03a4195de2a8571743),(5210881288,0x16df81e3c23554766377023c600a44304860621f0dc),(5091469576,0x103b5e97014ef7b216c1d575a5075c81fe16e1073c76b44ba3e14610d950e81667d),(5877828808,0x14d349e0c63c81f34ee6c126008a13014e2fe5a642f45a),(7866771976,0x15866c61353de5e06180c03c9092305614),(6923208808,0x156812812a4e93eb1390b408359057c0b30e919378823040d3ca0b1),(6670732408,0x135c39d77f2ed7f055a7553cb56d3ea15331b8163b2),(5414575816,0x17d640478926f1b281b1f02d40e071e0d24a619b4325b636f5b43cc1d80a8770),(5516569288,0x11e160d11a1bd45928859c6747a25295252ae6b85346f46cf3cd23a31a1447fb578371),(6851946088,0x12bb45b26d03c1554f13ce7c34e438d2861a61605ac5d07226a80152eb1d0076535),(9474149368,0x13cf7286982547bc3a70705345c43067c654630f07351d8216be6533b25b1)]
private def labels061 : List (Nat × Nat) := [(6735721672,0x13d212a7f869376f22f32b4ec0cb6c33d077a35769a46080b3e26787e5),(6551374696,0x11a37444996a70ff6816031f93df24764c80f1cb3693364073d14437db),(6347815624,0x15683d21800135f370b2cc47047830916451e21f480),(6788600584,0x13d636c44c7727ac5774cc3b16213748156f36fa4c93d3285),(8087999608,0x108d8100933e50705e031d4c56ad5ab4aa7cf3d4523500),(6469007464,0x108218b6414273d514328f35281a04e6f533e1e53e523d39647961845f5cb3bc2fc),(9867552760,0x12f93d66821752ed4b84ad66619e50116006c4404827cd6c2),(6165072136,0x118b0662f714a3d723e6c42672e75bb658022),(6862621816,0x175f71c4c32e85e272c2ce05d3d879d5907eb4052e73e2585),(7327022968,0x124c19111a2880a249920d3e755b1e54a26673d93a626a4187b4365743),(5933533960,0x16d34300af4a936128a2b175a6761fe2066434535e72072bc5f13da77401f7af5b36dd3a4),(6448211560,0x17252751542c947b15e0e93db56a4077094731b7),(9501291496,0x124c3777480b516c2af1b33dc20c58f6684016344152f5595),(5317467400,0x10b44f379e3dd60120c7b52ef16b51d0630f234f07c4c1),(6108379912,0x14033085420ca34a2ec3e78061fe23e3de6890683a62a97377fd53a4a557b17b0617c8),(5305805512,0x168449779f45567f81a5110eb47b7663df09c59e12630f6ee4745bc4bc759)]
private def labels062 : List (Nat × Nat) := [(7011683848,0x182656872658174866151f48647e1a14af73251a0cf5a41ac3e0571),(6743264104,0x117c11048802739c32d4a28023a83ba3e13d15931d861a),(7955321608,0x12b41593e817d5266f43e2354537261),(5423368456,0x169136750b56613c3743e33ed56934463017810a60b4fe614),(4966694152,0x11cf19166254f1bd1843e40911fb0486d9),(8213492584,0x11610ee12738219d2793e55ef0873557f46941052194e8),(7358725240,0x17f65d81ee3661d73ef3e64d779b42e7715ac05503864e1a802665515244b1d134f17e),(5423959240,0x17396ec54e2756a91f00233e70e02723e42273a67be4155930a4472219),(6193559656,0x139d69d68e3e83027295b07d375c0d110b3e2287359),(4764826888,0x16df1666ab81e21274f3b51f857f6890036cc2fd3e940630045e4075fc24e6b5751),(5722770184,0x14367365d405733b63f36e53e6221d40510ef59942e2582f13ea6c054477e7e04076455b937a743582),(8298523144,0x17d61b53eb1133b80ae7290c214281c69a69f2f836942a12161a3f3),(4924456648,0x13d611c36c0bf6a719c52c77135d4db3ec04f73b61b76355d),(10919625400,0x17121ee7c500e6c701421220a1f85c70e57f44003ed73711f69519a04c),(5697244360,0x11283ee27430858e81236d78b22374618342e0035c34d92cf2a878a7e3),(5792598280,0x13623ae3ef3247b527602910a4434733e057b)]
private def labels063 : List (Nat × Nat) := [(5755893352,0x146b6d36835425d464f21e43723c0d33f0032),(11084189176,0x132777f2a702d2b100b0ff3f14ab67646334123a17412b6aa16851867d),(5121158344,0x14c32d72ba3822b12d31f55127176751413d95b73ed8196b43f219a48d0000c1),(5948320456,0x173654f3586da45500d2725c84531837b07ae33d3053f37c8),(4580792008,0x17d613e6e35ff4b83f40366566e51862502a10716947904b0),(7655741416,0x11721810546ab3f567403754b11979d43277342b55834b4c57504d42fb67a6be17e4c0),(5088992968,0x129581802d1d373432d77131a5bf41a3f634f2ca1c97d5),(6029178472,0x11a41460342fa1c75040d23f7808),(6618434680,0x118d3f82ed0275145ca78b7083c40830700a03dc6f37e73b77243c634836816f55245d121),(5194894024,0x124c7582b851902e0142c563f46871726050340506a40623c4a02367333f9516),(4854077128,0x17894df08d4956f25a357711472b3fe5055b65b77114db0384426d03fa),(4306425544,0x144138e7f86ab69e1c132d3e520524464e0aa1232611df3fb),(6643103848,0x13792786d82d33fc35048e11d2582c21e62631691bc),(4749235912,0x16df2db7e10df76c2d20f92e674e3751067d37d74532153b43143fd5430c733643851603209220b121),(9899294392,0x156835c7d82c81973bf63f20666e3833fe2bc04218e337),(7532190568,0x142560d27f35a0da3765ee63d10d3ff7756cf6337116315b4555480)]
private def labels064 : List (Nat × Nat) := [(5116346056,0x15d84255be5cd24927e2124bf0342524cc40022a52d38c7db),(7762416760,0x14fd25451443e15e27120e5135b74014027de0a47cc),(8176086136,0x135c21653658a17d2d55992895695fe2fe4026c93f3312),(6365285128,0x14fa1284036ef58e5ff1954210b623b07323c2303001ab0be000),(7192623880,0x14041650148042f71023ab3b126242b77b07701e3544b62fc50f),(6281844328,0x16235f476f0ee6496a112e4392074d60a64053ba77e3e17026d90257c8),(5313047752,0x13cf2db5e24e60410e71f94344de34d4061ab44778a),(7581875320,0x11cf3c845c5090e273b3e24071ed7fc),(7500996712,0x14502ea0a111026f6da19580d1f408026440821d73a03070c0734427216477b3),(7113090664,0x14091d948a36780340515f63e4717fd4192c6),(6845316616,0x118d74b25d2884ad1c564f7f518c0de0d45a714227c2af5b72c240a7db),(5053720840,0x16c57391ae40b11d2cd56a4076d97d07b3),(4813545160,0x13d240c5f436c59f1d919d14681b3975b232f7465f642e0a57226d076a03132a),(6486170824,0x103b3af6124116f876c32b5141f349b2fa1ce49d28d3f66bd2e743a46c40d2a0),(5921216776,0x14037775e540e2ba5f36e53aa6b87b85fd2d556d7750b81321a24d950c6dc1117a1),(7107585544,0x108f1f73501404d10b330340f5d072234b7023c6443123)]
private def labels065 : List (Nat × Nat) := [(9044342632,0x141026b1b56233f512d0f13d738324a21a4405160614f5),(7943575528,0x14115dc57a57278b02308c2d177959007d7b01ad1056147a1),(5413899016,0x14256de3b51d572e37b5b273e67561041263712b5944bc4bd6fd312),(6076938952,0x18277282bb4815491bf06b11535245158c7ad47976d56d3884136ad70966a),(6103612936,0x16eb41448c8051841bb04e3c82fa4c701064349c5135ac77e61c01f02f),(5482728136,0x124c40901d0ff2140ae2f214c4152d8),(6071080552,0x14a136774f64d34e5b07687c94394167eb16403d82578141f),(5037070024,0x159d2131b263f2af0e53df4177a870c7eb8195ed5581a26b61f257b0d0),(5469863176,0x13ee7f221276e2ee5cb74d17959630f41803d6fe5a9),(9014684536,0x15e546f76f21258d7ea74271d61840f38a33d15b4194bd261778),(10116987400,0x168429d7d675870155760038230272d64b3393932471443bb78815041a1ab53d0c470a5de),(6082436296,0x160d6826d464f80368635336e74241b49063d63e1b86d0552273),(5535607048,0x14df4dc20a4e441c78f52b7427aa7b970961f0e120b335480),(6177790216,0x13cf1472e076f5422d30930516755bf6267fd41d2306780be2937d037a824),(5710453000,0x141e3821a73847ed7940a00d15024e72f13bc031),(9108366328,0x179262a4ad6d819d00d52b6c16bc4af73b5d727a0fc42f41f6a0)]
private def labels066 : List (Nat × Nat) := [(6896821768,0x17c55e90066d478b52b0413ef66642069005c5697e04430f216f),(6189234280,0x16193912b46615624212185b27da3111414ba6ce25b76153d16f539),(6472842760,0x111a3c01ae0c625d47538f7ad10d16047611638a23842240732a),(5293643464,0x12967165cd6ae42353c04a08632d3436fc50680141d1531ff51e15b4d550e21f57b),(6462519400,0x108f71c42457a4ec3a50ae6217074d67332f004c606204337),(7936513144,0x14254d373642464649929a2c57623863bc5dd0c3042),(5628234952,0x18271662db5403614ad2682e22c53101ce4e04262891074912f87cd34f),(10564173496,0x108242724d5ea0f120c64849c11f05564e236825472447),(5886433384,0x12373ee29132868f38270864b0ad1447887ba7190d947c428),(6713595496,0x17284295b82e05f726f63232952b33b5c419f48b07347c1d85ce42c50f69b),(7081446520,0x10ea6df1911fa11731313d5ca3c20503325fa3863450e975447a3c612442a1d034f),(7256292472,0x12134551fc15924016c0f14687292aa24242b09a1793f60cf5b559353830505b),(5960169064,0x165a72846a50a74832555965958d3b564f3c219564347725e0c01c61a842c),(8159596408,0x135c42d58124d2694661c31c75ec7047175eb2155023572b22870a43e05c1),(8379091960,0x149748c0144a11d981267b8236de4653de50d5fb03942e4ba71f),(9103234168,0x144c46f6ca63211e0c243466e13027b3347916af22442f0b043f)]
private def labels067 : List (Nat × Nat) := [(6962088808,0x171643069330c7a24ee64409d4ca05d40035d7985c143f),(7539336712,0x15d82b64fa1337b26b965b1f87104ca23e7e72a10a681633521f32a28555c7a1431),(5758757128,0x12ba60820519211457c43268c7a830349c3160261f25e820b2ac4b4),(7793335144,0x166242959a18742454201b5721d56bc4333195430c070c7fd7de7b753931217e),(5083409608,0x13cf71203b45b74833a53000b65b0f54ab19e43416046e4e712b0c77ba2f01585842ca7e36e1202),(6539006728,0x162f43580528065f6d80361012fa13c0b63066a349c2280296944857e5),(7772464648,0x145b24b5494367147f50835db3873060b380f0a663117b),(4924017352,0x10af60c4c20394376db3035881b963619367a10548520b3b2),(6078322792,0x16df6b013376f74460208621d2af7680713f24381220d8808816),(6601461256,0x116611c10f33f25a51468e18f2256034395264d03dc08a4840cf316095),(6870682744,0x16e424d7920413fc1d44ae2d06750d625974d23b13270243a1d02a8200),(9446435704,0x13d56ec2ed37310c45743b53b80e04a03405919b2620a91b659417e),(4809219784,0x148f36a43c60e7f20450d708c12e8022970875e034d769026088),(5144280328,0x12ed40e18408b6a47625450691b31e21b93d93b743d7bb4135212b20d0),(5916069064,0x113457350a7bc70643e33079916f3ca0765d202f),(7251445864,0x16ec5aa33f0c668b4ae5022091af63e1483002fc74316743f)]
private def labels068 : List (Nat × Nat) := [(9080174440,0x133f65f3f43670de4f80e93700687b06654400f60560150854486b27334bd582),(6751325032,0x144181154022279269314546902165621e3897374f923901e1a24d42cf73c75167d),(5250181384,0x13157f24b820d12e77638a75b071442164),(6842213992,0x129d2e02490643676fb74a3417ad7326cf1304c544306f),(6842669320,0x14442b13136395b00583557a64d613056923c4387194720f2338),(5082504904,0x12db6ab2881f32d32861e923b0c929b4454727307f372a),(5366745352,0x14c641e62017205408d78c33c74e30c1e32574464ab2062aa36f7ba0f70855a425f),(5968947976,0x182724d5985d455b6660f170d2014776cf79b64849c3695310d37985604474e55a9),(8782783480,0x181f7c42c40b280721412e18361003a1255dd5d74485e6),(5844806344,0x16c572513f75a2e170d6213a24497c700924a4131881e626357164a371),(7706243944,0x139d2c43b578b3f177a44a5da15f01605e6d6224571229),(6248003176,0x122e5146de2d45205fd09c7862a909a66d3362a344b45d),(6858034696,0x144c51467404a64b63c7203e672b1a63a230363730a03d6c24bd6dd55c),(4910071048,0x124c5d80f35197f944d1722e652f0360663f163850d7072086a32f33693344152be808),(8602242040,0x10ed0db06b6b30368042563970f571840821d23d57f63672468d12348544e),(6390697480,0x142541470102e27f35a5630bf51f04b08182806e7f75c044f2ef2e94f04068196ee3d110a5d60923125d2)]
private def labels069 : List (Nat × Nat) := [(4968060616,0x145046a3c054f4245301c76bb16016326e4602673c636872a3ac331),(7791274504,0x16630a34512b017f6cb81c2460851d04fe790),(6847711336,0x11751361aa6ba1143d70a70e545245356d3741632f35dd),(4670955208,0x16df42543c42404711e6541767081d558a1292480874531511e269c59543f),(6826840840,0x12b845412a6d343067f0741f32ae08627c80f4700715df00a3e0431),(7513197688,0x16a95562a645532937b7f78022af0d67b15d779138545d),(5335170760,0x14565832f958763b6e34cf03604a63854d2aa2864f876832e2ef0d9535),(8340536440,0x17cb4270dd4f16ca5d44570930e07ef26456947f6f75dd1387094d817b),(4316274376,0x145859b00e4ad6d449411975c4983df0b337077631a0720b7385447),(5441071816,0x159d2744594e20eb64d47f0176ac16f4be7b3111),(6660224200,0x16f80e477d1c21c150b3fc49019b38f0873931744c870a7f345a),(7993229176,0x165a45b2d76b925c34c06e80219b7663962f61447eb5c33da77c67a204),(7393839976,0x164068037705462a37302c03435345c3700ad558),(5983673608,0x140c0ba49254233b80d80271721d6d557c35609b2c341945d25f1b7),(8255498104,0x117c0127ca0cb49b1e54c777a2257733db1ad73b45e05e473),(6393509992,0x16b06616f652977345f0912987833055ce)]
private def labels070 : List (Nat × Nat) := [(5538015496,0x145608f7dc2c80ff1f53754b53320a546002b4d81f64673f32c6),(6561811576,0x12ad5366630a30276493b81c15c92f212623978d7bf4612a3443800),(6089574664,0x171a46203e00e1876990ac1af40027b0044bd),(5433174280,0x154e06b5421c53844632790581b30396d027a0d915d44e0e157b),(7251525496,0x15aa46480a6c145c3552356136b48252c75248084f5),(4692612808,0x11664a93614652522640f85743f04431527331c0),(5858036488,0x15d82165c54fa17c63946629204b2d42fa34c05923d36b1373706113035da05c38a6b47697b929357b582),(5124406984,0x148108f46f13d5984ec5251147f480107a7ec61f467),(5973424840,0x15a86f64683ab4342ef4701881d121f05b),(6192098056,0x114746920d21e4085eb393068778),(5241969928,0x15f246a4f153245901b0231851e52255da81d3903485fc6e13fb2a0),(6032882440,0x119146b17c25973841a7b7808156),(11264899960,0x10ff6a12452f254d5cf2e934d3bb5df5cc4d446c),(5390936776,0x140c0240b502a39f7ee6563aa2a21f95927670e501970764c3b42ab28c26a37d46d07a60b65868a5b933178255f),(5848684648,0x171c4cf6fb4fb0232d419e53e6225db35746e2ab3ba21a5d3063032763),(8956879864,0x156846f25a4cf6b32572f749a65d3f73786c05931577b30cc4f54c0)]
private def labels071 : List (Nat × Nat) := [(5689292392,0x17250654cb7a909e7340836574706376aa6f77b421f338),(8044734328,0x142528f47e72e01c5ee47915162d51309447131b15b5ad79706f0dc4f5),(9019708264,0x147e4ab58a5d90b92010395d520708a28d1994727f3),(7620755320,0x136616526982343b36709980a7135c901c8022625f80c83d923927601e1a213b53d1ac473467),(5611199752,0x124c74b7a90b41845593dd2b73b74f9482336474),(7522458472,0x173976c5ff4ad4752921a133b6764a40d25093ff0b75583e279768866b385),(7522913800,0x104968f5d457e2ec08639567e5fa4764426e75553686fd190),(9104738824,0x172316204b13516a4776112ef78807161f5d23ac),(8276659192,0x124c21629f62f4fd3c11ae46636d72e19408c1065eb7992ab7ae4785b40d96e6),(6681344104,0x152a3517926935971877f10f464616c04b5c95d94b23964791e05f57545af6456fe),(6046989832,0x129d0491434f12497721d940b6b761047617047082206a47a7e05ab326485554273),(5766921928,0x115533a4441c147b50d1e86367c71c66e916f64a),(5807901448,0x10827d810f77266108150851266c4797a031b47c2c702558557110853f),(10123600888,0x147d68000e3c00bf67210e52c6b81ce78431f3f73dc66955180955c),(5013495496,0x152a2e040e0f447e3243460b666e5011e246e1ad2307bf46c6be),(6610081384,0x13d622203c16110038d7342721291405ac11b0ab47f056394018)]
private def labels072 : List (Nat × Nat) := [(6320716552,0x16ec00e1bb2451946b872954d5db38f7da23a3a67ae2eb76a60f20b7e3480),(10545234616,0x148136229167c4246ca5a33550fd2cb7f42ab30a61f763),(5653829896,0x15d83d51801b56f976c4cd1bb7f07102d530625806a6044823367ba3f04d46470f2473730),(8687249272,0x124d0bc4837fe7a48073fc2484210b96486132fb03d68518e6fd),(7435822600,0x14253c35731aa70e1bb1c114d65d1d457f0874840ab4913447657cf7d5),(11924662456,0x181178925a1d95117412aa50166941a4023f64825df0f60044856850cd),(7686919288,0x14ce37c16548625250740b4d03b3405747169),(8920377208,0x16f11554353154874c26cd7297c662d0f751e1693e01561a0),(8271812584,0x11104882e652f6085a73e901e04334800a6d66164fe),(6405176008,0x114337f3010cb58a2486d26fa298489467),(6206346856,0x11fa7c459a68748a41c69d6f506625725c78b04b68620329728c13123c30017855222b17b),(7749373816,0x161248a0663182a206e76e4ea65721b2f628335f48b07166d23036541944718e595),(7425499240,0x12ea48c72360c79c34936729a38d2450576675db0704493ba40107a236088652061),(4872322312,0x172f4c70b92aa2d57c64764b73e15af4421385bb48d552),(6577289992,0x145659b0bc4e91496a71f822034e7ef7d148e61807d2355765dd69440a7db),(5866515208,0x108448f2177fe11501246614a5fd13731121b6a541f54a)]
private def labels073 : List (Nat × Nat) := [(6769819144,0x118d59d1841c10eb25649027c23b12b2c24432c33683f3331),(5845719304,0x165a26d1843c203458c6a632c6574913443344221a82eb4a358442c0b0431),(7032088072,0x11362da2134925dc7a44e646564d5996af52e1e642f),(7868078056,0x158e81045719741c34e2994931790771a012137a6a2),(9850558312,0x111705427e7d404654b5080343e44942277623ab4d16a632c3936113032f114b5211b81d65a9),(5301329608,0x146949515a06e1fe2a42cc4d141a0560c34d569b),(4688287432,0x140c1e14e91db4640785722c54966675127c979b62c23546c),(7116860536,0x118d49740e46f67b4906b771752626a7915bb44335918e),(6738699880,0x108422e7e162033a1f574a5c949806d4497c75ac445500778),(8005947256,0x140c4fa0df5e51102811bb49972f70814d7b854d7a80305b73db66873855e12c1645ad2a0),(9360903160,0x14ce4a83581c52214996a149a46327779d4763e11fb678685253338),(5407230664,0x11fa68f27e7d949b4ca6761296cb08763e2383f61995000e1553),(7538610040,0x159d62074b4bf7063a503425949c258461),(5354208520,0x166f10e0ae56f65717949d738392365808031),(4961572552,0x155749e79c14f6668281b32077ae3f653a80b4e5),(8939187064,0x10490c604774e4ec1d34a449f32f0e25911075ac14e4713ec7fd5a60cf571)]
private def labels074 : List (Nat × Nat) := [(6156211816,0x16f837c1817607295cf3cd2674a0753808),(7974753400,0x142d73971c3c10ee25a4a12e27134b243320811f3886285b55bc60506f),(9754306552,0x148f6835b880578712d55a2ec0bb4a257c6fc17069f2943fd3da4600c97502b22982eb51b0cc),(4550022856,0x15f92847d86a96b94b51d430642b4015584a35371ca431),(10976985784,0x17f65576ae0eb4a401077b21a62860405e6347af50e5bc72a59517b022749),(9388045288,0x11f727844c2810b54a119d7b81b368d1b869476a2f060634f4a528b0b1),(5193558280,0x12f962a5971c46b32323532fa5c977a4a666775c23156441609a4131881587b307c7e9),(4195342024,0x17252ea4b936c1a34a71d507f64877157477427655d),(7290325864,0x148f4094a87f06ba3411f923d62c2b760946004f75033d3d45750a8770),(6334074376,0x17165875f44a93611770816a446822766e6351371637ff71169c3da60b67a4c105b),(8100246376,0x17dc1aa65f48778f29a25214216007d7b57767c74b11b64aa48567d),(7005949048,0x165e33f25a5dc38211e58d0814ab64b70716369a66407131b7221ac13a),(7340010616,0x162f1437c41754f101339e15a4ac1d319e2773604a679e2ee25874d4c464544547372a6a0),(7180795000,0x11474ad11e33e7345924347b54eb7243e16b63402c6),(6251707144,0x101b78b1e43c44ae57f2cc7da24f7802cd0cf0f651c552219018),(8185276936,0x12b667346b48f77743012d80480e08b57d6387b84af06911d14c16844015d749)]
private def labels075 : List (Nat × Nat) := [(5577358600,0x17a316174833f1c24ec1952d13866db2f16941f22c76164b0535),(6886591336,0x11031970cb3503933b74b10d95e63fa2fc3ac),(6244306120,0x16153c31492c949f34e4b272b38911f077204),(5679352072,0x10a117f0704de5d532e3cd40534d4b346d23c80b6ac2e36b5539),(4742618824,0x16e421659b6124034c34ff6bc41b59e3142ab12b57661c5dd3344891522243b24b4),(5835074248,0x146b5cd0ce13f2134cf4bf5306814b518f1d22564d71635ab6e97fc04c66b0d8),(7170451048,0x17251660126a781a7ee4fb2452c58025cb51358f3ec4d90854b650022b),(7696967176,0x135c7f860d4df7b26a43a735327766e75d4b70940b869525b3ad5b318e553),(6506575048,0x14365634b80081c115e7670587455695ab685),(6525963784,0x17cb4b936c5a84ef0bf34974e34780755b18c4ca2a26bb53431f43911d12612b61b478363),(8670826360,0x17036ec48828f45150819401c72954d3a84ba7221997025943d3338778),(10252651384,0x158729e68e1ec74a8063aa0872554057934bb46d36f0c47b60d0),(7194902392,0x12c017153613954270074a4b25c25641a94ba0a94c413b0d94bc1565c1),(9786048184,0x142342467919270d3064de61176b70c2391252677091d64bd6be782),(7418944360,0x17922e67a91a72d14945923b131e01970706d4b32bf4be385624),(5068782856,0x144c4a853c4bf65b72f7004fc5620ef1515f65a11b40c71206ad090798)]
private def labels076 : List (Nat × Nat) := [(5840571592,0x117273627e19d4b574a0572c54a41f936b6b60954c0),(6955814008,0x14812e825d1598034630e762541266d4da33d4a04c142c),(5935925512,0x16842db0a13231612913844c265442606731a28c0c71df371),(7155077896,0x14c31154963df81d26730f7692be6af5b36fe),(5185346824,0x11b53a11811a439f13c0ef5920a742042e0a50944c421c7e006300438b1df),(5976259336,0x17013c101327579c4b867f59c2ae52705827c08a7714c57ba0161d17c8),(5663407816,0x12f96806124c67c048760220d4fc7420b920617d26046e34d01e1ca),(6252038920,0x15835192e82755d44f74c776615109763748b6287e4261),(5468588296,0x181f17101121217f6767ed6435476895036c44c821c5b56d9),(5217749704,0x10824797da42e3ed4c93bd78a02f),(8707286008,0x11fa77748700d4ca2fa34c67e3932072b907d5ba54660a33d0a4554),(7468629112,0x180c4cb64f03f1e92331372424125463bc20f18a808211),(6172505704,0x14cc8020f81de5dd5945bb6b65d62a834f571),(6836456296,0x158e4cd4751ce56677a31f4f827c44a76b2de6286042fb0cd3726a0),(12795450040,0x14104ce03b35e5b27ef29727b3e18095dd44215b4d52e34be1ca7e5),(8445865960,0x18274fd2e633f4cf4dc31808379a23e73f64c6bd1ed1d00535e8671)]
private def labels077 : List (Nat × Nat) := [(4685728456,0x181f79f0fa2d637357a7d957210e05008c0ef3874d039049d3c63926b64a377c),(4892563144,0x10bc00e1c45dc2214574e455a6c17291424d131b3695d1764121),(6372924616,0x15687a354e6000fa0b41976a74d21e325721e6cc4845cc),(4595457736,0x181145412a4d34e93613823495a23e47157d12af5902150396fc7052f366518828e75002b537671),(8583735160,0x11330e680c1db5d404e52c09337b6f027958949048e5dd4d44287644bc5b3),(11484089848,0x15835f46830e461e1b209e7bc41c4863d04ae32416a48e2b923b0174d51d05163a95376b58242a0),(6751343368,0x13273ae7315c74cc5fd71d3931164d67fa4da),(5259673288,0x15d852a4cb10022f32b39b3de4534d747637862d1cb69c4022663bd5286b5782),(9575284408,0x128f1844d26275ec1f132f3f77c11cb29458f6ee2c15d61f24d86bf582),(5031512776,0x10653800f070f2d64557797be6264d9236),(6425803528,0x18270e43804ef20d7ca01c2184e05032a16364da4785dd33431640d1577e956c),(7725202552,0x122e24b70833e72d1a52183431f949810d20c1076317a02384db0093ad0b1),(7014427768,0x15974593584dc0b44ee35e6793986b86677ad5e76bd0166e64bd7e805250f),(7917731704,0x16ea58619880d2fa4dd09f0162985b535461f5936476be32a),(5189232904,0x158124d0af67f1c34e232435038f23e4de5e015023c7fb0d86fd3f3),(5356616968,0x122e4df6ff65f7ca40f5135614132c7340052)]
private def labels078 : List (Nat × Nat) := [(5908176136,0x16c56416f14fd1434837e64dc67417619e4e07ce01909b30f017824553),(5251775752,0x10490022802da1d918631e06d63104f2bf4e1340751),(8180000632,0x16ca0644e212f43406d2603fe3a875d5580aa06f595),(6064544008,0x14e343c2e873628a7ca63f6c67791fe35045f09f15031d27609042a1d13e0),(5462518024,0x16ec1f77925324e45860ae2792060d53433b13d70e50d14d732c1e069a23969c0f61b84d816f190),(5357676808,0x10df4f73b509318c0de0fd6907884021a25af7910ec42a4e5),(8995120120,0x11fa5ea07448a1f301a4e64a644f6f40a64eb30e01e4bc16f3a4),(7592524552,0x12786b13eb6876a755b0e06f010d4e781d03d447076331),(5897927368,0x145051472f72c3b11a63936250676181cb1c62c34e85d2800),(6359596552,0x14e94cb5f713905f12d1bb3846bc54831c57c62d23a7b50ab1a904f3007214b664745d21f749),(4432666312,0x11dc0453130374755292563971046e512e3dd4ea2df2e74aa5d67e8076),(7171454152,0x144181146b28002d41c25c2ec6a402c4687452704eb31d1c94f5),(10217799352,0x118b57346f2b36b94e44ec12f72031f3a83783e372727650c263652),(5180397256,0x15d812861d4dc67f65466668640b76e7154ed7684e72353ed38c0d339242f0886b5),(7850695528,0x14df4ee14680766759048e6573d93ea5693094a0),(5209538248,0x17d635c7230ce5571724ef7d970e4ee6446ba68612f27715114021b6fa7ae5a63e23c61ff7d00fb45a5a9)]
private def labels079 : List (Nat × Nat) := [(5358267592,0x11e16e300e2ed3586b906404a64b32d2640f84f02393341ff09051b51e4731be285),(6000450760,0x173d7e14f10542d767f3293022796d564c1b97aa03d51d2a35ad5bc535),(7009581160,0x108242d7f81db4923828103764f232c60111635642e1444855b31564bd6a2),(10450927288,0x10e863b6d36f826f52f4f31947710a90c91ff26679874c4be03171f2c6),(6600349288,0x165a0e853c3084f73756a44f414a67e2cb6c07c25934d8535),(5853780232,0x13cf7df33c21768109d4ca73413c2317aa1ad24a4613a98004f5),(4936170760,0x17d68117d83800b45e26ea1d22ec0868282204f66897c668c1af51369c15053a6280320cd0cc5a9),(7271850088,0x129d0474f716c7310f116a5014204491eb00901e685),(9051403240,0x14581fa28471a2ed5f77a97c37ee5795b02644f847943250665012546152e),(6616169992,0x13cf49759f06b52c56f5345cf3030a54934f907a0be36866b),(6148832776,0x14fa25428010c1420e56376136315df),(8201161720,0x11473083221bb4fb1764ac7465f02bd4f05fe6424223a944774361456b),(7426090504,0x13074270e31877352c47ca16c0504fc59226080f6111c611b15f6ac4484bd3a405b),(6605846632,0x14584fd16258d7846277794af5457a63897ff62610a614582190),(5645510920,0x110f0db0fa2b34a103427956151a55e4d90637644fe3e05534b4),(7481986936,0x172518d24b0273ce21701b4d24c24ff10e08622c4794322a941a0c90436344a34d5763)]
private def labels080 : List (Nat × Nat) := [(5983024744,0x13916f20bb7d325562969058830f3c90ec5fc500),(6245219080,0x142925a4b832944667950147665048201e6a2167),(7399619704,0x16e315528f02d8105e21847d947556242122d5020e95da3e960450c0be1231fd7b7),(9333189496,0x16846df36c1654dc4bf65b1d354510617d2ee5265031e27bb3e21c9539535),(5464853704,0x182062e17c1624f747e6810412fa5c95045c042e28335f6ce24466d1684787cd5947af0fc),(10469737144,0x147d2bb08f1da3f149b2320ef5050c84eb69c30f4456a0),(5451003496,0x13cf45436c6f914574e07436d19e32f3ab1145060a9),(6496295176,0x16775f22b83c37f903500677d6496605102431a550765c09f7aa650),(7138199656,0x12c019750819e5073de0f73e021f1df),(5902084360,0x14ce32711a72c5091c61264025d760b00753732a),(8966928232,0x146a50a37c74853c64f4ea11d25e5ac14c3886ad4a37d5),(5114080456,0x173d1da0f070f50b2b06ed70410d24760a76a35906f),(8844879736,0x11fa6ca3255302921f074240b2d50ac6254ba31d2cd50c12205b098),(6729423112,0x16622e043c6b370006e49f5db08750d35515111f23845e178419778),(5796787816,0x166236650a36c6630a36976f668b0d42473ed2515cc2d850e652),(5731560136,0x145b36628244c4921c212d00b1596f50230011fe70523a5614bb49d13b4d873015750f)]
private def labels081 : List (Nat × Nat) := [(7673876344,0x18206d45106d810e6cf3892f16a810a32a),(4621686472,0x104957322203c2dd5117f75ec8135054db07128d7835b350f),(6744788488,0x150a8230cb26c0de5121e9491344168428645),(5791017736,0x14e313654c18f64439708c3877326255132461643371112a0),(8488995832,0x12b351475b1791a91cc7cd42a56b),(8302990456,0x11341134245e25157ee1040e01063197f44b709a30a3360ec2be236122),(7124171896,0x16b972f6a125c2b05a74e776b4d95b52c1645516),(7399951480,0x14233b61c172e6084f420549076651730409b060),(5225832136,0x14ce13f78700852b7ed5794942621835187911d15a53a402253f),(6663202408,0x15197c50f95633f53522f270479b7a806a1d10d80a8770),(7936729192,0x12b82955495f73aa2035893303a23b966457651a440224749),(7280593768,0x147d5737d80db0114cf6b34fb74a1d32e15b02973305c22352a926529851b00c0f255c),(6123542632,0x16842904b936c59a1bd0061d704e07b6cd64d6bb2150c81301443e961c51c6af5d26a2),(8745569272,0x13b835e35372d2726010a640031d51d4a3688652),(4791896776,0x17d80334877ea49f39a73e78e44051e47c70952e688204),(6765725800,0x126b6e45bd7230e351f0ca2fa4632d017d3835ed5d17bf51d00752e2614b0)]
private def labels082 : List (Nat × Nat) := [(6534024712,0x15f25f75200d55036f375e44a23434d63e8015fe27a6d9550261522),(7899255928,0x116157d1046b837e4f637448e54381d5613b97ae5217b43681ac6536fe),(9678809080,0x160d1812b125c4ab0b913570d5e05136d044524e4be52255f),(7573716088,0x18201726ab6d43526f60591f126407d09f0947226f712c1a81ab2a31d05237903fa55d),(5012159752,0x117c6ab3583f41a72e55660c281c62119f5961250f75ab05e5247b7),(4474525384,0x16e45f95732b406278b5252d06275c014208711b1502c210a7ec),(6078851848,0x135c5323086bb79e7687075263dc79958f26a2f072a),(9312547816,0x148156e4b943c5ea0463bf07f4f30e752706762c1300c049d7385c676153d5545a520b6fe778),(11783201464,0x129645643617573533917a7fa5f5801528671),(5411965192,0x15c58205292342a356738b),(5277690568,0x13270e852a51945412a3910021431491b21d901a4fb4657080217662712154372590917be2385ed37d41d3346b55b1),(5576501512,0x124c5c513e46b40380c43577d60e2884bf1f374152b2fa6cd10d24f06846d440765042658),(6163311304,0x12b862e62b4c204b09d52c6d52a44f806d80942804274c2e3),(8740437112,0x11cf21637c0ed60c54281269607f69949421d6c064252d5dd5af7cd3f0),(7176539656,0x14a877d6d13f12d150324f56441669f5ac49168d78d00a52e4d869b),(8906462056,0x17c553c04552f5476292f64122e9786551406138653)]
private def labels083 : List (Nat × Nat) := [(7507509112,0x17cb5d829d35c4c33f560e7fe53050829c73422c2623171407a738a2a93ec4406ac00c1d01e65ce57b061),(4538834632,0x14236a926f0141d922d3a83147225215317bf2c276153d2c75523b2),(6335425288,0x16c500e5320645ca6085487043460b611d7ff7743421230a46dc1d833782445a56c),(8292216808,0x140c6b90ca3be80e4e264f1855335ef6672ee50114149d1251ad4820905ad4d8),(6230128744,0x17280110a216c5ec77906953407d42b1254892dc02b47302f480),(6176209672,0x105f06416c0eb0010a03fe75d06a2eb15725f824535),(5497953544,0x17231822915360376083d049865c4530a06fa3a347c365394480),(7409667592,0x16eb2b427e04e7f057274a38d3975252d14cc6432995c258852112428700053706f1df),(8991492616,0x140e6ca3a77ed5743345386c9614),(10114285240,0x14506df61532314f32233b65d7340ef7d139030f00a7cc07920b3371bc5390c1),(5653675720,0x12ea27456365e6b90500eb47b0101cd6756f36a553a21a7af61f08856b0c1),(5603854600,0x12bb2c053b2862997a809b2384b3063808),(5694655240,0x14c64147ab5574b936c53c0f414d3a57945d907e3934eb05c7fa5693e92652987b4338),(4311733960,0x163b28a5148101e52526ed65c2151633db28d6ce51a64e53d2a8219),(5879355496,0x128241e7dc48367453e6221b362946e0a577630f66d4224d564502b6d65246fd0fb),(5066926792,0x116200804b23227761823b2fd7883696bd0f70071e660533853f756)]
private def labels084 : List (Nat × Nat) := [(6496835176,0x179654011a62a7c027537353019c1f572c4b56862036cb2183e64200947be3d11ed1641c8098),(7764082552,0x129f2740ed2c809e13579d3451e801e7b92465411b11675e1),(7296745336,0x13a15ea5421c252f6ba33970d74d21b06a49d7545cc2366c28164b4),(5301053704,0x130758335162e7c429e65e3ae18525007017a5fa5ba54327b52120f0426e8092052),(5754526984,0x10ea5cd49532504b08163f3d00a74f848e5e02f36375442443426e71c017b),(8574003064,0x141048360c6b94e480314a54570414209c0fd71b62d0a57ff3094a00902c6),(8419986424,0x17f913622f18f0eb07f10d20954662621c6784d57db6fd0525d2),(9710550712,0x13d27f954053633f0364b508119e5477da46155f),(7343446888,0x16ab65b4f717f63c45c1195482995f531d30052d01639267a10843f),(5287189768,0x103b45b08f5494356397e236d4906d50873b35f109a0405b1),(7322576392,0x10dd59a1b255a00132416a6956d05931520f22a043f54a),(5036351176,0x142d13e2dd60d69374436754b1045625f668c3216a531d6ce5dd01e320584018),(11811416248,0x154c17737b43e7c96293ba7ae01524e3594b4),(8158566376,0x118d5193c340e1b20ca74a2524cc54d6b74524d135d30e4074aa368111778),(5483891464,0x137754e0da13611247e25211954845363e2c22a806f7e542c),(6291929800,0x142d49746254f09e07b2926675a77bb3090d8447756)]
private def labels085 : List (Nat × Nat) := [(4213626568,0x17167266464993964d04f247664c6b47651a85af55080815655d0d0),(7393131640,0x11ee1c46f25d44574c20233021b35d555126e2a0),(6464043784,0x165a37776c2ed5864fb6105964154d5552),(4504329928,0x13776ae11222167660357c20e5310c32416fd743553098),(5557171816,0x15bd24d4b912d7087425fa66e2355310d30856855544be653312),(6297427144,0x126d2787896ca3d75ee38652680f69f12547f5554487e9022),(4850114248,0x127855604d6764684a44986d51e945f68d2df2e43b2),(6392781064,0x11cf00e55778976f05f5a221440b5e76103b70fe37d28d4ba6ce2ff2df4192047e3467),(6092209672,0x143031518715451129217f2055ec4f617a3f765c5d53fe3116265585d342a57550f),(14836183480,0x11172e84591ae2b15592407405d93d881c1605e012b60575117e211),(4956015304,0x162f25425a02a53047e55a6793531831517c675e7de30a6ad0294d97bf01f15b76153d),(9323357176,0x14ad65b74055b21e49875e28335f01616b7bd4f5),(5007834376,0x17257d673925a7f10b46b37ee6545770eb09b7b43d355c),(8144538616,0x11fa4976f86f94352811b25301541f064308e4531e911b82548d55d),(6938930296,0x16df56304660210115e50d36b7a655e6785d66b54e8),(6009842440,0x162b0ee02d1c552b5c76031834775da1fb0cf57155f431)]
private def labels086 : List (Nat × Nat) := [(8957095912,0x14586770da2c819c0cb06e17d70757c07d1c66334da61f8255604be65372a3ca71f824),(5281119496,0x13271665f92e855957d22d4b21424f011b4f95612381b6190),(5176278280,0x161554e7f22235626ed0192993707517c8),(6042965608,0x135111c11856343e0a011d4eb3a65bb359399),(5989046536,0x158014f1c346345c4d11cb5644162de7bb07a0cd7db),(7786092520,0x180532953036774f3845651020960a57be1533c961b1c87cf5a4575),(6928586344,0x143661d2682b15663df2bc03038a78675401e46142f2046a2),(8919622648,0x11662db57a1620081e42180e55ba17319368d3f661c2fb5677c8),(5325245128,0x15684c668362b4646e51a50705a07c90d12bd20c2b72944d940a1a01b17a1),(6284099080,0x10ea3a11bd1394a132b1fe5695514d42367516fe1b7),(10863739576,0x16b07f830d4872e56036d559120c07d56a0d3528),(5057457352,0x131568b7f541b0b92273d873e3b31e82942764785d642f65256c56b),(8594082808,0x17f905460274017f5d92a450d16e5ba6d24c51b87cf04c56c7490bd),(7681937272,0x10ea1184a80b469d71e6cd60359256d04f369413593),(5104899784,0x171203b56e12a1962ba4751fc1ec1857672996cc27b1ad55e6ee5244470cc1df800),(7177079656,0x156e1ea08d7e619d14d2437341fe56f1f141732e1af0b730a0254c10bd)]
private def labels087 : List (Nat × Nat) := [(7754327560,0x163a75804963b44402a1e35085700836cb0c50e91af6d276153d1fd3a0671331),(10375429816,0x14fd53246405f1bb1d503975e5da60f571751),(5734394632,0x113f0896de5722060e281c22a29b6e71d10d8749),(5832201832,0x15734b90ed0bf14f5147a207f5263fe04f66d2be6e628716f743757),(7226764408,0x113e4b92da2b32f770d2cc3dc7055747bb6f7348567),(9760803832,0x161213479203527e6b304e07f12e59e4b113046c575),(5296728328,0x11cf3f435230b4f41352602383b957667a44e3721b1),(5464112392,0x146b4351c25305771f07b845c2e10b62d55ac6311502cd5ad1523b0),(6131059912,0x158169d3c45ee73268c55166818a578),(5570013448,0x15873151ae7945792d50ac48b2983922fb2f01ac5b3),(7057204840,0x10dd32810f57a1ce8025881734bb3e18090c35e6200),(8324452216,0x126b65a4416734237e62fa6767466214532f10c07747cf57b17e),(6393328840,0x103e10f4ac6bc22040b76734657c79b78527b5216af),(6183938824,0x136a0ed68f49254232b26819757d78b49f41b7aa75474738c1ff0007b3),(7483337848,0x15c508f6ae0b51a457e10457f70266a7b74c0),(7073025544,0x175846b1034e42c910207e57f7054eb2354bb23843812476153d685523)]
private def labels088 : List (Nat × Nat) := [(7324122232,0x15495f45802c84cd0a22ce34c64d6b74b206d3f2474385312),(8557580152,0x15813eb1751c51a764b54d35026466e2076287e04187cf18e3b2),(5389356232,0x13d561e1aa05d19b47931c6100b701725b7f337a0fb582),(10139405176,0x158363b01d0363476e53435a03960f80a918842a15d2a83ac),(5720685832,0x17a94ad32500b34c54d5923f77ad0b35da12b5d31240421895841ca),(7062702184,0x14500028181711ea1123746256ad0fc585),(6842567800,0x164043c7dc6976b35862c55205482c20d37987645b9552),(4417902280,0x165a58748833f1bb63710b64e7912ac32a6524e5),(5822679304,0x17966d317c7c01a419d74f24078b4631d467e20579a5883c75f5664),(7041831688,0x163b4cb66181281a7a47ca15a3ef5892e156f4202bd2b92f307280b0150d97b44487815e648d6fd824),(5550161608,0x14104b936c0bf5ff14519758a2d11921a624f4026042512b204c782363),(6653925640,0x17e145412a58b6d467612949f5db6a61744227217536d65de7f30fb),(5721290344,0x100261e02416565f28a0ff70058c52700c445),(8500147048,0x15be4116d31960af2c86f27a258d4ec8034af5db76e7d33566db19f06c5061315587cc363202),(5104503496,0x159758e07e7c609749c569),(4175877832,0x12b66ec62f7d870b29210118512f7f70693df7da66958f07221c2fb236)]
private def labels089 : List (Nat × Nat) := [(5656062664,0x10826df2373d50df00269e2564e05900fd71b6a32a175d28c14c30f5585bb78354155217b),(6723210088,0x164f33b0d42720d55913b72f64bb47a4185bc3404d82ca3a43ac),(6182565064,0x159a5144862435922643dd7c125847a56721f),(7608830824,0x160d0242684661e372944f2094d13fe60b59344e4737902ca778108),(8413498360,0x130769210f4874bf5154665083e80e71fe0d646e7931312e459474c),(8585177608,0x12967cb19125617f4b16266951684744152411216fd5954315c167d),(5758586056,0x160d69367b25639c0bb5a24965045b05ee1635967887652987531643bd20b3057a1),(8470488952,0x145863b4a85976fb5c91e456f31f03a6703e955e2f0),(6631804024,0x12b359815a37b2a43e90734825d37b90857190002c6535202),(5611915528,0x165a58369146259d4592b38071857182a56677a659941a0cc),(6090520168,0x12ad59a7480f011534967b70e47e1044682d115c6115cb6ee00c50e74c4bd),(7611956344,0x159b2844364fd14f3be70e7007ac3100837e71cc5a67535fc1052d80cd1d81b7),(4610498248,0x170368259f7362e659c79974d1ba4c97b354a),(5822732392,0x114718029530d43659d2dd1555970eb30246354d3df25573f59958823438a3bb7ba3167c8),(4915418824,0x11662ea0064a936160c66151f5a304b1f84a43d750d59e14078a18e7d5),(4893739720,0x10dd1ee59f18f2454c71190b33036cc3c71992c26947e542c)]
private def labels090 : List (Nat × Nat) := [(6512446312,0x16f877f00d4ac0f149f4e05a071709c62917406858f7be5610c95bb555537),(5010303688,0x129500e4353ce2b40452324680593600397f43e35a151a4427ec56745a),(5730069256,0x11610c67fe7401d35a26e006768c6137a061c61b4c45d60c40d0),(4383397576,0x11660543495a36663101023812472f848d),(7240122232,0x104739c03419e03f4bb0cf5a40a4571),(6825080008,0x15f72494dc48745720a5472993b751a52e5a56be5c1),(5230566664,0x14754861f329210e2722973a240f5a651c5187b40fc4197b6),(4729181896,0x102a6f668b5706275a740831e06c5ae193791658167),(6003354376,0x17f66f95a85155295652b070d17a16a5e011642b2391ff7cc7594e555f),(7058207944,0x108416d79f6ca3672523812097453b27785a9),(7157755000,0x11965b85aa1150ff1297626d56892b944960978e11f5bf09b2517af5d62c72f0372),(5019708616,0x17a30271dc6322231ce4b25991a95ab0d3022),(10104553144,0x100b0b26818072454ab1a50f13d78153a82585ac7a02765bb53d52e24e6e1756),(4860316360,0x12ba20570438325e5ba0b74385ad575320293052),(7737449320,0x122203c5633586976a77326575ae2515217695602e3),(5427268360,0x104670e54b2140e76cb7624ea65c68961130314b5af20f4bc394)]
private def labels091 : List (Nat × Nat) := [(5096292040,0x16c56b062b5f73be8177942d15b07d17f470c1323ec0154b61224c1),(6254430472,0x169140981018f1ec55a2ae53334e23d3466a632c1796287e043a2248245b1),(5887204552,0x16d366f6ae4dc04d7d91a14f45b22cd040),(6896334952,0x146a50a4831c44ad54c6b33254e41c13950f16ed4af4900b361143d0c02e451e5b37e8),(5395102984,0x14250df6826ab0644e45a30862e15a05995b41a805620f15b2a842c371),(5981912776,0x122f1122882a63523fc11d3035ae6371321506ee5b54740c1),(5202193096,0x142535c8110f91151842c512f13532f5274ed1425172993a869a5b66cc1b480b13b40a53705b),(10190039032,0x163a4885324cf14501d2d42ae5ec27c4321b95b77807ae4d901f4e16471be09220b4c1),(13823934904,0x161d5b808918412d49949667603a7763886e72d8764219),(5501004040,0x10824504b936c3c126f71469d56535e2a27f737408a26a7b07933da46d7025cc2d868a5b96e1),(7158603880,0x11cf00e5574880db74f1946036105ba7d24ba0a90cf63402b4e10532f00000c1),(7432011640,0x146a80c37755666120a0d414043732e3562fd5463440c723c5bb6554432d838b76302f),(8938157032,0x11186d854b18c2143e42af4de3741b92a911b10a7913425bc18e553),(6502923784,0x15bd1ee61d29e6ae2b42811da2d616c1d55792bd64823542215d7cc4c15ce),(6154631272,0x11285be6ef1ea1aa2ba53023f2862bc25b),(5422456072,0x11a357a7ca64f40b5012150ad5bf3da3f60164894e1553)]
private def labels092 : List (Nat × Nat) := [(7334170120,0x16911ee0651b57c54d34f174f1852a24965c04d678e21c6d0123),(4899392200,0x180c0bc0da77d46959c2690a22e539b0873dd10d62d43d5a17aa1262fb1526475c1),(5501594824,0x14817771bd10f13955674478f3745f66103705c20ad38844015b3ca),(10317584872,0x168375268e39b6373db5c330f4bc),(8902240120,0x12b81fa1b561d79c2c40744fb7343395c47ad73f66938c01660b5de7cc),(6143777992,0x15c55802f715a05047b2237940e717a5f825977624461c7216d9),(5619157768,0x13512802b32d66024f774022000171b5f64d75c67de7b41d8),(4885528264,0x14507776f966f6da01d5ca34a2a27845c71f132f5344f865c2cc2f36505e323c3655842ca4c0),(6882307192,0x11346984041031f55082146cd5c822c7d32af5965df6d01e670a16f253),(5676440776,0x147d6f92b46d85c94631c75ef50169f5946d0645152),(5869778536,0x12846836ab7c332554b5ca3981042056e27557c105c09a5bb55c),(6421337704,0x12964540e30db4640ff04b5d93175cb55119301500a3ad),(4607254216,0x174835b6c380d7b81427ce48e7f420c6f773b5cc02b6472a8553),(5119655176,0x10823af5cd06b3ce0e75c850d1400054496d255818833d0f7445076),(6792280840,0x122e13646f0623f50c67fe70e57e68e0e22625a62980fc1e65ce),(6947840104,0x133c79c52736b4521515cf3fe3a83cd26e0857bd)]
private def labels093 : List (Nat × Nat) := [(8621009416,0x12f94293ae66078f64f3e82b03865267d25d06651992657192ac2615d2),(6523861096,0x172867352a06b25c5650505045345c42551b974d04f5d14616a0),(6292160008,0x162b1ea81e1a374e3bf6955d2582),(6383048968,0x13c403f33065721a55e5185d37832870002006fd),(8344488952,0x15f913e01354f2b45d457e2ec1e432d79e4325c24934846682f80c92ff1234726dc),(7247078920,0x11e10354440891c74c77422d14ed1425d562c7b549d05530a21c),(5788838152,0x137904674474065d12924872954d1e96cf1e83e963e4b312b6345d6169),(11735918776,0x113e29f3ae15938d5f66016c43b45050a52f11073a65c382277e5d72a067d),(8083068904,0x15d87390ce59f70b52f41b7ef5eb3695cc5ad0f2),(7331851384,0x14233733492e54fb2455d925022506d1e87e01562fc37a13a0fb02f),(8220938104,0x155729e28f59c36d5040703705da1300772f85de6c95713ac),(6388546312,0x17ab5a83581dd0f449b29c4965db75c42e44a125407537),(5659014760,0x11e13d610f33f7d47f15dc00b6ed3ab79a7d10581a67d720c2fd6336f72ff1f61a0),(5775578728,0x16c536a22104b50880606e2776b74984ea43723c5dd0be),(5724744904,0x140c7a327d11232239e1ce6353d91795c675051b5de25f67d),(4774616776,0x11912900a149255618447e01a34c3461744eb7d23ba52d14b5df66a320158571)]
private def labels094 : List (Nat × Nat) := [(8189744248,0x171a61d45924035b1041e50d256f16a5e06cc2a95d068d01e3d11ff53d47c1e6733447121),(7590355048,0x12746da2f765629c3393d75ee0d65f67c635634d53a1885d37e95e1),(9369908200,0x118b06b5e224322071543373a3fe75e44a69f5182a840a),(8200107880,0x14104fd60d2b439569960343916009f5bf5e36e742a4e16dd653219),(6934674952,0x15f204900f24934920a3980345e420575e0fe5f519952d2c11ed645),(7823482984,0x140c6732845e50d71861426f42355d041a0be),(5784983656,0x166238e4811811464ca41b43416a5cf69f6421ba5e616f431),(5934344968,0x182604b66612908031f5e72a17800775df7cc02f480),(5625591400,0x164175f68075835259c36701d0eb36006948b2767500ec5525e864a),(9733090168,0x135c03e5e968f6ab79c3b80507ed1865481423b33f653f),(8632323064,0x156e3795a87dd6924f15ea33a4a93614b81157003f12f20591f950d48966a6be55d),(6652479592,0x17397964623150f070f6b32f778434322c3dd5eb1b92b75ae3b73b902910a),(4972554952,0x17c50e670619858a5e45c85ec13c77379b0e93b47b548b02021066a05b43f),(5967468136,0x172541177f7522a66d47e230104a3025093b462d7eb6c85ed72244e816),(6808657096,0x17921136743a741b5fd7675ee2cb16362577b4b13ec6ce4a5),(5143846600,0x17035194042e048329e5564b58065ef0e523a49324a6512a80a877055d)]
private def labels095 : List (Nat × Nat) := [(9366828904,0x144111a4a92ba0376720de0b96e27555f04494b37de5187ec0d87f3),(5332733128,0x10dd3153527bc4265f05f13a66ee2eb0907fb007),(5489277640,0x15f201220a1927674794371704b16d27d22875e8749),(11669955256,0x161254e7df6630a33157355f36815b05fd14012547a30a2ff702241756),(5664667240,0x11cf5f41554a13251844b55207947ef60348e47665749c34d7ae5dd0a86a2),(6266869864,0x147d48a6e266c06d74580f2891e823b2f65f541a567),(5389519624,0x11283470bb4c75fb5f66a349d46d60a6e64d5575522),(6909053032,0x108f5f76ab07474f6074ca4330203f64075b31576bf54a),(5230127368,0x14111dd5273875f83217bb1681a26e6088),(7101582184,0x14585f95f228465e1005153c815a1ec31e4de0c51322b215d3940001f62ac3a45e1),(6877981816,0x173966f6c71f80865fa03864546c0a40000b1),(4489565896,0x112877f5a837f22606634e5fb1b337473207d7be01780b6a83f07195160006537434e85b1),(8560543240,0x11cf6b062a3c51dd02c5c94a44f82012de3ec6950b76a84075fc6d955252255f),(6441715816,0x16981aa27e7351c52924460f55256765fd81c42669a4062f82e47db18e751522),(6050065096,0x171672829d2b64b84ff08e0d14dd77111b5fe47a2cf2d87fc25f),(7063293448,0x162e1751ae5ff2ce04165d2a256f31f5f056a40743a03d15204c263653)]
private def labels096 : List (Nat × Nat) := [(5115329800,0x156e11703e4ef6007351c22c47a239505a38a482),(6721565896,0x17c56937a203639e14d7134f33646010942e42be04803113a),(7151266936,0x11914624df2490db5306027200ef7c15cf7da5ac2fd68d2762ff6a0),(6222179080,0x17128201874866032864534932fd3901ff0aa266567),(8178970600,0x111c2ba0505c43933a61321996042761782be2000c154a),(6575180920,0x160e3257f53aa1f449621e4c710d1af03000c7976057b6),(5388614920,0x135c59b3af00f6c76da63f1b043309c15159962c3ea7a057664e4137690150a46066056710d0),(10001039032,0x13f505f08930b49919c3b82c969d6077f502119f49c1076d273710a0ec6d055561a),(6055562440,0x119145b3eb0541e77f56086b822005a3462cc4224d866a18937a5d2),(6150916360,0x17f24cd0e73322af0a63e363360974725b2fb3cc44b),(5399162056,0x106512a0af59a51f39f0ff4ee4ac12e50d3cb59059e62d6180fe7aa13130f60460a7534437cc782),(4837116616,0x15d840c2f70413cb4d161130325160b4854b655c5b1),(6455823208,0x173d4254c360c48a37514d1d434e2626f335714c52d6e8000),(6317831368,0x111760d11281a3c43393d807e3d740821d3ff23941d51c5de4b01b1),(7650836344,0x148161202760e63968c41642223644b04c7db8140fb0bd),(11188372456,0x12dd4c378976f4fb43750560f53f)]
private def labels097 : List (Nat × Nat) := [(4977065224,0x12ad78c6007ea31809380244f6100c81991204aa5550421ac),(8482082680,0x15d87d67263c00ca4e42ec2522052e161107d70c7a07de7e05af7637a1),(5641280776,0x16916125be5e56745106021c11761ec10e53e2d167e66c20110d4767e74e714c7de178560552108),(7968206824,0x17ea3181d31407e725961361b6a80c48215de21f1c9),(6490019944,0x151946b6231175cd77d28a39f65b7201197ef0b629456952d5d76786586140fb),(4622384392,0x182663a6152a767223f05d6b75996c02de3ed7bd4bc),(6767070328,0x156802e28f3f13fc0b95ee4de59e6cf01e1ff6165957a1),(5747181832,0x16df3ee26f2c86176328023643b10c549c22a0c446c24e5001217a10bd),(4923104968,0x172860e65b25c1d34347c96182f64eb61336944216423651d5fc),(6966334216,0x161977f4304dc35e4ca4684631425fa73f4f26fa5510208017b7),(5474664136,0x13912a73875cf23a72419347f5a661a757),(5029006024,0x13772497526d46f278f04165d0012252cb7c677b05c35f3c756947a61b15b52e2631d805b782),(9306362728,0x17dc10f37f1952231b008a49313061c79017b),(7940193400,0x16916125493ee61d00e74f4f715a19b11b5614017e0),(6647712616,0x164029f61e14f37b3c43e56103b468c25966521c2c34853fa),(9768921976,0x118b0622881d95f359860258d7ca14a76b26e4ba01f61f7d07b6782)]
private def labels098 : List (Nat × Nat) := [(7440072568,0x11ee22203c6ef6204b580337e5a05cf80147f3005d70c42a8285),(5737829992,0x13d263b76f12766123272d1b023e5fb62145356d25e6180ad1414016ce5d344e652),(9391393288,0x145648c2490ee4442e26766227ef0d147732c4b35dd3265ad3bd33813a),(4486321864,0x16ec39d62333c52f07f33b12f3501cd2861e01e266927b6ce3c63923d42535ce),(5430517000,0x141e06b2c42563d06bb3d85ee27c3ff31106827b63e3447276b5624),(7573932136,0x14102b571a0ed17128060753e6227796255da1504405dd04379176153d79840d),(8394991480,0x17124233331773608156316266bd336365733095),(6279534856,0x104770b07469d3e726c5e46270ef39a5091a63a82943db780276480782),(6098008168,0x161d2910da21233e79b1c67fd402628152385337312),(4712341192,0x127867f3e71d420540b4796296fc3dc1af1076135c64aa634418090),(6254552680,0x165a2bb1f748f62a67f70b65b0de0ae17d2424e777b47030a2765185d62c721f7d5),(8610721768,0x127f35a62b68f7351761291062b925879528c28d0cf1a851b236305),(7440921448,0x14294cb08b04b0bb0d57040872715e780f62c3db3ba1d65237901c9),(7536458872,0x13275f94c34357f25655625fb2333ff2bd62d304438),(4828905160,0x162e4b832b20d08e16a80f69a6696653653f91570317b6),(5619817672,0x15f252a71a63b62f5f40f070f6f63aa2a27340512cc2157b531a3e35068225464db0d36e71d0560)]
private def labels099 : List (Nat × Nat) := [(5697046792,0x16f11286936a958e7fe59880d6676b77464bb63028e3f06475387784f5),(10432790200,0x124b4c34cf4cd46580380675c0196cf43d27b7fa6316c87fd1fb0563f041841512400405b),(8843849704,0x182060e2d663280e7ea0235ef63d16e5da5062ff5d77912f40fc6c20cd3f3),(7672846312,0x12956e317c25a4647e21c34f40706337385cc6af053263202),(6815340136,0x17c02e63024e03b45ae7de2e76341382fb5d666b4fe45d),(8082587512,0x165a27d33f2132af6355e064c5466f747a1383547fb359),(6691830472,0x160d1556ff6973820b46b34ab06e3e422d3d71af63658f4185556fe535),(7486840936,0x124c1cf4253a17dd69243c7df70b1fc6c321430269a4704846372384152fb5bc5506fd),(5211998920,0x159b4e368f1e773581020d63816a0c55f141a25b21c7196dd3354c0),(4678917832,0x106562a60c6a97fe5f36b363901a6811c10ac2991ad00a5ad3851ca72a),(4653684424,0x108272563a42d7df3f42b12d033237d3420902636a0),(6831160840,0x108f30d63b6835f303652b5d979a7a65f17fa81d64e),(6073031944,0x123751f66646363c6d738f26023109a),(6982710472,0x132953036774f38456510209663d0a57be3c961b1c87cf5a4575),(7082257528,0x172871c7872f765d60815116e1165f863e3697503f0575535),(4784818888,0x13cf40c24d4dc2d363f3b342e7d20a95dd4225b508856b)]
private def labels100 : List (Nat × Nat) := [(5020794568,0x17036404e34883c126969d25734c06923d45366e13714c0ec0486c204c28b157),(5811707080,0x164129081111a1bf6a918f1760a056441651368d0c4),(7641081352,0x14413070494d278f80e3873d74913446426ad3164d400a5784c924157b55d),(6820837480,0x12f928210053c0b50332124bf2c411e19d1c137b13c64323b1533697655d72f40cc312535),(5319605512,0x135c3eb2e84ef1360db1157ca50b64468606e21811921b3a66fa6313e2522),(6164437096,0x154e6932b45dc4c220d52b0f13cd1415cb22a13271141a78d6455b9229749),(7929419752,0x16df3776465594ff2236f40e94dd1ac0181b70c1),(5602391656,0x16807230542035ec2254d035f3c73212ff7ba647584749),(7462082536,0x18270dd5e960d4c34cb0141d209d3982cc56d2426482945a64d91381a0),(7083106408,0x126d0b56491598025795ac80907a3d43fb),(5468572360,0x18274c36b148327e3601cd5c31795df2c152e7640f264a),(8862659560,0x124c6df7d83f87e626800839b3a564b32f73f6907e443a6516c2),(6427426312,0x135c7232692a232c35664c1b42cd300485331),(4717993672,0x14506980af2c84cd1c56f56076c364d38715c24423620453913a),(5022914248,0x126d27d29e49e2b42ba5981975a73ff39330450681923c64e5dd),(5001235144,0x17e16922a66de64f3aa5a716a3ea6c011b4b33004a01d6273)]
private def labels101 : List (Nat × Nat) := [(6537432184,0x12ad75840333a2216a74c20bb4a25ef6181cb6507655cc41f),(6711286024,0x129f44d60d41c7201b03f71e980b78d6516858166be0cc),(9708455800,0x152a5190df2e80fa37565409d2030a65b77274137d0652),(6418074472,0x140c1e12c06973f441c4fb80618547968921b0913ba774664017653211),(8211206008,0x17120df5732a70db7524443087066541e54e01373144782366c268847242f5e14f5),(5794281064,0x108f0247c03ce27511e7067ee1986c110936054d32c0a520f0447af655),(4531756744,0x159d36130b04e4ee6562cb7c637008a1300c06ce12c6b5),(7370091640,0x173d48c7367f777a77979a15e4532556573db0ab22450f02f),(6959779336,0x11473f862b4953257e24fb19b75528335f2f86587b72fc0fb57b),(11263640248,0x128433304635267b6590d768e46874270d6892605c27bb6954d81ca),(4967811784,0x165a6e340427d00b1c17102035455913456483c91ba4d825356b),(5607439624,0x158303e42365b4c274a1d504a11923e62169a78e40543a5942be524),(6934797160,0x12f94c66b376245265c2096f342b47105538c8255e872a202),(5713340680,0x17cb5737ab65d43e0b940b7202155cf0ad5ba5b46af17e7d5),(6377291272,0x16401b54b936c65e53c3c815a3305fa3033d94841795f57a01504d41235e83b26a2),(6385092712,0x118b32775f62a40965f01454b1462d35771e566738776d3a86181b97b56ee0a80b0)]
private def labels102 : List (Nat × Nat) := [(7495584616,0x17e17df66053050b2ce52541775430e2368162a0),(8960560120,0x154029f60d6827a966168672079a7076a37b10a544961a),(5645339848,0x166254948f22f2124872c474e48a36d79a73e42e49c66954656006f6b5),(8114246776,0x11963a10e46630a37871c25774656ba4685d05fe6a80d977c6c22616bf3b0),(8594298856,0x152a12a5b860c1fc7ea80766623d05865c4d06640c97025ad1e6122),(7457105512,0x171662f4306493be59c72c21866535958506f),(6727662280,0x15f946b11c54b6665622a56271f15eb43725e47f2e7),(5977273960,0x172631510301d6ea0806671a66281203e05a9),(10176123880,0x10bf0474ab1c732d250601668),(7747985512,0x175862322203c7c46607c34954e672d7d34e73046693008097656557e84b4190),(4791156424,0x15f262300f60e7000862f205956610650d1b37b122804469466a6be20b),(4802172616,0x16eb08d58d5c76273a864c1af1795e35dd02566b),(5550093928,0x14620db0ee57a2f77405ef66c4ea2605e07f47e717328d60b2f03ad467),(8556825592,0x11807a354e27814910f6972123844ac5337ef50973e66d00a6580881bc50f),(10539305848,0x14413081d90ca59c6465a26081290b968966e2991636f33190774406b22e3),(6576982120,0x12b546a37966f1dc4872485c81514d714e0ab7276fe6bf)]
private def labels103 : List (Nat × Nat) := [(5901913288,0x14c62ea54e1d71dc4928127145772ec52b1f85253410705a06d508a20c67047104305e1b17a1),(5434576072,0x126b29559f0ca01d0666962566bc1293ab79a7d2120485335671),(6711833800,0x15e55ff6723b56085451631e24b74f967a82552e1bc480),(6233847400,0x12db67329f6f87ab5e918124979c66158d64456622d7d12af4263575697544a328773316f480),(7391530504,0x126b59d6f95426743e839764d2d13502b969c37d3a34c1),(6550416136,0x17965731c51d275a0936757c93fe03a4405d72985554bd78a),(5766510184,0x11fa40362e7e66ff12743b74f5a333e52b67623e5fa0b30ad5cb77154307202065061b60a6ee),(5048728840,0x16774306934a96ca2b16d807f3fe0cf13b51b6513d43d30b0108),(8507207656,0x11f72e033a58633b30236e5c75ec25869f4aa6784855bc3b0),(6141184264,0x135c0dd4e97e63582ba33e4fc6795ef5c43dc5030ad49d78d4152f40f20883a01bc),(4591408840,0x16ec3f55ca69d6ea2d52624f25da23867a7bd0c442f),(6812685064,0x122e41400267b15a25605172047931c6db2b76cc6376a51387fb1d8),(5868666568,0x16eb54979267c1bf41c6f56de2433e570776d2cc65754661c61b1a2645224156),(10076792824,0x160d0f93c01395102f71a506e73f8154772f37b00ab3266454e877853f67d),(13710688696,0x13275492e805408178467e45c7623645f66486ac4d87e8),(7979073400,0x172529f48f67f6741a76460b20ae05a5453454008013445d68214a5671)]
private def labels104 : List (Nat × Nat) := [(6146681608,0x168030d7f047e4650f55332a250217361c0152c16af0fc3a9),(8103473128,0x14414626233233c11db3b66811c10eb19442106d6f35f10ab4913443c94074a0),(5733086824,0x16f168213f4ad78f6ed01c49422c2aa3833567376a55bf77e4b4),(5969517832,0x103b7286836c77a97fe32b69d1d271019459e28937d1ad51b5ce),(10204338664,0x168426d5be2a766f4f71f42a516043d7656a802944b605522),(8788993912,0x17a533a6604ad64652b50814d3fc6ed0693173781937196855c1),(6030531784,0x140446668658a3b12af0d625f0bd),(4655718088,0x156850a0ce0476874994511d263863c0e26294202657694d5550790),(9925541560,0x17254811100621270a244643e14225e7f464c2c11ab7972876884e8),(4557985480,0x145439d3c10131396663d76893ea8018195a41ca6a2),(5523859720,0x14503806d439e1d50ae6766297951b425112c5b568a6887513a43fb),(5323664584,0x10847263d54fa7c40131aa7d968b2d46382fa3cd74d02037d66d53a524),(4991838472,0x13c04a14952c92d32b063819e50770d68c2583f60636160cd1576bf61a),(7575338872,0x16630a31130d279a3964ea62914042e68d5214896940756a2),(6679034632,0x11f737c6f90db77d25a6d868e6f67601290c214207e36b5c27a823454641a0090be2d88144b0),(4901567752,0x17d61b568f1e34e044f38721d7d716a80f6aa03823052d7e477c0e137a)]
private def labels105 : List (Nat × Nat) := [(5565783304,0x14d317562b0332e581b10e1955db5eb0e969066561f480),(8507763208,0x169124d0bc4b936c6ea3752a208c0018022157053da6785cc47c),(6410614888,0x10844ce6df7775f40af6922ed4446604696366856be261),(8137349992,0x12ad18d2843286930995773a73763f70ac8150c85ac09124430a7693486d02dc06324e5222a0),(5337622792,0x10ea2bb6910b45143432896943cc3ad),(4597061320,0x16b073925466f53203351419c0d71f516c6c31043e63b13462cb0395da35d3ba6955587de0aa571),(5819768008,0x158154e27f02d2261c16962d42ce75a0964b273e1e814e19366d6f712c2c1415658),(4847607496,0x129f6d344d0ce69771014a43762d61842b6266d002b7e9652),(4728195784,0x124c1472b84546986b18187482e54d236d7ee60724521d4ea5e769060926e0c703855e7691ab0ec447),(7492937320,0x121650a4e92e87c027501204e35b6444fc69900518851810a02606304866b7db55c),(5247412936,0x15818204920330644660665d935071769a78528c78d6781ff7cf39455c5535c1),(8107691896,0x11471f712778f12f10934e3502071e25f840069b),(6667188328,0x12ad57361d5367480b21045893cb4327e75ba7b063169c3e11b66b60076166fd3b0),(7405459432,0x17f832303669d19e5fd68c4f060a0f2),(5611498696,0x10f34d30024091dc69e52f39e80e3f174112945c3de1a67d706751a7e040a0a8770),(4410824392,0x156829046212a1105dc71471836e1ce7842d109674546e1b969f3e930a1a251826661f5e62f04735b1)]
private def labels106 : List (Nat × Nat) := [(6204037384,0x106578952f0ff3117c72bf2c10905933056a0),(7525203832,0x10af2d74551156a12ae20e0944603ec7cf6be0b1),(4944612040,0x145819668751539e19578411979e3f75b670c55126e7746f73f24783167fb2f56a2),(4738776328,0x13af30d6f927f35a3286871a13c46bb4b275c6a320c7fa7eb33404347217b),(7477108840,0x11b51ea02867b6a47103c410676845f0ad4d67fa4055463e936f4780907616a2),(7477564168,0x10847fe0124661a11d24637ef7ce75b6a57ae6bd2930cd0d87b3),(9256661992,0x16ec7dc29e25d11559c1d50ae43e81c5260d16a632c5057de44005e56c),(9134613496,0x164073945429f4b830b6a735b6a330422a14c4db7380c731b6a82e7),(6821428744,0x114724d3f83807fe04b4ac0ae4771403c769c0094da6a827a44507c),(5515648264,0x17e144c5aa6a95297412b01a501c40b2aa3f77a81b45fe4186af4b0),(5664377608,0x16627230df0281d767b70e5a25e438f2ef7be6aa5af0856d645d7e3),(6306560776,0x15873c346a6ab08b57765625007e50d6694021b81d00322633e04b0),(6462282952,0x17263c148a4fc5ec2cc39364809f4eb7de6ac6e97db4c13ca0b0),(8768352232,0x13ee1ea44c32204e51155b7794a67664826ad6c97f35e1190),(11239005880,0x13cf6b05831fa44c6ae6630a36b911225d6fb19e7623d831c3a214e81d0092b26d00252ac337),(5868072136,0x14587e13ee18773505039c6b773e5cf3e30fe5441382cf6af77c0cc8143ac)]
private def labels107 : List (Nat × Nat) := [(4475133640,0x16b008f0ce1811981d21864987f41e87d03fb),(13611743416,0x165a6b12a22f25a70b64497956d21d153f),(6695410888,0x14102ad7964441dd4dc0b431313d7f070044605045c37e5265033890a520e69f14c38c1ab6b20e141f),(7597348840,0x158377d6b36c36754524492306287c26d03ca),(4312717000,0x14105f20df4d348814946439550963d10d03945f5cb15f6b461b4e5),(5136501448,0x122e2b55c506529110c69e4e481b2e21c13534e039665c5e042e0915d037d25b3483856b5),(4603420360,0x17391802b170e11e4c26ba22554508e7ad4764003ed2385d36b60bd),(6795806824,0x16413073d21395113761952526b73557681c64ba7d0),(6088939624,0x14580131f381710e6b827271e6992ee3b96b60fc5ad3b0800),(8447297032,0x17126b973532b0b447e6fb80335308375c01962145339358831d56a7b47974197b645a),(5287173832,0x16da5ff3e86ba5b26294773b4537),(5770963720,0x162a7dc3c17443256bb3b13741407c61cb6ad3161a8007394537253),(8539443064,0x14582b64923732d36bc3ab1e04b1470077),(4819836616,0x13790e41752b46ab08b65437e14231f6181256bd51b4487331df),(6608319688,0x173d38e5c52b83660063820572b034e0d556f2624e722a60a4782c24420446e844e6be814624),(5632604872,0x13071d72da08102126c2d076e5ee3117be6954742be7db3726bf)]
private def labels108 : List (Nat × Nat) := [(7698328696,0x17251345f425a39f00b1fc3e73a56f07466a30c86c044524e000),(5420190472,0x17164110351550f94dc3bf6c177312b51a7b94153374672193fb),(8173181800,0x16df57362e6870503d064d0b671d6c440f1de5c65766c255d),(7960597624,0x16230af4c34594a93610c648a6566c34ed33262c0a62ab4c54823360000d0),(9740150776,0x135c7f96f94f13c00ee11e3393644ed6c41328223214385de2a8),(6037670152,0x16c521629546225402836774f4f716c7842972aa46e20c2382bf2dc61650e),(6585043048,0x13d548c1bf06b2804e46c65127682155030ad23120f2f5480),(5493470824,0x15f23c008d6c70127ce01916035617430302064e749),(6012687976,0x169854924069d2560d47075033ea4066c87221d01c017e69b55f),(8566585192,0x15680af79c2e554b3476cf6700723f612c6c9759),(7294594168,0x116d03e4d33792e04a936160e6ca4d20660811860fd6292992a10292463926b61c85d64432d8),(4786413256,0x139d5e561e81082319d74a8036cb5b279e44f3455f00e946e7fa3da1a91cc14b0dc782363),(5377952968,0x12b603560c14f2f24080b31cb5ba6cc51c60b645122),(6884281864,0x16155aa0450086cd4a23cd7764935ed4433f3),(12069855928,0x11551e74927a23e864d35069a0036ce76913876153d0003374c1098),(4892314312,0x12f930d00f7c05561546592186031a67756cf76b2e978877e265372)]
private def labels109 : List (Nat × Nat) := [(5531942152,0x18276833626da4b81625597e26a41022aa0d606d25e6a632c6db81d2fb6d04c1),(6376773736,0x14e37366d17410e06c62860b62425ab0262f06477b31c95225c1),(5542489288,0x12bb3511a457d72d24840b0676d22fe21c29b6942f07d07b6),(5709887080,0x17f66736236d37897525f31e47b81864267711eb7745af202),(6449965768,0x13073d511750a36249e6d44fc46812919271740f4b150c790305372),(4534785736,0x18261456035276d518a5bc),(5098006792,0x174b6a701a3950f12d119b70d5033b40c83b73ea7b013145e3266d63687cc6b564a052),(7826947192,0x165a7017e619d3536d74af4a64535cb2f65b729836572a2c6),(5855754952,0x141e17c7890112683135306d838417627232d23d5e00a51ff1c87cf121),(7227557992,0x13276e44df1dc6174512526cb76d20163e7fd6d9273363190),(9655675768,0x17c50e46da10c30b07b4fb07f75a19211932f5478153703141733bb3542a3365),(5569842376,0x14812740e36630a35985c86cb5fd6db2bc1e814e50c0c34fe),(6633347176,0x163b4697a23c852c1d56c36c67672990906dc1577e9),(7460685928,0x14811ea4246d80362f767e6b74de03a3a67370716dd57b),(7040070856,0x171648179643080513f7146de7be02b0045752e33ad),(5901776488,0x10826df22281848310f2265861981fe4521e916a20e7800cf04452e52366b808763)]
private def labels110 : List (Nat × Nat) := [(8497475560,0x152a2ea81f43062b08d31313d39717f14a58c6e061c04c),(5267041480,0x12bb39d7d413925d68168b28681362116a3115967ba2536e1),(4726675144,0x17cb6df29d1807c36a41850806e276605843363d3ff6a632c1161073ec66d3ad),(5583800584,0x182724d6e33772032a48153ff2473b72e96c8523060),(10319543992,0x16e42ea1820f911a4df3c85655a20f164b3b17c920864c2e95ed25105e048),(6469421320,0x15cd5f41187df3c523f6e525201c3cb1cb0ab55e0756dd),(8625476728,0x162b13d4a77086792436b85626673d777569a1eb6e640d0dc052757),(4844944648,0x15c54c62ea7c51822c82d61c537578b07f07e17a3de0e571d56441677161330a6e702b0407e58142c6782167),(7969341304,0x10e406b1871d741c06657705772d76239a3430877051b42677af6066e8273285),(6812290168,0x181808d78c77d5e239712f20545c5fd48e20743d5961484076e95a9),(7454473336,0x142d1ea6a96ea26c71338f44a7a75a151c7c25ad1f25e67302614e5),(7373594728,0x16eb3731bb4863952bd6694eb3c964502b78254a),(6397879912,0x11666ec4090285657b8635179148721516394),(6717914632,0x111c4096d44861462d40410936ed1b800c4286e169b),(5959785736,0x175877f7921c452910e0210f134e40f0c76ee5313f077c6c93fb),(6692932456,0x13516ef4cb1363020ae6997ef3d72d52cc56d48e77332e3a249c4b75dd2dc7334be57b)]
private def labels111 : List (Nat × Nat) := [(6358768840,0x124b79635144655a6f07f41327387e015b7330dc),(5373036808,0x16f15631121e36de02149b3982723e405d13c08721543773a0ad23534f),(5122198216,0x154e4e91ae6f21f514d32464c1ef7a046d168007),(7816173544,0x144c76f4dc0780e21376f36705f16ad4746512c3),(10001295352,0x15421f30088073a708c5fb06d6f41eb51a1b66e60fb),(5355326152,0x103b68045b26d4cd4bf6f518c06e4cc5893431143de79d61334b5164bd751),(4354201288,0x15835f71394b87ca5726f667980752c37617a3df5c22894bb0717ae73b0485c1),(6143228008,0x12956b12e80b50461a751277350569c6f701f7515221b1),(4909668040,0x11f76f82256cc43d2e95a128335f5ed0be3a9219),(5530172104,0x175f16d37c6f90863c40690a06f71f23650cc),(5657589352,0x12b540933f70b6f655a52563f6b82ee23b6fa1b41ba31643815b026359595),(5342461192,0x182600f7c01366975421c26fb7604cc0396485bf72230a791025524743),(10128841192,0x16df1f763b5802c81dd02a1620362400e02f22d16fc70c32146040260a50c7214a003d07c),(5955034312,0x14360f946f52f3d06037736fd778363),(12599494840,0x135c69159b13e1334035dc7ed24743d6b480b2df5fc7331ac8166fe5b1),(6598039816,0x10ba6ff28a49a3a76c65173dc62c54666423602b1bc)]
private def labels112 : List (Nat × Nat) := [(9595209592,0x10df58b0087006cd6e27d38154004385850bd),(4482488008,0x170102e62001d00d4a737b22321e1921140a77d73df0c52bc1e20717ba29871f),(6307764328,0x14f10136972174a47677b109a21c70201f4617fb02f5c1),(4810439944,0x17034b97c00123013d700530448b35d23816b7bf38517e),(8980964344,0x16c56844625f36d81fc08c1fe7040fd71b2e94055ed0c74a35a4730),(6918876280,0x10f31726634231dc1450372e512f6cd6e23b170534d6260d90486e8285),(7215240808,0x168422203c0bc3eb6ff6601a77061d274018c5453443e168d0166d074c37a),(7605409768,0x161d6b14244ff1766ed36050d7075d53dc3a81792c15d324e6b5018),(6621029992,0x12904367c470b7083246b707a7e865341f),(7807398760,0x17a92b359881752b5093dd3cb0e902020f7093bd3205c1),(6603537160,0x11cf13e00f4242ba5145d44b53ef5fd79d75d14b0be70a331),(5156224264,0x14566407a370b5332032187a726a7b01f6),(5166241480,0x108441e54e1c425a4e24f43d04261af0fe70c3481ed45d05b1df535),(6568103032,0x127432953001a15a6661025c870d0ac1607da1c866a81664a2c6782),(5144562376,0x12845b878770e17f3107a75b731b1be219535),(4869136072,0x177f1ae70f16202102c34e1e915c5b630420e5bf73b23647c6e952e3d3)]
private def labels113 : List (Nat × Nat) := [(4256093896,0x16e403c6ae68171054d4525f10c76340c355c0b0),(6335117416,0x169137325271d1e23d97113c94aa51e7e93b20523fb),(4698904264,0x171203b75f16661d3c13b600b4ee6b83e67174085fa6fc5b63e340563e6ee0ec03d6d91523205001a054a),(5262125320,0x14567967770e340e0b420a58d6444fc7136762724ae6bb3606a632c1635445b423650e40a111),(8040982024,0x15bd2f968370101365f1a36d459c7146466a753b7603536761027295896e04984532554d009b39265546c1c044b),(4546797256,0x167756e3f83086d413571501979715250f45a),(5066014408,0x171652a46b5b831313d04e0b260725c49b19542167e0c27677da09a1790ab73355d),(6264045064,0x118b24c2b529f25a2ba3733f46b303775a05a7f77174ea27062d0ad3ba418538),(7805345896,0x140c7f86ff53057e5705a27182a20e01d475e13017326a49d7096d65501ca312),(7149665800,0x171c3916ae2134ad67f7007f708315131158805575046171926646c1ac550),(5262716104,0x171a13f4a936169d80e0d446e4003bc44273c3f3),(8032194424,0x103b3d26ec30c41c38408032459171b15152650221c5dd7c25ab4a02d873c730),(6032316520,0x156859b61271c24d41e37911a5dc48a54b08b4651a58020705905eb06d46e25944a77631a00721f3a4),(8847313912,0x10646ba8064b205847971d5262151632e979349d0b773321950f),(4763213512,0x17032ea53c60c3671f371e6e23ab3d74ea0b30c542e4b172281402f022),(8247924712,0x13801e77e67148101c33bf16a0052f168d16b37a71f)]
private def labels114 : List (Nat × Nat) := [(7078124392,0x142748100f4a853c6607876a11f37204f61a64337da4c80943362c161f78145d7e9),(5536001224,0x147d5a866014537517f46333243232e35717312b16b7212ca6a2),(4665480904,0x15f20490af27f1394e210280259e0397053cd5c315f72260b00c0632e355c4b4),(5631355144,0x14562b572340373627e4241f02ec59908a74d10772769451b39405b),(5787077320,0x13d52843eb0245f73ce47b1096b70a732c7247a000925b29b27a655022),(5363567368,0x17252db2e011053c46910c7d95867f05703d76a35d53d976b39021a13b51b105),(8481052648,0x17266ec28471a54925a05f2d315a64f4ed0197322bd72701751a61b4a35417bd653200),(6614416072,0x167761e5d46ea4a76445ee2425bf5ed7276f75df1f27974bc5163fa6a2),(10062877672,0x17285f258781146a5735800db7e65ff1c24b54ac4ae1f166c23e7d239060a6a8555007553),(6053281288,0x10ed2b33b82567294ed2af4de1837240731cc45e538),(5788667080,0x14626c119e2f256d3ff4dd1af0715dd42f73c72a17b69b),(7124043880,0x168009958c6f007e72b27138379954612b4725714b0),(5887473256,0x135231312d08b72c1d210934e43373a19353115b5286c9),(6619913416,0x12ba16257209d72d22019b6102f13fd53a4c452112c3924a382576322b),(4955102920,0x12b64c60334cd70072e04a5a05fa0b614c7fd51a0d32cf44e108),(4835691208,0x142d62358b4f129e2ba5dc72f36d4e216c0eb37b66c4f64de5061734ba30a50c01f52e004305)]
private def labels115 : List (Nat × Nat) := [(9645843448,0x179f18181018f56519b3e63036cc727688730),(6120601192,0x17a57c35153bf7ee7310e010956643e6bb54737e21d5901377eb5f56f75d751c55e07a3311b1202),(7278284296,0x13075ec1b05fd7320944700437bf6b5),(6437169928,0x118d2b65f243050a6f24ec5474b128c61c44012c5cc733076),(8474840056,0x16f114746b5ea0620997345797d373237819f5fe2e707a6e70c30636882044b0),(6295447144,0x13274837353105c77425ec6bb45371d68c6484490306fa07223c5bb372),(8393961448,0x11555807364ff25232d34e23e6fc1633047d221a52d2e77e0578),(7481815912,0x14253660cb1f00c22e15887377bb6aa6f74a367a0b0),(7895485288,0x13d24c31aa7c33b637f3b582872d3452595b757473826745e21020f32641f4e5),(6720309352,0x10847393796b13c022101a31871e2253462997051742342f628335f59601736542c4b4),(6699438856,0x118b73a1416366b44d46450480922fc167),(7301274472,0x15e517548336710e58a50759243331100521b1de5f572773b6855c15e1),(5577903304,0x14816f96924a82a631313d19d7f56b840821d2af43411608a5b61500388094135dd47473c69b098),(5695466248,0x129673d4545b86614dc00d39b36079e63d7c62421262515784bc219),(6532822216,0x12955b802e44c4f774137b46825022707073e7da30349c0a513040651a4a070979704869b),(7865827192,0x118b42722203c5dc6b867e5db73f62d5f15c30ab12b3bc1687b44b4)]
private def labels116 : List (Nat × Nat) := [(11186225848,0x17f672f7400937425024766185441ad1382cf51e4c15b1),(5909837416,0x12d20f90541d760c1fc74167658c71e4b217a2bc5f85ac1447aa2d802b45d2c610867d),(5856271624,0x181f11c74e67268e23f0bb0807427053a81e041a2a32ca6521b17a1756),(8076813832,0x14367365d400b05733b63f36e53e6220510ef42e2582f16c05f154431b77e4078085b937a74317e),(5410613512,0x116643667c0626607354557446f23b549b73467e4de2312e97e44070ec05b),(5962172680,0x14fd69211a81a19c1c34fc3a51e57456fc3a27b50550094c53a3),(6488675080,0x14102bb40c3795ff25c6765797468136a632c20c0a55443ec4017ba236),(6064696072,0x17e158e79c5a33bf6bb4a606809117374760a0434d81ca4b0),(6027991144,0x16841344291827481b266143b70e1045794ea0166852a866b399022),(4710915784,0x115533f58655a1d20814ca2a25c722d17d55151a18a4486b2616539749),(6220418248,0x112846b5ea4cd6727ea78b0cb74a8066b82181f93640a67932987bf76a472790),(4218345160,0x108231574b77237f2920bb5c75e010a2461ff0aa70a0cd3ad),(6301276264,0x14036d33f467b70e78b3aa4e05a07bb54414861c0c92c27b94bc74c7db537060),(6268567240,0x118d4974c648c6d33580f449523f04a19b0ad74d4125fe6ee51b4195de81441f),(5466991816,0x10ee2c837f74e2b005d20932c78e1931992e77bf2fb229),(4916608264,0x142776c1000896872b163974f4f71f506e4a23e64f21410915d02652a35854bd)]
private def labels117 : List (Nat × Nat) := [(6552352360,0x14fd3627dc4a921710c67b57e15a16c0504ca05975d750266),(14110589368,0x17231da1c378b0cb07e17d32e5134c83006ad6d044324e751814),(5199849736,0x124c7f814327f35a7528127a27602ce4f354554775c31c06a2cd0fc5500dc2c6),(7379691112,0x16d31434e955625d7403531ce32d15e70d76d6256186687bb7217531d03595b364a),(5316413704,0x156858b44d00239e64f80362740b23a62c09126a754266),(8825712616,0x173912a0647182522052aa7555eb6502f828b61a5820c1),(7655912296,0x164000e71453349847620f27a5a457b756),(7751449720,0x18203eb11032555b1d53a737b27203f66c31423064e45e70a6b5757),(6553942120,0x17584df46981b07f2181352256db819342),(7131190024,0x113330d0a11bd79c4b802d07421e20837045f76b7e9759614),(9188894584,0x115506235811557d75a2775793501372cd1fb0c90296854be0dc55f),(7740942856,0x18114d38187003a52c51a501c06975b3f62bf14b2eb59543f),(7385188456,0x128217c1c43b829a79464d20575c19f79527b21c),(7411957624,0x14b936c0137352d65861a175a5eb5030ad75d4d61794c41b60292c3782),(6975691624,0x16803621aa6024215d970d3cb75e4f00734c40d90a8770),(7364317960,0x175f54e4691ce6f009c3b406c0cf6051c9539)]
private def labels118 : List (Nat × Nat) := [(5600966248,0x15877a52757f21fc00d4ff1a17606c656f5d55f830e336418092337219202),(5325818632,0x11fc6fb1356e040630f76153d52e57159561a614),(4748203720,0x11ee14978735b65d79476215e5056377382e47e5),(8297578360,0x154f1366ab0fa6562fa53e6226275a73d73b335769a20e6680ab78d74c3e076356c),(5166426376,0x15be3ee5f40ee1271c37134ea49c4f01732513924e1781764614),(7846286536,0x121611a4a936151408b3fc4210d22864084936697651b63f03926940aa48d),(5402402056,0x16f10495e916527e39713c5127664ea09c5a17b02656c264a45a1b7),(6193314568,0x16974cf00d4a67673457b105c09a461524),(5390740168,0x10ce36a2da1036547947687277b90427e5),(4425864904,0x15c52902b81f768380733b22356f27148e6cf06740f49306a179769733),(6288022792,0x10654623791aa27e6b914552f04e4c23a52274327742bf0f624676a),(5508303112,0x14972e81d91971e363846320348e03076b5f14da5163354c1),(6349036744,0x176c67c25d0f45866541987342aa17a17d3937b545d5a9),(8907663880,0x10e867c1ce73456f76d32e2e95a578a5d27c8),(11125759672,0x124c39124d76c42356222576e4d75ac3da72777c5751fd524088790),(5754825928,0x161262f4df76f3f459c6d85a352b2d175c4ea20930a5df7025af)]
private def labels119 : List (Nat × Nat) := [(6343178344,0x16631272b10f553e62223e0ad2341eb37d38c3c65b94be77002f),(8144410600,0x16801170a100f06b10021302d7140212505c479d16342e7713e912043a2f4),(6511479928,0x177754f7721124c257256208c3895da2ef1260153d1),(7201193848,0x167350a44c7c02e606b4641d94bf19701d38d05702c0012aa79e5170d663d7733c76681535e6),(4642281160,0x16eb3ae30c18f08c72b5d53fe4937741253006bd25176a645516552),(7298097256,0x17771aa79c36e3c46cb1a67d74775d57750e94b148b7881a87094e5),(5807704840,0x12db2375f44042490bf70b4863c80ae11475577666977e651),(6449888008,0x165a77735117567c33c3133f119436e0e76990b638131c7a016876a1566be7570bd),(6642417160,0x175f5683c33237d40d755b0bb6ba7f70104402e7095778),(5191638280,0x124c6124e901402a3493b872c6d16c17107791373175cf1326c21ca3b255c480),(5982550792,0x16e317c37343b15a77a79e3dd771020),(4940799688,0x18181ea4ef2b312714500d19236443214015c77b76b73b14b6341692ac202),(4913364232,0x12ad7c562f2544b936c28a3f470e7ea57d2f716c1013472436763de73a0303b70b76422c10d34aa72177c05334f052),(7740676072,0x14143d659777d1874a93611274ea0675055d03887611fd2e33a0),(5173927624,0x11f727f35a1bd46f0625f37ef48e20777e3005dd),(9656562664,0x177f68f6ab73563246663f1ce1290d147627045f41a3090c40b0363)]
private def labels120 : List (Nat × Nat) := [(8426196856,0x139166037531071853e6226c611f78051a2ff0482936dc0fb6a255f),(5279828680,0x161967346b3ee3eb59721748734965953e6225890ef39a2995c601600c78144b8166fd0fb624),(7585082488,0x161951972339f4d20661014ae0702867a603a43d1931a94ba18a2dc04248522b052671782),(5613890248,0x124c22201378c4244572c94ec6076ba43222a31d5d378303d79850e7647d5),(6985693288,0x146b24010e0d434c71e7841c71d411d3a855168d1b63096e924e),(4834170568,0x13d25aa6d402a1c310133e2b02d13431a67d74d77e730356478576b5ed7886ce1ed4282c75384a52731212c6),(5454674632,0x13801bf19d4c20503300fd71b11d1af78635d6282bf3361244a31c80425932ac535),(8059935592,0x122e54f1bd0fa78737f6743254a47152aa1445a14f93b97386bd80b0161ab78a0fb),(7847351416,0x157303c2ba0935126db2de11b2387887614482dc0750791f609582454a),(5996658184,0x17237896175d43b837656d4d624e45a098),(9626904568,0x15d85c57f20470b401229a70809d08c4ae6bb16a73231969f15b78a),(6232266856,0x17f911e78b3e71855c92527294de69a3c964e0d3),(6843378808,0x16801e778c4230282e239b78419239a1e93fe2c17b917813b1fd1d17e82fc),(11006332408,0x16c55c51fa0a209d47b5074e77764b313124478d03d6b20535a45d2),(4963163848,0x129f59c5ec3462af8134f224231942b78e75b2f0808),(8453338984,0x118d58756e22203c76c51078f51104a6666380a70a077330f42251d4c950e4c172a229824)]
private def labels121 : List (Nat × Nat) := [(6030854920,0x15621c72d10d21a67d771b17047f7905ce),(5080726792,0x129673941e17227d3f527e6a46c35075012150552cd79182540a3053b2),(9224726392,0x124d3ee7920413fc1e51d44ae48e25974d23b7861327273e21d02a8200),(8847197704,0x14587120e45632b449530119580235520143d3c74057934063906ee1d62c3048),(5229693640,0x11551181ea4095f700b33e7943c434e1f17c13fe5887767930176bd20f59304040d),(7636587640,0x15f453206b6d45144631c74ea21b7955b51c039456c624),(6188547592,0x179668f46f2da57a52f1a76863397674523450051de0a8770),(8611561576,0x113e69e1c33a736033911926243249c75d7246ce20f4a3797048),(7212608632,0x17893670ff81b8285045fb3556297057991c609b37d7983d3190),(6156015208,0x11b53230357c070b55976879926e16851e5a468860518e624061),(5278664968,0x118b7c41715ca12e5040010706b779a7462d54ea16338a73801e34812328b7e8),(5742508744,0x103b76c65b1c333e79b6f32b90682f66337383e143a5163ca782202),(7114311784,0x10e82ea7923f83c179c68774f10e3e72ce0e057964338f0d1476601558246335),(7114767112,0x10f37a52d230c6c35625c87d179d2427953881a8419778),(5449956616,0x16154a846470b79e24f3d93ea4705966ac7b4651),(8771816440,0x16f15c58113917f879f1d73be5145a35726ed1d440b59049c8014ba4c405e02634066a78a)]
private def labels122 : List (Nat × Nat) := [(5638843144,0x124c4147a53284f17df05f6b31a10eb19408e27b7a05614db7504075551d65934c13b0),(6116904136,0x163a5494302d75ff0b23e71f871e10614208e75566e03924246e3fd1de3883f601e2df6457a1),(6520100968,0x140c4a97f17a225c7086b86ed7172643e94f97bf485),(5605678792,0x16ec7a36823286b82d007e2341b47de30a56a5bb00c0be66a4b04f5),(4589983432,0x171a73668f4597a40d753311d2fd80b52e7b32fc4b0),(5795387656,0x17a51d74551e323f74118c5f81444051253a367d190),(6981756424,0x147d6f15815e58181c35721c715e1cd28627c7a607d2f123528335f78615f7e45ad79707504c6054f5),(6926824648,0x171c0df0544351d730b1544c21c72707a76640175bc22b312),(8405555176,0x129f0ce0274230a210452556623e7a87953bc6427de210122),(5999082184,0x180c4c37a930170822327773f0e94dd3b95df0160c4),(5288307400,0x16415be4b936c6ab1d943b00b7f02ec39c1047ed3fe0ad7854eb7aa4f010b3c920f7837ec4487e5076),(8279102584,0x17ab0af3c572f7ea09d3fc18c5c95273ff32e03a6cc17948233618a5de50f),(10058655736,0x118d7f84dc67b3757ac79940f4eb14e6646ad15b36850e32a076),(5713169608,0x16625c57260653790e377d08943b1c15083e57ad1937743ec2763c63bd41f),(6356175112,0x14101cf0ba7f94546822ed30b0d76963977207327ae4823365d11c82c73201d8778),(8888855416,0x10357f26324ff47e47b0704b15b74da7af5b9614095108202)]
private def labels123 : List (Nat × Nat) := [(4654292680,0x137c3627dc6d45f337f08165d7ed03f2cb43723b6097b06421ba2654c96d95a5),(7027675912,0x11031a75111096b73174dd7b17aa7c21247fc73c5d2),(8512230520,0x15681823620a10e47b22f738d2ce2ae16e69a5ae4604024892242f5759824535),(6473731192,0x12db0f326d0ee2d73847ca17622301c2d55c221b4823364a57b3312331),(9692394472,0x12847c40377ca10431054d2550c07935f54ba7b421f3a4522),(7341227128,0x14a824946480463f4212e12aa4f82d547640f7b53f67fc335),(6045103720,0x173968254f51520d6f639b6a43c43034f94bb2bf51c2100f74740317b67593b0),(6379165288,0x12f91ea44c2b361769e4e63e76270694ed36b56d4d756458f80b7b70a8),(6361672456,0x12904971b558b82078928f71430c3677b800575b4f96785de480),(5705272072,0x12bb45b6972b35566d44511c75ef32f1a674516b7b917805367d),(6219949672,0x173d6236e311a25d4a180408011d3dc05c0711504c52ff7ba1bc05b50f),(8318463976,0x116624b54e8181c51c31011837324e77bb12b15322876516b70a6053724e80c167d),(7406318440,0x16807bc34a20d6ba68672943e7620e26893930c53161646b2),(5143226632,0x15cd0e35323522e580e4ab43e50923e29b0f70156787bd53f),(10055576440,0x167781f1176204ec5fa4527be63e18a6e8),(6245522632,0x171c3621102ce2232fa21e71e80f7bf4745417973e0)]
private def labels124 : List (Nat × Nat) := [(6623941384,0x17c067f30b0b907e06c5ac2a95e8),(5008952008,0x129f13370181a2057c12bc2e90427e3),(6955617400,0x12911bd2130643672c96444ca7205cf60167076b43d4db24a25b7c213873c467652),(7597800568,0x17c309976b2356fa5f56b441a44030a6ee00a6e62c755d),(7790329720,0x15bd6914307c428f47e1e30593873960ac8252e33fa3a41b1),(5663034568,0x15c57c51430f070f5e274f0ff5291a51026674940872af0ac7b5702445550585),(7130463352,0x13ee78c01412725d03781a5c47c67da80f4167be5b443802602b824),(5229214984,0x156829f02e3b57d12af70759e7c71b6791),(5780774152,0x15bd08d78c10039b3536ed47607278d70a6883372ca5d27c8),(10719444664,0x182358665447b4f43397c96252597503097af5007e8),(12486248632,0x177f1103587ca7ea23f27716345f4b73b761b2f4392783443816),(6836259688,0x17cb2bb69861e8183283ae10380a08079a7a732151a578040335211),(5958909448,0x10ba7df1771fc5773fc4f620707d68d0637cc2ac5c1),(5335116040,0x16231bd07465920d71338323c7cd053595202),(5994968680,0x175f4d328a49523f39b1a57203877ce4f27ff4db5182850c1),(8867718136,0x10a17dc46f1a13aa3963f67cf7815e60cc372)]
private def labels125 : List (Nat × Nat) := [(4819867336,0x16984303f832213d7bc0990367a44c739a0057115611b842a5507d0372624),(4798188232,0x128448f27e1ae6b90c67a263818c5ec7d116a3fe1257de51b35957b43f),(6507783784,0x182746b37700e1135d44e67400945697d2148),(6475632136,0x170324b38282339b3e771021436e7947d323321514023a7be7ae3e25af51b6b64e5480),(7694152552,0x14275830e67d457008c4763fe2580b86ad1b85a41a05b1),(5052995272,0x15b87fe64f1d250979d5f536f3091115957d5),(5673499336,0x17d66822884cd54b2920087402485eb2703031994130905ad68a37a749),(4755889864,0x147d64080c0134bf0a274165d4967d742043715c0381783bd4a519054a),(6882179176,0x112a7d88181037e21f549631f35509c13728c6685967b909003266b7517a1),(7144570744,0x124b7a55e562e5367dc2e68127d915969d5122551e851a0262f55676a267d),(5018451208,0x175f5832b84546836960e03de2d97057da79b1e20ad3f60ec44727302f),(11877119992,0x14626821c280d3de2151701245411ac7db),(5135015176,0x135c7dc3be81a4af7fa80144e5b9),(5925927688,0x12bb0497a57dd69226f65f5e27a270036e1f412f1e45040596f00b922d1f11f906928623e57c7b53fd7bb1cc4742664456054807d5),(7692099688,0x12bb0e633a1137d44dc33e19506763e6646427de4a0),(7036419592,0x142528459d7d82e07df1e77a92683aa73f3b346e342)]
private def labels126 : List (Nat × Nat) := [(8656954360,0x151954e2e01751872123292e11e92b91b466823c7e043a2f5371),(7178767480,0x17e14c379c30c2d41d45123bb168489026025730312),(6764357224,0x12957e24f30860596d27e464556768a0cd7e5),(9631928296,0x17cb04946f1ec39c5fa45373a6012944bb4c51a82eb65520432a2537e3),(6053582440,0x15683514d311049e13f66132b0f55893d81de7e451c6ee1d67331be371),(12004665832,0x161d4956d837e06710714821067851d7e5824),(6677273800,0x168422e4fd7e60f457a19b1405cb4b77741cc1ed13b4857db71f582),(6478444648,0x16e444c0620086793fc1290e27157e71307932fe5a66ad4851d11a0),(4635396808,0x10db74e4e62794520a05013572b962c74d0035bf7540734894d42cf7642f52417e8553),(4842231496,0x122e6831d96543061b34ea06d0551251ad72264e3366a87ba6e76510cd7e9285),(8134678504,0x14294241120ca7ea7345996107c65435696317fd7654730e1),(6997940488,0x175f5a80ed7c02e606245559c55a19e72d34150717a4327eb7aa3db6b41ad4c57b960f02b70a21f),(9995110264,0x14830244d26f61c173121e2e15b07b176b3343c67ec6b5331),(5518108936,0x16df1821c47d96f53187ed7941863307324d122a7a052e1b7),(7059409768,0x140c5f476c6ae0b503331313d7ee0e513764c44907a4d93e260b33155d),(4545126088,0x15e956328120a6e23437ef14c07160b1fd34f)]
private def labels127 : List (Nat × Nat) := [(4985027848,0x17f07412fa49f62749076e5e02476645783d4263),(7336460152,0x145846f0b57f125d1a74666f517f15e3572ab5c34065447ba4486e1202),(6900194152,0x13cf5c54034c37f21047623812d906a7bb4da45e12c72a),(5209341640,0x145b68f2800937ce23a6b41b86c20cd0d87e57f3),(7288820488,0x15f23ee27881829e46535e1f97f42a93007cd342),(5398051528,0x172503e0bc0066077f51a67d77ff6d246d0713c66e64bd25367d190),(5673831112,0x17f66df7963620066970338101a769d6c40c01446d27933b95b5342550189537),(5090928904,0x141e4a93610f43186085627f73393642156576907b5),(5326904584,0x16191fa7f864474a04160850743242e1af6040566e966a567),(6117817096,0x10e83d57f927411e2d310e49a27729754726457f7a73a6405293),(8262679672,0x139d5e93f42e53b53a75044ed2d911679b66927b7fa49d25176552105e5410a4),(6786755704,0x14fa4114091aa4644cd8105044a20e226032e21b7fa34d6653e27fb052),(7010797672,0x11e166f1c40c67871bb57724322325219b3307c615c19f09a2367fc7db6fd782),(5679328456,0x145024d7772490f070f52b26c50979a7a86907fd51c1a87b75b96fe595),(9299469304,0x17921723eb25a7fe67b7184533176a632c3115da3fd1ed814),(5774227048,0x145875f18d63a59b5491d93b65103bf23f58c49f6214171743d969f7ff7be28c14c62678318a224)]
private def labels128 : List (Nat × Nat) := [(5774682376,0x10132b307b8132010ac4d02de5d04a047c46c1bc1088006a2),(8129668984,0x14c24b57346e07ad3fe0f80033e37868012675585185de431),(5024103688,0x17f97c466377205f69e43b36e6cb80276e44f81c2d91377c13fe46e6114f028d1057816dc),(5307345160,0x14301711e76172ba11e60750b8034ae70d07e0a75341512346a580147447c09517e),(9532597240,0x173924b27411002a03712d8042896ac50c2c14bc6473e0200757),(6428309608,0x17893c180567b51139e70838d8287f73553190773bd3355a9),(5484746440,0x166200224976f02a4e68064c87807bf1e672a2c652255d),(5847595720,0x17163a133c2d766043b6448072057ad3ff3194935bf0ab51a12071f),(4382334664,0x171258b6b102853c63232206472c6563aa75c08e68c56441626701e6946af6068080883fb),(8361593848,0x171c27e67f2405114a749b2561c705173e7671b91488091204aa5de121),(10755276472,0x111750a0ce7dd69209e6d81bb80a74279a81c06d3b31410b72f86284780fc0755936d956b0c1),(8175588472,0x14353b56d11c15903ff31471180b40700a2cf32078a1df553),(7188028264,0x147d2ad29d80c3ce0a220d1d239c6085075457ce2015f65b73da66d36938b07950f),(4837866760,0x126d46b76080d7f749f0b92cb5cf0772cf1c8),(5098430152,0x12814694e480e3a26c02a931b33d53151d7bd3685bc1c04f5),(5563463272,0x108242759f6ae4443e71e463d10d80f77b26a46d5ab4424c96b23bd3a90fb202)]
private def labels129 : List (Nat × Nat) := [(5432491720,0x13cf61517229167c06b4924a18103676f552c3977137f74986c41e01e23ed6685f56ce14b0901fd),(5273921800,0x181100f6604ec82832f79d4d742e1743a62cd66d5af20f51b7643f95230cd1a041f),(7014316744,0x12b660d74b8127007c661c51c7b47b6),(10462778344,0x16df30758b4cb46f6605980eb8132095cf6c846c0400e1467),(4533360328,0x170336a3613ae81b6ed39a3ab7a65d54dd21b38a6fa02026763012c4735b381456b),(7509585016,0x135c4cb6da0b480e0cb70773f8153192bc0a631b41554156072a2190fb824),(6853184632,0x11664887b822c31e3830fe6ee7bf52e816),(8618167288,0x14818172485070b375d81d5744602c18210cd),(6438774376,0x148141e5e51828186327bc49980a0ff1f02c576250d31a3f24c9814098),(8150830072,0x15c537736a5aa33c51518419749957e5080836350ab81900a2e3167),(7771853944,0x165a45412a81a68e1f54f44a63505925fb3b306a042749),(7963567624,0x11617c04245ff81b10e3e53a84e720e5135ed1885553d43a00dc52254a),(9551407096,0x175f7e15b86f62b01d322081c74575e4c4753105075467363749),(7444601704,0x15d84304b91466071f87183957ed72b81d5d01685387a1),(6733826920,0x12f981f0e62e081e5f370b22652c1025eb7c67867245d06952f81ed),(5951449864,0x181f7c54657081c770463d2603457be72244e38b)]
private def labels130 : List (Nat × Nat) := [(7678184968,0x17d68200ed27d7bc7f068e80612f5797177da6115bf5d03162fb52e3fa),(8377841512,0x175f11c1001d905f59c08b4cc7ad2946267ec2665fc8215676b5),(6107172040,0x129063b2ed1c428a0360ff4ee1463f13953d049f15e20835782254663e26e0a93c676153d7bd202),(7442548840,0x114716d2780464648233c857d46879436079a26266e07d24a4c43fa),(10419405496,0x15cd68331313d5727172b94aa16f34f53776382445a211),(5048295112,0x142770102e26f0f05106d85592ce8037186e237e42659063d7c14d120c3037760036a831634206382504078a337),(5400671848,0x182782675852a01337f7bc4e60410c811b5185ad4b603232a),(7106822008,0x18270a12914555984a71f509d0eb41b36073e5015f01e06701cb0681a924a2ac21f17e),(7033772296,0x14873bf20d6fb35e8281020013246e008716a06c5ac28d7b93fb)]
private def proofChunks := [labels000,labels001,labels002,labels003,labels004,labels005,labels006,labels007,labels008,labels009,labels010,labels011,labels012,labels013,labels014,labels015,labels016,labels017,labels018,labels019,labels020,labels021,labels022,labels023,labels024,labels025,labels026,labels027,labels028,labels029,labels030,labels031,labels032,labels033,labels034,labels035,labels036,labels037,labels038,labels039,labels040,labels041,labels042,labels043,labels044,labels045,labels046,labels047,labels048,labels049,labels050,labels051,labels052,labels053,labels054,labels055,labels056,labels057,labels058,labels059,labels060,labels061,labels062,labels063,labels064,labels065,labels066,labels067,labels068,labels069,labels070,labels071,labels072,labels073,labels074,labels075,labels076,labels077,labels078,labels079,labels080,labels081,labels082,labels083,labels084,labels085,labels086,labels087,labels088,labels089,labels090,labels091,labels092,labels093,labels094,labels095,labels096,labels097,labels098,labels099,labels100,labels101,labels102,labels103,labels104,labels105,labels106,labels107,labels108,labels109,labels110,labels111,labels112,labels113,labels114,labels115,labels116,labels117,labels118,labels119,labels120,labels121,labels122,labels123,labels124,labels125,labels126,labels127,labels128,labels129,labels130]
private def letter (i : Nat) := (letterBits >>> (35*i))%2^35
private def window (m : Nat) (shift : Nat) :=
  ((m <<< shift) ||| (m >>> (N64-shift))) &&& ((1 <<< N64)-1)
private def twice (m : Nat) := m ||| (m <<< N64)
private def ecached (c : Nat) :=
  contains c predT (p c/512) && contains c succT (q c/512) &&
  mHA.testBit (p c/64) && mC.testBit (q c/64) &&
  pick (fun z => decide (q z/64 ≠ q c/64 ∨ z=c)) succT (q c/512)

private def sweep (b : Nat) : Nat → Nat → Nat → Bool
  | 0, _, m => m == 0
  | t+1, ids, m =>
    if ids=1 then m==0 else
      let a := letter (ids%4096%2089)
      let k := q a/64
      let safe := !mD.testBit (p b/64+((q a+B-p a)%B)/64) || fromBC b a
      safe && sweep b t (ids>>>12) (m ^^^ (1<<<k))

private def noWrapCheck (b : Nat) := around predT (P/B+B-q b) fun a =>
  if P < K a b+T4 then around succT (B-p b) fun c => decide (K a b+T4 ≤ P+K b c)
  else true

private def erow (b ids : Nat) := sweep b 96 ids
  (mC &&& (mA >>> (N64-(q b+B-p b)%B/64))) && noWrapCheck b
/- Keep numeric shards sequential to bound peak memory during kernel reduction. -/
private theorem valid000 : labels000.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid001 : labels001.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid002 : labels002.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid003 : labels003.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid004 : labels004.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid005 : labels005.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid006 : labels006.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid007 : labels007.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid008 : labels008.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid009 : labels009.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid010 : labels010.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid011 : labels011.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid012 : labels012.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid013 : labels013.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid014 : labels014.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid015 : labels015.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid016 : labels016.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid017 : labels017.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid018 : labels018.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid019 : labels019.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid020 : labels020.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid021 : labels021.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid022 : labels022.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid023 : labels023.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid024 : labels024.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid025 : labels025.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid026 : labels026.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid027 : labels027.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid028 : labels028.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid029 : labels029.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid030 : labels030.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid031 : labels031.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid032 : labels032.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid033 : labels033.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid034 : labels034.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid035 : labels035.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid036 : labels036.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid037 : labels037.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid038 : labels038.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid039 : labels039.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid040 : labels040.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid041 : labels041.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid042 : labels042.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid043 : labels043.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid044 : labels044.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid045 : labels045.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid046 : labels046.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid047 : labels047.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid048 : labels048.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid049 : labels049.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid050 : labels050.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid051 : labels051.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid052 : labels052.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid053 : labels053.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid054 : labels054.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid055 : labels055.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid056 : labels056.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid057 : labels057.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid058 : labels058.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid059 : labels059.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid060 : labels060.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid061 : labels061.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid062 : labels062.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid063 : labels063.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid064 : labels064.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid065 : labels065.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid066 : labels066.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid067 : labels067.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid068 : labels068.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid069 : labels069.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid070 : labels070.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid071 : labels071.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid072 : labels072.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid073 : labels073.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid074 : labels074.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid075 : labels075.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid076 : labels076.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid077 : labels077.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid078 : labels078.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid079 : labels079.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid080 : labels080.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid081 : labels081.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid082 : labels082.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid083 : labels083.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid084 : labels084.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid085 : labels085.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid086 : labels086.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid087 : labels087.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid088 : labels088.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid089 : labels089.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid090 : labels090.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid091 : labels091.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid092 : labels092.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid093 : labels093.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid094 : labels094.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid095 : labels095.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid096 : labels096.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid097 : labels097.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid098 : labels098.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid099 : labels099.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid100 : labels100.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid101 : labels101.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid102 : labels102.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid103 : labels103.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid104 : labels104.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid105 : labels105.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid106 : labels106.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid107 : labels107.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid108 : labels108.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid109 : labels109.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid110 : labels110.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid111 : labels111.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid112 : labels112.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid113 : labels113.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid114 : labels114.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid115 : labels115.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid116 : labels116.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid117 : labels117.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid118 : labels118.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid119 : labels119.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid120 : labels120.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid121 : labels121.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid122 : labels122.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid123 : labels123.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid124 : labels124.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid125 : labels125.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid126 : labels126.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid127 : labels127.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid128 : labels128.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid129 : labels129.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem valid130 : labels130.all (fun z => ecached z.1 && erow z.1 z.2) = true := by decide +kernel
private theorem whole : proofChunks.all (fun xs => xs.all (fun z => ecached z.1 && erow z.1 z.2)) = true := by
  simp only [proofChunks,List.all_cons,List.all_nil,Bool.and_self,
    valid000,valid001,valid002,valid003,valid004,valid005,valid006,valid007,valid008,valid009,valid010,valid011,
    valid012,valid013,valid014,valid015,valid016,valid017,valid018,valid019,valid020,valid021,valid022,valid023,
    valid024,valid025,valid026,valid027,valid028,valid029,valid030,valid031,valid032,valid033,valid034,valid035,
    valid036,valid037,valid038,valid039,valid040,valid041,valid042,valid043,valid044,valid045,valid046,valid047,
    valid048,valid049,valid050,valid051,valid052,valid053,valid054,valid055,valid056,valid057,valid058,valid059,
    valid060,valid061,valid062,valid063,valid064,valid065,valid066,valid067,valid068,valid069,valid070,valid071,
    valid072,valid073,valid074,valid075,valid076,valid077,valid078,valid079,valid080,valid081,valid082,valid083,
    valid084,valid085,valid086,valid087,valid088,valid089,valid090,valid091,valid092,valid093,valid094,valid095,
    valid096,valid097,valid098,valid099,valid100,valid101,valid102,valid103,valid104,valid105,valid106,valid107,
    valid108,valid109,valid110,valid111,valid112,valid113,valid114,valid115,valid116,valid117,valid118,valid119,
    valid120,valid121,valid122,valid123,valid124,valid125,valid126,valid127,valid128,valid129,valid130]
private theorem alphabetIdentity : proofChunks.flatten.map Prod.fst = alphabetOffsets := by decide +kernel
private theorem packedIdentity : (List.range 2089).map letter = proofChunks.flatten.map Prod.fst := by decide +kernel
attribute [local irreducible] predT succT mC mA mD mHA letterBits
private theorem pick_sound {a i : Nat} {f : Nat → Bool} {t : Tree}
    (atLeaf : contains a t i = true) (check : pick f t i = true) : f a = true := by
  induction t generalizing i with
  | leaf xs => exact List.all_eq_true.mp check a (List.contains_iff_mem.mp atLeaf)
  | node cut l r hl hr =>
    simp only [contains,pick] at atLeaf check
    split at atLeaf <;> rename_i h
    · rw [ite_eq_left h] at check; exact hl atLeaf check
    · rw [ite_eq_right h] at check; exact hr atLeaf check

private theorem around_sound {a i z : Nat} {t : Tree} {f : Nat → Bool}
    (atLeaf : contains a t i = true)
    (near : i = ((z%B)/512+N-1)%N ∨ i = (z%B)/512 ∨ i = ((z%B)/512+1)%N)
    (check : around t z f = true) : f a = true := by
  simp only [around,Bool.and_eq_true] at check
  rcases near with h | h | h
  · rw [h] at atLeaf; exact pick_sound atLeaf check.1.1
  · rw [h] at atLeaf; exact pick_sound atLeaf check.1.2
  · rw [h] at atLeaf; exact pick_sound atLeaf check.2

local macro "komega" : tactic => `(tactic| (try simp only [B,N,N64,P,T3,T4] at *; omega))

private theorem high (a b : Nat) : K a b/B=(p a+q b)%B := by
  unfold K p
  komega

private theorem p_lt (a : Nat) : p a < B := by unfold p A; komega
private theorem q_lt (a : Nat) : q a < B := by unfold q; komega

private theorem close_bins {u z d : Nat} (hu : u<B) (hd : d ≤ 341)
    (eqn : u=(z%B+d)%B ∨ z%B=(u+d)%B) :
    u/512 = ((z%B)/512+N-1)%N ∨ u/512 = (z%B)/512 ∨ u/512 = ((z%B)/512+1)%N := by
  rcases eqn with e|e <;> komega

private theorem previous_bin (a b : Nat) {y : Nat} (asc : K a b < y) (small : y < K a b+T4) :
    let z := y/B+B-q b
    p a/512 = ((z%B)/512+N-1)%N ∨ p a/512 = (z%B)/512 ∨ p a/512 = ((z%B)/512+1)%N := by
  let d := y/B-K a b/B
  have h := high a b
  have hp := p_lt a
  have hq := q_lt b
  apply close_bins hp (d := d) (by dsimp [d]; komega)
  right
  dsimp [d]; komega

private theorem following_bin (c d : Nat) {y : Nat} (asc : y < K c d) (small : K c d < y+T4) :
    let z := y/B+B-p c
    q d/512 = ((z%B)/512+N-1)%N ∨ q d/512 = (z%B)/512 ∨ q d/512 = ((z%B)/512+1)%N := by
  let e := K c d/B-y/B
  have h := high c d
  have hp := p_lt c
  have hq := q_lt d
  apply close_bins hq (d := e) (by dsimp [e]; komega)
  left
  dsimp [e]; komega

private theorem match_residue {pa pb qb qc x y : ℕ}
    (_paL : pa<B) (pbL : pb<B) (qbL : qb<B) (qcL : qc<B)
    (xHi : x/B=(pa+qb)%B) (yHi : y/B=(pb+qc)%B) (xy : x<y) :
    qc = (pa+(qb+B-pb)%B+(y/B-x/B))%B := by
  komega

private theorem projA {c} (h : ecached c = true) : contains c predT (p c/512) = true := by
  simp only [ecached,Bool.and_eq_true] at h; exact h.1.1.1.1
private theorem projC {c} (h : ecached c = true) : contains c succT (q c/512) = true := by
  simp only [ecached,Bool.and_eq_true] at h; exact h.1.1.1.2
private theorem flagA {c} (h : ecached c = true) : mHA.testBit (p c/64) = true := by
  simp only [ecached,Bool.and_eq_true] at h; exact h.1.1.2
private theorem flagC {c} (h : ecached c = true) : mC.testBit (q c/64) = true := by
  simp only [ecached,Bool.and_eq_true] at h; exact h.1.2
/- Injectivity between the occupied q buckets and the legal offset alphabet
lets the sparse enumeration represent every candidate even if its provenance
and the supplied bit tables are untrusted. -/
private theorem same_bin {a c : Nat} (ha : ecached a = true) (hc : ecached c = true)
    (eqn : q c/64 = q a/64) : c = a := by
  have m := projC hc
  have e : q c/512=q a/512 := by omega
  rw [e] at m
  simp only [ecached,Bool.and_eq_true] at ha
  have t := pick_sound m ha.2
  simpa [eqn] using t

private theorem rotation_hit {x i s : Nat} (hi : i<N64) (hs : s<N64)
    (hx : x.testBit i=true) : (window x s).testBit ((i+s)%N64) = true := by
  have ri : (i+s)%N64 < N64 := Nat.mod_lt _ (by decide)
  rw [window,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
  by_cases h : i+s<N64
  · rw [Nat.mod_eq_of_lt h]
    simp [Nat.shiftLeft_eq,h,hx]
  · have ix : (i+s)%N64=i+s-N64 := by komega
    have src : (N64-s)+(i+s-N64)=i := by omega
    rw [ix,src,hx]
    simp [Nat.shiftLeft_eq,show i+s-N64<N64 by omega]

private theorem double_hit {x i k : Nat} (_hi : i<N64) (hk : k<2) (hx : x.testBit i=true) :
    (twice x).testBit (i+k*N64) = true := by
  rw [twice,Nat.testBit_or,Nat.testBit_shiftLeft]
  rcases (show k=0 ∨ k=1 by omega) with h|h <;> simp [h,hx]

private theorem cover_bits {m v : Nat} (h : (m &&& v)=m) {i} (hi : m.testBit i = true) :
    v.testBit i = true := by
  have t := congrArg (fun z : Nat => z.testBit i) h
  simp only [Nat.testBit_and,hi,Bool.true_and] at t
  exact t

private abbrev Flags :=
  ∀ e : Fin 8, ((twice (window mHA e) &&& mA) = twice (window mHA e)) ∧
    ((twice (window mC ((N64-(e:Nat))%N64)) &&& mD) = twice (window mC ((N64-(e:Nat))%N64)))

private theorem expandedA (flags : Flags) {a : Nat} (ca : ecached a = true)
    (e : Nat) (he : e<8) (k : Nat) (hk : k<2) :
    mA.testBit ((p a/64+e)%N64+k*N64) = true := by
  have hp := p_lt a
  exact cover_bits (flags ⟨e,he⟩).1
    (double_hit (Nat.mod_lt _ (by decide)) hk (rotation_hit (by komega) (by komega) (flagA ca)))

private theorem expandedD (flags : Flags) {d : Nat} (cd : ecached d = true)
    (e : Nat) (he : e<8) (k : Nat) (hk : k<2) :
    mD.testBit ((q d/64+N64-e)%N64+k*N64) = true := by
  have hq := q_lt d
  have base : q d/64<N64 := by komega
  have id : (q d/64+N64-e)%N64 = (q d/64+(N64-e)%N64)%N64 := by komega
  rw [id]
  exact cover_bits (flags ⟨e,he⟩).2
    (double_hit (Nat.mod_lt _ (by decide)) hk (rotation_hit base (Nat.mod_lt _ (by decide)) (flagC cd)))

private theorem sweep_sound {b c t ids m : Nat} (cc : ecached c=true)
    (good : ∀ i<2089, ecached (letter i)=true)
    (hit : m.testBit (q c/64)=true) (yes : sweep b t ids m=true) :
    (!mD.testBit (p b/64+((q c+B-p c)%B)/64) || fromBC b c) = true := by
  induction t generalizing ids m with
  | zero =>
    simp only [sweep,beq_iff_eq] at yes
    simp [yes] at hit
  | succ t ih =>
    simp only [sweep] at yes
    split at yes
    · simp only [beq_iff_eq] at yes
      simp [yes] at hit
    · simp only [Bool.and_eq_true] at yes
      let u := letter (ids%4096%2089)
      by_cases h : q c/64=q u/64
      · have eqn := same_bin (good _ (Nat.mod_lt _ (by decide))) cc h
        rw [eqn]; exact yes.1
      · apply ih _ yes.2
        simp [Nat.testBit_xor, Nat.shiftLeft_eq,hit,h,Ne.symm h,u] at *
private theorem bin_coordinates {pa s qc d : ℕ} (pos : s<B) (u : qc<B)
    (small : d≤341) (eqn : qc=(pa+s+d)%B) :
    let e := (pa%64+s%64+d)/64
    let i := N64-s/64+qc/64
    e<8 ∧ i/N64<2 ∧ (pa/64+e)%N64+i/N64*N64=i := by
  dsimp only
  have eL : (pa%64+s%64+d)/64 < 8 := by komega
  have iL : (N64-s/64+qc/64)/N64 < 2 := by komega
  have digits : (pa+s+d)/64 = pa/64+s/64+(pa%64+s%64+d)/64 := by
    clear eqn pos u small eL iL
    omega
  have reduced : qc/64 = ((pa+s+d)/64)%N64 := by
    clear pos small eL iL digits
    komega
  refine ⟨eL,iL,?_⟩
  rw [digits] at reduced
  clear eqn small eL iL digits
  komega

private theorem bin_hit {a b c : Nat} (flags : Flags) (ha : ecached a = true) (hc : ecached c = true)
    (asc : K a b < K b c) (small : K b c < K a b+T4) :
    (mC &&& (mA >>> (N64-(q b+B-p b)%B/64))).testBit (q c/64) = true := by
  rw [Nat.testBit_and,Nat.testBit_shiftRight,(flagC hc),Bool.true_and]
  let d := K b c/B-K a b/B
  let s := (q b+B-p b)%B
  let e := (p a%64+s%64+d)/64
  let i := N64-s/64+q c/64
  have ds : d ≤ 341 := by dsimp [d]; komega
  have qc : q c = (p a+s+d)%B :=
    match_residue (p_lt _) (p_lt _) (q_lt _) (q_lt _) (high a b) (high b c) asc
  obtain ⟨eLt,kLt,ix⟩ := bin_coordinates (show s<B from Nat.mod_lt _ (by decide))
    (q_lt _) ds qc
  change mA.testBit i = true
  change (p a/64+e)%N64+i/N64*N64=i at ix
  rw [← ix]
  exact expandedA flags ha e eLt (i/N64) kLt

private theorem next_coordinates {pa s qc d : ℕ} (paL : pa<B) (sL : s<B) (u : qc<B)
    (small : d≤341) (eqn : qc=(pa+s+d)%B) :
    let e := (pa%64+s%64+d)/64
    let i := pa/64+s/64
    e<8 ∧ i/N64<2 ∧ (qc/64+N64-e)%N64+i/N64*N64=i := by
  dsimp only
  have eL : (pa%64+s%64+d)/64 < 8 := by komega
  have iL : (pa/64+s/64)/N64 < 2 := by komega
  have digits : (pa+s+d)/64 = pa/64+s/64+(pa%64+s%64+d)/64 := by
    clear eqn paL sL u small eL iL
    omega
  have reduced : qc/64 = ((pa+s+d)/64)%N64 := by
    clear paL sL small eL iL digits
    komega
  rw [digits] at reduced
  clear eqn small digits
  refine ⟨eL,iL,?_⟩
  komega

private theorem second_hit {b c d : Nat}
    (flags : Flags) (cd : ecached d = true)
    (asc : K b c < K c d) (small : K c d < K b c+T4) :
    mD.testBit (p b/64+((q c+B-p c)%B)/64) = true := by
  let u := K c d/B - K b c/B
  let s := (q c+B-p c)%B
  let e := (p b%64+s%64+u)/64
  let i := p b/64+s/64
  have ulo : u ≤ 341 := by dsimp [u]; komega
  have eqn : q d = (p b+s+u)%B :=
    match_residue (p_lt _) (p_lt _) (q_lt _) (q_lt _) (high b c) (high c d) asc
  obtain ⟨eL,iL,ix⟩ := next_coordinates (p_lt _) (show s<B from Nat.mod_lt _ (by decide))
    (q_lt _) ulo eqn
  change mD.testBit i = true
  change (q d/64+N64-e)%N64+i/N64*N64=i at ix
  rw [← ix]
  exact expandedD flags cd e eL (i/N64) iL


private theorem fast_bc (flags : Flags) {a b c d ids : Nat}
    (good : ∀ i<2089, ecached (letter i)=true)
    (ca : ecached a=true) (cc : ecached c=true) (cd : ecached d=true)
    (row : erow b ids=true) (xy : K a b < K b c) (yz : K b c < K c d)
    (small : K c d < K a b+T4) : fromBC b c=true := by
  simp only [erow,Bool.and_eq_true] at row
  have v := sweep_sound cc good (bin_hit flags ca cc xy (by komega)) row.1
  simpa only [second_hit flags cd yz (by komega),Bool.not_true,Bool.false_or] using v
private theorem check3 {a b c d : Nat} (ha : ecached a = true)
    (hd : ecached d = true) (cert : K c d < K a b+T4 → fromBC b c=true)
    (xy : K a b < K b c) (yz : K b c < K c d) : K a b+T3 ≤ K c d := by
  by_contra! low
  have lim : K c d < K a b+T4 := by komega
  have lim1 : K b c < K a b+T4 := by komega
  have ans := cert lim
  change around predT _ _ = true at ans
  have prev := around_sound (projA ha) (previous_bin a b xy lim1) ans
  simp only [ite_eq_left (And.intro xy lim1)] at prev
  have tail := around_sound (projC hd) (following_bin c d yz (by komega)) prev
  simp only [ite_eq_left (And.intro yz lim),Bool.and_eq_true,decide_eq_true_eq] at tail
  komega

private theorem check4 {a b c d e : Nat} (ha : ecached a = true)
    (hd : ecached d = true) (he : ecached e = true) (cert : K c d < K a b+T4 → fromBC b c=true)
    (xy : K a b < K b c) (yz : K b c < K c d) (zw : K c d < K d e) : K a b+T4 ≤ K d e := by
  by_contra! low
  have lim : K c d < K a b+T4 := by komega
  have lim1 : K b c < K a b+T4 := by komega
  have ans := cert lim
  change around predT _ _ = true at ans
  have prev := around_sound (projA ha) (previous_bin a b xy lim1) ans
  simp only [ite_eq_left (And.intro xy lim1)] at prev
  have tail := around_sound (projC hd) (following_bin c d yz (by komega)) prev
  simp only [ite_eq_left (And.intro yz lim),Bool.and_eq_true,decide_eq_true_eq] at tail
  have endTest := around_sound (projC he) (following_bin d e zw (by komega)) tail.2
  simp only [decide_eq_true_eq] at endTest
  komega

private theorem shortGap {a b c d : Nat} (ha : ecached a=true) (hd : ecached d=true)
    (cert : fromBC b c=true) (xy : K a b < K b c) (yz : K b c < K c d)
    (low : K c d < K a b+T4) :
    B*(K c d-K b c)+a ≠ 387420489*(K b c-K a b)+b := by
  have lim1 : K b c < K a b+T4 := by omega
  change around predT _ _ = true at cert
  have prev := around_sound (projA ha) (previous_bin a b xy lim1) cert
  simp only [ite_eq_left (And.intro xy lim1)] at prev
  have tail := around_sound (projC hd) (following_bin c d yz (by omega)) prev
  simp only [ite_eq_left (And.intro yz low),Bool.and_eq_true,decide_eq_true_eq] at tail
  exact tail.1.2
private theorem tableFlags : Flags := by unfold Flags; decide +kernel
private abbrev Evidence (c : Nat) := ecached c = true ∧ ∃ ids, erow c ids = true
private theorem table_evidence {a : Nat} (h : a∈proofChunks.flatten.map Prod.fst) : Evidence a := by
  obtain ⟨pair,mem,rfl⟩ := List.mem_map.mp h
  obtain ⟨xs,hx,hi⟩ := List.mem_flatten.mp mem
  have ok := List.all_eq_true.mp (List.all_eq_true.mp whole _ hx) _ hi
  simp only [Bool.and_eq_true] at ok
  exact ⟨ok.1,⟨pair.2,ok.2⟩⟩
private theorem cover {a : Nat} (h : a ∈ alphabetOffsets) : Evidence a := by
  rw [← alphabetIdentity] at h
  exact table_evidence h
private theorem letters_good (i : Nat) (h : i<2089) : ecached (letter i) = true := by
  apply (table_evidence _).1
  rw [← packedIdentity]
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩

private theorem noWrap_offset {b : Nat} (h : b∈alphabetOffsets) : noWrapCheck b=true := by
  obtain ⟨_,ids,yes⟩ := cover h
  simp only [erow,Bool.and_eq_true] at yes
  exact yes.2
open Collatz.Wave5.TileHeight
open Collatz.Wave6.Eight (sourceKey)
open Collatz.Wave1.AdelicSpectral (offset)

private theorem genuine {n J i : Nat} (hn : 0<n) (hs : Survives n J) (room : i+2≤J) :
    sourceKey n i 2 = K (offset 27 (tileSource n i)) (offset 27 (tileSource n (i+1))) := by
  rw [key_from_offset (w := 15110678775180751) hn hs room (by decide)]
  simp only [blockOffset,pow_zero,pow_one,Nat.mul_zero,Nat.zero_add,Nat.add_zero,Nat.one_mul]
  unfold K A q
  change 15110678775180751*(387420489*_+134217728*_)%18014398509481984 = _
  simp only [B,P]
  omega

/-- Universal lower bounds for chronological increasing runs of three or four
overlapping two-tile keys on genuine positive survivors. -/
theorem sharp_two_tile_lower {n J i : Nat} (hn : 0 < n) (hs : Survives n J) :
    (i+4 ≤ J → sourceKey n i 2 < sourceKey n (i+1) 2 →
       sourceKey n (i+1) 2 < sourceKey n (i+2) 2 →
       sourceKey n i 2 + 3089345792 ≤ sourceKey n (i+2) 2) ∧
    (i+5 ≤ J → sourceKey n i 2 < sourceKey n (i+1) 2 →
       sourceKey n (i+1) 2 < sourceKey n (i+2) 2 →
       sourceKey n (i+2) 2 < sourceKey n (i+3) 2 →
       sourceKey n i 2 + 45652898960 ≤ sourceKey n (i+3) 2) := by
  let c := fun j => offset 27 (tileSource n (i+j))
  have data (j : Nat) (h : i+j < J) : Evidence (c j) :=
    cover (offsets_complete (hs.1 _ h))
  have key (j : Nat) (h : i+j+2 ≤ J) : sourceKey n (i+j) 2 = K (c j) (c (j+1)) := by
    simpa only [c,Nat.add_assoc] using genuine hn hs h
  constructor
  · intro room
    rw [show sourceKey n i 2 = _ from key 0 (by omega),key 1 (by omega),key 2 (by omega)]
    intro xy yz
    obtain ⟨ca,_⟩ := data 0 (by omega)
    obtain ⟨_,ids,rb⟩ := data 1 (by omega)
    obtain ⟨cc,_⟩ := data 2 (by omega)
    obtain ⟨cd,_⟩ := data 3 (by omega)
    exact check3 ca cd (fast_bc tableFlags letters_good ca cc cd rb xy yz) xy yz
  · intro room
    rw [show sourceKey n i 2 = _ from key 0 (by omega),key 1 (by omega),key 2 (by omega),
      key 3 (by omega)]
    intro xy yz zw
    obtain ⟨ca,_⟩ := data 0 (by omega)
    obtain ⟨_,ids,rb⟩ := data 1 (by omega)
    obtain ⟨cc,_⟩ := data 2 (by omega)
    obtain ⟨cd,_⟩ := data 3 (by omega)
    obtain ⟨ce,_⟩ := data 4 (by omega)
    exact check4 ca cd ce (fast_bc tableFlags letters_good ca cc cd rb xy yz) xy yz zw

/-- A short increasing two-tile triple has unequal offset-corrected successive gaps. -/
theorem short_gap_inequality {a b c d : Nat} (ha : a∈alphabetOffsets)
    (hb : b∈alphabetOffsets) (hc : c∈alphabetOffsets) (hd : d∈alphabetOffsets)
    (xy : K a b < K b c) (yz : K b c < K c d) (low : K c d < K a b+45652898960) :
    134217728*(K c d-K b c)+a ≠ 387420489*(K b c-K a b)+b := by
  obtain ⟨_,ids,row⟩ := cover hb
  have ca := (cover ha).1
  have cd := (cover hd).1
  exact shortGap ca cd (fast_bc tableFlags letters_good ca (cover hc).1 cd row xy yz low)
    xy yz low
end Collatz.Wave9.Overlap.K2
end

namespace Collatz.Wave9.Overlap.K2

open Collatz.Wave5.TileHeight
open Collatz.Wave6.Eight (sourceKey)
open Collatz.Wave1.AdelicSpectral (offset)
open Collatz.Wave6.TileSpacing (block_key_at)

private theorem noWrap_read {a b c : ℕ} (ha : ecached a = true) (hc : ecached c = true)
    (ck : noWrapCheck b = true) : K a b+T4 ≤ P+K b c := by
  by_contra! low
  have up : K a b < P := Nat.mod_lt _ (by decide)
  have small : P < K a b+T4 := by omega
  have prev := around_sound (projA ha) (previous_bin a b up small) ck
  change (if _ then _ else _) = true at prev
  rw [ite_eq_left small] at prev
  have hq := q_lt c
  have hp := p_lt b
  have hk := high b c
  have hd : K b c/B ≤ 341 := by simp only [P,B,T4] at up low ⊢; omega
  have phase : q c = ((B-p b)%B+K b c/B)%B := by
    simp only [B] at hp hq hk ⊢
    omega
  have near := close_bins (z := B-p b) hq hd (Or.inl phase)
  exact (of_decide_eq_true (around_sound (projC hc) near prev)).not_gt low

private theorem key_project {n J k i : ℕ} (hn : 0<n) (hs : Survives n J)
    (hk : 2≤k) (room : i+k≤J) : sourceKey n i k%P=sourceKey n i 2 := by
  have s := survivor_segment hn hs
  have h : sourceKey n i k = tileSource n i%base^k := block_key_at s i k room
  rw [h,show sourceKey n i 2=tileSource n i%base^2 from block_key_at s i 2 (by omega)]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow base hk)

private theorem noWrap_path {n J i : ℕ} (hn : 0<n) (hs : Survives n J) (room : i+3≤J) :
    sourceKey n i 2+T4 ≤ P+sourceKey n (i+1) 2 := by
  let c := fun j => offset 27 (tileSource n (i+j))
  have ok (j : ℕ) (h : j<3) : c j ∈ alphabetOffsets := offsets_complete (hs.1 _ (by omega))
  have cert := noWrap_offset (ok 1 (by decide))
  have h := noWrap_read (a:=c 0) (b:=c 1) (c:=c 2) (cover (ok 0 (by decide))).1
    (cover (ok 2 (by decide))).1 cert
  simpa only [genuine hn hs (i:=i) (by omega),genuine hn hs (i:=i+1) (by omega),c,Nat.add_zero,Nat.add_assoc,Nat.reduceAdd] using h

private theorem same_page {n J k i : ℕ} (hn : 0<n) (hs : Survives n J) (hk : 2≤k)
    (room : i+1+k≤J) (ab : sourceKey n i k < sourceKey n (i+1) k)
    (small : sourceKey n (i+1) k < sourceKey n i k+T4) :
    sourceKey n i k/P = sourceKey n (i+1) k/P := by
  have nw := noWrap_path hn hs (i:=i) (by omega)
  rw [← key_project hn hs hk (by omega : i+k≤J),← key_project hn hs hk room] at nw
  simp only [T4,P] at nw small ⊢
  omega


private theorem page_data (x y z : ℕ) (xy : x<y) (yz : y<z)
    (a : x/P=y/P) (b : y/P=z/P) :
    x%P<y%P ∧ y%P<z%P ∧ y%P-x%P=y-x ∧ z%P-y%P=z-y ∧ z%P-x%P=z-x := by
  simp only [P] at *
  omega

/-- Any chronological increasing triple of keys for three or more tiles spans
at least the sharp four-key two-tile threshold. The congruence one power higher
eliminates every shorter candidate in the complete two-tile table. -/
theorem longer_triple {n J i k : ℕ} (hn : 0<n) (hs : Survives n J) (hk : 3≤k)
    (room : i+2+k≤J) (rise : sourceKey n i k < sourceKey n (i+1) k)
    (rise' : sourceKey n (i+1) k < sourceKey n (i+2) k) :
    sourceKey n i k + 45652898960 ≤ sourceKey n (i+2) k := by
  by_contra! low
  have pa := same_page hn hs (by omega : 2≤k) (by omega) rise (by simp only [T4]; omega)
  have pb := same_page hn hs (by omega : 2≤k) room rise' (by simp only [T4,Nat.add_assoc,Nat.reduceAdd]; omega)
  have pData := page_data _ _ _ rise rise' pa pb
  let c := fun j => offset 27 (tileSource n (i+j))
  have mem (j : ℕ) (h : j<4) : c j∈alphabetOffsets := offsets_complete (hs.1 _ (by omega))
  have val (j : ℕ) (h : j≤2) : sourceKey n (i+j) k % P = K (c j) (c (j+1)) := by
    have e := genuine hn hs (i:=i+j) (by omega)
    rw [key_project hn hs (by omega) (by omega),e]
    rfl
  have sa := val 0 (by decide)
  simp only [Nat.add_zero] at sa
  rw [sa,val 1 (by decide),val 2 (by decide)] at pData
  simp only [Nat.reduceAdd] at pData
  obtain ⟨xy,yz,g1,g2,g12⟩ := pData
  have ss : K (c 2) (c 3)<K (c 0) (c 1)+45652898960 := by omega
  have bad := short_gap_inequality (mem 0 (by decide)) (mem 1 (by decide))
    (mem 2 (by decide)) (mem 3 (by decide)) xy yz ss
  rw [g1,g2] at bad
  exact bad (short_gap_equality hn hs hk room rise rise' (by omega))

private theorem cost_ceiling (j n : ℕ) : offset j n+2^j ≤ 3^j := by
  induction j with
  | zero => simp [offset]
  | succ j ih =>
    have q : (2:ℕ)^j ≤ 3^j := Nat.pow_le_pow_left (by decide) j
    simp only [offset,pow_succ]
    split <;> omega

/-- With a fourth rising key, the third difference obeys the same affine law.
Combining the two adjacent gap equations improves the four-key lower bound. -/
theorem longer_four {n J i k : ℕ} (hn : 0<n) (hs : Survives n J) (hk : 3≤k)
    (room : i+3+k≤J) (ab : sourceKey n i k < sourceKey n (i+1) k)
    (bc : sourceKey n (i+1) k < sourceKey n (i+2) k)
    (cd : sourceKey n (i+2) k < sourceKey n (i+3) k) :
    sourceKey n i k+143523849504 ≤ sourceKey n (i+3) k := by
  by_contra! low
  have L := longer_triple hn hs hk (by omega) ab bc
  have h1 := short_gap_equality hn hs hk (by omega) ab bc (by omega)
  have h2 := short_gap_equality hn hs hk (i:=i+1) room bc cd (by simp only [Nat.add_assoc,Nat.reduceAdd]; omega)
  have a := cost_ceiling 27 (tileSource n i)
  have b := cost_ceiling 27 (tileSource n (i+1))
  have c := cost_ceiling 27 (tileSource n (i+2))
  simp only [base,gain,Nat.reducePow,Nat.add_assoc,Nat.reduceAdd] at *
  omega

end Collatz.Wave9.Overlap.K2

namespace Collatz.Wave9.Overlap.K2

/- Given the middle keys, each exterior key has only one free letter.
A single traversal checks the extremum on each side for both minimizers. -/
private def edgeOK (a : ℕ) : Bool :=
  let l := key3 a 5499762280 7994173960
  let r := key3 7994173960 5323664584 a
  let l' := key3 a 5973121288 5550762760
  let r' := key3 6727355512 7373594728 a
  decide (1307368873187503471072472 ≤ l ∨ l ≤ 1307368864572315090638808) &&
    decide (r ≤ 1307368873187503471072472 ∨ 1307368916069708528246328 ≤ r) &&
    decide (1549764251680904360208184 ≤ l' ∨ l' ≤ 1549763780510026230502104) &&
    decide (r' ≤ 1549764440783311589664056 ∨ 1549764500240083356229448 ≤ r')

set_option maxRecDepth 15000 in
private theorem edge_table : (proofChunks.flatten.map Prod.fst).all edgeOK = true := by
  decide +kernel

/-- The full 2,089-letter alphabet is allowed independently at both ends.
The middle offsets are fixed to those of the two attained three-tile minima. -/
theorem fixed_middle_bounds {a e : ℕ} (ha : a ∈ alphabetOffsets) (he : e ∈ alphabetOffsets) :
    (key3 a 5499762280 7994173960 < key3 5499762280 7994173960 5323664584 →
     key3 5499762280 7994173960 5323664584 < key3 7994173960 5323664584 e →
     key3 a 5499762280 7994173960+51497393437607520 ≤ key3 7994173960 5323664584 e) ∧
    (key3 a 5973121288 5550762760 < key3 5973121288 5550762760 6727355512 →
     key3 5550762760 6727355512 7373594728 < key3 6727355512 7373594728 e →
     key3 a 5973121288 5550762760+719730057125727344 ≤ key3 6727355512 7373594728 e) := by
  rw [← alphabetIdentity] at ha he
  have left := List.all_eq_true.mp edge_table a ha
  have right := List.all_eq_true.mp edge_table e he
  simp only [edgeOK,Bool.and_eq_true,decide_eq_true_eq] at left right
  rw [show key3 5499762280 7994173960 5323664584=1307368873187503471072472 by decide,
      show key3 5973121288 5550762760 6727355512=1549764251680904360208184 by decide,
      show key3 5550762760 6727355512 7373594728=1549764440783311589664056 by decide]
  constructor <;> omega

end Collatz.Wave9.Overlap.K2

namespace Collatz.Wave9.Overlap.K2

open Collatz.Wave1.AdelicSpectral (offset oddCount bit trajectory)
open Collatz.Wave5.TileHeight
open Collatz.Wave7.BlockSpread (prescribed_tiles_realized)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem all_cost_bounds :
    alphabetOffsets.all (fun a => decide (4147566280 ≤ a ∧ a ≤ 14836183480)) = true := by
  rw [← alphabetIdentity]
  decide +kernel

private theorem same_cost_of_word {u v : ℕ} (h : sourceWord u = sourceWord v) :
    offset 27 u = offset 27 v := by
  have eqall : ∀ j<27, bit j u=bit j v := fun j hj =>
    List.map_inj_left.mp h j (List.mem_range.mpr hj)
  have same (j : ℕ) (eqs : ∀ i<j, bit i u=bit i v) : offset j u=offset j v := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have ht := eqs j (by omega)
      simp only [bit,decide_eq_decide] at ht
      simp only [offset,ih (fun i hi => eqs i (by omega))]
      split <;> split <;> first | rfl | omega
  exact same 27 eqall

/-- Every word over the complete numeric offset table is realized below one
period by a genuine survivor with all affine, ternary and common-window tests. -/
theorem all_offsets_realized {J : ℕ} (pos : 0<J) (c : Fin J → ℕ)
    (letters : ∀ i, c i ∈ alphabetOffsets) :
    ∃ n, 0<n ∧ n<2^(J*27) ∧ Survives n J ∧
      ∀ i : Fin J, offset 27 (tileSource n i.val) = c i := by
  have each (i : Fin J) : ∃ r, alphabetWord (sourceWord r)=true ∧
      oddCount 27 r=18 ∧ offset 27 r=c i ∧
      4147566280 ≤ offset 27 r ∧ offset 27 r ≤ 14836183480 := by
    obtain ⟨r,hr,rc⟩ := List.mem_map.mp (letters i)
    have legal := TileAlphabet.legal_of_mem hr
    have co := (cost_eq legal).symm.trans rc
    have bnd := of_decide_eq_true (List.all_eq_true.mp all_cost_bounds _ (letters i))
    exact ⟨r,legal,count18 legal,co,by rwa [co]⟩
  choose r hr using each
  obtain ⟨n,hn,small,hs,hw⟩ := prescribed_tiles_realized pos r
    (fun i => ⟨(hr i).1,(hr i).2.1,(hr i).2.2.2⟩)
  exact ⟨n,hn,small,hs,fun i => (same_cost_of_word (hw i)).trans (hr i).2.2.1⟩

end Collatz.Wave9.Overlap.K2

namespace Collatz.Wave9.Overlap

open Collatz.Wave1.AdelicSpectral (offset)
open Collatz.Wave5.TileHeight
open Collatz.Wave6.Eight (sourceKey)

private abbrev radix : ℕ := 134217728
private abbrev limb : ℕ := 18014398509481984
private def lastDigit (d : ℕ) := (31470431377182666710615*d)%radix
private def rotation (a b c : ℕ) :=
  (key3 a b c /limb + radix - key3 b c 0 /limb)%radix

private def packedLast : ℕ := 0x7ff8458ffedbf1ff1b7e3fde2fc7fbadf8ff5e371fea7fe3fd24a47f9edf8ff38bf1fe3f563fc2cfc7f7a1b8fea7f71fcbe7e3f965ac7f29cc8fe188b1fbb72e3f6f0447ec2db8fd820b1fadd2e3f596dc7e951c8fd25ab1f9ea7e3f230e47e461b8fc84f71f902d63f178dc7e261c8fc40991f8717e3f05dac7e07d58fbdcbf1f73e7e3ee06647dbb7f8fb580b1f6a7323ed27dc7d8d3d8faddab1f5b1fe3eb24a47d601b8faaf391f531fe3e913fc7d204c8fa3d3f1f4686e3e7e7dc7cdacc8f99f3f1f2b72e3e45ce47c7f9f8f8fbff1f1e2523e317dc7c484b8f88b3f1f0d8523e0bcfc7bfd5c8f7f76b1efe1163dfa5ac7bd3358f778bf1eedc6e3dd8ffc7ba45f8f740991ee63563dcb2fc7b62fb8f67d0b1ecd6d63d98e647b2cb58f6327b1ec07223d5ba5c7ab34b8f53a391ea43323d3f2a47a6e5f8f491e91e8bb563d164a47a1ed58f434371e8206e3d03eac7a03d58f3e20b1e78bee3ce1bfc79bedf8f3776b1e6e3f63cd72fc79acfb8f3327b1e60b323cbfcfc7964948f29f911e51a163c9f6dc78f6df8f1e9b71e3a8223c6c02c78bc5f8f15e371e2b97e3c56e5c78a51c8f13d3f1e2717e3c392fc786bb58f0cefb1e1336e3c22e5c783f4b8f061fb1e0a7323c0f6fc77cbb58ef96ff1df206e3be36fc77c6148ef6e971decb6e3bcace477951c8ef1fab1de267e3ba16647726db8ee176b1dc1f563b756fc76bf4b8ed77ff1daedfe3b5adac76b2db8ed300b1da54723b32cfc764bfb8ec8c371d89df63b10264760fd58ec176b1d7a67e3ae7cfc75c0cc8eb7dbf1d6eed63addbfc75b6df8eb5b971d6b1323ad602c758b9c8eb0c291d4cb6e3a8a8e475104b8e9f9b71d2c7fe3a563dc74901b8e917391d1a12e3a317dc7460d58e8ab6b1d149fe3a230e4743b7f8e86c291d0c3f63a174fc742cfd8e815991cfd2d639e40dc73c3c88e775bf1cee35639d8ffc73a1dd8e6d8ff1cd801639a1664733e858e63dab1cc2e72397d3dc72bedf8e5776b1cab3ee395082c729d1c8e5300b1ca4b56393b2fc72659f8e48b6b1c8c7fe39164a472277d8e43dab1c7ba7e38e1bfc71bf7d8e371fb1c6b97e38d67dc7186148e2c0371c53f2238987ec71227f8e23c291c4612e38770e470dacc8e1acbf1c27b56384f4fc70915c8e1133f1c1a35638339ac704b1b8e071fb1c0b3ee380d0dc70147f8e00b6b1bf7e2e37e7e446fc5cc8df65b71bea67e37d12fc6f951c8df25f71be267e37b2cfc6f2f5c8de4efb1bc2ed637829ac6ef61b8ddd5bf1bb3116375e2fc6ebb7f8dd6b6b1bab872374f0446e86148dcecbf1b9c33237372fc6e50548dc6f3f1b8db7e371082c6e099f8dc016b1b7f36e36f74fc6dd47f8db6e971b62e7236c34fc6d6e7b8dab0991b556d6369f6dc6d179c8da0fab1b3f36e367d0dc6cb38b8d963ff1b2be7e36525ac6c9e548d920371b1c97e3631eec6c5e088d8ab6b1b149fe361effc6c38948d82f971b02b323602dac6be7fb8d7ac371af2ed635e082c6bbd5c8d7533f1ae76d635c99ac6b7cdb8d6ee371add97e35bb0e46b645f8d6c0991ad801635a86646b1ed58d638b91ac6fee35836dc6afa7b8d5e3991abba7e35716dc6aae1c8d559f71aa71fe353b0dc6a65cb8d430971a7c33234f4cfc69d8688d3a8ff1a6c41634d17dc697d5c8d2f4f71a5a67e34b46ac69593d8d2a66b1a4dc6e34922fc69184b8d20b6b1a2fb7e3458e6468af9f8d1533f1a24bee3448ae468899f8d0d1ab1a19cd6342f044684b1b8d08c391a0e86e34125ac68161b8cfec1119f9b6e33e2e6467b2fb8cf44bf19e6b7e33cc25c6792fb8cf219919dc41633b63fc67311c8ce61fb19c49523378c5c66ee5f8cd0db7199fd2e33396ac6670858ccaeff1993b56331bcfc662d3d8cc420b1986cd633097dc66061b8cbfe37197f36e32f62fc65ebb58cbb9f71973f5632d7cfc659edf8cb22fb196033232beae46579cc8cad80b195967e32af04465584c8caab6b1954cd632a00dc65371b8ca48bf19409fe327d0dc64f2db8c9b3971930e72326082c64bacc8c96f3f192c732324f2a4647adf8c84db71906fee320802c63e9ff8c7c5b718f7df631e30dc63c1058c7696b18ecbee31bb0e46371058c6a69718d4b5631a0664633e148c63ca918c6fee318d6fc6309058c605b718bfa163165ce462bc5f8c547ab18a71fe314d34462761b8c4cb97189747231236fc62459f8c43097187cb5630f8ffc61f0cc8c3d929187aed630f27dc61e27f8c3afab187586e30db0a4619bfb8c306ff185d97e30ba5ac6172fb8c2d1ab1858b6e30a8664612cdb8c22c37183972e306f6fc60c01b8c17d0b182eb7e30597dc6092fb8c1219918209fe303882c606b3d8c0bdab181497e301d6646024b58c03a39180586e2ffc7ec5fecfb8bf8c3717eb2522fd34fc5f92d58bf219917e40162fc7e445f4ed58be86ff17d03322f988e45f02db8bdd76b17b73ee2f556fc5ea99f8bd0db7179bb562f300dc5e577f8bcacbf1794df62f276ac5e227f8bc3d3f1786cd62eff8dc5dfedb8bbf9f7177b17e2ef36dc5ddcfb8bbb59917761162ededac5db6148bb64291767b7e2ec342c5d859f8baf399175d2d62ea425c5d34db8ba64bf1749bd22e865ac5ce51c8b99dab17333f62e630dc5cc39c8b985b717304162e5f42c5c98d58b8e717171ab7e2e31e445c5cfb8b8a03717103322e1adac5c26db8b84c3917074722e0dfdc5c127f8b816ff1700b6e2e007ec5be9ff8b7c5b716f7df62de92fc5bcacc8b7901116edb7e2dd7cfc5bac948b74ff716e1d2e2da63fc5b44948b686ff16cf8522d9e6dc5b20058b635bf16b5f562d5b0a45a874b8b4f5bf169d2d62d376ac5a5f7d8b48b3f168fb6e2d1acfc5a2cdb8b43d3f1686a7e2d0b0445a101b8b3f9f7167cb562cf626459e4fb8b3afab16749fe2cdf0a459badf8b32cbf1662b322cb92fc5952d58b2a097165336e2c9d3dc592cdb8b22c371641d2e2c7002c58c01b8b175bf162b2522c506ac5890cc8b1149916209fe2c356fc5857d58b0a2b9160eb322c1adac582ed58b04e6b1602c6e2bf13fc57acdb8af4d3f15e98722bc96ac5790058af0b9915dfb6e2bb76ac57625f8aec03715d612e2ba76ac574bfb8ae44ff15c7a7e2b7e7dc56f6df8adb9f715b6b322b663fc56b2fb8ad5e3715aa3562b50e44569c5f8acc037159597e2b2425c5646df8ac53991589a7e2b113fc56101b8ac1cf7157b4f62af47a455dacc8abac3715749fe2ae36fc55bdb58ab503715663562ac56645586858aad5bf155a12e2aa8664554cdb8aa909715518722aa13dc5534db8aa520b1549b6e2a9166455225f8aa30991540f762a807ec54ebb58a9ca3915380162a5c6ac5498d58a91411151e0162a3bcfc546e5f8a8d8ff150f6d62a0fc5c540b7f8a801fb14ffb6e29e92fc53cf9f8a7909714edb7e29d082c53874b8a6a7f714cfb6e299b0e453359f8a664bf14c63562989a5c53101b8a5bca914b6132296beac52d27f8a5533f14a2b3229407ec52725f8a4c7ab14971fe29266dc523edb8a46b3f148bc6e29166dc521c5f8a42c111480b6e28f626451e6db8a3c00b1472ed628dd6fc51aa458a35399145c97e28b425c515bfb8a2af39145412e28912fc511a1b8a1ec39142e356285b0a450b59f8a14b971428356284b0445092d58a0ff3f141f7fe28263dc504bfb8a038ff140696227fc22c4ff61b89feb3913ef17e27d92a44fae5f89f4c3913e841627d02644f7a1b89ee19913d806e27a5fdc4f41dd89e596b13c89fe278dffc4f169489de23913b6b32276c2644ecc7f89d6e97139eb7e273425c4e484b89c8c3913909ee27112fc4e177f89c0fab1378bee26ed9ac4dcbfb89b7e37136e35626d62fc4da4b589b327b136635626ca8e44d79cb89addab135b1fe26b24a44d52d589a8c3913509ee269ce644d290589a3d3f1342ed626807ec4cfcfb899ec39132edfe2656e5c4ca1058991c3913233f62641ce44c6e5f898d8ff1307e2e260e3fc4c06db897ec3712f89fe25e13dc4bb47f89753ff12ea41625cd9ac4b7f1b896e19912db17e25a9fdc4b3edb89674d112cd6d6259acfc4af9cc8957e9712acbee25392fc4a6c45894cdb71290e7225178dc4a1f7d89438bf128686e2507eac49f61c893e0a91272ed624df6fc49bbb5893539912693ee24d25ac49a0b5892ff3f125f85224b4ffc49579c8927437124cb6e248e3fc491a1b8922a39123d86e2463a5c48bc5f89135bf121fe7e243effc4870cc89099b71212fee241dbfc4830fd8903dbf1205f5624036dc47fedb88ff08b11f625223e40dc47bc5f88f6f9711edd2e23d0264479b3588f343711dfc6e23b96ac476c5f88ec9f711d757223a166447333588e64bf11cb2d6238b8dc470b9c88e0fab11c117e237ce6446f37d88d6e9711a92d6234c02c4691cc88d133f119e1162332cfc46521488c8c391190e7223213dc46401b88c63ff1189df62303eac4602db88c04ff1179a7e22f17dc45d2d588b9cf7116eb3222d6e5c45acb588b327b116185222bc344456c7f88ad3ff115925222a342c453a1b88a6e97114401622836dc44f4db88987bb112b72e22528e4449ed5889366b1126b7e2243eac447f1b888d8bf111a12e221c7ec442cfb887fb6b10fe73221f24a443cfc888796ff10ee35621bd0dc4372d5886d33f10d93ee21aadac432dcb8860d0b10be86e215fa5c42bedf885776b10aea7e215a6dc42a105884ecbf10903f621200dc423a1b88434371083f562104cfc42027f883dd3f1077b7e20df6fc41bbb58837599106b13220cd6fc418b7f882ff3f105bb5620a92fc4132db88262fb104c3f6208a8e441104b882200b1043016207e7dc40d65f88178bf102ce2e203f6dc40759f880e5ab1018356202b044403edf880776b100edfe20187ec4005b587fcff70ff206e1fdba5c3fa99f87ef9b70fdc9521fb2cfc3f518b87e85990fd006e1f93bec3f0b9c87e0fab0fc1a161f813fc3ef61b87da0970fad36e1f587ec3eae1c87d3d0b0fa60161f497dc3e88f487d0c290fa167e1f386643e659f87cca390f9206e1f1b6fc3e31ff87c4efb0f883561f0802c3dfd1c87bbdbf0f751fe1ee16643dadcb87b16ff0f618521ebd3dc3d525f87a73970f4a8221e930e43d237f87a300b0f3967e1e57cfc3ca77d879496b0f27b561e2f0443c4cdb87898ff0f0e3f61e167dc3c1edf8780d0b0f018521defc5c3bd61b8779f910ee7b7e1dcc25c3b827b876ecbf0edcbee1db482c3b651c876a1990ecfa2e1d97ae43b06db8760a6b0ebe9a21d774fc3ae8d5875bdbf0eb412e1d6082c3abedf875776b0ea597e1d45bfc3a859f874ecbf0e9497e1d169ec3a20d587425f70e8267e1cf74fc39e2db8733f170e5f5721cb4cfc3953358726e370e4c3f61c930e439245f8722f390e416d61c7b2fc38d3fb871967b0e31bd21c5bcfc38b38b87163990e1ba7e1c3425c384c7f8708b3f0e0f7fe1c1d0dc3805b586fedbf0df9fee1bf36dc37b8d586f65f70debc6e1bd4cfc379c5f86f35bf0de167e1bbe6dc37710586ed0110dd967e1bb026437534b86e53990dc9df61b8f2a436ee5f86d85b70dafe7e1b59bec36ae1c86d47ab0da597e1b4866436861486d0b6b0d9cb561b1c22c36261c86c24290d7aed61aea3fc35af9f86b45f70d67e2e1acdfdc357a7b86ad96b0d58b6e1aaf04435593d86a9dab0d531fe1aa00dc352e1c86a40990d409fe1a72e5c34dcfb869acbf0d34fee1a67cfc34bacc869707b0d2be7e1a3d6fc345e08868acbf0d151fe1a0802c33f6df867e2b90cf586e19e39ac33c61b8675e370ceac6e19d24a4339c5f86730970ce597e19bb2fc3362fb866a5ab0cd433219a0664332f9f86653990cc9b6e1992e6433193d866188b0cc0b6e19774fc32edcb865d1ab0cb7822193fa5c327a9f864e10b0c902d6191b6fc322ed58645a7b0c84bee18f13fc31cfd58636dbf0c6d85218beae43174b5862e5f70c54cd6189b8dc31245f86240990c416d6187b6fc30f2db861bdbf0c33e7e18676ac30ccfd8617d0b0c2e132185bcfc30b2fb86163990c2bc6e18572fc30a99f86138bf0c1e252183882c3063c8860b9f70c1497e181fa5c302cdb86053990c0747217feae42ffbb585fcdb70bf4cd617e36fc2fbadf85f6e370becbee17d64a42fa45f85f1fab0bdc41617b17dc2f534b85e86ff0bcc732178f2a42f193d85e03910bbaed61765ce42eb2db85d47ab0ba547217496ac2e6ed585cbefb0b923d217102642e1e9f85c176b0b8206e16ff6dc2dfcfb85be3ff0b7c41616f5dac2dcf9f85b7c290b6edfe16d7cfc2d9bfb85b0b3f0b60b3216b4cfc2d62db85ac0370b5782216a522c2d325f85a44ff0b41d2e16750442ce5cb859b5990b3601616630dc2cc2db8595cbf0b22e72163d6fc2c6bb5858d5bf0b19df616317dc2c5ed5858afab0b1212e16206642c3f4b85874370b0d6d616130e42c02db857f1fb0afb3ee15e30dc2bc61485774b10aec7fe15d66dc2b98d58571fab0ae3f2215a96ac2b4c7f85681990ac0b6e15776442aee5f8556d290aad85215596dc2a951c85522390a9d2d615372fc2a461b8544d3f0a87b5615080dc2a0e7b854176b0a789fe14e93fc29c0cc85376ff0a6e3f614dbbfc29b6148535cbf0a6b3ee14d602c29965f85315990a5d2d614a7e44294cdb8528dbf0a4fb6e1481eec28ced585199fb0a2fa1614597dc28ac9485158f70a22e721439c5c28725f850e20b0a18f22142e7dc283db58506c290a0bb5614174fc28239c8503a3909fd2d613e5dac27c84b84f65b709ec7fe13d64a427a7fb84f43bb09e547213c4cfc276ed584e93ff09d0dfe139f42c273cdb84e3d3f09c63561385dac26fcfb84dedbf09baed6135dbfc26af1b84d3a3909a717e13407ec266ed584c97f709916d613164a42629cc84c3dab0987a7e12ff6dc25fcfb84bd33f0971b7e12e1bfc25be1484b71fb096b3ee12c5ce42572fb84ad5bf095a12e12a7e442544fb84a74f7094c97e12912fc25074b849f9b7093b872126f6fc24c61b84971ab092d67e1258ffc249e9f8492c11092293212356fc2457d5848ab6b091187212206642435b584828ff0900b6e11e7cfc23b25484759b708e841611c76ec23899f846d8ff08d612e118f6ac23101b845f4f708bab7e116c26422d27f845988b08ad852115adac22acfb84551ab08a782211456642274b5844a0a9089336e11134fc22101b8441cf708802d610f69ec21e005843a4ff0872fee10c566421859f842f397085336e108c25c2103dd841f9b7083d872107002c20c2db8415929082536e1044cfc20779f840d1ab08156d610293fc203db5840712908071fe100d0dc2017cb840159907fd86e0fe425c1fc27b83f7ab907eb97e0fd482c1f933583f25f707ddc6e0fb86641f6ed583ec8bf07d80160f9d3441f1e9f83e31ab07c4d2e0f7e7dc1efa7b83de39907b79520f5e2fc1e80fd83cd0970798f560f1eaa41e379f83c44bf077f36e0eec3441db8d583b6e97076c4160ed25ac1d965f83b2a39075ab7e0eb425c1d5bfb83aab6b07531320e912fc1d184b83a176b0741f560e7d0dc1cbb7f83971ab072d67e0e5825c1ca5cb839420b07279520e48ae41c68d5838ce6b0712c6e0e176ac1c06db83801ab06fd6720de2e641bc10583764a906e897e0dd082c1b9b35837343706e4bee0dbf8dc1b6c5f83637ff06c6fee0d880dc1af9cc835edbf06bcdf60d716dc1ad84c835a4ff06a2b320d3c22c1a66db834cb9706948520d266dc1a439c8346f3f06884160d0c25c1a061b833ec3906780160ce5fdc19c6df8338ad1066b2d60cc8bec1980cc832f397065b0160cb4ffc1968d5832b099064e86e0c9ba5c191c7f831ec39063d86e0c5f6fc189e5483135bf0624bee0c467ec1887d5830e1990608f220c0e3fc18161b82fec3705f92520be7cfc17c27b82f820b05ed2d60bd482c1790cc82eff1705dd8720bb96ac1770cc82ec9f705ce9a20b987ec172dcb82e37f705bfa160b716dc16cf5c82d753f05acfee0b529ac16a4b582d38ff05a267e0b3b0dc16684b82ccb9705974720b276ac16401b82c44bf0587df60b013fc15f0cc82bd92905773ee0ae96ac15bacc82b71ab05692d60acf6fc15837f82afc29055967e0a8802c1506db8298e9705304160a5bce414a105829366b051fc6e0a362fc143edf828776b0509b6e0a125ac141bfb8282fab050586e0a036dc13f9cc827c5b704f7df609eeffc13ae5f827366b04e686e09c8664137f1b826d8bf04da67e09aadac133e14826623904c1a16097d0dc12f9cc825e6fb04ad36e09587ec12aadf82511e904a1d2e09436dc127845824aeff049485209276ac12481b8248dbf049167e0921ce4121b35823fe37047d87208f62fc11e69f823bdbf04773ee08ebeac11d61b8239cf70470b3208d65ac119adf82316ff045e73208bb2fc1169ff822a4bf0454332089d0dc11374b82259b7044a82208937a4111c7f822300b044586e0885dac10f93d821ec37043967e0861eec10c39c82175bf0429df6084d6fc1090cc8210fab041fb6e08396ac1070cc820a0370409b6e08093fc10061481ffb6b03fa7fe07efbec0fcacc81f901103e9a7e07c96ac0f72d581ec9f703d3b5607a00dc0f3e1481e5b9703c8016078d6fc0f027f81da09703aeb32075d4fc0ea99f81d496b03a4bee0743a5c0e859f81ccdb7039806e072b2fc0e40fd81c803703889fe07106ac0e1f4b81c210b038401607013fc0df2d581bcdb703793ee06ed6640dd7d581b7b6b036eb3206b7eac0d484b81a59b70349b6e06930e40d13f481a200b0341b6e067b2fc0cc01b81975bf0326cd6064c6ac0c827f818fe37031d67e06374fc0c6c5f818ac11031457206263fc0c3edf818776b030eb3206139ac0c0b1b8180d0b03003f605fce640bb6df8175f3f02e9a7e05cf6fc0b92d5817200b02e1d2e05c2e640b72fb816e4a902da67e05b28e40b625f816a31702c1a16056beac0ac10581569b702ac3f6054b2fc0a8b7f81511e902a16d6053d6fc0a601b814a4bf029206e051f6dc0a3a1b8146b3f028b36e05113fc0a1608813c5b70277b7e04ed66409d2d58138599026f6d604dd6fc099f8b81335bf0262dfe04c342c09725f812a5ab025212e049ce5c0934db8125c39024a822048c264091805811cb3f02394720469fdc08a77d81131ab0224b5604396ac08547f8108b3f0202dfe04030a40800fd80fedbf01f89fe03e92fc07af1b80f38bf01e63f603c2cfc07827b80ed20b01d806e03aadac074bfb80e803701cd8720397e44072f9f80e539901c89fe038622c07027f80df4d101be86e036f04406dacc80da09701b0b6e035d66406b2fb80d219901a167e032e3fc06484b80c816b018fb6e031acfc06261c80c41ab0185822030802c05ec4c80b548b016635602b92fc05504b80a9dab01531fe02a30e405427b80a6dbf014a41602930e405204c80a01fb013d97e0275dac04dcfb8099f3f0132cf602506ac047edb808f129011ba7e02372fc046c7f808acbf01131fe020d2c404138b8080d0b00ffb6e01feae403d3358076e3700e987201d22fc0372fb806ca3900d8bee01a5fdc0347fb8067db700cd67e01992fc0331cc8064db700c64f6018b4a402f11c805bdbf00b31fe015fcfc02b37d8052cbf00a2dfe0142dac02725f804a4bf008e11601176ac02177f80424290080b6e00f882c01db35803976b006fc6e00db6fc01ac5f8033f170065d1600b65ac01461c80284f7004e73200970e40129058023437003db7e006d3dc00d3fb8016c29002bc6e00572fc009c5f8010739001fe7e00363fc006bb5800a8ff0012fee001fa5c002cdb8005499000a732000fc5c0007588
private def pivot (i : ℕ) :=
  if i=0 then 0 else if i≤2089 then (packedLast >>> (27*(i-1))) % radix
  else if i≤4178 then (packedLast >>> (27*(i-2090))) % radix + radix else 2*radix

private def seek : ℕ → ℕ → ℕ → ℕ
  | 0,a,_ => a
  | k+1,a,x =>
    let m := a+2^k
    if x < pivot m then seek k a x else seek k m x

private def rankLast := seek 13 0

private def excluded (a b h c₁ c₂ : ℕ) :=
  alphabetOffsets.all fun c =>
    let q := rotation a b c
    c==c₁ || c==c₂ || (rankLast q == rankLast (q+h) && decide (pivot (rankLast q) < q))

set_option maxRecDepth 40000 in
private theorem lookup_ok : alphabetOffsets.all (fun d =>
    pivot (rankLast (lastDigit d)) == lastDigit d &&
    pivot (rankLast (lastDigit d+radix)) == lastDigit d+radix)=true := by
  rw [← K2.alphabetIdentity]
  decide +kernel

private def tailOK (a b c D : ℕ) (four : Bool) :=
  let x := key3 a b c
  alphabetOffsets.all fun d =>
    let y := key3 b c d
    decide (y ≤ x ∨ x+D ≤ y) || alphabetOffsets.all fun e =>
      let z := key3 c d e
      decide (z ≤ y ∨ x+D ≤ z) ||
        (four && alphabetOffsets.all fun f => decide (key3 d e f ≤ z ∨ x+D ≤ key3 d e f))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem numeric₃ :
    excluded 6934797160 5499762280 3 7994173960 6793047160 = true ∧
    tailOK 6934797160 5499762280 7994173960 51497393437607520 false = true ∧
    tailOK 6934797160 5499762280 6793047160 51497393437607520 false = true := by
  simp only [excluded,tailOK,← K2.alphabetIdentity]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem numeric₄ :
    excluded 6385092712 5973121288 40 5550762760 6849862504 = true ∧
    tailOK 6385092712 5973121288 5550762760 719730057125727344 true = true ∧
    tailOK 6385092712 5973121288 6849862504 719730057125727344 true = true := by
  simp only [excluded,tailOK,← K2.alphabetIdentity]
  decide +kernel

private theorem high_key (b c d : ℕ) :
    key3 b c d / limb = (key3 b c 0 / limb + lastDigit d)%radix := by
  let t := 31470431377182666710615 * (gain*(gain*b+base*c))
  have h (r s : ℕ) : (r+limb*s)%(limb*radix)/limb = (r%(limb*radix)/limb+s%radix)%radix := by
    rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, Nat.add_mul_div_left _ _ (by decide)]
    rw [Nat.add_mod_mod,Nat.mod_add_mod]
  change (31470431377182666710615*(gain*(gain*b+base*c)+base^2*d))%(limb*radix)/limb =
    ((31470431377182666710615*(gain*(gain*b+base*c)+base^2*0))%(limb*radix)/limb +
      (31470431377182666710615*d)%radix)%radix
  simp only [Nat.mul_zero,Nat.add_zero]
  rw [show 31470431377182666710615*(gain*(gain*b+base*c)+base^2*d) =
    t+limb*(31470431377182666710615*d) by dsimp [t,base,limb]; ring]
  exact h t _

private theorem seek_bounds (k a x : ℕ) : a ≤ seek k a x ∧ seek k a x < a+2^k := by
  induction k generalizing a with
  | zero => simp [seek]
  | succ k ih =>
    simp only [seek,pow_succ]
    split
    · obtain ⟨lo,hi⟩ := ih a
      omega
    · obtain ⟨lo,hi⟩ := ih (a+2^k)
      omega

private theorem seek_mono (k a x y : ℕ) (xy : x≤y) : seek k a x ≤ seek k a y := by
  induction k generalizing a with
  | zero => simp [seek]
  | succ k ih =>
    simp only [seek]
    split <;> split
    · exact ih _
    · have := (seek_bounds k a x).2; have := (seek_bounds k (a+2^k) y).1; omega
    · omega
    · exact ih _

private theorem hi_bound (a b c : ℕ) : key3 a b c /limb < radix := by
  have h : key3 a b c < 2417851639229258349412352 := Nat.mod_lt _ (by decide)
  unfold limb radix
  omega

private theorem in_arc {x y v z h : ℕ} (hx : x<radix) (hv : v<radix) (hz : z<radix)
    (xy : x≤y) (close : y≤x+h) (eqn : y=(v+z)%radix) :
    let q := (x+radix-v)%radix
    (q≤z ∧ z≤q+h) ∨ (q≤z+radix ∧ z+radix≤q+h) := by
  dsimp only
  unfold radix at *
  by_cases h₀ : v≤x <;> by_cases h₁ : v+z<134217728 <;> omega

private theorem restrict_c {a b c d D h c₁ c₂ : ℕ}
    (ex : excluded a b h c₁ c₂ = true) (bd : D≤h*limb)
    (hc : c∈alphabetOffsets) (hd : d∈alphabetOffsets)
    (xy : key3 a b c < key3 b c d) (small : key3 b c d < key3 a b c+D) :
    c=c₁ ∨ c=c₂ := by
  by_contra! bad
  have hx := (List.all_eq_true.mp ex) c hc
  simp only [beq_iff_eq,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨same,lower⟩ : rankLast (rotation a b c)=rankLast (rotation a b c+h) ∧
      pivot (rankLast (rotation a b c))<rotation a b c := by tauto
  have mem := (List.all_eq_true.mp lookup_ok) d hd
  simp only [Bool.and_eq_true,beq_iff_eq] at mem
  have arc := @in_arc (key3 a b c / limb) (key3 b c d / limb) (key3 b c 0 / limb)
    (lastDigit d) h (hi_bound ..) (hi_bound ..) (Nat.mod_lt _ (by decide))
    (Nat.div_le_div_right xy.le) (by unfold limb at *; omega) (high_key ..)
  change (_ ≤ _ ∧ _ ≤ rotation a b c+h) ∨ (_ ≤ _ ∧ _ ≤ rotation a b c+h) at arc
  have forbid (z : ℕ) (hlo : rotation a b c≤z) (hhi : z≤rotation a b c+h)
      (valid : pivot (rankLast z)=z) : False := by
    have l := seek_mono 13 0 _ _ hlo
    have u := seek_mono 13 0 _ _ hhi
    change rankLast _ ≤ rankLast z at l
    change rankLast z ≤ rankLast _ at u
    have e : rankLast z = rankLast (rotation a b c) := by omega
    rw [e] at valid
    omega
  rcases arc with ⟨hl,hh⟩|⟨hl,hh⟩
  · exact forbid _ hl hh mem.1
  · exact forbid _ hl hh mem.2

private theorem real_three {a b c d e D h c₁ c₂ : ℕ}
    (ex : excluded a b h c₁ c₂=true) (bd : D≤h*limb)
    (tail₁ : tailOK a b c₁ D false=true) (tail₂ : tailOK a b c₂ D false=true)
    (hc : c∈alphabetOffsets) (hd : d∈alphabetOffsets) (he : e∈alphabetOffsets)
    (xy : key3 a b c < key3 b c d) (yz : key3 b c d < key3 c d e) :
    key3 a b c+D ≤ key3 c d e := by
  by_contra! sm
  have alt := restrict_c ex bd hc hd xy (lt_trans yz sm)
  have tail : tailOK a b c D false=true := alt.elim (fun t => t ▸ tail₁) (fun t => t ▸ tail₂)
  simp only [tailOK,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.false_and,
    Bool.false_eq_true,or_false] at tail
  rcases tail d hd with h|h
  · omega
  · have := h e he; omega

private theorem real_four {a b c d e f D h c₁ c₂ : ℕ}
    (ex : excluded a b h c₁ c₂=true) (bd : D≤h*limb)
    (tail₁ : tailOK a b c₁ D true=true) (tail₂ : tailOK a b c₂ D true=true)
    (hc : c∈alphabetOffsets) (hd : d∈alphabetOffsets) (he : e∈alphabetOffsets)
    (hf : f∈alphabetOffsets) (xy : key3 a b c < key3 b c d)
    (yz : key3 b c d < key3 c d e) (zw : key3 c d e < key3 d e f) :
    key3 a b c+D ≤ key3 d e f := by
  by_contra! sm
  have alt := restrict_c ex bd hc hd xy (lt_trans yz (lt_trans zw sm))
  have tail : tailOK a b c D true=true := alt.elim (fun t => t ▸ tail₁) (fun t => t ▸ tail₂)
  simp only [tailOK,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.true_and] at tail
  rcases tail d hd with h|h
  · omega
  · rcases h e he with h|h
    · omega
    · have := h f hf; omega

/-- For each minimizing two-offset prefix, all legal continuations obey the
attained three-block span, on every survivor and at every feasible position. -/
theorem fixed_pair_three_block_spans {n J p : ℕ} (hp : 0<n) (hs : Survives n J) :
    let c := fun i => offset 27 (tileSource n (p+i))
    let K := fun i => sourceKey n (p+i) 3
    (c 0=6934797160 → c 1=5499762280 → p+5≤J → K 0<K 1 → K 1<K 2 →
      K 0+51497393437607520≤K 2) ∧
    (c 0=6385092712 → c 1=5973121288 → p+6≤J → K 0<K 1 → K 1<K 2 → K 2<K 3 →
      K 0+719730057125727344≤K 3) := by
  let c := fun i => offset 27 (tileSource n (p+i))
  let K := fun i => sourceKey n (p+i) 3
  have mem (i) (r : p+i<J) : c i∈alphabetOffsets := offsets_complete (hs.1 (p+i) r)
  have keys (j) (r : p+j+3≤J) : K j=key3 (c j) (c (j+1)) (c (j+2)) := by
    simpa only [K,c,Nat.add_assoc] using @key3_at n J (p+j) hp hs r
  constructor
  · intro ca cb room xy yz
    change c 0=_ at ca; change c 1=_ at cb
    change K 0<K 1 at xy; change K 1<K 2 at yz; change K 0+_≤K 2
    rw [keys 0 (by omega),keys 1 (by omega),ca,cb] at xy
    rw [keys 1 (by omega),keys 2 (by omega),cb] at yz
    rw [keys 0 (by omega),keys 2 (by omega),ca,cb]
    exact real_three numeric₃.1 (by decide) numeric₃.2.1 numeric₃.2.2
      (mem 2 (by omega)) (mem 3 (by omega)) (mem 4 (by omega)) xy yz
  · intro ca cb room xy yz zw
    change c 0=_ at ca; change c 1=_ at cb
    change K 0<K 1 at xy; change K 1<K 2 at yz; change K 2<K 3 at zw; change K 0+_≤K 3
    rw [keys 0 (by omega),keys 1 (by omega),ca,cb] at xy
    rw [keys 1 (by omega),keys 2 (by omega),cb] at yz
    rw [keys 2 (by omega),keys 3 (by omega)] at zw
    rw [keys 0 (by omega),keys 3 (by omega),ca,cb]
    exact real_four numeric₄.1 (by decide) numeric₄.2.1 numeric₄.2.2
      (mem 2 (by omega)) (mem 3 (by omega)) (mem 4 (by omega)) (mem 5 (by omega)) xy yz zw

end Collatz.Wave9.Overlap

#print axioms Collatz.Wave9.TileAlphabet.legal_residue
#print axioms Collatz.Wave9.TileAlphabet.legal_of_mem
#print axioms Collatz.Wave9.TileAlphabet.word_mod
#print axioms Collatz.Wave9.NineReplay.page223_flight
#print axioms Collatz.Wave9.NineReplay.page211_control
#print axioms Collatz.Wave9.NineReplay.page223_cylinder
#print axioms Collatz.Wave9.SymbolicReturns.permission_on_ray
#print axioms Collatz.Wave9.SymbolicReturns.includes_tree
#print axioms Collatz.Wave9.SymbolicReturns.bounded_terminates
#print axioms Collatz.Wave9.SymbolicReturns.new_491_ray
#print axioms Collatz.Wave9.SymbolicReturns.blocked_iff
#print axioms Collatz.Wave9.SymbolicReturns.next_residual
#print axioms Collatz.Wave9.SymbolicReturns.terminal_iff
#print axioms Collatz.Wave9.SymbolicReturns.wall_values
#print axioms Collatz.Wave9.SymbolicReturns.terminal_capture_iff
#print axioms Collatz.Wave9.SymbolicReturns.wall_reopened
#print axioms Collatz.Wave9.SymbolicReturns.sharp_delays
#print axioms Collatz.Wave9.SymbolicReturns.marked_25_to_29
#print axioms Collatz.Wave9.SymbolicReturns.wall_interval_in_five
#print axioms Collatz.Wave9.SymbolicReturns.terminal_in_next_five
#print axioms Collatz.Wave9.SymbolicReturns.least_terminal_937
#print axioms Collatz.Wave9.SymbolicReturns.threshold_937_703
#print axioms Collatz.Wave9.Overlap.runKeys_eq
#print axioms Collatz.Wave9.Overlap.key_from_offset
#print axioms Collatz.Wave9.Overlap.height_of_span
#print axioms Collatz.Wave9.Overlap.overlap_witnesses
#print axioms Collatz.Wave9.Overlap.benchmark_spans
#print axioms Collatz.Wave9.Overlap.offsets_complete
#print axioms Collatz.Wave9.Overlap.check3_sound
#print axioms Collatz.Wave9.Overlap.witness_alphabet_checked
#print axioms Collatz.Wave9.NineReplay.flight_1683_15352
#print axioms Collatz.Wave9.NineReplay.flight_412_10552
#print axioms Collatz.Wave9.NineReplay.flight_2985_75128
#print axioms Collatz.Wave9.NineReplay.flight_3779_33592
#print axioms Collatz.Wave9.NineReplay.flight_3279_27576
#print axioms Collatz.Wave9.NineReplay.flight_3128_73416
#print axioms Collatz.Wave9.NineReplay.flight_809_00952
#print axioms Collatz.Wave9.NineReplay.flight_2624_81112
#print axioms Collatz.Wave9.NineReplay.flight_4044_42600
#print axioms Collatz.Wave9.NineReplay.flight_3298_43064
#print axioms Collatz.Wave9.NineReplay.flight_450_53640
#print axioms Collatz.Wave9.NineReplay.flight_1747_54856
#print axioms Collatz.Wave9.NineReplay.flight_3987_62616
#print axioms Collatz.Wave9.FactorJoin.factor_cover
#print axioms Collatz.Wave9.FactorJoin.factor_buckets
#print axioms Collatz.Wave9.FactorJoin.projected_before_ninth
#print axioms Collatz.Wave9.FactorJoin.survivor_factor_lookup
#print axioms Collatz.Wave9.NineReplay.audited_right_buckets
#print axioms Collatz.Wave9.NineReplay.least_list_and_cylinder
#print axioms Collatz.Wave9.NineReplay.least_run_spans
#print axioms Collatz.Wave9.Overlap.gap_recurrence
#print axioms Collatz.Wave9.Overlap.short_gap_equality
#print axioms Collatz.Wave9.Overlap.K2.sharp_two_tile_lower
#print axioms Collatz.Wave9.Overlap.K2.short_gap_inequality
#print axioms Collatz.Wave9.Overlap.K2.longer_triple
#print axioms Collatz.Wave9.Overlap.K2.longer_four
#print axioms Collatz.Wave9.Overlap.K2.fixed_middle_bounds
#print axioms Collatz.Wave9.Overlap.K2.all_offsets_realized
#print axioms Collatz.Wave9.Overlap.fixed_pair_three_block_spans
