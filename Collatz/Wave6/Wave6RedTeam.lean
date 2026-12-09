import Collatz.Wave5.Wave5RedTeam

/-!
# Unit-offset controls for the ternary Syracuse laws

The signed backward-tree bound, positive zero-insertion orbits and synchronized
displacement controls accompany the modular-law barriers. The finite laws include level zero. Shift parameters and conditioning events are
transported along the same additive equivalence as the endpoint. The projection
identities use one integer multiplier at all conductors.
-/

namespace Collatz.Wave6.RedTeam

open Collatz.Theory Collatz.Wave5.RedTeam
open scoped BigOperators
noncomputable section

abbrev Level (k : ℕ) := ZMod (3^k)
abbrev TowerLaw := (k : ℕ) → Level k → ℝ

/-- The additive automorphism induced by the offset on each ternary conductor. -/
def offsetEquiv (d : ℤ) (hd : d.natAbs.Coprime 3) (k : ℕ) : Level k ≃+ Level k :=
  { Equiv.ofBijective _ (offset_frequency_bijective d hd k) with
    map_add' := mul_add (d : Level k) }

/-- Exact mass, evaluated at corresponding residues. -/
theorem offset_mass (d : ℤ) (hd : d.natAbs.Coprime 3) (k : ℕ) (x : Level k) :
    syrLawOffset d k (offsetEquiv d hd k x) = syrLaw k x := by
  classical
  change (∑ y, if (d : Level k)*y = d*x then syrLaw k y else 0) = _
  simp only [(offset_frequency_bijective d hd k).injective.eq_iff]
  simp

/-- Compatible additive relabelings at every level of the projective system. -/
structure TowerIso (p q : TowerLaw) where
  level : (k : ℕ) → Level k ≃+ Level k
  project : ∀ k x, syrProj k (level (k+1) x) = level k (syrProj k x)
  mass : ∀ k x, q k (level k x) = p k x

def unitTowerIso (d : ℤ) (hd : d.natAbs.Coprime 3) : TowerIso syrLaw (syrLawOffset d) where
  level := offsetEquiv d hd
  project k x := by
    change syrProj k ((d : Level (k+1))*x) = (d : Level k)*syrProj k x
    rw [map_mul, map_intCast]
  mass := offset_mass d hd

def Invariant (P : TowerLaw → Prop) : Prop :=
  ∀ (p q : TowerLaw), TowerIso p q → (P p ↔ P q)

/-- The complete projective modular-law sequence has the same isomorphism type. -/
theorem invariant_offset_iff (P : TowerLaw → Prop) (hP : Invariant P)
    (d : ℤ) (hd : d.natAbs.Coprime 3) : P syrLaw ↔ P (syrLawOffset d) :=
  hP _ _ (unitTowerIso d hd)

/-- No true invariant of the law tower can imply universal positive integer
hitting by a single implication valid for both signs. -/
theorem no_invariant_hitting_transfer (P : TowerLaw → Prop) (hinv : Invariant P)
    (h : P syrLaw) :
    ¬ (∀ s : Bool, P (SignedLaw s) →
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, (signedMap s)^[j] n = 1) := by
  intro htransfer
  exact signed_norm_counterexample.2 (htransfer true ((invariant_offset_iff P hinv (-1)
    (by decide)).mp h))

/-- Adding the same positive predecessor-density premise as in Wave 5D still
cannot rescue a sign-uniform transfer from a true invariant law predicate. -/
theorem no_invariant_density_transfer (P : TowerLaw → Prop) (hinv : Invariant P)
    (h : P syrLaw) (hc : predecessorCountInput Wave1.AdversarialBarriers.minusControl) :
    ¬ (∀ s : Bool, P (SignedLaw s) →
      (∀ a : ℕ, 0 < a → ¬ 3 ∣ a → 0 < Wave3.DensityAmplification.lowerNaturalDensity
        (Wave3.RedTeam.Basins.basin (signedMap s) a)) →
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, (signedMap s)^[j] n = 1) := by
  intro ht
  exact signed_norm_counterexample.2 (ht true ((invariant_offset_iff P hinv (-1)
    (by decide)).mp h) (fun _ => positive_basin_of_count hc))

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Reindex a mass function by sending the atom at x to e(x). -/
def transport {V : Type*} (e : G ≃+ G) (p : G → V) (x : G) : V := p (e.symm x)

theorem offset_eq_transport (d : ℤ) (hd : d.natAbs.Coprime 3) (k : ℕ) :
    syrLawOffset d k = transport (offsetEquiv d hd k) (syrLaw k) := by
  funext x
  simpa [transport] using offset_mass d hd k ((offsetEquiv d hd k).symm x)

/-- All sums of a pointwise function of the masses are invariant. -/
theorem atom_sum_transport (e : G ≃+ G) (p : G → ℝ) (F : ℝ → ℝ) :
    ∑ x, F (transport e p x) = ∑ x, F (p x) :=
  e.symm.toEquiv.sum_comp (fun x => F (p x))

def tv (p q : G → ℝ) : ℝ := (∑ x, |p x - q x|) / 2

theorem tv_transport (e : G ≃+ G) (p q : G → ℝ) :
    tv (transport e p) (transport e q) = tv p q := by
  unfold tv
  rw [show (∑ x, |transport e p x - transport e q x|) = ∑ x, |p x - q x| from
    e.symm.toEquiv.sum_comp (fun x => |p x-q x|)]

def shift {V : Type*} (a : G) (p : G → V) (x : G) := p (x-a)

omit [Fintype G] in
theorem shift_transport {V : Type*} (e : G ≃+ G) (a : G) (p : G → V) :
    shift (e a) (transport e p) = transport e (shift a p) := by
  funext x
  simp [shift, transport]

theorem shifted_tv_transport (e : G ≃+ G) (a : G) (p q : G → ℝ) :
    tv (transport e p) (shift (e a) (transport e q)) = tv p (shift a q) := by
  rw [shift_transport, tv_transport]

/-- Reflection is exceptional: the self-translation distance is even in its lag. -/
theorem reflected_shifted_tv (k : ℕ) (a : Level k) :
    tv (syrLawMinus k) (shift a (syrLawMinus k)) = tv (syrLaw k) (shift a (syrLaw k)) := by
  have he : offsetEquiv (-1) (by decide) k (-a) = a := by
    change ((-1:ℤ) : Level k)*(-a) = a
    simp
  change tv (syrLawOffset (-1) k) (shift a (syrLawOffset (-1) k)) = _
  rw [offset_eq_transport (-1) (by decide), ← he, shifted_tv_transport, he]
  unfold tv
  congr 1
  apply Fintype.sum_equiv (Equiv.addRight a)
  intro x
  simp [shift, abs_sub_comm]

def collisionEnergy (p : G → ℝ) := ∑ x, p x^2
def shannon (p : G → ℝ) := -∑ x, p x * Real.log (p x)
/-- Order zero uses the number of nonzero atoms, including for sparse laws. -/
def hartley (p : G → ℝ) := Real.log (∑ x, if p x = 0 then (0:ℝ) else 1)
def minEntropy (p : G → ℝ) := -Real.log (sSup (Set.range p))

/-- The usual finite orders on probability laws, with endpoint conventions at zero and one. -/
def renyi (s : ℝ) (p : G → ℝ) :=
  if s = 0 then hartley p else if s = 1 then shannon p else Real.log (∑ x, p x ^ s) / (1-s)

theorem collision_transport (e : G ≃+ G) (p : G → ℝ) :
    collisionEnergy (transport e p) = collisionEnergy p :=
  atom_sum_transport e p (fun v => v^2)

theorem shannon_transport (e : G ≃+ G) (p : G → ℝ) :
    shannon (transport e p) = shannon p :=
  congrArg Neg.neg (atom_sum_transport e p (fun v => v * Real.log v))

theorem hartley_transport (e : G ≃+ G) (p : G → ℝ) :
    hartley (transport e p) = hartley p :=
  congrArg Real.log (atom_sum_transport e p (fun v => if v = 0 then 0 else 1))

omit [Fintype G] in
theorem minEntropy_transport (e : G ≃+ G) (p : G → ℝ) :
    minEntropy (transport e p) = minEntropy p := by
  have hr : Set.range (transport e p) = Set.range p := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e.symm x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨e x, by simp [transport]⟩
  simp only [minEntropy, hr]

theorem renyi_transport (e : G ≃+ G) (s : ℝ) (p : G → ℝ) :
    renyi s (transport e p) = renyi s p := by
  unfold renyi
  rw [hartley_transport, shannon_transport, atom_sum_transport e p (fun v => v^s)]

/-- The law conditional on an endpoint event, with Lean's total division. -/
def conditioned (p : G → ℝ) (A : Set G) (x : G) : ℝ := by
  classical
  exact (if x ∈ A then p x else 0) / ∑ y, if y ∈ A then p y else 0

theorem conditioned_transport (e : G ≃+ G) (p : G → ℝ) (A : Set G) :
    conditioned (transport e p) (e.symm ⁻¹' A) = transport e (conditioned p A) := by
  classical
  funext x
  unfold conditioned transport
  simp only [Set.mem_preimage]
  congr 1
  exact e.symm.toEquiv.sum_comp (fun y => if y ∈ A then p y else 0)

/-- The ordinary group convolution for arbitrary complex masses is covariant. -/
theorem convolution_transport {N : ℕ} [NeZero N] (e : ZMod N ≃+ ZMod N)
    (p q : ZMod N → ℂ) :
    zmodConv N (transport e p) (transport e q) = transport e (zmodConv N p q) := by
  funext x
  unfold transport zmodConv
  simp only [map_sub]
  exact e.symm.toEquiv.sum_comp (fun y => p y * q (e.symm x - y))

private theorem subgroup_scalar {N : ℕ} [NeZero N] (H : AddSubgroup (ZMod N))
    (a : ZMod N) {x : ZMod N} (hx : x ∈ H) : a*x ∈ H := by
  rw [← ZMod.natCast_zmod_val a, ← nsmul_eq_mul]
  exact H.nsmul_mem hx _

/-- On a cyclic group every additive subgroup is fixed, even when its chosen
generator moves. -/
theorem subgroup_offset (d : ℤ) (hd : d.natAbs.Coprime 3) (k : ℕ)
    (H : AddSubgroup (Level k)) (x : Level k) : offsetEquiv d hd k x ∈ H ↔ x ∈ H := by
  obtain ⟨a, ha⟩ := (offset_frequency_bijective d hd k).surjective 1
  change (d : Level k)*a = 1 at ha
  constructor
  · intro hx
    have h := subgroup_scalar H a hx
    change a * (d*x) ∈ H at h
    rwa [← mul_assoc, mul_comm a, ha, one_mul] at h
  · exact subgroup_scalar H d

def subgroupUniform {N : ℕ} (H : AddSubgroup (ZMod N)) (x : ZMod N) : ℂ := by
  classical
  exact if x ∈ H then (Nat.card H : ℂ)⁻¹ else 0

theorem uniform_transport (d : ℤ) (hd : d.natAbs.Coprime 3) (k : ℕ)
    (H : AddSubgroup (Level k)) :
    transport (offsetEquiv d hd k) (subgroupUniform H) = subgroupUniform H := by
  classical
  funext x
  obtain ⟨y, rfl⟩ := (offsetEquiv d hd k).surjective x
  simp [transport, subgroupUniform, subgroup_offset]

theorem convolution_coset_transport (d : ℤ) (hd : d.natAbs.Coprime 3) (k : ℕ)
    (H : AddSubgroup (Level k)) (a : Level k) (p : Level k → ℂ) :
    zmodConv _ (transport (offsetEquiv d hd k) p)
      (shift (offsetEquiv d hd k a) (subgroupUniform H)) =
    transport (offsetEquiv d hd k) (zmodConv _ p (shift a (subgroupUniform H))) := by
  rw [← convolution_transport, ← shift_transport, uniform_transport]


/-- The 6B half-ℓ¹ smoothing formula is unchanged for any complex mass
and every cyclic subgroup, including every fine-scale Haar kernel. -/
theorem fineTV_transport (d : ℤ) (hd : d.natAbs.Coprime 3) (k : ℕ)
    (p : Level k → ℂ) (g : Level k) :
    (∑ x, ‖transport (offsetEquiv d hd k) p x -
      zmodConv _ (transport (offsetEquiv d hd k) p) (cyclicUniform _ g) x‖) / 2 =
    (∑ x, ‖p x - zmodConv _ p (cyclicUniform _ g) x‖) / 2 := by
  let e := offsetEquiv d hd k
  have hu : transport e (cyclicUniform _ g) = cyclicUniform _ g :=
    uniform_transport d hd k (AddSubgroup.zmultiples g)
  have hc := convolution_transport e p (cyclicUniform _ g)
  rw [hu] at hc
  change (∑ x, ‖transport e p x - zmodConv _ (transport e p) (cyclicUniform _ g) x‖)/2 = _
  rw [hc]
  congr 1
  exact e.symm.toEquiv.sum_comp (fun x => ‖p x - zmodConv _ p (cyclicUniform _ g) x‖)

/-- Full ℓ¹ oscillation in Tao's two-conductor formulation of Proposition 1.14. -/
def fineOsc (p : TowerLaw) (m h : ℕ) : ℝ :=
  let π := ZMod.castHom (Nat.pow_dvd_pow 3 (show m ≤ m+h by omega)) (Level m)
  ∑ x : Level (m+h), |p (m+h) x - p m (π x) / (3:ℝ)^h|

theorem fineOsc_offset (d : ℤ) (hd : d.natAbs.Coprime 3) (m h : ℕ) :
    fineOsc (syrLawOffset d) m h = fineOsc syrLaw m h := by
  let π := ZMod.castHom (Nat.pow_dvd_pow 3 (show m ≤ m+h by omega)) (Level m)
  have commute (x : Level (m+h)) : π (offsetEquiv d hd (m+h) x) =
      offsetEquiv d hd m (π x) := by
    change π ((d : Level (m+h))*x) = (d : Level m)*π x
    rw [map_mul, map_intCast]
  unfold fineOsc
  apply Fintype.sum_equiv (offsetEquiv d hd (m+h)).symm.toEquiv
  intro x
  obtain ⟨y,rfl⟩ := (offsetEquiv d hd (m+h)).surjective x
  change |syrLawOffset d (m+h) _ - syrLawOffset d m (π _) / _| = _
  rw [commute, offset_mass, offset_mass]
  simp [π]


/-- Conditional TV on a residue fiber in the full two-conductor formulation. -/
def fiberTV (p : TowerLaw) (m h : ℕ) (a : Level m) : ℝ :=
  let π := ZMod.castHom (Nat.pow_dvd_pow 3 (show m ≤ m+h by omega)) (Level m)
  (∑ x : Level (m+h) with π x = a, |p (m+h) x / p m a - 1/(3:ℝ)^h|)/2

theorem fiberTV_offset (d : ℤ) (hd : d.natAbs.Coprime 3) (m h : ℕ) (a : Level m) :
    fiberTV (syrLawOffset d) m h (offsetEquiv d hd m a) = fiberTV syrLaw m h a := by
  let π := ZMod.castHom (Nat.pow_dvd_pow 3 (show m ≤ m+h by omega)) (Level m)
  have commute (x : Level (m+h)) : π (offsetEquiv d hd (m+h) x) =
      offsetEquiv d hd m (π x) := by
    change π ((d : Level (m+h))*x) = (d : Level m)*π x
    rw [map_mul, map_intCast]
  symm
  unfold fiberTV
  simp only [Finset.sum_filter]
  congr 1
  apply Fintype.sum_equiv (offsetEquiv d hd (m+h)).toEquiv
  intro x
  change (if π x = a then _ else _) =
    (if π (offsetEquiv d hd (m+h) x) = offsetEquiv d hd m a then _ else _)
  simp [commute, offset_mass]

theorem exceptional_fiber_mass (d : ℤ) (hd : d.natAbs.Coprime 3) (m h : ℕ) (ε : ℝ) :
    (∑ a : Level m with ε ≤ fiberTV (syrLawOffset d) m h a, syrLawOffset d m a) =
      ∑ a : Level m with ε ≤ fiberTV syrLaw m h a, syrLaw m a := by
  symm
  simp only [Finset.sum_filter]
  apply Fintype.sum_equiv (offsetEquiv d hd m).toEquiv
  intro a
  change (if ε ≤ fiberTV syrLaw m h a then _ else _) =
    (if ε ≤ fiberTV (syrLawOffset d) m h (offsetEquiv d hd m a) then _ else _)
  simp [fiberTV_offset, offset_mass]

/-- Every exponent and numerical constant transfer simultaneously. -/
theorem prop114_bound_iff (d : ℤ) (hd : d.natAbs.Coprime 3) (A C : ℝ) :
    (∀ m h : ℕ, 1 ≤ m → fineOsc (syrLawOffset d) m h ≤ C * (m:ℝ)^(-A)) ↔
    (∀ m h : ℕ, 1 ≤ m → fineOsc syrLaw m h ≤ C * (m:ℝ)^(-A)) := by
  simp only [fineOsc_offset d hd]


/-- The endpoint of a prescribed word of positive geometric waits. -/
def waitEnd (k : ℕ) (d : Level k) (w : List ℕ) (x : Level k) : Level k :=
  w.foldl (fun y a => ((2 : Level k)⁻¹)^a * (3*y+d)) x

theorem waitEnd_scale (k : ℕ) (d : Level k) (w : List ℕ) (x : Level k) :
    waitEnd k d w (d*x) = d * waitEnd k 1 w x := by
  induction w generalizing x with
  | nil => simp [waitEnd]
  | cons a w ih =>
    change waitEnd k d w (_^a * (3*(d*x)+d)) =
      d * waitEnd k 1 w (_^a * (3*x+1))
    rw [show ((2 : Level k)⁻¹)^a * (3*(d*x)+d) =
      d * (((2 : Level k)⁻¹)^a * (3*x+1)) by ring, ih]


/-- Joint geometric expectation carrying the chronological wait word as a mark. -/
def markedMean {N : ℕ} (q d : ZMod N) :
    ℕ → (List ℕ → ZMod N → ℂ) → ℂ
  | 0, f => f [] 0
  | k+1, f => ∑' a : ℕ, (1/2 : ℂ)^(a+1) * markedMean q d k
      (fun w y => f (w ++ [a+1]) (q^(a+1)*(3*y+d)))

private theorem markedMean_scale {N : ℕ} (q d : ZMod N) (k : ℕ)
    (f : List ℕ → ZMod N → ℂ) :
    markedMean q d k f = markedMean q 1 k (fun w x => f w (d*x)) := by
  induction k generalizing f with
  | zero => simp [markedMean]
  | succ k ih =>
    simp only [markedMean, ih]
    apply tsum_congr
    intro a
    congr 2
    funext w y
    congr 1
    ring

private theorem markedMean_forget {N : ℕ} (q d : ZMod N) (k : ℕ) (f : ZMod N → ℂ) :
    markedMean q d k (fun _ => f) = offsetOrbitMean q d k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [markedMean, offsetOrbitMean, ih]

/-- Law of the actual geometric update conditional on any event of the waits.
Its unconditional specialization below is the repository's Syracuse law. -/
def markedLaw (k : ℕ) (d : Level k) (A : Set (List ℕ)) (x : Level k) : ℝ := by
  classical
  let q := (2 : Level k)⁻¹
  exact (markedMean q d k (fun w y => if w ∈ A ∧ y = x then 1 else 0) /
    markedMean q d k (fun w _ => if w ∈ A then 1 else 0)).re

theorem markedLaw_transport (d : ℤ) (hd : d.natAbs.Coprime 3) (k : ℕ) (A : Set (List ℕ)) :
    markedLaw k d A = transport (offsetEquiv d hd k) (markedLaw k 1 A) := by
  classical
  funext x
  obtain ⟨y,rfl⟩ := (offsetEquiv d hd k).surjective x
  simp only [transport, AddEquiv.symm_apply_apply, markedLaw]
  change (markedMean _ (d : Level k) _ (fun w z => if w ∈ A ∧ z = d*y then 1 else 0) /
    markedMean _ (d : Level k) _ _).re = _
  rw [markedMean_scale _ (d : Level k), markedMean_scale _ (d : Level k)]
  simp only [(offset_frequency_bijective d hd k).injective.eq_iff]

theorem markedLaw_univ (d : ℤ) (hd : d.natAbs.Coprime 3) (k : ℕ) :
    markedLaw k d Set.univ = syrLawOffset d k := by
  classical
  have total : ∑ y, syrLawOffset d k y = 1 := by
    rw [offset_eq_transport d hd]
    exact ((offsetEquiv d hd k).symm.toEquiv.sum_comp (syrLaw k)).trans (syrLaw_sum_one k)
  funext x
  simp only [markedLaw, Set.mem_univ, true_and, ite_true, markedMean_forget, offsetOrbitMean_law]
  simp [mul_ite, ← Complex.ofReal_sum, total]
/-- Equality of fixed *untransported* shifts fails for a general unit. -/
theorem lag_one_mod_nine :
    tv (syrLaw 2) (shift 1 (syrLaw 2)) = 7/9 ∧
    tv (syrLawOffset 5 2) (shift 1 (syrLawOffset 5 2)) = 2/3 := by
  let q (x : ZMod 9) : ℚ := ![0, 8, 16, 0, 11, 4, 0, 2, 22] x / 63
  have mass (x : ZMod 9) : syrLaw 2 x = (q x : ℝ) := syrLaw_mod_nine x
  let t (a : ZMod 9) := (∑ x, |q x - q (x-a)|)/2
  have eqt (a : ZMod 9) : tv (syrLaw 2) (shift a (syrLaw 2)) = (t a : ℝ) := by
    simp [tv, shift, t, mass]
  have one : t 1 = 7/9 := by decide +kernel
  have two : t 2 = 2/3 := by decide +kernel
  have he : offsetEquiv 5 (by decide) 2 2 = 1 := by
    change (5 : ZMod 9)*2 = 1
    decide
  constructor
  · rw [eqt, one]
    norm_num
  · rw [offset_eq_transport 5 (by decide), ← he, shifted_tv_transport, eqt, two]
    norm_num

open Collatz.Wave1.AdversarialBarriers Filter

/-- An allowed modular unit with even offset traps every odd positive integer
on the odd branch of the ordinary map. -/
theorem two_odd_growth (n : ℕ) (hn : n%2 = 1) (k : ℕ) :
    ((plusControl 3 2)^[k] n)%2 = 1 ∧ n+k ≤ (plusControl 3 2)^[k] n := by
  induction k with
  | zero => exact ⟨hn, by simp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [plusControl, ih.1, one_ne_zero, ite_false]
    omega

/-- The exceptional set for the divergent threshold floor(n/2) is precisely
the odd residue class, so its logarithmic density exists and equals one half. -/
theorem two_offset_log_density :
    Tendsto (fun n : ℕ => n/2) atTop atTop ∧
    HasLogDensity {n : ℕ | ∀ k : ℕ, n/2 < (plusControl 3 2)^[k] n} (1/2) := by
  refine ⟨Nat.tendsto_div_const_atTop (by decide), ?_⟩
  have eqs : {n : ℕ | ∀ k : ℕ, n/2 < (plusControl 3 2)^[k] n} =
      {n : ℕ | n ≡ 1 [MOD 2]} := by
    ext n
    change (∀ k : ℕ, n/2 < (plusControl 3 2)^[k] n) ↔ n%2 = 1
    constructor
    · intro h
      by_contra! hn
      have he : n%2 = 0 := by omega
      have h₁ := h 1
      simp [plusControl, he] at h₁
    · intro hn k
      have h := (two_odd_growth n hn k).2
      omega
  rw [eqs]
  exact (hasNaturalDensity_arithProg 2 1 (by decide)).hasLogDensity


private theorem strip_even (s r x : ℕ) :
    shortIter (s+r) (2^s*x) = shortIter r x := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.succ_add, shortIter]
    simpa [shortStep, pow_succ', Nat.mul_assoc] using ih

/-- The even prefix followed by the prescribed odd run reaches this endpoint. -/
theorem insertion_orbit (s r q : ℕ) (hq : 0 < q) :
    shortIter (s+r) (2^s*(2^r*q-1)) = 3^r*q-1 := by
  rw [strip_even, allOdd_formula r r q hq (by omega)]
  simp

private theorem insertion_parameters (s : ℕ) (hs : 2 ≤ s) :
    ∃ r : ℕ, 3^r < (2^s*2^r)*2^s ∧ (2^s*2^r)*(2^s+1) < 2*3^r := by
  let B : ℕ := 2^s
  have hBn : 4 ≤ B := Nat.pow_le_pow_right (by decide : 0<2) hs
  have hB : (4:ℝ) ≤ B := by exact_mod_cast hBn
  obtain ⟨r,hl,hu⟩ := exists_nat_pow_near
    (show (1:ℝ) ≤ (B:ℝ)^2-1 by nlinarith) (by norm_num : (1:ℝ)<3/2)
  let v : ℝ := (3/2:ℝ)^r
  have low : (B:ℝ)^2+B < 2*v := by
    rw [pow_succ (3/2:ℝ) r] at hu
    dsimp [v]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ (B:ℝ)-4 by linarith)
      (show (0:ℝ) ≤ (B:ℝ)+1 by positivity)]
  have high : v < (B:ℝ)^2 := by dsimp [v]; linarith
  have eqv : (2:ℝ)^r*v = (3:ℝ)^r := by
    dsimp [v]
    rw [← mul_pow]
    norm_num
  refine ⟨r, ?_, ?_⟩
  · change 3^r < (B*2^r)*B
    have h := mul_lt_mul_of_pos_left high (show (0:ℝ)<2^r by positivity)
    rw [eqv] at h
    exact_mod_cast (show (3:ℝ)^r < ((B:ℝ)*2^r)*B by linarith only [h])
  · change (B*2^r)*(B+1) < 2*3^r
    have h := mul_lt_mul_of_pos_left low (show (0:ℝ)<2^r by positivity)
    rw [mul_left_comm ((2:ℝ)^r) 2, eqv] at h
    exact_mod_cast (show ((B:ℝ)*2^r)*(B+1) < 2*3^r by linarith only [h])


/-- Every length s ≥ 2 occurs as an insertion of zeros immediately after the
leading one on a positive orbit. The unchanged L low bits can be arbitrarily long. -/
theorem unbounded_zero_insertions (s M : ℕ) (hs : 2 ≤ s) :
    ∃ r L u : ℕ, M ≤ L ∧ u < 2^L ∧
      shortIter (s+r) (2^L+u) = 2^(s+L)+u := by
  obtain ⟨r, upper, lower⟩ := insertion_parameters s hs
  let B := 2^s
  let A := B * 2^r
  let P := 3^r
  let D := P-A
  let K := A*(B-1)
  change P < A*B at upper
  change A*(B+1) < 2*P at lower
  have hB : 4 ≤ B := Nat.pow_le_pow_right (by decide : 0<2) hs
  have hA : 0 < A := by dsimp [A,B]; positivity
  have hAB : A ≤ A*B := Nat.le_mul_of_pos_right A (by omega)
  have hD : A < P := by rw [Nat.mul_add_one] at lower; omega
  have hPD : D+A = P := Nat.sub_add_cancel hD.le
  have hKB : K+A=A*B := by
    dsimp [K]
    rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
  have hDK : D < K := by omega
  have hKD : K < 2*D := by rw [Nat.mul_add_one] at lower; omega
  have hodd : P%2=1 := Nat.odd_iff.mp ((show Odd (3:ℕ) from ⟨1,rfl⟩).pow)
  have hEven : A%2=0 := by
    have hb : 2 ∣ B := dvd_pow_self 2 (by omega)
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hb _)
  have cop : Nat.Coprime 2 D := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  let t := K+D*B+M+1
  let L := D.totient*t
  let U := 2^L
  have hL : t ≤ L := Nat.le_mul_of_pos_left t (Nat.totient_pos.mpr (by omega))
  have hU : L < U := Nat.lt_two_pow_self
  have hm : 2^L ≡ 1 [MOD D] := by
    simpa [L, pow_mul] using (Nat.ModEq.pow_totient cop).pow t
  have div : D ∣ U-1 := (Nat.modEq_iff_dvd' (show 1 ≤ U by omega)).mp hm.symm
  obtain ⟨b,hb⟩ := div
  have hb' : D*b + 1 = U := by omega
  let q := (B-1)*b
  have hq : 0 < q := by
    have bp : 0 < b := by
      by_contra! hz
      rw [Nat.le_zero.mp hz, Nat.mul_zero] at hb'
      dsimp [t] at hL
      omega
    exact Nat.mul_pos (by omega) bp
  let x := B*(2^r*q-1)
  have hq' : D*q = (B-1)*(U-1) := by dsimp [q]; rw [hb]; ring
  have hx : x+B = A*q := by
    have hp : 0 < 2^r*q := by positivity
    dsimp [x,A]
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hp, Nat.mul_assoc]
  have balance : D*x + K + D*B = K*U := by
    have h1 := congrArg (D*·) hx
    have h2 : A*(D*q) = K*(U-1) := by rw [hq']; dsimp [K]; ring
    have h3 : U-1+1=U := by omega
    have h4 := congrArg (K*·) h3
    change D*(x+B) = D*(A*q) at h1
    change K*((U-1)+1) = K*U at h4
    nlinarith only [h1,h2,h4]
  have xmin : U ≤ x := by
    apply Nat.le_of_mul_le_mul_left (c := D) _ (by omega)
    have hmul := Nat.mul_le_mul_right U (show D+1 ≤ K by omega)
    dsimp [t] at hL
    rw [Nat.add_mul, one_mul] at hmul
    omega
  have xmax : x < U+U := by
    apply Nat.lt_of_mul_lt_mul_left (a := D)
    have hmul := Nat.mul_le_mul_right U hKD.le
    rw [Nat.mul_add]
    nlinarith only [balance,hmul,hDK]
  refine ⟨r,L,x-U,by dsimp [t] at hL; omega, by omega, ?_⟩
  change shortIter (s+r) (U+(x-U)) = 2^(s+L)+(x-U)
  rw [Nat.add_sub_of_le xmin, insertion_orbit s r q hq, pow_add]
  change P*q-1 = B*U+(x-U)
  have hqe : P*q = D*q + A*q := by rw [← hPD, Nat.add_mul]
  have hsum : (B-1)*(U-1)+ (B-1) + U = B*U := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega), ← Nat.succ_mul,
      show (B-1).succ = B by omega]
  omega

/-- The two-zero example is an eight-shortcut positive orbit. -/
theorem insertion_example :
    shortIter 8 1916901405308608627964 = 5458676267460842538236 := by decide +kernel


/-- A repeated affine half-lap fixes its intermediate endpoint. The resulting
integer synchronized displacement can vanish for a rational cycle. -/
theorem half_lap_displacement (r c x v u : ℚ) (hr : 0 < r)
    (forward : v = r*x+c) (back : x = r*v+c) (cut : 4*u = 3*x+1) :
    v = x ∧ 3*v+1-4*u = 0 := by
  have h : (1+r)*(v-x) = 0 := by linarith only [forward,back]
  have eq : v = x := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by positivity))
  exact ⟨eq, by linarith⟩

/-- A full-lap affine map reducing to a nonzero translation modulo five
has no integer fixed point, also when its denominator is cleared. -/
theorem mod_five_translation_obstruction (a b c : ℤ)
    (ha : (a : ZMod 5) = (c : ZMod 5)) (hb : (b : ZMod 5) ≠ 0) :
    ¬ ∃ x : ℤ, c*x = a*x+b := by
  rintro ⟨x,h⟩
  have h₅ := congrArg (fun z : ℤ => (z : ZMod 5)) h
  push_cast at h₅
  rw [ha] at h₅
  exact hb (by linear_combination -h₅)

open Collatz.Wave3.RedTeam.Basins
open Finset

/-- Deterministic thinning of the ordinary signed integer map by its low bits. -/
def signedParent (n : ℕ) : ℕ :=
  if n % 4 = 0 then n / 4 else if n % 2 = 0 then (3 * (n / 2) - 1) / 2 else (3 * n - 1) / 2

/-- A vertex never revisited at a strictly positive time. -/
def signedAcyclic (a : ℕ) : Prop := ∀ k : ℕ, (signedParent^[k + 1]) a ≠ a

private theorem signedAcyclic_child {a b : ℕ} (ha : signedAcyclic a) (hp : signedParent b = a) :
    signedAcyclic b := by
  intro k hk
  apply ha k
  rw [← hp, ← Function.iterate_succ_apply, Function.iterate_succ_apply' signedParent (k + 1), hk]

/-- Finite backward tree, truncated by the absolute height of the starting integer. -/
noncomputable def signedTree (a : ℕ) (X : ℝ) : Finset ℕ := by
  classical
  exact (Ioc 0 ⌊X⌋₊).filter (fun n ↦ ∃ k : ℕ, (signedParent^[k]) n = a)

private theorem mem_signedTree {a n : ℕ} {X : ℝ} :
    n ∈ signedTree a X ↔ (0 < n ∧ n ≤ ⌊X⌋₊) ∧ ∃ k : ℕ, (signedParent^[k]) n = a := by
  classical simp [signedTree]

private theorem signedTree_self {a : ℕ} {X : ℝ} (ha : 0 < a) (hx : (a : ℝ) ≤ X) :
    a ∈ signedTree a X :=
  mem_signedTree.2 ⟨⟨ha, Nat.le_floor hx⟩, 0, rfl⟩

private theorem signedTree_mono_child {a b : ℕ} {X Y : ℝ} (hp : signedParent b = a) (hXY : X ≤ Y) :
    signedTree b X ⊆ signedTree a Y := by
  intro n hn
  obtain ⟨⟨hn₀, hnX⟩, k, hk⟩ := mem_signedTree.1 hn
  exact mem_signedTree.2 ⟨⟨hn₀, hnX.trans (Nat.floor_mono hXY)⟩, k + 1, by
    rw [Function.iterate_succ_apply', hk, hp]⟩

private theorem signedTime_unique {a n i j : ℕ} (ha : signedAcyclic a)
    (hi : (signedParent^[i]) n = a) (hj : (signedParent^[j]) n = a) : i = j := by
  have noLater {k l : ℕ} (hkl : k < l) (hk : (signedParent^[k]) n = a)
      (hl : (signedParent^[l]) n = a) : False := by
    apply ha (l - k - 1)
    rw [← hk, ← Function.iterate_add_apply, show l - k - 1 + 1 + k = l by omega, hl, hk]
  rcases lt_trichotomy i j with h | h | h
  · exact (noLater h hi hj).elim
  · exact h
  · exact (noLater h hj hi).elim

private theorem signedTree_disjoint {a b c : ℕ} {X Y : ℝ} (ha : signedAcyclic a)
    (hb : signedParent b = a) (hc : signedParent c = a) (hne : b ≠ c) :
    Disjoint (signedTree b X) (signedTree c Y) := by
  refine Finset.disjoint_left.2 fun _ hn hm ↦ ?_
  obtain ⟨_, k, hk⟩ := mem_signedTree.1 hn
  obtain ⟨_, j, hj⟩ := mem_signedTree.1 hm
  have heq := signedTime_unique ha
    ((Function.iterate_succ_apply' signedParent k _).trans ((congrArg signedParent hk).trans hb))
    ((Function.iterate_succ_apply' signedParent j _).trans ((congrArg signedParent hj).trans hc))
  exact hne (hk.symm.trans ((Nat.succ.inj heq) ▸ hj))

private noncomputable abbrev gridQ : ℝ := 6557 / 6250
private noncomputable abbrev gridP : ℝ := 2051 / 2000

def signedWeight (a : ℕ) : ℕ :=
  match a % 27 with
  | 25 => 2462 | 22 => 1023 | 19 => 1450 | 16 => 2078 | 13 => 1182
  | 10 => 2565 | 7 => 2130 | 4 => 1000 | 1 => 1872 | _ => 1

def signedSide (a : ℕ) : ℕ :=
  if a%9 = 7 then 2*((2*a+1)/3) else (2*a+1)/3

def signedDelay (a : ℕ) : ℕ := if a%9 = 7 then 6 else 1

/-- The existing modulo-27 weights support the larger growth factor. Division
by three in the second branch requires checking all lifts modulo 81. -/
theorem signed_weight_certificate {a : ℕ} (ha : a%3 = 1) :
    (signedWeight a : ℝ) ≤ signedWeight (4*a)/gridP^29 +
      (if a%9 = 4 then 0 else (signedWeight (signedSide a) : ℝ)/gridP^(signedDelay a)) := by
  have tab : ∀ z : Fin 81, z.val%3 = 1 →
      (signedWeight z : ℚ) ≤ signedWeight (4*z.val)/(2051/2000 : ℚ)^29 +
        (if z.val%9 = 4 then 0 else (signedWeight (signedSide z) : ℚ)/(2051/2000 : ℚ)^(signedDelay z)) := by
    decide +kernel
  let z : Fin 81 := ⟨a%81, Nat.mod_lt _ (by decide)⟩
  have h9 : z.val%9 = a%9 := by dsimp [z]; omega
  have wm {u v : ℕ} (h : u%27 = v%27) : signedWeight u = signedWeight v := by unfold signedWeight; rw [h]
  have hs : signedWeight (signedSide z) = signedWeight (signedSide a) := by
    apply wm
    simp only [signedSide, h9]; dsimp [z]; split <;> omega
  have ht := tab z (by dsimp [z]; omega)
  rw [wm (u := z.val) (v := a) (by dsimp [z]; omega),
    wm (u := 4*z.val) (v := 4*a) (by dsimp [z]; omega), hs,
    show signedDelay z = signedDelay a by simp only [signedDelay, h9], h9] at ht
  by_cases h : a%9 = 4 <;> simp only [h, ite_true, ite_false] at ht ⊢ <;> rify at ht <;> exact ht


def height (a : ℕ) : ℝ := (a:ℝ)+2

theorem signed_height_bounds (a : ℕ) :
    height (4*a) ≤ height a*gridQ^29 ∧
    height (signedSide a) ≤ height a*gridQ^(signedDelay a) := by
  constructor
  · unfold height
    push_cast
    nlinarith [mul_nonneg (show (0:ℝ) ≤ a+2 by positivity)
      (show 0 ≤ gridQ^29-4 by norm_num [gridQ])]
  · by_cases h : a%9=7
    · simp only [signedSide, signedDelay, h, ite_true]
      have hnat : 3*(2*((2*a+1)/3)+2) ≤ 4*(a+2) := by omega
      have hcast : (3:ℝ)*(((2*((2*a+1)/3):ℕ):ℝ)+2) ≤ 4*((a:ℝ)+2) := by exact_mod_cast hnat
      unfold height
      nlinarith [mul_nonneg (show (0:ℝ) ≤ a+2 by positivity)
        (show 0 ≤ 3*gridQ^6-4 by norm_num [gridQ])]
    · simp only [signedSide, signedDelay, h, ite_false, pow_one]
      have hnat : (2*a+1)/3 ≤ a := by omega
      have hcast : (((2*a+1)/3 : ℕ):ℝ) ≤ a := by exact_mod_cast hnat
      unfold height
      nlinarith [show 0 ≤ (a:ℝ) by positivity]

private theorem child_grid {a b d n : ℕ} (hd : d ≤ n) (hb : height b ≤ height a*gridQ^d) :
    height b*gridQ^(n-d) ≤ height a*gridQ^n := by
  calc
    _ ≤ (height a*gridQ^d)*gridQ^(n-d) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hd]
/-- Growth on the geometric grid for genuine positive signed integer predecessors. -/
theorem signed_kl_grid (n a : ℕ) (ha : a%3 = 1) (hf : signedAcyclic a) :
    (signedWeight a : ℝ)*gridP^n ≤ 10000*((signedTree a (height a*gridQ^n)).card : ℝ) := by
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases hn : n ≤ 29
    · have hw : signedWeight a ≤ 3000 := by unfold signedWeight; split <;> decide
      have hpow := pow_le_pow_right₀ (by norm_num [gridP] : (1 : ℝ) ≤ gridP) hn
      have hval : gridP^29 ≤ 3 := by norm_num [gridP]
      have hself := signedTree_self (a := a) (X := height a*gridQ^n) (by omega)
        ((show (a:ℝ) ≤ height a by unfold height; linarith).trans
          (le_mul_of_one_le_right (by unfold height; positivity)
            (one_le_pow₀ (by norm_num [gridQ]) (n := n))))
      have hcard : 1 ≤ ((signedTree a (height a*gridQ^n)).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨a,hself⟩
      have bound := mul_le_mul (show (signedWeight a : ℝ) ≤ 3000 by exact_mod_cast hw)
        (hpow.trans hval) (by positivity) (by norm_num)
      linarith
    · have shift (d : ℕ) (hd : d ≤ n) (w : ℝ) : w/gridP^d*gridP^n = w*gridP^(n-d) := by
        have hpow : gridP^n = gridP^d*gridP^(n-d) := by rw [← pow_add, Nat.add_sub_of_le hd]
        rw [hpow]; field_simp
      have hw := mul_le_mul_of_nonneg_right (signed_weight_certificate ha) (by positivity : 0 ≤ gridP^n)
      rw [add_mul, shift 29 (by omega)] at hw
      have hparent : signedParent (4*a) = a := by simp [signedParent]
      have hb := ih (n-29) (by omega) (4*a) (by omega) (signedAcyclic_child hf hparent)
      have hmain := signedTree_mono_child hparent (child_grid (by omega : 29 ≤ n)
        (signed_height_bounds a).1)
      by_cases h : a%9 = 4
      · simp only [h, ite_true, zero_mul, add_zero] at hw
        exact (hw.trans hb).trans (by exact_mod_cast Nat.mul_le_mul_left 10000 (Finset.card_le_card hmain))
      · have hs : (signedSide a)%3 = 1 ∧ signedParent (signedSide a) = a ∧ 4*a ≠ signedSide a := by
          unfold signedSide signedParent; split <;> split_ifs <;> omega
        have hd : 0 < signedDelay a ∧ signedDelay a ≤ 6 := by unfold signedDelay; split <;> decide
        have hside := signedTree_mono_child hs.2.1
          (child_grid (by omega : signedDelay a ≤ n) (signed_height_bounds a).2)
        have hcount := Finset.card_le_card (Finset.union_subset hmain hside)
        rw [Finset.card_union_of_disjoint (signedTree_disjoint hf hparent hs.2.1 hs.2.2)] at hcount
        have hsub := ih (n-signedDelay a) (by omega) (signedSide a) hs.1 (signedAcyclic_child hf hs.2.1)
        simp only [h, ite_false, shift (signedDelay a) (by omega)] at hw
        apply (hw.trans (add_le_add hb hsub)).trans
        rw [← mul_add]
        exact_mod_cast Nat.mul_le_mul_left 10000 hcount



private theorem signedParent_reachable (n : ℕ) : ∃ k : ℕ, minusControl^[k] n = signedParent n := by
  by_cases h₄ : n%4 = 0
  · refine ⟨2, ?_⟩
    have h₂ : n%2 = 0 := by omega
    have hh : n/2%2 = 0 := by omega
    simp [minusControl, signedParent, h₄, h₂, hh, Nat.div_div_eq_div_mul, Function.iterate_succ_apply]
  · by_cases h₂ : n%2 = 0
    · refine ⟨3, ?_⟩
      have hh : n/2%2 ≠ 0 := by omega
      have he : (3*(n/2)-1)%2 = 0 := by omega
      simp [minusControl, signedParent, h₄, h₂, hh, he, Function.iterate_succ_apply]
    · refine ⟨2, ?_⟩
      have he : (3*n-1)%2 = 0 := by omega
      simp [minusControl, signedParent, h₄, h₂, he, Function.iterate_succ_apply]

private theorem signedIter_reachable (k n : ℕ) : ∃ j : ℕ, minusControl^[j] n = signedParent^[k] n := by
  induction k generalizing n with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := signedParent_reachable n
    obtain ⟨j,hj⟩ := ih (signedParent n)
    exact ⟨j+t,by rw [Function.iterate_add_apply, ht, hj, Function.iterate_succ_apply]⟩

private theorem signedTree_le_basin {a z X : ℕ} {b : ℝ}
    (reach : ∃ j : ℕ, minusControl^[j] a = z) (hb : b ≤ (X:ℝ)) :
    (signedTree a b).card ≤ countingFn (basin minusControl z) X := by
  classical
  apply Finset.card_le_card
  intro x hx
  obtain ⟨⟨hpos,hx⟩, k, hk⟩ := mem_signedTree.mp hx
  obtain ⟨l,hl⟩ := signedIter_reachable k x
  obtain ⟨j,hj⟩ := reach
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Ioc.mpr ⟨hpos, hx.trans ?_⟩, hpos, j+l, ?_⟩
  · simpa using Nat.floor_mono hb
  · rw [Function.iterate_add_apply, hl, hk, hj]

private theorem acyclic_of_bank (a : ℕ) (S : Finset ℕ) (entry : signedParent a ∈ S)
    (closed : ∀ x ∈ S, signedParent x ∈ S) (outside : a ∉ S) : signedAcyclic a := by
  have h (k : ℕ) : signedParent^[k+1] a ∈ S := by
    induction k with
    | zero => exact entry
    | succ k ih => rw [Function.iterate_succ_apply']; exact closed _ ih
  intro k he
  exact outside (he ▸ h k)

private theorem signed_anchors (z : ℕ) (hz : z=1 ∨ z=5 ∨ z=17) :
    ∃ a : ℕ, a ≤ 46 ∧ a%3=1 ∧ signedAcyclic a ∧ 1000 ≤ signedWeight a ∧
      ∃ j : ℕ, minusControl^[j] a = z := by
  rcases hz with rfl | rfl | rfl
  · exact ⟨4, by decide, by decide, acyclic_of_bank 4 {1} (by decide) (by decide) (by decide),
      by decide, 2, by decide⟩
  · exact ⟨40, by decide, by decide, acyclic_of_bank 40 {7,10} (by decide) (by decide) (by decide),
      by decide, 3, by decide⟩
  · exact ⟨46, by decide, by decide, acyclic_of_bank 46 {34,25,37,55,82,61,91,136}
      (by decide) (by decide) (by decide), by decide, 4, by decide⟩

def signedKLExponent : ℝ := Real.logb (6557/6250) (2051/2000)

/-- All three signed basins attain the same certified exponent as the positive
root in Wave 6B, at every cutoff at least 48. -/
theorem signed_three_basin_power (z X : ℕ) (hz : z=1 ∨ z=5 ∨ z=17) (hX : 48 ≤ X) :
    (1/100:ℝ)*(X:ℝ)^signedKLExponent ≤ countingFn (basin minusControl z) X := by
  obtain ⟨a,ha,hr,hfree,hw,reach⟩ := signed_anchors z hz
  have hq : 1 < gridQ := by norm_num [gridQ]
  have hp : 1 < gridP := by norm_num [gridP]
  have hγ : 0 ≤ signedKLExponent := (Real.logb_pos hq hp).le
  have hqp : gridQ^signedKLExponent = gridP :=
    Real.rpow_logb (by norm_num [gridQ]) hq.ne' (by norm_num [gridP])
  have ha0 : 0 < height a := by unfold height; positivity
  have haX : height a ≤ X := by
    unfold height
    exact_mod_cast (show a+2 ≤ X by omega)
  obtain ⟨n,hlo,hhi⟩ := exists_nat_pow_near ((one_le_div ha0).mpr haX) hq
  have hl : height a*gridQ^n ≤ (X:ℝ) := by
    simpa [mul_comm] using (le_div_iff₀ ha0).mp hlo
  have hh : (X:ℝ) ≤ (50*gridQ)*gridQ^n := by
    rw [pow_succ] at hhi
    have b := ((div_lt_iff₀ ha0).mp hhi).le
    have hab : height a ≤ 50 := by unfold height; exact_mod_cast (show a+2 ≤ 50 by omega)
    calc
      (X:ℝ) ≤ gridQ^n*gridQ*height a := b
      _ ≤ gridQ^n*gridQ*50 := mul_le_mul_of_nonneg_left hab (by positivity)
      _ = _ := by ring
  have scale : (1/100:ℝ)*(50*gridQ)^signedKLExponent ≤ 1/10 := by
    calc
      _ ≤ (1/100:ℝ)*(gridQ^(84:ℕ))^signedKLExponent := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Real.rpow_le_rpow (by positivity) (by norm_num [gridQ]) hγ
      _ = (1/100:ℝ)*gridP^84 := by rw [← Real.rpow_pow_comm (by positivity), hqp]
      _ ≤ 1/10 := by norm_num [gridP]
  have tree := signed_kl_grid n a hr hfree
  have lb := mul_le_mul_of_nonneg_right (show (1000:ℝ) ≤ signedWeight a by exact_mod_cast hw)
    (show (0:ℝ) ≤ gridP^n by positivity)
  calc
    _ ≤ (1/100:ℝ)*((50*gridQ)*gridQ^n)^signedKLExponent :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hh hγ) (by norm_num)
    _ = ((1/100:ℝ)*(50*gridQ)^signedKLExponent)*gridP^n := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_pow_comm (by positivity), hqp]
      ring
    _ ≤ (1/10:ℝ)*gridP^n := mul_le_mul_of_nonneg_right scale (by positivity)
    _ ≤ ((signedTree a (height a*gridQ^n)).card : ℝ) := by linarith
    _ ≤ _ := by exact_mod_cast signedTree_le_basin reach hl

end

#print axioms offset_mass
#print axioms invariant_offset_iff
#print axioms no_invariant_hitting_transfer
#print axioms no_invariant_density_transfer
#print axioms offset_eq_transport
#print axioms atom_sum_transport
#print axioms tv_transport
#print axioms shift_transport
#print axioms shifted_tv_transport
#print axioms reflected_shifted_tv
#print axioms collision_transport
#print axioms shannon_transport
#print axioms hartley_transport
#print axioms minEntropy_transport
#print axioms renyi_transport
#print axioms conditioned_transport
#print axioms convolution_transport
#print axioms subgroup_offset
#print axioms uniform_transport
#print axioms convolution_coset_transport
#print axioms fineTV_transport
#print axioms fineOsc_offset
#print axioms fiberTV_offset
#print axioms exceptional_fiber_mass
#print axioms prop114_bound_iff

#print axioms waitEnd_scale
#print axioms markedLaw_transport
#print axioms markedLaw_univ
#print axioms lag_one_mod_nine
#print axioms two_odd_growth
#print axioms two_offset_log_density
#print axioms insertion_orbit
#print axioms unbounded_zero_insertions
#print axioms insertion_example
#print axioms half_lap_displacement
#print axioms mod_five_translation_obstruction
#print axioms signed_weight_certificate
#print axioms signed_height_bounds
#print axioms signed_kl_grid
#print axioms signed_three_basin_power

end Collatz.Wave6.RedTeam
