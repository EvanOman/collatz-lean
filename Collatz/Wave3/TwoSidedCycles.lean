import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import Collatz.Theory.ValuationsAndOrders
import Collatz.Theory.SyracuseAndCircuits
import Collatz.Theory.ContinuedFractionsAndWords
import Collatz.Wave2.CycleRigidity

/-! Two-sided Syracuse windows, height-bounded rises, and closed circuit estimates. -/

namespace Collatz.Wave3.TwoSidedCycles

open Collatz.Theory

/-! ## Exact residues at the cut of an open Syracuse trajectory -/

open Fin.CommRing in
/-- Future residue using the odd endpoint, which supplies one extra dyadic bit.
The subtraction takes place in the residue ring. -/
def futureResidue (f : List ℕ) : ℕ :=
  let m := 2 ^ (f.sum + 1)
  let u : Fin m := (bezoutCoeffs (3 ^ f.length) m).1
  (u * ((↑(2 ^ f.sum : ℕ) : Fin m) - ↑(syrOffset f))).val

open Fin.CommRing in
/-- The inverse formula still holds after clearing the odd denominator of a rational trajectory.
The equality of parities is all that is used about the endpoint and the denominator. -/
theorem scaled_future_residue (f : List ℕ) {x y d : ℕ} (hy : y % 2 = d % 2)
    (hf : 2 ^ f.sum * y = 3 ^ f.length * x + d * syrOffset f) :
    x ≡ d * futureResidue f [MOD 2 ^ (f.sum + 1)] := by
  let m := 2 ^ (f.sum + 1)
  let u : Fin m := (bezoutCoeffs (3 ^ f.length) m).1
  have hc : ((3 ^ f.length * x + d * syrOffset f : ℕ) : Fin m) = ↑(d * 2 ^ f.sum : ℕ) := by
    apply Fin.ext
    simp only [Fin.val_natCast, ← hf, m, pow_succ, Nat.mul_comm d (2 ^ f.sum),
      Nat.mul_mod_mul_left, hy]
  have he : (↑(3 ^ f.length : ℕ) : Fin m) * x = d * (↑(2 ^ f.sum : ℕ) - ↑(syrOffset f)) := by
    rw [mul_sub]
    exact eq_sub_iff_add_eq.mpr (by simpa only [Nat.cast_add, Nat.cast_mul] using hc)
  have hu : (↑(3 ^ f.length : ℕ) : Fin m) * u = 1 :=
    bezout_inverse (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2))
  change x % m = (d * futureResidue f) % m
  rw [← Fin.val_natCast x m, ← Fin.val_natCast (d * futureResidue f) m, Nat.cast_mul]
  apply congrArg Fin.val
  simp only [futureResidue, Fin.cast_val_eq_self]
  change (↑x : Fin m) = d * (u * (↑(2 ^ f.sum : ℕ) - ↑(syrOffset f)))
  calc
    _ = ((↑(3 ^ f.length : ℕ) : Fin m) * u) * x := by rw [hu, one_mul]
    _ = u * ((↑(3 ^ f.length : ℕ) : Fin m) * x) := by ac_rfl
    _ = _ := by rw [he]; ac_rfl

/-- Exact forward congruence, including an empty future. -/
theorem futureResidue_spec (t x : ℕ) (hx : x % 2 = 1) :
    x % 2 ^ ((syrPath t x).sum + 1) = futureResidue (syrPath t x) := by
  have h := scaled_future_residue (syrPath t x) (d := 1) (syrIter_odd t x hx)
    (by simpa only [syrPath_length, one_mul] using syrAffine t x)
  exact (show x % _ = (futureResidue (syrPath t x)) % _ by simpa only [Nat.ModEq, one_mul] using h).trans
    (Nat.mod_eq_of_lt (Fin.isLt _))

/-- Past offset divided by its dyadic denominator in the ternary residue ring. -/
def pastResidue (p : List ℕ) : ℕ := syrInvTwo p.length ^ p.sum * syrOffset p

theorem scaled_past_residue (p : List ℕ) {a x d : ℕ}
    (hp : 2 ^ p.sum * x = 3 ^ p.length * a + d * syrOffset p) :
    x ≡ d * pastResidue p [MOD 3 ^ p.length] := by
  let u := syrInvTwo p.length
  have hu : u ^ p.sum * 2 ^ p.sum ≡ 1 [MOD 3 ^ p.length] := by
    simpa only [mul_pow, one_pow] using
      (Nat.ModEq.pow p.sum (show u * 2 ≡ 1 [MOD 3 ^ p.length] from syrInvTwo_spec _))
  calc
    x ≡ (u ^ p.sum * 2 ^ p.sum) * x [MOD 3 ^ p.length] := by simpa only [one_mul] using (hu.mul_right x).symm
    _ = u ^ p.sum * (3 ^ p.length * a + d * syrOffset p) := by rw [mul_assoc, hp]
    _ ≡ u ^ p.sum * (d * syrOffset p) [MOD 3 ^ p.length] := Nat.ModEq.mul_left _ Nat.ModEq.modulus_mul_add
    _ = _ := by unfold pastResidue; ac_rfl

/-- On every actual past word the Bézout-free inverse-power expression agrees with
the canonical Syracuse suffix sum in the repository's residue theorem. -/
theorem pastResidue_spec (h a : ℕ) :
    syrIter h a ≡ pastResidue (syrPath h a) [MOD 3 ^ h] ∧
    pastResidue (syrPath h a) ≡ syrResidueSum (syrInvTwo h) (syrPath h a) [MOD 3 ^ h] := by
  have hp := scaled_past_residue (syrPath h a) (d := 1)
    (by simpa only [syrPath_length, one_mul] using syrAffine h a)
  simp only [syrPath_length, one_mul] at hp
  exact ⟨hp, hp.symm.trans (syrResidue (Nat.le_refl h) a)⟩

/-- Product modulus and canonical residue, expressed solely in terms of the two words. -/
def phaseModulus (p f : List ℕ) : ℕ := 2 ^ (f.sum + 1) * 3 ^ p.length

def phaseResidue (p f : List ℕ) : ℕ :=
  crtTwoThree (f.sum + 1) p.length (futureResidue f) (pastResidue p)

/-- An arbitrary odd open path realizes the CRT residue at its marked phase.
The past and future can have independently chosen lengths. -/
theorem twoSided_crt_residue (h t a : ℕ) (ha : a % 2 = 1) :
    let x := syrIter h a
    let p := syrPath h a
    let f := syrPath t x
    x % phaseModulus p f = phaseResidue p f := by
  dsimp only
  let x := syrIter h a
  let p := syrPath h a
  let f := syrPath t x
  have htwo := futureResidue_spec t x (syrIter_odd _ _ ha)
  have hthree := (pastResidue_spec h a).1
  apply crtTwoThree_unique (Nat.mod_lt _ (by positivity))
  · rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _), htwo]
    exact (Nat.mod_eq_of_lt (show futureResidue f < 2 ^ (f.sum + 1) from Fin.isLt _)).symm
  · rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _), syrPath_length]
    exact hthree

/-- Least congruent lift at or above the left endpoint of an integer interval.
Signed subtraction makes this formula valid even when the residue is below the endpoint. -/
def firstLift (L r M : ℤ) : ℤ := L + (r - L) % M

theorem firstLift_le_of_mem {L U r x M : ℤ} (hM : 0 < M) (hx : x ≡ r [ZMOD M])
    (hL : L ≤ x) (hU : x ≤ U) : firstLift L r M ≤ U := by
  have hm : (r - L) % M = (x - L) % M := (hx.sub_right L).symm
  have hq := Int.ediv_nonneg (sub_nonneg.mpr hL) hM.le
  have hd := Int.emod_add_mul_ediv (x - L) M
  unfold firstLift
  rw [hm]
  linarith [mul_nonneg hM.le hq]

/-- The interval test exactly decides whether this residue class is inhabited in the band. -/
theorem firstLift_iff {L U r M : ℤ} (hM : 0 < M) :
    firstLift L r M ≤ U ↔ ∃ z : ℤ, L ≤ z ∧ z ≤ U ∧ z ≡ r [ZMOD M] := by
  constructor
  · intro h
    refine ⟨firstLift L r M, ?_, h, ?_⟩
    · exact le_add_of_nonneg_right (Int.emod_nonneg _ hM.ne')
    · have hc := (Int.mod_modEq (r - L) M).add_left L
      simpa only [firstLift, add_sub_cancel] using hc
  · rintro ⟨z, hzL, hzU, hz⟩
    exact firstLift_le_of_mem hM hz hzL hzU

theorem twoSided_crt_interval_necessity (h t a : ℕ) (ha : a % 2 = 1) (L U : ℤ)
    (hL : L ≤ (syrIter h a : ℤ)) (hU : (syrIter h a : ℤ) ≤ U) :
    let p := syrPath h a
    let f := syrPath t (syrIter h a)
    firstLift L (phaseResidue p f) (phaseModulus p f) ≤ U := by
  dsimp only
  apply firstLift_le_of_mem (x := (syrIter h a : ℤ)) (by unfold phaseModulus; positivity) _ hL hU
  apply Int.natCast_modEq_iff.2
  rw [Nat.ModEq, twoSided_crt_residue h t a ha]
  exact (Nat.mod_eq_of_lt (crtTwoThree_spec _ _ _ _).1).symm

/-- A full set of consecutive representatives passes every single-residue test. -/
theorem firstLift_le_of_width {L U r M : ℤ} (hM : 0 < M) (hW : M ≤ U - L + 1) :
    firstLift L r M ≤ U := by
  have := Int.emod_lt_of_pos (r - L) hM
  unfold firstLift
  omega

/-- Works directly with a rational band [A/d, B/d], including its fractional extrema. -/
theorem rational_band_exclusion {P d A B M : ℤ} (hn : ¬ d ∣ P)
    (hl : A ≤ P) (hu : P ≤ B) (hM : B - A < M) :
    ¬ ∃ z : ℤ, A ≤ d*z ∧ d*z ≤ B ∧ d*z ≡ P [ZMOD M] := by
  rintro ⟨z, hzL, hzU, hcong⟩
  have he := Int.eq_zero_of_abs_lt_dvd (Int.modEq_iff_dvd.mp hcong)
    (show |P - d*z| < M from abs_lt.mpr ⟨by omega, by omega⟩)
  exact hn ⟨z, sub_eq_zero.mp he⟩

/-- For an already nonintegral rational phase, precision strictly greater than
its denominator times the interval width suffices to separate every integer lift. -/
theorem rational_interval_exclusion {P d L U M : ℤ} (hd : 0 < d) (hn : ¬ d ∣ P)
    (hl : d * L ≤ P) (hu : P ≤ d * U) (hM : d * (U - L) < M) :
    ¬ ∃ z : ℤ, L ≤ z ∧ z ≤ U ∧ d*z ≡ P [ZMOD M] := by
  rintro ⟨z, hzL, hzU, hcong⟩
  exact rational_band_exclusion hn hl hu (by rwa [← mul_sub]) ⟨z,
    mul_le_mul_of_nonneg_left hzL hd.le, mul_le_mul_of_nonneg_left hzU hd.le, hcong⟩

/-- A width-one band can pass at precision d−1 for a reduced rational of denominator d.
This is an arithmetic example with no periodicity assumption. -/
theorem rational_precision_witness (M z : ℕ) (hM : 0 < M) :
    let d := M + 1
    let P := d*z + M
    Nat.Coprime P d ∧ d*z < P ∧ P < d*(z+1) ∧ d*z ≡ P [MOD M] := by
  dsimp only
  refine ⟨?_, by omega, ?_, ?_⟩
  · simp [Nat.Coprime]
  · rw [Nat.mul_add_one]
    omega
  · exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).2 (by simp)

/-- The same cut identity for numerators with a common denominator. No inversion
of that denominator and no reducedness hypothesis are required. -/
theorem scaled_twoSided_crt (p f : List ℕ) {a x y d : ℕ} (hy : y % 2 = d % 2)
    (hp : 2 ^ p.sum * x = 3 ^ p.length * a + d * syrOffset p)
    (hf : 2 ^ f.sum * y = 3 ^ f.length * x + d * syrOffset f) :
    x ≡ d * phaseResidue p f [MOD phaseModulus p f] := by
  obtain ⟨_, hr, hs⟩ := crtTwoThree_spec (f.sum + 1) p.length (futureResidue f) (pastResidue p)
  apply (mod_mul_eq_iff (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)) _ _).2
  exact ⟨(scaled_future_residue f hy hf).trans (Nat.ModEq.mul_left d hr.symm),
    (scaled_past_residue p hp).trans (Nat.ModEq.mul_left d hs.symm)⟩

/-- Every rotation has the same envelope, which involves only length and total weight. -/
theorem syrOffset_lt_envelope (w : List ℕ) : syrOffset w < 2 ^ w.sum * 3 ^ w.length := by
  induction w with
  | nil => simp [syrOffset]
  | cons a w ih =>
    simp only [syrOffset, List.length_cons, List.sum_cons, pow_add, pow_succ]
    have hle : 3 ^ w.length ≤ 2 ^ a * (2 ^ w.sum * 3 ^ w.length) :=
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans
        (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
    calc
      3 ^ w.length + 2 ^ a * syrOffset w < 3 ^ w.length + 2 ^ a * (2 ^ w.sum * 3 ^ w.length) :=
        Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left ih (Nat.two_pow_pos _)) _
      _ ≤ 3 * (2 ^ a * (2 ^ w.sum * 3 ^ w.length)) := by omega
      _ = _ := by ac_rfl

private theorem fixed_word_parity {a : ℕ} (as : List ℕ) (ha : 0 < a) :
    let w := a :: as
    3 ^ w.length < 2 ^ w.sum → syrOffset w % 2 = (2 ^ w.sum - 3 ^ w.length) % 2 := by
  let w := a :: as
  let D := 2 ^ w.sum - 3 ^ w.length
  change 3 ^ w.length < 2 ^ w.sum → syrOffset w % 2 = D % 2
  intro hc
  have hD : 3 ^ w.length + D = 2 ^ w.sum := Nat.add_sub_of_le hc.le
  have hS : 0 < w.sum := by simp only [w, List.sum_cons]; omega
  have evenPow (n : ℕ) (hn : 0 < n) : 2 ^ n % 2 = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [pow_succ]
  have oddPow (n : ℕ) : 3 ^ n % 2 = 1 := by rw [Nat.pow_mod]; simp
  have e := congrArg (· % 2) hD
  rw [Nat.add_mod, oddPow, evenPow _ hS] at e
  simp only [w, syrOffset, Nat.add_mod, Nat.mul_mod, evenPow _ ha, oddPow, Nat.zero_mul,
    Nat.zero_mod, Nat.add_zero, Nat.mod_succ]
  omega

/-- One complete past and one complete future already decide the fixed-word
integrality test on the entire numerator envelope. Here D is the *unreduced*
determinant, not a supplied reduced denominator. -/
theorem fullWord_forces_integral {a : ℕ} (as : List ℕ) (ha : 0 < a) (z : ℕ) :
    let w := a :: as
    let D := 2 ^ w.sum - 3 ^ w.length
    3 ^ w.length < 2 ^ w.sum →
    D * z < phaseModulus w w →
    z ≡ phaseResidue w w [MOD phaseModulus w w] → D * z = syrOffset w := by
  dsimp only
  let w := a :: as
  let D := 2 ^ w.sum - 3 ^ w.length
  change 3 ^ w.length < 2 ^ w.sum → D * z < phaseModulus w w →
    z ≡ phaseResidue w w [MOD phaseModulus w w] → D * z = syrOffset w
  intro hc hz hmatch
  have hD : 3 ^ w.length + D = 2 ^ w.sum := Nat.add_sub_of_le hc.le
  have hpar := fixed_word_parity as ha hc
  have hfix : 2 ^ w.sum * syrOffset w = 3 ^ w.length * syrOffset w + D * syrOffset w := by
    rw [← Nat.add_mul, hD]
  have hnum := scaled_twoSided_crt w w hpar hfix hfix
  apply ((hmatch.mul_left D).trans hnum.symm).eq_of_lt_of_lt hz
  have he := syrOffset_lt_envelope w
  unfold phaseModulus
  rw [pow_succ]
  exact he.trans_le (Nat.mul_le_mul_right _ (by omega))

/-- In particular, a candidate below the largest phase of the rational word
is covered: an upper phase has numerator `syrOffset v` for a rotation `v`. -/
theorem fullWord_below_phase {a : ℕ} (as v : List ℕ) (ha : 0 < a) (z : ℕ) :
    let w := a :: as
    let D := 2 ^ w.sum - 3 ^ w.length
    v.sum = w.sum → v.length = w.length → 3 ^ w.length < 2 ^ w.sum →
    D * z ≤ syrOffset v → z ≡ phaseResidue w w [MOD phaseModulus w w] →
    D * z = syrOffset w := by
  dsimp only
  intro hs hk hc hz hm
  apply fullWord_forces_integral as ha z hc _ hm
  have he := syrOffset_lt_envelope v
  rw [hs, hk] at he
  unfold phaseModulus
  rw [pow_succ]
  exact (hz.trans_lt he).trans_le (Nat.mul_le_mul_right _ (by omega))

/-- Positivity of the gaps gives the sharper uniform numerator envelope
2^k (N + 2^S) ≤ 2^S 3^k, with equality for the word of all ones. -/
theorem syrOffset_positive_envelope (w : List ℕ) (hw : ∀ a ∈ w, 0 < a) :
    2 ^ w.length * (syrOffset w + 2 ^ w.sum) ≤ 2 ^ w.sum * 3 ^ w.length := by
  suffices h : w.length ≤ w.sum ∧
      2 ^ w.length * (syrOffset w + 2 ^ w.sum) ≤ 2 ^ w.sum * 3 ^ w.length from h.2
  induction w with
  | nil => simp [syrOffset]
  | cons a w ih =>
    obtain ⟨hs, ho⟩ := ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
    have ha : 0 < a := hw a (by simp)
    have hA : 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ a by omega)
    have hF : 2 ^ w.length ≤ 2 ^ w.sum := Nat.pow_le_pow_right (by decide) hs
    simp only [List.length_cons, List.sum_cons, syrOffset, pow_add, pow_succ]
    refine ⟨by omega, ?_⟩
    have h1 := Nat.mul_le_mul_right (3^w.length) (Nat.mul_le_mul hF hA)
    have h2 := Nat.mul_le_mul_left (2 * 2^a) ho
    nlinarith only [h1, h2]

/-- Rounding 3k/8 up pays for (3/2)^k by 3-adic digits, since 3^8 ≤ 2^8·3^3. -/
theorem three_eighths_envelope (k : ℕ) : 3^k ≤ 2^k * 3^((3*k+7)/8) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 8 ≠ 0)).mp
  have h1 := Nat.pow_le_pow_left (by decide : 3^8 ≤ 2^8 * 3^3) k
  have h2 : 3 ^ (3*k) ≤ 3 ^ (((3*k+7)/8)*8) := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [mul_pow, ← pow_mul] at h1
  rw [Nat.mul_comm 8 k] at h1
  rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul]
  exact h1.trans (Nat.mul_le_mul_left _ h2)

private theorem offset_append (a b : List ℕ) :
    syrOffset (a ++ b) = 3 ^ b.length * syrOffset a + 2 ^ a.sum * syrOffset b := by
  induction a with
  | nil => simp [syrOffset]
  | cons n a ih =>
    simp only [List.cons_append, syrOffset, List.length_append, pow_add, ih, List.sum_cons]
    ring

/-- A prefix ending at the cut of a rotated rational cycle satisfies the same
denominator-cleared affine identity as a genuine open integer path. -/
theorem cyclic_suffix_affine (u p : List ℕ)
    (hc : 3^(u++p).length ≤ 2^(u++p).sum) :
    2^p.sum * syrOffset (u++p) = 3^p.length * syrOffset (p++u) +
      (2^(u++p).sum - 3^(u++p).length) * syrOffset p := by
  have hD := congrArg (· * syrOffset p) (Nat.add_sub_of_le hc)
  simp only [List.sum_append, List.length_append, pow_add] at hD ⊢
  rw [offset_append, offset_append]
  nlinarith only [hD]

/-- For k positive gaps it suffices to take one full future and a suffix of at
least ceil(3k/8) gaps as the past. The upper phase may be any rotation.
Neither the reduced denominator nor a prior nonintegrality claim is an input. -/
theorem shortPast_fullFuture_forces_integral (u p v : List ℕ) (z : ℕ) :
    let w := u ++ p
    let D := 2^w.sum - 3^w.length
    (∀ a ∈ w, 0 < a) → (∀ a ∈ v, 0 < a) → v.sum = w.sum → v.length = w.length →
    (3*w.length+7)/8 ≤ p.length → 3^w.length < 2^w.sum →
    D*z ≤ syrOffset v → z ≡ phaseResidue p w [MOD phaseModulus p w] → D*z = syrOffset w := by
  dsimp only
  let w := u ++ p
  let D := 2 ^ w.sum - 3 ^ w.length
  intro hw hv hsum hlen hdepth hc hz hmatch
  change ∀ a ∈ w, 0 < a at hw
  change D * z ≤ syrOffset v at hz
  have hD : 3 ^ w.length + D = 2 ^ w.sum := Nat.add_sub_of_le hc.le
  have hf : 2 ^ w.sum * syrOffset w = 3 ^ w.length * syrOffset w + D * syrOffset w := by
    rw [← Nat.add_mul, hD]
  have hpar : syrOffset w % 2 = D % 2 := by
    have hnon : w ≠ [] := by intro e; change 3^w.length < 2^w.sum at hc; simp [e] at hc
    obtain ⟨a, r, hr⟩ := List.exists_cons_of_ne_nil hnon
    have ha := hw a (by rw [hr]; simp)
    change 3 ^ w.length < 2 ^ w.sum at hc
    unfold D
    rw [hr]
    exact fixed_word_parity r ha (hr ▸ hc)
  have hnum := scaled_twoSided_crt p w hpar (cyclic_suffix_affine u p hc.le) hf
  have hupper (as : List ℕ) (hpos : ∀ a ∈ as, 0 < a)
      (hS : as.sum = w.sum) (hK : as.length = w.length) : syrOffset as < phaseModulus p w := by
    have he := syrOffset_positive_envelope as hpos
    rw [hS, hK] at he
    have hlog := (three_eighths_envelope w.length).trans
      (Nat.mul_le_mul_left (2 ^ w.length) (Nat.pow_le_pow_right (by decide) hdepth))
    have hb := he.trans (Nat.mul_le_mul_left (2^w.sum) hlog)
    have hb' : 2^w.length * (syrOffset as + 2^w.sum) ≤ 2^w.length * (2^w.sum * 3^p.length) := by
      convert hb using 1; ac_rfl
    have hsmall := Nat.le_of_mul_le_mul_left hb' (Nat.two_pow_pos _)
    unfold phaseModulus
    rw [pow_succ]
    have := Nat.two_pow_pos w.sum
    have := Nat.mul_le_mul_right (3^p.length) (show 2^w.sum ≤ 2^w.sum * 2 by omega)
    omega
  apply ((hmatch.mul_left D).trans hnum.symm).eq_of_lt_of_lt
  · exact hz.trans_lt (hupper v hv hsum hlen)
  · exact hupper w hw rfl rfl

/-- The cut at 5 on 3 → 5 → 1. Raising the band floor above 5 advances a full modulus. -/
example : phaseResidue [1] [4] = 5 ∧ phaseModulus [1] [4] = 96 ∧
    firstLift 6 (phaseResidue [1] [4]) (phaseModulus [1] [4]) = 101 ∧
    phaseResidue [] [] = 1 ∧ phaseModulus [] [] = 2 := by decide +kernel

/-! ## Count-derived height caps at a marked minimum -/

/-- Counts of a closed circuit path together with a prescribed odd-gap window
at its least valley. The open past is witnessed by a positive odd starting point. -/
def MinWindowShape (K S : ℕ) (p f : List ℕ) : Prop :=
  ∃ x cs a, CircuitPath x cs x ∧ cs ≠ [] ∧ circuitOdds cs = K ∧ circuitSteps cs = S ∧
    (∀ v ∈ circuitValleys x cs, x ≤ v) ∧ a % 2 = 1 ∧
    syrIter p.length a = x ∧ syrPath p.length a = p ∧ syrPath f.length x = f

/-- If the least representative is at least H and the counts require an orbit minimum
below H, the entire shape is impossible. No other part of the gap word is required. -/
theorem count_window_exclusion {K S H : ℕ} {p f : List ℕ} (pos : 0 < H)
    (height : (3*H+1)^K < 2^S * H^K) (residue : H ≤ phaseResidue p f) :
    ¬ MinWindowShape K S p f := by
  rintro ⟨x,cs,a,path,hne,hK,hS,least,ha,cut,hp,hf⟩
  have he := twoSided_crt_residue p.length f.length a ha
  dsimp only at he
  rw [cut, hp, hf] at he
  have floor := residue.trans (he ▸ Nat.mod_le x (phaseModulus p f))
  have bound := (path.eliahou_bounds hne pos (fun v hv => floor.trans (least v hv))).2
  rw [hK,hS] at bound
  exact (not_lt_of_ge bound) height

/-- The measured minimum rotation of Wave 2D supplies these 18 gaps. The
exclusion applies to every integer cycle with this local pattern and these counts. -/
theorem ghost_15601_minimum_excluded :
    ¬ MinWindowShape 15601 24727 [1,2,2,2,1,2,1,1,2,3,2,3,1,1,2,3] [1,2] :=
  count_window_exclusion (H := 2^29) (by decide) (by decide +kernel) (by decide +kernel)

/-- Both tagged variants have these 21 gaps at the marked minimum. -/
theorem ghost_79335_minimum_excluded :
    ¬ MinWindowShape 79335 125743 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,2] [1,1,2,2] :=
  count_window_exclusion (H := 2^33) (by decide) (by decide +kernel) (by decide +kernel)

/-! ## Bounded-height parity words and consecutive rises -/

/-- Chronological shortcut parity, with an explicit endpoint. -/
def ReadsParity : List Bool → Nat → Nat → Prop
  | [], x, y => x = y
  | b :: w, x, y =>
    b = decide (x % 2 = 1) ∧ ReadsParity w (if b then (3*x+1)/2 else x/2) y

/-- A cylinder represents starts `seed + modulus*j` and corresponding current
states `image + slope*j`. The slope is odd. -/
structure RiseCylinder where
  modulus : Nat
  seed : Nat
  image : Nat
  slope : Nat

def emptyCylinder : RiseCylinder := ⟨1, 0, 0, 1⟩

private def nextDigit (c : RiseCylinder) (b : Bool) : Nat :=
  if b = decide (c.image % 2 = 1) then 0 else 1

/-- Invert one more parity constraint, choosing exactly one of two dyadic lifts. -/
def RiseCylinder.extend (c : RiseCylinder) (b : Bool) : RiseCylinder :=
  let i := nextDigit c b
  let z := c.image + c.slope*i
  ⟨2*c.modulus, c.seed+c.modulus*i,
   if b then (3*z+1)/2 else z/2, if b then 3*c.slope else c.slope⟩

def RiseCylinder.read (c : RiseCylinder) : List Bool → RiseCylinder
  | [] => c
  | b :: w => (c.extend b).read w

private theorem digit_bit (c : RiseCylinder) (hs : c.slope % 2 = 1) (b : Bool) (q : Nat) :
    b = decide ((c.image+c.slope*q)%2 = 1) ↔ q%2 = nextDigit c b := by
  have hh : (c.image+c.slope*q)%2 = (c.image%2+q%2)%2 := by
    rw [Nat.add_mod, Nat.mul_mod, hs, Nat.one_mul, Nat.mod_mod]
  rw [hh]
  unfold nextDigit
  cases b <;> split <;> simp_all <;> omega

private theorem extend_odd (c : RiseCylinder) (b : Bool) (hs : c.slope%2=1) :
    (c.extend b).slope%2=1 := by
  cases b <;> simp [RiseCylinder.extend, Nat.mul_mod, hs]

private theorem extend_image (c : RiseCylinder) (b : Bool) (k : Nat) :
    (if b then (3*(c.image+c.slope*(nextDigit c b+2*k))+1)/2
     else (c.image+c.slope*(nextDigit c b+2*k))/2) =
      (c.extend b).image + (c.extend b).slope*k := by
  cases b <;> simp only [RiseCylinder.extend, Bool.false_eq_true, ↓reduceIte,
    Nat.mul_add] <;>
    ring_nf <;> omega

private theorem extend_seed (c : RiseCylinder) (b : Bool) (k : Nat) :
    (c.extend b).seed + (c.extend b).modulus*k =
      c.seed+c.modulus*(nextDigit c b+2*k) := by
  simp only [RiseCylinder.extend]
  ring

private theorem read_seed_le (c : RiseCylinder) (w : List Bool) :
    c.seed ≤ (c.read w).seed := by
  induction w generalizing c with
  | nil => exact Nat.le_refl _
  | cons b w ih =>
    exact Nat.le_trans (Nat.le_add_right _ _) (ih (c.extend b))

private theorem read_realizes (c : RiseCylinder) (hs : c.slope%2=1) (w : List Bool) :
    ∃ k, (c.read w).seed = c.seed+c.modulus*k ∧
      ReadsParity w (c.image+c.slope*k) (c.read w).image := by
  induction w generalizing c with
  | nil => exact ⟨0, by simp [RiseCylinder.read], by simp [RiseCylinder.read, ReadsParity]⟩
  | cons b w ih =>
    obtain ⟨k, hseed, hreads⟩ := ih (c.extend b) (extend_odd c b hs)
    refine ⟨nextDigit c b+2*k, hseed.trans (extend_seed c b k), ?_, ?_⟩
    · exact (digit_bit c hs b _).2 (by unfold nextDigit; split <;> omega)
    · rw [extend_image]
      exact hreads

private theorem read_le_of_matches (c : RiseCylinder) (hs : c.slope%2=1)
    (w : List Bool) (q y : Nat) (hw : ReadsParity w (c.image+c.slope*q) y) :
    (c.read w).seed ≤ c.seed+c.modulus*q := by
  induction w generalizing c q with
  | nil => exact Nat.le_add_right _ _
  | cons b w ih =>
    obtain ⟨hb, hw⟩ := hw
    have hd := (digit_bit c hs b q).1 hb
    obtain ⟨k,hk⟩ : ∃ k, q=nextDigit c b+2*k := ⟨q/2, by omega⟩
    subst q
    rw [extend_image] at hw
    rw [← extend_seed]
    exact ih (c.extend b) (extend_odd c b hs) k hw

/-- The inverse enumerator computes the *least* natural start for a parity
word. For a word starting with an odd bit, this start is positive. -/
theorem parity_least_lift (w : List Bool) :
    ReadsParity w (emptyCylinder.read w).seed (emptyCylinder.read w).image ∧
      ∀ x y, ReadsParity w x y → (emptyCylinder.read w).seed ≤ x := by
  obtain ⟨k,hk,hr⟩ := read_realizes emptyCylinder (by decide) w
  simp [emptyCylinder] at hk hr
  constructor
  · simpa [emptyCylinder, hk] using hr
  · intro x y h
    simpa [emptyCylinder] using read_le_of_matches emptyCylinder (by decide) w x y (by simpa [emptyCylinder] using h)

private def cost (a b : Bool) : Nat := if a=b then 0 else 1

/-- Number of bit changes, including the edge from the supplied previous bit. -/
def parityChanges (prev : Bool) : List Bool → Nat
  | [] => 0
  | b :: w => cost prev b + parityChanges b w

/-- Exhaust both inverse dyadic lifts while the switch budget and height
permit. Children of a cylinder already above the height inherit its floor. -/
def liftTreeCheck (cap : Nat) : Nat → Nat → Bool → RiseCylinder → Bool
  | 0, _, _, c => decide (cap ≤ c.seed)
  | d+1, budget, prev, c =>
    decide (cap ≤ c.seed) ||
      ([true,false].all fun b =>
        decide (budget < cost prev b) ||
          liftTreeCheck cap d (budget-cost prev b) b (c.extend b))

private theorem liftTreeCheck_spec (cap d budget : Nat) (prev : Bool) (c : RiseCylinder) :
    liftTreeCheck cap d budget prev c = true ↔
      ∀ w : List Bool, w.length=d → parityChanges prev w ≤ budget → cap ≤ (c.read w).seed := by
  induction d generalizing budget prev c with
  | zero =>
    simp [liftTreeCheck, parityChanges, RiseCylinder.read]
  | succ d ih =>
    simp only [liftTreeCheck, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
    constructor
    · rintro (hc|h) w hl hsw
      · exact hc.trans (read_seed_le c w)
      · cases w with
        | nil => simp at hl
        | cons b w =>
          have hb : b ∈ [true,false] := by cases b <;> decide
          rcases h b hb with hc|hc
          · simp only [parityChanges] at hsw
            omega
          · apply (ih (budget-cost prev b) b (c.extend b)).1 hc w (by simpa using hl)
            simp only [parityChanges] at hsw
            omega
    · intro h
      right
      intro b _
      by_cases hc : budget < cost prev b
      · simp [hc]
      · right
        apply (ih _ _ _).2
        intro w hl hsw
        exact h (b::w) (by simp [hl]) (by simp only [parityChanges]; omega)

/-- A row at bit-height B, parity precision M, and r consecutive rises.
Only odd-start words occur, and their budget is 2r−2 changes. -/
def riseHeightCheck (B M r : Nat) : Bool :=
  match M with
  | 0 => false
  | d+1 => liftTreeCheck (2^B) d (2*r-2) true (emptyCylinder.extend true)

/-- The finite checker is equivalent to testing the least positive lift of
every odd-start word of the specified length and switch budget. -/
theorem riseHeightCheck_iff (B d r : Nat) :
    riseHeightCheck B (d+1) r = true ↔
      ∀ w : List Bool, w.length=d → parityChanges true w ≤ 2*r-2 →
        2^B ≤ (emptyCylinder.read (true::w)).seed :=
  liftTreeCheck_spec _ _ _ _ _

private def riseBits (k : Nat) := List.replicate k true
private def fallBits (l : Nat) := List.replicate l false

private theorem reads_append {u v : List Bool} {x y z : Nat}
    (hu : ReadsParity u x y) (hv : ReadsParity v y z) : ReadsParity (u++v) x z := by
  induction u generalizing x with
  | nil => change x=y at hu; subst x; exact hv
  | cons b u ih => exact ⟨hu.1,ih hu.2⟩

private theorem reads_take {w : List Bool} {x y : Nat} (h : ReadsParity w x y) (d : Nat) :
    ∃ z, ReadsParity (w.take d) x z := by
  induction w generalizing x d with
  | nil => exact ⟨x, by simp [ReadsParity]⟩
  | cons b w ih =>
    cases d with
    | zero => exact ⟨x, rfl⟩
    | succ d =>
      obtain ⟨z,hz⟩ := ih h.2 d
      exact ⟨z,h.1,hz⟩

private theorem reads_rise {k a x peak : Nat}
    (hx : x+1=2^k*a) (hp : peak+1=3^k*a) : ReadsParity (riseBits k) x peak := by
  induction k generalizing x a with
  | zero => simp [riseBits, ReadsParity] at *; omega
  | succ k ih =>
    have h2 : x+1=2*(2^k*a) := by rw [hx, pow_succ]; ring
    have h3 : (3*x+1)/2+1=2^k*(3*a) := by
      rw [show 2^k*(3*a)=3*(2^k*a) by ring]
      omega
    have hp' : peak+1=3^k*(3*a) := by rw [hp, pow_succ]; ring
    simpa [riseBits,List.replicate_succ,ReadsParity, show x%2=1 by omega]
      using ih h3 hp'

private theorem reads_fall (l y : Nat) : ReadsParity (fallBits l) (2^l*y) y := by
  induction l with
  | zero => simp [fallBits, ReadsParity]
  | succ l ih =>
    have h : 2^(l+1)*y=2^l*y*2 := by rw [pow_succ]; ring
    simpa [h, fallBits, List.replicate_succ, ReadsParity] using ih

/-- Stop at the peak of the final rise. Every earlier fall remains in the word. -/
private def toLastPeak : List Circuit → List Bool
  | [] => []
  | [c] => riseBits c.rise
  | c :: d :: cs => riseBits c.rise ++ fallBits c.fall ++ toLastPeak (d::cs)

private theorem lastPeak_reads {x y : Nat} {cs : List Circuit} (p : CircuitPath x cs y) :
    ∃ z, ReadsParity (toLastPeak cs) x z := by
  induction p with
  | nil n => exact ⟨n,rfl⟩
  | @cons x y z c cs h p ih =>
    obtain ⟨a,_,_,hx,hp,_⟩ := h
    cases cs with
    | nil => exact ⟨_,reads_rise hx hp⟩
    | cons d ds =>
      obtain ⟨u,hu⟩ := ih
      exact ⟨u,reads_append (reads_append (reads_rise hx hp) (reads_fall _ _)) hu⟩

private theorem changes_take (prev : Bool) (w : List Bool) (d : Nat) :
    parityChanges prev (w.take d) ≤ parityChanges prev w := by
  induction w generalizing prev d with
  | nil => simp
  | cons b w ih =>
    cases d with
    | zero => exact Nat.zero_le _
    | succ d => exact Nat.add_le_add_left (ih b d) _

private theorem changes_run (prev b : Bool) (n : Nat) (hw : 0 < n) (w : List Bool) :
    parityChanges prev (List.replicate n b ++ w) = cost prev b + parityChanges b w := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [List.replicate_succ, List.cons_append, parityChanges]
    congr 1
    induction n with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ,parityChanges,cost] using ih (by omega)

private theorem lastPeak_shape {x y : Nat} {cs : List Circuit} (p : CircuitPath x cs y)
    (hne : cs ≠ []) :
    (∃ w, toLastPeak cs = true::w) ∧
      parityChanges true (toLastPeak cs) = 2*cs.length-2 ∧
      circuitOdds cs+cs.length-1 ≤ (toLastPeak cs).length := by
  induction p with
  | nil => contradiction
  | @cons x y z c cs hc p ih =>
    obtain ⟨_,hr,hf,_,_,_⟩ := hc
    obtain ⟨k,hk⟩ : ∃ k, c.rise=k+1 := ⟨c.rise-1, by omega⟩
    cases cs with
    | nil =>
      refine ⟨⟨List.replicate k true, by simp [toLastPeak, riseBits, hk, List.replicate_succ]⟩, ?_, ?_⟩
      · simpa [toLastPeak, riseBits, cost, parityChanges] using changes_run true true c.rise hr []
      · simp [toLastPeak, riseBits, circuitOdds]
    | cons d ds =>
      obtain ⟨⟨w,hw⟩, hchange, hlen⟩ := ih (by simp)
      refine ⟨⟨List.replicate k true ++ fallBits c.fall ++ toLastPeak (d::ds), by simp [toLastPeak, riseBits, hk, List.replicate_succ]⟩, ?_, ?_⟩
      · rw [toLastPeak, List.append_assoc]
        unfold riseBits fallBits
        rw [changes_run _ _ _ hr, changes_run _ _ _ hf, hw]
        rw [hw] at hchange
        simp [parityChanges,cost] at hchange ⊢
        omega
      · change c.rise+circuitOdds (d::ds)+(d::ds).length+1-1 ≤ _
        simp only [toLastPeak, List.length_append, riseBits, fallBits, List.length_replicate]
        simp only [List.length_cons] at hlen ⊢
        omega

/-- Any open segment of r consecutive maximal circuits starting below 2^B
obeys the certified rise ceiling M−r. -/
theorem multiRise_height_bound {B M x y : Nat} {cs : List Circuit}
    (p : CircuitPath x cs y) (hx : x < 2^B)
    (hc : riseHeightCheck B M cs.length = true) : circuitOdds cs ≤ M-cs.length := by
  cases M with
  | zero => simp [riseHeightCheck] at hc
  | succ d =>
    by_cases he : cs = []
    · simp [he, circuitOdds]
    · obtain ⟨⟨w,hw⟩, hch, hlen⟩ := lastPeak_shape p he
      obtain ⟨z,hreads⟩ := lastPeak_reads p
      by_contra! hlarge
      rw [hw] at hch hlen hreads
      obtain ⟨u,hu⟩ := reads_take hreads (d+1)
      change ReadsParity (true::w.take d) x u at hu
      have hwl : d ≤ w.length := by simp only [List.length_cons] at hlen; omega
      have hs : parityChanges true (w.take d) ≤ 2*cs.length-2 := by
        have ht := changes_take true w d
        simpa [parityChanges, cost] using ht.trans_eq (by simpa [parityChanges,cost] using hch)
      have hlift := (riseHeightCheck_iff _ _ _).1 hc (w.take d) (by simp [hwl]) hs
      have hfloor := (parity_least_lift _).2 x u hu
      omega

/-- The same result directly from the mathematical least-lift hypothesis. -/
theorem multiRise_of_least_lifts {B d x y : Nat} {cs : List Circuit}
    (p : CircuitPath x cs y) (hx : x < 2^B)
    (h : ∀ w : List Bool, w.length=d → parityChanges true w ≤ 2*cs.length-2 →
      2^B ≤ (emptyCylinder.read (true::w)).seed) :
    circuitOdds cs ≤ (d+1)-cs.length :=
  multiRise_height_bound p hx ((riseHeightCheck_iff _ _ _).2 h)

private theorem read_append (c : RiseCylinder) (u v : List Bool) :
    c.read (u++v) = (c.read u).read v := by
  induction u generalizing c with
  | nil => rfl
  | cons b u ih => exact ih (c.extend b)

/-- Increasing the precision preserves a passing ceiling check for fixed r. -/
theorem riseHeightCheck_mono {B M M' r : Nat} (hm : M ≤ M')
    (h : riseHeightCheck B M r = true) : riseHeightCheck B M' r = true := by
  cases M with
  | zero => simp [riseHeightCheck] at h
  | succ d =>
    cases M' with
    | zero => omega
    | succ e =>
      apply (riseHeightCheck_iff ..).2
      intro w hw hchanges
      have hlen : d≤w.length := by omega
      have hlo := (riseHeightCheck_iff ..).1 h (w.take d) (by simp [hlen])
        ((changes_take true w d).trans hchanges)
      change 2^B ≤ ((emptyCylinder.extend true).read w).seed
      rw [← List.take_append_drop d w, read_append]
      exact hlo.trans (read_seed_le _ _)

private theorem circuitPath_take {x y : Nat} {cs : List Circuit} (p : CircuitPath x cs y)
    (r : Nat) : ∃ z, CircuitPath x (cs.take r) z := by
  induction p generalizing r with
  | nil n => exact ⟨n,by simp; exact .nil n⟩
  | @cons x y z c cs hc p ih =>
    cases r with
    | zero => exact ⟨x,.nil x⟩
    | succ r =>
      obtain ⟨u,hu⟩ := ih r
      exact ⟨u,.cons hc hu⟩

/-- Apply a row to the first r circuits of a longer open path. -/
theorem multiRise_take_bound {B M x y r : Nat} {cs : List Circuit}
    (p : CircuitPath x cs y) (hr : r ≤ cs.length) (hx : x < 2^B)
    (hc : riseHeightCheck B M r = true) : circuitOdds (cs.take r) ≤ M-r := by
  obtain ⟨z,hp⟩ := circuitPath_take p r
  have hl : (cs.take r).length=r := by simp [hr]
  simpa [hl] using multiRise_height_bound hp hx (by simpa [hl] using hc)
/-- Every entry includes a passing precision and a failing check one bit
earlier, so the displayed M is the first precision that works. -/
def sharpRiseRow (B M r : Nat) : Bool :=
  riseHeightCheck B M r && !riseHeightCheck B (M-1) r

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem height_ladder_six :
    sharpRiseRow 6 12 2 && sharpRiseRow 6 16 3 && sharpRiseRow 6 21 4 &&
      sharpRiseRow 6 23 5 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem height_ladder_eight :
    sharpRiseRow 8 15 2 && sharpRiseRow 8 18 3 && sharpRiseRow 8 22 4 &&
      sharpRiseRow 8 26 5 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem height_ladder_ten :
    sharpRiseRow 10 17 2 && sharpRiseRow 10 22 3 && sharpRiseRow 10 25 4 &&
      sharpRiseRow 10 29 5 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem height_ladder_twelve :
    sharpRiseRow 12 23 2 && sharpRiseRow 12 27 3 && sharpRiseRow 12 30 4 &&
      sharpRiseRow 12 32 5 := by decide

/-! ## Exact maxima over bounded valley starts -/

private def exactBlock (x : Nat) : Circuit :=
  let k := padicVal 2 (x+1)
  let peak := 3^k*((x+1)/2^k)-1
  ⟨k,padicVal 2 peak⟩

private def actualRiseSum : Nat → Nat → Nat
  | 0, _ => 0
  | r+1, x =>
    let c := exactBlock x
    c.rise + actualRiseSum r (c.next x)

private def rowCorrect (B r M witness : Nat) : Bool :=
  decide (witness < 2^B) && decide (witness%2=1) &&
    decide (actualRiseSum r witness=M) &&
    (List.range (2^B)).all (fun x => decide (x%2≠1 ∨ actualRiseSum r x ≤ M))

private theorem exactBlock_eq {c : Circuit} {x y : Nat} (h : c.Fits x y) : exactBlock x = c := by
  obtain ⟨a,ha,hx,_,_,_,_⟩ := h.boundaries
  obtain ⟨b,_,hf,hx',hy,ho⟩ := h
  have hab : a=b := Nat.eq_of_mul_eq_mul_left (by positivity) (hx.symm.trans hx')
  subst b
  have hk := padicVal_eq_of_factor (by decide : 2≤2) (by omega : 0<x+1) hx (by omega)
  have hq : (x+1)/2^c.rise = a := by rw [hx, Nat.mul_div_cancel_left _ (by positivity)]
  have hp : 3^c.rise*a-1=2^c.fall*y := by omega
  have hypos : 0<y := by omega
  have hf' := padicVal_eq_of_factor (by decide : 2≤2) (Nat.mul_pos (by positivity) hypos)
    (rfl : 2^c.fall*y=2^c.fall*y) (by omega)
  simp [exactBlock,hk,hq,hp,hf']

private theorem exactBlock_fits (x : Nat) (hx : x%2=1) : (exactBlock x).Fits x ((exactBlock x).next x) := by
  let k := padicVal 2 (x+1)
  obtain ⟨a,ha,hao⟩ := padicVal_factor (by decide : 2≤2) (by omega : 0<x+1)
  change x+1=2^k*a at ha
  have hk : 0<k := by
    by_contra! h
    have he : k=0 := by omega
    simp [he] at ha
    omega
  have hq : (x+1)/2^k = a := by rw [ha,Nat.mul_div_cancel_left _ (by positivity)]
  let peak := 3^k*a-1
  have ha0 : 0<a := by omega
  have hgt : 1 < (3:ℕ)^k := one_lt_pow₀ (by decide) (by omega)
  have hpge : 1 < 3^k*a := by nlinarith
  have hp : 0<peak := by dsimp [peak]; omega
  have hh : (3^k*a)%2=1 := by rw [Nat.mul_mod, Nat.pow_mod]; simp [show a%2=1 by omega]
  obtain ⟨u,hu,huo⟩ := padicVal_factor (by decide : 2≤2) hp
  let l := padicVal 2 peak
  change peak=2^l*u at hu
  have hl : 0<l := by
    by_contra! hh'
    have he : l=0 := by omega
    simp [he,peak] at hu
    omega
  have hb : exactBlock x=⟨k,l⟩ := by simp only [exactBlock,← show k=padicVal 2 (x+1) from rfl,hq]; rfl
  have hg : (Circuit.mk k l).Fits x u :=
    ⟨a,hk,hl,ha,by change 2^l*u+1=3^k*a; dsimp [peak] at hu; omega,by omega⟩
  rw [hb, hg.next_eq]
  exact hg

private theorem actualSum_eq {x y : Nat} {cs : List Circuit} (p : CircuitPath x cs y) :
    actualRiseSum cs.length x = circuitOdds cs := by
  induction p with
  | nil => rfl
  | cons h _ ih => simpa only [List.length_cons,actualRiseSum,exactBlock_eq h,h.next_eq, circuitOdds,
      List.map_cons, List.sum_cons] using congrArg (fun n => _+n) ih

private theorem actualSum_exists (r x : Nat) (hx : x%2=1) :
    ∃ cs y, CircuitPath x cs y ∧ cs.length=r ∧ circuitOdds cs=actualRiseSum r x := by
  induction r generalizing x with
  | zero => exact ⟨[],x,.nil _,rfl,rfl⟩
  | succ r ih =>
    have hf := exactBlock_fits x hx
    have ho : ((exactBlock x).next x)%2=1 := by obtain ⟨_,_,_,_,_,ho⟩ := hf; exact ho
    obtain ⟨cs,y,hp,hl,hs⟩ := ih _ ho
    exact ⟨exactBlock x::cs,y,.cons hf hp, by simp [hl],
      by change (exactBlock x).rise+circuitOdds cs=_; rw [hs,actualRiseSum]⟩

/-- The greatest sum of the first r maximal rises over odd starts below 2^B. -/
def ExactRiseMaximum (B r M : Nat) : Prop :=
  IsGreatest {K : Nat | ∃ x cs y, x<2^B ∧ x%2=1 ∧ CircuitPath x cs y ∧
    cs.length=r ∧ circuitOdds cs=K} M

private theorem exactMaximum_of_row {B r M w : Nat} (h : rowCorrect B r M w) :
    ExactRiseMaximum B r M := by
  simp only [rowCorrect, Bool.and_eq_true, decide_eq_true_eq,List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨hw,ho⟩,hs⟩,hall⟩ := h
  obtain ⟨cs,y,hp,hl,hcs⟩ := actualSum_exists r w ho
  refine ⟨⟨w,cs,y,hw,ho,hp,hl,hcs.trans hs⟩,?_⟩
  rintro K ⟨x,cs,y,hx,ho,hp,hl,rfl⟩
  have ha := (hall x hx).resolve_left (by simpa using ho)
  rwa [←hl,actualSum_eq hp] at ha

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem exact_rise_maxima_6 :
    ExactRiseMaximum 6 2 8 ∧ ExactRiseMaximum 6 3 11 ∧ ExactRiseMaximum 6 4 15 ∧ ExactRiseMaximum 6 5 16 :=
  ⟨exactMaximum_of_row (w := 63) (by decide +kernel),
   exactMaximum_of_row (w := 63) (by decide +kernel),
   exactMaximum_of_row (w := 63) (by decide +kernel),
   exactMaximum_of_row (w := 63) (by decide +kernel)⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem exact_rise_maxima_8 :
    ExactRiseMaximum 8 2 10 ∧ ExactRiseMaximum 8 3 12 ∧ ExactRiseMaximum 8 4 16 ∧ ExactRiseMaximum 8 5 17 :=
  ⟨exactMaximum_of_row (w := 159) (by decide +kernel),
   exactMaximum_of_row (w := 111) (by decide +kernel),
   exactMaximum_of_row (w := 111) (by decide +kernel),
   exactMaximum_of_row (w := 111) (by decide +kernel)⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem exact_rise_maxima_10 :
    ExactRiseMaximum 10 2 11 ∧ ExactRiseMaximum 10 3 15 ∧ ExactRiseMaximum 10 4 16 ∧ ExactRiseMaximum 10 5 20 :=
  ⟨exactMaximum_of_row (w := 1023) (by decide +kernel),
   exactMaximum_of_row (w := 871) (by decide +kernel),
   exactMaximum_of_row (w := 111) (by decide +kernel),
   exactMaximum_of_row (w := 351) (by decide +kernel)⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem exact_rise_maxima_12 :
    ExactRiseMaximum 12 2 18 ∧ ExactRiseMaximum 12 3 21 ∧ ExactRiseMaximum 12 4 22 ∧ ExactRiseMaximum 12 5 23 :=
  ⟨exactMaximum_of_row (w := 4095) (by decide +kernel),
   exactMaximum_of_row (w := 4095) (by decide +kernel),
   exactMaximum_of_row (w := 4095) (by decide +kernel),
   exactMaximum_of_row (w := 1819) (by decide +kernel)⟩

/-! ## Real bounds on closed and open circuit paths -/

/-- The limiting slope of the shortcut clock per odd step. -/
noncomputable def delta : ℝ := Real.log 3 / Real.log 2

/-- The real linear form for the total shortcut and odd counts. -/
noncomputable def logGap (S K : ℕ) : ℝ := S * Real.log 2 - K * Real.log 3

private theorem logTwo_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private theorem one_le_delta : 1 ≤ delta := by
  rw [delta, le_div_iff₀ logTwo_pos, one_mul]
  exact Real.log_le_log (by norm_num) (by norm_num)

/-- Eliahou's two endpoints, with the lower endpoint strict even on the trivial cycle. -/
theorem eliahou_log_ratio {x N : ℕ} {cs : List Circuit} (hp : CircuitPath x cs x)
    (hne : cs ≠ []) (hN : 0 < N) (floor : ∀ v ∈ circuitValleys x cs, N ≤ v) :
    delta < (circuitSteps cs : ℝ) / circuitOdds cs ∧
      (circuitSteps cs : ℝ) / circuitOdds cs ≤ Real.log (3 + 1 / (N : ℝ)) / Real.log 2 := by
  obtain ⟨hl, hu⟩ := hp.eliahou_bounds hne hN floor
  have hK : (0 : ℝ) < circuitOdds cs := by
    exact_mod_cast lt_of_lt_of_le (List.length_pos_iff.mpr hne) hp.count_bounds.1
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hlo : (3 : ℝ) ^ circuitOdds cs < 2 ^ circuitSteps cs := by exact_mod_cast hl
  have hup : (2 : ℝ) ^ circuitSteps cs * N ^ circuitOdds cs ≤
      (3 * (N : ℝ) + 1) ^ circuitOdds cs := by exact_mod_cast hu
  have l := Real.log_lt_log (by positivity) hlo
  have u := Real.log_le_log (by positivity) hup
  rw [Real.log_mul (by positivity) (by positivity)] at u
  simp only [Real.log_pow] at l u
  have he : 3 + 1 / (N : ℝ) = (3 * N + 1) / N := by field_simp
  rw [he, Real.log_div (by positivity) (by positivity)]
  constructor
  · simpa [delta, div_lt_div_iff₀ logTwo_pos hK, mul_comm] using l
  · rw [div_le_div_iff₀ hK logTwo_pos]
    linarith

/-- The sharper additive window costs one reciprocal per valley. -/
theorem circuit_log_gap {x N : ℕ} {cs : List Circuit} (hp : CircuitPath x cs x)
    (hne : cs ≠ []) (hN : 0 < N) (floor : ∀ v ∈ circuitValleys x cs, N ≤ v) :
    0 < logGap (circuitSteps cs) (circuitOdds cs) ∧
      logGap (circuitSteps cs) (circuitOdds cs) < cs.length * Real.log (1 + 1 / (N : ℝ)) ∧
      logGap (circuitSteps cs) (circuitOdds cs) < cs.length / (N : ℝ) := by
  have hl := (hp.eliahou_bounds hne hN floor).1
  have hu := hp.circuit_ratio_bound hne hN floor
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hlo : (3 : ℝ) ^ circuitOdds cs < 2 ^ circuitSteps cs := by exact_mod_cast hl
  have hup : (2 : ℝ) ^ circuitSteps cs * N ^ cs.length <
      3 ^ circuitOdds cs * ((N : ℝ) + 1) ^ cs.length := by exact_mod_cast hu
  have l := Real.log_lt_log (by positivity) hlo
  have u := Real.log_lt_log (by positivity) hup
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at u
  simp only [Real.log_pow] at u l
  have he : 1 + 1 / (N : ℝ) = (N + 1) / N := by field_simp
  have gap : logGap (circuitSteps cs) (circuitOdds cs) < cs.length * Real.log (1 + 1 / (N : ℝ)) := by
    rw [he, Real.log_div (by positivity) (by positivity), logGap]
    linarith
  refine ⟨by dsimp [logGap]; linarith, gap, gap.trans_le ?_⟩
  rw [div_eq_mul_one_div (cs.length : ℝ)]
  have hb := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (N : ℝ))
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem rise_log_bounds {c : Circuit} {x y : ℕ} (fit : c.Fits x y) :
    c.rise * Real.log 2 ≤ Real.log ((x : ℝ) + 1) ∧
      Real.log (2 * (y : ℝ) + 1) ≤ delta * Real.log ((x : ℝ) + 1) := by
  obtain ⟨a, _, hf, hx, hy, _⟩ := fit
  have ha : 0 < a := by cases a <;> simp_all
  have hA : (0 : ℝ) < a := by exact_mod_cast ha
  have e : (x : ℝ) + 1 = 2 ^ c.rise * (a : ℝ) := by exact_mod_cast hx
  have hpeak : 2 * y + 1 ≤ 3 ^ c.rise * a := by
    rw [← hy]
    have hd : 2 ^ 1 ≤ 2 ^ c.fall := Nat.pow_le_pow_right (by decide) hf
    gcongr
    exact hd
  have eh : (2 : ℝ) * y + 1 ≤ 3 ^ c.rise * (a : ℝ) := by exact_mod_cast hpeak
  have hla := Real.log_natCast_nonneg a
  have h := Real.log_le_log (by positivity) eh
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h
  rw [e, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have eq : delta * Real.log 2 = Real.log 3 := div_mul_cancel₀ _ logTwo_pos.ne'
  constructor
  · linarith
  · calc
      _ ≤ c.rise * Real.log 3 + Real.log a := h
      _ ≤ c.rise * (delta * Real.log 2) + delta * Real.log a := by
        rw [eq]; nlinarith [mul_nonneg (sub_nonneg.mpr one_le_delta) hla]
      _ = _ := by ring

/-- The exact limiting Hercher step keeps the factor two from the fall. -/
theorem hercher_doubled_log {c : Circuit} {x y : ℕ} (fit : c.Fits x y) :
    Real.log (2 * (y : ℝ) + 1) ≤ delta * Real.log ((x : ℝ) + 1) :=
  (rise_log_bounds fit).2

/-- Hercher's strict valley-to-valley inequality at the exact irrational exponent. -/
theorem hercher_strict_log {c : Circuit} {x y : ℕ} (fit : c.Fits x y) (hx : 3 ≤ x) :
    Real.log y < delta * Real.log x := by
  have hx' : (3 : ℝ) ≤ x := by exact_mod_cast hx
  have hy : 0 < y := by have := fit.choose_spec.2.2.2.2; omega
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hδ : delta ≤ 2 := by
    rw [delta, div_le_iff₀ logTwo_pos]
    have hc := Real.log_le_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≤ 2^2)
    simpa only [Real.log_pow, Nat.cast_ofNat] using hc
  have hm := Real.log_lt_log (by positivity : (0:ℝ) < ((x : ℝ)+1)^2)
    (show ((x:ℝ)+1)^2 < 2 * x^2 by nlinarith [mul_nonneg (sub_nonneg.mpr hx') (by linarith : 0 ≤ (x:ℝ)+1)])
  rw [Real.log_mul (by norm_num) (by positivity)] at hm
  simp only [Real.log_pow, Nat.cast_ofNat] at hm
  have hxlog := Real.log_le_log (by linarith : (0:ℝ) < x) (by linarith : (x:ℝ) ≤ x+1)
  have hylog := Real.log_lt_log (by positivity : (0:ℝ) < 2*(y:ℝ))
    (by linarith : 2*(y:ℝ) < 2*y+1)
  rw [Real.log_mul (by norm_num) hy'.ne'] at hylog
  nlinarith only [hylog, hercher_doubled_log fit, hm,
    mul_nonneg (sub_nonneg.mpr hδ) (sub_nonneg.mpr hxlog)]

/-- Each fall removes its full dyadic cost up to the reciprocal of the arriving valley. -/
theorem valley_log_update {c : Circuit} {x y : ℕ} (fit : c.Fits x y) :
    Real.log ((y : ℝ) + 1) < Real.log ((x : ℝ) + 1) + c.rise * (Real.log 3 - Real.log 2)
      - c.fall * Real.log 2 + 1 / y := by
  obtain ⟨a, _, _, hx, hy, ho⟩ := fit
  have ypos : 0 < y := by omega
  have yp : (0:ℝ) < y := by exact_mod_cast ypos
  have ha : 0 < a := by cases a <;> simp_all
  have ap : (0:ℝ) < a := by exact_mod_cast ha
  have ex : (x:ℝ)+1 = 2^c.rise * (a:ℝ) := by exact_mod_cast hx
  have ey : (2:ℝ)^c.fall * y < 3^c.rise * (a:ℝ) := by
    exact_mod_cast (show 2^c.fall * y < 3^c.rise * a by omega)
  have bound := Real.log_lt_log (by positivity) ey
  rw [Real.log_mul (by positivity) yp.ne', Real.log_mul (by positivity) ap.ne'] at bound
  rw [ex, Real.log_mul (by positivity) ap.ne']
  simp only [Real.log_pow] at bound ⊢
  have he : 1 + 1 / (y : ℝ) = (y+1) / y := by field_simp
  have hz := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (y : ℝ))
  rw [he, Real.log_div (by positivity) yp.ne'] at hz
  rw [← he] at hz
  linarith

private theorem logBlock {N x y : ℕ} {cs : List Circuit} (hp : CircuitPath x cs y) (hN : 0 < N)
    (last : N ≤ y) (floor : ∀ v ∈ circuitValleys x cs, N ≤ v) :
    Real.log ((y : ℝ)+1) ≤ Real.log ((x : ℝ)+1) +
      circuitOdds cs * (Real.log 3 - Real.log 2) -
      (circuitSteps cs - circuitOdds cs : ℝ) * Real.log 2 + cs.length / (N : ℝ) := by
  induction hp with
  | nil => simp [circuitOdds, circuitSteps]
  | @cons x y z c cs fit path ih =>
    simp only [circuitValleys, fit.next_eq, List.forall_mem_cons] at floor
    have hy : N ≤ y := by
      cases cs with
      | nil => cases path; exact last
      | cons d ds => exact floor.2 y (by simp [circuitValleys])
    have hs := ih last floor.2
    have hny : 1 / (y : ℝ) ≤ 1 / (N : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast hN) (by exact_mod_cast hy)
    have hv := valley_log_update fit
    simp only [circuitOdds, circuitSteps, List.map_cons, List.sum_cons, Nat.cast_add,
      List.length_cons, Nat.cast_succ] at hs ⊢
    rw [add_div]
    linarith

/-- A passing finite rise row directly bounds the next bit height, retaining the observed
total number of falling steps. The logarithms are natural. Divide by log 2 for bit heights. -/
theorem multiRise_log_height {B M N x y : ℕ} {cs : List Circuit} (hp : CircuitPath x cs y)
    (hx : x < 2^B) (cert : riseHeightCheck B M cs.length = true)
    (hN : 0 < N) (last : N ≤ y) (floor : ∀ v ∈ circuitValleys x cs, N ≤ v) :
    Real.log ((y : ℝ)+1) ≤ Real.log ((x : ℝ)+1) +
      ((M-cs.length : ℕ) : ℝ) * (Real.log 3 - Real.log 2) -
      (circuitSteps cs - circuitOdds cs : ℝ) * Real.log 2 + cs.length / (N : ℝ) := by
  have cert' : (circuitOdds cs : ℝ) ≤ ((M-cs.length : ℕ) : ℝ) :=
    by exact_mod_cast multiRise_height_bound hp hx cert
  have hlog : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  linarith [logBlock hp hN last floor, mul_le_mul_of_nonneg_right cert' (sub_nonneg.mpr hlog)]

/-- Exact geometric chain at delta for an open path, valid at any starting valley. -/
theorem hercher_log_chain {x y : ℕ} {cs : List Circuit} (hp : CircuitPath x cs y) :
    circuitOdds cs * Real.log 2 ≤ Real.log ((x : ℝ) + 1) *
      ∑ i ∈ Finset.range cs.length, delta ^ i := by
  induction hp with
  | nil => simp [circuitOdds]
  | @cons x y z c cs hc _ ih =>
    have ⟨hr, hg⟩ := rise_log_bounds hc
    have hnext : Real.log ((y : ℝ) + 1) ≤ delta * Real.log ((x : ℝ) + 1) :=
      (Real.log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) y])).trans hg
    have dpos : 0 ≤ delta := (by linarith [one_le_delta])
    have sumPos : 0 ≤ ∑ i ∈ Finset.range cs.length, delta ^ i := by positivity
    have hsum := mul_le_mul_of_nonneg_right hnext sumPos
    change (↑(c.rise + circuitOdds cs) : ℝ) * _ ≤ _ * ∑ i ∈ Finset.range (cs.length + 1), _
    rw [Nat.cast_add, Finset.sum_range_succ', pow_zero]
    simp_rw [pow_succ', ← Finset.mul_sum]
    linarith

/-- Divide a cycle into consecutive arcs each starting at height at most T and of
length at most g. The exponent in the chain is then g even if the total length is much
larger. The inequality also holds for a collection of unrelated open paths. -/
theorem checkpoint_chain_bound {T g : ℕ} (arcs : List (List Circuit))
    (cover : ∀ b ∈ arcs, ∃ x y, x ≤ T ∧ b.length ≤ g ∧ CircuitPath x b y) :
    circuitOdds arcs.flatten * Real.log 2 ≤ arcs.flatten.length * Real.log ((T : ℝ)+1) * delta^g := by
  induction arcs with
  | nil => simp [circuitOdds]
  | cons b bs ih =>
    obtain ⟨x, _, ht, hg, path⟩ := cover b (by simp)
    have tail := ih (fun a ha => cover a (by simp [ha]))
    have hsum : ∑ i ∈ Finset.range b.length, delta^i ≤ (b.length : ℝ) * delta^g := by
      calc
        _ ≤ ∑ _i ∈ Finset.range b.length, delta^g := Finset.sum_le_sum (fun i hi =>
          pow_le_pow_right₀ one_le_delta ((Finset.mem_range.mp hi).le.trans hg))
        _ = _ := by simp
    have logle : Real.log ((x:ℝ)+1) ≤ Real.log ((T:ℝ)+1) := by
      apply Real.log_le_log (by positivity)
      linarith [show (x : ℝ) ≤ T by exact_mod_cast ht]
    have poslog : 0 ≤ Real.log ((T:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) T])
    have ds : 0 ≤ delta := zero_le_one.trans one_le_delta
    have w := (hercher_log_chain path).trans (mul_le_mul logle hsum (by positivity) poslog)
    simp only [List.flatten_cons, circuitOdds, List.map_append, List.sum_append,
      List.length_append, Nat.cast_add] at tail w ⊢
    linarith

private theorem oddRise_mod_eight (j : ℕ) : 3^(2*j+1)%8=3 := by
  have h : 9^j%8=1 := by rw [Nat.pow_mod]; simp
  rw [pow_succ, pow_mul, show (3:ℕ)^2=9 by decide, Nat.mul_mod, h]

/-- An infinite open family attains the doubled endpoint bound exactly.
The rise has odd length and the fall has one shortcut step. -/
theorem oddRise_saturates_hercher (j : ℕ) :
    let k := 2*j+1
    let x := 2^k-1
    let y := (3^k-1)/2
    (Circuit.mk k 1).Fits x y ∧
      Real.log (2*(y:ℝ)+1) = delta * Real.log ((x:ℝ)+1) := by
  let k := 2*j+1
  let x := 2^k-1
  let y := (3^k-1)/2
  have h3 : 3^k%8=3 := oddRise_mod_eight j
  have hpos : 0 < (3:ℕ)^k := pow_pos (by decide) _
  have h2 : 0 < (2:ℕ)^k := pow_pos (by decide) _
  have hx : x+1=2^k := by dsimp [x]; omega
  have hy : 2*y+1=3^k := by dsimp only [y]; omega
  have hodd : y%2=1 := by dsimp only [y]; omega
  change (Circuit.mk k 1).Fits x y ∧ _
  constructor
  · exact ⟨1, by change 0 < 2*j+1; omega, Nat.zero_lt_one, by simpa using hx,
      by simpa using hy, hodd⟩
  · change Real.log (2*(y:ℝ)+1)=delta * Real.log ((x:ℝ)+1)
    have hxr : (x:ℝ)+1=2^k := by exact_mod_cast hx
    have hyr : 2*(y:ℝ)+1=3^k := by exact_mod_cast hy
    rw [hxr,hyr,Real.log_pow,Real.log_pow,delta]
    field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2))]

/-- The saturated open circuit cannot lead into a second long rise.
Its endpoint is 1 mod 4, so the next rise has length exactly one. -/
theorem oddRise_successor_rise_one (j : ℕ) {c : Circuit} {z : ℕ}
    (h : c.Fits ((3^(2*j+1)-1)/2) z) : c.rise=1 := by
  have hpos : 0 < (3:ℕ)^(2*j+1) := pow_pos (by decide) _
  have hm := oddRise_mod_eight j
  obtain ⟨a,hr,_,ha,_,_⟩ := h
  by_contra hn
  obtain ⟨t,ht⟩ : ∃ t, c.rise=2+t := ⟨c.rise-2,by omega⟩
  rw [ht, pow_add (2:ℕ) 2 t, show (2:ℕ)^2=4 by decide, Nat.mul_assoc] at ha
  omega

/-! ## A finite linear-form certificate and two-circuit exclusion -/

private def logPartial (u : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, u ^ (i + 1) / (i + 1)

/-- Rational outward rounding of the Taylor estimate for -log(1-u). -/
private theorem log_enclose {u lo hi : ℚ} {n : ℕ} (h0 : 0 ≤ u) (h1 : u < 1)
    (cert : lo ≤ logPartial u n - u^(n+1)/(1-u) ∧
      logPartial u n + u^(n+1)/(1-u) ≤ hi) :
    (lo : ℝ) ≤ -Real.log (1 - (u : ℝ)) ∧ -Real.log (1 - (u : ℝ)) ≤ (hi : ℝ) := by
  have hp : (0 : ℝ) ≤ u := by exact_mod_cast h0
  have hu : (u : ℝ) < 1 := by exact_mod_cast h1
  have h := Real.abs_log_sub_add_sum_range_le (x := (u : ℝ)) (by rwa [abs_of_nonneg hp]) n
  rw [abs_of_nonneg hp, abs_le] at h
  have hl : (lo : ℝ) ≤ (logPartial u n : ℝ) - (u : ℝ)^(n+1)/(1-u) := by exact_mod_cast cert.1
  have hr : (logPartial u n : ℝ) + (u : ℝ)^(n+1)/(1-u) ≤ (hi : ℝ) := by exact_mod_cast cert.2
  simp only [logPartial, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_add,
    Rat.cast_natCast, Rat.cast_one] at hl hr
  constructor <;> linarith [h.1, h.2]

private def scale : ℕ := 10^64
private def log2Floor : ℕ := 6931471805599453094172321214581765680755001343602552541206800094
private def log3Floor : ℕ := 10986122886681096913952452369225257046474905578227494517346943336

set_option maxRecDepth 8192 in
private theorem scaled_log_two :
    (log2Floor : ℝ) / scale ≤ Real.log 2 ∧ Real.log 2 ≤ (log2Floor + 1 : ℝ) / scale := by
  have h := log_enclose (u := 1/2) (n := 224)
    (lo := (log2Floor : ℚ) / scale) (hi := (log2Floor + 1 : ℚ) / scale)
    (by norm_num) (by norm_num) (by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add] at h
  simpa only [one_div, Real.log_inv, neg_neg] using h

set_option maxRecDepth 8192 in
private theorem scaled_log_three :
    (log3Floor : ℝ) / scale ≤ Real.log 3 ∧ Real.log 3 ≤ (log3Floor + 1 : ℝ) / scale := by
  have h := log_enclose (u := 2/3) (n := 388)
    (lo := (log3Floor : ℚ) / scale) (hi := (log3Floor + 1 : ℚ) / scale)
    (by norm_num) (by norm_num) (by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add] at h
  simpa only [one_div, Real.log_inv, neg_neg] using h

/-- A lower rational approximant and a certified reciprocal window exclude all
denominators through q. Positivity makes the cross determinant a positive integer. -/
theorem denominator_exclusion {S K p q : ℕ} {G : ℝ} (hq : 0 < q) (hK : 0 < K)
    (positive : 0 < logGap S K) (small : logGap S K < G)
    (below : 0 < q * Real.log 3 - p * Real.log 2)
    (cal : q * (G + (q * Real.log 3 - p * Real.log 2)) ≤ Real.log 2) : q < K := by
  by_contra! hk
  let e := q * Real.log 3 - p * Real.log 2
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hke : (K : ℝ) * e ≤ q * e :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) below.le
  have identity : (q * (S : ℝ) - p * (K : ℝ)) * Real.log 2 = q * logGap S K + K * e := by
    unfold logGap e
    ring
  have lhs := add_pos (mul_pos hq' positive) (mul_pos hK' below)
  rw [← identity] at lhs
  have cross : p * K < q * S := by
    have := (mul_pos_iff_of_pos_right logTwo_pos).mp lhs
    exact_mod_cast sub_pos.mp this
  have unit : p * (K : ℝ) + 1 ≤ q * (S : ℝ) := by exact_mod_cast Nat.succ_le_of_lt cross
  have lower := mul_le_mul_of_nonneg_right unit logTwo_pos.le
  have upper := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left small hq') hke
  change (q : ℝ) * (G + e) ≤ _ at cal
  nlinarith only [identity, lower, upper, cal]

/-- A reproducible rational approximant to log₂(3), used in the two-circuit cutoff. -/
def twoCircuitQ : ℕ := 290018006858822128380673693491
private def twoCircuitP : ℕ := 459667665405124146032685965339

private theorem twoCircuit_calibration :
    0 < twoCircuitQ * Real.log 3 - twoCircuitP * Real.log 2 ∧
    twoCircuitQ * (2 / (2:ℝ)^101 + (twoCircuitQ * Real.log 3 - twoCircuitP * Real.log 2))
      ≤ Real.log 2 := by
  obtain ⟨l2, u2⟩ := scaled_log_two
  obtain ⟨l3, u3⟩ := scaled_log_three
  norm_num [twoCircuitQ, twoCircuitP, log2Floor, log3Floor, scale] at *
  constructor <;> linarith

open Collatz.Wave1.DiophantineCycles

private theorem offsets_length_eq (t n : ℕ) : (offsets t n).length = (standardOddInputs t n).length := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    by_cases e : n % 2 = 0
    · simp [offsets, standardOddInputs, e, ih]
    · simp [offsets, standardOddInputs, show n%2 = 1 by omega, ih]

/-- Wave 2's 305-step exclusion, transported from the raw clock to any closed circuit list. -/
theorem circuit_short_305 {x : ℕ} {cs : List Circuit} (hp : CircuitPath x cs x)
    (hne : cs ≠ []) (hx : 0 < x) (hk : circuitOdds cs ≤ 305) : x = 1 ∨ x = 2 ∨ x = 4 := by
  have he : (offsets (circuitTicks cs) x).length = circuitOdds cs := by
    rw [offsets_length_eq, ← hp.odd_inputs_eq]
    exact (hp.odd_product hx).1
  apply Collatz.Wave2.CycleRigidity.short_cycle_305 hx hp.iter_eq
  · rw [he]
    exact lt_of_lt_of_le (List.length_pos_iff.mpr hne) hp.count_bounds.1
  · rwa [he]

set_option exponentiation.threshold 512 in
private theorem twoCircuit_height {x y : ℕ} {a b : Circuit} (f : a.Fits x y) (g : b.Fits y x)
    (big : 306 ≤ a.rise + b.rise) : 2^101 ≤ x := by
  have path : CircuitPath x [a,b] x := .cons f (.cons g (.nil x))
  have h := path.rise_chain_bound (p := 2) (q := 1) (by decide) (by decide)
  simp [circuitOdds, circuitChainWeight] at h
  have base := (Nat.pow_le_pow_right (by decide : 0 < 2) big).trans h
  change (2^102)^3 ≤ (x+1)^3 at base
  have := (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp base
  omega

set_option maxRecDepth 8192 in
/-- A nontrivial closed pair of maximal circuits needs strictly more than
290018006858822128380673693491 odd steps. Both starting orientations are allowed. -/
theorem two_circuit_lower_bound {x : ℕ} {a b : Circuit} (hp : CircuitPath x [a,b] x)
    (nontrivial : x ≠ 1) : twoCircuitQ < a.rise + b.rise := by
  obtain ⟨y, f, g⟩ : ∃ y, a.Fits x y ∧ b.Fits y x := by
    cases hp with
    | cons f tail => cases tail with
      | cons g last => cases last; exact ⟨_, f, g⟩
  have hodd := g.choose_spec.2.2.2.2
  have hk : 306 ≤ a.rise + b.rise := by
    by_contra! small
    have tri := circuit_short_305 hp (by simp) (by omega) (by simp [circuitOdds]; omega)
    omega
  have floorX := twoCircuit_height f g hk
  have floorY := twoCircuit_height g f (by omega)
  have bounds := circuit_log_gap (N := 2^101) hp (by simp) (by positivity) (by
    simpa [circuitValleys, f.next_eq] using And.intro floorX floorY)
  have eq : circuitOdds [a,b] = a.rise + b.rise := by simp [circuitOdds]
  rw [eq] at bounds
  apply denominator_exclusion (p := twoCircuitP) (S := circuitSteps [a,b]) (by decide +kernel)
    (by omega) bounds.1 _ twoCircuit_calibration.1 twoCircuit_calibration.2
  have ub := bounds.2.2
  change logGap (circuitSteps [a,b]) (a.rise + b.rise) < (2 : ℕ) / ((2^101 : ℕ) : ℝ) at ub
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using ub

/-- Length-only version, in the notation of the circuit decomposition of a periodic orbit. -/
theorem two_circuit_exclusion {x : ℕ} {cs : List Circuit} (hp : CircuitPath x cs x)
    (hm : cs.length = 2) (hk : circuitOdds cs ≤ twoCircuitQ) : x = 1 := by
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hm
  by_contra hx
  exact (not_lt_of_ge (by simpa [circuitOdds] using hk)) (two_circuit_lower_bound hp hx)

/-- Any certified positive lower bound on the real two-log form can be supplied separately. -/
def LinearFormBound (F : ℕ → ℝ) : Prop :=
  ∀ S K : ℕ, 0 < K → 0 < logGap S K → F K ≤ logGap S K

/-- A lower bound F and the circuit count m bound the entire chain started at the least
valley. Comparing this explicit right hand side with K log 2 suffices to exclude a shape. -/
theorem linearForm_chain_filter {F : ℕ → ℝ} (lower : LinearFormBound F)
    {x : ℕ} {cs : List Circuit} (hp : CircuitPath x cs x) (hne : cs ≠ []) (hx : 0 < x)
    (least : ∀ v ∈ circuitValleys x cs, x ≤ v) (hF : 0 < F (circuitOdds cs)) :
    circuitOdds cs * Real.log 2 ≤ Real.log (1 + cs.length / F (circuitOdds cs)) *
      ∑ i ∈ Finset.range cs.length, delta ^ i := by
  have hk := lt_of_lt_of_le (List.length_pos_iff.mpr hne) hp.count_bounds.1
  obtain ⟨hpos, _, hu⟩ := circuit_log_gap hp hne hx least
  have bound := (lower _ _ hk hpos).trans_lt hu
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have leastHeight : (x : ℝ) < cs.length / F (circuitOdds cs) := by
    rw [lt_div_iff₀ hF]
    simpa [mul_comm] using (lt_div_iff₀ hx').mp bound
  have dpos : 0 ≤ delta := zero_le_one.trans one_le_delta
  exact (hercher_log_chain hp).trans (mul_le_mul_of_nonneg_right
    (Real.log_le_log (by positivity) (by linarith)) (by positivity))

/-- Every surviving convergent interval must fit the reciprocal height window.
This uses the best-approximation theorem for every denominator below the next one. -/
theorem circuit_cf_height_filter {x N : ℕ} {cs : List Circuit} (hp : CircuitPath x cs x)
    (hne : cs ≠ []) (hN : 0 < N) (floor : ∀ v ∈ circuitValleys x cs, N ≤ v)
    (i : ℕ) (hi : i + 1 < 10) (hk : circuitOdds cs < (log23Convergent (i+1)).2) :
    let (p,q) := log23Convergent i
    max (2^p) (3^q) * N^cs.length < min (2^p) (3^q) * (N+1)^cs.length := by
  have hc := (hp.eliahou_bounds hne hN floor).1
  have h := log23_best_approximation i hi (A := circuitSteps cs)
    (lt_of_lt_of_le (List.length_pos_iff.mpr hne) hp.count_bounds.1) hk
  rw [MultiplicativeErrorLE, max_eq_left hc.le, min_eq_right hc.le] at h
  have lo := Nat.mul_le_mul_right (N^cs.length) h
  have up := hp.circuit_ratio_bound hne hN floor
  have hm : 0 < min (2^(log23Convergent i).1) (3^(log23Convergent i).2) :=
    lt_min (by positivity) (by positivity)
  have tail := Nat.mul_lt_mul_of_pos_left up hm
  apply Nat.lt_of_mul_lt_mul_right (a := 3^circuitOdds cs)
  calc
    _ = (max _ _ * 3^circuitOdds cs) * N^cs.length := by ac_rfl
    _ ≤ _ := lo
    _ = _ := mul_assoc _ _ _
    _ < _ := tail
    _ = _ := by ac_rfl

private theorem append_circuit_path {x y z : ℕ} {a b : List Circuit}
    (ha : CircuitPath x a y) (hb : CircuitPath y b z) : CircuitPath x (a ++ b) z := by
  induction ha with
  | nil => exact hb
  | cons fit _ ih => exact .cons fit (ih hb)

private theorem split_at_valley {x y v : ℕ} {cs : List Circuit} (hp : CircuitPath x cs y)
    (hv : v ∈ circuitValleys x cs) :
    ∃ a b : List Circuit, cs = a ++ b ∧ CircuitPath x a v ∧ CircuitPath v b y := by
  induction hp with
  | nil => simp [circuitValleys] at hv
  | @cons x y z c cs fit path ih =>
    simp only [circuitValleys, fit.next_eq, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨[], c::cs, rfl, .nil _, .cons fit path⟩
    · obtain ⟨a,b,rfl,ha,hb⟩ := ih hv
      exact ⟨c::a, b, rfl, .cons fit ha, hb⟩

private theorem weight_five {m : ℕ} (hm : m ≤ 5) : circuitChainWeight 8 5 m ≤ 16 * 5^m := by
  interval_cases m <;> decide

/-- Rotate the closed circuit at each valley. With at most five maximal circuits,
the 8/5 upper slope bracket gives a height floor 2^B−1 there as soon as K ≥ 16B. -/
theorem five_circuit_valley_floor {x B : ℕ} {cs : List Circuit} (hp : CircuitPath x cs x)
    (hm : cs.length ≤ 5) (hK : 16*B ≤ circuitOdds cs) :
    ∀ v ∈ circuitValleys x cs, 2^B ≤ v+1 := by
  intro v hv
  obtain ⟨a,b,rfl,ha,hb⟩ := split_at_valley hp hv
  have path := append_circuit_path hb ha
  have ho : circuitOdds (b++a) = circuitOdds (a++b) := by simp [circuitOdds, Nat.add_comm]
  have hl : (b++a).length ≤ 5 := by simpa only [List.length_append, add_comm] using hm
  let m := (b++a).length
  have hc := path.rise_chain_bound (p:=8) (q:=5) (by decide) (by decide)
  rw [ho] at hc
  have h : (2^B)^(16*5^m) ≤ (v+1)^(16*5^m) := by
    rw [← pow_mul, ← mul_assoc, Nat.mul_comm B 16]
    exact (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right (5^m) hK)).trans
      (hc.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (weight_five hl)))
  exact (Nat.pow_le_pow_iff_left (by positivity : 16*5^m ≠ 0)).mp h

private theorem five_stage_certificate (m : ℕ) (hm : m ≤ 5) :
    ¬ max (2^1054) (3^665) * (524287:ℕ)^m <
        min (2^1054) (3^665) * (524287+1)^m := by
  interval_cases m <;> decide +kernel

private theorem first_valley_odd {x y : ℕ} {cs : List Circuit}
    (hp : CircuitPath x cs y) (hne : cs ≠ []) : x%2=1 := by
  cases hp with
  | nil => contradiction
  | @cons x y z c cs fit _ =>
    obtain ⟨a, hr, _, hx, _, _⟩ := fit
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    rw [hk, pow_succ] at hx
    have even : 2 ∣ x+1 := ⟨2^k * a, by rw [hx]; ac_rfl⟩
    omega

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 8192 in
/-- The cutoff extends to all closed paths with one through five maximal circuits.
The circuit list may start at any valley and may repeat a shorter period. -/
theorem five_circuit_lower_bound {x : ℕ} {cs : List Circuit} (hp : CircuitPath x cs x)
    (hne : cs ≠ []) (hm : cs.length ≤ 5) (nontrivial : x ≠ 1) :
    twoCircuitQ < circuitOdds cs := by
  have ho := first_valley_odd hp hne
  have hk : 306 ≤ circuitOdds cs := by
    by_contra! small
    have := circuit_short_305 hp hne (by omega) (by omega)
    omega
  have floor₁ := five_circuit_valley_floor (B := 19) hp hm (by omega)
  have hnext : 15601 ≤ circuitOdds cs := by
    by_contra! small
    have row := circuit_cf_height_filter (N := 524287) hp hne (by decide)
      (fun v hv => by have h := floor₁ v hv; omega) 8 (by decide)
      (by change circuitOdds cs < 15601; exact small)
    exact five_stage_certificate cs.length hm row
  have floor₂ := five_circuit_valley_floor (B := 104) hp hm (by omega)
  have hb := circuit_log_gap (N := 2^103) hp hne (by positivity)
    (fun v hv => by have h := floor₂ v hv; omega)
  apply denominator_exclusion (p := twoCircuitP) (S := circuitSteps cs) (by decide +kernel)
    (by omega) hb.1 _ twoCircuit_calibration.1 twoCircuit_calibration.2
  have hmR : (cs.length : ℝ) ≤ 5 := by exact_mod_cast hm
  have denom : 0 < (2:ℝ)^103 := by positivity
  have bound : (cs.length : ℝ) / (2:ℝ)^103 ≤ 2 / (2:ℝ)^101 := by
    apply (div_le_div_iff₀ denom (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_right hmR (by positivity : (0:ℝ) ≤ 2^101)]
  exact hb.2.2.trans_le (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using bound)

theorem five_circuit_exclusion {x : ℕ} {cs : List Circuit} (hp : CircuitPath x cs x)
    (hne : cs ≠ []) (hm : cs.length ≤ 5) (hk : circuitOdds cs ≤ twoCircuitQ) : x = 1 := by
  by_contra hx
  exact (not_lt_of_ge hk) (five_circuit_lower_bound hp hne hm hx)

/-! ## Kernel axiom audit -/

#print axioms scaled_future_residue
#print axioms futureResidue_spec
#print axioms scaled_past_residue
#print axioms pastResidue_spec
#print axioms twoSided_crt_residue
#print axioms firstLift_le_of_mem
#print axioms firstLift_iff
#print axioms twoSided_crt_interval_necessity
#print axioms firstLift_le_of_width
#print axioms rational_band_exclusion
#print axioms rational_interval_exclusion
#print axioms rational_precision_witness
#print axioms scaled_twoSided_crt
#print axioms syrOffset_lt_envelope
#print axioms fullWord_forces_integral
#print axioms fullWord_below_phase
#print axioms syrOffset_positive_envelope
#print axioms three_eighths_envelope
#print axioms cyclic_suffix_affine
#print axioms shortPast_fullFuture_forces_integral
#print axioms count_window_exclusion
#print axioms ghost_15601_minimum_excluded
#print axioms ghost_79335_minimum_excluded
#print axioms parity_least_lift
#print axioms riseHeightCheck_iff
#print axioms multiRise_height_bound
#print axioms multiRise_of_least_lifts
#print axioms riseHeightCheck_mono
#print axioms multiRise_take_bound
#print axioms height_ladder_six
#print axioms height_ladder_eight
#print axioms height_ladder_ten
#print axioms height_ladder_twelve
#print axioms exact_rise_maxima_6
#print axioms exact_rise_maxima_8
#print axioms exact_rise_maxima_10
#print axioms exact_rise_maxima_12
#print axioms eliahou_log_ratio
#print axioms circuit_log_gap
#print axioms hercher_doubled_log
#print axioms hercher_strict_log
#print axioms valley_log_update
#print axioms multiRise_log_height
#print axioms hercher_log_chain
#print axioms checkpoint_chain_bound
#print axioms oddRise_saturates_hercher
#print axioms oddRise_successor_rise_one
#print axioms denominator_exclusion
#print axioms circuit_short_305
#print axioms two_circuit_lower_bound
#print axioms two_circuit_exclusion
#print axioms linearForm_chain_filter
#print axioms circuit_cf_height_filter
#print axioms five_circuit_valley_floor
#print axioms five_circuit_lower_bound
#print axioms five_circuit_exclusion

end Collatz.Wave3.TwoSidedCycles
