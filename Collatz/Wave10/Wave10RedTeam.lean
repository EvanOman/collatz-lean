import Collatz.Wave9.Wave9RedTeam
import Mathlib.NumberTheory.Padics.PadicIntegers

/-! # Wave 10D. `3n-1` against the ergodic routes, and the sign barriers of the
`2`-adic and base-six pictures

* `Irreducible`: the residue graphs of `3n-1` are root irreducible at every modulus and
  strongly connected at every modulus prime to three. Self-contained.
* `MinusKL`: the Krasikov–Lagarias exponent `21/25` for `3n-1` at every positive target prime
  to three. The T9 certificate is read at the mirrored residue; the unfavourable offset is
  paid by the rounding slack of T9's rows and a bounded potential.
* `Seal`: the joint statements, the conditional seal, and the exact form of the one missing
  statement (Tao's theorem on the negative half-line).
* `BaseSix`: both maps are one carry-free bulk rule with different boundary cells; no
  boundary-blind observable is a Lyapunov function; right windows are sign blind.
* `TwoAdic`: unit dilations of `ℤ₂` conjugate every `3x+d` with `d` odd to `3x+1`, with the
  transfer operators; the sign involution is the case `u = -1`.
-/

namespace Collatz.Wave10.RedTeam.Irreducible

open Collatz.Wave1.AdversarialBarriers (minusControl)

/-- An edge of the residue graph modulo `M` (the Wave 10B definition, restated). -/
def ResEdge (T : ℕ → ℕ) (M : ℕ) (r r' : ZMod M) : Prop :=
  ∃ n : ℕ, 0 < n ∧ (n : ZMod M) = r ∧ (T n : ZMod M) = r'

/-- A set of residues closed under the edges of the residue graph. -/
def ResClosed (T : ℕ → ℕ) (M : ℕ) (R : Set (ZMod M)) : Prop :=
  ∀ r r', r ∈ R → ResEdge T M r r' → r' ∈ R

/-- Every nonempty closed set of residues, at every modulus, contains the class of one. -/
def RootIrreducible (T : ℕ → ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → ∀ R : Set (ZMod M), R.Nonempty → ResClosed T M R → (1 : ZMod M) ∈ R

/-- In a finite monoid some positive power of every element is idempotent. -/
theorem exists_idempotent_power {α : Type*} [Monoid α] [Finite α] (x : α) :
    ∃ K : ℕ, 0 < K ∧ x ^ K * x ^ K = x ^ K := by
  obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => x ^ n)
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm h.symm (by omega)
  have h' : x ^ a = x ^ b := h
  have key : ∀ t : ℕ, x ^ (a + t * (b - a)) = x ^ a := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.succ_mul, ← add_assoc, pow_add, ih, ← pow_add, show a + (b - a) = b by omega, h']
  refine ⟨(a + 1) * (b - a), Nat.mul_pos (by omega) (by omega), ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, (a + 1) * (b - a) = a + c :=
    ⟨(a + 1) * (b - a) - a, by
      have : a + 1 ≤ (a + 1) * (b - a) := Nat.le_mul_of_pos_right _ (by omega)
      omega⟩
  rw [← pow_add]
  nth_rewrite 1 [hc]
  rw [show a + c + (a + 1) * (b - a) = a + (a + 1) * (b - a) + c by ring, pow_add, key, ← pow_add,
    ← hc]

/-- The finite-ring core. In `ZMod m` with `2u = 1`, let a set be closed under
`z ↦ (3/2) z`, `z ↦ 2z + 1` and `z ↦ (z - 1)/2`. Some idempotent power `E` of `3/2` maps the
set into itself, and on the image of `E` the set is closed under translation by `E/2`. -/
private theorem moves_core {m : ℕ} [NeZero m] (u : ZMod m) (hu : 2 * u = 1) (Z : Set (ZMod m))
    (hG : ∀ z ∈ Z, 3 * u * z ∈ Z) (hA : ∀ z ∈ Z, 2 * z + 1 ∈ Z)
    (hH : ∀ z ∈ Z, u * (z - 1) ∈ Z) :
    ∃ (K : ℕ) (E : ZMod m), E = (3 * u) ^ K ∧ E * E = E ∧ (∀ z ∈ Z, E * z ∈ Z) ∧
      ∀ z0 ∈ Z, ∀ j : ℕ, ∃ z ∈ Z, E * z = E * z0 + j * (E * u) := by
  have hGk : ∀ k : ℕ, ∀ z ∈ Z, (3 * u) ^ k * z ∈ Z := by
    intro k
    induction k with
    | zero => intro z hz; simpa using hz
    | succ k ih =>
      intro z hz
      have := hG _ (ih z hz)
      rwa [← mul_assoc, ← pow_succ'] at this
  obtain ⟨K, hK, hE⟩ := exists_idempotent_power (3 * u)
  obtain ⟨J, rfl⟩ : ∃ J, K = J + 1 := ⟨K - 1, by omega⟩
  refine ⟨J + 1, (3 * u) ^ (J + 1), rfl, hE, hGk (J + 1), fun z0 hz0 j => ?_⟩
  set E := (3 * u) ^ (J + 1) with hEdef
  have hτ : ∀ z ∈ Z, E * (z - 1) + 3 * u ∈ Z := by
    intro z hz
    have h4 := hG _ (hA _ (hGk J _ (hH z hz)))
    have e : E * (z - 1) + 3 * u = 3 * u * (2 * ((3 * u) ^ J * (u * (z - 1))) + 1) := by
      rw [hEdef, pow_succ]
      linear_combination (-(3 * u * (3 * u) ^ J * (z - 1))) * hu
    rw [e]
    exact h4
  induction j with
  | zero => exact ⟨z0, hz0, by simp⟩
  | succ j ih =>
    obtain ⟨z, hz, e⟩ := ih
    refine ⟨_, hτ z hz, ?_⟩
    push_cast
    linear_combination (z - 1) * hE + E * hu + e

/-- A nonempty set closed under the three moves contains zero. -/
theorem zero_mem_of_moves {m : ℕ} [NeZero m] (u : ZMod m) (hu : 2 * u = 1) (Z : Set (ZMod m))
    (hne : Z.Nonempty) (hG : ∀ z ∈ Z, 3 * u * z ∈ Z) (hA : ∀ z ∈ Z, 2 * z + 1 ∈ Z)
    (hH : ∀ z ∈ Z, u * (z - 1) ∈ Z) : (0 : ZMod m) ∈ Z := by
  obtain ⟨z0, hz0⟩ := hne
  obtain ⟨-, E, -, -, hEZ, hstep⟩ := moves_core u hu Z hG hA hH
  obtain ⟨z, hz, e⟩ := hstep z0 hz0 (-(2 * z0)).val
  rw [ZMod.natCast_zmod_val] at e
  have h0 : E * z = 0 := by linear_combination e - (E * z0) * hu
  have := hEZ z hz
  rwa [h0] at this

/-- When three is a unit the set is everything. -/
theorem univ_of_moves {m : ℕ} [NeZero m] (u : ZMod m) (hu : 2 * u = 1)
    (h3 : IsUnit (3 : ZMod m)) (Z : Set (ZMod m)) (hne : Z.Nonempty)
    (hG : ∀ z ∈ Z, 3 * u * z ∈ Z) (hA : ∀ z ∈ Z, 2 * z + 1 ∈ Z)
    (hH : ∀ z ∈ Z, u * (z - 1) ∈ Z) : Z = Set.univ := by
  obtain ⟨z0, hz0⟩ := hne
  obtain ⟨K, E, hEK, hE, -, hstep⟩ := moves_core u hu Z hG hA hH
  have huu : IsUnit u := IsUnit.of_mul_eq_one 2 (by rw [mul_comm]; exact hu)
  have hEu : IsUnit E := hEK ▸ (h3.mul huu).pow K
  have hE1 : E = 1 := hEu.mul_left_cancel (by rw [hE, mul_one])
  refine Set.eq_univ_of_forall fun t => ?_
  obtain ⟨z, hz, e⟩ := hstep z0 hz0 (2 * (t - z0)).val
  rw [ZMod.natCast_zmod_val, hE1] at e
  have : z = t := by linear_combination e + (t - z0) * hu
  exact this ▸ hz

private theorem minus_two_mul (n : ℕ) : minusControl (2 * n) = n := by simp [minusControl]

private theorem minus_odd {n : ℕ} (h : n % 2 = 1) : minusControl n = 3 * n - 1 := by
  simp [minusControl, h]

/-- Positive members of a residue class. -/
def Cls (S : Set ℕ) (c N : ℕ) : Prop := ∀ x, 0 < x → x ≡ c [MOD N] → x ∈ S

/-- The forced first steps remove the binary part of a modulus. -/
theorem strip_binary {S : Set ℕ} (fwd : ∀ n, 0 < n → n ∈ S → minusControl n ∈ S) (e : ℕ) :
    ∀ c N : ℕ, Cls S c (2 ^ e * N) → ∃ c' a, Cls S c' (3 ^ a * N) := by
  induction e with
  | zero => intro c N h; exact ⟨c, 0, by simpa using h⟩
  | succ e ih =>
    intro c N h
    rcases Nat.mod_two_eq_zero_or_one c with hc | hc
    · refine ih (c / 2) N fun x hx hm => ?_
      have h2 := hm.mul_left' 2
      rw [show 2 * (c / 2) = c by omega, show 2 * (2 ^ e * N) = 2 ^ (e + 1) * N by ring] at h2
      have := fwd (2 * x) (by omega) (h (2 * x) (by omega) h2)
      rwa [minus_two_mul] at this
    · have key : Cls S ((3 * c - 1) / 2) (2 ^ e * (3 * N)) := fun x hx hm => by
        have h2 := (hm.mul_left' 2).add_right 1
        rw [show 2 * ((3 * c - 1) / 2) + 1 = 3 * c by omega,
          show 2 * (2 ^ e * (3 * N)) = 3 * (2 ^ (e + 1) * N) by ring] at h2
        have h3 : (2 * x + 1) % 3 = 0 := by
          have := h2.of_dvd (Dvd.intro _ rfl)
          unfold Nat.ModEq at this
          omega
        obtain ⟨w, hw⟩ : ∃ w, 2 * x + 1 = 3 * w := ⟨(2 * x + 1) / 3, by omega⟩
        rw [hw] at h2
        have hwc := Nat.ModEq.mul_left_cancel' (by norm_num : (3 : ℕ) ≠ 0) h2
        have h1 := fwd w (by omega) (h w (by omega) hwc)
        rw [minus_odd (by omega), show 3 * w - 1 = 2 * x by omega] at h1
        have := fwd (2 * x) (by omega) h1
        rwa [minus_two_mul] at this
      obtain ⟨c', a, h'⟩ := ih _ _ key
      exact ⟨c', a + 1, by rwa [show 3 ^ (a + 1) * N = 3 ^ a * (3 * N) by ring]⟩

/-- A common solution of two congruences whose moduli share exactly the odd factor `m`. -/
private theorem crt_pos {e m t : ℕ} (hm : 0 < m) (ht : Nat.Coprime (2 ^ e) t) (ht0 : 0 < t)
    {a b : ℕ} (h : a ≡ b [MOD m]) :
    ∃ k, 0 < k ∧ k ≡ a [MOD 2 ^ e * m] ∧ k ≡ b [MOD t * m] := by
  have hg : Nat.gcd (2 ^ e * m) (t * m) = m := by rw [Nat.gcd_mul_right, ht, one_mul]
  obtain ⟨k, h1, h2⟩ := Nat.chineseRemainder' (n := 2 ^ e * m) (m := t * m) (a := a) (b := b)
    (by rw [hg]; exact h)
  have z1 : (2 ^ e * m) * (t * m) ≡ 0 [MOD 2 ^ e * m] :=
    Nat.modEq_zero_iff_dvd.mpr (Dvd.intro (t * m) rfl)
  have z2 : (2 ^ e * m) * (t * m) ≡ 0 [MOD t * m] :=
    Nat.modEq_zero_iff_dvd.mpr (Dvd.intro_left (2 ^ e * m) rfl)
  exact ⟨k + (2 ^ e * m) * (t * m), by positivity, by simpa using h1.add z1,
    by simpa using h2.add z2⟩

/-- The reduction of a closed residue set of `3n-1` to the finite-ring core. The binary
part of the modulus is stripped by forced steps, the modulus is collapsed back by
periodicity, and the classes of the odd part lying wholly in the set are closed under the
three moves. -/
private theorem minus_moves {M : ℕ} (hM : 0 < M) {R : Set (ZMod M)}
    (hne : R.Nonempty) (hR : ResClosed minusControl M R) :
    ∃ (m : ℕ) (u : ZMod m) (Z : Set (ZMod m)), m ∣ M ∧ 0 < m ∧ 2 * u = 1 ∧ Z.Nonempty ∧
      (∀ z ∈ Z, 3 * u * z ∈ Z) ∧ (∀ z ∈ Z, 2 * z + 1 ∈ Z) ∧ (∀ z ∈ Z, u * (z - 1) ∈ Z) ∧
      ∀ z ∈ Z, ∀ n : ℕ, 0 < n → (n : ZMod m) = z + 1 → (n : ZMod M) ∈ R := by
  have : NeZero M := ⟨hM.ne'⟩
  let S : Set ℕ := {n | (n : ZMod M) ∈ R}
  have fwd : ∀ n, 0 < n → n ∈ S → minusControl n ∈ S := fun n hn h => hR _ _ h ⟨n, hn, rfl, rfl⟩
  have per : ∀ a b : ℕ, a ≡ b [MOD M] → a ∈ S → b ∈ S := fun a b hab h => by
    have e : (a : ZMod M) = b := (ZMod.natCast_eq_natCast_iff a b M).mpr hab
    change (b : ZMod M) ∈ R
    rw [← e]
    exact h
  obtain ⟨e, m, hodd, hMe⟩ := Nat.exists_eq_two_pow_mul_odd hM.ne'
  have hm : 0 < m := hodd.pos
  have : NeZero m := ⟨hm.ne'⟩
  have hm2 : m % 2 = 1 := Nat.odd_iff.mp hodd
  -- one full class modulo the odd part
  obtain ⟨r0, hr0⟩ := hne
  have start : Cls S (r0.val + M) (2 ^ e * m) := fun x _ hx => by
    rw [← hMe] at hx
    refine per (r0.val + M) x hx.symm ?_
    change ((r0.val + M : ℕ) : ZMod M) ∈ R
    simpa using hr0
  obtain ⟨c, a, hc⟩ := strip_binary fwd e _ _ start
  have collapse : ∀ {t c : ℕ}, 0 < t → Nat.Coprime (2 ^ e) t → Cls S c (t * m) → Cls S c m := by
    intro t c ht0 ht h x hx hxc
    obtain ⟨k, hk0, hk1, hk2⟩ := crt_pos hm ht ht0 hxc
    rw [← hMe] at hk1
    exact per k x hk1 (h k hk0 hk2)
  have hc' : Cls S c m := collapse (by positivity) (Nat.Coprime.pow e a (by norm_num)) hc
  -- the residues of the odd part whose whole class lies in `S`
  let Xs : Set (ZMod m) := {x | ∀ n : ℕ, 0 < n → (n : ZMod m) = x → n ∈ S}
  have hXc : (c : ZMod m) ∈ Xs := fun n hn h =>
    hc' n hn ((ZMod.natCast_eq_natCast_iff n c m).mp h)
  let u : ZMod m := ((m + 1) / 2 : ℕ)
  have hu : 2 * u = 1 := by
    have h1 : (2 : ZMod m) * u = ((2 * ((m + 1) / 2) : ℕ) : ZMod m) := by simp [u]
    rw [h1, show 2 * ((m + 1) / 2) = m + 1 by omega]
    simp
  have hHx : ∀ x ∈ Xs, u * x ∈ Xs := fun x hx n hn h => by
    have h2 : ((2 * n : ℕ) : ZMod m) = x := by
      push_cast
      rw [h]
      linear_combination x * hu
    have := fwd (2 * n) (by omega) (hx (2 * n) (by omega) h2)
    rwa [minus_two_mul] at this
  have hGx : ∀ x ∈ Xs, u * (3 * x - 1) ∈ Xs := fun x hx n hn h => by
    -- an odd positive representative of `x`
    obtain ⟨xt, hxt0, hxt1, hxt⟩ : ∃ xt : ℕ, 0 < xt ∧ xt % 2 = 1 ∧ (xt : ZMod m) = x := by
      rcases Nat.mod_two_eq_zero_or_one x.val with h0 | h1
      · exact ⟨x.val + m, by omega, by omega, by simp⟩
      · exact ⟨x.val, by omega, h1, by simp⟩
    obtain ⟨y0, hy0⟩ : ∃ y0, 2 * y0 + 1 = 3 * xt := ⟨(3 * xt - 1) / 2, by omega⟩
    have hy : (y0 : ZMod m) = u * (3 * x - 1) := by
      have h1 : (2 : ZMod m) * y0 + 1 = 3 * x := by
        rw [← hxt]
        exact_mod_cast congrArg (Nat.cast : ℕ → ZMod m) hy0
      linear_combination u * h1 - (y0 : ZMod m) * hu
    have hny : n ≡ y0 [MOD m] := (ZMod.natCast_eq_natCast_iff n y0 m).mp (h.trans hy.symm)
    obtain ⟨k, hk0, hk1, hk2⟩ := crt_pos (e := e) (t := 3) hm
      (Nat.Coprime.pow_left e (by norm_num)) (by norm_num) hny
    have h2 := (hk2.mul_left 2).add_right 1
    rw [hy0] at h2
    have h3 : (2 * k + 1) % 3 = 0 := by
      have := h2.of_dvd (Dvd.intro _ rfl)
      unfold Nat.ModEq at this
      omega
    obtain ⟨w, hw⟩ : ∃ w, 2 * k + 1 = 3 * w := ⟨(2 * k + 1) / 3, by omega⟩
    rw [hw] at h2
    have hwx := Nat.ModEq.mul_left_cancel' (by norm_num : (3 : ℕ) ≠ 0) h2
    have hwS : w ∈ S := hx w (by omega)
      (((ZMod.natCast_eq_natCast_iff w xt m).mpr hwx).trans hxt)
    have h1 := fwd w (by omega) hwS
    rw [minus_odd (by omega), show 3 * w - 1 = 2 * k by omega] at h1
    have hk : k ∈ S := by
      have := fwd (2 * k) (by omega) h1
      rwa [minus_two_mul] at this
    rw [← hMe] at hk1
    exact per k n hk1 hk
  have hHk : ∀ j : ℕ, ∀ x ∈ Xs, u ^ j * x ∈ Xs := by
    intro j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih =>
      intro x hx
      have := hHx _ (ih x hx)
      rwa [← mul_assoc, ← pow_succ'] at this
  have hDx : ∀ x ∈ Xs, 2 * x ∈ Xs := fun x hx => by
    let U : (ZMod m)ˣ := Units.mkOfMulEqOne u 2 (by rw [mul_comm]; exact hu)
    have hφ : u ^ Nat.totient m = 1 := by
      have h := congrArg Units.val (ZMod.pow_totient U)
      rwa [Units.val_pow_eq_pow_val, Units.val_one] at h
    obtain ⟨p, hp⟩ : ∃ p, Nat.totient m = p + 1 := ⟨Nat.totient m - 1, by
      have := Nat.totient_pos.mpr hm
      omega⟩
    rw [hp, pow_succ] at hφ
    have e2 : (2 : ZMod m) = u ^ p := by linear_combination (u ^ p) * hu - 2 * hφ
    rw [e2]
    exact hHk p x hx
  let Z : Set (ZMod m) := {z | z + 1 ∈ Xs}
  refine ⟨m, u, Z, ⟨2 ^ e, by rw [hMe]; ring⟩, hm, hu, ⟨(c : ZMod m) - 1, by simpa [Z] using hXc⟩,
    ?_, ?_, ?_, fun z hz n hn h => hz n hn h⟩
  · intro z hz
    have := hGx _ hz
    have e : 3 * u * z + 1 = u * (3 * (z + 1) - 1) := by linear_combination -hu
    change 3 * u * z + 1 ∈ Xs
    rwa [e]
  · intro z hz
    have := hDx _ hz
    change 2 * z + 1 + 1 ∈ Xs
    rwa [show 2 * z + 1 + 1 = 2 * (z + 1) by ring]
  · intro z hz
    have := hHx _ hz
    have e : u * (z - 1) + 1 = u * (z + 1) := by linear_combination -hu
    change u * (z - 1) + 1 ∈ Xs
    rwa [e]

/-- **Every nonempty closed residue set of `3n-1` contains the class of one.** The proof is
self-contained and does not pass through the frozen map. -/
theorem minus_closed_contains_one {M : ℕ} (hM : 0 < M) {R : Set (ZMod M)}
    (hne : R.Nonempty) (hR : ResClosed minusControl M R) : (1 : ZMod M) ∈ R := by
  obtain ⟨m, u, Z, -, hm, hu, hZ, hG, hA, hH, hback⟩ := minus_moves hM hne hR
  have : NeZero m := ⟨hm.ne'⟩
  have h0 := zero_mem_of_moves u hu Z hZ hG hA hH
  simpa using hback 0 h0 1 (by norm_num) (by simp)

/-- **Strong connectivity away from three.** When three does not divide the modulus, the
residue graph of `3n-1` has no proper nonempty closed set. -/
theorem minus_closed_eq_univ {M : ℕ} (hM : 0 < M) (h3 : ¬ 3 ∣ M) {R : Set (ZMod M)}
    (hne : R.Nonempty) (hR : ResClosed minusControl M R) : R = Set.univ := by
  obtain ⟨m, u, Z, hmM, hm, hu, hZ, hG, hA, hH, hback⟩ := minus_moves hM hne hR
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero M := ⟨hM.ne'⟩
  have h3u : IsUnit (3 : ZMod m) := by
    have hc : Nat.Coprime 3 m :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr fun h => h3 (h.trans hmM)
    simpa using (ZMod.isUnit_iff_coprime 3 m).mpr hc
  have hU := univ_of_moves u hu h3u Z hZ hG hA hH
  refine Set.eq_univ_of_forall fun r => ?_
  have := hback (((r.val + M : ℕ) : ZMod m) - 1) (hU ▸ Set.mem_univ _) (r.val + M) (by omega)
    (by ring)
  simpa using this

/-- The class of three modulo nine is not reachable from the class of one: when three
divides the modulus the classes prime to three are closed, exactly as for the frozen map. -/
theorem minus_nonmultiples_closed {M : ℕ} (h3 : 3 ∣ M) :
    ResClosed minusControl M {r | ∃ t : ℕ, ¬ 3 ∣ t ∧ (t : ZMod M) = r} ∧
    (0 : ZMod M) ∉ {r : ZMod M | ∃ t : ℕ, ¬ 3 ∣ t ∧ (t : ZMod M) = r} := by
  constructor
  · rintro r r' ⟨t, ht, rfl⟩ ⟨n, hn0, hn, rfl⟩
    refine ⟨minusControl n, fun hdiv => ht ?_, rfl⟩
    have hmod := ((ZMod.natCast_eq_natCast_iff n t M).mp hn).of_dvd h3
    have hn3 : ¬ 3 ∣ n → ¬ 3 ∣ minusControl n := fun h => by
      unfold minusControl
      split <;> omega
    by_contra htn
    have : ¬ 3 ∣ n := fun h => htn
      (Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))
    exact hn3 this hdiv
  · rintro ⟨t, ht, h0⟩
    exact ht (h3.trans ((ZMod.natCast_eq_zero_iff t M).mp h0))

theorem minus_root_irreducible : RootIrreducible minusControl :=
  fun _ hM _ hne hR => minus_closed_contains_one hM hne hR

end Collatz.Wave10.RedTeam.Irreducible

namespace Collatz.Wave10.RedTeam.MinusKL

open Finset Collatz.Theory Collatz.Wave6.RedTeam Collatz.Wave9.RedTeam.Joint
open Collatz.Wave1.AdversarialBarriers (minusControl)

open Lean Elab Term in
/-- A reference to a private constant of the T9 module. Only the integer row inequality
and the definitional shape of its weight table are used. -/
local elab "t9% " id:ident : term => do
  let n := mkPrivateNameCore `Collatz.Theory.KrasikovLagariasLP (`Collatz.Theory ++ id.getId)
  mkConstWithLevelParams n

/-- The T9 weight of the mirrored residue: `531440 = 3^12 - 1 ≡ -1 (mod 3^12)`. -/
noncomputable def mirrorWeight (a : ℕ) : ℝ := klHighCertificate.weight (531440 * a)

/-- The T9 integer weights are periodic modulo `3^11`. -/
private theorem row_congr {x y : ℕ} (h : x / 3 % 59049 = y / 3 % 59049) :
    (t9% rowWeight) x = (t9% rowWeight) y := by
  show (t9% weightAt) (x / 3) + 1 = (t9% weightAt) (y / 3) + 1
  congr 1
  show (t9% getDigit) ((t9% page) ((x / 3 % 59049) / 729)) ((x / 3 % 59049) % 729) =
    (t9% getDigit) ((t9% page) ((y / 3 % 59049) / 729)) ((y / 3 % 59049) % 729)
  rw [h]

private theorem weight_eq (x : ℕ) :
    klHighCertificate.weight x = (((t9% rowWeight) x : ℕ) : ℝ) := rfl

theorem mirrorWeight_pos {a : ℕ} (ha : a % 3 = 1) : 0 < mirrorWeight a :=
  klHighCertificate.pos _ (by omega)

theorem mirrorWeight_le {a : ℕ} (ha : a % 3 = 1) : mirrorWeight a ≤ 65536 :=
  klHighCertificate.bounded _ (by omega)

/-- The arithmetic of the mirror `a ↦ (3^12 - 1) a`: it carries the two children of the
`3n-1` tree to the two children of the `3n+1` tree, up to multiples of `3^11`. -/
private theorem mirror_arith {a : ℕ} (ha : a % 3 = 1) :
    531440 * a % 3 = 2 ∧ 4 * (531440 * a) = 531440 * (4 * a) ∧
    (531440 * a % 9 = 5 ↔ a % 9 = 4) ∧ (531440 * a % 9 = 2 ↔ a % 9 = 7) ∧
    (a % 9 ≠ 4 → klDividedChild (531440 * a) / 3 % 59049 =
      531440 * signedSide a / 3 % 59049) := by
  have e3 : 531440 * a % 3 = 2 := by omega
  have e4 : 4 * (531440 * a) = 531440 * (4 * a) := by ring
  have key : 531440 * a % 9 = 8 * (a % 9) % 9 := by rw [Nat.mul_mod]
  have e5 : 531440 * a % 9 = 5 ↔ a % 9 = 4 := by rw [key]; omega
  have e2 : 531440 * a % 9 = 2 ↔ a % 9 = 7 := by rw [key]; omega
  refine ⟨e3, e4, e5, e2, fun h4 => ?_⟩
  by_cases h7 : a % 9 = 7
  · have h2 : 531440 * a % 9 = 2 := by omega
    simp only [klDividedChild, signedSide, h2, h7, ite_true]
    omega
  · have h2 : ¬ 531440 * a % 9 = 2 := by omega
    simp only [klDividedChild, signedSide, h2, h7, ite_false]
    omega

/-- **The T9 certificate, read at `-a`, is a certificate for the `3n-1` tree.** The rows are
the 59,049 rows of T9 with the same three rational coefficients. -/
theorem mirror_row {a : ℕ} (ha : a % 3 = 1) :
    10000 * mirrorWeight a ≤ 3120 * mirrorWeight (4 * a) +
      (if a % 9 = 4 then 0 else
        (if a % 9 = 7 then (7853 : ℝ) else 14057) * mirrorWeight (signedSide a)) := by
  obtain ⟨e3, e4, e5, e2, ec⟩ := mirror_arith ha
  unfold mirrorWeight
  rw [weight_eq, weight_eq, weight_eq]
  by_cases h4 : a % 9 = 4
  · have h5 := e5.mpr h4
    have h := (t9% liftedRow) (531440 * a) e3
    simp only [h5, ite_true, add_zero, e4] at h
    simp only [h4, ite_true, add_zero]
    exact_mod_cast h
  · have h5 : ¬ 531440 * a % 9 = 5 := fun h => h4 (e5.mp h)
    have hc := row_congr (ec h4)
    by_cases h7 : a % 9 = 7
    · have h2 := e2.mpr h7
      have h := (t9% liftedRow) (531440 * a) e3
      simp only [h2, ite_true, e4, hc] at h
      simp only [h7, ite_true]
      exact_mod_cast h
    · have h2 : ¬ 531440 * a % 9 = 2 := fun h => h7 (e2.mp h)
      have h := (t9% liftedRow) (531440 * a) e3
      simp only [h5, h2, ite_false, e4, hc] at h
      simp only [h4, h7, ite_false]
      exact_mod_cast h

/-! ### The grouped `3n-1` tree -/

private theorem mem_tree {a n : ℕ} {X : ℝ} :
    n ∈ signedTree a X ↔ (0 < n ∧ n ≤ ⌊X⌋₊) ∧ ∃ k : ℕ, (signedParent^[k]) n = a := by
  classical simp [signedTree]

private theorem tree_self {a : ℕ} {X : ℝ} (ha : 0 < a) (hx : (a : ℝ) ≤ X) : a ∈ signedTree a X :=
  mem_tree.2 ⟨⟨ha, Nat.le_floor hx⟩, 0, rfl⟩

private theorem tree_mono_child {a b : ℕ} {X : ℝ} (hp : signedParent b = a) :
    signedTree b X ⊆ signedTree a X := by
  intro n hn
  obtain ⟨hb, k, hk⟩ := mem_tree.1 hn
  exact mem_tree.2 ⟨hb, k + 1, by rw [Function.iterate_succ_apply', hk, hp]⟩

private theorem acyclic_child {a b : ℕ} (ha : signedAcyclic a) (hp : signedParent b = a) :
    signedAcyclic b := by
  intro k hk
  apply ha k
  rw [← hp, ← Function.iterate_succ_apply, Function.iterate_succ_apply' signedParent (k + 1), hk]

private theorem time_unique {a n i j : ℕ} (ha : signedAcyclic a)
    (hi : (signedParent^[i]) n = a) (hj : (signedParent^[j]) n = a) : i = j := by
  have noLater {k l : ℕ} (hkl : k < l) (hk : (signedParent^[k]) n = a)
      (hl : (signedParent^[l]) n = a) : False := by
    apply ha (l - k - 1)
    rw [← hk, ← Function.iterate_add_apply, show l - k - 1 + 1 + k = l by omega, hl, hk]
  rcases lt_trichotomy i j with h | h | h
  · exact (noLater h hi hj).elim
  · exact h
  · exact (noLater h hj hi).elim

private theorem tree_disjoint {a b c : ℕ} {X : ℝ} (ha : signedAcyclic a)
    (hb : signedParent b = a) (hc : signedParent c = a) (hne : b ≠ c) :
    Disjoint (signedTree b X) (signedTree c X) := by
  refine Finset.disjoint_left.2 fun _ hn hm => ?_
  obtain ⟨_, k, hk⟩ := mem_tree.1 hn
  obtain ⟨_, j, hj⟩ := mem_tree.1 hm
  have heq := time_unique ha
    ((Function.iterate_succ_apply' signedParent k _).trans ((congrArg signedParent hk).trans hb))
    ((Function.iterate_succ_apply' signedParent j _).trans ((congrArg signedParent hj).trans hc))
  exact hne (hk.symm.trans ((Nat.succ.inj heq) ▸ hj))

private theorem tree_card_lt {a b : ℕ} {X : ℝ} (ha : 0 < a) (hX : (a : ℝ) ≤ X)
    (hf : signedAcyclic a) (hb : signedParent b = a) :
    (signedTree b X).card < (signedTree a X).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨tree_mono_child hb, fun he => ?_⟩
  have hm := tree_self ha hX
  rw [← he] at hm
  obtain ⟨_, j, hj⟩ := mem_tree.1 hm
  exact hf j (by rw [Function.iterate_succ_apply', hj, hb])

private def kids (a : ℕ) : Finset ℕ := if a % 9 = 4 then {4 * a} else {4 * a, signedSide a}

private theorem parent_four (a : ℕ) : signedParent (4 * a) = a := by simp [signedParent]

private theorem side_spec {a : ℕ} (ha : a % 3 = 1) (h : a % 9 ≠ 4) :
    signedSide a % 3 = 1 ∧ signedParent (signedSide a) = a ∧ 4 * a ≠ signedSide a ∧
      signedSide a ≤ 4 * a := by
  unfold signedSide signedParent
  split <;> split_ifs <;> omega

private theorem kids_facts {a b : ℕ} (ha : a % 3 = 1) (hb : b ∈ kids a) :
    b % 3 = 1 ∧ signedParent b = a ∧ b ≤ 4 * a := by
  have main : (4 * a) % 3 = 1 ∧ signedParent (4 * a) = a ∧ 4 * a ≤ 4 * a :=
    ⟨by omega, parent_four a, le_rfl⟩
  by_cases h : a % 9 = 4
  · simp [kids, h] at hb
    exact hb ▸ main
  · simp [kids, h] at hb
    rcases hb with rfl | rfl
    · exact main
    · obtain ⟨h1, h2, _, h4⟩ := side_spec ha h
      exact ⟨h1, h2, h4⟩

private theorem kids_card {a : ℕ} (ha : a % 3 = 1) (hf : signedAcyclic a) (X : ℝ) :
    ∑ b ∈ kids a, ((signedTree b X).card : ℝ) ≤ (signedTree a X).card := by
  have hm := tree_mono_child (X := X) (parent_four a)
  by_cases h : a % 9 = 4
  · simp only [kids, h, ite_true, sum_singleton]
    exact_mod_cast Finset.card_le_card hm
  · obtain ⟨_, hp, hne, _⟩ := side_spec ha h
    have hs := tree_mono_child (X := X) hp
    have hu := Finset.card_le_card (Finset.union_subset hm hs)
    rw [Finset.card_union_of_disjoint (tree_disjoint hf (parent_four _) hp hne)] at hu
    simp [kids, h, hne]
    exact_mod_cast hu

/-! ### A bounded potential that pays for the offset `+1/2`

On the `3n+1` side the divided child `(2a-1)/3` lies below `2a/3`, which favours the count.
On the `3n-1` side it is `(2a+1)/3`, above `2a/3`. With the height `a+2` the loss is the
factor `(2a+7)/(2a+4)` at each divided edge. Above the threshold the rounding slack of T9's
coefficient `14057/10000 < (3/2)^(21/25)` absorbs it. Below the threshold each vertex is
charged once, to its descendants, and the tree of an acyclic root never repeats a vertex. -/

/-- The threshold above which the coefficient slack absorbs the offset. -/
@[irreducible] def threshold : ℕ := 100000

theorem threshold_eq : threshold = 100000 := by
  unfold threshold
  rfl

/-- The loss factor at a small vertex. -/
noncomputable def lam (s : ℕ) : ℝ := (2 * (s : ℝ) + 7) / (2 * s + 4)

open scoped Classical in
/-- The proper ancestors below the threshold. -/
noncomputable def smallAnc (b : ℕ) : Finset ℕ :=
  (range threshold).filter fun s => ∃ k : ℕ, (signedParent^[k + 1]) b = s

/-- The potential: the product of the loss factors of the small proper ancestors. -/
noncomputable def pot (b : ℕ) : ℝ := ∏ s ∈ smallAnc b, lam s

/-- A bound for every potential. -/
noncomputable def potCap : ℝ := ∏ s ∈ range threshold, lam s

private theorem one_le_lam (s : ℕ) : 1 ≤ lam s := by
  unfold lam
  rw [one_le_div (by positivity)]
  linarith

private theorem one_le_prod_lam (F : Finset ℕ) : 1 ≤ ∏ s ∈ F, lam s := by
  calc (1 : ℝ) = ∏ _s ∈ F, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun s _ => one_le_lam s

theorem one_le_pot (b : ℕ) : 1 ≤ pot b := one_le_prod_lam _

theorem pot_le_cap (b : ℕ) : pot b ≤ potCap := by
  classical
  unfold pot potCap smallAnc
  rw [← Finset.prod_filter_mul_prod_filter_not (range threshold)
    (fun s => ∃ k : ℕ, (signedParent^[k + 1]) b = s)]
  exact le_mul_of_one_le_right (zero_le_one.trans (one_le_prod_lam _)) (one_le_prod_lam _)

private theorem pot_child {a b : ℕ} (hf : signedAcyclic a) (hp : signedParent b = a) :
    pot b = pot a * (if a < threshold then lam a else 1) := by
  classical
  have hmem (s : ℕ) : (∃ k : ℕ, (signedParent^[k + 1]) b = s) ↔
      s = a ∨ ∃ k : ℕ, (signedParent^[k + 1]) a = s := by
    constructor
    · rintro ⟨k, hk⟩
      rw [Function.iterate_succ_apply, hp] at hk
      cases k with
      | zero => exact Or.inl hk.symm
      | succ k => exact Or.inr ⟨k, hk⟩
    · rintro (rfl | ⟨k, hk⟩)
      · exact ⟨0, by simpa using hp⟩
      · exact ⟨k + 1, by rw [Function.iterate_succ_apply, hp]; exact hk⟩
  have hnot : a ∉ smallAnc a := fun h => by
    obtain ⟨k, hk⟩ := (mem_filter.mp h).2
    exact hf k hk
  by_cases ha : a < threshold
  · have hset : smallAnc b = insert a (smallAnc a) := by
      ext s
      simp only [smallAnc, mem_filter, mem_range, mem_insert, hmem]
      constructor
      · rintro ⟨hs, h | h⟩
        · exact Or.inl h
        · exact Or.inr ⟨hs, h⟩
      · rintro (rfl | ⟨hs, h⟩)
        · exact ⟨ha, Or.inl rfl⟩
        · exact ⟨hs, Or.inr h⟩
    rw [pot, hset, Finset.prod_insert hnot, ite_eq_left ha, mul_comm]
    rfl
  · have hset : smallAnc b = smallAnc a := by
      ext s
      simp only [smallAnc, mem_filter, mem_range, hmem]
      constructor
      · rintro ⟨hs, h | h⟩
        · exact absurd (h ▸ hs) ha
        · exact ⟨hs, h⟩
      · rintro ⟨hs, h⟩
        exact ⟨hs, Or.inr h⟩
    rw [pot, hset, ite_eq_right ha, mul_one]
    rfl

/-- The corrected height of a vertex. -/
noncomputable def hgt (b : ℕ) : ℝ := ((b : ℝ) + 2) / pot b

private theorem pot_pos (b : ℕ) : 0 < pot b := zero_lt_one.trans_le (one_le_pot b)

private theorem hgt_pos (b : ℕ) : 0 < hgt b := div_pos (by positivity) (pot_pos b)

private theorem edge_four {a : ℕ} (hf : signedAcyclic a) : (1 / 4 : ℝ) * hgt (4 * a) ≤ hgt a := by
  have hc := pot_child hf (parent_four a)
  have hP := pot_pos a
  have hl : (1 : ℝ) ≤ (if a < threshold then lam a else 1) := by
    split
    · exact one_le_lam a
    · exact le_rfl
  have hle : pot a ≤ pot (4 * a) := by rw [hc]; exact le_mul_of_one_le_right hP.le hl
  unfold hgt
  rw [← mul_div_assoc, div_le_div_iff₀ (pot_pos _) hP]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ a + 1 / 2 by positivity)]

private theorem edge_double {a : ℕ} (ha : a % 3 = 1) (h7 : a % 9 = 7) (hf : signedAcyclic a) :
    (3 / 4 : ℝ) * hgt (signedSide a) ≤ hgt a := by
  obtain ⟨_, hp, _, _⟩ := side_spec ha (by omega)
  have hc := pot_child hf hp
  have hP := pot_pos a
  have hl : (1 : ℝ) ≤ (if a < threshold then lam a else 1) := by
    split
    · exact one_le_lam a
    · exact le_rfl
  have hle : pot a ≤ pot (signedSide a) := by rw [hc]; exact le_mul_of_one_le_right hP.le hl
  have hn : 3 * signedSide a = 4 * a + 2 := by simp only [signedSide, h7, ite_true]; omega
  have hr : (3 : ℝ) * (signedSide a : ℝ) = 4 * a + 2 := by exact_mod_cast hn
  unfold hgt
  rw [← mul_div_assoc, div_le_div_iff₀ (pot_pos _) hP]
  nlinarith [mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ a + 2 by positivity)]

private theorem edge_single {a : ℕ} (ha : a % 3 = 1) (h7 : a % 9 = 1) (hf : signedAcyclic a) :
    (300006 / 200007 : ℝ) * hgt (signedSide a) ≤ hgt a := by
  obtain ⟨_, hp, _, _⟩ := side_spec ha (by omega)
  have hc := pot_child hf hp
  have hP := pot_pos a
  have hn : 3 * signedSide a = 2 * a + 1 := by
    have h9 : ¬ a % 9 = 7 := by omega
    simp only [signedSide, h9, ite_false]; omega
  have hr : (3 : ℝ) * (signedSide a : ℝ) = 2 * a + 1 := by exact_mod_cast hn
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  unfold hgt
  rw [hc, ← mul_div_assoc]
  by_cases hs : a < threshold
  · rw [ite_eq_left hs, lam, div_le_div_iff₀ (by positivity) hP]
    have e : pot a * ((2 * (a : ℝ) + 7) / (2 * a + 4)) = pot a * (2 * a + 7) / (2 * a + 4) := by
      ring
    rw [e, mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hP.le (mul_nonneg (show (0 : ℝ) ≤ 2 * a + 7 by positivity)
      (show (0 : ℝ) ≤ 2 * a + 4 by positivity))]
  · rw [ite_eq_right hs, mul_one, div_le_div_iff_of_pos_right hP]
    have hA : (100000 : ℝ) ≤ a := by
      have h := Nat.le_of_not_lt hs
      rw [threshold_eq] at h
      exact_mod_cast h
    nlinarith

private theorem coefficients :
    (3120 / 10000 : ℝ) ≤ (1 / 4 : ℝ) ^ klHighExponent ∧
    (7853 / 10000 : ℝ) ≤ (3 / 4 : ℝ) ^ klHighExponent ∧
    (14057 / 10000 : ℝ) ≤ (300006 / 200007 : ℝ) ^ klHighExponent := by
  refine ⟨?_, ?_, ?_⟩ <;>
    apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0:ℝ) < 25)).1 <;>
    rw [← Real.rpow_mul (by norm_num)] <;> norm_num [klHighExponent]

private theorem transfer {γ X u v d q w : ℝ} (hg : 0 ≤ γ) (hX : 0 ≤ X) (hu : 0 < u) (hv : 0 < v)
    (hd : 0 ≤ d) (hq : q ≤ d ^ γ) (hw : 0 ≤ w) (hdv : d * v ≤ u) :
    q * w * (X / u) ^ γ ≤ w * (X / v) ^ γ := by
  have h1 : q * w * (X / u) ^ γ ≤ d ^ γ * w * (X / u) ^ γ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hw)
      (Real.rpow_nonneg (div_nonneg hX hu.le) γ)
  have h2 : d ^ γ * w * (X / u) ^ γ = w * (d * (X / u)) ^ γ := by
    rw [Real.mul_rpow hd (div_nonneg hX hu.le)]; ring
  rw [h2] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (mul_nonneg hd (div_nonneg hX hu.le)) ?_ hg) hw)
  rw [le_div_iff₀ hv, mul_assoc, div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ hu]
  nlinarith [mul_le_mul_of_nonneg_left hdv hX]

private theorem test_row {a : ℕ} (ha : a % 3 = 1) (hf : signedAcyclic a) (X : ℕ) :
    mirrorWeight a * ((X : ℝ) / hgt a) ^ klHighExponent ≤
      ∑ b ∈ kids a, mirrorWeight b * ((X : ℝ) / hgt b) ^ klHighExponent := by
  have hg := klHighExponent_pos.le
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  set t := ((X : ℝ) / hgt a) ^ klHighExponent with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg (div_nonneg hX (hgt_pos a).le) _
  have main := transfer hg hX (hgt_pos a) (hgt_pos (4 * a)) (by norm_num) coefficients.1
    (mirrorWeight_pos (a := 4 * a) (by omega)).le (edge_four hf)
  have row := mul_le_mul_of_nonneg_right (mirror_row ha) ht0
  by_cases h4 : a % 9 = 4
  · simp only [h4, ite_true, add_zero] at row
    simp only [kids, h4, ite_true, sum_singleton]
    nlinarith
  · simp only [h4, ite_false] at row
    obtain ⟨hm, _, hne, _⟩ := side_spec ha h4
    have hside : (if a % 9 = 7 then (7853 : ℝ) else 14057) / 10000 * mirrorWeight (signedSide a) * t ≤
        mirrorWeight (signedSide a) * ((X : ℝ) / hgt (signedSide a)) ^ klHighExponent := by
      by_cases h7 : a % 9 = 7
      · simp only [h7, ite_true]
        exact transfer hg hX (hgt_pos a) (hgt_pos _) (by norm_num) coefficients.2.1
          (mirrorWeight_pos hm).le (edge_double ha h7 hf)
      · simp only [h7, ite_false]
        exact transfer hg hX (hgt_pos a) (hgt_pos _) (by norm_num) coefficients.2.2
          (mirrorWeight_pos hm).le (edge_single ha (by omega) hf)
    simp only [kids, h4, ite_false, sum_insert (show 4 * a ∉ ({signedSide a} : Finset ℕ) by
      simpa using hne), sum_singleton]
    nlinarith

/-- **The tree bound with exponent `21/25` on the `3n-1` side.** -/
theorem signed_tree_lower_bound {a X : ℕ} (ha : a % 3 = 1) (hf : signedAcyclic a) (haX : a ≤ X) :
    mirrorWeight a * ((X : ℝ) / hgt a) ^ klHighExponent ≤
      (65536 * (4 * potCap) ^ klHighExponent) * (signedTree a X).card := by
  have hg := klHighExponent_pos.le
  have hcap : 1 ≤ potCap := one_le_prod_lam _
  let valid (b : ℕ) := b % 3 = 1 ∧ signedAcyclic b ∧ b ≤ X
  let scale : ℝ := 65536 * (4 * potCap) ^ klHighExponent
  have hscale : 0 ≤ scale := by positivity
  apply RetardedSystem.induction kids (fun _ b => b) (fun b => (signedTree b (X : ℝ)).card)
    valid (fun b => X < 4 * b) (fun b => scale * (signedTree b (X : ℝ)).card)
    (fun b => mirrorWeight b * ((X : ℝ) / hgt b) ^ klHighExponent) _ _ _ _ a ⟨ha, hf, haX⟩
  · rintro b ⟨hm, _, hbX⟩ h
    have hb : 0 < b := by omega
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have hX4 : (X : ℝ) ≤ 4 * b := by exact_mod_cast h.le
    have hr : (X : ℝ) / hgt b ≤ 4 * potCap := by
      unfold hgt
      rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [pot_le_cap b, pot_pos b, mul_le_mul hX4 (pot_le_cap b) (pot_pos b).le
        (by positivity : (0 : ℝ) ≤ 4 * b)]
    have hone : (1 : ℝ) ≤ (signedTree b (X : ℝ)).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨b, tree_self hb (by exact_mod_cast hbX)⟩
    exact (mul_le_mul (mirrorWeight_le hm)
      (Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg X) (hgt_pos b).le) hr hg)
      (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg X) (hgt_pos b).le) _) (by norm_num)).trans
      (le_mul_of_one_le_right hscale hone)
  · rintro b ⟨hm, hf, hbX⟩ h e he
    obtain ⟨hem, hep, heb⟩ := kids_facts hm he
    exact ⟨⟨hem, acyclic_child hf hep, heb.trans (Nat.le_of_not_gt h)⟩,
      tree_card_lt (by omega) (by exact_mod_cast hbX) hf hep⟩
  · exact fun b hb _ => test_row hb.1 hb.2.1 X
  · intro b hb _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (kids_card hb.1 hb.2.1 X) hscale

/-! ### From the grouped tree to the ordinary `3n-1` iteration -/

private theorem parent_hit (n : ℕ) : ∃ k : ℕ, minusControl^[k] n = signedParent n := by
  by_cases h₄ : n % 4 = 0
  · refine ⟨2, ?_⟩
    have h₂ : n % 2 = 0 := by omega
    have hh : n / 2 % 2 = 0 := by omega
    simp [minusControl, signedParent, h₄, h₂, hh, Nat.div_div_eq_div_mul,
      Function.iterate_succ_apply]
  · by_cases h₂ : n % 2 = 0
    · refine ⟨3, ?_⟩
      have hh : n / 2 % 2 ≠ 0 := by omega
      have he : (3 * (n / 2) - 1) % 2 = 0 := by omega
      simp [minusControl, signedParent, h₄, h₂, hh, he, Function.iterate_succ_apply]
    · refine ⟨2, ?_⟩
      have he : (3 * n - 1) % 2 = 0 := by omega
      simp [minusControl, signedParent, h₄, h₂, he, Function.iterate_succ_apply]

private theorem hit_trans {a b c : ℕ} (h : ∃ k, minusControl^[k] a = b)
    (h' : ∃ k, minusControl^[k] b = c) : ∃ k, minusControl^[k] a = c := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := h'
  exact ⟨j + i, by rw [Function.iterate_add_apply, hi, hj]⟩

private theorem iter_hit (k n : ℕ) : ∃ j : ℕ, minusControl^[j] n = signedParent^[k] n := by
  induction k generalizing n with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact hit_trans (parent_hit n) (ih (signedParent n))

private theorem acyclic_siblings {m b c : ℕ} (hb : signedParent b = m)
    (hc : signedParent c = m) (hne : b ≠ c) : signedAcyclic b ∨ signedAcyclic c := by
  by_contra! h
  obtain ⟨hb', hc'⟩ := h
  unfold signedAcyclic at hb' hc'
  push Not at hb' hc'
  obtain ⟨i, hi⟩ := hb'
  obtain ⟨j, hj⟩ := hc'
  exact hne (Function.IsPeriodicPt.eq_of_apply_eq
    (show Function.IsPeriodicPt signedParent (i + 1) b from hi)
    (show Function.IsPeriodicPt signedParent (j + 1) c from hj)
    (by omega) (by omega) (hb.trans hc.symm))

/-- Every positive target prime to three, periodic or not, has an off-cycle root of the
grouped tree of size at most `32 a`. -/
theorem exists_acyclic_anchor {a : ℕ} (ha : a % 3 ≠ 0) :
    ∃ r ≤ 32 * a, r % 3 = 1 ∧ signedAcyclic r ∧ ∃ k, minusControl^[k] r = a := by
  obtain ⟨b, hb, hbsize, hba⟩ : ∃ b, b % 3 = 1 ∧ b ≤ 2 * a ∧ ∃ k, minusControl^[k] b = a := by
    by_cases h : a % 3 = 1
    · exact ⟨a, h, by omega, 0, rfl⟩
    · exact ⟨2 * a, by omega, le_rfl, 1, by simp [minusControl]⟩
  obtain ⟨m, hm, hm₄, hmsize, hma⟩ :
      ∃ m, m % 3 = 1 ∧ m % 9 ≠ 4 ∧ m ≤ 4 * b ∧ ∃ k, minusControl^[k] m = a := by
    by_cases h : b % 9 = 4
    · exact ⟨4 * b, by omega, by omega, le_rfl,
        hit_trans (by simpa only [parent_four] using parent_hit (4 * b)) hba⟩
    · exact ⟨b, hb, h, by omega, hba⟩
  obtain ⟨hs1, hs2, hs3, hs4⟩ := side_spec hm hm₄
  rcases acyclic_siblings (parent_four m) hs2 hs3 with h | h
  · exact ⟨4 * m, by omega, by omega, h,
      hit_trans (by simpa only [parent_four] using parent_hit (4 * m)) hma⟩
  · exact ⟨signedSide m, by omega, hs1, h,
      hit_trans (by simpa only [hs2] using parent_hit (signedSide m)) hma⟩

open scoped Classical in
/-- **Krasikov–Lagarias with exponent `21/25` for `3n-1`.** Every positive target prime to
three has at least `c X^(21/25)` predecessors up to `X` under the ordinary `3n-1` map, for
every cutoff from the target on. This is the T9 statement with the frozen map replaced by
`3n-1`, including the targets on the three known cycles. -/
theorem minus_backward_growth :
    BackwardGrowth minusControl klHighExponent {a | a % 3 ≠ 0} := by
  intro a ha _
  have hg := klHighExponent_pos.le
  obtain ⟨r, _, hm, hf, hit⟩ := exists_acyclic_anchor ha
  have hr : (0 : ℝ) < (r : ℝ) + 2 := by positivity
  have hcap : 1 ≤ potCap := one_le_prod_lam _
  set K : ℝ := 65536 * (4 * potCap) ^ klHighExponent with hK
  have hK0 : 0 < K := by positivity
  have hw := mirrorWeight_pos hm
  have hpow := Real.rpow_pos_of_pos hr klHighExponent
  refine ⟨min (1 / ((r : ℝ) + 2) ^ klHighExponent)
    (mirrorWeight r / (((r : ℝ) + 2) ^ klHighExponent * K)),
    lt_min (by positivity) (div_pos hw (mul_pos hpow hK0)), fun X haX => ?_⟩
  have hXn := Real.rpow_nonneg (Nat.cast_nonneg X) klHighExponent
  have hsub (hrX : r ≤ X) : (signedTree r (X : ℝ)).card ≤
      ((Icc 1 X).filter (fun n => ∃ k, minusControl^[k] n = a)).card := by
    apply Finset.card_le_card
    intro n hn
    obtain ⟨⟨hn0, hnX⟩, k, hk⟩ := mem_tree.1 hn
    rw [Nat.floor_natCast] at hnX
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn0, hnX⟩, hit_trans (hk ▸ iter_hit k n) hit⟩
  by_cases h : r ≤ X
  · have hl := signed_tree_lower_bound hm hf h
    have hh : hgt r ≤ (r : ℝ) + 2 := by
      unfold hgt
      exact div_le_self hr.le (one_le_pot r)
    have hmono : ((X : ℝ) / ((r : ℝ) + 2)) ^ klHighExponent ≤
        ((X : ℝ) / hgt r) ^ klHighExponent :=
      Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg X) hr.le)
        (div_le_div_of_nonneg_left (Nat.cast_nonneg X) (hgt_pos r) hh) hg
    rw [Real.div_rpow (Nat.cast_nonneg X) hr.le] at hmono
    have hchain : mirrorWeight r * ((X : ℝ) ^ klHighExponent / ((r : ℝ) + 2) ^ klHighExponent) ≤
        K * (signedTree r (X : ℝ)).card :=
      (mul_le_mul_of_nonneg_left hmono hw.le).trans hl
    calc
      _ ≤ (mirrorWeight r / (((r : ℝ) + 2) ^ klHighExponent * K)) * (X : ℝ) ^ klHighExponent :=
        mul_le_mul_of_nonneg_right (min_le_right ..) hXn
      _ = (mirrorWeight r * ((X : ℝ) ^ klHighExponent / ((r : ℝ) + 2) ^ klHighExponent)) / K := by
        field_simp
      _ ≤ (signedTree r (X : ℝ)).card := (div_le_iff₀ hK0).2 (by rw [mul_comm _ K]; exact hchain)
      _ ≤ _ := by exact_mod_cast hsub h
  · have hpos : 0 < ((Icc 1 X).filter (fun n => ∃ k, minusControl^[k] n = a)).card :=
      Finset.card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, haX⟩, 0, rfl⟩⟩
    have hself : (1 : ℝ) ≤ ((Icc 1 X).filter (fun n => ∃ k, minusControl^[k] n = a)).card := by
      exact_mod_cast hpos
    have hXr : (X : ℝ) ≤ (r : ℝ) + 2 := by
      have : (X : ℝ) ≤ r := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge h))
      linarith
    calc
      _ ≤ (1 / ((r : ℝ) + 2) ^ klHighExponent) * (X : ℝ) ^ klHighExponent :=
        mul_le_mul_of_nonneg_right (min_le_left ..) hXn
      _ ≤ (1 / ((r : ℝ) + 2) ^ klHighExponent) * ((r : ℝ) + 2) ^ klHighExponent :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg X) hXr hg) (by positivity)
      _ = 1 := by field_simp
      _ ≤ _ := hself

end Collatz.Wave10.RedTeam.MinusKL

namespace Collatz.Wave10.RedTeam.Seal

open Filter Collatz.Theory Collatz.Wave9.RedTeam.Joint Collatz.Wave7.RedTeam.Dynamics
open Collatz.Wave1.AdversarialBarriers (minusControl plusControl signedControl)
open Collatz.Wave10.RedTeam.Irreducible Collatz.Wave10.RedTeam.MinusKL

theorem minus_pos {n : ℕ} (hn : 0 < n) : 0 < minusControl n := by
  unfold minusControl
  split <;> omega

private theorem stays (f : ℕ → ℕ) (S : Finset ℕ) (closed : ∀ x ∈ S, f x ∈ S) {x : ℕ}
    (hx : x ∈ S) (k : ℕ) : f^[k] x ∈ S := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact closed _ ih

/-- The three cycles of `3n-1` on the positive integers are pairwise disjoint, and two of
them avoid one. -/
theorem minus_cycles :
    minusControl^[2] 1 = 1 ∧ minusControl^[5] 5 = 5 ∧ minusControl^[18] 17 = 17 ∧
    (∀ k, minusControl^[k] 5 ≠ 1) ∧ (∀ k, minusControl^[k] 17 ≠ 1) ∧
    (∀ k, minusControl^[k] 17 ≠ 5) := by
  refine ⟨by decide, by decide, by decide, fun k h => ?_, fun k h => ?_, fun k h => ?_⟩
  · have := stays minusControl {5, 14, 7, 20, 10} (by decide) (x := 5) (by decide) k
    rw [h] at this
    exact absurd this (by decide)
  · have := stays minusControl
      {17, 50, 25, 74, 37, 110, 55, 164, 82, 41, 122, 61, 182, 91, 272, 136, 68, 34}
      (by decide) (x := 17) (by decide) k
    rw [h] at this
    exact absurd this (by decide)
  · have := stays minusControl
      {17, 50, 25, 74, 37, 110, 55, 164, 82, 41, 122, 61, 182, 91, 272, 136, 68, 34}
      (by decide) (x := 17) (by decide) k
    rw [h] at this
    exact absurd this (by decide)

theorem minus_not_universal : ¬ UniversalOne minusControl := fun h => by
  obtain ⟨k, hk⟩ := h 5 (by norm_num)
  exact minus_cycles.2.2.2.1 k hk

/-- **Three of the four properties, unconditionally.** The map `3n-1` preserves positivity,
is root irreducible at every modulus and strongly connected at every modulus prime to
three, has the full Krasikov–Lagarias exponent `21/25` at every positive target prime to
three, and has two cycles that never meet one. -/
theorem minus_three_of_four :
    (∀ n, 0 < n → 0 < minusControl n) ∧ RootIrreducible minusControl ∧
    (∀ M : ℕ, 0 < M → ¬ 3 ∣ M → ∀ R : Set (ZMod M), R.Nonempty →
      ResClosed minusControl M R → R = Set.univ) ∧
    BackwardGrowth minusControl klHighExponent {a | a % 3 ≠ 0} ∧
    (minusControl^[5] 5 = 5 ∧ ∀ k, minusControl^[k] 5 ≠ 1) ∧
    (minusControl^[18] 17 = 17 ∧ ∀ k, minusControl^[k] 17 ≠ 1) ∧
    ¬ UniversalOne minusControl :=
  ⟨fun _ => minus_pos, minus_root_irreducible, fun _ hM h3 _ hne hR =>
    minus_closed_eq_univ hM h3 hne hR, minus_backward_growth,
    ⟨minus_cycles.2.1, minus_cycles.2.2.2.1⟩, ⟨minus_cycles.2.2.1, minus_cycles.2.2.2.2.1⟩,
    minus_not_universal⟩

/-- **Irreducibility does not rescue the backward-tree route.** No argument that uses only
positivity, root irreducibility and the Krasikov–Lagarias exponent `21/25` on the T9 family
of targets can conclude that every start reaches one. -/
theorem no_irreducible_backward_transfer :
    ¬ ∀ T : ℕ → ℕ, (∀ n, 0 < n → 0 < T n) → RootIrreducible T →
      BackwardGrowth T klHighExponent {a | a % 3 ≠ 0} → UniversalOne T := fun h =>
  minus_not_universal (h minusControl (fun _ => minus_pos) minus_root_irreducible
    minus_backward_growth)

/-- **The conditional seal.** If Tao's statement holds for `3n-1`, then no argument that
uses only positivity, root irreducibility, Tao's statement and the Krasikov–Lagarias
exponent can conclude that every start reaches one. -/
theorem sealed_of_tao_minus (h : TaoAlmostBounded minusControl) :
    ¬ ∀ T : ℕ → ℕ, (∀ n, 0 < n → 0 < T n) → RootIrreducible T → TaoAlmostBounded T →
      BackwardGrowth T klHighExponent {a | a % 3 ≠ 0} → UniversalOne T := fun hall =>
  minus_not_universal (hall minusControl (fun _ => minus_pos) minus_root_irreducible h
    minus_backward_growth)

/-- **The unconditional dichotomy.** Either the four-property route is closed, or Tao's
theorem, true for the frozen map, is false for `3n-1`. -/
theorem seal_or_sign_sensitive_tao :
    (¬ ∀ T : ℕ → ℕ, (∀ n, 0 < n → 0 < T n) → RootIrreducible T → TaoAlmostBounded T →
      BackwardGrowth T klHighExponent {a | a % 3 ≠ 0} → UniversalOne T) ∨
    (TaoAlmostBounded Collatz.step ∧ ¬ TaoAlmostBounded minusControl) := by
  by_cases h : TaoAlmostBounded minusControl
  · exact Or.inl (sealed_of_tao_minus h)
  · exact Or.inr ⟨collatz_instance.1, h⟩

/-! ### What Tao's statement for `3n-1` is: the frozen map on the negative half-line -/

theorem minus_eq_neg_signed (n : ℕ) :
    ((minusControl n : ℕ) : ℤ) = -signedControl 1 (-(n : ℤ)) := by
  unfold minusControl signedControl
  split <;> split <;> omega

theorem step_eq_signed (n : ℕ) : ((Collatz.step n : ℕ) : ℤ) = signedControl 1 (n : ℤ) := by
  unfold Collatz.step signedControl
  split <;> split <;> omega

theorem minus_iterate_eq_neg_signed (k n : ℕ) :
    ((minusControl^[k] n : ℕ) : ℤ) = -(signedControl 1)^[k] (-(n : ℤ)) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, minus_eq_neg_signed, neg_neg]

/-- **The exact form of the missing statement.** Tao's statement for `3n-1` is Tao's
statement for the one integer map `n/2`, `3n+1` on the negative integers; the frozen theorem
is the same statement on the positive integers. -/
theorem tao_minus_iff_negative_half_line :
    TaoAlmostBounded minusControl ↔
      ∀ f : ℕ → ℕ, Tendsto f atTop atTop →
        HasLogDensity {n : ℕ | 0 < n ∧ ∃ k : ℕ,
          |(signedControl 1)^[k] (-(n : ℤ))| ≤ (f n : ℤ)} 1 := by
  have key (f : ℕ → ℕ) : {n : ℕ | 0 < n ∧ ∃ k : ℕ, minusControl^[k] n ≤ f n} =
      {n : ℕ | 0 < n ∧ ∃ k : ℕ, |(signedControl 1)^[k] (-(n : ℤ))| ≤ (f n : ℤ)} := by
    ext n
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun _ => exists_congr fun k => ?_
    have h := minus_iterate_eq_neg_signed k n
    constructor
    · intro hk
      rw [show (signedControl 1)^[k] (-(n : ℤ)) = -((minusControl^[k] n : ℕ) : ℤ) by omega,
        abs_neg, Nat.abs_cast]
      exact_mod_cast hk
    · intro hk
      rw [show (signedControl 1)^[k] (-(n : ℤ)) = -((minusControl^[k] n : ℕ) : ℤ) by omega,
        abs_neg, Nat.abs_cast] at hk
      exact_mod_cast hk
  unfold TaoAlmostBounded
  simp only [key]

/-! ### `3n+5` is not a test of irreducibility -/

/-- The multiples of five carry an exact copy of the frozen map under `3n+5`, and they are a
closed residue set avoiding one. So `3n+5` is reducible; on that copy both transfers are
the Twin transfers of Wave 9D. -/
theorem plus_five_copy :
    (∀ k m : ℕ, (plusControl 3 5)^[k] (5 * m) = 5 * Collatz.step^[k] m) ∧
    ¬ RootIrreducible (plusControl 3 5) := by
  have one (m : ℕ) : plusControl 3 5 (5 * m) = 5 * Collatz.step m := by
    unfold plusControl Collatz.step
    split <;> split <;> omega
  refine ⟨fun k => ?_, fun h => ?_⟩
  · induction k with
    | zero => intro m; rfl
    | succ k ih =>
      intro m
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, one, ih]
  · have h1 := h 5 (by norm_num) {0} ⟨0, rfl⟩ (by
      rintro r r' hr ⟨n, -, rfl, rfl⟩
      obtain ⟨j, rfl⟩ := (ZMod.natCast_eq_zero_iff n 5).mp hr
      rw [one]
      exact (ZMod.natCast_eq_zero_iff _ 5).mpr (Dvd.intro _ rfl))
    exact absurd h1 (by decide)

end Collatz.Wave10.RedTeam.Seal

namespace Collatz.Wave10.RedTeam.BaseSix

open Collatz.Wave1.AdversarialBarriers (minusControl)

/-- The bulk rule of base six: one output cell of multiplication by three, from the cell
itself and its right neighbour. -/
def tripleCell (l r : ℕ) : ℕ := 3 * (l % 2) + r / 2

theorem tripleCell_lt (l r : ℕ) (hr : r < 6) : tripleCell l r < 6 := by
  unfold tripleCell
  omega

/-- **Zero carry.** Every base-six digit of `3n` above the units is the bulk rule applied to
the two digits of `n` at that place and the place to its right. -/
theorem triple_digit (n i : ℕ) :
    3 * n / 6 ^ (i + 1) % 6 = tripleCell (n / 6 ^ (i + 1) % 6) (n / 6 ^ i % 6) := by
  have hp : 0 < 6 ^ i := by positivity
  set p := 6 ^ i with hpdef
  rw [pow_succ, ← hpdef, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  set q := n / p with hq
  have hsplit : 3 * n = p * (3 * q) + 3 * (n % p) := by
    have := Nat.div_add_mod n p
    rw [← hq] at this
    nlinarith
  have hc : 3 * (n % p) / p < 3 :=
    Nat.div_lt_of_lt_mul (by have := Nat.mod_lt n hp; omega)
  have hdiv : 3 * n / p = 3 * q + 3 * (n % p) / p := by
    rw [hsplit, Nat.mul_add_div hp]
  obtain ⟨c, hc3, hceq⟩ : ∃ c, c < 3 ∧ 3 * n / p = 3 * q + c := ⟨_, hc, hdiv⟩
  rw [hceq]
  unfold tripleCell
  omega

theorem triple_units (n : ℕ) : 3 * n % 6 = 3 * (n % 2) := by omega

/-- **Complement symmetry of the bulk rule.** Replacing every digit `d` by `5 - d` commutes
with the rule. On left-infinite strings this is `n ↦ -1 - n`. -/
theorem tripleCell_complement (l r : ℕ) (hl : l < 6) (hr : r < 6) :
    tripleCell (5 - l) (5 - r) = 5 - tripleCell l r := by
  unfold tripleCell
  omega

/-- **Both maps are the same bulk rule with a different boundary cell.** A halving drops the
units cell of `3n`, which is `0`. An odd step of `3n+1` rewrites the units cell `3` to `4`;
an odd step of `3n-1` rewrites it to `2`. Neither carries. -/
theorem boundary_forms (n : ℕ) :
    Collatz.step n = (if n % 2 = 0 then 3 * n / 6 else 6 * (3 * n / 6) + 4) ∧
    minusControl n = (if n % 2 = 0 then 3 * n / 6 else 6 * (3 * n / 6) + 2) := by
  unfold Collatz.step minusControl
  constructor <;> split <;> omega

/-- The shortcut forms `3⌊n/2⌋ + 2` and `3⌊n/2⌋ + 1`. -/
def plusShort (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * (n / 2) + 2

def minusShort (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * (n / 2) + 1

theorem short_forms (n : ℕ) :
    (plusShort n = if n % 2 = 0 then Collatz.step n else Collatz.step (Collatz.step n)) ∧
    (minusShort n = if n % 2 = 0 then minusControl n else minusControl (minusControl n)) := by
  unfold plusShort minusShort Collatz.step minusControl
  constructor <;> split_ifs <;> omega

/-- The two rules agree on every cell except the boundary cell, in both forms. -/
theorem bulk_agree (n : ℕ) :
    Collatz.step n / 6 = minusControl n / 6 ∧ Collatz.step n = minusControl n + 2 * (n % 2) ∧
    plusShort n / 6 = minusShort n / 6 ∧ plusShort n = minusShort n + n % 2 := by
  unfold plusShort minusShort Collatz.step minusControl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split <;> omega

/-- An observable that does not read the boundary cell. This includes every observable of
the cells from any fixed position upwards. -/
def UnitsBlind {α : Type*} (E : ℕ → α) : Prop := ∀ a b : ℕ, a / 6 = b / 6 → E a = E b

theorem blind_of_high_cells {α : Type*} (k : ℕ) (g : ℕ → α) :
    UnitsBlind fun n => g (n / 6 ^ (k + 1)) := by
  intro a b h
  simp only [pow_succ', ← Nat.div_div_eq_div_mul, h]

theorem blind_agree {α : Type*} {E : ℕ → α} (hE : UnitsBlind E) (n : ℕ) :
    E (Collatz.step n) = E (minusControl n) ∧ E (plusShort n) = E (minusShort n) :=
  ⟨hE _ _ (bulk_agree n).1, hE _ _ (bulk_agree n).2.2.1⟩

private theorem chain_lt {α : Type*} [Preorder α] (x : ℕ → α) (p : ℕ) (hp : 0 < p)
    (h : ∀ j < p, x (j + 1) < x j) : x p < x 0 := by
  induction p with
  | zero => omega
  | succ p ih =>
    rcases Nat.eq_zero_or_pos p with rfl | hp'
    · exact h 0 (by omega)
    · exact (h p (by omega)).trans (ih hp' fun j hj => h j (by omega))

/-- **The base-six local-rule barrier.** Let `E` be any boundary-blind observable with
values in any preorder, and suppose it strictly decreases along the frozen map outside a
set `F`. Then `F` meets every cycle of `3n-1`. -/
theorem blind_descent_meets_cycle {α : Type*} [Preorder α] {E : ℕ → α} (hE : UnitsBlind E)
    (F : Set ℕ) (desc : ∀ n, n ∉ F → E (Collatz.step n) < E n) {n p : ℕ} (hp : 0 < p)
    (hc : minusControl^[p] n = n) : ∃ j < p, minusControl^[j] n ∈ F := by
  by_contra hno
  push Not at hno
  have key := chain_lt (fun j => E (minusControl^[j] n)) p hp fun j hj => by
    have h := desc _ (hno j hj)
    rw [(blind_agree hE _).1] at h
    show E (minusControl^[j + 1] n) < E (minusControl^[j] n)
    rw [Function.iterate_succ_apply']
    exact h
  simp only [hc, Function.iterate_zero, id_eq] at key
  exact lt_irrefl _ key

/-- No boundary-blind observable is a strict Lyapunov function of the frozen map above any
bound below five, or off any set missing one of the two nontrivial `3n-1` cycles. -/
theorem no_blind_lyapunov {α : Type*} [Preorder α] (E : ℕ → α) (hE : UnitsBlind E) :
    (∃ n ∈ ({5, 14, 7, 20, 10} : Finset ℕ), ¬ E (Collatz.step n) < E n) ∧
    (∃ n ∈ ({17, 50, 25, 74, 37, 110, 55, 164, 82, 41, 122, 61, 182, 91, 272, 136, 68, 34} :
      Finset ℕ), ¬ E (Collatz.step n) < E n) := by
  constructor
  · by_contra hno
    push Not at hno
    obtain ⟨j, hj, hF⟩ := blind_descent_meets_cycle hE
      {n | n ∉ ({5, 14, 7, 20, 10} : Finset ℕ)}
      (fun n hn => hno n (not_not.mp hn)) (n := 5) (p := 5) (by norm_num) (by decide)
    interval_cases j <;> exact hF (by decide)
  · by_contra hno
    push Not at hno
    obtain ⟨j, hj, hF⟩ := blind_descent_meets_cycle hE
      {n | n ∉ ({17, 50, 25, 74, 37, 110, 55, 164, 82, 41, 122, 61, 182, 91, 272, 136, 68, 34} :
        Finset ℕ)}
      (fun n hn => hno n (not_not.mp hn)) (n := 17) (p := 18) (by norm_num) (by decide)
    interval_cases j <;> exact hF (by decide)

/-- **Right windows are sign blind.** At every window width the low cells of a `3n-1` step
are the negatives of the low cells of a frozen step from the negated window. -/
theorem window_sign_blind (k n : ℕ) (hn : 0 < n) :
    ∃ n' : ℕ, 0 < n' ∧ (n' + n) % 6 ^ k = 0 ∧ (Collatz.step n' + minusControl n) % 6 ^ k = 0 := by
  have hM : 0 < 6 ^ k := by positivity
  set M := 6 ^ k
  have hle : n ≤ M * n := Nat.le_mul_of_pos_left n hM
  refine ⟨2 * (M * n) - n, by omega, ?_, ?_⟩
  · rw [show 2 * (M * n) - n + n = M * (2 * n) by rw [Nat.sub_add_cancel (by omega)]; ring]
    exact Nat.mul_mod_right _ _
  · rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have e : Collatz.step (2 * (M * n) - n) + minusControl n = M * n := by
        unfold Collatz.step minusControl
        rw [ite_eq_left (by omega), ite_eq_left h]
        omega
      rw [e]
      exact Nat.mul_mod_right _ _
    · have e : Collatz.step (2 * (M * n) - n) + minusControl n = M * (6 * n) := by
        unfold Collatz.step minusControl
        rw [ite_eq_right (by omega), ite_eq_right (by omega), show M * (6 * n) = 6 * (M * n) by ring]
        omega
      rw [e]
      exact Nat.mul_mod_right _ _

/-- **The hardest block is mirrored too.** Under `3n+1` a run of `m` low one-bits rises for
`m` steps; under `3n-1` the mirrored core `2^m q + 1` does. In base six the all-fives block
`6^m - 1` rises to `9^m - 1` and its mirror `6^m + 1` rises to `9^m + 1`. -/
theorem mersenne_runs (m : ℕ) :
    (∀ q : ℕ, 0 < q → plusShort^[m] (2 ^ m * q - 1) = 3 ^ m * q - 1) ∧
    (∀ q : ℕ, minusShort^[m] (2 ^ m * q + 1) = 3 ^ m * q + 1) := by
  induction m with
  | zero => exact ⟨fun q _ => by simp, fun q => by simp⟩
  | succ m ih =>
    refine ⟨fun q hq => ?_, fun q => ?_⟩
    · have ht : 0 < 2 ^ m * q := by positivity
      have e : plusShort (2 ^ (m + 1) * q - 1) = 2 ^ m * (3 * q) - 1 := by
        rw [show 2 ^ (m + 1) * q = 2 * (2 ^ m * q) by ring,
          show 2 ^ m * (3 * q) = 3 * (2 ^ m * q) by ring]
        unfold plusShort
        rw [ite_eq_right (by omega)]
        omega
      rw [Function.iterate_succ_apply, e, ih.1 (3 * q) (by omega)]
      congr 1
      ring
    · have e : minusShort (2 ^ (m + 1) * q + 1) = 2 ^ m * (3 * q) + 1 := by
        rw [show 2 ^ (m + 1) * q = 2 * (2 ^ m * q) by ring,
          show 2 ^ m * (3 * q) = 3 * (2 ^ m * q) by ring]
        unfold minusShort
        rw [ite_eq_right (by omega)]
        omega
      rw [Function.iterate_succ_apply, e, ih.2 (3 * q)]
      congr 1
      ring

theorem all_fives_and_mirror (m : ℕ) :
    plusShort^[m] (6 ^ m - 1) = 9 ^ m - 1 ∧ minusShort^[m] (6 ^ m + 1) = 9 ^ m + 1 := by
  have h6 : (6 : ℕ) ^ m = 2 ^ m * 3 ^ m := by rw [← mul_pow]; norm_num
  have h9 : (9 : ℕ) ^ m = 3 ^ m * 3 ^ m := by rw [← mul_pow]; norm_num
  rw [h6, h9]
  exact ⟨(mersenne_runs m).1 _ (by positivity), (mersenne_runs m).2 _⟩

end Collatz.Wave10.RedTeam.BaseSix

namespace Collatz.Wave10.RedTeam.TwoAdic

open PadicInt
open Collatz.Wave10.RedTeam.BaseSix (minusShort)

/-- Halving on `ℤ₂`: the unique `y` with `2 y = x` when `x` is even, and `0` otherwise. -/
noncomputable def half (x : ℤ_[2]) : ℤ_[2] :=
  open scoped Classical in if h : (2 : ℤ_[2]) ∣ x then Classical.choose h else 0

theorem two_mul_half {x : ℤ_[2]} (h : (2 : ℤ_[2]) ∣ x) : 2 * half x = x := by
  unfold half
  simp only [h, dite_true]
  exact (Classical.choose_spec h).symm

theorem half_of_not_dvd {x : ℤ_[2]} (h : ¬ (2 : ℤ_[2]) ∣ x) : half x = 0 := by
  unfold half
  simp only [h, dite_false]

theorem half_two_mul (y : ℤ_[2]) : half (2 * y) = y :=
  mul_left_cancel₀ (two_ne_zero) (two_mul_half (dvd_mul_right 2 y))

/-- The `2`-adic shortcut map of `3x + d`: `x/2` on even `x`, `(3x+d)/2` on odd `x`. -/
noncomputable def T (d x : ℤ_[2]) : ℤ_[2] :=
  open scoped Classical in if (2 : ℤ_[2]) ∣ x then half x else half (3 * x + d)

theorem half_unit_mul {u : ℤ_[2]} (hu : IsUnit u) (x : ℤ_[2]) : half (u * x) = u * half x := by
  by_cases h : (2 : ℤ_[2]) ∣ x
  · apply mul_left_cancel₀ (two_ne_zero (α := ℤ_[2]))
    rw [two_mul_half (hu.dvd_mul_left.mpr h), mul_left_comm, two_mul_half h]
  · rw [half_of_not_dvd h, half_of_not_dvd (fun h' => h (hu.dvd_mul_left.mp h')), mul_zero]

/-- **Dilation conjugacy.** Multiplication by any unit `u` of `ℤ₂` conjugates `T_d` to
`T_{ud}`. -/
theorem T_unit_mul {u : ℤ_[2]} (hu : IsUnit u) (d x : ℤ_[2]) : T (u * d) (u * x) = u * T d x := by
  classical
  unfold T
  by_cases h : (2 : ℤ_[2]) ∣ x
  · rw [ite_eq_left h, ite_eq_left (hu.dvd_mul_left.mpr h), half_unit_mul hu]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hu.dvd_mul_left.mp h')), ← half_unit_mul hu]
    congr 1
    ring

theorem T_iterate_unit_mul {u : ℤ_[2]} (hu : IsUnit u) (d x : ℤ_[2]) (k : ℕ) :
    (T (u * d))^[k] (u * x) = u * (T d)^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, T_unit_mul hu, ih]

/-- The parity itinerary, the coordinate in which `T_d` is the one-sided shift. -/
def Even (d x : ℤ_[2]) (k : ℕ) : Prop := (2 : ℤ_[2]) ∣ (T d)^[k] x

theorem itinerary_unit_mul {u : ℤ_[2]} (hu : IsUnit u) (d x : ℤ_[2]) (k : ℕ) :
    Even (u * d) (u * x) k ↔ Even d x k := by
  unfold Even
  rw [T_iterate_unit_mul hu, hu.dvd_mul_left]

private theorem isUnit_neg_one : IsUnit (-1 : ℤ_[2]) := isUnit_one.neg

/-- **The `2`-adic sign involution.** The isometric involution `x ↦ -x` of `ℤ₂` conjugates
the `2`-adic `3x+d` map to the `2`-adic `3x-d` map, at every time, with the same parity
itinerary. In particular it conjugates `3x+1` to `3x-1`. -/
theorem two_adic_sign_involution_conjugacy (d : ℤ_[2]) :
    (∀ x, T (-d) (-x) = -T d x) ∧
    (∀ k x, (T (-d))^[k] (-x) = -(T d)^[k] x) ∧
    (∀ k x, Even (-d) (-x) k ↔ Even d x k) ∧
    (∀ x y : ℤ_[2], ‖-x - -y‖ = ‖x - y‖) ∧
    Function.Involutive (fun x : ℤ_[2] => -x) ∧ Continuous (fun x : ℤ_[2] => -x) := by
  refine ⟨fun x => ?_, fun k x => ?_, fun k x => ?_, fun x y => ?_, neg_neg, continuous_neg⟩
  · simpa using T_unit_mul isUnit_neg_one d x
  · simpa using T_iterate_unit_mul isUnit_neg_one d x k
  · simpa using itinerary_unit_mul isUnit_neg_one d x k
  · rw [show -x - -y = -(x - y) by ring, norm_neg]

/-- Dilation by a unit is an isometry of `ℤ₂`. -/
theorem unit_mul_isometry {u : ℤ_[2]} (hu : IsUnit u) (x y : ℤ_[2]) :
    ‖u * x - u * y‖ = ‖x - y‖ := by
  rw [← mul_sub, norm_mul, isUnit_iff.mp hu, one_mul]

/-! ### The invariance principle -/

/-- A property of self-maps of `ℤ₂` that does not change under conjugation by the dilation
`x ↦ u x`, for every unit `u`. Every property defined from the metric, the topology, Haar
measure, the additive group or the `ℤ₂`-module structure is of this kind. -/
def DilationInvariant (P : (ℤ_[2] → ℤ_[2]) → Prop) : Prop :=
  ∀ (u : ℤ_[2]ˣ) (f : ℤ_[2] → ℤ_[2]), P f ↔ P fun x => (u : ℤ_[2]) * f ((↑u⁻¹ : ℤ_[2]) * x)

theorem T_conj (u : ℤ_[2]ˣ) (d : ℤ_[2]) :
    T ((u : ℤ_[2]) * d) = fun x => (u : ℤ_[2]) * T d ((↑u⁻¹ : ℤ_[2]) * x) := by
  funext x
  rw [← T_unit_mul u.isUnit, ← mul_assoc, Units.mul_inv, one_mul]

/-- **The `2`-adic barrier.** No dilation-invariant property separates `T_d` from `T_{ud}`. -/
theorem dilation_invariant_blind {P : (ℤ_[2] → ℤ_[2]) → Prop} (hP : DilationInvariant P)
    (u : ℤ_[2]ˣ) (d : ℤ_[2]) : P (T d) ↔ P (T ((u : ℤ_[2]) * d)) := by
  rw [T_conj]
  exact hP u (T d)

theorem two_dvd_intCast (k : ℤ) : (2 : ℤ_[2]) ∣ (k : ℤ_[2]) ↔ (2 : ℤ) ∣ k := by
  have h1 := norm_lt_one_iff_dvd (p := 2) (k : ℤ_[2])
  have h2 := norm_int_lt_one_iff_dvd (p := 2) k
  simpa using h1.symm.trans h2

theorem isUnit_intCast_of_odd {k : ℤ} (h : ¬ (2 : ℤ) ∣ k) : IsUnit (k : ℤ_[2]) := by
  rw [isUnit_iff]
  refine le_antisymm (norm_le_one _) (not_lt.mp fun hlt => h ?_)
  exact (norm_int_lt_one_iff_dvd (p := 2) k).mp hlt

/-- **Sign and offset blindness.** Every dilation-invariant property holds for the `2`-adic
`3x+1` map exactly when it holds for the `2`-adic `3x+d` map, for every odd integer `d`:
`3x-1`, `3x+5`, `3x-17`, and so on. -/
theorem odd_offset_blind {P : (ℤ_[2] → ℤ_[2]) → Prop} (hP : DilationInvariant P) {d : ℤ}
    (hd : ¬ (2 : ℤ) ∣ d) : P (T 1) ↔ P (T (d : ℤ_[2])) := by
  have h := dilation_invariant_blind hP (isUnit_intCast_of_odd hd).unit 1
  simpa using h

theorem sign_blind {P : (ℤ_[2] → ℤ_[2]) → Prop} (hP : DilationInvariant P) :
    P (T 1) ↔ P (T (-1)) := by
  simpa using odd_offset_blind hP (d := -1) (by norm_num)

/-! ### The transfer operator -/

private theorem isUnit_three : IsUnit (3 : ℤ_[2]) := by
  simpa using isUnit_intCast_of_odd (k := 3) (by norm_num)

/-- The inverse of three in `ℤ₂`. -/
noncomputable def inv3 : ℤ_[2] := ↑(isUnit_three.unit⁻¹)

theorem three_mul_inv3 : (3 : ℤ_[2]) * inv3 = 1 := isUnit_three.mul_val_inv

/-- The transfer operator of `T_d`: the sum over the two inverse branches `2x` and
`(2x-d)/3`, for functions with values in any additive monoid. -/
noncomputable def transfer {K : Type*} [Add K] (d : ℤ_[2]) (f : ℤ_[2] → K) (x : ℤ_[2]) : K :=
  f (2 * x) + f ((2 * x - d) * inv3)

/-- The composition operator of a unit dilation. -/
noncomputable def dil {K : Type*} (u : ℤ_[2]ˣ) (f : ℤ_[2] → K) (x : ℤ_[2]) : K := f ((↑u⁻¹ : ℤ_[2]) * x)

/-- **The transfer operators are conjugate.** `𝓛_{ud} = U 𝓛_d U⁻¹` with `U` the dilation
operator. -/
theorem transfer_conj {K : Type*} [Add K] (u : ℤ_[2]ˣ) (d : ℤ_[2]) (f : ℤ_[2] → K) :
    transfer ((u : ℤ_[2]) * d) (dil u f) = dil u (transfer d f) := by
  funext x
  have hu : (↑u⁻¹ : ℤ_[2]) * (u : ℤ_[2]) = 1 := Units.inv_mul u
  unfold transfer dil
  congr 2
  · ring
  · linear_combination (-(d * inv3)) * hu

/-- Eigenfunctions and every other functional relation correspond. The dilation operator
preserves the sup norm, continuity, Lipschitz constants and local constancy at each level,
because the dilation is a bijective isometry. -/
theorem transfer_relation_iff {K : Type*} [Add K] (u : ℤ_[2]ˣ) (d : ℤ_[2]) (f : ℤ_[2] → K)
    (g : K → K) :
    (∀ x, transfer d f x = g (f x)) ↔
      ∀ x, transfer ((u : ℤ_[2]) * d) (dil u f) x = g (dil u f x) := by
  rw [transfer_conj]
  constructor
  · intro h x
    exact h _
  · intro h x
    have := h ((u : ℤ_[2]) * x)
    unfold dil at this
    rwa [← mul_assoc, Units.inv_mul, one_mul] at this

/-! ### What the conjugacy does not preserve: the positive integers -/

theorem two_dvd_natCast (n : ℕ) : (2 : ℤ_[2]) ∣ (n : ℤ_[2]) ↔ 2 ∣ n := by
  have := two_dvd_intCast (n : ℤ)
  rw [Int.cast_natCast] at this
  rw [this]
  omega

theorem T_neg_one_natCast (n : ℕ) :
    T (-1) (n : ℤ_[2]) = ((minusShort n : ℕ) : ℤ_[2]) := by
  classical
  unfold T minusShort
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    rw [ite_eq_left ((two_dvd_natCast _).mpr (Dvd.intro k rfl)), ite_eq_left h]
    rw [show (2 * k) / 2 = k by omega]
    push_cast
    exact half_two_mul _
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    rw [ite_eq_right (fun h' => by have := (two_dvd_natCast _).mp h'; omega),
      ite_eq_right (by omega)]
    rw [show 3 * ((2 * k + 1) / 2) + 1 = 3 * k + 1 by omega]
    push_cast
    rw [show (3 : ℤ_[2]) * (2 * (k : ℤ_[2]) + 1) + -1 = 2 * (3 * k + 1) by ring]
    exact half_two_mul _

theorem T_neg_one_iterate_natCast (k n : ℕ) :
    (T (-1))^[k] (n : ℤ_[2]) = ((minusShort^[k] n : ℕ) : ℤ_[2]) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, T_neg_one_natCast, ih]

/-- **The same three cycles, on the other side of zero.** The `2`-adic `3x-1` map has the
periodic points `1`, `5`, `17` among the positive integers. The `2`-adic `3x+1` map has their
mirror images `-1`, `-5`, `-17`. The two systems are the same system; the three cycles are
present in both, and only their position relative to `ℕ` differs. -/
theorem mirrored_cycles :
    (T (-1) 1 = 1 ∧ (T (-1))^[3] 5 = 5 ∧ (T (-1))^[11] 17 = 17) ∧
    (T 1 (-1) = -1 ∧ (T 1)^[3] (-5) = -5 ∧ (T 1)^[11] (-17) = -17) := by
  have a1 : T (-1) (1 : ℤ_[2]) = 1 := by simpa [minusShort] using T_neg_one_natCast 1
  have a5 : (T (-1))^[3] (5 : ℤ_[2]) = 5 := by
    have h := T_neg_one_iterate_natCast 3 5
    rw [show minusShort^[3] 5 = 5 by decide] at h
    exact_mod_cast h
  have a17 : (T (-1))^[11] (17 : ℤ_[2]) = 17 := by
    have h := T_neg_one_iterate_natCast 11 17
    rw [show minusShort^[11] 17 = 17 by decide] at h
    exact_mod_cast h
  obtain ⟨-, hk, -⟩ := two_adic_sign_involution_conjugacy (-1 : ℤ_[2])
  simp only [neg_neg] at hk
  refine ⟨⟨a1, a5, a17⟩, ?_, ?_, ?_⟩
  · have := hk 1 1
    simpa [a1] using this
  · rw [hk 3 5, a5]
  · rw [hk 11 17, a17]

/-- The positive integers and the negative integers are both dense in `ℤ₂`, and the sign
involution exchanges them. No closed, open or measurable condition tells them apart. -/
theorem positive_and_negative_dense :
    DenseRange (fun n : ℕ => ((n + 1 : ℕ) : ℤ_[2])) ∧
    DenseRange (fun n : ℕ => -((n + 1 : ℕ) : ℤ_[2])) ∧
    (∀ n m : ℕ, -((n + 1 : ℕ) : ℤ_[2]) ≠ ((m + 1 : ℕ) : ℤ_[2])) := by
  have h1 : DenseRange (fun n : ℕ => ((n + 1 : ℕ) : ℤ_[2])) := by
    have hs : DenseRange (fun x : ℤ_[2] => x + 1) :=
      (add_right_surjective (1 : ℤ_[2])).denseRange
    have h := hs.comp (denseRange_natCast (p := 2)) (continuous_id.add continuous_const)
    have e : (fun n : ℕ => ((n + 1 : ℕ) : ℤ_[2])) = (fun x : ℤ_[2] => x + 1) ∘ Nat.cast := by
      funext n
      simp
    rw [e]
    exact h
  refine ⟨h1, (neg_surjective (G := ℤ_[2])).denseRange.comp h1 continuous_neg, fun n m h => ?_⟩
  have h0 : (((n + 1) + (m + 1) : ℕ) : ℤ_[2]) = 0 := by
    push_cast at h ⊢
    linear_combination -h
  have := Nat.cast_eq_zero.mp h0
  omega

/-- Periodic points correspond under the sign involution: the `2`-adic `3x+d` map has
exactly as many points of each period as the `2`-adic `3x-d` map. -/
theorem periodic_iff_neg (d x : ℤ_[2]) (k : ℕ) :
    (T (-d))^[k] (-x) = -x ↔ (T d)^[k] x = x := by
  rw [(two_adic_sign_involution_conjugacy d).2.1 k x, neg_inj]

private theorem minusShort_five (k : ℕ) : minusShort^[k] 5 ∈ ({5, 7, 10} : Finset ℕ) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [Finset.mem_insert, Finset.mem_singleton] at ih
    rcases ih with h | h | h <;> rw [h] <;> decide

/-- **The corridor.** A dilation-invariant property that holds for the `2`-adic `3x+1` map
cannot imply that the positive integers reach `{1, 2}`: it holds for the `2`-adic `3x-1` map
as well, where five never does. Any proof through `ℤ₂` has to use a property that breaks
the dilation symmetry, hence one that sees how `ℕ` sits inside `ℤ₂`. -/
theorem no_dilation_invariant_proof {P : (ℤ_[2] → ℤ_[2]) → Prop} (hP : DilationInvariant P)
    (h1 : P (T 1)) :
    ¬ ∀ f : ℤ_[2] → ℤ_[2], P f → ∀ n : ℕ, 0 < n →
      ∃ k : ℕ, f^[k] (n : ℤ_[2]) = 1 ∨ f^[k] (n : ℤ_[2]) = 2 := by
  intro hall
  obtain ⟨k, hk⟩ := hall (T (-1)) ((sign_blind hP).mp h1) 5 (by norm_num)
  rw [T_neg_one_iterate_natCast] at hk
  have hmem := minusShort_five k
  rcases hk with hk | hk
  · have : minusShort^[k] 5 = 1 := by exact_mod_cast hk
    rw [this] at hmem
    exact absurd hmem (by decide)
  · have : minusShort^[k] 5 = 2 := by exact_mod_cast hk
    rw [this] at hmem
    exact absurd hmem (by decide)


end Collatz.Wave10.RedTeam.TwoAdic

/-! ## Dependency audit -/

#print axioms Collatz.Wave10.RedTeam.Irreducible.exists_idempotent_power
#print axioms Collatz.Wave10.RedTeam.Irreducible.zero_mem_of_moves
#print axioms Collatz.Wave10.RedTeam.Irreducible.univ_of_moves
#print axioms Collatz.Wave10.RedTeam.Irreducible.strip_binary
#print axioms Collatz.Wave10.RedTeam.Irreducible.minus_closed_contains_one
#print axioms Collatz.Wave10.RedTeam.Irreducible.minus_closed_eq_univ
#print axioms Collatz.Wave10.RedTeam.Irreducible.minus_nonmultiples_closed
#print axioms Collatz.Wave10.RedTeam.Irreducible.minus_root_irreducible
#print axioms Collatz.Wave10.RedTeam.MinusKL.mirrorWeight_pos
#print axioms Collatz.Wave10.RedTeam.MinusKL.mirrorWeight_le
#print axioms Collatz.Wave10.RedTeam.MinusKL.mirror_row
#print axioms Collatz.Wave10.RedTeam.MinusKL.threshold_eq
#print axioms Collatz.Wave10.RedTeam.MinusKL.one_le_pot
#print axioms Collatz.Wave10.RedTeam.MinusKL.pot_le_cap
#print axioms Collatz.Wave10.RedTeam.MinusKL.signed_tree_lower_bound
#print axioms Collatz.Wave10.RedTeam.MinusKL.exists_acyclic_anchor
#print axioms Collatz.Wave10.RedTeam.MinusKL.minus_backward_growth
#print axioms Collatz.Wave10.RedTeam.Seal.minus_pos
#print axioms Collatz.Wave10.RedTeam.Seal.minus_cycles
#print axioms Collatz.Wave10.RedTeam.Seal.minus_not_universal
#print axioms Collatz.Wave10.RedTeam.Seal.minus_three_of_four
#print axioms Collatz.Wave10.RedTeam.Seal.no_irreducible_backward_transfer
#print axioms Collatz.Wave10.RedTeam.Seal.sealed_of_tao_minus
#print axioms Collatz.Wave10.RedTeam.Seal.seal_or_sign_sensitive_tao
#print axioms Collatz.Wave10.RedTeam.Seal.minus_eq_neg_signed
#print axioms Collatz.Wave10.RedTeam.Seal.step_eq_signed
#print axioms Collatz.Wave10.RedTeam.Seal.minus_iterate_eq_neg_signed
#print axioms Collatz.Wave10.RedTeam.Seal.tao_minus_iff_negative_half_line
#print axioms Collatz.Wave10.RedTeam.Seal.plus_five_copy
#print axioms Collatz.Wave10.RedTeam.BaseSix.tripleCell_lt
#print axioms Collatz.Wave10.RedTeam.BaseSix.triple_digit
#print axioms Collatz.Wave10.RedTeam.BaseSix.triple_units
#print axioms Collatz.Wave10.RedTeam.BaseSix.tripleCell_complement
#print axioms Collatz.Wave10.RedTeam.BaseSix.boundary_forms
#print axioms Collatz.Wave10.RedTeam.BaseSix.short_forms
#print axioms Collatz.Wave10.RedTeam.BaseSix.bulk_agree
#print axioms Collatz.Wave10.RedTeam.BaseSix.blind_of_high_cells
#print axioms Collatz.Wave10.RedTeam.BaseSix.blind_agree
#print axioms Collatz.Wave10.RedTeam.BaseSix.blind_descent_meets_cycle
#print axioms Collatz.Wave10.RedTeam.BaseSix.no_blind_lyapunov
#print axioms Collatz.Wave10.RedTeam.BaseSix.window_sign_blind
#print axioms Collatz.Wave10.RedTeam.BaseSix.mersenne_runs
#print axioms Collatz.Wave10.RedTeam.BaseSix.all_fives_and_mirror
#print axioms Collatz.Wave10.RedTeam.TwoAdic.two_mul_half
#print axioms Collatz.Wave10.RedTeam.TwoAdic.half_of_not_dvd
#print axioms Collatz.Wave10.RedTeam.TwoAdic.half_two_mul
#print axioms Collatz.Wave10.RedTeam.TwoAdic.half_unit_mul
#print axioms Collatz.Wave10.RedTeam.TwoAdic.T_unit_mul
#print axioms Collatz.Wave10.RedTeam.TwoAdic.T_iterate_unit_mul
#print axioms Collatz.Wave10.RedTeam.TwoAdic.itinerary_unit_mul
#print axioms Collatz.Wave10.RedTeam.TwoAdic.two_adic_sign_involution_conjugacy
#print axioms Collatz.Wave10.RedTeam.TwoAdic.unit_mul_isometry
#print axioms Collatz.Wave10.RedTeam.TwoAdic.T_conj
#print axioms Collatz.Wave10.RedTeam.TwoAdic.dilation_invariant_blind
#print axioms Collatz.Wave10.RedTeam.TwoAdic.two_dvd_intCast
#print axioms Collatz.Wave10.RedTeam.TwoAdic.isUnit_intCast_of_odd
#print axioms Collatz.Wave10.RedTeam.TwoAdic.odd_offset_blind
#print axioms Collatz.Wave10.RedTeam.TwoAdic.sign_blind
#print axioms Collatz.Wave10.RedTeam.TwoAdic.three_mul_inv3
#print axioms Collatz.Wave10.RedTeam.TwoAdic.transfer_conj
#print axioms Collatz.Wave10.RedTeam.TwoAdic.transfer_relation_iff
#print axioms Collatz.Wave10.RedTeam.TwoAdic.two_dvd_natCast
#print axioms Collatz.Wave10.RedTeam.TwoAdic.T_neg_one_natCast
#print axioms Collatz.Wave10.RedTeam.TwoAdic.T_neg_one_iterate_natCast
#print axioms Collatz.Wave10.RedTeam.TwoAdic.mirrored_cycles
#print axioms Collatz.Wave10.RedTeam.TwoAdic.positive_and_negative_dense
#print axioms Collatz.Wave10.RedTeam.TwoAdic.periodic_iff_neg
#print axioms Collatz.Wave10.RedTeam.TwoAdic.no_dilation_invariant_proof
