import Collatz.Wave9.MultiscaleBanksAndEffectiveTao
import Collatz.Wave9.Wave9RedTeam

/-! # Wave 10B. Congruence irreducibility, residue-universal backward trees,
dyadic-shell and residue-class amplification, and the vacuity range of the
numerical Tao estimate -/

namespace Collatz.Wave10.Irreducibility

/-! ## Ternary lifting -/

/-- Cubing raises the exact ternary level of `w - 1` by one. -/
private theorem cube_level (w m : ℤ) (s : ℕ) (hs : 1 ≤ s) (hw : w = 1 + 3^s * m)
    (hm : ¬ (3:ℤ) ∣ m) (j : ℕ) :
    ∃ m' : ℤ, w^(3^j) = 1 + 3^(s+j) * m' ∧ ¬ (3:ℤ) ∣ m' := by
  induction j with
  | zero => exact ⟨m, by simpa using hw, hm⟩
  | succ j ih =>
    obtain ⟨m', h, hm'⟩ := ih
    obtain ⟨e, he⟩ : ∃ e, s + j = e + 1 := ⟨s + j - 1, by omega⟩
    refine ⟨m' + 3 * (3^e * m'^2 + (3^e)^2 * m'^3), ?_, by omega⟩
    rw [pow_succ, pow_mul, h, show s + (j+1) = e + 1 + 1 by omega, he]
    ring

/-- If `w - 1` has exact ternary level `s ≥ 1`, powers of `w` carry any `a` to any `b`
in the same class modulo `3^s`, to every ternary precision. -/
theorem lift_pow (w m : ℤ) (s : ℕ) (hs : 1 ≤ s) (hw : w = 1 + 3^s * m) (hm : ¬ (3:ℤ) ∣ m)
    (B : ℕ) (a b : ℤ) (hb : ¬ (3:ℤ) ∣ b) (hab : (3:ℤ)^s ∣ a - b) :
    ∃ i : ℕ, (3:ℤ)^B ∣ w^i * a - b := by
  rcases le_total B s with hBs | hsB
  · exact ⟨0, by simpa using (pow_dvd_pow (3:ℤ) hBs).trans hab⟩
  induction B, hsB using Nat.le_induction with
  | base => exact ⟨0, by simpa using hab⟩
  | succ B hsB ih =>
    obtain ⟨i, c, hc⟩ := ih
    obtain ⟨m', hw', hm'⟩ := cube_level w m s hs hw hm (B - s)
    rw [show s + (B - s) = B by omega] at hw'
    obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    have hu : ¬ (3:ℤ) ∣ m' * b := fun h => (Int.prime_three.dvd_mul.mp h).elim hm' hb
    set u := m' * b with hu_def
    set t := 3^(B' + 1 - s) with ht_def
    have hj : ∃ j : ℕ, j < 3 ∧ (3:ℤ) ∣ c + j * u := by
      have h1 : u % 3 = 1 ∨ u % 3 = 2 := by omega
      have h2 : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 | h2
      · exact ⟨0, by norm_num, by omega⟩
      · exact ⟨2, by norm_num, by push_cast; omega⟩
      · exact ⟨1, by norm_num, by push_cast; omega⟩
      · exact ⟨0, by norm_num, by omega⟩
      · exact ⟨1, by norm_num, by push_cast; omega⟩
      · exact ⟨2, by norm_num, by push_cast; omega⟩
    obtain ⟨j, hj3, e, he⟩ := hj
    interval_cases j
    · exact ⟨i, e, by push_cast at he; linear_combination hc + 3^(B'+1) * he⟩
    · refine ⟨i + t, e + 3^B' * (m' * c), ?_⟩
      push_cast at he
      rw [pow_add]
      linear_combination (w^i * a) * hw' + (1 + 3^(B'+1) * m') * hc + 3^(B'+1) * he
    · refine ⟨i + t * 2, e + 3^B' * (m'^2 * b + 2 * m' * c + 3^(B'+1) * m'^2 * c), ?_⟩
      push_cast at he
      rw [pow_add, pow_mul]
      linear_combination (w^i * a) * (w^t + 1 + 3^(B'+1) * m') * hw' +
        (1 + 3^(B'+1) * m')^2 * hc + 3^(B'+1) * he

/-- Two is a primitive root for every power of three. -/
theorem pow_two_hits (B : ℕ) (t : ℤ) (ht : ¬ (3:ℤ) ∣ t) : ∃ k : ℕ, (3:ℤ)^B ∣ 2^k - t := by
  have h4 : (4:ℤ) = 1 + 3^1 * 1 := by norm_num
  have h1 : t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases h1 with h1 | h1
  · obtain ⟨i, hi⟩ := lift_pow 4 1 1 le_rfl h4 (by norm_num) B 1 t ht (by omega)
    exact ⟨2 * i, by rw [pow_mul]; simpa using hi⟩
  · obtain ⟨i, hi⟩ := lift_pow 4 1 1 le_rfl h4 (by norm_num) B 2 t ht (by omega)
    exact ⟨2 * i + 1, by rw [pow_succ, pow_mul]; simpa using hi⟩

/-! ## Abstract class rules

A predicate `P x N` on residue classes is pulled back along the three inverse
moves of the frozen map: restriction, doubling and the odd inverse branch. Both the
qualitative statement "the class lies in a forward-invariant set" and the quantitative
statement "the class is dominated in count by a fixed source class" obey these rules. -/

structure ClassRules (P : ℕ → ℕ → Prop) : Prop where
  restrict : ∀ {x N x' N' : ℕ}, P x N → (∀ n, n ≡ x' [MOD N'] → n ≡ x [MOD N]) → P x' N'
  half : ∀ {x N y N' : ℕ}, P x N → (∀ n, n ≡ y [MOD N'] → 2 * n ≡ x [MOD N]) → P y N'
  odd : ∀ {x N y N' : ℕ}, P x N →
    (∀ n, n ≡ y [MOD N'] → 2 * n ≡ 3 * x + 1 [MOD 3 * N]) → P y N'

namespace ClassRules

variable {P : ℕ → ℕ → Prop}

theorem congr (R : ClassRules P) {x x' N : ℕ} (h : P x N) (hx : x' ≡ x [MOD N]) : P x' N :=
  R.restrict h fun _ hn => hn.trans hx

theorem refine (R : ClassRules P) {x N N' : ℕ} (h : P x N) (hd : N ∣ N') : P x N' :=
  R.restrict h fun _ hn => hn.of_dvd hd

theorem halve (R : ClassRules P) {x y N : ℕ} (h : P x N) (hy : 2 * y ≡ x [MOD N]) : P y N :=
  R.half h fun _ hn => (hn.mul_left 2).trans hy

private theorem two_totient {N : ℕ} (hN : Odd N) :
    0 < Nat.totient N ∧ 2^(Nat.totient N) ≡ 1 [MOD N] :=
  ⟨Nat.totient_pos.mpr hN.pos, Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hN)⟩

private theorem half_exists {N : ℕ} (hN : Odd N) (z : ℕ) : ∃ y, 2 * y ≡ z [MOD N] := by
  obtain ⟨hp, h⟩ := two_totient hN
  refine ⟨2^(Nat.totient N - 1) * z, ?_⟩
  have e : 2 * (2^(Nat.totient N - 1) * z) = 2^(Nat.totient N) * z := by
    rw [← mul_assoc, ← pow_succ']
    congr 2
    omega
  rw [e]
  simpa using h.mul_right z

theorem dbl (R : ClassRules P) {x N : ℕ} (hN : Odd N) (h : P x N) : P (2 * x) N := by
  have key : ∀ k y, 2^k * y ≡ x [MOD N] → P y N := by
    intro k
    induction k with
    | zero => intro y hy; exact R.congr h (by simpa using hy)
    | succ k ih =>
      intro y hy
      exact R.halve (ih (2 * y) (by rw [show 2^k * (2 * y) = 2^(k+1) * y by ring]; exact hy))
        (Nat.ModEq.refl _)
  obtain ⟨hp, hφ⟩ := two_totient hN
  apply key (Nat.totient N - 1)
  have e : 2^(Nat.totient N - 1) * (2 * x) = 2^(Nat.totient N) * x := by
    rw [← mul_assoc, ← pow_succ]
    congr 2
    omega
  rw [e]
  simpa using hφ.mul_right x

theorem pow2 (R : ClassRules P) {x N : ℕ} (hN : Odd N) (h : P x N) (k : ℕ) : P (2^k * x) N := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [pow_succ', mul_assoc]; exact R.dbl hN ih

theorem three1 (R : ClassRules P) {x N : ℕ} (hN : Odd N) (h : P x N) :
    P (3 * x + 1) (3 * N) := by
  have h3 : Odd (3 * N) := (by decide : Odd 3).mul hN
  obtain ⟨y, hy⟩ := half_exists h3 (3 * x + 1)
  have hP : P y (3 * N) := R.odd h fun _ hn => (hn.mul_left 2).trans hy
  exact R.congr (R.dbl h3 hP) hy.symm

theorem three2 (R : ClassRules P) {x N : ℕ} (hN : Odd N) (h : P x N) :
    P (3 * x + 2) (3 * N) := by
  have h3 : Odd (3 * N) := (by decide : Odd 3).mul hN
  obtain ⟨y, hy⟩ := half_exists hN x
  have h1 := R.dbl h3 (R.three1 hN (R.halve h hy))
  apply R.congr h1
  have := (hy.mul_left' 3).add_right 2
  rw [show 3 * (2 * y) + 2 = 2 * (3 * y + 1) by ring] at this
  exact this.symm

/-- The binary part of a modulus is removed by following the forced first steps. -/
theorem strip (R : ClassRules P) (e : ℕ) : ∀ c N : ℕ, P c (2^e * N) →
    ∃ c' N', N ∣ N' ∧ (Odd N → Odd N') ∧ P c' N' := by
  induction e with
  | zero => intro c N h; exact ⟨c, N, dvd_rfl, id, by simpa using h⟩
  | succ e ih =>
    intro c N h
    rcases Nat.even_or_odd c with hc | hc
    · have hc2 : 2 * (c / 2) = c := Nat.mul_div_cancel' hc.two_dvd
      refine ih (c / 2) N (R.half h fun n hn => ?_)
      have := hn.mul_left' 2
      rwa [hc2, show 2 * (2^e * N) = 2^(e+1) * N by ring] at this
    · have hy : 2 * ((3 * c + 1) / 2) = 3 * c + 1 := by
        obtain ⟨k, rfl⟩ := hc
        omega
      have h' : P ((3 * c + 1) / 2) (2^e * (3 * N)) := R.odd h fun n hn => by
        have := hn.mul_left' 2
        rwa [hy, show 2 * (2^e * (3 * N)) = 3 * (2^(e+1) * N) by ring] at this
      obtain ⟨c', N', hd, ho, hp⟩ := ih _ _ h'
      exact ⟨c', N', (Dvd.intro_left 3 rfl).trans hd,
        fun hN => ho ((by decide : Odd 3).mul hN), hp⟩

/-- From one class of an odd modulus, one refinement of the modulus carries the
predicate to every integer prime to three. -/
theorem saturate_odd (R : ClassRules P) {x0 N : ℕ} (hN : Odd N) (h : P x0 N) :
    ∃ Rs : ℕ, ∀ t : ℕ, ¬ 3 ∣ t → P t (3^Rs * N) := by
  obtain ⟨b, q, hq3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.pos.ne' 3 (by norm_num)
  have hqodd : Odd q := (Nat.odd_mul.mp hN).2
  have c2 : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hqodd
  have c3 : Nat.Coprime 3 q := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hq3
  obtain ⟨hφ, h2φ⟩ := two_totient hqodd
  have h3φ : 3^(Nat.totient q) ≡ 1 [MOD q] := Nat.ModEq.pow_totient c3
  set φ := Nat.totient q with hφdef
  have hodd (r : ℕ) : Odd (3^r * (3^b * q)) := ((by decide : Odd 3).pow).mul hN
  -- iterating `x ↦ 3x+1`
  have iter31 : ∀ j r x, P x (3^r * (3^b * q)) →
      ∃ x', P x' (3^(r+j) * (3^b * q)) ∧ 2 * x' + 1 = 3^j * (2 * x + 1) := by
    intro j
    induction j with
    | zero => intro r x hx; exact ⟨x, hx, by simp⟩
    | succ j ih =>
      intro r x hx
      obtain ⟨x', hx', e⟩ := ih r x hx
      have := R.three1 (hodd _) hx'
      rw [show 3 * (3^(r+j) * (3^b * q)) = 3^(r+(j+1)) * (3^b * q) by ring] at this
      exact ⟨3 * x' + 1, this, by
        rw [show 2 * (3 * x' + 1) + 1 = 3 * (2 * x' + 1) by ring, e]; ring⟩
  have cancel2 : ∀ u v : ℕ, 2 * u + 1 ≡ 2 * v + 1 [MOD q] → u ≡ v [MOD q] := fun u v huv =>
    Nat.ModEq.cancel_left_of_coprime (c := 2) c2.symm (Nat.ModEq.add_right_cancel' 1 huv)
  -- the ternary level of `4^φ - 1`
  have h4 : 4^φ % 3 = 1 := by
    have : 4^φ ≡ 1 [MOD 3] := by simpa using (show 4 ≡ 1 [MOD 3] by decide).pow φ
    exact this
  have h4pos : 4 ≤ 4^φ := by
    calc 4 = 4^1 := by norm_num
      _ ≤ 4^φ := Nat.pow_le_pow_right (by norm_num) hφ
  obtain ⟨s, m, hm, hsm⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show 4^φ - 1 ≠ 0 by omega) 3 (by norm_num)
  have hs : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exfalso; apply hm; rw [pow_zero, one_mul] at hsm; omega
    · exact hs
  have hwN : 4^φ = 1 + 3^s * m := by omega
  have hw : ((4:ℤ)^φ) = 1 + 3^s * (m:ℤ) := by exact_mod_cast hwN
  have hmZ : ¬ (3:ℤ) ∣ (m:ℤ) := by exact_mod_cast hm
  have hθq : 4^φ ≡ 1 [MOD q] := by
    have := h2φ.pow 2
    rwa [← pow_mul, mul_comm, pow_mul, one_pow, show 2^2 = 4 by norm_num] at this
  have h3L : 3^(φ * s) ≡ 1 [MOD q] := by
    rw [pow_mul]; simpa using h3φ.pow s
  -- translation by one modulo `q`, landing on the ternary point `-1/2`
  have D3 : ∀ s' : ℕ, ∃ r x', P x' (3^r * (3^b * q)) ∧ x' ≡ x0 + s' [MOD q] ∧
      3^s ∣ 2 * x' + 1 := by
    intro s'
    induction s' with
    | zero =>
      obtain ⟨x1, hx1, e1⟩ := iter31 (φ * s) 0 x0 (by simpa using h)
      refine ⟨_, x1, hx1, cancel2 _ _ ?_, ?_⟩
      · rw [e1]; simpa using h3L.mul_right (2 * x0 + 1)
      · rw [e1]
        exact (pow_dvd_pow 3 (Nat.le_mul_of_pos_left s hφ)).mul_right _
    | succ s' ih =>
      obtain ⟨r, x1, hx1, hmod, -⟩ := ih
      obtain ⟨x2, hx2, e2⟩ := iter31 (φ - 1) r x1 hx1
      have hx3 := R.three2 (hodd _) hx2
      rw [show 3 * (3^(r + (φ - 1)) * (3^b * q)) = 3^(r + (φ - 1) + 1) * (3^b * q) by ring]
        at hx3
      obtain ⟨x4, hx4, e4⟩ := iter31 (φ * s) _ _ hx3
      have e5 : 2 * x4 + 1 = 3^(φ * s) * (3^φ * (2 * x1 + 1) + 2) := by
        rw [e4]
        congr 1
        have : 3^φ = 3 * 3^(φ - 1) := by rw [← pow_succ']; congr 1; omega
        rw [this, mul_assoc, ← e2]; ring
      refine ⟨_, x4, hx4, ?_, ?_⟩
      · have := h3L.mul ((h3φ.mul_right (2 * x1 + 1)).add_right 2)
        rw [← e5, show 1 * (1 * (2 * x1 + 1) + 2) = 2 * (x1 + 1) + 1 by ring] at this
        exact (cancel2 _ _ this).trans (hmod.add_right 1)
      · rw [e5]
        exact (pow_dvd_pow 3 (Nat.le_mul_of_pos_left s hφ)).mul_right _
  choose rr xx hreach hmodq hdiv using D3
  refine ⟨(Finset.range q).sup rr, fun t ht => ?_⟩
  set Rs := (Finset.range q).sup rr with hRs
  have htZ : ¬ (3:ℤ) ∣ (t:ℤ) := by exact_mod_cast ht
  obtain ⟨k1, hk1⟩ := pow_two_hits s (-(2 * (t:ℤ))) (by omega)
  have hinv : 2^k1 * 2^(k1 * (φ - 1)) ≡ 1 [MOD q] := by
    rw [← pow_add, show k1 + k1 * (φ - 1) = φ * k1 by
      obtain ⟨p, hp⟩ : ∃ p, φ = p + 1 := ⟨φ - 1, by omega⟩
      rw [hp]; simp; ring, pow_mul]
    simpa using h2φ.pow k1
  set inv := 2^(k1 * (φ - 1)) with hinvdef
  set s' := (t * inv + x0 * (q - 1)) % q with hs'
  have hs'q : s' < q := Nat.mod_lt _ hqodd.pos
  have hx0s : x0 + s' ≡ t * inv [MOD q] := by
    have h1 : s' ≡ t * inv + x0 * (q - 1) [MOD q] := Nat.mod_modEq _ _
    have h2 : x0 + (t * inv + x0 * (q - 1)) = t * inv + q * x0 := by
      obtain ⟨p, hp⟩ : ∃ p, q = p + 1 := ⟨q - 1, by have := hqodd.pos; omega⟩
      rw [hp]; simp; ring
    have h3 : t * inv + q * x0 ≡ t * inv [MOD q] :=
      (Nat.ModEq.refl (t * inv)).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right q x0))
    exact ((h1.add_left x0).trans (by rw [h2])).trans h3
  have hle : rr s' ≤ Rs := Finset.le_sup (Finset.mem_range.mpr hs'q)
  have hP : P (xx s') (3^Rs * (3^b * q)) :=
    R.refine (hreach s') (mul_dvd_mul_right (pow_dvd_pow 3 hle) _)
  set x' := xx s' with hx'
  -- matching modulo `q` and modulo `3^s`
  have hzq : 2^k1 * x' ≡ t [MOD q] := by
    have h1 := ((hmodq s').trans hx0s).mul_left (2^k1)
    have h2 : 2^k1 * (t * inv) = t * (2^k1 * inv) := by ring
    rw [h2] at h1
    exact h1.trans (by simpa using hinv.mul_left t)
  have hz3 : (3:ℤ)^s ∣ ((2^k1 * x' : ℕ) : ℤ) - t := by
    have hd : (3:ℤ)^s ∣ 2 * (x':ℤ) + 1 := by exact_mod_cast hdiv s'
    have h2 : (3:ℤ)^s ∣ (((2^k1 * x' : ℕ) : ℤ) - t) * 2 := by
      have := (hd.mul_left (2^k1)).sub hk1
      push_cast
      convert this using 1
      ring
    exact (IsCoprime.pow_left (show IsCoprime (3:ℤ) 2 from ⟨1, -1, by norm_num⟩)).dvd_of_dvd_mul_right h2
  obtain ⟨i, hi⟩ := lift_pow ((4:ℤ)^φ) m s hs hw hmZ (Rs + b) ((2^k1 * x' : ℕ) : ℤ) t htZ hz3
  have hz : (4^φ)^i * (2^k1 * x') ≡ t [MOD 3^(Rs + b) * q] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul
      (Nat.Coprime.pow_left _ c3)).mp
    constructor
    · apply Nat.ModEq.symm
      apply (Nat.modEq_iff_dvd).mpr
      push_cast at hi ⊢
      exact hi
    · simpa using (hθq.pow i).mul hzq
  have hfin : P ((4^φ)^i * (2^k1 * x')) (3^Rs * (3^b * q)) := by
    have e4 : (4^φ)^i = 2^(2 * φ * i) := by
      rw [← pow_mul, show (4:ℕ) = 2^2 by norm_num, ← pow_mul, mul_assoc]
    have := R.pow2 (hodd Rs) hP (2 * φ * i + k1)
    rwa [pow_add, mul_assoc, ← e4] at this
  apply R.congr hfin
  rw [show 3^Rs * (3^b * q) = 3^(Rs + b) * q by ring]
  exact hz.symm

/-- The full saturation: one class of any positive modulus reaches, at one common
modulus, every integer prime to three. -/
theorem saturate (R : ClassRules P) {c M : ℕ} (hM : 0 < M) (h : P c M) :
    ∃ Ns : ℕ, 0 < Ns ∧ ∀ t : ℕ, ¬ 3 ∣ t → P t Ns := by
  obtain ⟨e, N0, hodd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hM.ne'
  obtain ⟨c', N', -, ho, hp⟩ := R.strip e c N0 h
  obtain ⟨Rs, hR⟩ := R.saturate_odd (ho hodd) hp
  exact ⟨3^Rs * N', Nat.mul_pos (by positivity) (ho hodd).pos, hR⟩

end ClassRules

/-! ## Forward-invariant sets of the frozen map -/

/-- Forward invariance on positive starts. -/
def ForwardInvariant (T : ℕ → ℕ) (S : Set ℕ) : Prop := ∀ n, 0 < n → n ∈ S → T n ∈ S

/-- `S` contains every positive member of the class of `c` modulo `M`. -/
def ContainsClass (S : Set ℕ) (c M : ℕ) : Prop := ∀ n, 0 < n → n ≡ c [MOD M] → n ∈ S

theorem step_two_mul (n : ℕ) : Collatz.step (2 * n) = n := by simp [Collatz.step]

theorem step_odd {n : ℕ} (h : n % 2 = 1) : Collatz.step n = 3 * n + 1 := by
  simp [Collatz.step, h]

theorem containsClass_rules {S : Set ℕ} (hS : ForwardInvariant Collatz.step S) :
    ClassRules (ContainsClass S) where
  restrict := fun h hc n hn hm => h n hn (hc n hm)
  half := fun h hc n hn hm => by
    have := hS (2 * n) (by omega) (h (2 * n) (by omega) (hc n hm))
    rwa [step_two_mul] at this
  odd := fun {x N y N'} h hc n hn hm => by
    have h2 := hc n hm
    have h3 : 2 * n % 3 = 1 := by
      have := h2.of_dvd (Dvd.intro N rfl)
      unfold Nat.ModEq at this
      omega
    obtain ⟨w, hw⟩ : ∃ w, 2 * n = 3 * w + 1 := ⟨(2 * n - 1) / 3, by omega⟩
    have hwx : w ≡ x [MOD N] :=
      Nat.ModEq.mul_left_cancel' (by norm_num : (3:ℕ) ≠ 0)
        (Nat.ModEq.add_right_cancel' 1 (hw ▸ h2))
    have h1 := hS w (by omega) (h w (by omega) hwx)
    rw [step_odd (by omega), ← hw] at h1
    have := hS (2 * n) (by omega) h1
    rwa [step_two_mul] at this

/-- **Progression saturation.** A forward-invariant set of the frozen map that contains
one full residue class of one positive modulus contains every positive integer prime to
three. -/
theorem progression_saturation {S : Set ℕ} (hS : ForwardInvariant Collatz.step S) {c M : ℕ}
    (hM : 0 < M) (h : ContainsClass S c M) {t : ℕ} (ht0 : 0 < t) (ht : ¬ 3 ∣ t) : t ∈ S := by
  obtain ⟨Ns, -, hN⟩ := (containsClass_rules hS).saturate hM h
  exact hN t ht t ht0 (Nat.ModEq.refl _)

/-- **Residue-universal backward trees.** Every target prime to three has a predecessor
in every residue class of every modulus, above any prescribed bound. -/
theorem backward_tree_meets_every_class {t : ℕ} (ht0 : 0 < t) (ht : ¬ 3 ∣ t) {M : ℕ}
    (hM : 0 < M) (c L : ℕ) : ∃ n k, L < n ∧ n ≡ c [MOD M] ∧ Collatz.iter k n = t := by
  by_contra hno
  push Not at hno
  let S : Set ℕ := {n | ∀ k, Collatz.iter k n ≠ t}
  have hS : ForwardInvariant Collatz.step S := fun n _ hn k => hn (k + 1)
  have e : M * (L + 2) = M * (L + 1) + M := by ring
  have hL : L + 1 ≤ M * (L + 1) := Nat.le_mul_of_pos_left _ hM
  have hcM : c % M < M := Nat.mod_lt _ hM
  have hcl : ContainsClass S (c % M + M * (L + 1)) (M * (L + 2)) := by
    intro n _ hm k
    apply hno n k
    · have h1 : n % (M * (L + 2)) = (c % M + M * (L + 1)) % (M * (L + 2)) := hm
      rw [Nat.mod_eq_of_lt (a := c % M + M * (L + 1)) (b := M * (L + 2)) (by omega)] at h1
      have := Nat.mod_le n (M * (L + 2))
      omega
    · have h1 := hm.of_dvd (Dvd.intro (L + 2) rfl)
      have h2 : c % M + M * (L + 1) ≡ c [MOD M] := by
        have := (Nat.mod_modEq c M).add (Nat.modEq_zero_iff_dvd.mpr (Dvd.intro (L + 1) rfl))
        simpa using this
      exact h1.trans h2
  exact progression_saturation hS (Nat.mul_pos hM (by omega)) hcl ht0 ht 0 rfl

private theorem periodic_shift {S : Set ℕ} {M : ℕ} (per : ∀ n, n + M ∈ S ↔ n ∈ S) (a j : ℕ) :
    a + M * j ∈ S ↔ a ∈ S := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ, ← add_assoc, per, ih]

/-- A periodic forward-invariant set is empty on the positive integers or contains every
positive integer prime to three. -/
theorem periodic_invariant_contains_units {S : Set ℕ} {M : ℕ} (hM : 0 < M)
    (per : ∀ n, n + M ∈ S ↔ n ∈ S) (hS : ForwardInvariant Collatz.step S)
    (hne : ∃ n, 0 < n ∧ n ∈ S) {t : ℕ} (ht0 : 0 < t) (ht : ¬ 3 ∣ t) : t ∈ S := by
  obtain ⟨c, -, hc⟩ := hne
  refine progression_saturation hS hM (c := c) (fun n _ hn => ?_) ht0 ht
  have h1 := periodic_shift per (n % M) (n / M)
  have h2 := periodic_shift per (c % M) (c / M)
  rw [Nat.mod_add_div] at h1 h2
  rw [h1, show n % M = c % M from hn, ← h2]
  exact hc

theorem step_not_three_dvd {n : ℕ} (h : ¬ 3 ∣ n) : ¬ 3 ∣ Collatz.step n := by
  unfold Collatz.step
  split <;> omega

/-- The integers prime to three form a proper, nonempty, periodic forward-invariant set.
So the frozen map does have a proper invariant union of residue classes. -/
theorem nonmultiples_invariant :
    ForwardInvariant Collatz.step {n | ¬ 3 ∣ n} ∧ (∀ n, n + 3 ∈ {n : ℕ | ¬ 3 ∣ n} ↔ ¬ 3 ∣ n) ∧
    (1 : ℕ) ∈ {n : ℕ | ¬ 3 ∣ n} ∧ (3 : ℕ) ∉ {n : ℕ | ¬ 3 ∣ n} :=
  ⟨fun _ _ h => step_not_three_dvd h, fun n => by
    show ¬ 3 ∣ n + 3 ↔ ¬ 3 ∣ n
    omega,
    by decide, by simp⟩

/-! ## The residue graphs -/

/-- An edge of the residue graph modulo `M`: some positive start in the first class is
sent into the second. -/
def ResEdge (T : ℕ → ℕ) (M : ℕ) (r r' : ZMod M) : Prop :=
  ∃ n : ℕ, 0 < n ∧ (n : ZMod M) = r ∧ (T n : ZMod M) = r'

/-- A set of residues closed under the edges of the residue graph. -/
def ResClosed (T : ℕ → ℕ) (M : ℕ) (R : Set (ZMod M)) : Prop :=
  ∀ r r', r ∈ R → ResEdge T M r r' → r' ∈ R

/-- Every nonempty closed set of residues, at every modulus, contains the class of one. -/
def RootIrreducible (T : ℕ → ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → ∀ R : Set (ZMod M), R.Nonempty → ResClosed T M R → (1 : ZMod M) ∈ R

/-- Every nonempty closed set of residues of the frozen map contains the class of every
integer prime to three. -/
theorem collatz_closed_contains_units {M : ℕ} (hM : 0 < M) {R : Set (ZMod M)}
    (hne : R.Nonempty) (hR : ResClosed Collatz.step M R) {t : ℕ} (ht : ¬ 3 ∣ t) :
    (t : ZMod M) ∈ R := by
  have : NeZero M := ⟨hM.ne'⟩
  let S : Set ℕ := {n | (n : ZMod M) ∈ R}
  have per : ∀ n, n + M ∈ S ↔ n ∈ S := fun n => by simp [S]
  have hS : ForwardInvariant Collatz.step S := fun n hn h => hR _ _ h ⟨n, hn, rfl, rfl⟩
  obtain ⟨r, hr⟩ := hne
  have hne' : ∃ n, 0 < n ∧ n ∈ S := ⟨r.val + M, by omega, by simpa [S] using hr⟩
  exact periodic_invariant_contains_units hM per hS hne'
    (Nat.pos_of_ne_zero (by rintro rfl; exact ht (dvd_zero 3))) ht

theorem collatz_root_irreducible : RootIrreducible Collatz.step := fun M hM R hne hR => by
  simpa using collatz_closed_contains_units hM hne hR (t := 1) (by decide)

/-- When three does not divide the modulus, the residue graph of the frozen map has no
proper nonempty closed set. -/
theorem collatz_closed_eq_univ {M : ℕ} (hM : 0 < M) (h3 : ¬ 3 ∣ M) {R : Set (ZMod M)}
    (hne : R.Nonempty) (hR : ResClosed Collatz.step M R) : R = Set.univ := by
  have : NeZero M := ⟨hM.ne'⟩
  refine Set.eq_univ_of_forall fun r => ?_
  have hcase : ¬ 3 ∣ r.val ∨ ¬ 3 ∣ r.val + M ∨ ¬ 3 ∣ r.val + 2 * M := by omega
  rcases hcase with h | h | h
  · simpa using collatz_closed_contains_units hM hne hR h
  · simpa using collatz_closed_contains_units hM hne hR h
  · simpa using collatz_closed_contains_units hM hne hR h

/-- When three divides the modulus, the classes prime to three are a closed set, they omit
the zero class, and by `collatz_closed_contains_units` they lie in every nonempty closed
set. They are the unique minimal closed set. -/
theorem nonmultiples_closed {M : ℕ} (h3 : 3 ∣ M) :
    ResClosed Collatz.step M {r | ∃ t : ℕ, ¬ 3 ∣ t ∧ (t : ZMod M) = r} ∧
    (0 : ZMod M) ∉ {r : ZMod M | ∃ t : ℕ, ¬ 3 ∣ t ∧ (t : ZMod M) = r} := by
  constructor
  · rintro r r' ⟨t, ht, rfl⟩ ⟨n, -, hn, rfl⟩
    refine ⟨Collatz.step n, step_not_three_dvd fun hdiv => ht ?_, rfl⟩
    have := ((ZMod.natCast_eq_natCast_iff n t M).mp hn).of_dvd h3
    exact (Nat.modEq_zero_iff_dvd.mp (this.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv)))
  · rintro ⟨t, ht, h0⟩
    exact ht (h3.trans ((ZMod.natCast_eq_zero_iff t M).mp h0))

/-! ## The maps that fail, and the map that does not -/

open Collatz.Wave7.RedTeam.Dynamics (Toy UniversalOne)
open Collatz.Wave9.RedTeam.Joint (Twin)

/-- The interleaved map has the even numbers as a closed residue set avoiding one. -/
theorem twin_reducible : ¬ RootIrreducible Twin := by
  intro h
  have h1 := h 2 (by norm_num) {0} ⟨0, rfl⟩ (by
    rintro r r' hr ⟨n, -, rfl, rfl⟩
    have h2 : 2 ∣ n := (ZMod.natCast_eq_zero_iff n 2).mp hr
    apply (ZMod.natCast_eq_zero_iff _ 2).mpr
    unfold Twin
    rw [ite_eq_right (by omega)]
    exact Dvd.intro _ rfl)
  exact absurd h1 (by decide)

/-- The toy map has the multiples of seven as a closed residue set avoiding one. -/
theorem toy_reducible : ¬ RootIrreducible Toy := by
  intro h
  have h1 := h 7 (by norm_num) {0} ⟨0, rfl⟩ (by
    rintro r r' hr ⟨n, -, rfl, rfl⟩
    obtain ⟨j, rfl⟩ := (ZMod.natCast_eq_zero_iff n 7).mp hr
    apply (ZMod.natCast_eq_zero_iff _ 7).mpr
    exact ⟨(j + j % 2) / 2, by unfold Toy; omega⟩)
  exact absurd h1 (by decide)

/-- The map `n/2`, `3n+d`. -/
def plusStep (d n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + d

/-- For odd `d > 1` the multiples of `d` are a closed residue set avoiding one. This
covers `3n+5` and `3n+7`. -/
theorem plus_reducible {d : ℕ} (hd : 1 < d) (hodd : Odd d) : ¬ RootIrreducible (plusStep d) := by
  intro h
  have : Fact (1 < d) := ⟨hd⟩
  have h1 := h d (by omega) {0} ⟨0, rfl⟩ (by
    rintro r r' hr ⟨n, -, rfl, rfl⟩
    obtain ⟨j, rfl⟩ := (ZMod.natCast_eq_zero_iff n d).mp hr
    apply (ZMod.natCast_eq_zero_iff _ d).mpr
    unfold plusStep
    split
    · rename_i hpar
      have h2 : 2 ∣ j :=
        (Nat.Coprime.dvd_mul_left (Nat.coprime_two_left.mpr hodd)).mp (Nat.dvd_of_mod_eq_zero hpar)
      obtain ⟨i, rfl⟩ := h2
      rw [show d * (2 * i) = 2 * (d * i) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
      exact Dvd.intro _ rfl
    · exact dvd_add (Dvd.intro (3 * j) (by ring)) dvd_rfl)
  exact one_ne_zero h1

/-- The map `n/2`, `3n-1` on the positive integers. -/
def minusStep (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n - 1

private theorem cast_neg_of_add {M a b k : ℕ} (h : a + b = M * k) :
    (a : ZMod M) = -(b : ZMod M) := by
  have h0 : ((a + b : ℕ) : ZMod M) = 0 := by rw [h]; simp
  push_cast at h0
  exact eq_neg_of_add_eq_zero_left h0

private theorem flip_facts {M : ℕ} (hM : 0 < M) {n : ℕ} (hn : 0 < n) :
    0 < 2 * M * n - n ∧ ((2 * M * n - n : ℕ) : ZMod M) = -(n : ZMod M) ∧
    ((Collatz.step (2 * M * n - n) : ℕ) : ZMod M) = -((minusStep n : ℕ) : ZMod M) ∧
    ((minusStep (2 * M * n - n) : ℕ) : ZMod M) = -((Collatz.step n : ℕ) : ZMod M) := by
  have hp : n ≤ M * n := Nat.le_mul_of_pos_left n hM
  have e1 : 2 * M * n = 2 * (M * n) := by ring
  have e2 : M * (2 * n) = 2 * (M * n) := by ring
  have e3 : M * (6 * n) = 6 * (M * n) := by ring
  rw [e1]
  refine ⟨by omega, cast_neg_of_add (k := 2 * n) (by omega), ?_, ?_⟩
  · unfold Collatz.step minusStep
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [ite_eq_left (by omega), ite_eq_left h]
      exact cast_neg_of_add (k := n) (by omega)
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact cast_neg_of_add (k := 6 * n) (by omega)
  · unfold Collatz.step minusStep
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [ite_eq_left (by omega), ite_eq_left h]
      exact cast_neg_of_add (k := n) (by omega)
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact cast_neg_of_add (k := 6 * n) (by omega)

/-- **Sign blindness of congruences.** At every modulus the residue graph of `3n-1` is the
image of the residue graph of the frozen map under negation. No property of the residue
graphs, at any set of moduli, distinguishes the two maps. -/
theorem resEdge_minus_iff {M : ℕ} (hM : 0 < M) (r r' : ZMod M) :
    ResEdge minusStep M r r' ↔ ResEdge Collatz.step M (-r) (-r') := by
  constructor
  · rintro ⟨n, hn, rfl, rfl⟩
    obtain ⟨h0, h1, h2, -⟩ := flip_facts hM hn
    exact ⟨_, h0, h1, h2⟩
  · rintro ⟨n, hn, h1, h2⟩
    obtain ⟨h0, h3, -, h4⟩ := flip_facts hM hn
    exact ⟨_, h0, by rw [h3, h1, neg_neg], by rw [h4, h2, neg_neg]⟩

/-- Every nonempty closed set of residues of `3n-1` contains every class prime to three. -/
theorem minus_closed_contains_units {M : ℕ} (hM : 0 < M) {R : Set (ZMod M)}
    (hne : R.Nonempty) (hR : ResClosed minusStep M R) {t : ℕ} (ht : ¬ 3 ∣ t) :
    (t : ZMod M) ∈ R := by
  obtain ⟨r0, hr0⟩ := hne
  have hcl : ResClosed Collatz.step M {r | -r ∈ R} := fun r r' hr he =>
    hR (-r) (-r') hr ((resEdge_minus_iff hM (-r) (-r')).mpr (by simpa using he))
  have hp : t ≤ M * t := Nat.le_mul_of_pos_left t hM
  have e1 : 3 * M * t = 3 * (M * t) := by ring
  have e2 : M * (3 * t) = 3 * (M * t) := by ring
  have h := collatz_closed_contains_units hM (R := {r | -r ∈ R}) ⟨-r0, by simpa using hr0⟩ hcl
    (t := 3 * M * t - t) (by omega)
  have hc : ((3 * M * t - t : ℕ) : ZMod M) = -(t : ZMod M) :=
    cast_neg_of_add (k := 3 * t) (by omega)
  simpa [hc] using h

theorem minus_root_irreducible : RootIrreducible minusStep := fun M hM R hne hR => by
  simpa using minus_closed_contains_units hM hne hR (t := 1) (by decide)

/-- The second cycle of `3n-1`: the orbit of five returns to five and never meets one. -/
theorem minus_second_cycle : minusStep^[5] 5 = 5 ∧ ∀ k, minusStep^[k] 5 ≠ 1 := by
  refine ⟨by decide, fun k => ?_⟩
  have inv : ∀ k, minusStep^[k] 5 ∈ ({5, 14, 7, 20, 10} : Finset ℕ) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      simp only [Finset.mem_insert, Finset.mem_singleton] at ih
      rcases ih with h | h | h | h | h <;> rw [h] <;> decide
  intro h
  have := inv k
  rw [h] at this
  exact absurd this (by decide)

theorem minus_pos {n : ℕ} (hn : 0 < n) : 0 < minusStep n := by
  unfold minusStep
  split <;> omega

/-- **Irreducibility is necessary, not sufficient.** The map `3n-1` preserves positivity
and is root irreducible, with exactly the residue graphs of the frozen map up to sign, and
has a cycle avoiding one. -/
theorem irreducibility_not_sufficient :
    ¬ ∀ T : ℕ → ℕ, (∀ n, 0 < n → 0 < T n) → RootIrreducible T → UniversalOne T := fun h => by
  obtain ⟨k, hk⟩ := h minusStep (fun _ => minus_pos) minus_root_irreducible 5 (by norm_num)
  exact minus_second_cycle.2 k hk

/-! ## What does separate the two signs: the archimedean side of a cycle -/

/-- Odd steps among the first `k` steps. -/
def oddSteps (T : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => n % 2 + oddSteps T k (T n)

/-- Halvings among the first `k` steps. -/
def evenSteps (T : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => (1 - n % 2) + evenSteps T k (T n)

/-- Along the frozen map the orbit stays above the linear part `3^K n / 2^S`. -/
theorem plus_orbit_sign (p : ℕ) : ∀ n : ℕ, 0 < n →
    3^(oddSteps Collatz.step p n) * n ≤ 2^(evenSteps Collatz.step p n) * Collatz.step^[p] n ∧
    (0 < oddSteps Collatz.step p n →
      3^(oddSteps Collatz.step p n) * n < 2^(evenSteps Collatz.step p n) * Collatz.step^[p] n) := by
  induction p with
  | zero => intro n _; simp [oddSteps, evenSteps]
  | succ p ih =>
    intro n hn
    simp only [oddSteps, evenSteps, Function.iterate_succ_apply]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      obtain ⟨h1, h2⟩ := ih m (by omega)
      rw [step_two_mul, h, Nat.sub_zero, zero_add, pow_add, pow_one]
      exact ⟨by nlinarith, fun hk => by nlinarith [h2 hk]⟩
    · obtain ⟨h1, -⟩ := ih (3 * n + 1) (by omega)
      rw [step_odd h, h, Nat.sub_self, zero_add, pow_add, pow_one]
      have hpos : 0 < 3^(oddSteps Collatz.step p (3 * n + 1)) := by positivity
      have hlt : 3 * 3^(oddSteps Collatz.step p (3 * n + 1)) * n <
          2^(evenSteps Collatz.step p (3 * n + 1)) * Collatz.step^[p] (3 * n + 1) := by nlinarith
      exact ⟨hlt.le, fun _ => hlt⟩

/-- Along `3n-1` the orbit stays below the linear part. -/
theorem minus_orbit_sign (p : ℕ) : ∀ n : ℕ, 0 < n →
    2^(evenSteps minusStep p n) * minusStep^[p] n ≤ 3^(oddSteps minusStep p n) * n ∧
    (0 < oddSteps minusStep p n →
      2^(evenSteps minusStep p n) * minusStep^[p] n < 3^(oddSteps minusStep p n) * n) := by
  induction p with
  | zero => intro n _; simp [oddSteps, evenSteps]
  | succ p ih =>
    intro n hn
    simp only [oddSteps, evenSteps, Function.iterate_succ_apply]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      obtain ⟨h1, h2⟩ := ih m (by omega)
      have hs : minusStep (2 * m) = m := by simp [minusStep]
      rw [hs, h, Nat.sub_zero, zero_add, pow_add, pow_one]
      exact ⟨by nlinarith, fun hk => by nlinarith [h2 hk]⟩
    · have hs : minusStep n = 3 * n - 1 := by simp [minusStep, h]
      obtain ⟨h1, -⟩ := ih (3 * n - 1) (by omega)
      rw [hs, h, Nat.sub_self, zero_add, pow_add, pow_one]
      have hpos : 0 < 3^(oddSteps minusStep p (3 * n - 1)) := by positivity
      have hsub : 3 * n - 1 + 1 = 3 * n := by omega
      have hlt : 2^(evenSteps minusStep p (3 * n - 1)) * minusStep^[p] (3 * n - 1) <
          3 * 3^(oddSteps minusStep p (3 * n - 1)) * n := by nlinarith
      exact ⟨hlt.le, fun _ => hlt⟩

/-- **The sign of a cycle.** A cycle of the frozen map with an odd step has `3^K < 2^S`. -/
theorem plus_cycle_sign {p n : ℕ} (hn : 0 < n) (hc : Collatz.step^[p] n = n)
    (hK : 0 < oddSteps Collatz.step p n) :
    3^(oddSteps Collatz.step p n) < 2^(evenSteps Collatz.step p n) := by
  have := (plus_orbit_sign p n hn).2 hK
  rw [hc] at this
  exact Nat.lt_of_mul_lt_mul_right this

/-- A cycle of `3n-1` with an odd step has `2^S < 3^K`. -/
theorem minus_cycle_sign {p n : ℕ} (hn : 0 < n) (hc : minusStep^[p] n = n)
    (hK : 0 < oddSteps minusStep p n) :
    2^(evenSteps minusStep p n) < 3^(oddSteps minusStep p n) := by
  have := (minus_orbit_sign p n hn).2 hK
  rw [hc] at this
  exact Nat.lt_of_mul_lt_mul_right this

/-- The step counts of the three cycles in question. -/
theorem cycle_counts :
    (oddSteps Collatz.step 3 1 = 1 ∧ evenSteps Collatz.step 3 1 = 2) ∧
    (oddSteps minusStep 2 1 = 1 ∧ evenSteps minusStep 2 1 = 1) ∧
    (oddSteps minusStep 5 5 = 2 ∧ evenSteps minusStep 5 5 = 3) := by decide

/-- The unit equation on the side of the frozen map has one solution with an odd step. -/
theorem two_pow_eq_three_pow_add_one {S K : ℕ} (h : 2^S = 3^K + 1) :
    (S = 1 ∧ K = 0) ∨ (S = 2 ∧ K = 1) := by
  have h3 : ∀ K : ℕ, 3^K % 8 = 1 ∨ 3^K % 8 = 3 := by
    intro K
    induction K with
    | zero => simp
    | succ K ih => rw [pow_succ]; omega
  have hS : S < 3 := by
    by_contra hS
    obtain ⟨u, rfl⟩ : ∃ u, S = u + 3 := ⟨S - 3, by omega⟩
    have := h3 K
    rw [pow_add] at h
    omega
  interval_cases S
  · have : 0 < 3^K := by positivity
    omega
  · left; refine ⟨rfl, ?_⟩
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · rfl
    · have : 3^1 ≤ 3^K := Nat.pow_le_pow_right (by norm_num) hK
      omega
  · right; refine ⟨rfl, ?_⟩
    have h1 : (3:ℕ)^K = 3^1 := by omega
    exact Nat.pow_right_injective (by norm_num) h1

/-- The unit equation on the side of `3n-1` has two: the cycles through one and through
five. -/
theorem three_pow_eq_two_pow_add_one {S K : ℕ} (h : 3^K = 2^S + 1) :
    (K = 1 ∧ S = 1) ∨ (K = 2 ∧ S = 3) := by
  have h3 : ∀ K : ℕ, 3^K % 80 = 1 ∨ 3^K % 80 = 3 ∨ 3^K % 80 = 9 ∨ 3^K % 80 = 27 := by
    intro K
    induction K with
    | zero => simp
    | succ K ih => rw [pow_succ]; omega
  have h2 : ∀ S : ℕ, 2^S % 5 ≠ 0 := by
    intro S
    induction S with
    | zero => simp
    | succ S ih => rw [pow_succ]; omega
  have hS : S < 4 := by
    by_contra hS
    obtain ⟨u, rfl⟩ : ∃ u, S = u + 4 := ⟨S - 4, by omega⟩
    have a := h3 K
    have b := h2 (u + 4)
    rw [pow_add] at h b
    omega
  have key : ∀ m : ℕ, 3^K = m → (m = 3 → K = 1) ∧ (m = 9 → K = 2) := fun m hm =>
    ⟨fun e => Nat.pow_right_injective (by norm_num : 2 ≤ 3) (by show 3^K = 3^1; rw [hm, e]),
     fun e => Nat.pow_right_injective (by norm_num : 2 ≤ 3) (by show 3^K = 3^2; rw [hm, e])⟩
  have hk := h3 K
  interval_cases S
  · omega
  · exact Or.inl ⟨(key 3 (by omega)).1 rfl, rfl⟩
  · omega
  · exact Or.inr ⟨(key 9 (by omega)).2 rfl, rfl⟩

end Collatz.Wave10.Irreducibility

namespace Collatz.Wave10.ShellDecay

open Finset Filter Collatz.Theory Collatz.Wave9.Multiscale Collatz.Wave8.Quant
open Collatz.Wave3.DensityAmplification (Basin)
open Collatz.Wave10.Irreducibility

/-! ## The bad set is closed under every move of the Collatz graph -/

theorem bad_iff {n : ℕ} : n ∈ badStarts ↔ 0 < n ∧ ∀ k, Collatz.iter k n ≠ 1 :=
  ⟨fun ⟨hn, hb⟩ => ⟨hn, fun k hk => hb ⟨hn, k, hk⟩⟩, fun ⟨hn, h⟩ => ⟨hn, fun ⟨_, k, hk⟩ => h k hk⟩⟩

theorem bad_two_mul {n : ℕ} : 2 * n ∈ badStarts ↔ n ∈ badStarts := by
  rw [bad_iff, bad_iff]
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨by omega, fun k hk => h (k + 1) ?_⟩
    change Collatz.iter k (Collatz.step (2 * n)) = 1
    rwa [step_two_mul]
  · rintro ⟨h0, h⟩
    refine ⟨by omega, fun k hk => ?_⟩
    cases k with
    | zero => change 2 * n = 1 at hk; omega
    | succ k =>
      change Collatz.iter k (Collatz.step (2 * n)) = 1 at hk
      rw [step_two_mul] at hk
      exact h k hk

theorem bad_odd_pred {w : ℕ} (hw : w % 2 = 1) (h : 3 * w + 1 ∈ badStarts) : w ∈ badStarts := by
  rw [bad_iff] at h ⊢
  refine ⟨by omega, fun k hk => ?_⟩
  cases k with
  | zero =>
    change w = 1 at hk
    subst hk
    exact h.2 2 (by decide)
  | succ k =>
    change Collatz.iter k (Collatz.step w) = 1 at hk
    rw [step_odd hw] at hk
    exact h.2 k hk

private theorem iter_four_mul_add_one (k m : ℕ) :
    Collatz.iter (k + 3) (4 * m + 1) = Collatz.iter k (3 * m + 1) := by
  have s1 : Collatz.step (4 * m + 1) = 2 * (2 * (3 * m + 1)) := by
    rw [step_odd (by omega)]; ring
  change Collatz.iter k (Collatz.step (Collatz.step (Collatz.step (4 * m + 1)))) = _
  rw [s1, step_two_mul, step_two_mul]

theorem bad_four_mul_add_one {m : ℕ} (hm : m % 2 = 1) :
    4 * m + 1 ∈ badStarts ↔ m ∈ badStarts := by
  rw [bad_iff, bad_iff]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨by omega, fun k hk => ?_⟩
    cases k with
    | zero =>
      change m = 1 at hk
      subst hk
      exact h 5 (by decide)
    | succ k =>
      change Collatz.iter k (Collatz.step m) = 1 at hk
      rw [step_odd hm] at hk
      exact h (k + 3) (by rw [iter_four_mul_add_one]; exact hk)
  · rintro ⟨h0, h⟩
    refine ⟨by omega, fun k hk => ?_⟩
    have s1 : Collatz.step (4 * m + 1) = 12 * m + 4 := by rw [step_odd (by omega)]; ring
    have s2 : Collatz.step (12 * m + 4) = 6 * m + 2 := by
      rw [show 12 * m + 4 = 2 * (6 * m + 2) by ring, step_two_mul]
    rcases k with _ | _ | _ | k
    · change 4 * m + 1 = 1 at hk; omega
    · change Collatz.step (4 * m + 1) = 1 at hk; omega
    · change Collatz.step (Collatz.step (4 * m + 1)) = 1 at hk
      rw [s1, s2] at hk; omega
    · rw [iter_four_mul_add_one] at hk
      apply h (k + 1)
      change Collatz.iter k (Collatz.step m) = 1
      rwa [step_odd hm]

/-! ## Every dyadic shell carries the Krasikov–Lagarias count, up to one logarithm -/

open scoped Classical in
/-- The bad starts in the dyadic shell `(X/2, X]`. -/
noncomputable def shellCount (X : ℕ) : ℕ := ((Ioc (X / 2) X).filter (· ∈ badStarts)).card

open scoped Classical in
private noncomputable def oddCount (X : ℕ) : ℕ :=
  ((Ioc 0 X).filter (fun n => n ∈ badStarts ∧ n % 2 = 1)).card

theorem count_split_shell (X : ℕ) :
    countingFn badStarts X = countingFn badStarts (X / 2) + shellCount X := by
  classical
  unfold countingFn shellCount
  rw [← card_union_of_disjoint, ← filter_union,
    Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.div_le_self X 2)]
  exact disjoint_left.mpr fun n h1 h2 => by
    simp only [mem_filter, mem_Ioc] at h1 h2
    omega

private theorem count_split_odd (X : ℕ) :
    countingFn badStarts X = countingFn badStarts (X / 2) + oddCount X := by
  classical
  unfold countingFn oddCount
  have hsplit := card_filter_add_card_filter_not
    (s := (Ioc 0 X).filter (· ∈ badStarts)) (fun n => n % 2 = 1)
  rw [filter_filter, filter_filter] at hsplit
  rw [← hsplit, add_comm]
  congr 1
  refine card_nbij' (fun n => n / 2) (fun n => 2 * n) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_coe, mem_filter, mem_Ioc] at hn ⊢
    obtain ⟨⟨h0, hX⟩, hb, hpar⟩ := hn
    have e : 2 * (n / 2) = n := by omega
    exact ⟨⟨by omega, by omega⟩, bad_two_mul.mp (by rw [e]; exact hb)⟩
  · intro n hn
    simp only [mem_coe, mem_filter, mem_Ioc] at hn ⊢
    exact ⟨⟨by omega, by omega⟩, bad_two_mul.mpr hn.2, by omega⟩
  · intro n hn
    simp only [mem_coe, mem_filter, mem_Ioc] at hn
    show 2 * (n / 2) = n
    omega
  · intro n _
    show 2 * n / 2 = n
    omega

private theorem oddCount_mono {X Y : ℕ} (h : X ≤ Y) : oddCount X ≤ oddCount Y := by
  classical
  exact card_le_card (filter_subset_filter _ (Ioc_subset_Ioc_right h))

/-- **Dyadic shells.** The bad starts up to `X` number at most `⌊log₂ X⌋ + 1` times the bad
starts in the single shell `(X/2, X]`. -/
theorem bad_count_le_log_shell (X : ℕ) :
    countingFn badStarts X ≤ (Nat.log 2 X + 1) * shellCount X := by
  have hso (Y : ℕ) : shellCount Y = oddCount Y := by
    have := count_split_shell Y
    have := count_split_odd Y
    omega
  induction X using Nat.strong_induction_on with
  | _ X ih =>
    rcases Nat.lt_or_ge X 2 with hX | hX
    · have h0 : countingFn badStarts (X / 2) = 0 := by
        have : X / 2 = 0 := by omega
        rw [this]; simp [countingFn]
      rw [count_split_shell X, h0, zero_add]
      exact Nat.le_mul_of_pos_left _ (by omega)
    · have hlog : Nat.log 2 X = Nat.log 2 (X / 2) + 1 :=
        Nat.log_of_one_lt_of_le (by norm_num) hX
      have h1 := ih (X / 2) (by omega)
      have h2 : shellCount (X / 2) ≤ shellCount X := by
        rw [hso, hso]; exact oddCount_mono (Nat.div_le_self X 2)
      calc countingFn badStarts X = countingFn badStarts (X / 2) + shellCount X :=
            count_split_shell X
        _ ≤ (Nat.log 2 (X / 2) + 1) * shellCount X + shellCount X :=
            Nat.add_le_add_right (h1.trans (Nat.mul_le_mul_left _ h2)) _
        _ = (Nat.log 2 X + 1) * shellCount X := by rw [hlog]; ring

/-- A count in a dyadic shell is at most `X` times its harmonic mass. -/
theorem shellCount_le_mass {X : ℕ} (hX : 0 < X) :
    (shellCount X : ℝ) ≤ (X : ℝ) * terminalMass badStarts (X / 2) X := by
  have h1 := terminal_count_step badStarts (Nat.div_le_self X 2) hX
  have h2 : (countingFn badStarts X : ℝ) =
      (countingFn badStarts (X / 2) : ℝ) + shellCount X := by
    exact_mod_cast count_split_shell X
  linarith

/-- **All-shells amplification.** One failure forces at least
`c X^(21/25) / (⌊log₂ X⌋ + 1)` bad starts in every dyadic shell `(X/2, X]` above the anchor,
and harmonic mass at least `c X^(-4/25) / (⌊log₂ X⌋ + 1)` there. -/
theorem bad_shell_growth (fail : ¬ Collatz.Conjecture) :
    ∃ a : ℕ, 0 < a ∧ ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, a ≤ X →
      c * (X : ℝ)^klHighExponent ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) * shellCount X ∧
      c * (X : ℝ)^klHighExponent ≤
        ((Nat.log 2 X + 1 : ℕ) : ℝ) * ((X : ℝ) * terminalMass badStarts (X / 2) X) := by
  obtain ⟨a, ha, -, -, c, hc, low⟩ := bad_growth fail
  refine ⟨a, ha, c, hc, fun X hX => ?_⟩
  have h1 : c * (X : ℝ)^klHighExponent ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) * shellCount X :=
    (low X hX).trans (by exact_mod_cast bad_count_le_log_shell X)
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_left (shellCount_le_mass (by omega))
    (Nat.cast_nonneg _))⟩

/-- **Infinitely many thin shells suffice.** If, for every `ε`, some arbitrarily large
dyadic shell has harmonic mass below `ε X^(-4/25) / (⌊log₂ X⌋ + 1)`, the conjecture holds.
No condition is imposed on the other shells. -/
theorem conjecture_of_cofinal_dyadic_shells
    (thin : ∀ ε : ℝ, 0 < ε → ∃ᶠ X : ℕ in atTop,
      ((Nat.log 2 X + 1 : ℕ) : ℝ) * ((X : ℝ) * terminalMass badStarts (X / 2) X) <
        ε * (X : ℝ)^klHighExponent) : Collatz.Conjecture := by
  by_contra fail
  obtain ⟨a, -, c, hc, low⟩ := bad_shell_growth fail
  obtain ⟨X, hlt, hX⟩ := ((thin c hc).and_eventually (eventually_ge_atTop a)).exists
  exact hlt.not_ge (low X hX).2

theorem terminalMass_anti_left (S : Set ℕ) {A A' X : ℕ} (h : A ≤ A') :
    terminalMass S A' X ≤ terminalMass S A X := by
  classical
  unfold terminalMass
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Ioc_subset_Ioc_left h))
    fun _ _ _ => by positivity

/-- The same statement on the shells `(J^k, J^(k+1)]` of any integer ratio: infinitely many
thin shells of one ratio suffice. Wave 9B needed all but finitely many. -/
theorem conjecture_of_cofinal_geometric_shells (J : ℕ) (hJ : 2 ≤ J)
    (thin : ∀ ε : ℝ, 0 < ε → ∃ᶠ k : ℕ in atTop,
      ((Nat.log 2 (J^(k+1)) + 1 : ℕ) : ℝ) *
        (((J^(k+1) : ℕ) : ℝ) * terminalMass badStarts (J^k) (J^(k+1))) <
        ε * (((J^(k+1) : ℕ) : ℝ))^klHighExponent) : Collatz.Conjecture := by
  apply conjecture_of_cofinal_dyadic_shells
  intro ε hε
  have hmap : Tendsto (fun k : ℕ => J^(k+1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < J)).comp (tendsto_add_atTop_nat 1)
  refine hmap.frequently ((thin ε hε).mono fun k hk => lt_of_le_of_lt ?_ hk)
  have hA : J^k ≤ J^(k+1) / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num), pow_succ]
    exact Nat.mul_le_mul_left _ hJ
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (terminalMass_anti_left badStarts hA) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

/-! ## Residue-class domination -/

open scoped Classical in
/-- Members of `B` up to `X` in the class of `x` modulo `N`. -/
noncomputable def classCount (B : Set ℕ) (x N X : ℕ) : ℕ :=
  ((Ioc 0 X).filter (fun n => n ∈ B ∧ n ≡ x [MOD N])).card

/-- Closed under doubling and under the odd inverse branch. -/
def BackwardClosed (B : Set ℕ) : Prop :=
  (∀ n, n ∈ B → 2 * n ∈ B) ∧ (∀ w, w % 2 = 1 → 3 * w + 1 ∈ B → w ∈ B)

theorem bad_backwardClosed : BackwardClosed badStarts :=
  ⟨fun _ h => bad_two_mul.mpr h, fun _ hw h => bad_odd_pred hw h⟩

theorem classCount_mono (B : Set ℕ) (x N : ℕ) {X Y : ℕ} (h : X ≤ Y) :
    classCount B x N X ≤ classCount B x N Y := by
  classical
  exact card_le_card (filter_subset_filter _ (Ioc_subset_Ioc_right h))

private theorem odd_pull {x N n : ℕ} (h2 : 2 * n ≡ 3 * x + 1 [MOD 3 * N]) :
    2 * n = 3 * ((2 * n - 1) / 3) + 1 ∧ (2 * n - 1) / 3 ≡ x [MOD N] := by
  have h3 : 2 * n % 3 = 1 := by
    have := h2.of_dvd (Dvd.intro N rfl)
    unfold Nat.ModEq at this
    omega
  have hw : 2 * n = 3 * ((2 * n - 1) / 3) + 1 := by omega
  exact ⟨hw, Nat.ModEq.mul_left_cancel' (by norm_num : (3:ℕ) ≠ 0)
    (Nat.ModEq.add_right_cancel' 1 (hw ▸ h2))⟩

/-- Count domination by a fixed source class obeys the class rules. -/
theorem count_rules {B : Set ℕ} (hB : BackwardClosed B) (c0 M0 : ℕ) :
    ClassRules (fun x N => ∃ C : ℕ, ∀ X, classCount B x N X ≤ classCount B c0 M0 (C * X)) where
  restrict := fun {x N x' N'} ⟨C, hC⟩ hc => ⟨C, fun X => le_trans (by
    classical
    refine card_le_card fun n hn => ?_
    simp only [mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.1, hc n hn.2.2⟩) (hC X)⟩
  half := fun {x N y N'} ⟨C, hC⟩ hc => ⟨C * 2, fun X => by
    classical
    rw [mul_assoc]
    refine le_trans ?_ (hC (2 * X))
    refine card_le_card_of_injOn (fun n => 2 * n) (fun n hn => ?_)
      (fun a _ b _ hab => by simpa using hab)
    simp only [mem_coe, mem_filter, mem_Ioc] at hn ⊢
    exact ⟨⟨by omega, by omega⟩, hB.1 n hn.2.1, hc n hn.2.2⟩⟩
  odd := fun {x N y N'} ⟨C, hC⟩ hc => ⟨C, fun X => by
    classical
    refine le_trans ?_ (hC X)
    refine card_le_card_of_injOn (fun n => (2 * n - 1) / 3) (fun n hn => ?_) ?_
    · simp only [mem_coe, mem_filter, mem_Ioc] at hn ⊢
      obtain ⟨hw, hmod⟩ := odd_pull (hc n hn.2.2)
      refine ⟨⟨by omega, by omega⟩, hB.2 _ (by omega) ?_, hmod⟩
      rw [← hw]
      exact hB.1 n hn.2.1
    · intro a ha b hb hab
      simp only [mem_coe, mem_filter, mem_Ioc] at ha hb
      have h1 := (odd_pull (hc a ha.2.2)).1
      have h2 := (odd_pull (hc b hb.2.2)).1
      simp only at hab
      omega⟩

open scoped Classical in
/-- **Domination by any one class.** For a backward-closed set and any residue class of any
positive modulus, the members prime to three up to `X` number at most a constant times the
members of that one class up to a constant multiple of `X`. -/
theorem class_domination {B : Set ℕ} (hB : BackwardClosed B) (c0 : ℕ) {M0 : ℕ} (hM : 0 < M0) :
    ∃ Ns C : ℕ, 0 < Ns ∧ ∀ X, ((Ioc 0 X).filter (fun n => n ∈ B ∧ ¬ 3 ∣ n)).card ≤
      Ns * classCount B c0 M0 (C * X) := by
  have R := count_rules hB c0 M0
  obtain ⟨Ns, hNs, hN⟩ := R.saturate hM ⟨1, fun X => by rw [one_mul]⟩
  have key : ∀ r : ℕ, ∃ C : ℕ, (∃ t, ¬ 3 ∣ t ∧ t % Ns = r) →
      ∀ X, classCount B r Ns X ≤ classCount B c0 M0 (C * X) := by
    intro r
    by_cases hg : ∃ t, ¬ 3 ∣ t ∧ t % Ns = r
    · obtain ⟨t, ht, rfl⟩ := hg
      obtain ⟨C, hC⟩ := R.congr (hN t ht) (Nat.mod_modEq t Ns)
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hg⟩
  choose Cf hCf using key
  refine ⟨Ns, (range Ns).sup Cf, hNs, fun X => ?_⟩
  rw [card_eq_sum_card_fiberwise (f := fun n => n % Ns) (t := range Ns)
    (fun n _ => mem_range.mpr (Nat.mod_lt n hNs))]
  calc _ ≤ ∑ _r ∈ range Ns, classCount B c0 M0 ((range Ns).sup Cf * X) := by
        refine sum_le_sum fun r hr => ?_
        rcases eq_empty_or_nonempty (((Ioc 0 X).filter (fun n => n ∈ B ∧ ¬ 3 ∣ n)).filter
          (fun n => n % Ns = r)) with he | ⟨n, hn⟩
        · rw [he]; simp
        · have hn' := hn
          simp only [mem_filter] at hn'
          have h1 := hCf r ⟨n, hn'.1.2.2, hn'.2⟩ X
          refine le_trans (le_trans (card_le_card fun m hm => ?_) h1)
            (classCount_mono B c0 M0 (Nat.mul_le_mul_right X (le_sup hr)))
          simp only [mem_filter] at hm ⊢
          exact ⟨hm.1.1, hm.1.2.1, hm.2 ▸ (Nat.mod_modEq m Ns).symm⟩
    _ = Ns * _ := by simp

/-! ## Multiples of three are no more numerous than the rest -/

/-- Replace the odd part `m` of `n` by `4m+1`. -/
def lift41 (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else if n % 2 = 0 then 2 * lift41 (n / 2) else 4 * n + 1
termination_by n
decreasing_by omega

private theorem lift41_even {n : ℕ} (hn : 0 < n) (h : n % 2 = 0) :
    lift41 n = 2 * lift41 (n / 2) := by
  rw [lift41]; simp [hn.ne', h]

private theorem lift41_odd {n : ℕ} (h : n % 2 = 1) : lift41 n = 4 * n + 1 := by
  rw [lift41]; simp [show n ≠ 0 by omega, show ¬ n % 2 = 0 by omega]

private theorem lift41_facts (n : ℕ) (hn : 0 < n) :
    n < lift41 n ∧ lift41 n ≤ 5 * n ∧ lift41 n % 2 = n % 2 ∧
    (lift41 n ∈ badStarts ↔ n ∈ badStarts) ∧ (3 ∣ n → ¬ 3 ∣ lift41 n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · obtain ⟨h1, h2, h3, h4, h5⟩ := ih (n / 2) (by omega) (by omega)
      have e : 2 * (n / 2) = n := by omega
      rw [lift41_even hn h]
      refine ⟨by omega, by omega, by omega, ?_, fun hd => ?_⟩
      · rw [bad_two_mul, h4, ← bad_two_mul, e]
      · have := h5 (by omega)
        omega
    · rw [lift41_odd h]
      exact ⟨by omega, by omega, by omega, bad_four_mul_add_one h, fun hd => by omega⟩

private theorem lift41_inj : ∀ n, 0 < n → ∀ m, 0 < m → lift41 n = lift41 m → n = m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn m hm heq
    have pn := (lift41_facts n hn).2.2.1
    have pm := (lift41_facts m hm).2.2.1
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h' : m % 2 = 0 := by omega
      rw [lift41_even hn h, lift41_even hm h'] at heq
      have := ih (n / 2) (by omega) (by omega) (m / 2) (by omega) (by omega)
      omega
    · have h' : m % 2 = 1 := by omega
      rw [lift41_odd h, lift41_odd h'] at heq
      omega

open scoped Classical in
/-- The bad starts up to `X` are at most twice the bad starts prime to three up to `5X`. -/
theorem bad_count_le_nonmultiples (X : ℕ) :
    countingFn badStarts X ≤ 2 * ((Ioc 0 (5 * X)).filter (fun n => n ∈ badStarts ∧ ¬ 3 ∣ n)).card := by
  have hsplit := card_filter_add_card_filter_not
    (s := (Ioc 0 X).filter (· ∈ badStarts)) (fun n => 3 ∣ n)
  rw [filter_filter, filter_filter] at hsplit
  have h1 : ((Ioc 0 X).filter (fun n => n ∈ badStarts ∧ 3 ∣ n)).card ≤
      ((Ioc 0 (5 * X)).filter (fun n => n ∈ badStarts ∧ ¬ 3 ∣ n)).card := by
    refine card_le_card_of_injOn lift41 (fun n hn => ?_) (fun a ha b hb hab => ?_)
    · simp only [mem_coe, mem_filter, mem_Ioc] at hn ⊢
      obtain ⟨f1, f2, -, f4, f5⟩ := lift41_facts n hn.1.1
      exact ⟨⟨by omega, by omega⟩, f4.mpr hn.2.1, f5 hn.2.2⟩
    · simp only [mem_coe, mem_filter, mem_Ioc] at ha hb
      exact lift41_inj a ha.1.1 b hb.1.1 hab
  have h2 : ((Ioc 0 X).filter (fun n => n ∈ badStarts ∧ ¬ 3 ∣ n)).card ≤
      ((Ioc 0 (5 * X)).filter (fun n => n ∈ badStarts ∧ ¬ 3 ∣ n)).card :=
    card_le_card (filter_subset_filter _ (Ioc_subset_Ioc_right (by omega)))
  have h3 : countingFn badStarts X = ((Ioc 0 X).filter (· ∈ badStarts)).card := by
    unfold countingFn; congr
  omega

/-! ## Residue-localized amplification -/

/-- **Every residue class carries the full exponent.** One failure forces, in every residue
class of every positive modulus, at least `κ Y^(21/25)` bad starts up to `Y`, for all large
`Y`. -/
theorem bad_class_growth (fail : ¬ Collatz.Conjecture) {M : ℕ} (hM : 0 < M) (c : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ Y0 : ℕ, ∀ Y : ℕ, Y0 ≤ Y →
      κ * (Y : ℝ)^klHighExponent ≤ classCount badStarts c M Y := by
  classical
  obtain ⟨a, ha, -, -, c0, hc0, low⟩ := bad_growth fail
  obtain ⟨Ns, C, hNs, hdom⟩ := class_domination bad_backwardClosed c hM
  set D : ℕ := (C + 1) * 5 with hD
  have hDpos : 0 < D := by omega
  have hγ : 0 < klHighExponent := klHighExponent_pos
  have hden : (0:ℝ) < (2 * (D:ℝ))^klHighExponent * (2 * Ns) := by positivity
  refine ⟨c0 / ((2 * (D:ℝ))^klHighExponent * (2 * Ns)), div_pos hc0 hden, D * a, fun Y hY => ?_⟩
  set X := Y / D with hXdef
  have hXa : a ≤ X := (Nat.le_div_iff_mul_le hDpos).mpr (by rw [mul_comm]; exact hY)
  have hDX : D * X ≤ Y := Nat.mul_div_le Y D
  have hYlt : Y < D * (X + 1) := Nat.lt_mul_div_succ Y hDpos
  have hcount : (countingFn badStarts X : ℝ) ≤ 2 * Ns * (classCount badStarts c M Y : ℝ) := by
    have h1 := bad_count_le_nonmultiples X
    have h2 := hdom (5 * X)
    have h3 : classCount badStarts c M (C * (5 * X)) ≤ classCount badStarts c M Y :=
      classCount_mono _ _ _ (le_trans (by rw [hD]; nlinarith) hDX)
    have h4 : countingFn badStarts X ≤ 2 * Ns * classCount badStarts c M Y := by
      calc _ ≤ 2 * (Ns * classCount badStarts c M (C * (5 * X))) :=
            h1.trans (Nat.mul_le_mul_left 2 h2)
        _ ≤ 2 * (Ns * classCount badStarts c M Y) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left Ns h3)
        _ = _ := by ring
    exact_mod_cast h4
  have hXY : (Y : ℝ) / (2 * D) ≤ X := by
    rw [div_le_iff₀ (by positivity)]
    have : Y ≤ X * (2 * D) := by nlinarith
    exact_mod_cast this
  have hpow : ((Y : ℝ) / (2 * D))^klHighExponent ≤ (X : ℝ)^klHighExponent :=
    Real.rpow_le_rpow (by positivity) hXY hγ.le
  rw [Real.div_rpow (Nat.cast_nonneg Y) (by positivity)] at hpow
  have hlow := low X hXa
  have hpos : (0:ℝ) < (2 * (D:ℝ))^klHighExponent := by positivity
  have hNsR : (0:ℝ) < Ns := by exact_mod_cast hNs
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  have h5 : c0 * ((Y : ℝ)^klHighExponent / (2 * (D:ℝ))^klHighExponent) ≤
      2 * Ns * (classCount badStarts c M Y : ℝ) :=
    (mul_le_mul_of_nonneg_left hpow hc0.le).trans (hlow.trans hcount)
  rw [mul_div_assoc', div_le_iff₀ hpos] at h5
  nlinarith

/-- **One thin class suffices.** If the bad starts in one residue class of one modulus have
count below `ε Y^(21/25)` at arbitrarily large `Y`, for every `ε`, the conjecture holds. -/
theorem conjecture_of_thin_class {M : ℕ} (hM : 0 < M) (c : ℕ)
    (thin : ∀ ε : ℝ, 0 < ε → ∃ᶠ Y : ℕ in atTop,
      (classCount badStarts c M Y : ℝ) < ε * (Y : ℝ)^klHighExponent) : Collatz.Conjecture := by
  by_contra fail
  obtain ⟨κ, hκ, Y0, low⟩ := bad_class_growth fail hM c
  obtain ⟨Y, hlt, hY⟩ := ((thin κ hκ).and_eventually (eventually_ge_atTop Y0)).exists
  exact hlt.not_ge (low Y hY)

/-- One failure puts bad starts in every residue class of every modulus, above any bound. -/
theorem bad_meets_every_class (fail : ¬ Collatz.Conjecture) {M : ℕ} (hM : 0 < M) (c L : ℕ) :
    ∃ n, L < n ∧ n ≡ c [MOD M] ∧ n ∈ badStarts := by
  obtain ⟨n0, hn0⟩ := Classical.not_forall.mp fail
  obtain ⟨hp, miss⟩ := Classical.not_imp.mp hn0
  obtain ⟨a, ha, hu, -, disj⟩ :=
    Collatz.Wave3.DensityAmplification.bad_orbit_hits_coprime_three hp (fun hit => miss hit.2)
  obtain ⟨n, k, hL, hmod, hk⟩ := backward_tree_meets_every_class ha hu hM c L
  have hn : 0 < n := by omega
  exact ⟨n, hL, hmod, hn, Set.disjoint_left.mp disj ⟨hn, k, hk⟩⟩

end Collatz.Wave10.ShellDecay

namespace Collatz.Wave10.TaoRange

open Finset Collatz.Theory Collatz.Wave8.Quant Collatz.Wave9 Collatz.Wave9.Multiscale

/-! ## The range in which the numerical Tao estimate is vacuous -/

theorem harmonic_Ioc_le {B X : ℕ} (hB : 1 ≤ B) (hBX : B ≤ X) :
    ∑ n ∈ Ioc B X, (n : ℝ)⁻¹ ≤ Real.log X - Real.log B := by
  induction X, hBX using Nat.le_induction with
  | base => simp
  | succ X hBX ih =>
    rw [sum_Ioc_succ_top hBX]
    have hX : (0:ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have h1 : Real.log ((X:ℝ) / (X + 1)) ≤ (X:ℝ) / (X + 1) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hX.ne' (by positivity)] at h1
    have h2 : (X:ℝ) / (X + 1) - 1 = -((X:ℝ) + 1)⁻¹ := by field_simp; ring
    push_cast
    linarith

/-- **The floor bound.** Starts that never reach `B` are larger than `B`, so through any
cutoff their logarithmic density ratio is at most `1 - log B / log X`. -/
theorem floor_trivial_bound {B X : ℕ} (hB : 1 ≤ B) (hBX : B ≤ X) (hX : 2 ≤ X) :
    logDensityRatio (exceptions (fun _ => B)) X ≤ 1 - Real.log B / Real.log X := by
  classical
  have hl : 0 < Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hsum : logSum (exceptions (fun _ => B)) X ≤ Real.log X - Real.log B := by
    refine le_trans ?_ (harmonic_Ioc_le hB hBX)
    unfold logSum
    refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => by positivity)
    obtain ⟨hn1, hn2⟩ := mem_filter.mp hn
    have hlt : B < n := hn2 0
    exact mem_Ioc.mpr ⟨hlt, (mem_Ioc.mp hn1).2⟩
  rw [logDensityRatio, div_le_iff₀ hl]
  have : (1 - Real.log B / Real.log X) * Real.log X = Real.log X - Real.log B := by
    field_simp
  linarith

theorem prefixConstant_ge_eight : (8:ℝ) ≤ Effective.prefixConstant := by
  change 8 ≤ 2 * max _ (4 * max 1 _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num : (0:ℝ) ≤ 2))
  nlinarith only [le_max_left (1:ℝ) ((Real.log TaoCollatz.X_syrSum)^TaoCollatz.c_ladder)]

/-- **Vacuity range.** The Wave 9B bound `prefixConstant / (log B)^c` is below one only
when `log B > 2^1330000000`. The proof uses only `prefixConstant ≥ 8`. -/
theorem tao_bound_vacuous_range {B : ℕ} (hB : 2 ≤ B)
    (h : Effective.prefixConstant / (Real.log B)^(1 / (640000000 * Real.log 2)) < 1) :
    (2:ℝ)^(1330000000:ℝ) < Real.log B := by
  have hlogB : 0 < Real.log (B:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := 1 / (640000000 * Real.log 2) with hc
  have hcpos : 0 < c := by positivity
  have hpow : 0 < (Real.log B)^c := Real.rpow_pos_of_pos hlogB c
  have h8 : (8:ℝ) < (Real.log B)^c := by
    have := (div_lt_one hpow).mp h
    linarith [prefixConstant_ge_eight]
  have h1 : (8:ℝ)^(1 / c) < ((Real.log B)^c)^(1 / c) :=
    Real.rpow_lt_rpow (by norm_num) h8 (by positivity)
  rw [← Real.rpow_mul hlogB.le, mul_one_div_cancel hcpos.ne', Real.rpow_one] at h1
  refine lt_of_le_of_lt ?_ h1
  have e : 1 / c = 640000000 * Real.log 2 := by rw [hc]; field_simp
  have e8 : (8:ℝ) = (2:ℝ)^(3:ℝ) := by
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]; norm_num
  rw [e, e8, ← Real.rpow_mul (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith [Real.log_two_gt_d9]

/-- **A strictly sharper explicit bound on that whole range.** For every floor with
`log B ≤ 2^1330000000`, the floor bound holds and is strictly below the Wave 9B bound. -/
theorem floor_bound_strictly_sharper {B X : ℕ} (hB : 2 ≤ B) (hBX : B ≤ X)
    (hrange : Real.log B ≤ (2:ℝ)^(1330000000:ℝ)) :
    logDensityRatio (exceptions (fun _ => B)) X ≤ 1 - Real.log B / Real.log X ∧
    1 - Real.log B / Real.log X <
      Effective.prefixConstant / (Real.log B)^(1 / (640000000 * Real.log 2)) := by
  refine ⟨floor_trivial_bound (by omega) hBX (by omega), ?_⟩
  have hlogB : 0 < Real.log (B:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  have hlogX : 0 < Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have h1 : (1:ℝ) ≤ Effective.prefixConstant / (Real.log B)^(1 / (640000000 * Real.log 2)) := by
    by_contra hlt
    exact absurd (tao_bound_vacuous_range hB (not_le.mp hlt)) (not_lt.mpr hrange)
  have h2 : 0 < Real.log B / Real.log X := div_pos hlogB hlogX
  linarith

/-- At the verified floor the bad set has logarithmic density ratio at most
`1 - log 1342185472 / log X`. -/
theorem bad_floor_bound {X : ℕ} (hX : 1342185472 ≤ X) :
    logDensityRatio badStarts X ≤ 1 - Real.log 1342185472 / Real.log X := by
  have h := floor_trivial_bound (B := 1342185472) (by norm_num) hX (by omega)
  rw [fixed_exceptions_eq_bad (by decide) certified_floor] at h
  simpa using h

/-- **Ceiling of the present tower.** Whatever the large-deviation slot delivers, the
exponent of the formalized chain is at most one fifth. -/
theorem tower_ceiling :
    TaoCollatz.c_approxToZ ≤ 1 / 5 ∧ TaoCollatz.c_stab ≤ 1 / 5 ∧ TaoCollatz.c_ladder ≤ 1 / 5 := by
  have h1 : TaoCollatz.c_approxToZ ≤ 1 / 5 :=
    (min_le_left _ _).trans (by norm_num [TaoCollatz.c_IyRatio])
  have h2 : TaoCollatz.c_stab ≤ 1 / 5 := (min_le_right _ _).trans h1
  exact ⟨h1, h2, (min_le_right _ _).trans h2⟩

/-- With any exponent up to that ceiling and any prefactor at least one, a fixed-floor
estimate of Tao's shape is at least one half at the verified floor. -/
theorem ceiling_at_floor {c K : ℝ} (hc : c ≤ 1 / 5) (hK : 1 ≤ K) :
    (1 / 2 : ℝ) ≤ K / (Real.log 1342185472)^c := by
  have hL1 : (1:ℝ) ≤ Real.log 1342185472 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  have hL : Real.log (1342185472:ℝ) ≤ 32 := calc
    _ ≤ Real.log ((2:ℝ)^31) := Real.log_le_log (by norm_num) (by norm_num)
    _ ≤ 32 := by rw [Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
  have hpow : (Real.log 1342185472)^c ≤ 2 := calc
    _ ≤ (Real.log 1342185472)^(1 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 hc
    _ ≤ (32:ℝ)^(1 / 5 : ℝ) := Real.rpow_le_rpow (by linarith) hL (by norm_num)
    _ = 2 := by
      rw [show (32:ℝ) = (2:ℝ)^(5:ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
  have hp : 0 < (Real.log 1342185472)^c := Real.rpow_pos_of_pos (by linarith) c
  rw [le_div_iff₀ hp]
  linarith

end Collatz.Wave10.TaoRange

-- Kernel dependencies of every public theorem.
#print axioms Collatz.Wave10.Irreducibility.lift_pow
#print axioms Collatz.Wave10.Irreducibility.pow_two_hits
#print axioms Collatz.Wave10.Irreducibility.ClassRules.congr
#print axioms Collatz.Wave10.Irreducibility.ClassRules.refine
#print axioms Collatz.Wave10.Irreducibility.ClassRules.halve
#print axioms Collatz.Wave10.Irreducibility.ClassRules.dbl
#print axioms Collatz.Wave10.Irreducibility.ClassRules.pow2
#print axioms Collatz.Wave10.Irreducibility.ClassRules.three1
#print axioms Collatz.Wave10.Irreducibility.ClassRules.three2
#print axioms Collatz.Wave10.Irreducibility.ClassRules.strip
#print axioms Collatz.Wave10.Irreducibility.ClassRules.saturate_odd
#print axioms Collatz.Wave10.Irreducibility.ClassRules.saturate
#print axioms Collatz.Wave10.Irreducibility.step_two_mul
#print axioms Collatz.Wave10.Irreducibility.step_odd
#print axioms Collatz.Wave10.Irreducibility.containsClass_rules
#print axioms Collatz.Wave10.Irreducibility.progression_saturation
#print axioms Collatz.Wave10.Irreducibility.backward_tree_meets_every_class
#print axioms Collatz.Wave10.Irreducibility.periodic_invariant_contains_units
#print axioms Collatz.Wave10.Irreducibility.step_not_three_dvd
#print axioms Collatz.Wave10.Irreducibility.nonmultiples_invariant
#print axioms Collatz.Wave10.Irreducibility.collatz_closed_contains_units
#print axioms Collatz.Wave10.Irreducibility.collatz_root_irreducible
#print axioms Collatz.Wave10.Irreducibility.collatz_closed_eq_univ
#print axioms Collatz.Wave10.Irreducibility.nonmultiples_closed
#print axioms Collatz.Wave10.Irreducibility.twin_reducible
#print axioms Collatz.Wave10.Irreducibility.toy_reducible
#print axioms Collatz.Wave10.Irreducibility.plus_reducible
#print axioms Collatz.Wave10.Irreducibility.resEdge_minus_iff
#print axioms Collatz.Wave10.Irreducibility.minus_closed_contains_units
#print axioms Collatz.Wave10.Irreducibility.minus_root_irreducible
#print axioms Collatz.Wave10.Irreducibility.minus_second_cycle
#print axioms Collatz.Wave10.Irreducibility.minus_pos
#print axioms Collatz.Wave10.Irreducibility.irreducibility_not_sufficient
#print axioms Collatz.Wave10.Irreducibility.plus_orbit_sign
#print axioms Collatz.Wave10.Irreducibility.minus_orbit_sign
#print axioms Collatz.Wave10.Irreducibility.plus_cycle_sign
#print axioms Collatz.Wave10.Irreducibility.minus_cycle_sign
#print axioms Collatz.Wave10.Irreducibility.cycle_counts
#print axioms Collatz.Wave10.Irreducibility.two_pow_eq_three_pow_add_one
#print axioms Collatz.Wave10.Irreducibility.three_pow_eq_two_pow_add_one
#print axioms Collatz.Wave10.ShellDecay.bad_iff
#print axioms Collatz.Wave10.ShellDecay.bad_two_mul
#print axioms Collatz.Wave10.ShellDecay.bad_odd_pred
#print axioms Collatz.Wave10.ShellDecay.bad_four_mul_add_one
#print axioms Collatz.Wave10.ShellDecay.count_split_shell
#print axioms Collatz.Wave10.ShellDecay.bad_count_le_log_shell
#print axioms Collatz.Wave10.ShellDecay.shellCount_le_mass
#print axioms Collatz.Wave10.ShellDecay.bad_shell_growth
#print axioms Collatz.Wave10.ShellDecay.conjecture_of_cofinal_dyadic_shells
#print axioms Collatz.Wave10.ShellDecay.terminalMass_anti_left
#print axioms Collatz.Wave10.ShellDecay.conjecture_of_cofinal_geometric_shells
#print axioms Collatz.Wave10.ShellDecay.bad_backwardClosed
#print axioms Collatz.Wave10.ShellDecay.classCount_mono
#print axioms Collatz.Wave10.ShellDecay.count_rules
#print axioms Collatz.Wave10.ShellDecay.class_domination
#print axioms Collatz.Wave10.ShellDecay.bad_count_le_nonmultiples
#print axioms Collatz.Wave10.ShellDecay.bad_class_growth
#print axioms Collatz.Wave10.ShellDecay.conjecture_of_thin_class
#print axioms Collatz.Wave10.ShellDecay.bad_meets_every_class
#print axioms Collatz.Wave10.TaoRange.harmonic_Ioc_le
#print axioms Collatz.Wave10.TaoRange.floor_trivial_bound
#print axioms Collatz.Wave10.TaoRange.prefixConstant_ge_eight
#print axioms Collatz.Wave10.TaoRange.tao_bound_vacuous_range
#print axioms Collatz.Wave10.TaoRange.floor_bound_strictly_sharper
#print axioms Collatz.Wave10.TaoRange.bad_floor_bound
#print axioms Collatz.Wave10.TaoRange.tower_ceiling
#print axioms Collatz.Wave10.TaoRange.ceiling_at_floor
