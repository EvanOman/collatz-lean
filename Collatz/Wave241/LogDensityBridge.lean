import Collatz.Wave241.UniformUnitAtomFloor
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Module 3: Backward-Tree Bridge to Positive Lower Logarithmic Density,
# Positive Upper Natural Density (Shattering Krasikov–Lagarias `X^{0.84}` to `Ω(X)`),
# and Zero-Density Counterexample Impossibility (`239A` Thm 3A + `240C` Thm 1A)

Connects directly to `Collatz.Statement` (`Collatz.step`, `Collatz.iter`, `Collatz.Conjecture`)
and `Collatz.Theory.SyracuseAndCircuits` (`syrStep`, `syrIter`, `syrExp`, `syrIter_eq_iter`).

Fully kernel-verified with standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Syracuse3Adic

open scoped BigOperators
open Classical
open Collatz.Theory

/-! ## Section 1: Collatz Basin `ReachesOne`, Syracuse Orbits, and Non-Cyclicity -/

/-- A natural number reaches `1` under standard Collatz iteration (`Collatz.Statement`). -/
def ReachesOne (n : ℕ) : Prop :=
  ∃ k : ℕ, Collatz.iter k n = 1

theorem conjecture_iff_reachesOne :
    Collatz.Conjecture ↔ ∀ n : ℕ, 0 < n → ReachesOne n :=
  Iff.rfl

/-- `a` is non-cyclic under the odd Syracuse map `syrStep`. -/
def IsNonCyclic (a : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → syrIter k a ≠ a

/-- Depth-`n` backward Syracuse shell `L_n(a) = {x odd : syrIter n x = a}`. -/
def DepthShell (a n : ℕ) : Set ℕ :=
  {x | Odd x ∧ syrIter n x = a}

/-- Full odd backward Syracuse tree `T_a = {x odd : ∃ n, syrIter n x = a}`. -/
def BackwardTree (a : ℕ) : Set ℕ :=
  {x | Odd x ∧ ∃ n : ℕ, syrIter n x = a}

/-- Divergence of an orbit under `syrIter`. -/
def Divergent (n : ℕ) : Prop :=
  ∀ B : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → B < syrIter k n

/-- Half 1 of the Collatz Conjecture: no odd positive integer has a divergent Syracuse orbit. -/
def NoDivergentOrbits : Prop :=
  ∀ n : ℕ, Odd n → ¬ Divergent n

theorem collatz_iter_add (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih =>
    rw [Nat.succ_add, Collatz.iter, Collatz.iter]
    exact ih (Collatz.step n)

theorem syrIter_add (a b n : ℕ) :
    syrIter (a + b) n = syrIter b (syrIter a n) := by
  induction a generalizing n with
  | zero => simp [syrIter]
  | succ a ih =>
    rw [Nat.succ_add, syrIter, syrIter]
    exact ih (syrStep n)

theorem syrIter_succ_right (k n : ℕ) :
    syrIter (k + 1) n = syrStep (syrIter k n) := by
  rw [syrIter_add]; rfl

theorem syrIter_mul_fixed {p a : ℕ} (hp : syrIter p a = a) (m : ℕ) :
    syrIter (m * p) a = a := by
  induction m with
  | zero => simp [syrIter]
  | succ m ih =>
    rw [Nat.succ_mul, syrIter_add, ih, hp]

theorem collatz_step_pos {n : ℕ} (hn : 0 < n) : 0 < Collatz.step n := by
  unfold Collatz.step
  split_ifs with h <;> omega

theorem collatz_iter_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < Collatz.iter k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih => exact ih (collatz_step_pos hn)

theorem reachesOne_step_iff {n : ℕ} (hn : 0 < n) :
    ReachesOne n ↔ ReachesOne (Collatz.step n) := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      simp only [Collatz.iter] at hk
      subst hk
      exact ⟨2, by decide⟩
    | succ k' =>
      exact ⟨k', hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, hk⟩

theorem reachesOne_iter_iff {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ReachesOne n ↔ ReachesOne (Collatz.iter k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Collatz.iter, reachesOne_step_iff hn]
    exact ih (collatz_step_pos hn)

theorem reachesOne_syrStep_iff {n : ℕ} (hn : Odd n) :
    ReachesOne n ↔ ReachesOne (syrStep n) := by
  have hmod : n % 2 = 1 := Nat.odd_iff.mp hn
  have hpos : 0 < n := by omega
  rw [syrStep_eq_iter hmod]
  exact reachesOne_iter_iff hpos _

theorem reachesOne_syrIter_iff {n : ℕ} (hn : Odd n) (k : ℕ) :
    ReachesOne n ↔ ReachesOne (syrIter k n) := by
  have hmod : n % 2 = 1 := Nat.odd_iff.mp hn
  have hpos : 0 < n := by omega
  rw [syrIter_eq_iter k n hmod]
  exact reachesOne_iter_iff hpos _

theorem reachesOne_two_mul_iff {n : ℕ} (hn : 0 < n) :
    ReachesOne (2 * n) ↔ ReachesOne n := by
  rw [reachesOne_step_iff (by omega : 0 < 2 * n)]
  have hstep : Collatz.step (2 * n) = n := by
    unfold Collatz.step
    rw [ite_eq_left (by omega : (2 * n) % 2 = 0)]
    omega
  rw [hstep]

theorem exists_odd_not_reachesOne (h : ¬ Collatz.Conjecture) :
    ∃ x : ℕ, Odd x ∧ ¬ ReachesOne x := by
  rw [conjecture_iff_reachesOne] at h
  push Not at h
  obtain ⟨n, hn_pos, hn_not⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases heven : n % 2 = 0
    · have hhalf_pos : 0 < n / 2 := by omega
      have hhalf_lt : n / 2 < n := Nat.div_lt_self hn_pos (by decide)
      have h2 : 2 * (n / 2) = n := by omega
      have hnot : ¬ ReachesOne (n / 2) := by
        rwa [← reachesOne_two_mul_iff hhalf_pos, h2]
      exact ih (n / 2) hhalf_lt hhalf_pos hnot
    · exact ⟨n, Nat.odd_iff.mpr (by omega), hn_not⟩

private theorem syrStep_and_exp_of_eq {x y e : ℕ} (hy : Odd y) (heq : 3 * x + 1 = 2 ^ e * y) :
    syrExp x = e ∧ syrStep x = y := by
  have hfac := syrStep_factor x
  have hodd := syrStep_odd x
  have hy_mod : y % 2 = 1 := Nat.odd_iff.mp hy
  have hmatch : 2 ^ syrExp x * syrStep x = 2 ^ e * y := hfac.trans heq
  have hle : ∀ p q u v : ℕ, u % 2 = 1 → v % 2 = 1 → 2 ^ p * u = 2 ^ q * v → p ≤ q → p = q := by
    intro p q u v hu _ he hpq
    by_contra hne
    have hpow : 2 ^ p * (2 ^ (q - p) * v) = 2 ^ p * u := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hpq, he]
    have hcancel : 2 ^ (q - p) * v = u := Nat.eq_of_mul_eq_mul_left (by positivity) hpow
    have h2 : 2 ∣ 2 ^ (q - p) := dvd_pow_self 2 (by omega)
    have h2u : 2 ∣ u := hcancel ▸ dvd_mul_of_dvd_left h2 v
    omega
  have hexp : syrExp x = e := by
    rcases le_total (syrExp x) e with h1 | h2
    · exact hle _ _ _ _ hodd hy_mod hmatch h1
    · exact (hle _ _ _ _ hy_mod hodd hmatch.symm h2).symm
  rw [hexp] at hmatch
  exact ⟨hexp, Nat.eq_of_mul_eq_mul_left (by positivity) hmatch⟩

theorem syrStep_five : syrStep 5 = 1 :=
  (syrStep_and_exp_of_eq (by decide : Odd 1) (show 3 * 5 + 1 = 2 ^ 4 * 1 by decide)).2

theorem syrStep_one : syrStep 1 = 1 :=
  (syrStep_and_exp_of_eq (by decide : Odd 1) (show 3 * 1 + 1 = 2 ^ 2 * 1 by decide)).2

theorem syrIter_one (k : ℕ) : syrIter k 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [syrIter, syrStep_one, ih]

theorem isNonCyclic_five : IsNonCyclic 5 := by
  intro k hk
  cases k with
  | zero => omega
  | succ k' =>
    rw [syrIter, syrStep_five, syrIter_one]
    decide

theorem backwardTree_five_subset_reachesOne :
    ∀ x : ℕ, x ∈ BackwardTree 5 → Odd x ∧ ReachesOne x := by
  rintro x ⟨hodd, n, hn⟩
  refine ⟨hodd, ?_⟩
  rw [reachesOne_syrIter_iff hodd (n + 1), syrIter_succ_right, hn, syrStep_five]
  exact ⟨0, rfl⟩

/-- Step 1: For any non-cyclic `a`, the depth shells `DepthShell a n` are pairwise disjoint. -/
theorem depthShell_disjoint {a m n : ℕ} (hnc : IsNonCyclic a) (hmn : m ≠ n) :
    Disjoint (DepthShell a m) (DepthShell a n) := by
  rw [Set.disjoint_left]
  intro x hxm hxn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hsub : syrIter (n - m) a = a := by
      calc syrIter (n - m) a = syrIter (n - m) (syrIter m x) := by rw [hxm.2]
        _ = syrIter (m + (n - m)) x := (syrIter_add m (n - m) x).symm
        _ = syrIter n x := by rw [Nat.add_sub_of_le hlt.le]
        _ = a := hxn.2
    exact hnc (n - m) (by omega) hsub
  · have hsub : syrIter (m - n) a = a := by
      calc syrIter (m - n) a = syrIter (m - n) (syrIter n x) := by rw [hxn.2]
        _ = syrIter (n + (m - n)) x := (syrIter_add n (m - n) x).symm
        _ = syrIter m x := by rw [Nat.add_sub_of_le hgt.le]
        _ = a := hxm.2
    exact hnc (m - n) (by omega) hsub

/-! ## Section 2: Step 2 & Step 3 — Exact Backward Preimage Construction, Injectivity, and Height Bound -/

/-- Exact backward preimage of `a` along the valuation word `u : Fin n → ℕ` (applied front-to-back). -/
def backPreimage : ∀ {n : ℕ}, ℕ → (Fin n → ℕ) → ℕ
  | 0, a, _ => a
  | _ + 1, a, u => backPreimage ((2 ^ (u 0 + 1) * a - 1) / 3) (Fin.tail u)

/-- Master Step 2 + Step 3 specification of `backPreimage` (zero positivity loss for `3x + 1`):
for any odd `a ≥ 1` and `u : Fin n → ℕ` with `wordY n u = a`:
1. `Odd (backPreimage a u)`,
2. `syrIter n (backPreimage a u) = a`,
3. Exact affine identity `3 ^ n * backPreimage a u + wordC u = 2 ^ wordSum u * a`. -/
theorem backPreimage_spec {n : ℕ} :
    ∀ {a : ℕ} (_ha : Odd a) (u : Fin n → ℕ) (_hu : wordY n u = (a : ZMod (3 ^ n))),
      Odd (backPreimage a u) ∧
      syrIter n (backPreimage a u) = a ∧
      3 ^ n * backPreimage a u + wordC u = 2 ^ wordSum u * a := by
  induction n with
  | zero =>
    intro a ha u _
    refine ⟨ha, rfl, ?_⟩
    simp [backPreimage, wordC_zero, wordSum_zero]
  | succ n ih =>
    intro a ha u hu
    have hu_eq : (wordC u : ZMod (3 ^ (n + 1))) = (2 : ZMod (3 ^ (n + 1))) ^ wordSum u * (a : ZMod (3 ^ (n + 1))) :=
      (wordY_eq_iff (n + 1) u _).mp hu
    have hcons : Fin.cons (u 0) (Fin.tail u) = u := Fin.cons_self_tail u
    have hCu : wordC u = 2 ^ wordSum (Fin.tail u) + 3 * wordC (Fin.tail u) := by
      conv_lhs => rw [← hcons]
      exact wordC_cons (u 0) (Fin.tail u)
    have hSu : wordSum u = (u 0 + 1) + wordSum (Fin.tail u) := by
      conv_lhs => rw [← hcons]
      exact wordSum_cons (u 0) (Fin.tail u)
    have hmod_all : 2 ^ wordSum (Fin.tail u) + 3 * wordC (Fin.tail u) ≡
        2 ^ (u 0 + 1 + wordSum (Fin.tail u)) * a [MOD 3 ^ (n + 1)] := by
      rw [← hCu, ← hSu, ← ZMod.natCast_eq_natCast_iff]
      simpa using hu_eq
    have hmod3 : (2 ^ (u 0 + 1) * a) % 3 = 1 := by
      have hdvd3 : 3 ∣ 3 ^ (n + 1) := dvd_pow_self 3 (by omega)
      have hm3 : (2 ^ wordSum (Fin.tail u) + 3 * wordC (Fin.tail u)) ≡
          2 ^ (u 0 + 1 + wordSum (Fin.tail u)) * a [MOD 3] :=
        Nat.ModEq.of_dvd hdvd3 hmod_all
      have hm3' : 2 ^ wordSum (Fin.tail u) * 1 ≡
          2 ^ wordSum (Fin.tail u) * (2 ^ (u 0 + 1) * a) [MOD 3] := by
        rw [Nat.ModEq] at hm3 ⊢
        rw [Nat.add_mul_mod_self_left] at hm3
        rw [mul_one, show 2 ^ wordSum (Fin.tail u) * (2 ^ (u 0 + 1) * a) =
          2 ^ (u 0 + 1 + wordSum (Fin.tail u)) * a by rw [pow_add]; ring]
        exact hm3
      have hcop : Nat.Coprime (2 ^ wordSum (Fin.tail u)) 3 :=
        (by decide : Nat.Coprime 2 3).pow_left _
      have h1 := Nat.ModEq.cancel_left_of_coprime hcop.symm hm3'
      rw [Nat.ModEq] at h1
      simpa using h1.symm
    have ha_pos : 1 ≤ a := by
      have := Nat.odd_iff.mp ha; omega
    have h2a_ge : 2 ≤ 2 ^ (u 0 + 1) * a := by
      have h2ge : 2 ≤ 2 ^ (u 0 + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (u 0 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      nlinarith
    set y₁ : ℕ := (2 ^ (u 0 + 1) * a - 1) / 3
    have h3y1 : 3 * y₁ + 1 = 2 ^ (u 0 + 1) * a := by omega
    have hy1_odd : Odd y₁ := by
      rw [Nat.odd_iff]
      have h2even : (2 ^ (u 0 + 1) * a) % 2 = 0 := by
        rw [Nat.mul_mod, pow_succ, Nat.mul_mod]; simp
      omega
    have hy1_step : syrExp y₁ = u 0 + 1 ∧ syrStep y₁ = a :=
      syrStep_and_exp_of_eq ha h3y1
    -- Show `wordY n (Fin.tail u) = (y₁ : ZMod (3 ^ n))`
    have htail_Y : wordY n (Fin.tail u) = (y₁ : ZMod (3 ^ n)) := by
      rw [wordY_eq_iff]
      have hmod_step : 2 ^ wordSum (Fin.tail u) + 3 * wordC (Fin.tail u) ≡
          2 ^ wordSum (Fin.tail u) + 3 * (2 ^ wordSum (Fin.tail u) * y₁) [MOD 3 ^ (n + 1)] := by
        have hrhs : 2 ^ wordSum (Fin.tail u) + 3 * (2 ^ wordSum (Fin.tail u) * y₁) =
            2 ^ (u 0 + 1 + wordSum (Fin.tail u)) * a := by
          calc _ = 2 ^ wordSum (Fin.tail u) * (3 * y₁ + 1) := by ring
            _ = 2 ^ wordSum (Fin.tail u) * (2 ^ (u 0 + 1) * a) := by rw [h3y1]
            _ = 2 ^ (u 0 + 1 + wordSum (Fin.tail u)) * a := by rw [pow_add]; ring
        rw [hrhs]
        exact hmod_all
      have hcancel_add : 3 * wordC (Fin.tail u) ≡ 3 * (2 ^ wordSum (Fin.tail u) * y₁) [MOD 3 ^ (n + 1)] :=
        Nat.ModEq.add_left_cancel' (2 ^ wordSum (Fin.tail u)) hmod_step
      have hcancel_3 : wordC (Fin.tail u) ≡ 2 ^ wordSum (Fin.tail u) * y₁ [MOD 3 ^ n] := by
        rw [Nat.ModEq] at hcancel_add ⊢
        rw [pow_succ', Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hcancel_add
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hcancel_add
      rw [← ZMod.natCast_eq_natCast_iff] at hcancel_3
      simpa using hcancel_3
    obtain ⟨hodd_x, hiter_x, haff_x⟩ := ih hy1_odd (Fin.tail u) htail_Y
    refine ⟨hodd_x, ?_, ?_⟩
    · show syrIter (n + 1) (backPreimage y₁ (Fin.tail u)) = a
      rw [syrIter_succ_right, hiter_x, hy1_step.2]
    · show 3 ^ (n + 1) * backPreimage y₁ (Fin.tail u) + wordC u = 2 ^ wordSum u * a
      rw [hCu, hSu]
      have hmul3 : 3 * (3 ^ n * backPreimage y₁ (Fin.tail u) + wordC (Fin.tail u)) =
          3 * (2 ^ wordSum (Fin.tail u) * y₁) := congrArg (3 * ·) haff_x
      calc 3 ^ (n + 1) * backPreimage y₁ (Fin.tail u) + (2 ^ wordSum (Fin.tail u) + 3 * wordC (Fin.tail u))
          = 3 * (3 ^ n * backPreimage y₁ (Fin.tail u) + wordC (Fin.tail u)) + 2 ^ wordSum (Fin.tail u) := by
            rw [pow_succ']; ring
        _ = 3 * (2 ^ wordSum (Fin.tail u) * y₁) + 2 ^ wordSum (Fin.tail u) := by rw [hmul3]
        _ = 2 ^ wordSum (Fin.tail u) * (3 * y₁ + 1) := by ring
        _ = 2 ^ wordSum (Fin.tail u) * (2 ^ (u 0 + 1) * a) := by rw [h3y1]
        _ = 2 ^ (u 0 + 1 + wordSum (Fin.tail u)) * a := by rw [pow_add]; ring

/-- Injectivity of `backPreimage a` on `{u : Fin n → ℕ | wordY n u = a}`. -/
theorem backPreimage_injective {n : ℕ} :
    ∀ {a : ℕ} (_ha : Odd a) {u v : Fin n → ℕ}
      (_hu : wordY n u = (a : ZMod (3 ^ n))) (_hv : wordY n v = (a : ZMod (3 ^ n))),
      backPreimage a u = backPreimage a v → u = v := by
  induction n with
  | zero =>
    intro a _ u v _ _ _
    exact Subsingleton.elim u v
  | succ n ih =>
    intro a ha u v hu hv heq
    -- Extract the single backward step `y₁ = syrIter n x₀` for both `u` and `v`
    have step_info : ∀ w : Fin (n + 1) → ℕ, wordY (n + 1) w = (a : ZMod (3 ^ (n + 1))) →
        let y := (2 ^ (w 0 + 1) * a - 1) / 3
        Odd y ∧ wordY n (Fin.tail w) = (y : ZMod (3 ^ n)) ∧
          syrIter n (backPreimage a w) = y ∧ syrExp y = w 0 + 1 := by
      intro w hw
      have hw_eq : (wordC w : ZMod (3 ^ (n + 1))) =
          (2 : ZMod (3 ^ (n + 1))) ^ wordSum w * (a : ZMod (3 ^ (n + 1))) :=
        (wordY_eq_iff (n + 1) w _).mp hw
      have hcons : Fin.cons (w 0) (Fin.tail w) = w := Fin.cons_self_tail w
      have hCw : wordC w = 2 ^ wordSum (Fin.tail w) + 3 * wordC (Fin.tail w) := by
        conv_lhs => rw [← hcons]; exact wordC_cons (w 0) (Fin.tail w)
      have hSw : wordSum w = (w 0 + 1) + wordSum (Fin.tail w) := by
        conv_lhs => rw [← hcons]; exact wordSum_cons (w 0) (Fin.tail w)
      have hmod_all : 2 ^ wordSum (Fin.tail w) + 3 * wordC (Fin.tail w) ≡
          2 ^ (w 0 + 1 + wordSum (Fin.tail w)) * a [MOD 3 ^ (n + 1)] := by
        rw [← hCw, ← hSw, ← ZMod.natCast_eq_natCast_iff]; simpa using hw_eq
      have hmod3 : (2 ^ (w 0 + 1) * a) % 3 = 1 := by
        have hdvd3 : 3 ∣ 3 ^ (n + 1) := dvd_pow_self 3 (by omega)
        have hm3 : (2 ^ wordSum (Fin.tail w) + 3 * wordC (Fin.tail w)) ≡
            2 ^ (w 0 + 1 + wordSum (Fin.tail w)) * a [MOD 3] :=
          Nat.ModEq.of_dvd hdvd3 hmod_all
        have hm3' : 2 ^ wordSum (Fin.tail w) * 1 ≡
            2 ^ wordSum (Fin.tail w) * (2 ^ (w 0 + 1) * a) [MOD 3] := by
          rw [Nat.ModEq] at hm3 ⊢
          rw [Nat.add_mul_mod_self_left] at hm3
          rw [mul_one, show 2 ^ wordSum (Fin.tail w) * (2 ^ (w 0 + 1) * a) =
            2 ^ (w 0 + 1 + wordSum (Fin.tail w)) * a by rw [pow_add]; ring]
          exact hm3
        have hcop : Nat.Coprime (2 ^ wordSum (Fin.tail w)) 3 :=
          (by decide : Nat.Coprime 2 3).pow_left _
        have h1 := Nat.ModEq.cancel_left_of_coprime hcop.symm hm3'
        rw [Nat.ModEq] at h1; simpa using h1.symm
      set y := (2 ^ (w 0 + 1) * a - 1) / 3
      have h3y : 3 * y + 1 = 2 ^ (w 0 + 1) * a := by omega
      have hy_odd : Odd y := by
        rw [Nat.odd_iff]
        have h2even : (2 ^ (w 0 + 1) * a) % 2 = 0 := by
          rw [Nat.mul_mod, pow_succ, Nat.mul_mod]; simp
        omega
      have htail_Y : wordY n (Fin.tail w) = (y : ZMod (3 ^ n)) := by
        rw [wordY_eq_iff]
        have hmod_step : 2 ^ wordSum (Fin.tail w) + 3 * wordC (Fin.tail w) ≡
            2 ^ wordSum (Fin.tail w) + 3 * (2 ^ wordSum (Fin.tail w) * y) [MOD 3 ^ (n + 1)] := by
          have hrhs : 2 ^ wordSum (Fin.tail w) + 3 * (2 ^ wordSum (Fin.tail w) * y) =
              2 ^ (w 0 + 1 + wordSum (Fin.tail w)) * a := by
            calc _ = 2 ^ wordSum (Fin.tail w) * (3 * y + 1) := by ring
              _ = 2 ^ wordSum (Fin.tail w) * (2 ^ (w 0 + 1) * a) := by rw [h3y]
              _ = 2 ^ (w 0 + 1 + wordSum (Fin.tail w)) * a := by rw [pow_add]; ring
          rw [hrhs]; exact hmod_all
        have hcancel_3 : wordC (Fin.tail w) ≡ 2 ^ wordSum (Fin.tail w) * y [MOD 3 ^ n] := by
          have hc := Nat.ModEq.add_left_cancel' (2 ^ wordSum (Fin.tail w)) hmod_step
          rw [Nat.ModEq] at hc ⊢
          rw [pow_succ', Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hc
          exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hc
        rw [← ZMod.natCast_eq_natCast_iff] at hcancel_3; simpa using hcancel_3
      exact ⟨hy_odd, htail_Y, (backPreimage_spec hy_odd (Fin.tail w) htail_Y).2.1,
        (syrStep_and_exp_of_eq ha h3y).1⟩
    obtain ⟨hyu_odd, htu_Y, hyu_it, hyu_exp⟩ := step_info u hu
    obtain ⟨hyv_odd, htv_Y, hyv_it, hyv_exp⟩ := step_info v hv
    have hy_eq : (2 ^ (u 0 + 1) * a - 1) / 3 = (2 ^ (v 0 + 1) * a - 1) / 3 := by
      rw [← hyu_it, ← hyv_it, heq]
    have h0 : u 0 = v 0 := by
      have : u 0 + 1 = v 0 + 1 := by rw [← hyu_exp, ← hyv_exp, hy_eq]
      omega
    have htail_eq : Fin.tail u = Fin.tail v := by
      apply ih hyu_odd htu_Y (hy_eq ▸ htv_Y)
      change backPreimage ((2 ^ (u 0 + 1) * a - 1) / 3) (Fin.tail u) =
        backPreimage ((2 ^ (v 0 + 1) * a - 1) / 3) (Fin.tail v) at heq
      rw [← hy_eq] at heq
      exact heq
    rw [← Fin.cons_self_tail u, ← Fin.cons_self_tail v, h0, htail_eq]

/-- Surjectivity of `backPreimage a` from `{u : Fin n → ℕ | wordY n u = a}` onto `DepthShell a n`. -/
theorem backPreimage_surjective {n : ℕ} :
    ∀ {a x : ℕ}, x ∈ DepthShell a n →
      ∃ u : Fin n → ℕ, wordY n u = (a : ZMod (3 ^ n)) ∧ backPreimage a u = x := by
  induction n with
  | zero =>
    intro a x ⟨_, hiter⟩
    refine ⟨Fin.elim0, ?_, ?_⟩
    · exact ZMod.val_injective (3 ^ 0)
        (by have h1 := ZMod.val_lt (wordY 0 Fin.elim0); have h2 := ZMod.val_lt (a : ZMod (3 ^ 0)); omega)
    · simpa [backPreimage, syrIter] using hiter.symm
  | succ n ih =>
    intro a x ⟨hx_odd, hiter⟩
    set y := syrIter n x
    have hy_odd : Odd y := Nat.odd_iff.mpr (syrIter_odd n x (Nat.odd_iff.mp hx_odd))
    have hy_step : syrStep y = a := by rw [← syrIter_succ_right]; exact hiter
    set e := syrExp y
    have he_pos : 1 ≤ e := syrExp_pos (Nat.odd_iff.mp hy_odd)
    have hfac : 2 ^ e * a = 3 * y + 1 := by rw [← hy_step]; exact syrStep_factor y
    have hy_eq : (2 ^ e * a - 1) / 3 = y := by omega
    obtain ⟨v, hv_Y, hv_pre⟩ := ih (a := y) ⟨hx_odd, rfl⟩
    let u : Fin (n + 1) → ℕ := Fin.cons (e - 1) v
    have hu0 : u 0 + 1 = e := by simp only [u, Fin.cons_zero]; omega
    have hutail : Fin.tail u = v := Fin.tail_cons (α := fun _ => ℕ) (e - 1) v
    refine ⟨u, ?_, ?_⟩
    · rw [wordY_eq_iff]
      have hCu : wordC u = 2 ^ wordSum v + 3 * wordC v := wordC_cons (e - 1) v
      have hSu : wordSum u = e + wordSum v := by
        rw [wordSum_cons (e - 1) v, show e - 1 + 1 = e by omega]
      have hv_mod : wordC v ≡ 2 ^ wordSum v * y [MOD 3 ^ n] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        simpa using (wordY_eq_iff n v _).mp hv_Y
      have hmul3 : 3 * wordC v ≡ 3 * (2 ^ wordSum v * y) [MOD 3 ^ (n + 1)] := by
        simpa only [← pow_succ'] using Nat.ModEq.mul_left' 3 hv_mod
      have hadd : 2 ^ wordSum v + 3 * wordC v ≡
          2 ^ wordSum v + 3 * (2 ^ wordSum v * y) [MOD 3 ^ (n + 1)] :=
        Nat.ModEq.add_left _ hmul3
      have hrhs : 2 ^ wordSum v + 3 * (2 ^ wordSum v * y) = 2 ^ (e + wordSum v) * a := by
        calc _ = 2 ^ wordSum v * (3 * y + 1) := by ring
          _ = 2 ^ wordSum v * (2 ^ e * a) := by rw [← hfac]
          _ = 2 ^ (e + wordSum v) * a := by rw [pow_add]; ring
      rw [hrhs, ← hCu, ← hSu, ← ZMod.natCast_eq_natCast_iff] at hadd
      simpa using hadd
    · change backPreimage ((2 ^ (u 0 + 1) * a - 1) / 3) (Fin.tail u) = x
      rw [hu0, hutail, hy_eq, hv_pre]

/-- Exact zero-loss bijection `P_n(a) ↔ DepthShell a n` for every odd `a ≥ 1` (`239A` Theorem 3A Step 2). -/
theorem backPreimage_bijOn {n a : ℕ} (ha : Odd a) :
    Set.BijOn (backPreimage a) {u : Fin n → ℕ | wordY n u = (a : ZMod (3 ^ n))} (DepthShell a n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    have ⟨hodd, hiter, _⟩ := backPreimage_spec ha u hu
    exact ⟨hodd, hiter⟩
  · intro u hu v hv heq
    exact backPreimage_injective ha hu hv heq
  · intro x hx
    obtain ⟨u, hu_Y, hu_pre⟩ := backPreimage_surjective hx
    exact ⟨u, hu_Y, hu_pre⟩

/-- Step 3: Exact height upper bound `backPreimage a u ≤ a * 2^{wordSum u} / 3^n`
and reciprocal lower bound `1 / backPreimage a u ≥ 3^n * wordWeight u / a`. -/
theorem backPreimage_bounds {n a : ℕ} (ha : Odd a) (u : Fin n → ℕ)
    (hu : wordY n u = (a : ZMod (3 ^ n))) :
    (backPreimage a u : ℝ) ≤ (a : ℝ) * (2 : ℝ) ^ wordSum u / (3 : ℝ) ^ n ∧
    (3 : ℝ) ^ n * wordWeight u / (a : ℝ) ≤ (1 : ℝ) / (backPreimage a u : ℝ) := by
  have ⟨hodd, _, haff⟩ := backPreimage_spec ha u hu
  have hle_nat : 3 ^ n * backPreimage a u ≤ 2 ^ wordSum u * a := by omega
  have hle_real : (3 : ℝ) ^ n * (backPreimage a u : ℝ) ≤ (2 : ℝ) ^ wordSum u * (a : ℝ) := by
    exact_mod_cast hle_nat
  have ha_pos : (0 : ℝ) < (a : ℝ) := by
    have := Nat.odd_iff.mp ha; exact_mod_cast (by omega : 0 < a)
  have hx_pos : (0 : ℝ) < (backPreimage a u : ℝ) := by
    have := Nat.odd_iff.mp hodd; exact_mod_cast (by omega : 0 < backPreimage a u)
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · unfold wordWeight
    rw [inv_pow, div_le_div_iff₀ ha_pos hx_pos]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ wordSum u := by positivity
    rw [one_mul, mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ h2pos]
    linarith

/-! ## Section 3: Step 4 — Exact `λ = 6` Chernoff Bound & General Backward-Tree Log-Density Floor -/

/-- Step 4 Chernoff cutoff at `λ = 6` (`u = 5/3`): `3^n * P(S(u) > 6 n) ≤ (2187 / 3125)^n`. -/
theorem chernoff_six_bound (n : ℕ) :
    (3 : ℝ) ^ n * (∑' u : Fin n → ℕ, if 6 * n < wordSum u then wordWeight u else 0) ≤
      (2187 / 3125 : ℝ) ^ n := by
  have ht0 : (0 : ℝ) ≤ 5 / 3 := by norm_num
  have ht2 : (5 / 3 : ℝ) < 2 := by norm_num
  have ht1 : (1 : ℝ) ≤ 5 / 3 := by norm_num
  have hmarkov : ∀ u : Fin n → ℕ,
      (if 6 * n < wordSum u then wordWeight u else 0) ≤
        ((5 / 3 : ℝ) ^ (6 * n))⁻¹ * (wordWeight u * (5 / 3 : ℝ) ^ wordSum u) := by
    intro u
    split_ifs with h
    · have hpow : (5 / 3 : ℝ) ^ (6 * n) ≤ (5 / 3 : ℝ) ^ wordSum u :=
        pow_le_pow_right₀ ht1 (by omega)
      have hpos : (0 : ℝ) < (5 / 3 : ℝ) ^ (6 * n) := by positivity
      calc wordWeight u
          = ((5 / 3 : ℝ) ^ (6 * n))⁻¹ * (wordWeight u * (5 / 3 : ℝ) ^ (6 * n)) := by field_simp
        _ ≤ ((5 / 3 : ℝ) ^ (6 * n))⁻¹ * (wordWeight u * (5 / 3 : ℝ) ^ wordSum u) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow (wordWeight_nonneg u)) (by positivity)
    · exact mul_nonneg (by positivity) (mul_nonneg (wordWeight_nonneg u) (by positivity))
  have hsum := summable_wordWeight_mul_pow (d := n) ht0 ht2
  have hmgf := wordWeight_mgf (d := n) ht0 ht2
  have hbase : (5 / 3 : ℝ) / (2 - 5 / 3) = 5 := by norm_num
  rw [hbase] at hmgf
  calc (3 : ℝ) ^ n * (∑' u : Fin n → ℕ, if 6 * n < wordSum u then wordWeight u else 0)
      ≤ (3 : ℝ) ^ n * ∑' u : Fin n → ℕ,
          ((5 / 3 : ℝ) ^ (6 * n))⁻¹ * (wordWeight u * (5 / 3 : ℝ) ^ wordSum u) :=
        mul_le_mul_of_nonneg_left
          (Summable.tsum_le_tsum hmarkov (summable_wordWeight_ite n _) (hsum.mul_left _)) (by positivity)
    _ = (3 : ℝ) ^ n * (((5 / 3 : ℝ) ^ (6 * n))⁻¹ * (5 : ℝ) ^ n) := by
        rw [tsum_mul_left, hmgf]
    _ = (3 * ((5 / 3 : ℝ) ^ 6)⁻¹ * 5) ^ n := by
        rw [pow_mul, ← inv_pow, mul_pow, mul_pow]; ring
    _ = (2187 / 3125 : ℝ) ^ n := by norm_num

/-- Single-shell harmonic lower bound at depth `n` for any odd `a ≥ 1`. -/
theorem depthShell_harmonic_lower {n a X : ℕ} (ha : Odd a)
    (hX : (a : ℝ) * (64 / 3 : ℝ) ^ n ≤ (X : ℝ)) :
    (h_m n (a : ZMod (3 ^ n)) - (2187 / 3125 : ℝ) ^ n) / (a : ℝ) ≤
      ∑ x ∈ (Finset.Icc 1 X).filter (fun x => x ∈ DepthShell a n), (1 : ℝ) / (x : ℝ) := by
  let box : Finset (Fin n → ℕ) := Fintype.piFinset (fun _ : Fin n => Finset.range (6 * n + 1))
  let S : Finset (Fin n → ℕ) := box.filter (fun u => wordSum u ≤ 6 * n ∧ wordY n u = (a : ZMod (3 ^ n)))
  have hmem_box : ∀ u : Fin n → ℕ, wordSum u ≤ 6 * n → u ∈ box := by
    intro u hu
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have hle : u i + 1 ≤ wordSum u := by
      unfold wordSum
      exact Finset.single_le_sum (f := fun j : Fin n => u j + 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have ha_pos : (0 : ℝ) < (a : ℝ) := by
    have := Nat.odd_iff.mp ha; exact_mod_cast (by omega : 0 < a)
  -- `backPreimage a` maps `S` injectively into `(Finset.Icc 1 X).filter (· ∈ DepthShell a n)`
  have hmaps : Set.MapsTo (backPreimage a) (S : Set (Fin n → ℕ))
      (((Finset.Icc 1 X).filter (fun x => x ∈ DepthShell a n) : Finset ℕ) : Set ℕ) := by
    intro u hu
    simp only [S, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at hu ⊢
    obtain ⟨_, hS6, hYa⟩ := hu
    have ⟨hodd, hiter, _⟩ := backPreimage_spec ha u hYa
    have ⟨hle_real, _⟩ := backPreimage_bounds ha u hYa
    have hx_ge1 : 1 ≤ backPreimage a u := by
      have := Nat.odd_iff.mp hodd; omega
    have hx_leX : backPreimage a u ≤ X := by
      have h2le : (2 : ℝ) ^ wordSum u ≤ (64 : ℝ) ^ n := by
        calc (2 : ℝ) ^ wordSum u ≤ (2 : ℝ) ^ (6 * n) := pow_le_pow_right₀ (by norm_num) hS6
          _ = (2 ^ 6 : ℝ) ^ n := by rw [pow_mul]
          _ = (64 : ℝ) ^ n := by norm_num
      have hreal : (backPreimage a u : ℝ) ≤ (X : ℝ) := by
        calc (backPreimage a u : ℝ)
            ≤ (a : ℝ) * (2 : ℝ) ^ wordSum u / (3 : ℝ) ^ n := hle_real
          _ ≤ (a : ℝ) * (64 : ℝ) ^ n / (3 : ℝ) ^ n := by gcongr
          _ = (a : ℝ) * (64 / 3 : ℝ) ^ n := by rw [div_pow]; ring
          _ ≤ (X : ℝ) := hX
      exact_mod_cast hreal
    exact ⟨⟨hx_ge1, hx_leX⟩, ⟨hodd, hiter⟩⟩
  have hinj : Set.InjOn (backPreimage a) (S : Set (Fin n → ℕ)) := by
    intro u hu v hv heq
    simp only [S, Finset.coe_filter, Set.mem_ofPred_eq] at hu hv
    exact backPreimage_injective ha hu.2.2 hv.2.2 heq
  -- Lower bound harmonic sum over `DepthShell a n` by the sum over `S`
  have hharm_ge : ∑ u ∈ S, (3 : ℝ) ^ n * wordWeight u / (a : ℝ) ≤
      ∑ x ∈ (Finset.Icc 1 X).filter (fun x => x ∈ DepthShell a n), (1 : ℝ) / (x : ℝ) := by
    calc ∑ u ∈ S, (3 : ℝ) ^ n * wordWeight u / (a : ℝ)
        ≤ ∑ u ∈ S, (1 : ℝ) / (backPreimage a u : ℝ) := by
          refine Finset.sum_le_sum (fun u hu => ?_)
          exact (backPreimage_bounds ha u (Finset.mem_filter.mp hu).2.2).2
      _ = ∑ x ∈ S.image (backPreimage a), (1 : ℝ) / (x : ℝ) :=
          (Finset.sum_image (f := fun x : ℕ => (1 : ℝ) / (x : ℝ))
            (fun u hu v hv heq => hinj hu hv heq)).symm
      _ ≤ ∑ x ∈ (Finset.Icc 1 X).filter (fun x => x ∈ DepthShell a n), (1 : ℝ) / (x : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro x hx
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
          exact hmaps hu
  -- Relate `3^n * ∑ u ∈ S, wordWeight u` to `h_m n a - tail`
  have hS_eq : (3 : ℝ) ^ n * ∑ u ∈ S, wordWeight u =
      (3 : ℝ) ^ n * ∑' u : Fin n → ℕ,
        if wordSum u ≤ 6 * n ∧ wordY n u = (a : ZMod (3 ^ n)) then wordWeight u else 0 := by
    congr 1
    rw [tsum_eq_sum (s := box) (fun u hu => ite_eq_right (fun h => hu (hmem_box u h.1)))]
    rw [← Finset.sum_filter]
  have hsplit : h_m n (a : ZMod (3 ^ n)) ≤
      (3 : ℝ) ^ n * ∑ u ∈ S, wordWeight u +
      (3 : ℝ) ^ n * ∑' u : Fin n → ℕ, if 6 * n < wordSum u then wordWeight u else 0 := by
    rw [hS_eq, ← mul_add]
    unfold h_m
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hpt : ∀ u : Fin n → ℕ,
        (if wordY n u = (a : ZMod (3 ^ n)) then wordWeight u else 0) ≤
          (if wordSum u ≤ 6 * n ∧ wordY n u = (a : ZMod (3 ^ n)) then wordWeight u else 0) +
          (if 6 * n < wordSum u then wordWeight u else 0) := by
      intro u
      by_cases hY : wordY n u = (a : ZMod (3 ^ n)) <;> by_cases h6 : wordSum u ≤ 6 * n
      · rw [ite_eq_left hY, ite_eq_left ⟨h6, hY⟩, ite_eq_right (by omega)]; linarith
      · rw [ite_eq_left hY, ite_eq_right (fun h => h6 h.1), ite_eq_left (by omega)]; linarith
      · rw [ite_eq_right hY, ite_eq_right (fun h => hY h.2), ite_eq_right (by omega)]; linarith
      · rw [ite_eq_right hY, ite_eq_right (fun h => hY h.2), ite_eq_left (by omega)]
        linarith [wordWeight_nonneg u]
    have hs1 := summable_wordWeight_ite n (fun u => wordSum u ≤ 6 * n ∧ wordY n u = (a : ZMod (3 ^ n)))
    have hs2 := summable_wordWeight_ite n (fun u => 6 * n < wordSum u)
    calc (∑' u : Fin n → ℕ, if wordY n u = (a : ZMod (3 ^ n)) then wordWeight u else 0)
        ≤ ∑' u : Fin n → ℕ,
            ((if wordSum u ≤ 6 * n ∧ wordY n u = (a : ZMod (3 ^ n)) then wordWeight u else 0) +
             (if 6 * n < wordSum u then wordWeight u else 0)) :=
          Summable.tsum_le_tsum hpt (summable_wordWeight_ite n _) (hs1.add hs2)
      _ = (∑' u : Fin n → ℕ, if wordSum u ≤ 6 * n ∧ wordY n u = (a : ZMod (3 ^ n)) then wordWeight u else 0) +
          (∑' u : Fin n → ℕ, if 6 * n < wordSum u then wordWeight u else 0) :=
          Summable.tsum_add hs1 hs2
  have hchern := chernoff_six_bound n
  have hsum_div : ∑ u ∈ S, (3 : ℝ) ^ n * wordWeight u / (a : ℝ) =
      ((3 : ℝ) ^ n * ∑ u ∈ S, wordWeight u) / (a : ℝ) := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.mul_sum]
  rw [hsum_div] at hharm_ge
  have hnum : h_m n (a : ZMod (3 ^ n)) - (2187 / 3125 : ℝ) ^ n ≤
      (3 : ℝ) ^ n * ∑ u ∈ S, wordWeight u := by linarith
  exact (div_le_div_of_nonneg_right hnum ha_pos.le).trans hharm_ge

/-- General Theorem 3A: for ANY non-cyclic odd `a ≥ 1` with `¬ 3 ∣ a`,
assuming `TaoProp114`, the backward tree `BackwardTree a` has strictly positive lower logarithmic density. -/
theorem theorem_3A_backward_tree_lower_log_density (h_tao : TaoProp114)
    {a : ℕ} (ha_odd : Odd a) (ha_3 : ¬ 3 ∣ a) (ha_nc : IsNonCyclic a) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * Real.log (X : ℝ) ≤
        ∑ x ∈ (Finset.Icc 1 X).filter (fun n => n ∈ BackwardTree a), (1 : ℝ) / (x : ℝ) := by
  obtain ⟨β, hβ_pos, hβ_floor⟩ := theorem_2A_uniform_unit_atom_floor h_tao
  have ha_pos : (0 : ℝ) < (a : ℝ) := by
    have := Nat.odd_iff.mp ha_odd; exact_mod_cast (by omega : 0 < a)
  obtain ⟨n₀', hn₀'⟩ := exists_pow_lt_of_lt_one (half_pos hβ_pos)
    (by norm_num : (2187 / 3125 : ℝ) < 1)
  set n₀ : ℕ := max 1 n₀'
  have hn₀_ge1 : 1 ≤ n₀ := le_max_left _ _
  have hchern_n₀ : ∀ n : ℕ, n₀ ≤ n → (2187 / 3125 : ℝ) ^ n ≤ β / 2 := by
    intro n hn
    have hle : n₀' ≤ n := (le_max_right 1 n₀').trans hn
    exact (pow_le_pow_of_le_one (by positivity) (by norm_num) hle).trans hn₀'.le
  have hhm_a : ∀ n : ℕ, 1 ≤ n → β ≤ h_m n (a : ZMod (3 ^ n)) := by
    intro n hn
    apply hβ_floor n hn
    intro h3
    have hdvd3 : 3 ∣ 3 ^ n := dvd_pow_self 3 (by omega)
    rw [ZMod.val_natCast] at h3
    have hmod3 : a % 3 = (a % 3 ^ n) % 3 := (Nat.mod_mod_of_dvd a hdvd3).symm
    have : 3 ∣ a := by omega
    exact ha_3 this
  have hlog64_pos : 0 < Real.log (64 / 3 : ℝ) := Real.log_pos (by norm_num)
  set c : ℝ := β / (4 * (a : ℝ) * Real.log (64 / 3 : ℝ))
  have hc_pos : 0 < c := by positivity
  -- Choose `X₀` large enough that `Real.log X ≥ 2 * (Real.log a + (n₀ + 1) * Real.log (64 / 3))` and `X₀ ≥ a + 2`
  set T : ℝ := max 1 (2 * (Real.log (a : ℝ) + ((n₀ + 1 : ℕ) : ℝ) * Real.log (64 / 3 : ℝ)))
  obtain ⟨X₀', hX₀'⟩ := exists_nat_gt (Real.exp T)
  set X₀ : ℕ := max (a + 2) X₀'
  refine ⟨c, hc_pos, X₀, ?_⟩
  intro X hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by
    have : 2 ≤ X := by omega
    exact_mod_cast (by omega : 0 < X)
  have hlogX_ge : T ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp T < (X : ℝ) := by
      have : (X₀' : ℝ) ≤ (X : ℝ) := by exact_mod_cast ((le_max_right _ _).trans hX)
      linarith
    have := Real.log_lt_log (Real.exp_pos T) h1
    rw [Real.log_exp] at this
    exact this.le
  have hlogX_ge_bound : 2 * (Real.log (a : ℝ) + ((n₀ + 1 : ℕ) : ℝ) * Real.log (64 / 3 : ℝ)) ≤ Real.log (X : ℝ) :=
    (le_max_right _ _).trans hlogX_ge
  set N : ℕ := Nat.floor (Real.log ((X : ℝ) / (a : ℝ)) / Real.log (64 / 3 : ℝ))
  have hXa_ge1 : 1 ≤ (X : ℝ) / (a : ℝ) := by
    rw [one_le_div ha_pos]
    have : a ≤ X := by omega
    exact_mod_cast this
  have hdiv_nonneg : 0 ≤ Real.log ((X : ℝ) / (a : ℝ)) / Real.log (64 / 3 : ℝ) :=
    div_nonneg (Real.log_nonneg hXa_ge1) hlog64_pos.le
  -- Check that `n₀ ≤ N` and `(N - n₀ + 1) ≥ Real.log X / (2 * Real.log (64 / 3))`
  have hN_gt : Real.log ((X : ℝ) / (a : ℝ)) / Real.log (64 / 3 : ℝ) < (N : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hN_ge_n₀ : n₀ ≤ N := by
    have hreal : (n₀ : ℝ) < (N : ℝ) + 1 := by
      rw [Real.log_div hX_pos.ne' ha_pos.ne'] at hN_gt
      have h1 : (n₀ : ℝ) * Real.log (64 / 3 : ℝ) < Real.log (X : ℝ) - Real.log (a : ℝ) := by
        push_cast at hlogX_ge_bound
        have : (0 : ℝ) < Real.log (64 / 3 : ℝ) := hlog64_pos
        have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by
          have := Nat.odd_iff.mp ha_odd; exact_mod_cast (by omega : 1 ≤ a)
        have hloga_nonneg : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg ha_ge1
        have hn₀_nonneg : (0 : ℝ) ≤ (n₀ : ℝ) := Nat.cast_nonneg _
        nlinarith
      have h2 : (n₀ : ℝ) < (Real.log (X : ℝ) - Real.log (a : ℝ)) / Real.log (64 / 3 : ℝ) :=
        (lt_div_iff₀ hlog64_pos).mpr h1
      linarith
    have : n₀ < N + 1 := by exact_mod_cast hreal
    omega
  -- Sum over pairwise disjoint shells `n ∈ Finset.Icc n₀ N`
  have hdisj_sum : ∑ n ∈ Finset.Icc n₀ N,
        ∑ x ∈ (Finset.Icc 1 X).filter (fun x => x ∈ DepthShell a n), (1 : ℝ) / (x : ℝ) ≤
      ∑ x ∈ (Finset.Icc 1 X).filter (fun x => x ∈ BackwardTree a), (1 : ℝ) / (x : ℝ) := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨n, _, hxn⟩ := hx
      rw [Finset.mem_filter] at hxn ⊢
      exact ⟨hxn.1, ⟨hxn.2.1, n, hxn.2.2⟩⟩
    · intro m _ n _ hne
      show Disjoint ((Finset.Icc 1 X).filter (fun x => x ∈ DepthShell a m))
        ((Finset.Icc 1 X).filter (fun x => x ∈ DepthShell a n))
      rw [Finset.disjoint_left]
      intro x hxm hxn
      rw [Finset.mem_filter] at hxm hxn
      exact Set.disjoint_left.mp (depthShell_disjoint ha_nc hne) hxm.2 hxn.2
  have hshell_ge : ∀ n ∈ Finset.Icc n₀ N,
      β / (2 * (a : ℝ)) ≤
        ∑ x ∈ (Finset.Icc 1 X).filter (fun x => x ∈ DepthShell a n), (1 : ℝ) / (x : ℝ) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn_le_real : (n : ℝ) ≤ Real.log ((X : ℝ) / (a : ℝ)) / Real.log (64 / 3 : ℝ) :=
      (by exact_mod_cast hn.2 : (n : ℝ) ≤ (N : ℝ)).trans (Nat.floor_le hdiv_nonneg)
    have hX_n : (a : ℝ) * (64 / 3 : ℝ) ^ n ≤ (X : ℝ) := by
      have h1 : (n : ℝ) * Real.log (64 / 3 : ℝ) ≤ Real.log ((X : ℝ) / (a : ℝ)) :=
        (le_div_iff₀ hlog64_pos).mp hn_le_real
      have h2 : Real.exp ((n : ℝ) * Real.log (64 / 3 : ℝ)) ≤ Real.exp (Real.log ((X : ℝ) / (a : ℝ))) :=
        Real.exp_le_exp.mpr h1
      rw [Real.exp_log (div_pos hX_pos ha_pos)] at h2
      have h3 : Real.exp ((n : ℝ) * Real.log (64 / 3 : ℝ)) = (64 / 3 : ℝ) ^ n := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [h3, le_div_iff₀ ha_pos] at h2
      linarith
    have hlow := depthShell_harmonic_lower ha_odd hX_n
    have hhm := hhm_a n (hn₀_ge1.trans hn.1)
    have hch := hchern_n₀ n hn.1
    have hnum : β / 2 ≤ h_m n (a : ZMod (3 ^ n)) - (2187 / 3125 : ℝ) ^ n := by linarith
    have hdiv : β / (2 * (a : ℝ)) ≤ (h_m n (a : ZMod (3 ^ n)) - (2187 / 3125 : ℝ) ^ n) / (a : ℝ) := by
      rw [show β / (2 * (a : ℝ)) = (β / 2) / (a : ℝ) by ring]
      exact div_le_div_of_nonneg_right hnum ha_pos.le
    exact hdiv.trans hlow
  have hcount_ge : Real.log (X : ℝ) / (2 * Real.log (64 / 3 : ℝ)) ≤ ((Finset.Icc n₀ N).card : ℝ) := by
    rw [Nat.card_Icc, show N + 1 - n₀ = N - n₀ + 1 by omega]
    have hcast : ((N - n₀ + 1 : ℕ) : ℝ) = (N : ℝ) + 1 - (n₀ : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hN_ge_n₀, Nat.cast_one]; ring
    rw [hcast]
    rw [Real.log_div hX_pos.ne' ha_pos.ne'] at hN_gt
    have h1 : Real.log (X : ℝ) / (2 * Real.log (64 / 3 : ℝ)) ≤
        (Real.log (X : ℝ) - Real.log (a : ℝ)) / Real.log (64 / 3 : ℝ) - (n₀ : ℝ) := by
      have hmul : Real.log (X : ℝ) / 2 ≤
          Real.log (X : ℝ) - Real.log (a : ℝ) - (n₀ : ℝ) * Real.log (64 / 3 : ℝ) := by
        push_cast at hlogX_ge_bound
        linarith
      have hdiv2 : (Real.log (X : ℝ) / 2) / Real.log (64 / 3 : ℝ) ≤
          (Real.log (X : ℝ) - Real.log (a : ℝ) - (n₀ : ℝ) * Real.log (64 / 3 : ℝ)) / Real.log (64 / 3 : ℝ) :=
        div_le_div_of_nonneg_right hmul hlog64_pos.le
      have hl : (Real.log (X : ℝ) / 2) / Real.log (64 / 3 : ℝ) = Real.log (X : ℝ) / (2 * Real.log (64 / 3 : ℝ)) := by
        ring
      have hr : (Real.log (X : ℝ) - Real.log (a : ℝ) - (n₀ : ℝ) * Real.log (64 / 3 : ℝ)) / Real.log (64 / 3 : ℝ) =
          (Real.log (X : ℝ) - Real.log (a : ℝ)) / Real.log (64 / 3 : ℝ) - (n₀ : ℝ) := by
        have hne : Real.log (64 / 3 : ℝ) ≠ 0 := hlog64_pos.ne'
        field_simp
      rw [hl, hr] at hdiv2
      exact hdiv2
    linarith
  calc c * Real.log (X : ℝ)
      = (Real.log (X : ℝ) / (2 * Real.log (64 / 3 : ℝ))) * (β / (2 * (a : ℝ))) := by
        dsimp only [c]; ring
    _ ≤ ((Finset.Icc n₀ N).card : ℝ) * (β / (2 * (a : ℝ))) :=
        mul_le_mul_of_nonneg_right hcount_ge (by positivity)
    _ = ∑ _n ∈ Finset.Icc n₀ N, β / (2 * (a : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ Finset.Icc n₀ N,
          ∑ x ∈ (Finset.Icc 1 X).filter (fun x => x ∈ DepthShell a n), (1 : ℝ) / (x : ℝ) :=
        Finset.sum_le_sum hshell_ge
    _ ≤ ∑ x ∈ (Finset.Icc 1 X).filter (fun x => x ∈ BackwardTree a), (1 : ℝ) / (x : ℝ) :=
        hdisj_sum

/-! ## Section 4: Headline Theorem 3A(1), Abel Summation Corollary (`Ω(X)`), & Zero-Density Impossibility -/

/-- **Theorem 3A(1) (Positive Lower Logarithmic Density of the Collatz Basin `B₁`):**
Assuming `TaoProp114`, `B₁ ∩ 𝕆` has strictly positive lower logarithmic density. -/
theorem theorem_3A_lower_log_density_B1_pos (h_tao : TaoProp114) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * Real.log (X : ℝ) ≤
        ∑ x ∈ (Finset.Icc 1 X).filter (fun n => Odd n ∧ ReachesOne n), (1 : ℝ) / (x : ℝ) := by
  obtain ⟨c, hc, X₀, hbound⟩ := theorem_3A_backward_tree_lower_log_density h_tao
    (a := 5) (by decide : Odd 5) (by decide : ¬ 3 ∣ 5) isNonCyclic_five
  refine ⟨c, hc, X₀, fun X hX => (hbound X hX).trans ?_⟩
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, backwardTree_five_subset_reachesOne x hx.2⟩

private theorem abel_summation_harmonic (P : ℕ → Prop) (X : ℕ) (hX : 1 ≤ X) :
    (∑ x ∈ (Finset.Icc 1 X).filter P, (1 : ℝ) / (x : ℝ)) =
      (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) +
      ∑ n ∈ Finset.Icc 1 (X - 1),
        (((Finset.Icc 1 n).filter P).card : ℝ) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
  induction X, hX using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self]
    have hempty : Finset.Icc 1 0 = ∅ := by decide
    rw [hempty, Finset.sum_empty, add_zero]
    by_cases hP1 : P 1
    · have hfilt : (Finset.Icc 1 1).filter P = {1} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · intro ⟨⟨h1, h2⟩, _⟩; omega
        · rintro rfl; exact ⟨⟨le_rfl, le_rfl⟩, hP1⟩
      rw [hfilt]; simp
    · have hfilt : (Finset.Icc 1 1).filter P = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        intro ⟨⟨h1, h2⟩, hPx⟩
        have hx1 : x = 1 := by omega
        exact hP1 (hx1 ▸ hPx)
      rw [hfilt]; simp
  | succ k hk ih =>
    have hIcc_succ : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    have hfilt_succ : (Finset.Icc 1 (k + 1)).filter P =
        if P (k + 1) then insert (k + 1) ((Finset.Icc 1 k).filter P) else (Finset.Icc 1 k).filter P := by
      rw [hIcc_succ, Finset.filter_insert]
    have hnotmem_f : k + 1 ∉ (Finset.Icc 1 k).filter P := fun h => hnotmem (Finset.mem_filter.mp h).1
    have hIcc_sum : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hk_notmem : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
    rw [Nat.add_sub_cancel, hIcc_sum, Finset.sum_insert hk_notmem]
    by_cases hPk : P (k + 1)
    · rw [hfilt_succ, ite_eq_left hPk, Finset.sum_insert hnotmem_f, Finset.card_insert_of_notMem hnotmem_f,
        Nat.cast_add, Nat.cast_one, ih]
      push_cast; ring
    · rw [hfilt_succ, ite_eq_right hPk, ih]
      push_cast; ring

private theorem harmonic_tail_le_log (X : ℕ) (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 (X - 1), (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log (X : ℝ) := by
  induction X, hX using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, Nat.cast_one, Real.log_one]
    have hempty : Finset.Icc 1 0 = ∅ := by decide
    rw [hempty, Finset.sum_empty]
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hk_notmem : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
    rw [Nat.add_sub_cancel, hIcc, Finset.sum_insert hk_notmem]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      have hdiff : (1 : ℝ) - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith
    linarith

/-- **Corollary (Positive Upper Natural Density of `B₁`, shattering Krasikov–Lagarias `X^{0.84}` to `Ω(X)`):**
Assuming `TaoProp114`, there exists `c > 0` such that infinitely often `#(B₁ ∩ [1, X]) ≥ c * X`. -/
theorem corollary_upper_nat_density_B1_pos (h_tao : TaoProp114) :
    ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, ∃ X : ℕ, M ≤ X ∧
      c * (X : ℝ) ≤ (((Finset.Icc 1 X).filter ReachesOne).card : ℝ) := by
  obtain ⟨c₁, hc₁, X₀, hlog⟩ := theorem_3A_lower_log_density_B1_pos h_tao
  refine ⟨c₁ / 2, half_pos hc₁, ?_⟩
  intro M
  by_contra hno
  push Not at hno
  -- So for all `n ≥ M`, `card(B₁ ∩ [1, n]) < (c₁ / 2) * n`
  set M' : ℕ := max M 1
  set C_M : ℝ := ∑ n ∈ Finset.Icc 1 (M' - 1),
    (((Finset.Icc 1 n).filter ReachesOne).card : ℝ) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ))
  -- Pick `X ≥ max (max M' X₀) 2` large enough that `(c₁ / 2) * Real.log X > C_M + c₁ / 2`
  set T : ℝ := (2 * (max 0 C_M + c₁)) / c₁
  obtain ⟨X_big, hX_big⟩ := exists_nat_gt (Real.exp T)
  set X : ℕ := max (max M' X₀) (max 2 X_big)
  have hX_ge_M' : M' ≤ X := le_trans (le_max_left _ _) (le_max_left _ _)
  have hX_ge_X₀ : X₀ ≤ X := le_trans (le_max_right _ _) (le_max_left _ _)
  have hX_ge_2 : 2 ≤ X := le_trans (le_max_left _ _) (le_max_right _ _)
  have hX_ge_big : X_big ≤ X := le_trans (le_max_right _ _) (le_max_right _ _)
  have hX_ge_M : M ≤ X := le_trans (le_max_left M 1) hX_ge_M'
  -- Lower bound from Theorem 3A(1)
  have hlower : c₁ * Real.log (X : ℝ) ≤
      ∑ x ∈ (Finset.Icc 1 X).filter ReachesOne, (1 : ℝ) / (x : ℝ) := by
    refine (hlog X hX_ge_X₀).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.2⟩
  -- Upper bound from Abel summation
  have habel := abel_summation_harmonic ReachesOne X (by omega)
  have hhead : (((Finset.Icc 1 X).filter ReachesOne).card : ℝ) / (X : ℝ) ≤ c₁ / 2 := by
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    rw [div_le_iff₀ hX_pos]
    exact (hno X hX_ge_M).le
  have hsplit : Finset.Icc 1 (X - 1) = Finset.Icc 1 (M' - 1) ∪ Finset.Icc M' (X - 1) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (M' - 1)) (Finset.Icc M' (X - 1)) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  have htail : ∑ n ∈ Finset.Icc M' (X - 1),
        (((Finset.Icc 1 n).filter ReachesOne).card : ℝ) *
          ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
      (c₁ / 2) * Real.log (X : ℝ) := by
    have hterm : ∀ n ∈ Finset.Icc M' (X - 1),
        (((Finset.Icc 1 n).filter ReachesOne).card : ℝ) *
          ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
        (c₁ / 2) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      have hn_M : M ≤ n := (le_max_left M 1).trans hn.1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : 1 ≤ n := (le_max_right M 1).trans hn.1
        exact_mod_cast (by omega : 0 < n)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hdiff : (1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) =
          (1 : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      rw [hdiff]
      have hcard := (hno n hn_M).le
      calc (((Finset.Icc 1 n).filter ReachesOne).card : ℝ) *
            ((1 : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)))
          ≤ (c₁ / 2 * (n : ℝ)) * ((1 : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (c₁ / 2) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
            field_simp
    calc ∑ n ∈ Finset.Icc M' (X - 1),
            (((Finset.Icc 1 n).filter ReachesOne).card : ℝ) *
              ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ))
        ≤ ∑ n ∈ Finset.Icc M' (X - 1), (c₁ / 2) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (c₁ / 2) * ∑ n ∈ Finset.Icc M' (X - 1), (1 : ℝ) / ((n + 1 : ℕ) : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (c₁ / 2) * ∑ n ∈ Finset.Icc 1 (X - 1), (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega
      _ ≤ (c₁ / 2) * Real.log (X : ℝ) :=
          mul_le_mul_of_nonneg_left (harmonic_tail_le_log X (by omega)) (by positivity)
  have hupper : ∑ x ∈ (Finset.Icc 1 X).filter ReachesOne, (1 : ℝ) / (x : ℝ) ≤
      c₁ / 2 + C_M + (c₁ / 2) * Real.log (X : ℝ) := by
    rw [habel, hsplit, Finset.sum_union hdisj]
    linarith
  have hlogX_gt : T < Real.log (X : ℝ) := by
    have h1 : Real.exp T < (X : ℝ) := by
      have : (X_big : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_ge_big
      linarith
    have := Real.log_lt_log (Real.exp_pos T) h1
    rwa [Real.log_exp] at this
  have hcontra : max 0 C_M + c₁ < (c₁ / 2) * Real.log (X : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hlogX_gt (half_pos hc₁)
    have hT_eq : (c₁ / 2) * T = max 0 C_M + c₁ := by
      dsimp only [T]; field_simp
    linarith
  have hC_le : C_M ≤ max 0 C_M := le_max_right 0 C_M
  linarith

/-! ## Section 5: Lemma 1.1 (`240C`) & Zero-Density Counterexample Impossibility -/

/-- Lemma 1.1 (`240C`): For every odd `a ≥ 1` with `¬ 3 ∣ a`, there exists a non-cyclic odd `a'`
with `¬ 3 ∣ a'` such that either `a' = a`, `syrStep a' = syrStep a`, or `syrStep a' = a`. -/
theorem exists_noncyclic_coprime_three {a : ℕ} (ha_odd : Odd a) (ha_3 : ¬ 3 ∣ a) :
    ∃ a' : ℕ, Odd a' ∧ ¬ 3 ∣ a' ∧ IsNonCyclic a' ∧
      (a' = a ∨ syrStep a' = syrStep a ∨ syrStep a' = a) := by
  by_cases hnc : IsNonCyclic a
  · exact ⟨a, ha_odd, ha_3, hnc, Or.inl rfl⟩
  · unfold IsNonCyclic at hnc
    push Not at hnc
    obtain ⟨p, hp1, hpa⟩ := hnc
    have ha_mod3 : a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases ha_mod3 with h1 | h2
    · -- Sibling `a' = 4 * a + 1`
      refine ⟨4 * a + 1, ⟨2 * a, by ring⟩, by omega, ?_, Or.inr (Or.inl ?_)⟩
      · intro k hk heq
        have hstep : syrStep (4 * a + 1) = syrStep a := by
          have hfac := syrStep_factor a
          have h3 : 3 * (4 * a + 1) + 1 = 2 ^ (syrExp a + 2) * syrStep a := by
            rw [pow_add, show 2 ^ 2 = 4 by decide]; linarith
          exact (syrStep_and_exp_of_eq (Nat.odd_iff.mpr (syrStep_odd a)) h3).2
        have hkp_pos : 1 ≤ k * p := Nat.mul_pos hk hp1
        have hleft : syrIter (k * p) (4 * a + 1) = 4 * a + 1 := by
          rw [mul_comm]; exact syrIter_mul_fixed heq p
        have hright : syrIter (k * p) (4 * a + 1) = a := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k * p ≠ 0)
          calc syrIter (k * p) (4 * a + 1)
              = syrIter m (syrStep (4 * a + 1)) := by rw [hm, syrIter]
            _ = syrIter m (syrStep a) := by rw [hstep]
            _ = syrIter (k * p) a := by rw [hm, syrIter]
            _ = a := syrIter_mul_fixed hpa k
        omega
      · have hfac := syrStep_factor a
        have h3 : 3 * (4 * a + 1) + 1 = 2 ^ (syrExp a + 2) * syrStep a := by
          rw [pow_add, show 2 ^ 2 = 4 by decide]; linarith
        exact (syrStep_and_exp_of_eq (Nat.odd_iff.mpr (syrStep_odd a)) h3).2
    · -- Three depth-1 preimages `y₀ = (2a-1)/3`, `y₁ = (8a-1)/3`, `y₂ = (32a-1)/3`
      have ha_ge5 : 5 ≤ a := by
        have := Nat.odd_iff.mp ha_odd; omega
      set y₀ : ℕ := (2 * a - 1) / 3
      set y₁ : ℕ := (8 * a - 1) / 3
      set y₂ : ℕ := (32 * a - 1) / 3
      have h3y0 : 3 * y₀ + 1 = 2 ^ 1 * a := by dsimp only [y₀]; omega
      have h3y1 : 3 * y₁ + 1 = 2 ^ 3 * a := by dsimp only [y₁]; omega
      have h3y2 : 3 * y₂ + 1 = 2 ^ 5 * a := by dsimp only [y₂]; omega
      have hy0_odd : Odd y₀ := by rw [Nat.odd_iff]; omega
      have hy1_odd : Odd y₁ := by rw [Nat.odd_iff]; omega
      have hy2_odd : Odd y₂ := by rw [Nat.odd_iff]; omega
      have hy0_step : syrStep y₀ = a := (syrStep_and_exp_of_eq ha_odd h3y0).2
      have hy1_step : syrStep y₁ = a := (syrStep_and_exp_of_eq ha_odd h3y1).2
      have hy2_step : syrStep y₂ = a := (syrStep_and_exp_of_eq ha_odd h3y2).2
      -- At most one preimage of `a` can be cyclic!
      have hat_most_one : ∀ u v : ℕ, syrStep u = a → syrStep v = a →
          ¬ IsNonCyclic u → ¬ IsNonCyclic v → u = v := by
        intro u v hu hv hcu hcv
        unfold IsNonCyclic at hcu hcv
        push Not at hcu hcv
        obtain ⟨k, hk1, hku⟩ := hcu
        obtain ⟨j, hj1, hjv⟩ := hcv
        have hkj_pos : 1 ≤ k * j := Nat.mul_pos hk1 hj1
        have hu_eq : syrIter (k * j) u = u := by
          rw [mul_comm]; exact syrIter_mul_fixed hku j
        have hv_eq : syrIter (k * j) v = v := syrIter_mul_fixed hjv k
        have hstep_eq : syrIter (k * j) u = syrIter (k * j) v := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k * j ≠ 0)
          rw [hm, syrIter, syrIter, hu, hv]
        exact hu_eq.symm.trans (hstep_eq.trans hv_eq)
      -- Since `y₁ = 4*y₀ + 1` and `y₂ = 4*y₁ + 1`, at least two of `{y₀, y₁, y₂}` are coprime to `3`
      have hrel1 : y₁ = 4 * y₀ + 1 := by omega
      have hrel2 : y₂ = 4 * y₁ + 1 := by omega
      have hne01 : y₀ ≠ y₁ := by omega
      have hne02 : y₀ ≠ y₂ := by omega
      have hne12 : y₁ ≠ y₂ := by omega
      by_cases h0c : IsNonCyclic y₀
      · by_cases h03 : ¬ 3 ∣ y₀
        · exact ⟨y₀, hy0_odd, h03, h0c, Or.inr (Or.inr hy0_step)⟩
        · by_cases h1c : IsNonCyclic y₁
          · exact ⟨y₁, hy1_odd, by omega, h1c, Or.inr (Or.inr hy1_step)⟩
          · by_cases h2c : IsNonCyclic y₂
            · exact ⟨y₂, hy2_odd, by omega, h2c, Or.inr (Or.inr hy2_step)⟩
            · exact absurd (hat_most_one y₁ y₂ hy1_step hy2_step h1c h2c) hne12
      · by_cases h1c : IsNonCyclic y₁
        · by_cases h13 : ¬ 3 ∣ y₁
          · exact ⟨y₁, hy1_odd, h13, h1c, Or.inr (Or.inr hy1_step)⟩
          · by_cases h2c : IsNonCyclic y₂
            · exact ⟨y₂, hy2_odd, by omega, h2c, Or.inr (Or.inr hy2_step)⟩
            · exact absurd (hat_most_one y₀ y₂ hy0_step hy2_step h0c h2c) hne02
        · exact absurd (hat_most_one y₀ y₁ hy0_step hy1_step h0c h1c) hne01

/-- **Theorem (`240C` Theorem 1A — Zero-Density Counterexample Impossibility for `Collatz.Conjecture`):**
Assuming `TaoProp114`, the Collatz Conjecture is equivalent to the exceptional odd set having
lower logarithmic density `0` (equivalently `overline{d}_log(B₁) = 1`). -/
theorem theorem_zero_density_counterexample_impossibility (h_tao : TaoProp114) :
    Collatz.Conjecture ↔
      ∀ c : ℝ, 0 < c → ∀ M : ℕ, ∃ X : ℕ, M ≤ X ∧
        (∑ x ∈ (Finset.Icc 1 X).filter (fun n => Odd n ∧ ¬ ReachesOne n), (1 : ℝ) / (x : ℝ)) <
          c * Real.log (X : ℝ) := by
  constructor
  · intro hconj c hc M
    refine ⟨max M 2, le_max_left M 2, ?_⟩
    have hempty : (Finset.Icc 1 (max M 2)).filter (fun n => Odd n ∧ ¬ ReachesOne n) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      intro ⟨⟨h1, _⟩, _, hnot⟩
      exact hnot (hconj x (by omega))
    rw [hempty, Finset.sum_empty]
    have hlog : 0 < Real.log ((max M 2 : ℕ) : ℝ) := by
      apply Real.log_pos
      have : 2 ≤ max M 2 := le_max_right M 2
      exact_mod_cast (by omega : 1 < max M 2)
    exact mul_pos hc hlog
  · intro hzero
    by_contra hnot_conj
    obtain ⟨x₀, hx₀_odd, hx₀_not⟩ := exists_odd_not_reachesOne hnot_conj
    set a := syrStep x₀
    have ha_odd : Odd a := Nat.odd_iff.mpr (syrStep_odd x₀)
    have ha_3 : ¬ 3 ∣ a := by
      intro h3
      have hfac := syrStep_factor x₀
      have h3fac : 3 ∣ 3 * x₀ + 1 := hfac ▸ dvd_mul_of_dvd_right h3 _
      omega
    have ha_not : ¬ ReachesOne a := by
      rwa [← reachesOne_syrStep_iff hx₀_odd]
    obtain ⟨a', ha'_odd, ha'_3, ha'_nc, ha'_rel⟩ := exists_noncyclic_coprime_three ha_odd ha_3
    have ha'_not : ¬ ReachesOne a' := by
      rcases ha'_rel with rfl | hstep | hstep
      · exact ha_not
      · intro h
        rw [reachesOne_syrStep_iff ha'_odd, hstep, ← reachesOne_syrStep_iff ha_odd] at h
        exact ha_not h
      · intro h
        rw [reachesOne_syrStep_iff ha'_odd, hstep] at h
        exact ha_not h
    have htree_sub : ∀ x : ℕ, x ∈ BackwardTree a' → Odd x ∧ ¬ ReachesOne x := by
      rintro x ⟨hodd, n, hn⟩
      refine ⟨hodd, fun h => ?_⟩
      rw [reachesOne_syrIter_iff hodd n, hn] at h
      exact ha'_not h
    obtain ⟨c, hc, X₀, hlower⟩ :=
      theorem_3A_backward_tree_lower_log_density h_tao ha'_odd ha'_3 ha'_nc
    obtain ⟨X, hX, hlt⟩ := hzero c hc X₀
    have hge : c * Real.log (X : ℝ) ≤
        ∑ x ∈ (Finset.Icc 1 X).filter (fun n => Odd n ∧ ¬ ReachesOne n), (1 : ℝ) / (x : ℝ) := by
      refine (hlower X hX).trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, htree_sub x hx.2⟩
    linarith

/-- **Theorem (`240C` Half 1 Equivalence — Zero-Density Impossibility for Divergent Orbits):**
Assuming `TaoProp114`, `NoDivergentOrbits` holds if and only if the divergent odd set has
lower logarithmic density `0`. -/
theorem theorem_no_divergent_orbits_iff_zero_log_density (h_tao : TaoProp114) :
    NoDivergentOrbits ↔
      ∀ c : ℝ, 0 < c → ∀ M : ℕ, ∃ X : ℕ, M ≤ X ∧
        (∑ x ∈ (Finset.Icc 1 X).filter (fun n => Odd n ∧ Divergent n), (1 : ℝ) / (x : ℝ)) <
          c * Real.log (X : ℝ) := by
  have hdiv_step : ∀ x : ℕ, Divergent x ↔ Divergent (syrStep x) := by
    intro x
    constructor
    · intro h B
      obtain ⟨K, hK⟩ := h B
      refine ⟨K, fun k hk => ?_⟩
      have := hK (k + 1) (by omega)
      simpa [syrIter] using this
    · intro h B
      obtain ⟨K, hK⟩ := h B
      refine ⟨K + 1, fun k hk => ?_⟩
      cases k with
      | zero => omega
      | succ k' => exact hK k' (by omega)
  have hdiv_iter : ∀ n x : ℕ, Divergent x ↔ Divergent (syrIter n x) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [syrIter, hdiv_step x]
      exact ih (syrStep x)
  have hdiv_nc : ∀ x : ℕ, Divergent x → IsNonCyclic x := by
    intro x hdiv k hk heq
    obtain ⟨K, hK⟩ := hdiv x
    have h1 := hK (K * k) (Nat.le_mul_of_pos_right K hk)
    rw [syrIter_mul_fixed heq K] at h1
    omega
  constructor
  · intro hnodiv c hc M
    refine ⟨max M 2, le_max_left M 2, ?_⟩
    have hempty : (Finset.Icc 1 (max M 2)).filter (fun n => Odd n ∧ Divergent n) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      intro ⟨_, hodd, hdiv⟩
      exact hnodiv x hodd hdiv
    rw [hempty, Finset.sum_empty]
    have hlog : 0 < Real.log ((max M 2 : ℕ) : ℝ) := by
      apply Real.log_pos
      have : 2 ≤ max M 2 := le_max_right M 2
      exact_mod_cast (by omega : 1 < max M 2)
    exact mul_pos hc hlog
  · intro hzero
    by_contra hnot
    unfold NoDivergentOrbits at hnot
    push Not at hnot
    obtain ⟨x₀, hx₀_odd, hx₀_div⟩ := hnot
    set a := syrStep x₀
    have ha_odd : Odd a := Nat.odd_iff.mpr (syrStep_odd x₀)
    have ha_3 : ¬ 3 ∣ a := by
      intro h3
      have hfac := syrStep_factor x₀
      have h3fac : 3 ∣ 3 * x₀ + 1 := hfac ▸ dvd_mul_of_dvd_right h3 _
      omega
    have ha_div : Divergent a := (hdiv_step x₀).mp hx₀_div
    have ha_nc : IsNonCyclic a := hdiv_nc a ha_div
    have htree_sub : ∀ x : ℕ, x ∈ BackwardTree a → Odd x ∧ Divergent x := by
      rintro x ⟨hodd, n, hn⟩
      refine ⟨hodd, (hdiv_iter n x).mpr (hn ▸ ha_div)⟩
    obtain ⟨c, hc, X₀, hlower⟩ :=
      theorem_3A_backward_tree_lower_log_density h_tao ha_odd ha_3 ha_nc
    obtain ⟨X, hX, hlt⟩ := hzero c hc X₀
    have hge : c * Real.log (X : ℝ) ≤
        ∑ x ∈ (Finset.Icc 1 X).filter (fun n => Odd n ∧ Divergent n), (1 : ℝ) / (x : ℝ) := by
      refine (hlower X hX).trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, htree_sub x hx.2⟩
    linarith

end Syracuse3Adic

#print axioms Syracuse3Adic.backPreimage_spec
#print axioms Syracuse3Adic.backPreimage_injective
#print axioms Syracuse3Adic.backPreimage_bijOn
#print axioms Syracuse3Adic.chernoff_six_bound
#print axioms Syracuse3Adic.theorem_3A_backward_tree_lower_log_density
#print axioms Syracuse3Adic.theorem_3A_lower_log_density_B1_pos
#print axioms Syracuse3Adic.corollary_upper_nat_density_B1_pos
#print axioms Syracuse3Adic.exists_noncyclic_coprime_three
#print axioms Syracuse3Adic.theorem_zero_density_counterexample_impossibility
#print axioms Syracuse3Adic.theorem_no_divergent_orbits_iff_zero_log_density
